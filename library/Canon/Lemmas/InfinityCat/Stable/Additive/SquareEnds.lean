import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.InitialOverEdge
import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Pushout squares on an initial vertex

A pushout square whose first corner is strongly initial is initial over the pair of its two
middle corners: maps of such squares into a square are the same as maps of the two middle corners.
So edges of squares out of it with homotopic components at the middle corners are homotopic.

## Main results

* `InfinityCat.isInitialOver_squareEnds`: the initiality.
* `InfinityCat.IsInitialOver.homMk_eq`: uniqueness of edges out of initial vertices.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {Z Y C : SSet.{u}}

/-- Edges out of a vertex that is initial over a map are homotopic when their images are. -/
theorem IsInitialOver.homMk_eq {π : Z ⟶ Y} {z z' : Z _⦋0⦌} (hz : IsInitialOver π z)
    (E E' : Edge z z')
    (t : Edge.CompStruct (Edge.id (π.app _ z)) (E.map π) (E'.map π)) :
    Truncated.HomotopyCategory.homMk E.toTruncated =
      Truncated.HomotopyCategory.homMk E'.toTruncated := by
  obtain ⟨σ, hσ⟩ := boundary.exists_desc (X := Z) (n := 0)
    ![SSet.yonedaEquiv.symm E.edge, SSet.yonedaEquiv.symm E'.edge,
      SSet.yonedaEquiv.symm (Edge.id z).edge] (by
    intro j k hjk
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp]
    fin_cases j <;> fin_cases k <;> first
      | exact absurd hjk (by decide)
      | (simp; done)
      | (simp; exact (Edge.id z).tgt_eq.symm)
      | (simp; exact (Edge.id z).src_eq.symm))
  have hface : ∀ i, SSet.yonedaEquiv (boundary.ι i ≫ σ) =
      ![E.edge, E'.edge, (Edge.id z).edge] i := fun i => by
    rw [hσ]
    fin_cases i <;> exact Equiv.apply_symm_apply _ _
  obtain ⟨l, hl, -⟩ := hz 1 σ (SSet.yonedaEquiv.symm t.simplex) (by
    refine ((boundary_ι_comp_eq_iff _ _).2 fun i => ?_).symm
    rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp, hface]
    fin_cases i
    · exact t.d₀
    · exact t.d₁
    · exact t.d₂.trans (congrArg Edge.edge (Edge.map_id z π)).symm) (by
    have h := boundary_two_src σ 2
    rw [hface] at h
    exact h.symm.trans (Edge.id z).src_eq)
  have hd := (boundary_ι_comp_eq_iff σ l).1 hl
  let s : Edge.CompStruct (Edge.id z) E E' := Edge.CompStruct.mk (SSet.yonedaEquiv l)
    ((hd 2).trans (hface 2)) ((hd 0).trans (hface 0)) ((hd 1).trans (hface 1))
  rw [← Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated]
  exact ((congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id
    (V := (truncation 2).obj Z) z)).trans (Category.id_comp _)).symm

/-- The two ends of the span in the square. -/
def spanMiddle : (squareSpan : SSet.{u}).Subcomplex where
  obj _ := {x | (∀ l, stdSimplex.asOrderHom x.1.1 l = 1 ∧ stdSimplex.asOrderHom x.1.2 l = 0) ∨
    ∀ l, stdSimplex.asOrderHom x.1.1 l = 0 ∧ stdSimplex.asOrderHom x.1.2 l = 1}
  map φ _ hx := hx.imp (fun h l => h (φ.unop.toOrderHom l)) fun h l => h (φ.unop.toOrderHom l)

/-- Simplices of the span outside its ends start at the first corner. -/
theorem spanMiddle_first {m : ℕ} {b : (squareSpan : SSet.{u}) _⦋m⦌}
    (hb : b ∉ spanMiddle.obj (op ⦋m⦌)) :
    stdSimplex.asOrderHom b.1.1 0 = 0 ∧ stdSimplex.asOrderHom b.1.2 0 = 0 := by
  have two : ∀ a a' : Fin 2, a ≠ 0 → a ≤ a' → a' = 1 := by decide
  rcases b.2 with h | h
  · refine ⟨h 0, by_contra fun hc => hb (Or.inr fun l => ⟨h l, ?_⟩)⟩
    exact two _ _ hc ((stdSimplex.asOrderHom b.1.2).monotone (Fin.zero_le l))
  · refine ⟨by_contra fun hc => hb (Or.inl fun l => ⟨?_, h l⟩), h 0⟩
    exact two _ _ hc ((stdSimplex.asOrderHom b.1.1).monotone (Fin.zero_le l))

/-- Two families of vertices of `C` as a family on the ends of the span. -/
def endsFamily {Q : SSet.{u}} (f g : Q ⟶ C) : (spanMiddle : SSet.{u}) ⊗ Q ⟶ C where
  app d := ↾fun p => if stdSimplex.asOrderHom p.1.1.1.1 0 = 1 then f.app d p.2 else g.app d p.2
  naturality d e φ := by
    ext ⟨⟨x, hx⟩, q⟩
    change (if stdSimplex.asOrderHom x.1.1 (φ.unop.toOrderHom 0) = 1 then f.app e (Q.map φ q)
        else g.app e (Q.map φ q)) =
      C.map φ (if stdSimplex.asOrderHom x.1.1 0 = 1 then f.app d q else g.app d q)
    rcases hx with h | h
    · rw [if_pos (h _).1, if_pos (h _).1]
      exact NatTrans.naturality_apply f φ q
    · rw [if_neg fun e => absurd ((h _).1.symm.trans e) (by decide),
        if_neg fun e => absurd ((h _).1.symm.trans e) (by decide)]
      exact NatTrans.naturality_apply g φ q

variable (C) in
/-- The two middle corners of the squares in `C`. -/
def squareEnds : (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C ⟶ C ⊗ C :=
  lift (SSet.evalAt C (unitSquareVertex 1 0)) (SSet.evalAt C (unitSquareVertex 0 1))

/-- **A pushout square with strongly initial first corner is initial over its two middle
corners.** -/
theorem isInitialOver_squareEnds [Quasicategory C] (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h₀ : IsStronglyInitial (z.app _ (unitSquareVertex 0 0)))
    (h : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    IsInitialOver (squareEnds C) (homVertexEquiv _ C z) := by
  have hE : IsInitialExtension (spanMiddle.ι ≫ squareSpan.ι) z := by
    refine IsInitialExtension.comp (isInitialExtension_squareSpan_of_isPushoutSquare z h)
      (isInitialExtension_of_isStronglyInitial fun m b hb => ?_)
    obtain ⟨h₁, h₂⟩ := spanMiddle_first hb
    refine (congrArg (fun v => IsStronglyInitial (z.app _ v)) (Prod.ext ?_ ?_)).mpr h₀
    · refine SSet.stdSimplex.ext _ _ fun l => ?_
      exact h₁
    · refine SSet.stdSimplex.ext _ _ fun l => ?_
      exact h₂
  intro n σ τ hστ hσ
  let f : Δ[n + 1] ⟶ C := τ ≫ fst C C
  let g : Δ[n + 1] ⟶ C := τ ≫ snd C C
  let τ' : Δ[n + 1] ⟶ (ihom (spanMiddle : SSet.{u})).obj C := MonoidalClosed.curry (endsFamily f g)
  have hv : ∀ (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) {d : SimplexCategoryᵒᵖ}
      (x : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj d),
      (∀ l, stdSimplex.asOrderHom x.1 l = stdSimplex.asOrderHom v.1 0 ∧
        stdSimplex.asOrderHom x.2 l = stdSimplex.asOrderHom v.2 0) →
      x = (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _).app d
        (stdSimplex.objMk ⟨fun _ => 0, fun _ _ _ => le_refl _⟩) := fun v d x hx =>
    Prod.ext (SSet.stdSimplex.ext _ _ fun l => (hx l).1) (SSet.stdSimplex.ext _ _ fun l => (hx l).2)
  have hval : ∀ {T : SSet.{u}} (k : T ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
      (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) {d : SimplexCategoryᵒᵖ}
      (x : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj d) (t : T.obj d),
      (∀ l, stdSimplex.asOrderHom x.1 l = stdSimplex.asOrderHom v.1 0 ∧
        stdSimplex.asOrderHom x.2 l = stdSimplex.asOrderHom v.2 0) →
      (MonoidalClosed.uncurry k).app d (x, t) = (k ≫ SSet.evalAt C v).app d t :=
    fun k v d x t hx => by
      rw [comp_evalAt, hv v x hx]
      rfl
  have hcompat : σ ≫ (MonoidalClosed.pre (spanMiddle.ι ≫ squareSpan.ι)).app C =
      ∂Δ[n + 1].ι ≫ τ' := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [uncurry_comp_pre, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    ext d ⟨⟨x, hx⟩, q⟩
    change (MonoidalClosed.uncurry σ).app d (x.1, q) =
      if stdSimplex.asOrderHom x.1.1 0 = 1 then f.app d q.1 else g.app d q.1
    rcases hx with h | h
    · rw [if_pos (h 0).1]
      refine (hval σ (unitSquareVertex 1 0) x.1 q h).trans ?_
      exact congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ C ⊗ C => (φ.app d q).1) hστ
    · rw [if_neg fun e => absurd ((h 0).1.symm.trans e) (by decide)]
      refine (hval σ (unitSquareVertex 0 1) x.1 q h).trans ?_
      exact congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ C ⊗ C => (φ.app d q).2) hστ
  obtain ⟨l, hl, hlπ⟩ := hE n σ τ' hcompat hσ
  refine ⟨l, hl, ?_⟩
  have hu := congrArg MonoidalClosed.uncurry hlπ
  rw [uncurry_comp_pre, MonoidalClosed.uncurry_curry] at hu
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [squareEnds, Category.assoc, lift_fst]
    ext d q
    let x : (spanMiddle : SSet.{u}).obj d := ⟨⟨((stdSimplex.objMk ⟨fun _ => 1, fun _ _ _ => le_refl _⟩,
      stdSimplex.objMk ⟨fun _ => 0, fun _ _ _ => le_refl _⟩) : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj d),
        Or.inr fun _ => rfl⟩, Or.inl fun _ => ⟨rfl, rfl⟩⟩
    refine (hval l (unitSquareVertex 1 0) x.1.1 q fun _ => ⟨rfl, rfl⟩).symm.trans ?_
    exact (congrArg (fun φ : (spanMiddle : SSet.{u}) ⊗ Δ[n + 1] ⟶ C => φ.app d (x, q)) hu).trans
      (if_pos (e := g.app d q) (show (1 : Fin 2) = 1 from rfl))
  · rw [squareEnds, Category.assoc, lift_snd]
    ext d q
    let x : (spanMiddle : SSet.{u}).obj d := ⟨⟨((stdSimplex.objMk ⟨fun _ => 0, fun _ _ _ => le_refl _⟩,
      stdSimplex.objMk ⟨fun _ => 1, fun _ _ _ => le_refl _⟩) : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj d),
        Or.inl fun _ => rfl⟩, Or.inr fun _ => ⟨rfl, rfl⟩⟩
    refine (hval l (unitSquareVertex 0 1) x.1.1 q fun _ => ⟨rfl, rfl⟩).symm.trans ?_
    exact (congrArg (fun φ : (spanMiddle : SSet.{u}) ⊗ Δ[n + 1] ⟶ C => φ.app d (x, q)) hu).trans
      (if_neg (t := f.app d q) (show ¬((0 : Fin 2) = 1) by decide))

end InfinityCat
