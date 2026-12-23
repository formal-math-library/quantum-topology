import Canon.Lemmas.InfinityCat.Stable.FunctorCofibres
import Canon.Lemmas.InfinityCat.Stable.SuspensionSource

/-!
# Cofibre squares and their upper edges

A cofibre square is a pushout square with zero lower left corner.  In a quasicategory with a zero
object in which every edge is the upper edge of one, taking the upper edge is a trivial fibration
from the full part of cofibre squares to the edges (Lurie, *Higher algebra*, Remark 1.1.1.7), and
every span with zero lower left corner is the span of one.

## Main definitions and results

* `InfinityCat.squareUpperSide`, `InfinityCat.squareRightSide`: the two edges as maps to the
  square.
* `InfinityCat.hasLiftingProperty_upperSide`: the trivial fibration.
* `InfinityCat.exists_cofiberSquare_of_span`: cofibre squares on spans.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

/-- The upper side of the square. -/
def squareUpperSide : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0))

/-- The right side of the square. -/
def squareRightSide : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)

instance : Mono squareUpperSide.{u} := (SplitMono.mk (fst _ _) (lift_fst _ _)).mono

instance : Mono squareRightSide.{u} := (SplitMono.mk (snd _ _) (lift_snd _ _)).mono

/-- The simplices of the span with second coordinate `0`. -/
def spanUpperSide : (squareSpan.{u} : SSet.{u}).Subcomplex where
  obj _ := {x | ∀ l, stdSimplex.asOrderHom x.1.2 l = 0}
  map φ _ hx := fun l => hx (φ.unop.toOrderHom l)

/-- The upper side, inside the span. -/
def toSpanUpperSide : (Δ[1] : SSet.{u}) ⟶ (spanUpperSide.{u} : SSet.{u}) :=
  Subcomplex.lift (Subcomplex.lift squareUpperSide (by
    rintro d _ ⟨x, rfl⟩
    exact Or.inr fun _ => rfl)) (by
    rintro d _ ⟨x, rfl⟩ l
    rfl)

/-- The upper side of the span is the upper side of the square. -/
theorem spanUpperSide_ι_comp :
    spanUpperSide.{u}.ι ≫ squareSpan.ι =
      spanUpperSide.ι ≫ squareSpan.ι ≫ fst _ _ ≫ squareUpperSide := by
  ext d x
  · rfl
  · exact SSet.stdSimplex.ext _ _ fun l => x.2 l

variable {T : SSet.{u}}

/-- A family of squares, read on the upper side of the span. -/
theorem uncurry_spanUpperSide {Q : SSet.{u}} (g : Q ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj T) :
    spanUpperSide.ι ▷ Q ≫ squareSpan.ι ▷ Q ≫ MonoidalClosed.uncurry g =
      (spanUpperSide.ι ≫ squareSpan.ι ≫ fst _ _) ▷ Q ≫
        MonoidalClosed.uncurry (g ≫ (MonoidalClosed.pre squareUpperSide).app T) := by
  rw [uncurry_comp_pre, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    spanUpperSide_ι_comp]
  simp only [Category.assoc]

variable [Quasicategory T]

/-- A cofibre square is initial over its upper edge among families of cofibre squares. -/
theorem isInitialOver_upperSide
    (x : (fullSubcomplex _ {F | IsCoexactTriangle T F} : SSet.{u}) _⦋0⦌) :
    IsInitialOver ((fullSubcomplex ((ihom (Δ[1] ⊗ Δ[1])).obj T) {F | IsCoexactTriangle T F}).ι ≫
      (MonoidalClosed.pre squareUpperSide).app T) x := by
  intro n σ t w _
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let Q := fullSubcomplex ((ihom (Δ[1] ⊗ Δ[1])).obj T) {F | IsCoexactTriangle T F}
  let σ' : (D : SSet.{u}) ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj T := σ ≫ Q.ι
  have hmem : ∀ y : (D : SSet.{u}) _⦋0⦌, IsCoexactTriangle T (σ'.app _ y) := fun y =>
    (vertex_mem_fullSubcomplex_iff (P := {F | IsCoexactTriangle T F}) _).1 (σ.app _ y).2
  obtain ⟨f₀, h₀₁, h₀₂⟩ := exists_uncurried_pair (S := spanUpperSide.{u}) D
    (σ' ≫ (MonoidalClosed.pre squareSpan.ι).app T)
    (MonoidalClosed.curry
      ((spanUpperSide.ι ≫ squareSpan.ι ≫ fst _ _) ▷ Δ[n + 1] ≫ MonoidalClosed.uncurry t)) (by
      refine MonoidalClosed.uncurry_injective ?_
      rw [uncurry_comp_pre, uncurry_comp_pre, uncurry_spanUpperSide,
        show σ' ≫ (MonoidalClosed.pre squareUpperSide).app T = D.ι ≫ t from
          (Category.assoc _ _ _).trans w,
        MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_curry, ← whisker_exchange_assoc])
  have hD : ∀ v : (Δ[n + 1] : SSet.{u}) _⦋0⦌, v ∈ D.obj (op ⦋0⦌) :=
    fun v => by simp [D, boundary_obj_eq_univ]
  obtain ⟨F, hF, -⟩ := SSet.EdgeExtension.exists_lift_of_boundaries
    (stdSimplex.isTerminalObj₀.from T) (A := spanUpperSide.unionProd D)
    (fun v => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hD _)))
    f₀ (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    fun m b _ hb a _ ha => by
      obtain ⟨-, hbS⟩ := not_or.1 fun e => hb ((Subcomplex.mem_unionProd_iff spanUpperSide D b).2 e)
      let e : ⦋0⦌ ⟶ ⦋m + 1⦌ := SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)
      let v : (squareSpan.{u} : SSet.{u}) _⦋0⦌ := (squareSpan.{u} : SSet.{u}).map e.op b.1
      let y : (D : SSet.{u}) _⦋0⦌ := ⟨(Δ[n + 1] : SSet.{u}).map e.op b.2, hD _⟩
      have hv : v.1 = unitSquareVertex 0 1 := by
        obtain ⟨i, hi⟩ := not_forall.1 hbS
        have h₁ : stdSimplex.asOrderHom b.1.1.1 (Fin.last _) = 0 :=
          b.1.2.elim (fun h => h _) fun h => absurd (h i) hi
        have h₂ : stdSimplex.asOrderHom b.1.1.2 (Fin.last _) = 1 :=
          (by decide : ∀ c c' : Fin 2, c ≠ 0 → c ≤ c' → c' = 1) _ _ hi
            ((stdSimplex.asOrderHom b.1.1.2).monotone (Fin.le_last i))
        exact Prod.ext (SSet.stdSimplex.ext _ _ fun _ => h₁) (SSet.stdSimplex.ext _ _ fun _ => h₂)
      have hval : a.app _ (boundaryVertex m (Fin.last _)) =
          (homOfVertex (σ'.app _ y)).app _ v.1 := by
        refine (ha _).trans ((congrArg (fun φ => φ.app _ ((v, y) :
          ((squareSpan : SSet.{u}) ⊗ (D : SSet.{u})) _⦋0⦌)) h₀₁).trans ?_)
        rw [uncurry_comp_pre, homOfVertex_app_eq]
        exact congrArg (fun z => (MonoidalClosed.uncurry σ').app _ z)
          (Prod.ext rfl (SSet.const_app_vertex y v.1).symm)
      have hz : IsZeroVertex T (a.app _ (boundaryVertex m (Fin.last _))) := by
        rw [hval, hv]
        exact (hmem y).1
      obtain ⟨τ, hτ⟩ := (isStronglyFinal_iff_isHomTerminal _).2 hz.2 m a rfl
      exact ⟨τ, hτ, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨e₁, e₂⟩ := lift_of_uncurried_extension h₀₁ h₀₂ hF
  obtain ⟨f, h₁, h₂⟩ := exists_uncurried_pair (S := squareSpan) D σ' (MonoidalClosed.curry F)
    e₁.symm
  obtain ⟨G, hG⟩ := isInitialExtension_iff_unionProd.1
    ((isPushoutSquare_iff_isInitialExtension _).1 (hmem (boundaryVertex n 0)).2) n f
    ((homVertexEquiv_symm_app_of_unionProd h₁ _).trans rfl)
  obtain ⟨g₁, g₂⟩ := lift_of_uncurried_extension h₁ h₂ hG
  have hrange : Subcomplex.range (MonoidalClosed.curry G) ≤ Q :=
    range_le_fullSubcomplex (P := {F | IsCoexactTriangle T F}) (MonoidalClosed.curry G) fun v => by
      have h := congrArg (fun φ => φ.app _ ⟨v, hD v⟩) g₁
      exact h.symm ▸ hmem ⟨v, hD v⟩
  refine ⟨Subcomplex.lift _ hrange, ?_, ?_⟩
  · rw [← cancel_mono Q.ι, Category.assoc, Subcomplex.lift_ι, g₁]
  · rw [Subcomplex.lift_ι_assoc]
    have hf := congrArg MonoidalClosed.uncurry
      ((congrArg (· ≫ (MonoidalClosed.pre spanUpperSide.ι).app T) g₂).trans e₂)
    rw [uncurry_comp_pre, uncurry_comp_pre, uncurry_spanUpperSide,
      MonoidalClosed.uncurry_curry] at hf
    refine MonoidalClosed.uncurry_injective ?_
    have := congrArg (toSpanUpperSide ▷ (Δ[n + 1] : SSet.{u}) ≫ ·) hf
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      show toSpanUpperSide.{u} ≫ spanUpperSide.ι ≫ squareSpan.ι ≫ fst _ _ = 𝟙 _ from rfl,
      id_whiskerRight, Category.id_comp, Category.id_comp] at this
    exact this

omit [Quasicategory T] in
/-- Every edge is the upper edge of a cofibre square, as a vertex of the full part. -/
theorem exists_cofiberSquare_over (hcof : ∀ {x'' x : T _⦋0⦌} (g : Edge x'' x),
      ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ T, z.app _ (unitSquareEdge 0 0 1 0).edge = g.edge ∧
        IsZeroVertex T (z.app _ (unitSquareVertex 0 1)) ∧
        IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (c : ((ihom (Δ[1] : SSet.{u})).obj T) _⦋0⦌) :
    ∃ x : (fullSubcomplex _ {F | IsCoexactTriangle T F} : SSet.{u}) _⦋0⦌,
      ((fullSubcomplex ((ihom (Δ[1] ⊗ Δ[1])).obj T) {F | IsCoexactTriangle T F}).ι ≫
        (MonoidalClosed.pre squareUpperSide).app T).app _ x = c := by
  obtain ⟨φ, rfl⟩ := (homVertexEquiv (Δ[1] : SSet.{u}) T).surjective c
  obtain ⟨z, htop, hz, hpo⟩ := hcof (Edge.mk' (SSet.yonedaEquiv φ))
  have e : homOfVertex (homVertexEquiv _ T z) = z := (homVertexEquiv _ T).symm_apply_apply z
  refine ⟨⟨homVertexEquiv _ T z, (vertex_mem_fullSubcomplex_iff
    (P := {F | IsCoexactTriangle T F}) _).2 ⟨?_, ?_⟩⟩, ?_⟩
  · rw [squareCorner, e]
    exact hz
  · rw [e]
    exact hpo
  · refine (pre_app_homVertexEquiv squareUpperSide z).trans
      (congrArg (homVertexEquiv _ T) (SSet.yonedaEquiv.injective ?_))
    refine Eq.trans ?_ htop
    rw [SSet.yonedaEquiv_comp]
    refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

/-- **Taking the upper edge of cofibre squares is a trivial fibration.** -/
theorem hasLiftingProperty_upperSide (hcof : ∀ {x'' x : T _⦋0⦌} (g : Edge x'' x),
      ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ T, z.app _ (unitSquareEdge 0 0 1 0).edge = g.edge ∧
        IsZeroVertex T (z.app _ (unitSquareVertex 0 1)) ∧
        IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((fullSubcomplex ((ihom (Δ[1] ⊗ Δ[1])).obj T) {F | IsCoexactTriangle T F}).ι ≫
        (MonoidalClosed.pre squareUpperSide).app T) :=
  hasLiftingProperty_boundary_of_isInitialOver isInitialOver_upperSide
    (exists_cofiberSquare_over hcof) n

/-- Every span with zero lower left corner is the span of a cofibre square. -/
theorem exists_cofiberSquare_of_span (h₀ : ∃ c, IsZeroVertex T c)
    (hcof : ∀ {x'' x : T _⦋0⦌} (g : Edge x'' x),
      ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ T, z.app _ (unitSquareEdge 0 0 1 0).edge = g.edge ∧
        IsZeroVertex T (z.app _ (unitSquareVertex 0 1)) ∧
        IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (q : (squareSpan : SSet.{u}) ⟶ T) (hq : IsZeroVertex T (q.app _ spanLowerVertex)) :
    ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ T, squareSpan.ι ≫ z = q ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  obtain ⟨c, hc⟩ := h₀
  obtain ⟨w, rfl⟩ := exists_squareSpan_extension hc.2 q
  obtain ⟨z₀, htop, hz₀, hpo⟩ := hcof ((unitSquareEdge 0 0 1 0).map w)
  obtain ⟨b, hb⟩ := exists_invertible_span (z := w) hq hz₀ htop
  obtain ⟨I⟩ := hb
  obtain ⟨x, e, ⟨J⟩, he⟩ := (isIsofibration_pre squareSpan.{u}.ι (Y := T)).2.2.2
    (homVertexEquiv _ T z₀) (homVertexEquiv _ T (squareSpan.ι ≫ w))
    (I.inv.ofEq (b.tgt_eq.trans (pre_app_homVertexEquiv _ _).symm) b.src_eq)
    ⟨(Edge.InvStruct.invStructInv I).ofEq rfl⟩
  obtain ⟨z, rfl⟩ := (homVertexEquiv _ T).surjective x
  refine ⟨z, (homVertexEquiv _ T).injective ?_,
    isPushoutSquare_of_invertible J.inv ⟨(Edge.InvStruct.invStructInv J).ofEq rfl⟩ hpo⟩
  exact (pre_app_homVertexEquiv _ _).symm.trans ((Edge.tgt_eq (e.map _)).symm.trans
    ((congrArg (((ihom _).obj T).δ 0) he).trans (Edge.tgt_eq _)))

end InfinityCat
