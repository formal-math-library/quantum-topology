import Canon.Lemmas.InfinityCat.CartesianBaseChange
import Canon.Lemmas.InfinityCat.CartesianFactor
import Canon.Lemmas.InfinityCat.Stable.Additive.IsoSquare
import Canon.Lemmas.InfinityCat.Stable.DegenerateSquare

/-!
# Cartesian sides of squares with equivalent top edges

In a coCartesian fibration over the nerve of a category, two squares over one square of the base
whose top edges are joined by invertible vertical edges have Cartesian bottom edges together,
when the sides out of the top edges are coCartesian.

## Main results

* `InfinityCat.IsCoCartesianFibration.isCartesianEdge_of_square_of_top`,
  `InfinityCat.IsCoCartesianFibration.isCartesianEdge_of_square_of_corner`.
* `InfinityCat.IsCartesianEdge.of_isPullback`: Cartesian edges under base change.
-/

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

/-- In a pullback square of simplicial sets, an edge of the corner whose image is Cartesian for
the right-hand map is Cartesian for the left-hand map. -/
theorem IsCartesianEdge.of_isPullback {X' X S' S : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'}
    {p : X ⟶ S} {g : S' ⟶ S} (sq : IsPullback t p' p g) {e : X' _⦋1⦌}
    (he : SSet.IsCartesianEdge p (t.app _ e)) : SSet.IsCartesianEdge p' e := by
  intro n σ τ hσ ⟨w⟩
  obtain ⟨⟨l⟩⟩ := he n (σ ≫ t) (τ ≫ g) (by rw [← hσ]; rfl)
    ⟨by rw [Category.assoc, sq.w, reassoc_of% w]⟩
  refine ⟨⟨⟨sq.lift l.l τ l.fac_right, ?_, sq.lift_snd _ _ _⟩⟩⟩
  apply sq.hom_ext
  · rw [Category.assoc, sq.lift_fst, l.fac_left]
  · rw [Category.assoc, sq.lift_snd, w]

variable {D : Type u} [Category.{v} D]

/-- Squares of a nerve with the same sides are equal. -/
theorem nerve_square_ext {F G : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ nerve D}
    (h₁ : F.app _ (unitSquareEdge 0 0 1 0).edge = G.app _ (unitSquareEdge 0 0 1 0).edge)
    (h₂ : F.app _ (unitSquareEdge 1 0 1 1).edge = G.app _ (unitSquareEdge 1 0 1 1).edge)
    (h₃ : F.app _ (unitSquareEdge 0 0 0 1).edge = G.app _ (unitSquareEdge 0 0 0 1).edge)
    (h₄ : F.app _ (unitSquareEdge 0 1 1 1).edge = G.app _ (unitSquareEdge 0 1 1 1).edge) :
    F = G := by
  refine squareTriangle_hom_ext fun i => ?_
  match i with
  | 0 =>
    rw [(squareTriangle_eq F).2, (squareTriangle_eq G).2]
    exact nerve_ext_two
      (((unitSquareTriangle 1 0).map F).d₂.trans (h₁.trans ((unitSquareTriangle 1 0).map G).d₂.symm))
      (((unitSquareTriangle 1 0).map F).d₀.trans (h₂.trans ((unitSquareTriangle 1 0).map G).d₀.symm))
  | 1 =>
    rw [(squareTriangle_eq F).1, (squareTriangle_eq G).1]
    exact nerve_ext_two
      (((unitSquareTriangle 0 1).map F).d₂.trans (h₃.trans ((unitSquareTriangle 0 1).map G).d₂.symm))
      (((unitSquareTriangle 0 1).map F).d₀.trans (h₄.trans ((unitSquareTriangle 0 1).map G).d₀.symm))

variable {X : SSet.{max u v}} {q : X ⟶ nerve D}

/-- **Squares over one square with equivalent top edges** have Cartesian bottom edges together,
when their sides out of the top edges are coCartesian. -/
theorem IsCoCartesianFibration.isCartesianEdge_of_square_of_top (hq : IsCoCartesianFibration q)
    [Quasicategory X] {z z' : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ X} (hz : z' ≫ q = z ≫ q)
    (θ : Edge (z.app _ (unitSquareVertex 0 0)) (z'.app _ (unitSquareVertex 0 0)))
    (ν : Edge (z.app _ (unitSquareVertex 0 1)) (z'.app _ (unitSquareVertex 0 1)))
    (hθ : IsCoCartesianEdge q θ.edge) (hν : IsCoCartesianEdge q ν.edge)
    (hθq : q.app _ θ.edge = (nerve D).σ 0 (q.app _ (z.app _ (unitSquareVertex 0 0))))
    (hνq : q.app _ ν.edge = (nerve D).σ 0 (q.app _ (z.app _ (unitSquareVertex 0 1))))
    (h : HomotopyCategory.homMk ((unitSquareEdge 0 0 0 1).map z).toTruncated ≫
        HomotopyCategory.homMk ν.toTruncated = HomotopyCategory.homMk θ.toTruncated ≫
        HomotopyCategory.homMk ((unitSquareEdge 0 0 0 1).map z').toTruncated)
    (h₀ : IsCoCartesianEdge q (z.app _ (unitSquareEdge 0 0 1 0).edge))
    (h₁ : IsCoCartesianEdge q (z.app _ (unitSquareEdge 0 1 1 1).edge))
    (h₀' : IsCoCartesianEdge q (z'.app _ (unitSquareEdge 0 0 1 0).edge))
    (h₁' : IsCoCartesianEdge q (z'.app _ (unitSquareEdge 0 1 1 1).edge))
    (he : SSet.IsCartesianEdge q (z'.app _ (unitSquareEdge 1 0 1 1).edge)) :
    SSet.IsCartesianEdge q (z.app _ (unitSquareEdge 1 0 1 1).edge) := by
  have := hq.1
  obtain ⟨g, g₁, g₂, g₃, g₄⟩ := exists_square_of_homMk_eq _ ν θ _ h
  let i : (Δ[1] : SSet.{max u v}) ⟶ Δ[1] ⊗ Δ[1] :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)
  have : Mono i := SplitMono.mono ⟨snd _ _, lift_snd _ _⟩
  have hi : SSet.yonedaEquiv i = (unitSquareEdge 0 0 0 1).edge :=
    Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
  have hι₀ : SSet.yonedaEquiv (ι₀ : (Δ[1] : SSet.{max u v}) ⟶ Δ[1] ⊗ Δ[1]) =
      (unitSquareEdge 0 0 1 0).edge :=
    Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
  -- the chosen edges lie over the constant homotopy
  have hgq : g ≫ q = i ▷ Δ[1] ≫ fst _ _ ≫ z ≫ q := by
    rw [whiskerRight_fst_assoc]
    have key : ∀ (a b c d : Fin 2) (hab : a ≤ c) (hbd : b ≤ d),
        (fst Δ[1] Δ[1] ≫ i ≫ z ≫ q).app _ (unitSquareEdge a b c d hab hbd).edge =
          q.app _ (z.app _ (i.app _ (stdSimplex.edge 1 a c hab))) := fun _ _ _ _ _ _ => rfl
    have hside : i.app _ (stdSimplex.edge.{max u v} 1 0 1 (by decide)) =
        (unitSquareEdge 0 0 0 1).edge :=
      Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    have hdeg : ∀ j : Fin 2, i.app _ (stdSimplex.edge.{max u v} 1 j j le_rfl) =
        ((Δ[1] : SSet.{max u v}) ⊗ Δ[1]).σ 0 (unitSquareVertex 0 j) := fun j =>
      Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    refine nerve_square_ext ?_ ?_ ?_ ?_ <;> rw [key] <;> change q.app _ (g.app _ _) = _
    · rw [g₁, hside]; rfl
    · rw [g₂, hνq, hdeg, ← σ_naturality_apply, ← σ_naturality_apply]
    · rw [g₃, hθq, hdeg, ← σ_naturality_apply, ← σ_naturality_apply]
    · rw [g₄, hside]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hz (op ⦋1⦌)) _
  have hg₀ : ι₀ ≫ g = i ≫ z := SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, hι₀, hi]
    exact g₁)
  have side : ∀ j : Fin 2, SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm j))
      (𝟙 Δ[1]) ≫ g) = g.app _ (unitSquareEdge j 0 j 1 le_rfl (Fin.zero_le _)).edge := fun j => by
    rw [SSet.yonedaEquiv_comp]
    refine congrArg (g.app _) (Prod.ext ?_ ?_) <;> refine SSet.stdSimplex.ext _ _ fun l => ?_ <;>
      fin_cases j <;> fin_cases l <;> rfl
  obtain ⟨G, hGq, hGi, hG₀, hGc⟩ := hq.exists_coCartesian_homotopy_of_mono i z
    (fst _ _ ≫ z ≫ q) g (ι₀_fst_assoc _ _) hgq hg₀ fun j => by
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
      rw [side]
      match j with
      | 0 => exact g₃.symm ▸ hθ
      | 1 => exact g₂.symm ▸ hν
  have hG₁q : (ι₁ ≫ G) ≫ q = z ≫ q := by rw [Category.assoc, hGq, ι₁_fst_assoc]
  have hzG : AreNaturallyEquivalent z (ι₁ ≫ G) := ⟨G, hG₀, rfl, fun k => by
    refine (isInvertibleEdge_iff_edge _).2 ((hGc k).isInvertibleEdge_of_base hq.1 (Edge.mk' _) ?_)
    have e : SSet.yonedaEquiv (SSet.const k : Δ[1] ⟶ (Δ[1] : SSet.{max u v}) ⊗ Δ[1]) =
        ((Δ[1] : SSet.{max u v}) ⊗ Δ[1]).σ 0 k := by
      change (Δ[1] ⊗ Δ[1] : SSet.{max u v}).map _ k = _
      rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 from Subsingleton.elim _ _]
      rfl
    change (nerve D).IsInvertibleEdge
      (q.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G)))
    rw [show q.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G)) =
        (nerve D).σ 0 ((z ≫ q).app _ k) by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hGq, lift_fst_assoc, SSet.yonedaEquiv_comp, e,
        ← σ_naturality_apply]]
    exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩⟩
  have htop : z'.app _ (unitSquareEdge 0 0 0 1).edge =
      (ι₁ ≫ G).app _ (unitSquareEdge 0 0 0 1).edge := by
    refine g₄.symm.trans ?_
    rw [← hGi, ← hi]
    change _ = SSet.yonedaEquiv (i ≫ ι₁ ≫ G)
    rw [← Category.assoc i ι₁, ← ι₁_comp, Category.assoc, SSet.yonedaEquiv_comp]
    refine congrArg ((i ▷ Δ[1] ≫ G).app _) (Prod.ext ?_ ?_) <;>
      refine SSet.stdSimplex.ext _ _ fun l => ?_ <;> fin_cases l <;> rfl
  refine IsCartesianEdge.of_areNaturallyEquivalent hq.1 hzG.symm ?_
  exact hq.isCartesianEdge_of_square (z := z') (z' := ι₁ ≫ G) (hG₁q.trans hz.symm) htop.symm
    h₀' h₁' (IsCoCartesianEdge.of_areNaturallyEquivalent hq.1 hzG h₀)
    (IsCoCartesianEdge.of_areNaturallyEquivalent hq.1 hzG h₁) he

/-- **Squares over one square with Cartesian top edges and equivalent corners** have Cartesian
bottom edges together, when their sides out of the top edges are coCartesian. -/
theorem IsCoCartesianFibration.isCartesianEdge_of_square_of_corner (hq : IsCoCartesianFibration q)
    [Quasicategory X] {z z' : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ X} (hz : z' ≫ q = z ≫ q)
    (ν : Edge (z.app _ (unitSquareVertex 0 1)) (z'.app _ (unitSquareVertex 0 1)))
    (hν : IsCoCartesianEdge q ν.edge) (hν' : SSet.IsCartesianEdge q ν.edge)
    (hνq : q.app _ ν.edge = (nerve D).σ 0 (q.app _ (z.app _ (unitSquareVertex 0 1))))
    (hc : SSet.IsCartesianEdge q (z.app _ (unitSquareEdge 0 0 0 1).edge))
    (hc' : SSet.IsCartesianEdge q (z'.app _ (unitSquareEdge 0 0 0 1).edge))
    (h₀ : IsCoCartesianEdge q (z.app _ (unitSquareEdge 0 0 1 0).edge))
    (h₁ : IsCoCartesianEdge q (z.app _ (unitSquareEdge 0 1 1 1).edge))
    (h₀' : IsCoCartesianEdge q (z'.app _ (unitSquareEdge 0 0 1 0).edge))
    (h₁' : IsCoCartesianEdge q (z'.app _ (unitSquareEdge 0 1 1 1).edge))
    (he : SSet.IsCartesianEdge q (z'.app _ (unitSquareEdge 1 0 1 1).edge)) :
    SSet.IsCartesianEdge q (z.app _ (unitSquareEdge 1 0 1 1).edge) := by
  have := hq.1
  let e := (unitSquareEdge.{max u v} 0 0 0 1).map z
  let e' := (unitSquareEdge.{max u v} 0 0 0 1).map z'
  have hee : q.app _ e'.edge = q.app _ e.edge :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hz (op ⦋1⦌)) _
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk ν.toTruncated)
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff e ν d).2 hd.symm
  have hqc : q.app _ c.simplex = (nerve D).σ 1 (q.app _ e.edge) := by
    refine nerve_ext_two ?_ ?_
    · rw [← δ_naturality_apply, c.d₂]
      exact (δ_comp_σ_succ_apply 1 _).symm
    · rw [← δ_naturality_apply, c.d₀, hνq]
      refine Eq.trans ?_ (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _).symm
      exact congrArg ((nerve D).σ 0) ((congrArg (q.app _) e.tgt_eq.symm).trans
        (δ_naturality_apply q 0 _))
  have hdq : q.app _ d.edge = q.app _ e.edge := by
    rw [← c.d₁, δ_naturality_apply, hqc]
    exact δ_comp_σ_self_apply 1 _
  have hdc : SSet.IsCartesianEdge q d.edge := by
    rw [← c.d₁]
    exact IsCartesianEdge.long_of_triangle hq.1 c.simplex (c.d₀ ▸ hν') (c.d₂ ▸ hc)
  obtain ⟨σ, hσ₀, hσ₁, hσ⟩ := IsCartesianEdge.exists_two_simplex hc' d.edge
    (d.tgt_eq.trans e'.tgt_eq.symm) ((nerve D).σ 0 (q.app _ e'.edge))
    (δ_comp_σ_self_apply 0 _) ((δ_comp_σ_succ_apply 0 _).trans (hee.trans hdq.symm))
  let θ : Edge (z.app _ (unitSquareVertex 0 0)) (z'.app _ (unitSquareVertex 0 0)) :=
    Edge.mk (X.δ 2 σ)
      ((δ_comp_δ_apply (S := X) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl σ).trans
        ((congrArg (X.δ 1) hσ₁).trans d.src_eq))
      ((δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) σ).trans
        ((congrArg (X.δ 1) hσ₀).trans e'.src_eq))
  have hθq : q.app _ θ.edge = (nerve D).σ 0 (q.app _ (z.app _ (unitSquareVertex 0 0))) := by
    change q.app _ (X.δ 2 σ) = _
    rw [δ_naturality_apply, hσ, hee]
    refine (δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) (by decide) _).trans ?_
    exact congrArg ((nerve D).σ 0) ((δ_naturality_apply q 1 _).symm.trans
      (congrArg (q.app _) e.src_eq))
  have hθ : SSet.IsCartesianEdge q θ.edge :=
    IsCartesianEdge.first_of_triangle hq.1 σ (hσ₀.symm ▸ hc') (hσ₁.symm ▸ hdc)
  refine hq.isCartesianEdge_of_square_of_top hz θ ν
    (isCoCartesianEdge_of_isInvertibleEdge hq.1 θ ((isInvertibleEdge_iff_edge θ).1
      (IsCartesianEdge.isInvertibleEdge_of_degenerate hq.1 θ hθ hθq))) hν hθq hνq
    (hd.symm.trans (HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (e₀₁ := θ) (e₁₂ := e') (e₀₂ := d) σ rfl hσ₀ hσ₁).toTruncated).symm)
    h₀ h₁ h₀' h₁' he

end InfinityCat
