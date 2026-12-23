import Canon.InfinityCat.DeltaMonoidal
import Canon.Lemmas.FactorizationHomology.OpenFamiliesSum
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.Quasicategory.NerveArrows

/-!
# Invertible transformations into the nerve of the simplex category

The simplex category has no isomorphisms but the identities.  So an invertible transformation
into its nerve is constant, and naturally equivalent maps into a monoidal infinity-category over
it are naturally equivalent over the base.

## Main results

* `FurtherTheory.eq_fst_of_isInvertibleTransformation`
* `FurtherTheory.areNaturallyEquivalentOver_nDelta`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace FurtherTheory

/-- An isomorphism in the opposite of the simplex category is an identity. -/
theorem mk₁_eq_σ_of_isIso {x y : (DeltaN.{u} 1)ᵒᵖ} (f : x ⟶ y) [IsIso f] :
    ComposableArrows.mk₁ f = (NDelta.{u} 1).σ 0 (nerveEquiv.symm x) := by
  obtain ⟨⟨I⟩⟩ := x
  obtain ⟨⟨J⟩⟩ := y
  have h0 : IsIso (f.unop 0) :=
    ⟨(inv f).unop 0, congrFun (congrArg Quiver.Hom.unop (IsIso.inv_hom_id f)) 0,
      congrFun (congrArg Quiver.Hom.unop (IsIso.hom_inv_id f)) 0⟩
  obtain rfl : I = J := funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact SimplexCategory.ext (le_antisymm (SimplexCategory.len_le_of_epi (f.unop 0))
      (SimplexCategory.len_le_of_mono (f.unop 0)))
  obtain rfl : f = 𝟙 _ := Quiver.Hom.unop_inj (funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact SimplexCategory.eq_id_of_isIso (f.unop 0))
  exact (nerve.σ₀_mk₀_eq _).symm

/-- An invertible transformation into the nerve of the simplex category is constant. -/
theorem eq_fst_of_isInvertibleTransformation {K : SSet.{u}} {H : K ⊗ Δ[1] ⟶ NDelta.{u} 1}
    (hH : IsInvertibleTransformation H) : H = fst _ _ ≫ ι₀ ≫ H := by
  have hc : ∀ k : K _⦋0⦌, ∃ z, H.app _ (K.σ 0 k, stdSimplex.edge 1 0 1 (Fin.zero_le 1)) =
      (NDelta.{u} 1).σ 0 z := fun k => by
    have e : SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H) =
        H.app _ (K.σ 0 k, stdSimplex.edge 1 0 1 (Fin.zero_le 1)) := by
      rw [SSet.yonedaEquiv_comp]
      refine congrArg (H.app _) (Prod.ext ?_ ?_)
      · exact congrArg (fun g : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => K.map g.op k)
          (Subsingleton.elim _ _)
      · exact stdSimplex.objEquiv.injective
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)))
    rw [← e]
    obtain ⟨x, y, f, hf⟩ :=
      ComposableArrows.mk₁_surjective (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H))
    have : IsIso f := (isInvertibleEdge_nerve_mk_iff f).1 (hf ▸ hH k)
    exact ⟨_, hf.trans (mk₁_eq_σ_of_isIso f)⟩
  have h0 : ∀ α : K _⦋1⦌, (fst K Δ[1] ≫ ι₀ ≫ H).app _ (α, stdSimplex.edge 1 0 0 le_rfl) =
      H.app _ (α, stdSimplex.edge 1 0 0 le_rfl) := fun α => by
    change H.app _ ((ι₀ : K ⟶ K ⊗ Δ[1]).app _ α) = _
    exact congrArg (H.app _) (Prod.ext rfl (stdSimplex.const_app_one 0 α))
  have h01 : ∀ α : K _⦋1⦌, H.app _ (α, stdSimplex.edge 1 0 1 (Fin.zero_le 1)) =
      H.app _ (α, stdSimplex.edge 1 0 0 le_rfl) := fun α => by
    obtain ⟨z, hz⟩ := hc (K.δ 0 α)
    let T : (K ⊗ Δ[1] : SSet.{u}) _⦋2⦌ :=
      (K.σ 1 α, stdSimplex.triangle 0 0 1 le_rfl (Fin.zero_le 1))
    have d0 : (NDelta.{u} 1).δ 0 (H.app _ T) = (NDelta.{u} 1).σ 0 z := by
      rw [← δ_naturality_apply, ← hz]
      exact congrArg (H.app _) (Prod.ext (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl α)
        (stdSimplex.δ_zero_triangle (n := 1) 0 0 1 le_rfl (Fin.zero_le 1)))
    have h := nerve.δ_one_eq_δ_two_of_δ_zero_eq_σ (H.app _ T) z d0
    exact (congrArg (H.app _) (Prod.ext (δ_comp_σ_self_apply 1 α)
      (stdSimplex.δ_one_triangle (n := 1) 0 0 1 le_rfl (Fin.zero_le 1)))).symm.trans
      (((δ_naturality_apply H 1 T).trans
        (h.trans (δ_naturality_apply H 2 T).symm)).trans (congrArg (H.app _)
          (Prod.ext (δ_comp_σ_succ_apply 1 α)
            (stdSimplex.δ_two_triangle (n := 1) 0 0 1 le_rfl (Fin.zero_le 1)))))
  have h11 : ∀ α : K _⦋1⦌, H.app _ (α, stdSimplex.edge 1 0 1 (Fin.zero_le 1)) =
      H.app _ (α, stdSimplex.edge 1 1 1 le_rfl) := fun α => by
    obtain ⟨z, hz⟩ := hc (K.δ 1 α)
    let T : (K ⊗ Δ[1] : SSet.{u}) _⦋2⦌ :=
      (K.σ 0 α, stdSimplex.triangle 0 1 1 (Fin.zero_le 1) le_rfl)
    have d2 : (NDelta.{u} 1).δ 2 (H.app _ T) = (NDelta.{u} 1).σ 0 z := by
      rw [← δ_naturality_apply, ← hz]
      exact congrArg (H.app _) (Prod.ext
        (δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) (by decide) α)
        (stdSimplex.δ_two_triangle (n := 1) 0 1 1 (Fin.zero_le 1) le_rfl))
    have h := nerve.δ_one_eq_δ_zero_of_δ_two_eq_σ (H.app _ T) z d2
    exact (congrArg (H.app _) (Prod.ext (δ_comp_σ_succ_apply 0 α)
      (stdSimplex.δ_one_triangle (n := 1) 0 1 1 (Fin.zero_le 1) le_rfl))).symm.trans
      (((δ_naturality_apply H 1 T).trans
        (h.trans (δ_naturality_apply H 0 T).symm)).trans (congrArg (H.app _)
          (Prod.ext (δ_comp_σ_self_apply 0 α)
            (stdSimplex.δ_zero_triangle (n := 1) 0 1 1 (Fin.zero_le 1) le_rfl))))
  have he : ∀ v : (K ⊗ Δ[1] : SSet.{u}) _⦋1⦌, H.app _ v = (fst _ _ ≫ ι₀ ≫ H).app _ v := by
    rintro ⟨α, t⟩
    rw [stdSimplex.eq_edge t]
    have key : ∀ (p q : Fin 2) (hpq : p ≤ q),
        H.app _ (α, stdSimplex.edge 1 p q hpq) =
          H.app _ (α, stdSimplex.edge 1 0 0 le_rfl) := by
      intro p q hpq
      fin_cases p <;> fin_cases q
      exacts [rfl, h01 α, absurd hpq (by decide), (h11 α).symm.trans (h01 α)]
    exact (key _ _ _).trans (h0 α).symm
  refine nerve.hom_ext_of_edges (fun v => ?_) he
  have h := congrArg ((NDelta.{u} 1).δ 1) ((σ_naturality_apply H 0 v).symm.trans
    ((he _).trans (σ_naturality_apply (fst K Δ[1] ≫ ι₀ ≫ H) 0 v)))
  exact ((δ_comp_σ_succ_apply 0 _).symm.trans h).trans (δ_comp_σ_succ_apply 0 _)

/-- Naturally equivalent maps into an infinity-category fibred over the nerve of the simplex
category are naturally equivalent over it. -/
theorem areNaturallyEquivalentOver_nDelta {K E : SSet.{u}} {q : E ⟶ NDelta.{u} 1}
    [InnerFibration q] {F G : K ⟶ E} (h : AreNaturallyEquivalent F G) :
    AreNaturallyEquivalentOver q F G := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  refine areNaturallyEquivalentOver_of_transformation H h₀ h₁ ?_ hH
  have e := eq_fst_of_isInvertibleTransformation (H := H ≫ q) fun k => by
    refine isInvertibleEdge_of_edge_eq ?_ ((hH k).map q)
    exact ((congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans
      (SSet.yonedaEquiv_comp _ _)).symm
  rw [e, reassoc_of% h₀]

end FurtherTheory
