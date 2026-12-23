import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalenceStrict
import Canon.Bridge.Proofs.InfinityCat.Rectification.Transformations

/-!
# Invertible transformations with equivalent ends

Two invertible transformations into a quasicategory over the nerve of a category that have the same
tracks in the base, and whose ends are naturally equivalent over the base, have naturally equivalent
starts.

## Main results

* `Published2.Links.FactorizationHomology.areNaturallyEquivalentOver_of_ends`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

noncomputable section

namespace Published2.Links.FactorizationHomology

variable {B X : SSet.{u}} [Quasicategory X] {C : Type u} [Category.{0} C] {π : X ⟶ nerve C}

/-- An invertible transformation followed by a natural equivalence over the base is one with the
same tracks in the base. -/
theorem exists_transformation_end {e f : B ⟶ X} (h : AreNaturallyEquivalentOver π e f)
    (H : B ⊗ Δ[1] ⟶ X) (h₁ : ι₁ ≫ H = e) (hH : IsInvertibleTransformation H) :
    ∃ K : B ⊗ Δ[1] ⟶ X, ι₀ ≫ K = ι₀ ≫ H ∧ ι₁ ≫ K = f ∧ IsInvertibleTransformation K ∧
      ∀ v, π.app _ (track K v) = π.app _ (track H v) := by
  obtain ⟨L, k₀, k₁, hLπ, hL⟩ := h.exists_invertibleTransformation
  obtain ⟨G, hG₀, hG₂, hG⟩ := exists_triangle (i := 1) (r := 0) (c := 2) (k := 0) (j := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) hL hH (fun Δ x =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app k₀ Δ) x).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ Δ) x).symm)
  refine ⟨_, ?_, ?_, hG, fun v => ?_⟩
  · rw [← hG₂, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ G) (cylinderEnd_comp_whiskerLeft_δ rfl)
  · rw [← k₁, ← hG₀, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ G) (cylinderEnd_comp_whiskerLeft_δ rfl)
  let t : (nerve C) _⦋2⦌ := π.app _ (G.app (op ⦋2⦌)
    (B.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op v, stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)))
  have ht : ∀ a, (nerve C).δ a t =
      π.app _ (track (B ◁ SSet.stdSimplex.map (SimplexCategory.δ a) ≫ G) v) := fun a => by
    rw [← δ_naturality_apply, δ_triangle]
  have hdeg : (nerve C).δ 0 t = (nerve C).σ 0 (π.app _ (e.app _ v)) := by
    rw [ht, hG₀]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hLπ (op ⦋1⦌)) _).trans ?_
    exact σ_naturality_apply (e ≫ π) 0 v
  rw [← ht 1, ← Rectification.nerve_δ_two_eq_δ_one hdeg, ht, hG₂]

/-- Invertible transformations with one end and the same tracks in the base have naturally
equivalent starts over it. -/
theorem areNaturallyEquivalentOver_of_end {f f' : B ⟶ X} (H H' : B ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ H = f) (h₀' : ι₀ ≫ H' = f') (h₁ : ι₁ ≫ H = ι₁ ≫ H')
    (hH : IsInvertibleTransformation H) (hH' : IsInvertibleTransformation H')
    (hv : ∀ v, π.app _ (track H v) = π.app _ (track H' v)) :
    AreNaturallyEquivalentOver π f f' := by
  obtain ⟨G, hG₀, hG₁, hG⟩ := exists_triangle (i := 2) (r := 0) (c := 1) (k := 0) (j := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) hH' hH (fun Δ x =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ Δ) x).symm)
  let K := B ◁ SSet.stdSimplex.map (SimplexCategory.δ 2) ≫ G
  have e₀ : ι₀ ≫ K = f := by
    rw [← h₀, ← hG₁, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ G) (cylinderEnd_comp_whiskerLeft_δ rfl)
  have e₁ : ι₁ ≫ K = f' := by
    rw [← h₀', ← hG₀, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ G) (cylinderEnd_comp_whiskerLeft_δ rfl)
  have := innerFibration_of_quasicategory_nerve π
  refine areNaturallyEquivalentOver_of_transformation K e₀ e₁ ?_ hG
  refine nerve_cylinder_ext_start _ _ (by rw [← Category.assoc, e₀]) fun v => ?_
  let t : (nerve C) _⦋2⦌ := π.app _ (G.app (op ⦋2⦌)
    (B.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op v, stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)))
  have ht : ∀ a, (nerve C).δ a t =
      π.app _ (track (B ◁ SSet.stdSimplex.map (SimplexCategory.δ a) ≫ G) v) := fun a => by
    rw [← δ_naturality_apply, δ_triangle]
  obtain ⟨x₀, x₁, x₂, φ, ψ, hm⟩ := ComposableArrows.mk₂_surjective t
  have : IsIso ψ := isIso_hom_of_isEquivalenceEdge
    (isEquivalenceEdge_mk'_app ((isInvertibleTransformation_iff_edges H').1 hH' v) π)
    (show π.app _ (track H' v) = _ by rw [← hG₀, ← ht, hm, nerve.δ₀_mk₂_eq])
  have e₂ : (nerve C).δ 1 t = (nerve C).δ 0 t := by
    rw [ht, hG₁, ht, hG₀]
    exact hv v
  have h0 : π.app _ (track K v) = ComposableArrows.mk₁ φ := by
    refine (ht 2).symm.trans ?_
    rw [hm, nerve.δ₂_mk₂_eq]
  rw [hm, nerve.δ₁_mk₂_eq, nerve.δ₀_mk₂_eq] at e₂
  obtain ⟨rfl, _, hφ⟩ := (mk₁_eq_mk₁_iff (φ ≫ ψ) ψ).1 e₂
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hφ
  have h : φ = 𝟙 x₀ := (cancel_mono ψ).1 (hφ.trans (Category.id_comp ψ).symm)
  subst h
  have h' := h0.trans (nerve.σ₀_mk₀_eq x₀).symm
  refine h'.trans (congrArg ((nerve C).σ 0) ?_)
  refine (δ_comp_σ_succ_apply (S := nerve C) (i := (0 : Fin 1)) _).symm.trans
    ((congrArg ((nerve C).δ 1) h'.symm).trans ?_)
  have hK₀ : K.app _ (v, stdSimplex.const 1 0 _) = f.app (op ⦋0⦌) v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e₀ _) v
  refine Eq.trans ?_ (congrArg (π.app _) hK₀)
  refine (δ_naturality_apply π 1 _).symm.trans (congrArg (π.app _) ?_)
  refine (δ_naturality_apply K 1 _).symm.trans (congrArg (K.app _) (Prod.ext ?_ ?_))
  · exact δ_comp_σ_succ_apply (i := (0 : Fin 1)) v
  · exact stdSimplex.ext _ _ fun m => by fin_cases m; rfl

/-- **Invertible transformations with equivalent ends** and the same tracks in the base have
naturally equivalent starts over it. -/
theorem areNaturallyEquivalentOver_of_ends {f f' : B ⟶ X} (H H' : B ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ H = f) (h₀' : ι₀ ≫ H' = f')
    (h : AreNaturallyEquivalentOver π (ι₁ ≫ H) (ι₁ ≫ H'))
    (hH : IsInvertibleTransformation H) (hH' : IsInvertibleTransformation H')
    (hv : ∀ v, π.app _ (track H v) = π.app _ (track H' v)) :
    AreNaturallyEquivalentOver π f f' := by
  obtain ⟨K, k₀, k₁, hK, hKv⟩ := exists_transformation_end h H rfl hH
  exact areNaturallyEquivalentOver_of_end K H' (k₀.trans h₀) h₀' k₁ hK hH'
    fun v => (hKv v).trans (hv v)

end Published2.Links.FactorizationHomology
