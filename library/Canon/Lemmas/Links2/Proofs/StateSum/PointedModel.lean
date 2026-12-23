import Canon.Lemmas.StateSum.Examples
import Canon.Published2.StateSum.Pointed
import Canon.Published2.StateSum.Weighted

/-!
# The label model of a pointed category as a state sum model

`TensorCat.Pointed.labelModel` describes the state sum of the pointed category of an abelian group
with the pivotal structure of a character by vectors, covectors and the weights of the two
tetrahedra.  These are the states, the dual states and the partition functions of the official model
`Published2.StateSum.pointedModel`, for the character of the dimensions.

## Main results

* `Published2.Links.StateSum.labelModel_Wp`, `Published2.Links.StateSum.labelModel_Wn`: the weights
  of the tetrahedra.
* `Published2.Links.StateSum.labelSum_eq_weightedSum`: the weighted sum over all labellings,
  for any model.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed
open scoped TensorProduct

universe u v

namespace Published2.Links.StateSum

/-- The weighted sum over all labellings is the official weighted sum. -/
theorem labelSum_eq_weightedSum {k : Type*} [Field k] {I V : Type*} [LT V] [DecidableEq V]
    (M : _root_.StateSum.Model k I) (d : I → k) (K : PreAbstractSimplicialComplex V)
    (P : Set (Fin 4 → V)) :
    _root_.StateSum.labelSum M d K P = Published2.StateSum.weightedSum M d K P :=
  (finsum_mem_univ _).symm

/-- The covectors of a label model are the linear forms on its vectors. -/
theorem bijective_flip_pairing {k : Type*} [Field k] {J I₀ : Type*} [Fintype I₀]
    (M : _root_.StateSum.LabelModel k J I₀) (a b c : J) :
    Function.Bijective (M.pairing a b c).flip := by
  obtain ⟨h1, h2⟩ := M.isDualPair a b c
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun φ =>
    ⟨∑ i, φ (M.B a b c i) • M.B' a b c i, LinearMap.ext fun x => ?_⟩⟩
  · rw [← h2 y]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← LinearMap.flip_apply, hy, LinearMap.zero_apply, zero_smul]
  · conv_rhs => rw [← h1 x, map_sum]
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul, smul_eq_mul,
        mul_comm]

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {c : Bicharacter G k}
  (κ : G → kˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v)

/-- The dimensions of the simple objects of the pointed category with the pivotal structure of the
character `κ`, the inverses of its values. -/
def dimensions : Multiplicative G →* kˣ where
  toFun g := (κ g.toAdd)⁻¹
  map_one' := by
    have h := hκ 0 0
    rw [add_zero, left_eq_mul] at h
    rw [toAdd_one, h, inv_one]
  map_mul' u v := by rw [toAdd_mul, hκ, mul_inv]

open Classical in
/-- A morphism of the pointed category is given by its scalar if the degrees of its source and its
target agree, and is zero otherwise. -/
noncomputable def scalarEquiv (a b d : G) : ((⟨b⟩ : Pointed c) ⟶ ⟨a⟩ ⊗ ⟨d⟩) ≃ₗ[k]
    (PLift (Multiplicative.ofAdd b = .ofAdd a * .ofAdd d) → k) where
  toFun x _ := scalar x
  invFun φ := if h : b = a + d then ofScalar (φ ⟨congrArg Multiplicative.ofAdd h⟩) h else 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    dsimp only
    split_ifs with h
    exacts [rfl, hom_ext (scalar_eq_zero x h).symm]
  right_inv φ := funext fun h => by
    have h' : b = a + d := congrArg Multiplicative.toAdd h.down
    dsimp only
    rw [dif_pos h']
    rfl

/-- The vectors of the label model are the states of the official model. -/
noncomputable def stateEquiv (a b d : G) : (labelModel c κ hκ).X a b d ≃ₗ[k]
    (Published2.StateSum.pointedModel (dimensions κ hκ)).H (.ofAdd a) (.ofAdd b) (.ofAdd d) :=
  scalarEquiv a b d

/-- The covectors of the label model are the dual states of the official model. -/
noncomputable def dualStateEquiv (a b d : G) : (labelModel c κ hκ).Y a b d ≃ₗ[k] Module.Dual k
    ((Published2.StateSum.pointedModel (dimensions κ hκ)).H (.ofAdd a) (.ofAdd b) (.ofAdd d)) :=
  (LinearEquiv.ofBijective _ (bijective_flip_pairing (labelModel c κ hκ) a b d)).trans
    (stateEquiv κ hκ a b d).symm.dualMap

/-- The value of a dual state at a state is the pairing of the label model. -/
theorem dualStateEquiv_apply {a b d : G} (y : (labelModel c κ hκ).Y a b d)
    (x : (labelModel c κ hκ).X a b d) :
    dualStateEquiv κ hκ a b d y (stateEquiv κ hκ a b d x) =
      (labelModel c κ hκ).pairing a b d x y :=
  congrArg (fun x => (labelModel c κ hκ).pairing a b d x y)
    ((stateEquiv κ hκ a b d).symm_apply_apply x)

/-- The weights of the labels are the dimensions. -/
theorem labelModel_d (g : G) : (labelModel c κ hκ).d g = dimensions κ hκ (.ofAdd g) :=
  (scalarTraceForm_pivotalOfCharacter κ hκ (𝟙 (⟨g⟩ : Pointed c))).trans (mul_one _)

/-- The sum of the values of a state is its scalar. -/
theorem sum_scalarEquiv {a b d : G} [Fintype (PLift (Multiplicative.ofAdd b = .ofAdd a * .ofAdd d))]
    (x : (⟨b⟩ : Pointed c) ⟶ ⟨a⟩ ⊗ ⟨d⟩) : ∑ h, scalarEquiv a b d x h = scalar x := by
  by_cases h : b = a + d
  · have : Unique (PLift (Multiplicative.ofAdd b = .ofAdd a * .ofAdd d)) :=
      ⟨⟨⟨congrArg Multiplicative.ofAdd h⟩⟩, fun _ => rfl⟩
    rw [Fintype.sum_unique]
    rfl
  · rw [scalar_eq_zero x h]
    exact Finset.sum_eq_zero fun h' _ => absurd (congrArg Multiplicative.toAdd h'.down) h

/-- The value of a dual state at the state with the scalar one. -/
theorem dualStateEquiv_one {a b d : G} (y : (⟨a⟩ : Pointed c) ⊗ ⟨d⟩ ⟶ ⟨b⟩) :
    dualStateEquiv κ hκ a b d y
      (1 : PLift (Multiplicative.ofAdd b = .ofAdd a * .ofAdd d) → k) = (κ b : k)⁻¹ * scalar y := by
  refine (scalarTraceForm_pivotalOfCharacter κ hκ ((scalarEquiv a b d).symm 1 ≫ y)).trans ?_
  rw [Units.val_inv_eq_inv_val, scalar_comp]
  by_cases h : b = a + d
  · have h1 : scalar ((scalarEquiv (c := c) a b d).symm 1) = 1 :=
      congrFun ((scalarEquiv (c := c) a b d).apply_symm_apply 1) ⟨congrArg Multiplicative.ofAdd h⟩
    rw [h1, one_mul]
  · rw [scalar_eq_zero y (Ne.symm h), mul_zero]

open Classical in
/-- The value of the partition function of a positive tetrahedron of the official model, for given
states and dual states of its faces. -/
theorem dualDistrib_pos {H : Type u} [Group H] (χ : H →* kˣ) {a b c d e f : H}
    (x : PLift (f = d * b) → k) (y : PLift (b = c * a) → k)
    (φ : Module.Dual k (PLift (e = d * c) → k)) (ψ : Module.Dual k (PLift (f = e * a) → k)) :
    TensorProduct.dualDistrib k _ _ (φ ⊗ₜ[k] ψ)
        ((Published2.StateSum.pointedModel χ).pos a b c d e f (x ⊗ₜ[k] y)) =
      (χ e : k)⁻¹ * ((∑ h, x h) * (∑ h, y h) * (φ 1 * ψ 1)) := by
  have h : (Published2.StateSum.pointedModel χ).pos a b c d e f (x ⊗ₜ[k] y) =
      ((χ e)⁻¹ : kˣ) • ((∑ h, LinearMap.proj h : (PLift (f = d * b) → k) →ₗ[k] k) x *
        (∑ h, LinearMap.proj h : (PLift (b = c * a) → k) →ₗ[k] k) y) •
          ((1 : PLift (e = d * c) → k) ⊗ₜ[k] (1 : PLift (f = e * a) → k)) := rfl
  rw [h, Units.smul_def, Units.val_inv_eq_inv_val, LinearMap.sum_apply, LinearMap.sum_apply]
  exact (map_smul _ _ _).trans (congrArg _ (map_smul _ _ _))

open Classical in
/-- The value of the partition function of a negative tetrahedron of the official model, for given
states and dual states of its faces. -/
theorem dualDistrib_neg {H : Type u} [Group H] (χ : H →* kˣ) {a b c d e f : H}
    (x : PLift (e = d * c) → k) (y : PLift (f = e * a) → k)
    (φ : Module.Dual k (PLift (f = d * b) → k)) (ψ : Module.Dual k (PLift (b = c * a) → k)) :
    TensorProduct.dualDistrib k _ _ (φ ⊗ₜ[k] ψ)
        ((Published2.StateSum.pointedModel χ).neg a b c d e f (x ⊗ₜ[k] y)) =
      (χ b : k)⁻¹ * ((∑ h, x h) * (∑ h, y h) * (φ 1 * ψ 1)) := by
  have h : (Published2.StateSum.pointedModel χ).neg a b c d e f (x ⊗ₜ[k] y) =
      ((χ b)⁻¹ : kˣ) • ((∑ h, LinearMap.proj h : (PLift (e = d * c) → k) →ₗ[k] k) x *
        (∑ h, LinearMap.proj h : (PLift (f = e * a) → k) →ₗ[k] k) y) •
          ((1 : PLift (f = d * b) → k) ⊗ₜ[k] (1 : PLift (b = c * a) → k)) := rfl
  rw [h, Units.smul_def, Units.val_inv_eq_inv_val, LinearMap.sum_apply, LinearMap.sum_apply]
  exact (map_smul _ _ _).trans (congrArg _ (map_smul _ _ _))

/-- The weight of the positive tetrahedron of the label model is the value of the official partition
function at the corresponding states and dual states. -/
theorem labelModel_Wp {a b d d' e f : G} (β : (⟨f⟩ : Pointed c) ⟶ ⟨d'⟩ ⊗ ⟨b⟩)
    (δ : (⟨b⟩ : Pointed c) ⟶ ⟨d⟩ ⊗ ⟨a⟩) (α : (⟨d'⟩ : Pointed c) ⊗ ⟨d⟩ ⟶ ⟨e⟩)
    (γ : (⟨e⟩ : Pointed c) ⊗ ⟨a⟩ ⟶ ⟨f⟩) :
    (labelModel c κ hκ).Wp a b d d' e f β δ α γ = TensorProduct.dualDistrib k _ _
      (dualStateEquiv κ hκ _ _ _ α ⊗ₜ[k] dualStateEquiv κ hκ _ _ _ γ)
        ((Published2.StateSum.pointedModel (dimensions κ hκ)).pos (.ofAdd a) (.ofAdd b) (.ofAdd d)
          (.ofAdd d') (.ofAdd e) (.ofAdd f)
            (stateEquiv κ hκ _ _ _ β ⊗ₜ[k] stateEquiv κ hκ _ _ _ δ)) := by
  classical
  refine Eq.trans ?_ (dualDistrib_pos (dimensions κ hκ) (scalarEquiv d' f b β)
    (scalarEquiv d b a δ) (dualStateEquiv κ hκ _ _ _ α) (dualStateEquiv κ hκ _ _ _ γ)).symm
  rw [sum_scalarEquiv, sum_scalarEquiv]
  refine Eq.trans ?_ (congrArg₂ (fun s t => _ * (_ * (s * t))) (dualStateEquiv_one κ hκ α)
    (dualStateEquiv_one κ hκ γ)).symm
  refine (scalarTraceForm_pivotalOfCharacter κ hκ (x := (⟨f⟩ : Pointed c)) _).trans ?_
  have he : ((dimensions κ hκ (.ofAdd e) : kˣ) : k)⁻¹ * (κ e : k)⁻¹ = 1 := by
    rw [← mul_inv, ← Units.val_mul]
    simp [dimensions]
  simp only [scalar_comp, scalar_whiskerLeft, scalar_whiskerRight, scalar_associator_inv, one_mul,
    Units.val_inv_eq_inv_val]
  linear_combination -(κ f : k)⁻¹ * scalar β * scalar δ * scalar α * scalar γ * he

/-- The weight of the negative tetrahedron of the label model is the value of the official partition
function at the corresponding states and dual states. -/
theorem labelModel_Wn {a b d d' e f : G} (α : (⟨e⟩ : Pointed c) ⟶ ⟨d'⟩ ⊗ ⟨d⟩)
    (γ : (⟨f⟩ : Pointed c) ⟶ ⟨e⟩ ⊗ ⟨a⟩) (β : (⟨d'⟩ : Pointed c) ⊗ ⟨b⟩ ⟶ ⟨f⟩)
    (δ : (⟨d⟩ : Pointed c) ⊗ ⟨a⟩ ⟶ ⟨b⟩) :
    (labelModel c κ hκ).Wn a b d d' e f α γ β δ = TensorProduct.dualDistrib k _ _
      (dualStateEquiv κ hκ _ _ _ β ⊗ₜ[k] dualStateEquiv κ hκ _ _ _ δ)
        ((Published2.StateSum.pointedModel (dimensions κ hκ)).neg (.ofAdd a) (.ofAdd b) (.ofAdd d)
          (.ofAdd d') (.ofAdd e) (.ofAdd f)
            (stateEquiv κ hκ _ _ _ α ⊗ₜ[k] stateEquiv κ hκ _ _ _ γ)) := by
  classical
  refine Eq.trans ?_ (dualDistrib_neg (dimensions κ hκ) (scalarEquiv d' e d α)
    (scalarEquiv e f a γ) (dualStateEquiv κ hκ _ _ _ β) (dualStateEquiv κ hκ _ _ _ δ)).symm
  rw [sum_scalarEquiv, sum_scalarEquiv]
  refine Eq.trans ?_ (congrArg₂ (fun s t => _ * (_ * (s * t))) (dualStateEquiv_one κ hκ β)
    (dualStateEquiv_one κ hκ δ)).symm
  refine (scalarTraceForm_pivotalOfCharacter κ hκ (x := (⟨f⟩ : Pointed c)) _).trans ?_
  have hb : ((dimensions κ hκ (.ofAdd b) : kˣ) : k)⁻¹ * (κ b : k)⁻¹ = 1 := by
    rw [← mul_inv, ← Units.val_mul]
    simp [dimensions]
  simp only [scalar_comp, scalar_whiskerLeft, scalar_whiskerRight, scalar_associator_hom, one_mul,
    Units.val_inv_eq_inv_val]
  linear_combination -(κ f : k)⁻¹ * scalar β * scalar δ * scalar α * scalar γ * hb

end Published2.Links.StateSum
