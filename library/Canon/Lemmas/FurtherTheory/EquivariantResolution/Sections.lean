import Canon.Lemmas.FurtherTheory.EquivariantResolution.Generators
import Canon.MatrixFactorization.Equivariant.Torus

/-!
# Forms with values in the regular maps

The cochains of the definition of equivariant factorizations are the forms on `𝔫^ℓ` with values in
the regular maps to a representation, and the fields are the forms with values in linear maps that
come from regular families.

## Main definitions

* `FurtherTheory.EquivariantResolution.points`: the cochain of a form.
* `FurtherTheory.EquivariantResolution.fieldForm`: the form of a field.

## Main results

* `FurtherTheory.EquivariantResolution.ce_points`: the differentials agree.
* `FurtherTheory.EquivariantResolution.act_points`: the actions of a field agree.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory.EquivariantResolution

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {W W' W'' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  [AddCommGroup W''] [Module ℂ W''] {ρ : Representation ℂ (EquivGroup G n ℓ) W}
  {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'} {σ'' : W'' →ₗ[ℂ] W''}

/-- The cochain of a form with values in the regular maps. -/
def points (m : Finset (Root n ℓ) → Unit → regularMaps S.ring W) :
    Finset (Root n ℓ) → S.Point → W :=
  fun T z => (m T ()).1 z

theorem points_injective : Function.Injective (points (S := S) (W := W)) := fun m m' h => by
  funext T u
  exact Subtype.ext (congrFun h T)

theorem points_mem_cochains (m : Finset (Root n ℓ) → Unit → regularMaps S.ring W) :
    points m ∈ S.cochains W := fun T => (m T ()).2

theorem ext_points (a : Root n ℓ) (m : Finset (Root n ℓ) → Unit → regularMaps S.ring W) :
    Forms.ext a (points m) = points (Forms.ext a m) := by
  funext T z
  by_cases h : a ∈ T <;> simp [Forms.ext_apply, points, h]

theorem int_points (a : Root n ℓ) (m : Finset (Root n ℓ) → Unit → regularMaps S.ring W) :
    Forms.int a (points m) = points (Forms.int a m) := by
  funext T z
  by_cases h : a ∈ T <;> simp [Forms.int, points, h]

theorem points_sum {α : Type*} (s : Finset α)
    (m : α → Finset (Root n ℓ) → Unit → regularMaps S.ring W) :
    points (∑ i ∈ s, m i) = ∑ i ∈ s, points (m i) := by
  funext T z
  simp [points, Finset.sum_apply]

/-- The Chevalley–Eilenberg differential of cochains is that of forms. -/
theorem ce_points (hρ : IsRationalRep R₀ ρ)
    (m : Finset (Root n ℓ) → Unit → regularMaps S.ring W) :
    S.ce ρ (points m) = points (ceForm (lieLinear hρ) m) := by
  rw [ce, ceOn, ceForm, points_sum, Finset.filter_true_of_mem fun a _ => Finset.mem_univ a.copy]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hb : S.bracketForm a (points m) = points (bracketTerm a m) := by
    rw [bracketForm, bracketTerm, points_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [int_points, ext_points, ext_points]
  rw [hb, show S.lieForm ρ a (points m) = points fun T u => lieLinear hρ a (m T u) from rfl,
    ext_points]
  rfl

/-- The sign of the parity on regular maps. -/
def sectionSign (S : BorelSpace G R₀ n ℓ) (σ : W →ₗ[ℂ] W) :
    regularMaps S.ring W →ₗ[ℂ] regularMaps S.ring W where
  toFun m := ⟨fun z => σ (m.1 z), linearMap_comp_mem_regularMaps σ m.2⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add σ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul σ _ _)

/-- The form of a field with regular columns. -/
def fieldForm (f : S.Field W W') (hf : ∀ T w, (fun z => f T z w) ∈ regularMaps S.ring W') :
    Finset (Root n ℓ) → Unit → (regularMaps S.ring W →ₗ[ℂ] regularMaps S.ring W') := fun T _ =>
  { toFun := fun m => ⟨fun z => f T z (m.1 z), apply_mem_regularMaps (hf T) m.2⟩
    map_add' := fun _ _ => Subtype.ext (funext fun z => map_add (f T z) _ _)
    map_smul' := fun _ _ => Subtype.ext (funext fun z => map_smul (f T z) _ _) }

theorem conjParity_pow_fieldForm (f : S.Field W W')
    (hf : ∀ T w, (fun z => f T z w) ∈ regularMaps S.ring W') (j : ℕ) (T : Finset (Root n ℓ))
    (u : Unit) (m : regularMaps S.ring W) (z : S.Point) :
    ((conjParity (sectionSign S σ) (sectionSign S σ') ^ j) (fieldForm f hf T u) m).1 z =
      (conjParity σ σ' ^ j) (f T z) (m.1 z) := by
  induction j generalizing m with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
    exact congrArg σ' (ih _)

/-- The action of a field on cochains is the product with its form. -/
theorem act_points (f : S.Field W W') (hf : ∀ T w, (fun z => f T z w) ∈ regularMaps S.ring W')
    (m : Finset (Root n ℓ) → Unit → regularMaps S.ring W) :
    S.act σ σ' f (points m) = points (Forms.mul LinearMap.id
      (conjParity (sectionSign S σ) (sectionSign S σ')) (fieldForm f hf) m) := by
  funext T z
  simp only [act, Forms.mul, points, LinearMap.id_apply, Submodule.coe_sum, Submodule.coe_smul,
    Finset.sum_apply, Pi.smul_apply, conjParity_pow_fieldForm]

/-- The form of a composite is the composite of the forms. -/
theorem fieldForm_compField (g : S.Field W' W'')
    (hg : ∀ T w, (fun z => g T z w) ∈ regularMaps S.ring W'') (f : S.Field W W')
    (hf : ∀ T w, (fun z => f T z w) ∈ regularMaps S.ring W')
    (hgf : ∀ T w, (fun z => S.compField σ' σ'' g f T z w) ∈ regularMaps S.ring W'') :
    fieldForm (S.compField σ' σ'' g f) hgf =
      compForm (sectionSign S σ') (sectionSign S σ'') (fieldForm g hg) (fieldForm f hf) := by
  funext T u
  refine LinearMap.ext fun m => Subtype.ext (funext fun z => ?_)
  simp only [compForm, Forms.mul, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.llcomp_apply, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    conjParity_pow_fieldForm]
  exact compField_apply g f T z (m.1 z)

end FurtherTheory.EquivariantResolution
