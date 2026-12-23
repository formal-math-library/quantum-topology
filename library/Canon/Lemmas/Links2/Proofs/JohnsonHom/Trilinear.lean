import Canon.Lemmas.GroupTheory.JohnsonTrilinear
import Canon.Published2.JohnsonHom
import Mathlib.Algebra.FreeAbelianGroup.Finsupp

/-!
# Displacements of automorphisms and the Johnson homomorphism

The proofs on the Torelli group describe an automorphism of the free group on `2 g` generators by a
linear map from the free abelian group `H` on the generators to the centre of the second nilpotent
quotient. The official Johnson homomorphism takes values in the maps from `H` to `Λ²H` instead. The
brackets embed `Λ²H` into the centre, and this takes the official notions to those of the proofs.

## Main definitions

* `Published2.Links.JohnsonHom.transfer`: a map to `Λ²H` as a map to the centre.

## Main results

* `Published2.Links.JohnsonHom.transfer_cubeToHom`: the trilinear map.
* `Published2.Links.JohnsonHom.isDisplacement_iff`: the displacement of an automorphism.
* `Published2.Links.JohnsonHom.displacementGroup_eq`: the displacements of a group.
-/

open Surface.Johnson
open scoped commutatorElement IsMulCommutative

noncomputable section

namespace Published2.Links.JohnsonHom

variable {g : ℕ}

/-- The abelianization of the free group on the generators of the surface group, written
additively. -/
abbrev Ab (g : ℕ) : Type := Additive (Abelianization (FreeGroup (Fin g ⊕ Fin g)))

/-- The class in the abelianization. -/
abbrev ab (f : FreeGroup (Fin g ⊕ Fin g)) : Ab g := .ofMul (Abelianization.of f)

variable (g) in
/-- The abelianization is the free abelian group on the generators: a class goes to its
exponents. -/
def exponents : Ab g ≃ₗ[ℤ] Homology g :=
  (FreeAbelianGroup.equivFinsupp (Fin g ⊕ Fin g)).toIntLinearEquiv

theorem ab_mul (a b : FreeGroup (Fin g ⊕ Fin g)) : ab (a * b) = ab a + ab b :=
  congrArg Additive.ofMul (map_mul _ _ _)

theorem ab_surjective : Function.Surjective (ab (g := g)) :=
  QuotientGroup.mk_surjective

theorem exponents_ab (f : FreeGroup (Fin g ⊕ Fin g)) : exponents g (ab f) = expo f := by
  let h : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative (Homology g) :=
    MonoidHom.mk' (fun f => .ofAdd (exponents g (ab f))) fun a b => by rw [ab_mul, map_add]; rfl
  have : h = FreeGroup.exponentVector _ := FreeGroup.ext_hom _ _ fun x => by
    rw [FreeGroup.exponentVector, FreeGroup.lift_apply_of]
    exact congrArg Multiplicative.ofAdd (FreeAbelianGroup.toFinsupp_of x)
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun this f)

theorem expo_surjective : Function.Surjective (expo (g := g)) := fun v => by
  obtain ⟨f, hf⟩ := ab_surjective ((exponents g).symm v)
  exact ⟨f, by rw [← exponents_ab, hf, LinearEquiv.apply_symm_apply]⟩

variable (g) in
/-- The class of a product of commutators modulo the next term of the lower central series, as a
function of the product in the second exterior power: `u ∧ v` goes to the bracket `[u, v]`. -/
def wedgeValue : ⋀[ℤ]^2 (Ab g) →ₗ[ℤ] Values g :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun v := bracket (exponents g (v 0)) (exponents g (v 1))
      map_update_add' := by
        intro h v i x y
        obtain rfl : h = instDecidableEqFin 2 := Subsingleton.elim _ _
        fin_cases i <;> simp
      map_update_smul' := by
        intro h v i c x
        obtain rfl : h = instDecidableEqFin 2 := Subsingleton.elim _ _
        fin_cases i <;> simp
      map_eq_zero_of_eq' v i j h hij := by
        have h01 : v 0 = v 1 := by fin_cases i <;> fin_cases j <;> simp_all
        obtain ⟨f, hf⟩ := ab_surjective (v 1)
        refine Additive.toMul.injective (Subtype.ext ?_)
        change val (bracket (exponents g (v 0)) (exponents g (v 1))) = 1
        rw [h01, ← hf, exponents_ab, ← cls_commutator, commutatorElement_self, map_one] }

theorem wedgeValue_wedge (u v : Ab g) :
    wedgeValue g (exteriorPower.ιMulti ℤ 2 ![u, v]) = bracket (exponents g u) (exponents g v) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

/-- The value of the class of an element of the commutator subgroup is the class of the element. -/
theorem val_wedgeValue (c : commutator (FreeGroup (Fin g ⊕ Fin g))) :
    val (wedgeValue g (JohnsonHom.commutatorClass _ c).toAdd) = cls c.1 := by
  let κ : commutator (FreeGroup (Fin g ⊕ Fin g)) →* SecondQuotient g :=
    MonoidHom.mk' (fun c => val (wedgeValue g (JohnsonHom.commutatorClass _ c).toAdd)) fun a b => by
      rw [map_mul, toAdd_mul, map_add, val_add]
  have h : commutator (FreeGroup (Fin g ⊕ Fin g)) ≤
      (κ.eqLocus (cls.comp (Subgroup.subtype _))).map (Subgroup.subtype _) :=
    Subgroup.commutator_le.2 fun y _ z _ => by
      refine ⟨⟨⁅y, z⁆, Subgroup.commutator_mem_commutator trivial trivial⟩, ?_, rfl⟩
      change val (wedgeValue g (JohnsonHom.commutatorClass _ _).toAdd) = cls ⁅y, z⁆
      rw [JohnsonHom.commutatorClass_commutator, toAdd_ofAdd, wedgeValue_wedge, exponents_ab,
        exponents_ab, cls_commutator]
  obtain ⟨c', hc, h⟩ := h c.2
  exact Subtype.ext h ▸ hc

/-- Every element of `Λ²H` is the class of an element of the commutator subgroup. -/
theorem commutatorClass_surjective (w : ⋀[ℤ]^2 (Ab g)) :
    ∃ c, (JohnsonHom.commutatorClass _ c).toAdd = w := by
  have hw : w ∈ Submodule.span ℤ (Set.range (exteriorPower.ιMulti ℤ 2)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨v, rfl⟩ := h
    obtain ⟨y, hy⟩ := ab_surjective (v 0)
    obtain ⟨z, hz⟩ := ab_surjective (v 1)
    refine ⟨_, (congrArg Multiplicative.toAdd (JohnsonHom.commutatorClass_commutator y z)).trans ?_⟩
    exact congrArg (exteriorPower.ιMulti ℤ 2) (funext (Fin.forall_fin_two.2 ⟨hy, hz⟩))
  | zero => exact ⟨1, by rw [map_one]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, by rw [map_mul]; rfl⟩
  | smul n x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨a ^ n, by rw [map_zpow]; rfl⟩

theorem commutatorClass_eq_one {c : commutator (FreeGroup (Fin g ⊕ Fin g))}
    (h : cls c.1 = 1) : JohnsonHom.commutatorClass _ c = 1 := by
  have h' : (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2 ≤
      (JohnsonHom.commutatorClass _).ker.map (Subgroup.subtype _) :=
    Subgroup.commutator_le.2 fun y hy z _ => by
      have hy : Abelianization.of y = 1 := by
        rwa [← MonoidHom.mem_ker, Abelianization.ker_of]
      refine ⟨_, (JohnsonHom.commutatorClass_commutator y z).trans ?_, rfl⟩
      rw [hy]
      exact congrArg Multiplicative.ofAdd (AlternatingMap.map_coord_zero _ 0 rfl)
  obtain ⟨c', hc, h⟩ := h' ((QuotientGroup.eq_one_iff _).1 h)
  exact Subtype.ext h ▸ hc

theorem wedgeValue_injective : Function.Injective (wedgeValue g) :=
  (injective_iff_map_eq_zero _).2 fun w hw => by
    obtain ⟨c, rfl⟩ := commutatorClass_surjective w
    rw [commutatorClass_eq_one ((val_wedgeValue c).symm.trans (congrArg val hw))]
    rfl

variable (g) in
/-- A map from `H` to `Λ²H` as a map from the free abelian group on the generators to the centre of
the second nilpotent quotient. -/
def transfer : (Ab g →ₗ[ℤ] ⋀[ℤ]^2 (Ab g)) →+ (Homology g →ₗ[ℤ] Values g) :=
  AddMonoidHom.mk' (fun S => wedgeValue g ∘ₗ S ∘ₗ (exponents g).symm.toLinearMap) fun S S' => by
    rw [LinearMap.add_comp, LinearMap.comp_add]

theorem transfer_apply_expo (S : Ab g →ₗ[ℤ] ⋀[ℤ]^2 (Ab g)) (f : FreeGroup (Fin g ⊕ Fin g)) :
    transfer g S (expo f) = wedgeValue g (S (ab f)) := by
  rw [← exponents_ab]
  exact congrArg (fun v => wedgeValue g (S v)) ((exponents g).symm_apply_apply _)

theorem transfer_injective : Function.Injective (transfer g) := fun S S' h =>
  LinearMap.ext fun a => by
    obtain ⟨f, rfl⟩ := ab_surjective a
    refine wedgeValue_injective ?_
    rw [← transfer_apply_expo, h, transfer_apply_expo]

variable (g) in
/-- The standard symplectic form on the abelianization. -/
def symplecticForm : LinearMap.BilinForm ℤ (Ab g) :=
  form.compl₁₂ (exponents g).toLinearMap (exponents g).toLinearMap

/-- **The trilinear map of the proofs is the official map from `Λ³H` to `Hom(H, Λ²H)`** for the
standard symplectic form. -/
theorem transfer_cubeToHom (u v w : Ab g) :
    transfer g (JohnsonHom.cubeToHom (symplecticForm g) (exteriorPower.ιMulti ℤ 3 ![u, v, w])) =
      trilinear (exponents g u) (exponents g v) (exponents g w) := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨f, rfl⟩ := expo_surjective y
  rw [transfer_apply_expo, JohnsonHom.cubeToHom,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  simp [symplecticForm, trilinear, wedgeValue_wedge, exponents_ab]

theorem val_transfer_johnsonHom (φ : JohnsonHom.IA (FreeGroup (Fin g ⊕ Fin g)))
    (f : FreeGroup (Fin g ⊕ Fin g)) :
    val (transfer g (JohnsonHom.johnsonHom _ φ).toAdd (expo f)) * cls f = cls (φ.1 f) := by
  rw [transfer_apply_expo]
  refine (congrArg (· * cls f) (val_wedgeValue ⟨_, JohnsonHom.IA.mul_inv_mem φ f⟩)).trans ?_
  rw [← map_mul, inv_mul_cancel_right]

/-- **An automorphism is displaced by `T` exactly if it acts trivially on `H` and `T` is its value
under the official Johnson homomorphism.** -/
theorem isDisplacement_iff (φ : MulAut (FreeGroup (Fin g ⊕ Fin g)))
    (T : Homology g →ₗ[ℤ] Values g) :
    IsDisplacement φ T ↔
      ∃ h : φ ∈ JohnsonHom.IA _, transfer g (JohnsonHom.johnsonHom _ ⟨φ, h⟩).toAdd = T := by
  have hexp (f f' : FreeGroup (Fin g ⊕ Fin g)) :
      expo f = expo f' ↔ Abelianization.of f = Abelianization.of f' := by
    rw [← exponents_ab, ← exponents_ab, (exponents g).injective.eq_iff]
    exact Additive.ofMul.injective.eq_iff
  constructor
  · intro h
    have hφ : φ ∈ JohnsonHom.IA _ := fun f => (hexp _ _).1 (h f).1
    refine ⟨hφ, LinearMap.ext fun v => ?_⟩
    obtain ⟨f, rfl⟩ := expo_surjective v
    exact Additive.toMul.injective (Subtype.ext (mul_right_cancel
      ((val_transfer_johnsonHom ⟨φ, hφ⟩ f).trans (h f).2)))
  · rintro ⟨h, rfl⟩ f
    exact ⟨(hexp _ _).2 (h f), (val_transfer_johnsonHom ⟨φ, h⟩ f).symm⟩

/-- **The displacements of a group of automorphisms are its official Johnson image.** -/
theorem displacementGroup_eq (K : Subgroup (MulAut (FreeGroup (Fin g ⊕ Fin g)))) :
    displacementGroup K = (JohnsonHom.johnsonImage K).map (transfer g) := by
  ext T
  constructor
  · rintro ⟨φ, hφ, h⟩
    obtain ⟨h', rfl⟩ := (isDisplacement_iff φ T).1 h
    exact ⟨_, ⟨⟨φ, h'⟩, hφ, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
    exact ⟨φ.1, hφ, (isDisplacement_iff _ _).2 ⟨φ.2, rfl⟩⟩

end Published2.Links.JohnsonHom
