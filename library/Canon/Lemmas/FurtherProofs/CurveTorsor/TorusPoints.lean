/-
Galois cocycles with values in the points of a closed torus of an algebraic group.
-/
import Canon.ClassicalLanglands.NilpotentCone
import Canon.Lemmas.FurtherProofs.CurveTorsor.FunctionFields
import Canon.Lemmas.FurtherProofs.CurveTorsor.InfiniteTorusCocycles
import Canon.Lemmas.FurtherProofs.CurveTorsor.Stabilizers

/-!
# Cocycles with values in a closed torus

Let `T` be a closed torus, with lattice of characters `X`, in a group over an algebraic closure `Ω`
of the function field `K` of a curve. If the Galois group keeps the points of `T`, it acts on them
through `X`, because by the independence of characters the functions on `T` that are multiplicative
are the elements of `X`. So the cocycles with values in `T` are trivial.

## Main definitions

* `CurveTorsor.characterEquiv`: points of a torus as homomorphisms of the lattice.

## Main results

* `CurveTorsor.exists_forall_apply_eq_of_twistPoint`: the action on characters.
* `CurveTorsor.exists_eq_mul_inv_of_torus`: cocycles.
-/

noncomputable section

open HopfAlgebra TensorProduct WithConv Module
open scoped Topology

namespace CurveTorsor

section Characters

variable {Ω X : Type*} [Field Ω] [AddCommGroup X]

/-- The points of a torus are the homomorphisms from the lattice of characters to the units. -/
def characterEquiv : (Multiplicative X →* Ωˣ) ≃* WithConv (AddMonoidAlgebra Ω X →ₐ[Ω] Ω) where
  toFun t := toConv (AddMonoidAlgebra.lift Ω Ω X ((Units.coeHom Ω).comp t))
  invFun s := ((AddMonoidAlgebra.lift Ω Ω X).symm s.ofConv).toHomUnits
  left_inv t := MonoidHom.ext fun x => Units.ext (by simp)
  right_inv s := ofConv_injective ((AddMonoidAlgebra.lift Ω Ω X).symm.injective
    (MonoidHom.ext fun x => by simp))
  map_mul' s t := ofConv_injective ((AddMonoidAlgebra.lift Ω Ω X).symm.injective
    (MonoidHom.ext fun x => by
      change _ = (toConv (AddMonoidAlgebra.lift Ω Ω X ((Units.coeHom Ω).comp s)) *
        toConv (AddMonoidAlgebra.lift Ω Ω X ((Units.coeHom Ω).comp t)))
          (AddMonoidAlgebra.single x.toAdd 1)
      rw [AlgHom.convMul_apply]
      simp))

/-- The value of a point of a torus at a function. -/
theorem characterEquiv_apply (t : Multiplicative X →* Ωˣ) (F : AddMonoidAlgebra Ω X) :
    (characterEquiv t).ofConv F = F.coeff.sum fun x c => c * t (.ofAdd x) := by
  exact AddMonoidAlgebra.lift_apply _ F

/-- The points of a torus separate the characters. -/
theorem exists_apply_ne_one [CharZero Ω] [Module.Free ℤ X] {x : X} (hx : x ≠ 0) :
    ∃ t : Multiplicative X →* Ωˣ, t (.ofAdd x) ≠ 1 := by
  let b := Module.Free.chooseBasis ℤ X
  obtain ⟨j, hj⟩ : ∃ j, b.repr x j ≠ 0 := by
    by_contra! h
    exact hx (b.repr.map_eq_zero_iff.1 (Finsupp.ext h))
  refine ⟨(zpowersHom Ωˣ (Units.mk0 2 two_ne_zero)).comp
    (AddMonoidHom.toMultiplicative (b.coord j).toAddMonoidHom), fun h => hj ?_⟩
  have h1 := congrArg Units.val h
  have h2 : ((2 : ℚ) ^ (b.repr x j) : ℚ) = 1 := by
    have : (((2 : ℚ) ^ (b.repr x j) : ℚ) : Ω) = 1 := by
      push_cast
      simpa using h1
    exact_mod_cast this
  exact (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).1 h2

/-- A character of the group of points of a torus that is a function on the torus comes from the
lattice. -/
theorem exists_forall_eq_apply (χ : (Multiplicative X →* Ωˣ) →* Ω) {F : AddMonoidAlgebra Ω X}
    (h : ∀ t, χ t = (characterEquiv t).ofConv F) : ∃ x, ∀ t, χ t = t (.ofAdd x) := by
  let e : X → (Multiplicative X →* Ωˣ) →* Ω := fun x =>
    (Units.coeHom Ω).comp (MonoidHom.eval (.ofAdd x))
  by_contra! hne
  refine (linearIndependent_monoidHom (Multiplicative X →* Ωˣ) Ω).notMem_span_image
    (s := Set.range e) (x := χ) ?_ ?_
  · rintro ⟨x, hx⟩
    obtain ⟨t, ht⟩ := hne x
    exact ht (DFunLike.congr_fun hx t).symm
  · have : (χ : (Multiplicative X →* Ωˣ) → Ω) =
        F.coeff.sum fun x c => c • (e x : (Multiplicative X →* Ωˣ) → Ω) := by
      funext t
      rw [h, characterEquiv_apply, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
      rfl
    rw [this]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, ⟨x, rfl⟩, rfl⟩)

end Characters

section Action

variable {k Ω H X : Type*} [Field k] [Field Ω] [Algebra k Ω] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X]

/-- The actions on points and on functions are compatible. -/
theorem twistPoint_rTensor (σ : Ω ≃ₐ[k] Ω) (g : WithConv (Ω ⊗[k] H →ₐ[Ω] Ω)) (F : Ω ⊗[k] H) :
    (twistPoint σ g).ofConv (σ.toLinearMap.rTensor H F) = σ (g.ofConv F) := by
  induction F using TensorProduct.induction_on with
  | zero => simp
  | add F G hF hG => rw [map_add, map_add, hF, hG, map_add, map_add]
  | tmul c a =>
    have h (c : Ω) : c ⊗ₜ[k] a = c • (1 ⊗ₜ[k] a) := by simp [smul_tmul']
    conv_rhs => rw [h, map_smul, smul_eq_mul, map_mul]
    rw [LinearMap.rTensor_tmul, h, map_smul, twistPoint_apply]
    rfl

variable {φ : Ω ⊗[k] H →ₐc[Ω] AddMonoidAlgebra Ω X}

/-- The value of a point of a torus at a function that restricts to a character. -/
theorem torusPointHom_characterEquiv_apply {F : Ω ⊗[k] H} {x : X}
    (hF : φ F = AddMonoidAlgebra.single x 1) (t : Multiplicative X →* Ωˣ) :
    (torusPointHom φ (characterEquiv t)).ofConv F = t (.ofAdd x) := by
  change (characterEquiv t).ofConv (φ F) = _
  rw [hF, characterEquiv_apply]
  simp

/-- An automorphism of the field that keeps the points of a closed torus acts on them through the
lattice of characters. -/
theorem exists_forall_apply_eq_of_twistPoint (hφ : Function.Surjective φ) (σ : Ω ≃ₐ[k] Ω)
    {m : (Multiplicative X →* Ωˣ) →* (Multiplicative X →* Ωˣ)}
    (hm : ∀ t, torusPointHom φ (characterEquiv (m t)) =
      twistPoint σ (torusPointHom φ (characterEquiv t))) (x : X) :
    ∃ y, ∀ t, m t (.ofAdd x) = Units.map (σ : Ω →* Ω) (t (.ofAdd y)) := by
  obtain ⟨F, hF⟩ := hφ (AddMonoidAlgebra.single x 1)
  obtain ⟨y, hy⟩ := exists_forall_eq_apply
    ((σ.symm : Ω →* Ω).comp ((Units.coeHom Ω).comp ((MonoidHom.eval (.ofAdd x)).comp m)))
    (F := φ (σ.symm.toLinearMap.rTensor H F)) fun t => σ.injective <| by
      have hσ : σ.toLinearMap.rTensor H (σ.symm.toLinearMap.rTensor H F) = F := by
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, show σ.toLinearMap ∘ₗ
          σ.symm.toLinearMap = LinearMap.id from LinearMap.ext σ.apply_symm_apply,
          LinearMap.rTensor_id, LinearMap.id_apply]
      refine Eq.trans ?_ (twistPoint_rTensor σ (torusPointHom φ (characterEquiv t)) _)
      rw [hσ, ← hm, torusPointHom_characterEquiv_apply hF]
      exact σ.apply_symm_apply _
  exact ⟨y, fun t => Units.ext (σ.symm_apply_eq.1 (hy t))⟩

end Action

section Cocycle

variable {k K Ω H X : Type*} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] [IsGalois K Ω] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {φ : Ω ⊗[k] H →ₐc[Ω] AddMonoidAlgebra Ω X}

/-- **Cocycles with values in the points of a closed torus** are trivial over the function field of
a curve. -/
theorem exists_eq_mul_inv_of_torus [CharZero Ω] [IsAlgClosed k] [CurveField.IsCurveField k K]
    (hφ : Function.Surjective φ) (hT : ∀ (σ : Ω ≃ₐ[K] Ω) t,
      twistPoint (σ.restrictScalars k) (torusPointHom φ t) ∈ Set.range (torusPointHom φ))
    {c : (Ω ≃ₐ[K] Ω) → WithConv (Ω ⊗[k] H →ₐ[Ω] Ω)} (hcT : ∀ σ, c σ ∈ Set.range (torusPointHom φ))
    (hc : ∀ σ τ, c (σ * τ) = c σ * twistPoint (σ.restrictScalars k) (c τ))
    (h1 : ∀ᶠ σ in 𝓝 1, c σ = 1) :
    ∃ g, ∀ σ, c σ = g * (twistPoint (σ.restrictScalars k) g)⁻¹ := by
  let θ : (Multiplicative X →* Ωˣ) →* WithConv (Ω ⊗[k] H →ₐ[Ω] Ω) :=
    (torusPointHom φ).comp characterEquiv.toMonoidHom
  have hinj : Function.Injective (torusPointHom φ) := fun s t h =>
    ofConv_injective (AlgHom.ext fun F => by
      obtain ⟨F, rfl⟩ := hφ F
      exact AlgHom.congr_fun (congrArg ofConv h) F)
  have hθ : Function.Injective θ := hinj.comp characterEquiv.injective
  have hrange (z) (hz : z ∈ Set.range (torusPointHom φ)) : ∃ t, θ t = z := by
    obtain ⟨s, rfl⟩ := hz
    exact ⟨characterEquiv.symm s, congrArg (torusPointHom φ) (characterEquiv.apply_symm_apply s)⟩
  choose m₀ hm₀ using fun (σ : Ω ≃ₐ[K] Ω) t => hrange _ (hT σ (characterEquiv t))
  let m (σ : Ω ≃ₐ[K] Ω) : (Multiplicative X →* Ωˣ) →* (Multiplicative X →* Ωˣ) :=
    MonoidHom.mk' (m₀ σ) fun s t => hθ <| by
      rw [map_mul θ, hm₀, hm₀, hm₀, ← twistPoint_mul, ← map_mul, ← map_mul]
  have hm (σ t) : θ (m σ t) = twistPoint (σ.restrictScalars k) (θ t) := hm₀ σ t
  choose t ht using fun σ => hrange _ (hcT σ)
  choose r hr using fun σ : Ω ≃ₐ[K] Ω =>
    exists_forall_apply_eq_of_twistPoint hφ (σ.restrictScalars k) (hm σ)
  have hsep {x y : X} (h : ∀ t : Multiplicative X →* Ωˣ, t (.ofAdd x) = t (.ofAdd y)) : x = y := by
    by_contra hxy
    obtain ⟨t, ht⟩ := exists_apply_ne_one (Ω := Ω) (sub_ne_zero.2 hxy)
    exact ht (by rw [ofAdd_sub, map_div, h, div_self'])
  have hradd (σ x y) : r σ (x + y) = r σ x + r σ y := hsep fun t => by
    have h := hr σ (x + y) t
    rw [ofAdd_add, map_mul, hr, hr, ← map_mul, ← map_mul, ← ofAdd_add] at h
    exact (Units.map_injective (f := ((σ.restrictScalars k : Ω ≃ₐ[k] Ω) : Ω →* Ω)) σ.injective
      h).symm
  have hmmul (σ τ t) : m (σ * τ) t = m σ (m τ t) := hθ <| by
    rw [hm, hm, hm, twistPoint_twistPoint]
    rfl
  have hrmul (σ τ x) : r (σ * τ) x = r τ (r σ x) := hsep fun t => by
    have h := hr (σ * τ) x t
    rw [hmmul, hr, hr] at h
    exact (Units.map_injective (f := (((σ * τ).restrictScalars k : Ω ≃ₐ[k] Ω) : Ω →* Ω))
      (σ * τ).injective h).symm
  have hr1 : ∀ᶠ σ in 𝓝 1, ∀ x, r σ x = x := by
    let b := Module.Free.chooseBasis ℤ X
    choose F hF using fun i => hφ (AddMonoidAlgebra.single (b i) 1)
    refine (Filter.eventually_all.2 fun i => eventually_rTensor_eq (k := k) (F i)).mono
      fun σ h x => ?_
    refine DFunLike.congr_fun (b.ext (f₁ := (AddMonoidHom.mk' (r σ) (hradd σ)).toIntLinearMap)
      (f₂ := LinearMap.id) fun i => hsep fun t => ?_) x
    have h2 := torusPointHom_characterEquiv_apply (hF i) (m σ t)
    have h3 := twistPoint_rTensor (σ.restrictScalars k) (θ t) (F i)
    rw [h i, ← hm] at h3
    exact Units.ext (σ.injective ((congrArg Units.val (hr σ (b i) t)).symm.trans (h2.symm.trans
      (h3.trans (congrArg σ (torusPointHom_characterEquiv_apply (hF i) t))))))
  let ρ₀ : (Ω ≃ₐ[K] Ω) →* Module.End ℤ X :=
    { toFun σ := (AddMonoidHom.mk' (r σ⁻¹) (hradd σ⁻¹)).toIntLinearMap
      map_one' := LinearMap.ext fun x => by
        change r 1⁻¹ x = x
        rw [inv_one]
        exact hr1.self_of_nhds x
      map_mul' σ τ := LinearMap.ext fun x => by
        change r (σ * τ)⁻¹ x = r σ⁻¹ (r τ⁻¹ x)
        rw [mul_inv_rev, hrmul] }
  let ρ : (Ω ≃ₐ[K] Ω) →* (X ≃ₗ[ℤ] X) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ X).toMonoidHom.comp ρ₀.toHomUnits
  have hρ (σ x) : ρ σ x = r σ⁻¹ x := rfl
  obtain ⟨E, hE, hE', hEσ⟩ := (krullTopology_mem_nhds_one_iff_of_normal K Ω _).1 (h1.and hr1)
  obtain ⟨s, hs⟩ := exists_forall_eq_div_of_isGalois E (norm_intermediateField_surjective k) ρ t
    (fun σ τ x => by
      have h : t (σ * τ) = t σ * m σ (t τ) := hθ <| by
        rw [map_mul θ, hm, ht, ht, ht, hc]
      rw [h, hρ, inv_inv]
      exact congrArg (t σ (.ofAdd x) * ·) (hr σ x (t τ)))
    (fun σ hσ => LinearEquiv.ext fun x => (hEσ (inv_mem hσ)).2 x)
    fun σ hσ => hθ <| by rw [ht, map_one θ]; exact (hEσ hσ).1
  refine ⟨θ s, fun σ => ?_⟩
  have h : t σ = s / m σ s := MonoidHom.ext fun x => by
    rw [← ofAdd_toAdd x, hs, hρ, inv_inv]
    exact congrArg _ (hr σ _ s).symm
  rw [← ht, h, map_div θ, hm, div_eq_mul_inv]

end Cocycle

end CurveTorsor

end
