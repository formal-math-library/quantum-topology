/-
The Künneth monomorphism over a principal ideal domain.
-/
import Canon.Lemmas.Algebra.FreeSubmodule
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.Stability

/-!
# The Künneth monomorphism over a principal ideal domain

For free modules `C`, `D` over a principal ideal domain with square-zero endomorphisms `d`, `d'`
and an involution `ε` of `C` that anticommutes with `d`, the tensor product carries the
square-zero endomorphism `d ⊗ 1 + ε ⊗ d'`.  The product of classes of cycles injects the tensor
product of the homologies into its homology, and is onto when one of the two homologies is flat.

## Main definitions

* `KhovanovStudies.KunnethPID.total`: the differential of the tensor product.
* `KhovanovStudies.KunnethPID.classes`: the classes of a square-zero endomorphism.

## Main results

* `KhovanovStudies.KunnethPID.injective_of_compatible`: **the product is injective.**
* `KhovanovStudies.KunnethPID.surjective_of_compatible`: **it is onto under flatness.**
-/

open scoped TensorProduct

namespace KhovanovStudies.KunnethPID

open LinearMap (ker range rTensor lTensor)

variable {R C D : Type*} [CommRing R] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  (d : C →ₗ[R] C) (d' : D →ₗ[R] D) (ε : C →ₗ[R] C)

/-- The differential of the tensor product of `(C, d)` and `(D, d')` with the sign `ε`. -/
noncomputable def total : C ⊗[R] D →ₗ[R] C ⊗[R] D :=
  rTensor D d + TensorProduct.map ε d'

/-- The cycles of `d` modulo its boundaries. -/
abbrev classes : Type _ :=
  ker d ⧸ (range d).submoduleOf (ker d)

variable {d d' ε}

/-- Boundaries are cycles. -/
theorem range_le_ker (hd : d ∘ₗ d = 0) : range d ≤ ker d :=
  LinearMap.range_le_ker_iff.2 hd

/-- The boundaries in the cycles are those whose class vanishes. -/
theorem exact_inclusion_mkQ (hd : d ∘ₗ d = 0) :
    Function.Exact (Submodule.inclusion (range_le_ker hd))
      ((range d).submoduleOf (ker d)).mkQ :=
  LinearMap.exact_iff.2 (by rw [Submodule.ker_mkQ, Submodule.range_inclusion]; rfl)

/-- The differential of the tensor product squares to zero. -/
theorem total_comp_total (hd : d ∘ₗ d = 0) (hd' : d' ∘ₗ d' = 0)
    (hanti : d ∘ₗ ε = -(ε ∘ₗ d)) : total d d' ε ∘ₗ total d d' ε = 0 := by
  refine TensorProduct.ext' fun c e => ?_
  have h₁ : d (d c) = 0 := LinearMap.congr_fun hd c
  have h₂ : d' (d' e) = 0 := LinearMap.congr_fun hd' e
  have h₃ : d (ε c) = -ε (d c) := LinearMap.congr_fun hanti c
  simp [total, h₁, h₂, h₃, TensorProduct.neg_tmul]

/-- Applying `d ⊗ 1` to the differential of the tensor product. -/
theorem rTensor_total (hd : d ∘ₗ d = 0) (η : C ⊗[R] D) :
    rTensor D d (total d d' ε η) = TensorProduct.map (d ∘ₗ ε) d' η := by
  have e : rTensor D d ∘ₗ total d d' ε = TensorProduct.map (d ∘ₗ ε) d' :=
    TensorProduct.ext' fun c e => by simp [total, show d (d c) = 0 from LinearMap.congr_fun hd c]
  exact LinearMap.congr_fun e η

section Domain

variable [IsDomain R] [IsPrincipalIdealRing R] [Module.Free R C] [Module.Free R D]

/-- A submodule of the free modules in question is flat. -/
theorem flat_submodule {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M]
    (N : Submodule R M) : Module.Flat R N :=
  have := Submodule.free_of_free_of_isPrincipalIdealRing N
  inferInstance

/-- A tensor whose differential is a tensor of cycles has a boundary part made of cycles of the
second factor. -/
theorem exists_lTensor_subtype_eq (hd : d ∘ₗ d = 0) (hε : ε ∘ₗ ε = LinearMap.id)
    (hanti : d ∘ₗ ε = -(ε ∘ₗ d)) (η : C ⊗[R] D) (h : rTensor D d (total d d' ε η) = 0) :
    ∃ β : range d ⊗[R] ker d',
      lTensor (range d) (ker d').subtype β = rTensor D d.rangeRestrict η := by
  have := flat_submodule (range d)
  refine (Module.Flat.lTensor_exact (range d) (LinearMap.exact_subtype_ker_map d') _).1 ?_
  apply Module.Flat.rTensor_preserves_injective_linearMap (M := D) (range d).subtype
    (range d).subtype_injective
  have e : TensorProduct.map ε LinearMap.id ∘ₗ TensorProduct.map (d ∘ₗ ε) d' =
      -(rTensor D (range d).subtype ∘ₗ lTensor (range d) d' ∘ₗ rTensor D d.rangeRestrict) :=
    TensorProduct.ext' fun c e => by
      have h₃ : d (ε c) = -ε (d c) := LinearMap.congr_fun hanti c
      have h₄ : ε (ε (d c)) = d c := LinearMap.congr_fun hε (d c)
      simp [h₃, h₄, TensorProduct.neg_tmul]
  have e' := LinearMap.congr_fun e η
  rw [LinearMap.comp_apply, ← rTensor_total hd η, h, map_zero, LinearMap.neg_apply,
    eq_comm, neg_eq_zero] at e'
  rw [map_zero]
  exact e'

/-- There is a retraction of the whole onto the cycles. -/
theorem exists_retraction (hd : d ∘ₗ d = 0) :
    ∃ (s : range d →ₗ[R] C) (π : C →ₗ[R] ker d), d.rangeRestrict ∘ₗ s = LinearMap.id ∧
      π ∘ₗ (ker d).subtype = LinearMap.id ∧
      π ∘ₗ d = Submodule.inclusion (range_le_ker hd) ∘ₗ d.rangeRestrict := by
  have := Submodule.free_of_free_of_isPrincipalIdealRing (range d)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property d.rangeRestrict LinearMap.id
    d.surjective_rangeRestrict
  have hds : ∀ b, d.rangeRestrict (s b) = b := LinearMap.congr_fun hs
  let π : C →ₗ[R] ker d := (LinearMap.id - s ∘ₗ d.rangeRestrict).codRestrict (ker d) fun c => by
    have hc : d (s (d.rangeRestrict c)) = d c := congrArg Subtype.val (hds (d.rangeRestrict c))
    simp [LinearMap.mem_ker, hc]
  have key : ∀ z, d z = 0 → (π z : C) = z := fun z hz => by
    have e : d.rangeRestrict z = 0 := Subtype.ext hz
    simp [π, e]
  exact ⟨s, π, hs, LinearMap.ext fun z => Subtype.ext (key z.1 (LinearMap.mem_ker.1 z.2)),
    LinearMap.ext fun c => Subtype.ext (key (d c) (LinearMap.congr_fun hd c))⟩

omit [IsDomain R] [IsPrincipalIdealRing R] [Module.Free R C] [Module.Free R D] in
/-- The retraction of the differential of a tensor, written in tensors of cycles. -/
theorem rTensor_retraction_total (hd : d ∘ₗ d = 0) (hd' : d' ∘ₗ d' = 0) (π : C →ₗ[R] ker d)
    (hπd : π ∘ₗ d = Submodule.inclusion (range_le_ker hd) ∘ₗ d.rangeRestrict) (η : C ⊗[R] D)
    (β : range d ⊗[R] ker d')
    (hβ : lTensor (range d) (ker d').subtype β = rTensor D d.rangeRestrict η) :
    rTensor D π (total d d' ε η) = lTensor (ker d) (ker d').subtype
      (rTensor (ker d') (Submodule.inclusion (range_le_ker hd)) β +
        TensorProduct.map (π ∘ₗ ε) (Submodule.inclusion (range_le_ker hd') ∘ₗ d'.rangeRestrict)
          η) := by
  have e : rTensor D π ∘ₗ total d d' ε =
      rTensor D (π ∘ₗ d) + TensorProduct.map (π ∘ₗ ε) d' :=
    TensorProduct.ext' fun c e => by simp [total]
  rw [← LinearMap.comp_apply, e, LinearMap.add_apply, hπd, LinearMap.rTensor_comp,
    LinearMap.comp_apply, ← hβ, map_add]
  congr 1
  · rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor]
  · rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_map]
    rfl

/-- **A tensor of cycles that bounds has zero tensor of classes.** -/
theorem map_mkQ_eq_zero (hd : d ∘ₗ d = 0) (hd' : d' ∘ₗ d' = 0) (hε : ε ∘ₗ ε = LinearMap.id)
    (hanti : d ∘ₗ ε = -(ε ∘ₗ d)) (ξ : ker d ⊗[R] ker d') (η : C ⊗[R] D)
    (h : TensorProduct.map (ker d).subtype (ker d').subtype ξ = total d d' ε η) :
    TensorProduct.map ((range d).submoduleOf (ker d)).mkQ
      ((range d').submoduleOf (ker d')).mkQ ξ = 0 := by
  have := flat_submodule (ker d)
  obtain ⟨s, π, -, hπ, hπd⟩ := exists_retraction hd
  obtain ⟨β, hβ⟩ := exists_lTensor_subtype_eq hd hε hanti η (by
    rw [← h, ← LinearMap.comp_apply, LinearMap.rTensor_comp_map, d.comp_ker_subtype,
      TensorProduct.map_zero_left, LinearMap.zero_apply])
  have hl : rTensor D π (TensorProduct.map (ker d).subtype (ker d').subtype ξ) =
      lTensor (ker d) (ker d').subtype ξ := by
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_map, hπ]
    rfl
  rw [h, rTensor_retraction_total hd hd' π hπd η β hβ] at hl
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := ker d) (ker d').subtype
    (ker d').subtype_injective
  rw [← hinj hl, map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    LinearMap.map_comp_rTensor,
    (exact_inclusion_mkQ hd).linearMap_comp_eq_zero, TensorProduct.map_zero_left,
    LinearMap.zero_apply, zero_add, ← TensorProduct.map_comp,
    show ((range d').submoduleOf (ker d')).mkQ ∘ₗ
        Submodule.inclusion (range_le_ker hd') ∘ₗ d'.rangeRestrict = 0 by
      rw [← LinearMap.comp_assoc, (exact_inclusion_mkQ hd').linearMap_comp_eq_zero,
        LinearMap.zero_comp],
    TensorProduct.map_zero_right, LinearMap.zero_apply]

/-- **When one homology is flat a cycle is a tensor of cycles up to a boundary.** -/
theorem exists_tensor_cycles (hd : d ∘ₗ d = 0) (hd' : d' ∘ₗ d' = 0) (hε : ε ∘ₗ ε = LinearMap.id)
    (hanti : d ∘ₗ ε = -(ε ∘ₗ d))
    (hflat : Module.Flat R (classes d) ∨ Module.Flat R (classes d')) (x : C ⊗[R] D)
    (hx : total d d' ε x = 0) :
    ∃ ξ : ker d ⊗[R] ker d',
      x - TensorProduct.map (ker d).subtype (ker d').subtype ξ ∈ range (total d d' ε) := by
  have := flat_submodule (ker d)
  obtain ⟨s, π, hs, -, hπd⟩ := exists_retraction hd
  obtain ⟨β, hβ⟩ := exists_lTensor_subtype_eq hd hε hanti x (by rw [hx, map_zero])
  -- the boundary part has class zero in the second factor
  have hz := rTensor_retraction_total (ε := ε) hd hd' π hπd x β hβ
  rw [hx, map_zero] at hz
  have hz' := Module.Flat.lTensor_preserves_injective_linearMap (M := ker d) (ker d').subtype
    (ker d').subtype_injective (hz.symm.trans (map_zero _).symm)
  have hcls : lTensor (range d) ((range d').submoduleOf (ker d')).mkQ β = 0 := by
    have hj : Function.Injective
        (rTensor (classes d') (Submodule.inclusion (range_le_ker hd))) := by
      rcases hflat with hf | hf
      · exact (LinearMap.lTensor_inj_iff_rTensor_inj _ _).1
          (LinearMap.lTensor_injective_of_exact_of_flat _ (Submodule.mkQ_surjective _) _
            (Submodule.inclusion_injective _) (exact_inclusion_mkQ hd) _)
      · exact Module.Flat.rTensor_preserves_injective_linearMap _
          (Submodule.inclusion_injective _)
    apply hj
    have e := congrArg (lTensor (ker d) ((range d').submoduleOf (ker d')).mkQ) hz'
    rw [map_add, map_zero, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      LinearMap.lTensor_comp_map, ← LinearMap.comp_assoc,
      (exact_inclusion_mkQ hd').linearMap_comp_eq_zero, LinearMap.zero_comp,
      TensorProduct.map_zero_right, LinearMap.zero_apply, add_zero,
      LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor] at e
    rw [map_zero]
    exact e
  obtain ⟨β₁, rfl⟩ := (lTensor_exact (range d) (exact_inclusion_mkQ hd')
    (Submodule.mkQ_surjective _) β).1 hcls
  obtain ⟨γ, rfl⟩ := LinearMap.lTensor_surjective (range d) d'.surjective_rangeRestrict β₁
  -- remove it by a boundary; what is left is a cycle in the first factor
  set η := rTensor D (ε ∘ₗ s) γ with hη
  have hd₁ : rTensor D d (x - total d d' ε η) = 0 := by
    have e₁ : TensorProduct.map (d ∘ₗ ε) d' ∘ₗ rTensor D (ε ∘ₗ s) =
        rTensor D (range d).subtype ∘ₗ lTensor (range d) (ker d').subtype ∘ₗ
          lTensor (range d) (Submodule.inclusion (range_le_ker hd')) ∘ₗ
          lTensor (range d) d'.rangeRestrict :=
      TensorProduct.ext' fun b e => by
        have h₅ : d (ε (ε (s b))) = b.1 := by
          rw [show ε (ε (s b)) = s b from LinearMap.congr_fun hε (s b)]
          exact congrArg Subtype.val (LinearMap.congr_fun hs b)
        simp [h₅]
    rw [map_sub, rTensor_total hd, hη, ← LinearMap.comp_apply, e₁, sub_eq_zero]
    simp only [LinearMap.comp_apply]
    rw [hβ, ← LinearMap.rTensor_comp_apply]
    rfl
  obtain ⟨y, hy⟩ := (Module.Flat.rTensor_exact D (LinearMap.exact_subtype_ker_map d) _).1 hd₁
  have hty : total d d' ε (rTensor D (ker d).subtype y) = 0 := by
    rw [hy, map_sub, hx, zero_sub, neg_eq_zero, ← LinearMap.comp_apply,
      total_comp_total hd hd' hanti, LinearMap.zero_apply]
  have hy' : lTensor (ker d) d' y = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := D) (ker d).subtype
      (ker d).subtype_injective
    have e₂ : TensorProduct.map ε LinearMap.id ∘ₗ total d d' ε ∘ₗ rTensor D (ker d).subtype =
        rTensor D (ker d).subtype ∘ₗ lTensor (ker d) d' :=
      TensorProduct.ext' fun z e => by
        simp [total, show d z.1 = 0 from LinearMap.mem_ker.1 z.2,
          show ε (ε z.1) = z.1 from LinearMap.congr_fun hε z.1]
    rw [map_zero, ← LinearMap.comp_apply, ← e₂, LinearMap.comp_apply, LinearMap.comp_apply, hty,
      map_zero]
  obtain ⟨ξ, rfl⟩ :=
    (Module.Flat.lTensor_exact (ker d) (LinearMap.exact_subtype_ker_map d') _).1 hy'
  refine ⟨ξ, η, ?_⟩
  rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hy, sub_sub_cancel]

variable {P : Type*} [AddCommGroup P] [Module R P]

omit [IsDomain R] [IsPrincipalIdealRing R] [Module.Free R C] [Module.Free R D] in
/-- A map out of the tensor product of the classes that sends a tensor of cycles to its class
factors through the cycles of the tensor product. -/
theorem exists_cyclesMap (μ : classes d ⊗[R] classes d' →ₗ[R] P)
    (q : ker (total d d' ε) →ₗ[R] P)
    (hμ : ∀ (z : ker d) (z' : ker d') (x : ker (total d d' ε)), (x : C ⊗[R] D) = z.1 ⊗ₜ z'.1 →
      μ (Submodule.Quotient.mk z ⊗ₜ Submodule.Quotient.mk z') = q x) :
    ∃ J : ker d ⊗[R] ker d' →ₗ[R] ker (total d d' ε),
      (∀ ξ, (J ξ : C ⊗[R] D) = TensorProduct.map (ker d).subtype (ker d').subtype ξ) ∧
      μ ∘ₗ TensorProduct.map ((range d).submoduleOf (ker d)).mkQ
        ((range d').submoduleOf (ker d')).mkQ = q ∘ₗ J :=
  ⟨(TensorProduct.map (ker d).subtype (ker d').subtype).codRestrict _ fun ξ =>
      LinearMap.congr_fun (show total d d' ε ∘ₗ
          TensorProduct.map (ker d).subtype (ker d').subtype = 0 from
        TensorProduct.ext' fun z z' => by
          simp [total, show d z.1 = 0 from LinearMap.mem_ker.1 z.2,
            show d' z'.1 = 0 from LinearMap.mem_ker.1 z'.2]) ξ,
    fun _ => rfl, TensorProduct.ext' fun z z' => hμ z z' _ rfl⟩

/-- **The Künneth product is injective**: a map out of the tensor product of the classes that
sends a tensor of cycles to its class, in a module where exactly the boundaries vanish, is
injective. -/
theorem injective_of_compatible (hd : d ∘ₗ d = 0) (hd' : d' ∘ₗ d' = 0)
    (hε : ε ∘ₗ ε = LinearMap.id) (hanti : d ∘ₗ ε = -(ε ∘ₗ d))
    (μ : classes d ⊗[R] classes d' →ₗ[R] P) (q : ker (total d d' ε) →ₗ[R] P)
    (hq : ∀ x, q x = 0 → (x : C ⊗[R] D) ∈ range (total d d' ε))
    (hμ : ∀ (z : ker d) (z' : ker d') (x : ker (total d d' ε)), (x : C ⊗[R] D) = z.1 ⊗ₜ z'.1 →
      μ (Submodule.Quotient.mk z ⊗ₜ Submodule.Quotient.mk z') = q x) :
    Function.Injective μ := by
  obtain ⟨J, hJ₀, hJ⟩ := exists_cyclesMap μ q hμ
  refine (injective_iff_map_eq_zero μ).2 fun w hw => ?_
  obtain ⟨ξ, rfl⟩ := TensorProduct.map_surjective
    (Submodule.mkQ_surjective _) (Submodule.mkQ_surjective _) w
  rw [← LinearMap.comp_apply, hJ] at hw
  obtain ⟨η, hη⟩ := hq _ hw
  exact map_mkQ_eq_zero hd hd' hε hanti ξ η ((hJ₀ ξ).symm.trans hη.symm)

/-- **The Künneth product is onto when one homology is flat.** -/
theorem surjective_of_compatible (hd : d ∘ₗ d = 0) (hd' : d' ∘ₗ d' = 0)
    (hε : ε ∘ₗ ε = LinearMap.id) (hanti : d ∘ₗ ε = -(ε ∘ₗ d))
    (hflat : Module.Flat R (classes d) ∨ Module.Flat R (classes d'))
    (μ : classes d ⊗[R] classes d' →ₗ[R] P) (q : ker (total d d' ε) →ₗ[R] P)
    (hq : Function.Surjective q)
    (hq' : ∀ x : ker (total d d' ε), (x : C ⊗[R] D) ∈ range (total d d' ε) → q x = 0)
    (hμ : ∀ (z : ker d) (z' : ker d') (x : ker (total d d' ε)), (x : C ⊗[R] D) = z.1 ⊗ₜ z'.1 →
      μ (Submodule.Quotient.mk z ⊗ₜ Submodule.Quotient.mk z') = q x) :
    Function.Surjective μ := by
  obtain ⟨J, hJ₀, hJ⟩ := exists_cyclesMap μ q hμ
  intro p
  obtain ⟨x, rfl⟩ := hq p
  obtain ⟨ξ, hξ⟩ := exists_tensor_cycles hd hd' hε hanti hflat x.1 (LinearMap.mem_ker.1 x.2)
  refine ⟨TensorProduct.map ((range d).submoduleOf (ker d)).mkQ
    ((range d').submoduleOf (ker d')).mkQ ξ, ?_⟩
  rw [← LinearMap.comp_apply, hJ, LinearMap.comp_apply]
  refine (sub_eq_zero.1 ((map_sub q x (J ξ)).symm.trans (hq' (x - J ξ) ?_))).symm
  rwa [Submodule.coe_sub, hJ₀]

end Domain

end KhovanovStudies.KunnethPID
