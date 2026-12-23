/-
The homology of a tensor product of two differential groups.
-/
import Canon.Lemmas.Algebra.FreeSubmodule
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.PicardGroup

/-!
# The homology of a tensor product of differential groups

A differential `d` on a free module that anticommutes with an involution `ε`, and a differential
`e` on another free module, give the differential `d ⊗ 1 + ε ⊗ e` on the tensor product.  No
gradings are needed: homotopies of the factors give homotopies of the product.

## Main definitions

* `Homology d`: the homology of an endomorphism.
* `tensorDifferential d ε e`: the differential of the tensor product.

## Main results

* `subsingleton_homology_tensor`: the product has no homology if the first factor has none.
* `nonempty_homology_tensor_equiv`: if the second factor has the homology of a point, the product
  has the homology of the first factor.
* `nonempty_homology_equiv_of_tensor`: if the product has the homology of a point, so has the first
  factor.
* `nontrivial_tensor_homology_of_tensor`: if the homology of the product does not vanish over a
  field, neither does that of the first factor.
-/

open LinearMap TensorProduct

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- The homology of an endomorphism: its kernel modulo the part of its image in the kernel. -/
abbrev Homology (d : Module.End R A) : Type _ :=
  ↥(ker d) ⧸ (range d).submoduleOf (ker d)

/-- The differential of the tensor product. -/
def tensorDifferential (d ε : Module.End R A) (e : Module.End R B) : Module.End R (A ⊗[R] B) :=
  map d 1 + map ε e

/-- A differential whose image is projective is homotopic to zero on a complement of a cycle, if its
other cycles are multiples of this one up to boundaries. -/
theorem exists_homotopy {e : Module.End R B} (he : e * e = 0) [Module.Projective R (range e)]
    (x : B) (q : ker e →ₗ[R] R) (hq : ∀ z : ker e, (z : B) ∈ range e → q z = 0)
    (hx : ∀ z : ker e, (z : B) - q z • x ∈ range e) :
    ∃ (p : B →ₗ[R] R) (k : Module.End R B), (∀ z : ker e, p z = q z) ∧
      e * k + k * e = 1 - p.smulRight x := by
  have he' : ∀ b, e (e b) = 0 := fun b => LinearMap.congr_fun he b
  obtain ⟨s, hs⟩ := Module.projective_lifting_property e.rangeRestrict LinearMap.id
    e.surjective_rangeRestrict
  have hs' : ∀ c : range e, e (s c) = c := fun c =>
    congrArg Subtype.val (LinearMap.congr_fun hs c)
  let r : B →ₗ[R] ker e := (1 - s ∘ₗ e.rangeRestrict).codRestrict (ker e) fun b => by
    simp [hs']
  have hr : ∀ b, (r b : B) = b - s (e.rangeRestrict b) := fun b => rfl
  have hr0 : ∀ z : B, e z = 0 → (r z : B) = z := fun z hz => by
    rw [hr, show e.rangeRestrict z = 0 from Subtype.ext hz, map_zero, sub_zero]
  let k : Module.End R B := s ∘ₗ ((ker e).subtype ∘ₗ r - (q ∘ₗ r).smulRight x).codRestrict
    (range e) fun b => hx (r b)
  refine ⟨q ∘ₗ r, k, fun z => congrArg q (Subtype.ext (hr0 z z.2)), LinearMap.ext fun b => ?_⟩
  have h1 : e (k b) = r b - q (r b) • x := hs' _
  have h2 : k (e b) = s (e.rangeRestrict b) := congrArg s (Subtype.ext (by
    change (r (e b) : B) - q (r (e b)) • x = e b
    rw [hr0 _ (he' b), hq _ ⟨b, (hr0 _ (he' b)).symm⟩, zero_smul, sub_zero]))
  change e (k b) + k (e b) = b - q (r b) • x
  rw [h1, h2, hr]
  abel

/-- An exact differential with a projective image is homotopic to zero. -/
theorem exists_contraction {e : Module.End R B} (he : e * e = 0) [Module.Projective R (range e)]
    (hx : ker e ≤ range e) : ∃ k : Module.End R B, e * k + k * e = 1 := by
  obtain ⟨p, k, -, hk⟩ := exists_homotopy he 0 0 (fun _ _ => rfl) fun z => by simpa using hx z.2
  exact ⟨k, by simpa using hk⟩

/-- A homotopy of the second factor gives one of the tensor product. -/
theorem tensorDifferential_homotopy {d ε : Module.End R A} (e k : Module.End R B) (hε : ε * ε = 1)
    (hdε : d * ε = -(ε * d)) :
    tensorDifferential d ε e * map ε k + map ε k * tensorDifferential d ε e =
      map 1 (e * k + k * e) := by
  simp only [tensorDifferential, add_mul, mul_add, ← TensorProduct.map_mul, hε, hdε, one_mul,
    mul_one]
  rw [map_add_right, ← neg_one_smul R (ε * d), map_smul_left]
  module

theorem tensorDifferential_mul_self {d ε : Module.End R A} {e : Module.End R B} (hd : d * d = 0)
    (hdε : d * ε = -(ε * d)) (he : e * e = 0) :
    tensorDifferential d ε e * tensorDifferential d ε e = 0 := by
  simp only [tensorDifferential, add_mul, mul_add, ← TensorProduct.map_mul, hd, he, hdε, one_mul,
    mul_one]
  rw [← neg_one_smul R (ε * d), map_smul_left, map_zero_left, map_zero_right]
  module

/-- A differential that is homotopic to zero, in other coordinates, is exact. -/
theorem ker_le_range_of_contraction {D : Module.End R A} {D' L : Module.End R B} (α : B ≃ₗ[R] A)
    (hα : D ∘ₗ α.toLinearMap = α.toLinearMap ∘ₗ D') (hL : D' * L + L * D' = 1) :
    ker D ≤ range D := fun y hy => by
  have hα' : ∀ z, D (α z) = α (D' z) := LinearMap.congr_fun hα
  have h1 : D' (L (α.symm y)) + L (D' (α.symm y)) = α.symm y := LinearMap.congr_fun hL _
  rw [α.injective ((hα' _).symm.trans (by rw [α.apply_symm_apply, mem_ker.1 hy, map_zero]) :
    α (D' (α.symm y)) = α 0), map_zero, add_zero] at h1
  exact ⟨α (L (α.symm y)), by rw [hα', h1, α.apply_symm_apply]⟩

/-- If the first factor is homotopic to zero, so is the tensor product. -/
theorem exists_contraction_left {d ε h : Module.End R A} {e : Module.End R B} (hd : d * d = 0)
    (hdε : d * ε = -(ε * d)) (he : e * e = 0) (hh : d * h + h * d = 1) :
    ∃ K, tensorDifferential d ε e * K + K * tensorDifferential d ε e = 1 := by
  have hD := tensorDifferential_mul_self hd hdε he
  set D := tensorDifferential d ε e with hD'
  set N : Module.End R (A ⊗[R] B) := map (ε * h + h * ε) e
  have hN : D * map h 1 + map h 1 * D = 1 + N := by
    simp only [hD', tensorDifferential, add_mul, mul_add, ← TensorProduct.map_mul, one_mul, mul_one]
    rw [← TensorProduct.map_one, ← hh, map_add_left,
      show N = map (ε * h) e + map (h * ε) e from map_add_left _ _ _]
    abel
  have hNN : N * N = 0 := by rw [← TensorProduct.map_mul, he, map_zero_right]
  have hDN : D * N = N * D := by
    have h1 : D * (1 + N) = (1 + N) * D := by
      rw [← hN, mul_add, add_mul, ← mul_assoc, hD, zero_mul, zero_add, mul_assoc _ D D, hD,
        mul_zero, add_zero, mul_assoc]
    simpa [mul_add, add_mul] using h1
  refine ⟨(1 - N) * map h 1, ?_⟩
  have h1 : D * ((1 - N) * map h 1) = (1 - N) * (D * map h 1) := by
    rw [← mul_assoc, ← mul_assoc, mul_sub, sub_mul 1 N D, hDN, mul_one, one_mul]
  rw [h1, mul_assoc, ← mul_add, hN, mul_add, sub_mul, sub_mul, hNN]
  simp

/-! ### Homology -/

theorem subsingleton_homology_iff {d : Module.End R A} :
    Subsingleton (Homology d) ↔ ker d ≤ range d := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf_eq_top]

/-- Homotopy equivalences induce equivalences of homologies. -/
theorem nonempty_homology_equiv {C : Type*} [AddCommGroup C] [Module R C] {d : Module.End R A}
    {D H : Module.End R C} {i : A →ₗ[R] C} {p : C →ₗ[R] A} (hi : D ∘ₗ i = i ∘ₗ d)
    (hp : p ∘ₗ D = d ∘ₗ p) (hpi : p ∘ₗ i = LinearMap.id) (hH : D * H + H * D = 1 - i ∘ₗ p) :
    Nonempty (Homology D ≃ₗ[R] Homology d) := by
  have hi' : ∀ a, D (i a) = i (d a) := LinearMap.congr_fun hi
  have hp' : ∀ c, p (D c) = d (p c) := LinearMap.congr_fun hp
  have hpi' : ∀ a, p (i a) = a := LinearMap.congr_fun hpi
  have hH' : ∀ c, D (H c) + H (D c) = c - i (p c) := LinearMap.congr_fun hH
  let f : ker D →ₗ[R] ker d := p.restrict fun c hc => by
    rw [mem_ker, ← hp', mem_ker.1 hc, map_zero]
  have hf : (range D).submoduleOf (ker D) ≤ ((range d).submoduleOf (ker d)).comap f := by
    rintro c ⟨b, hb⟩
    exact ⟨p b, (hp' b).symm.trans (congrArg p hb)⟩
  refine ⟨LinearEquiv.ofBijective (Submodule.mapQ _ _ f hf) ⟨?_, fun a => ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ c
    obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).1 hc
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨i a + H c, ?_⟩
    have h1 := hH' c
    rw [mem_ker.1 c.2, map_zero, add_zero] at h1
    rw [map_add, h1, hi', ha]
    exact add_sub_cancel _ _
  · obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
    exact ⟨Submodule.Quotient.mk ⟨i a, by rw [mem_ker, hi', mem_ker.1 a.2, map_zero]⟩,
      congrArg Submodule.Quotient.mk (Subtype.ext (hpi' a))⟩

/-- Over a flat module the homology vanishes if the differential becomes exact. -/
theorem subsingleton_tensor_homology_iff (K : Type*) [AddCommGroup K] [Module R K]
    [Module.Flat R K] {d : Module.End R A} (hd : d * d = 0) :
    Subsingleton (K ⊗[R] Homology d) ↔ ker (d.lTensor K) ≤ range (d.lTensor K) := by
  let d' : A →ₗ[R] ker d := d.codRestrict (ker d) (LinearMap.congr_fun hd)
  have hex : Function.Exact d' ((range d).submoduleOf (ker d)).mkQ := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ]
    ext z
    exact exists_congr fun a => ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
  have hex' := Module.Flat.lTensor_exact K hex
  have hd' : (ker d).subtype ∘ₗ d' = d := rfl
  have hd'' : d.lTensor K = (ker d).subtype.lTensor K ∘ₗ d'.lTensor K := by
    rw [← lTensor_comp, hd']
  constructor
  · intro h x hx
    obtain ⟨y, rfl⟩ := (Module.Flat.lTensor_exact K (LinearMap.exact_subtype_ker_map d) x).1 hx
    obtain ⟨w, rfl⟩ := (hex' y).1 (Subsingleton.elim _ _)
    exact ⟨w, LinearMap.congr_fun hd'' w⟩
  · intro h
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective K (Submodule.mkQ_surjective _) x
    obtain ⟨w, hw⟩ := h (show (ker d).subtype.lTensor K y ∈ ker (d.lTensor K) from
      (Module.Flat.lTensor_exact K (LinearMap.exact_subtype_ker_map d)).apply_apply_eq_zero y)
    rw [hd''] at hw
    rw [← Module.Flat.lTensor_preserves_injective_linearMap _ (ker d).subtype_injective hw]
    exact hex'.apply_apply_eq_zero w

/-! ### Extension of scalars -/

section Field

variable (K : Type*) [Field K] [Algebra R K] [Module.Flat R K] {d ε : Module.End R A}
  {e : Module.End R B}

/-- Over a field a differential without homology is homotopic to zero. -/
theorem exists_contraction_lTensor (hd : d * d = 0) (h : Subsingleton (K ⊗[R] Homology d)) :
    ∃ k : Module.End R (K ⊗[R] A), d.lTensor K * k + k * d.lTensor K = 1 := by
  have hdK : d.lTensor K * d.lTensor K = 0 := by rw [← lTensor_mul, hd, lTensor_zero]
  have := Module.Free.of_divisionRing K (range (d.baseChange K))
  obtain ⟨k, hk⟩ := exists_contraction (e := d.baseChange K)
    (LinearMap.ext fun y => LinearMap.congr_fun hdK y)
    fun y hy => (subsingleton_tensor_homology_iff K hd).1 h hy
  exact ⟨k.restrictScalars R, LinearMap.ext fun y => LinearMap.congr_fun hk y⟩

/-- If the first factor has no homology over a field, the tensor product has none. -/
theorem subsingleton_tensor_homology_left (hd : d * d = 0) (hdε : d * ε = -(ε * d))
    (he : e * e = 0) (h : Subsingleton (K ⊗[R] Homology d)) :
    Subsingleton (K ⊗[R] Homology (tensorDifferential d ε e)) := by
  obtain ⟨k, hk⟩ := exists_contraction_lTensor K hd h
  obtain ⟨L, hL⟩ := exists_contraction_left (ε := ε.lTensor K) (e := e)
    (by rw [← lTensor_mul, hd, lTensor_zero])
    (by rw [← lTensor_mul, hdε, lTensor_neg, lTensor_mul]) he hk
  refine (subsingleton_tensor_homology_iff K (tensorDifferential_mul_self hd hdε he)).2
    (ker_le_range_of_contraction (B := (K ⊗[R] A) ⊗[R] B) (TensorProduct.assoc R K A B) ?_ hL)
  ext
  simp [tensorDifferential]

/-- If the second factor has no homology over a field, the tensor product has none. -/
theorem subsingleton_tensor_homology_right (hd : d * d = 0) (hε : ε * ε = 1)
    (hdε : d * ε = -(ε * d)) (he : e * e = 0) (h : Subsingleton (K ⊗[R] Homology e)) :
    Subsingleton (K ⊗[R] Homology (tensorDifferential d ε e)) := by
  obtain ⟨k, hk⟩ := exists_contraction_lTensor K he h
  refine (subsingleton_tensor_homology_iff K (tensorDifferential_mul_self hd hdε he)).2
    (ker_le_range_of_contraction (TensorProduct.leftComm R K A B).symm ?_
      ((tensorDifferential_homotopy _ k hε hdε).trans (by rw [hk, TensorProduct.map_one])))
  ext
  simp [tensorDifferential]

/-- If the homology of the tensor product does not vanish over a field, neither does that of the
first factor. -/
theorem nontrivial_tensor_homology_of_tensor (hd : d * d = 0) (hdε : d * ε = -(ε * d))
    (he : e * e = 0) (h : Nontrivial (K ⊗[R] Homology (tensorDifferential d ε e))) :
    Nontrivial (K ⊗[R] Homology d) := by
  by_contra h'
  exact not_subsingleton _
    (subsingleton_tensor_homology_left K hd hdε he (not_nontrivial_iff_subsingleton.1 h'))

end Field

/-! ### The tensor product -/

section Tensor

variable [IsDomain R] [IsPrincipalIdealRing R] {d ε : Module.End R A} {e : Module.End R B}

/-- If the first factor has no homology, the tensor product has none. -/
theorem subsingleton_homology_tensor [Module.Free R A] (hd : d * d = 0) (hdε : d * ε = -(ε * d))
    (he : e * e = 0) (h : Subsingleton (Homology d)) :
    Subsingleton (Homology (tensorDifferential d ε e)) := by
  have := Submodule.free_of_free_of_isPrincipalIdealRing (range d)
  obtain ⟨h, hh⟩ := exists_contraction hd (subsingleton_homology_iff.1 h)
  obtain ⟨K, hK⟩ := exists_contraction_left hd hdε he hh
  exact subsingleton_homology_iff.2 (ker_le_range_of_contraction (.refl R _) rfl hK)

/-- **If the second factor has the homology of a point, the tensor product has the homology of the
first factor.** -/
theorem nonempty_homology_tensor_equiv [Module.Free R B] (hε : ε * ε = 1) (hdε : d * ε = -(ε * d))
    (he : e * e = 0) (h : Nonempty (Homology e ≃ₗ[R] R)) :
    Nonempty (Homology (tensorDifferential d ε e) ≃ₗ[R] Homology d) := by
  have := Submodule.free_of_free_of_isPrincipalIdealRing (range e)
  obtain ⟨u⟩ := h
  let q : ker e →ₗ[R] R := u.toLinearMap ∘ₗ ((range e).submoduleOf (ker e)).mkQ
  have hq : ∀ z : ker e, q z = 0 ↔ (z : B) ∈ range e := fun z =>
    u.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero _)
  obtain ⟨x, hx⟩ : ∃ x, q x = 1 := (u.surjective.comp (Submodule.mkQ_surjective _)) 1
  obtain ⟨p, k, hp, hk⟩ := exists_homotopy he (x : B) q (fun z => (hq z).2) fun z =>
    (hq (z - q z • x)).1 (by simp [hx])
  have hpe : ∀ b, p (e b) = 0 := fun b =>
    (hp ⟨e b, LinearMap.congr_fun he b⟩).trans ((hq _).2 ⟨b, rfl⟩)
  refine nonempty_homology_equiv (i := (TensorProduct.mk R A B).flip x)
    (p := (TensorProduct.rid R A).toLinearMap ∘ₗ map 1 p) (H := map ε k) ?_ ?_ ?_ ?_
  · ext a
    simp [tensorDifferential]
  · ext a b
    simp [tensorDifferential, hpe]
  · ext a
    simp [hp, hx]
  · rw [tensorDifferential_homotopy e k hε hdε, hk]
    ext a b
    simp [tmul_sub, tmul_smul]

/-- **If the tensor product has the homology of a point, so has the first factor.** -/
theorem nonempty_homology_equiv_of_tensor [Module.Free R A] [Module.Free R B] (hd : d * d = 0)
    (hε : ε * ε = 1) (hdε : d * ε = -(ε * d)) (he : e * e = 0)
    (h : Nonempty (Homology (tensorDifferential d ε e) ≃ₗ[R] R)) :
    Nonempty (Homology d ≃ₗ[R] R) := by
  obtain ⟨u⟩ := h
  obtain ⟨r, hr⟩ := d.exists_comp_subtype_eq_of_free LinearMap.id
  obtain ⟨r', hr'⟩ := e.exists_comp_subtype_eq_of_free LinearMap.id
  have hr0 : ∀ z (hz : d z = 0), r z = ⟨z, hz⟩ := fun z hz => LinearMap.congr_fun hr ⟨z, hz⟩
  have hr0' : ∀ z (hz : e z = 0), r' z = ⟨z, hz⟩ := fun z hz => LinearMap.congr_fun hr' ⟨z, hz⟩
  -- the product of the homologies is a quotient
  let φ : A ⊗[R] B →ₗ[R] Homology d ⊗[R] Homology e :=
    map (((range d).submoduleOf (ker d)).mkQ ∘ₗ r) (((range e).submoduleOf (ker e)).mkQ ∘ₗ r')
  have hφ : φ ∘ₗ tensorDifferential d ε e = 0 := by
    have h1 : ∀ a, Submodule.Quotient.mk (p := (range d).submoduleOf (ker d)) (r (d a)) = 0 :=
      fun a => (Submodule.Quotient.mk_eq_zero _).2
        ⟨a, (congrArg Subtype.val (hr0 _ (LinearMap.congr_fun hd a))).symm⟩
    have h2 : ∀ b, Submodule.Quotient.mk (p := (range e).submoduleOf (ker e)) (r' (e b)) = 0 :=
      fun b => (Submodule.Quotient.mk_eq_zero _).2
        ⟨b, (congrArg Subtype.val (hr0' _ (LinearMap.congr_fun he b))).symm⟩
    ext a b
    simp [tensorDifferential, φ, h1, h2]
  let ψ : Homology (tensorDifferential d ε e) →ₗ[R] Homology d ⊗[R] Homology e :=
    Submodule.liftQ _ (φ ∘ₗ (ker _).subtype) <| by
      rintro y ⟨w, hw⟩
      exact (congrArg φ hw).symm.trans (LinearMap.congr_fun hφ w)
  have hψ : Function.Surjective ψ := fun t => by
    induction t with
    | zero => exact ⟨0, map_zero _⟩
    | add t t' h h' =>
      obtain ⟨⟨y, rfl⟩, ⟨y', rfl⟩⟩ := And.intro h h'
      exact ⟨y + y', map_add _ _ _⟩
    | tmul a b =>
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
      refine ⟨Submodule.Quotient.mk ⟨(a : A) ⊗ₜ (b : B), ?_⟩, ?_⟩
      · simp [tensorDifferential, mem_ker.1 a.2, mem_ker.1 b.2]
      · exact congrArg₂ (fun a b => Submodule.Quotient.mk a ⊗ₜ[R] Submodule.Quotient.mk b)
          (hr0 a a.2) (hr0' b b.2)
  -- it does not vanish over the field of fractions
  let K := FractionRing R
  have hK : ¬ Subsingleton (K ⊗[R] (Homology d ⊗[R] Homology e)) := fun h => by
    have : Subsingleton (K ⊗[R] Homology d) ∨ Subsingleton (K ⊗[R] Homology e) := by
      by_contra! h'
      obtain ⟨h1, h2⟩ := h'
      have := (TensorProduct.AlgebraTensorModule.distribBaseChange R K (Homology d)
        (Homology e)).symm.injective.subsingleton
      exact not_subsingleton ((K ⊗[R] Homology d) ⊗[K] (K ⊗[R] Homology e)) this
    have : Subsingleton (K ⊗[R] Homology (tensorDifferential d ε e)) := this.elim
      (subsingleton_tensor_homology_left K hd hdε he)
      (subsingleton_tensor_homology_right K hd hε hdε he)
    exact not_subsingleton K ((TensorProduct.rid R K).symm ≪≫ₗ
      (u.lTensor K).symm).injective.subsingleton
  have hinj : Function.Injective (ψ ∘ₗ u.symm.toLinearMap) := by
    refine (injective_iff_map_eq_zero _).2 fun s hs => ?_
    by_contra hs0
    refine hK (subsingleton_of_forall_eq 0 fun t => ?_)
    induction t with
    | zero => rfl
    | add t t' h h' => rw [h, h', add_zero]
    | tmul c m =>
      obtain ⟨y, rfl⟩ := (hψ.comp u.symm.surjective) m
      have h1 : s • ψ (u.symm y) = 0 := by
        rw [← map_smul, ← map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, map_smul, map_smul]
        exact (congrArg (y • ·) hs).trans (smul_zero y)
      have h2 : s • ((algebraMap R K s)⁻¹ * c) = c := by
        rw [Algebra.smul_def, mul_inv_cancel_left₀]
        simpa using hs0
      rw [← h2, smul_tmul]
      exact (congrArg _ h1).trans (tmul_zero _ _)
  have e₁ := LinearEquiv.ofBijective _ ⟨hinj, hψ.comp u.symm.surjective⟩
  have := Module.Invertible.left e₁.symm
  exact Module.Invertible.free_iff_linearEquiv.1 inferInstance

end Tensor

end FurtherProofs.MonopoleKnot
