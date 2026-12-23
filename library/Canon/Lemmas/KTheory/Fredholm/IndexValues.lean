import Canon.Lemmas.KTheory.Fredholm.BundleKernels
import Canon.Lemmas.KTheory.Fredholm.FamilyIndex

/-!
# Classes as indices of families

Over a compact Hausdorff space with trivial involution every class in the K-theory of Real bundles
that is zero at a point is the index of a family of Fredholm operators of `ℓ²` which is invertible
at that point, and there are no others.

## Main results

* `KTheory.KernelFrame.finrank_bundle`: the rank of the bundle of the kernels.
* `KTheory.exists_fredholmIndex_eq_iff`: the indices of families that are invertible at a point.
-/

open Topology ContinuousLinearMap Matrix FreeFermion
open FurtherTheory.KPair
open FurtherNotions (seqTail consZero)

noncomputable section

namespace KTheory

variable {X : RealSpace}

/-- The rank of the bundle of the kernels is the dimension of the kernels. -/
theorem KernelFrame.finrank_bundle {B : X.carrier → RealHilbert →L[ℝ] RealHilbert} {n : Type}
    [Fintype n] [DecidableEq n] (hX : ∀ x, X.conj x = x) (F : KernelFrame B n) (x : X.carrier) :
    Module.finrank ℂ ((F.bundle hX).bundle.E x) = Module.finrank ℝ (B x).ker := by
  let p := (F.b x ∘L F.a x).toLinearMap
  have hp : IsIdempotentElem p :=
    LinearMap.ext fun v => congrArg (F.b x) (F.a_b x _ (F.map_a x v))
  have hP : IsIdempotentElem (toLin' (complexifiedMatrix (F.b x ∘L F.a x))) :=
    (toLin'_mul _ _).symm.trans (congrArg toLin' ((F.projField hX).idem x))
  let e : p.range ≃ₗ[ℝ] (B x).ker := LinearEquiv.ofLinearMap
    ((F.a x).toLinearMap.restrict fun v _ => F.map_a x v)
    ((F.b x).toLinearMap.restrict fun v hv => ⟨F.b x v, congrArg (F.b x) (F.a_b x v hv)⟩)
    (LinearMap.ext fun v => Subtype.ext (F.a_b x v v.2))
    (LinearMap.ext fun v => Subtype.ext ((LinearMap.IsIdempotentElem.mem_range_iff hp).1 v.2))
  rw [← e.finrank_eq]
  refine Nat.cast_injective (R := ℂ) ?_
  refine (LinearMap.IsIdempotentElem.isProj_range _ hP).trace.symm.trans ?_
  rw [trace_toLin'_eq, ← Complex.ofReal_natCast,
    ← (LinearMap.IsIdempotentElem.isProj_range _ hp).trace, ← toLin'_toMatrix' p, trace_toLin'_eq]
  exact (AddMonoidHom.map_trace (algebraMap ℝ ℂ) _).symm

/-- Bundles with the same class have the same rank. -/
theorem finrank_eq_of_KR_eq [CompactSpace X.carrier] [T2Space X.carrier] {ξ η : RealBundle X}
    (h : KR.of ξ = KR.of η) (x : X.carrier) :
    Module.finrank ℂ (ξ.bundle.E x) = Module.finrank ℂ (η.bundle.E x) := by
  obtain ⟨γ, f, -⟩ := KR_of_eq_iff.1 h
  have (ζ : RealBundle X) : FiniteDimensional ℂ (ζ.bundle.E x) := by
    obtain ⟨N, ⟨e⟩⟩ := exists_embedding ζ.bundle
    exact .of_injective (e.map x) (e.inj x)
  have h' : Module.finrank ℂ (ξ.bundle.E x × γ.bundle.E x) =
    Module.finrank ℂ (η.bundle.E x × γ.bundle.E x) := (f x).finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod] at h'
  exact Nat.add_right_cancel h'

/-- A surjective operator whose kernel has dimension `m` is an invertible operator followed by `m`
shifts to the left. -/
theorem exists_isUnit_consZero_pow_mul_add {u : RealHilbert →L[ℝ] RealHilbert}
    (hu : Function.Surjective u) [FiniteDimensional ℝ u.ker] :
    ∃ K : RealHilbert →L[ℝ] RealHilbert, seqTail ^ Module.finrank ℝ u.ker * K = 0 ∧
      IsUnit (consZero ^ Module.finrank ℝ u.ker * u + K) := by
  set m := Module.finrank ℝ u.ker
  let e := (Module.finBasis ℝ u.ker).equivFunL
  let P := u.ker.orthogonalProjectionOnto
  have h0 (v) : (seqTail ^ m) (ofFirstEntries m v) = 0 := by
    ext k
    rw [seqTail_pow_apply, ofFirstEntries_apply, dif_neg (by omega)]
    rfl
  have hP (x : u.ker) : P x = x := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x
  refine ⟨ofFirstEntries m ∘L e.toContinuousLinearMap ∘L P, ContinuousLinearMap.ext fun x => h0 _,
    isUnit_iff_bijective.2 ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩⟩
  · replace hx : (consZero ^ m) (u x) + ofFirstEntries m (e (P x)) = 0 := hx
    have h1 : u x = 0 := by
      have := congrArg (seqTail ^ m) hx
      rw [map_add, h0, add_zero, map_zero] at this
      exact congr($(seqTail_pow_mul_consZero_pow m) (u x)).symm.trans this
    have h2 : e (P x) = 0 := funext fun i => by
      have := ofFirstEntries_apply m i (e (P x))
      rw [h1, map_zero, zero_add] at hx
      rw [hx, dif_pos i.2] at this
      exact this.symm
    rw [e.map_eq_zero_iff] at h2
    exact (congrArg Subtype.val (hP ⟨x, h1⟩)).symm.trans (congrArg Subtype.val h2)
  · obtain ⟨x, hx⟩ := hu ((seqTail ^ m) y)
    refine ⟨x - P x + e.symm (firstEntries m y), ?_⟩
    have hk (z : u.ker) : u z = 0 := z.2
    have h1 : u (x - P x + e.symm (firstEntries m y)) = (seqTail ^ m) y := by
      rw [map_add, map_sub, hk, hk, sub_zero, add_zero, hx]
    have h2 : P (x - P x + e.symm (firstEntries m y)) = e.symm (firstEntries m y) := by
      rw [map_add, map_sub, hP, hP, sub_self, zero_add]
    show (consZero ^ m) (u _) + ofFirstEntries m (e (P _)) = y
    rw [h1, h2, e.apply_symm_apply, ofFirstEntries_firstEntries, add_sub_cancel]

/-- **Classes as indices**: over a compact Hausdorff space with trivial involution the classes that
are zero at a point are the indices of the families that are invertible there. -/
theorem exists_fredholmIndex_eq_iff [CompactSpace X.carrier] [T2Space X.carrier]
    (hX : ∀ x, X.conj x = x) (x₀ : X.carrier) (k : KR X) :
    KR.pullback (X := X) (W := RealSpace.trivial PUnit.{1}) (.const _ x₀) (fun _ => (hX x₀).symm)
        k = 0 ↔
      ∃ T : C(X.carrier, RealHilbert →L[ℝ] RealHilbert),
        (∀ x, IsFredholm (T x)) ∧ IsUnit (T x₀) ∧ fredholmIndex hX T = k := by
  let W := RealSpace.trivial PUnit.{1}
  have : CompactSpace W.carrier := inferInstanceAs (CompactSpace PUnit)
  have : T2Space W.carrier := inferInstanceAs (T2Space PUnit)
  have hW (w : W.carrier) : W.conj w = w := rfl
  let f : C(W.carrier, X.carrier) := .const _ x₀
  have hf (w) : f (W.conj w) = X.conj (f w) := (hX x₀).symm
  change KR.pullback f hf k = 0 ↔ _
  constructor
  · intro h
    obtain ⟨ξ, N, _, _, rfl⟩ := exists_KR_eq_sub k
    obtain ⟨B, R, n, _, _, F, hBR, hB, i⟩ := exists_kernelFrame_isomorphic hX ξ
    have hs x : Function.Surjective (B x) := fun y => ⟨R x y, congr($hBR x y)⟩
    rw [map_sub, KR_pullback_of, KR_pullback_of, KR.of_congr (pullback_oneReal _ _),
      sub_eq_zero] at h
    have hm : Module.finrank ℝ (B x₀).ker = Fintype.card N := by
      obtain ⟨e, -⟩ := i
      refine (F.finrank_bundle hX x₀).symm.trans ((e x₀).finrank_eq.symm.trans
        ((finrank_eq_of_KR_eq h PUnit.unit).trans ((LinearEquiv.ofTop _ ?_).finrank_eq.trans
          (Module.finrank_fintype_fun_eq_card ℂ))))
      exact eq_top_iff.2 fun c _ => ⟨c, one_mulVec c⟩
    have := (hB x₀).finite_ker
    obtain ⟨K, hK, hu⟩ := exists_isUnit_consZero_pow_mul_add (hs x₀)
    rw [hm] at hK hu
    let T : C(X.carrier, RealHilbert →L[ℝ] RealHilbert) :=
      ⟨fun x => consZero ^ Fintype.card N * B x + K, by fun_prop⟩
    have hT x : seqTail ^ Fintype.card N * T x = B x := by
      show _ * (_ * B x + K) = B x
      rw [mul_add, hK, add_zero, ← mul_assoc, seqTail_pow_mul_consZero_pow, one_mul]
    obtain ⟨F', hF'⟩ : ∃ F' : KernelFrame (fun x => seqTail ^ Fintype.card N * T x) n,
        F'.bundle hX = F.bundle hX := by
      rw [show (fun x => seqTail ^ Fintype.card N * T x) = B from funext hT]
      exact ⟨F, rfl⟩
    refine ⟨T, fun x => isFredholm_shift_iff.1 ((hT x).symm ▸ hB x), hu, ?_⟩
    rw [fredholmIndex_eq hX T (fun x => (hT x).symm ▸ hs x) F', hF', KR.of_congr i]
    exact congrArg (_ - ·) ((map_nsmul (ofVect X) _ _).symm.trans
      (congrArg (ofVect X) (mk_oneReal_eq X N).symm))
  · rintro ⟨T, hT, hu, rfl⟩
    rw [pullback_fredholmIndex hX hW f hf hT]
    obtain ⟨hi, hs⟩ := isUnit_iff_bijective.1 hu
    let F : KernelFrame (fun w => seqTail ^ 0 * T.comp f w) Empty :=
      { a := 0
        b := 0
        map_a := fun _ _ => map_zero _
        a_b := fun _ x hx => (hi ((show T x₀ x = 0 from hx).trans (map_zero _).symm)).symm
        symm := fun _ _ _ => rfl }
    rw [fredholmIndex_eq hW (T.comp f) (k := 0) (fun _ => hs) F, zero_smul, sub_zero]
    exact (congrArg (ofVect W) (mk_fieldBundle_congr (F.projField hW) (projField_one W Empty)
      fun _ => Subsingleton.elim _ _)).trans (map_zero _)

end KTheory
