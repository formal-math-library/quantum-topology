import Canon.Lemmas.BandInsulator.GradedModel
import Canon.Lemmas.FurtherNotions.FredholmK.BandClass
import Canon.Lemmas.FurtherNotions.FredholmK.IsometricBand

/-!
# Second gradations supported on a bundle of finite rank

If two gradations of a twisted Hilbert bundle agree on the orthogonal complement of a twisted bundle
of finite rank, their class in Karoubi's group is that of the triple of their restrictions.

## Main definitions

* `FurtherNotions.TwistedHilbertBundle.SecondGradation.IsSupport`: such an embedded triple.

## Main results

* `FurtherNotions.TwistedHilbertBundle.SecondGradation.IsSupport.bandClass_eq`: its class.
-/

noncomputable section

open KTheory Matrix Bundle
open scoped InnerProductSpace

namespace FurtherNotions

namespace TwistedHilbertBundle.SecondGradation

open FreeFermion (cj cjVec sgn)

variable {τ : EquivariantTwist} {H : TwistedHilbertBundle τ} (η : H.SecondGradation)

/-- A triple embedded in a twisted Hilbert bundle with two gradations, which restrict to those of
the triple and agree on the orthogonal complement. -/
structure IsSupport (T : GradationTriple τ)
    (ψ : ∀ x, T.toTwistedBundle.bundle.E x →ₗ[ℂ] H.fiber) : Prop where
  /-- The maps are injective. -/
  injective : ∀ x, Function.Injective (ψ x)
  /-- They are continuous. -/
  continuous : Continuous fun p : TotalSpace ℂ T.toTwistedBundle.bundle.E => ψ p.proj p.snd
  /-- They commute with the actions. -/
  map_op : ∀ e x v, ψ _ (T.toTwistedBundle.op e rfl v) = H.op e x (ψ x v)
  /-- They carry the first gradation along. -/
  map_first : ∀ x v, ψ x (T.first.toFun x v) = H.grading x (ψ x v)
  /-- They carry the second gradation along. -/
  map_second : ∀ x v, ψ x (T.second.toFun x v) = η.toFun x (ψ x v)
  /-- The gradations agree on the complement. -/
  diff_eq_zero : ∀ x w, (∀ v, ⟪ψ x v, w⟫_ℂ = 0) → η.diff x w = 0

variable {η}

/-- An isomorphic triple is a support, too. -/
lemma IsSupport.of_iso {T T' : GradationTriple τ}
    {ψ : ∀ x, T.toTwistedBundle.bundle.E x →ₗ[ℂ] H.fiber} (h : η.IsSupport T ψ) (hi : T.Iso T') :
    ∃ ψ', η.IsSupport T' ψ' := by
  obtain ⟨f, hf, h₁, h₂⟩ := hi
  refine ⟨fun x => (ψ x).comp (f x).symm.toLinearMap,
    fun x => (h.injective x).comp (f x).symm.injective, h.continuous.comp hf.continuous_symm,
    fun e x v => ?_, fun x v => ?_, fun x v => ?_,
    fun x w hw => h.diff_eq_zero x w fun v => by simpa using hw (f x v)⟩
  · show ψ _ ((f _).symm _) = H.op e x (ψ x ((f x).symm v))
    rw [← h.map_op, hf.symm.map_op]
  · show ψ x ((f x).symm _) = H.grading x (ψ x ((f x).symm v))
    rw [← h.map_first, ← (f x).symm_apply_apply (T.first.toFun x _), h₁,
      LinearEquiv.apply_symm_apply]
  · show ψ x ((f x).symm _) = η.toFun x (ψ x ((f x).symm v))
    rw [← h.map_second, ← (f x).symm_apply_apply (T.second.toFun x _), h₂,
      LinearEquiv.apply_symm_apply]

variable {n : Type} [Fintype n] [DecidableEq n] {B : BandFrame τ n} {A A' : τ.space → Matrix n n ℂ}
  {hA : B.IsOddField A} {hs : ∀ x, A x * A x = B.P x} {hA' : B.IsOddField A'}
  {hs' : ∀ x, A' x * A' x = B.P x} {φ : ∀ x, B.twisted.bundle.E x →ₗ[ℂ] H.fiber}

/-- The image of a vector of coefficients, projected to the band. -/
def imageVec (φ : ∀ x, B.twisted.bundle.E x →ₗ[ℂ] H.fiber) (x : τ.space) : (n → ℂ) →ₗ[ℂ] H.fiber :=
  (φ x).comp (B.P x).mulVecLin.rangeRestrict

/-- The image of a vector as a combination. -/
lemma sum_imageVec (x : τ.space) (z : n → ℂ) :
    ∑ j, z j • imageVec φ x (Pi.single j 1) = imageVec φ x z := by
  simp only [← map_smul, ← map_sum]
  congr 1
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- The image of a matrix column. -/
lemma sum_imageVec_col (x : τ.space) (A : Matrix n n ℂ) (j : n) :
    ∑ i, A i j • imageVec φ x (Pi.single i 1) = imageVec φ x (A *ᵥ Pi.single j 1) := by
  rw [← sum_imageVec, mulVec_single_one]
  rfl

/-- On the band the image is that of the embedding. -/
lemma imageVec_coe (x : τ.space) (v : B.twisted.bundle.E x) : imageVec φ x v.1 = φ x v :=
  congrArg (φ x) (Subtype.ext ((FreeFermion.mem_range_mulVecLin_iff (B.idem x)).1 v.2))

/-- The image of a projected vector. -/
lemma imageVec_proj (x : τ.space) (z : n → ℂ) : imageVec φ x (B.P x *ᵥ z) = imageVec φ x z :=
  imageVec_coe x ((B.P x).mulVecLin.rangeRestrict z)

namespace IsSupport

variable (h : η.IsSupport (B.triple hA hs hA' hs') φ)

include h

/-- The second gradation of an image. -/
lemma second_imageVec (x : τ.space) (z : n → ℂ) :
    η.toFun x (imageVec φ x z) = imageVec φ x (A' x *ᵥ z) := by
  refine (h.map_second x ((B.P x).mulVecLin.rangeRestrict z)).symm.trans ?_
  rw [← imageVec_coe]
  show imageVec φ x (A' x *ᵥ (B.P x *ᵥ z)) = _
  rw [mulVec_mulVec, hA'.mul_proj]

/-- The images of the basis vectors of a band. -/
lemma isBandHom (hh : ∀ x, (A x).IsHermitian) :
    H.IsBandHom B A fun x j => imageVec φ x (Pi.single j 1) where
  sign := ⟨hA, hh, hs⟩
  continuous := continuous_pi fun j => by
    have d := FreeFermion.rangeBundle_isInducing (P := B.P) (hc := B.P.continuous) (hP := B.idem)
    exact h.continuous.comp (show Continuous fun x =>
      (⟨x, (B.P x).mulVecLin.rangeRestrict (Pi.single j 1)⟩ : TotalSpace ℂ B.twisted.bundle.E) from
      d.continuous_iff.2 (continuous_id.prodMk (B.P.continuous.matrix_mulVec continuous_const)))
  proj x j := by rw [sum_imageVec_col, imageVec_proj]
  equivariant e x j := by
    have hu : cjVec (τ.antiFlag e) (Pi.single j (1 : ℂ)) = Pi.single j 1 := by
      funext l
      cases τ.antiFlag e <;> simp [cjVec, Pi.single_apply, apply_ite]
    rw [sum_imageVec_col]
    refine (h.map_op e x ((B.P x).mulVecLin.rangeRestrict (Pi.single j 1))).symm.trans ?_
    refine (imageVec_coe _ _).symm.trans ?_
    show imageVec φ _ (B.U e x *ᵥ cjVec _ (B.P x *ᵥ Pi.single j 1)) = _
    rw [← FreeFermion.cj_mulVec, mulVec_mulVec, B.mul_proj, hu]
  graded x j := by
    rw [sum_imageVec_col]
    refine (h.map_first x ((B.P x).mulVecLin.rangeRestrict (Pi.single j 1))).symm.trans ?_
    rw [← imageVec_coe]
    show imageVec φ x (A x *ᵥ (B.P x *ᵥ Pi.single j 1)) = _
    rw [mulVec_mulVec, hA.mul_proj]

/-- The class of the gradations is that of their restrictions to a band with Hermitian field. -/
lemma bandClass_eq_triple [CompactSpace τ.space] [τ.kernel.FiniteIndex]
    (hh : ∀ x, (A x).IsHermitian) (hk : ∀ x, IsCompactOperator (η.diff x)) :
    η.bandClass hk = KaroubiK.mk (B.triple hA hs hA' hs') := by
  have hb := h.isBandHom hh
  obtain ⟨r, r', hr, hr', hl, hrr, hcomm, hg⟩ := hb.exists_isometric fun x z hz h0 => by
    rw [sum_imageVec, ← hz] at h0
    have h1 := congrArg Subtype.val (h.injective x (h0.trans (map_zero (φ x)).symm))
    change B.P x *ᵥ (B.P x *ᵥ z) = 0 at h1
    rwa [hz, hz] at h1
  have hu := hb.comp hr hb.sign hcomm
  set u := fun x j => ∑ i, r x i j • imageVec φ x (Pi.single i 1) with hudef
  have hcol : ∀ x (D : Matrix n n ℂ) j,
      ∑ i, D i j • u x i = imageVec φ x ((r x * D) *ᵥ Pi.single j 1) := fun x D j => by
    rw [hudef, sum_smul_sum_smul, sum_imageVec_col]
  have hC : ∀ x, gram (η.toFun x) (u x) = r' x * A' x * r x := fun x => by
    have e : ∀ j, η.toFun x (u x j) = ∑ i, (r' x * A' x * r x) i j • u x i := fun j => by
      rw [hcol, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hrr, hA'.proj_mul, hudef]
      show η.toFun x (∑ i, r x i j • _) = _
      rw [sum_imageVec_col, h.second_imageVec, mulVec_mulVec]
    rw [gram_eq_mul e, hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hr'.proj_mul]
  have hsign : B.IsSign fun x => r' x * A' x * r x := by
    refine ⟨?_, fun x => ?_, fun x => ?_⟩
    · simpa only [hC] using hu.isOddField_gram η.toFun.continuous η.isField.op_apply
    · rw [← hC]
      exact Matrix.ext fun i j => (inner_conj_symm _ _).trans
        ((η.isField.isSelfAdjoint x).isSymmetric (u x i) (u x j))
    · calc r' x * A' x * r x * (r' x * A' x * r x) =
            r' x * (A' x * (r x * r' x) * A' x) * r x := by simp only [Matrix.mul_assoc]
        _ = B.P x := by rw [hrr, hA'.mul_proj, hs', hr'.mul_proj, hl]
  have hcap : η.IsCaptured u := fun x w => by
    set d := η.diff x w
    set y := d - ∑ j, ⟪u x j, d⟫_ℂ • u x j with hy
    have h1 : ∀ i, ⟪u x i, y⟫_ℂ = 0 := hu.inner_sub_sum (hg x) d
    have h2 : η.diff x y = 0 := h.diff_eq_zero x y fun v => by
      have e : φ x v = ∑ j, (r' x *ᵥ v.1) j • u x j := by
        rw [hudef, ← sum_mulVec_smul, mulVec_mulVec, hrr, sum_imageVec, imageVec_proj, imageVec_coe]
      rw [e, sum_inner]
      exact Finset.sum_eq_zero fun j _ => by rw [inner_smul_left, h1, mul_zero]
    have h3 : ⟪y, d⟫_ℂ = 0 := by rw [← η.inner_diff, h2, inner_zero_left]
    have h4 : ‖d‖ ^ 2 = ∑ j, ‖⟪u x j, d⟫_ℂ‖ ^ 2 := by
      rw [hy, inner_sub_left, sub_eq_zero, inner_self_eq_norm_sq_to_K, sum_inner] at h3
      refine Complex.ofReal_injective ?_
      rw [Complex.ofReal_sum, Complex.ofReal_pow]
      exact h3.trans (Finset.sum_congr rfl fun j _ => by
        rw [inner_smul_left, Complex.conj_mul', Complex.ofReal_pow])
    rw [h4]
    exact le_add_of_nonneg_right (by positivity)
  have hcomp : η.compress A u = fun x => r' x * A' x * r x := funext fun x => by
    have e : gram (η.diff x) (u x) = gram (η.toFun x) (u x) - gram (H.grading x) (u x) := by
      ext i j
      exact inner_sub_right _ _ _
    rw [compress, e, hC, gram_eq_mul (hu.graded x), hg, hA.proj_mul, add_sub_cancel]
  rw [bandClass_eq _ hk (hu.isBandMap hg) hcap, IsBandMap.cls, signClass_congr _ _ hsign (by
    rw [hcomp, hsign.flatField_eq])]
  refine (KaroubiK.mk_iso ⟨_, BandFrame.isIsoMap_isoMap hr' hr hrr hl, fun x v => Subtype.ext ?_,
    fun x v => Subtype.ext ?_⟩).symm
  · have e : r' x * A x = A x * r' x :=
      calc r' x * A x = r' x * (A x * r x) * r' x := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hrr, hA.mul_proj]
        _ = A x * r' x := by rw [hcomm, ← Matrix.mul_assoc, hl, hA.proj_mul]
    show r' x *ᵥ (A x *ᵥ v.1) = A x *ᵥ (r' x *ᵥ v.1)
    rw [mulVec_mulVec, mulVec_mulVec, e]
  · show r' x *ᵥ (A' x *ᵥ v.1) = (r' x * A' x * r x) *ᵥ (r' x *ᵥ v.1)
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hrr, Matrix.mul_assoc, hA'.mul_proj]

omit h in
/-- **The class of two gradations that agree away from a bundle of finite rank** is that of their
restrictions to it. -/
theorem bandClass_eq [CompactSpace τ.space] [T2Space τ.space] [τ.kernel.FiniteIndex]
    {T : GradationTriple τ}
    {ψ : ∀ x, T.toTwistedBundle.bundle.E x →ₗ[ℂ] H.fiber} (h : η.IsSupport T ψ)
    (hk : ∀ x, IsCompactOperator (η.diff x)) : η.bandClass hk = KaroubiK.mk T := by
  classical
  let +nondep : Fintype (τ.sym ⧸ τ.kernel) := Fintype.ofFinite _
  obtain ⟨N, B, A, A', hA, hs, hA', hs', hh, hi⟩ := T.exists_band
  obtain ⟨φ, hφ⟩ := h.of_iso hi
  rw [hφ.bandClass_eq_triple hh hk, KaroubiK.mk_iso hi]

end IsSupport

end TwistedHilbertBundle.SecondGradation

end FurtherNotions

end
