/-
Coverings of the ring without holes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Ring

/-!
# Pieces over the ring

A function on the ring has holes along its zeros.  Off the holes the ring has a covering which is a
piece: the label on the left is odd around the holes, and the label on the right is odd along the
ring.

## Main definitions

* `FurtherProofs.PropertyP.RingHole`: smooth functions on the ring.
* `FurtherProofs.PropertyP.RingHole.piece`: the covering off the zeros, with its projection
  `FurtherProofs.PropertyP.RingHole.base`.
* `FurtherProofs.PropertyP.crossingRing`, `FurtherProofs.PropertyP.smoothRing`,
  `FurtherProofs.PropertyP.foldRing`: the three ways to join the surfaces.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- The square of the distance to the core of the ring. -/
def ringHeight (q : ℂ × ℂ) : ℝ := Real.log ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2

theorem mem_ring {r : ℝ} {q : ℂ × ℂ} : q ∈ ring r ↔ q.1 ≠ 0 ∧ ringHeight q < r ^ 2 := Iff.rfl

theorem contDiffOn_log_norm : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => Real.log ‖q.1‖) {q | q.1 ≠ 0} :=
  (contDiff_fst.contDiffOn.norm ℝ fun _ hq => hq).log fun _ hq => norm_ne_zero_iff.2 hq

theorem contDiffOn_ringHeight : ContDiffOn ℝ ∞ ringHeight {q | q.1 ≠ 0} :=
  (contDiffOn_log_norm.pow 2).add (contDiff_snd.norm_sq ℝ).contDiffOn

theorem contDiffOn_ringBump : ContDiffOn ℝ ∞ ringBump {q | q.1 ≠ 0} :=
  Real.smoothTransition.contDiff.comp_contDiffOn
    ((contDiffOn_const.sub (contDiffOn_log_norm.pow 2)).sub (contDiff_snd.norm_sq ℝ).contDiffOn)

theorem isOpen_ring (r : ℝ) : IsOpen (ring r) :=
  contDiffOn_ringHeight.continuousOn.isOpen_inter_preimage
    (isOpen_ne_fun continuous_fst continuous_const) isOpen_Iio

/-- The constant frame of the ring. -/
def ringFrame (i : Fin 4) (q : ℂ × ℂ) : TangentSpace 𝓘(ℝ, ℂ × ℂ) q :=
  (![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] : Fin 4 → ℂ × ℂ) i

theorem sum_smul_ringFrame (c : Fin 4 → ℝ) (q : ℂ × ℂ) :
    ∑ i, c i • ringFrame i q = ((⟨c 0, c 1⟩, ⟨c 2, c 3⟩) : ℂ × ℂ) := by
  show ∑ i, c i • (![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] : Fin 4 → ℂ × ℂ) i = _
  simp [Fin.sum_univ_four, Complex.ext_iff, Prod.ext_iff]

theorem isLocalFrameOn_ringFrame : IsLocalFrameOn 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) ∞ ringFrame univ where
  linearIndependent {q} _ := Fintype.linearIndependent_iff.2 fun c hc => by
    have h : ((⟨c 0, c 1⟩, ⟨c 2, c 3⟩) : ℂ × ℂ) = 0 := (sum_smul_ringFrame c q).symm.trans hc
    simp only [Prod.ext_iff, Complex.ext_iff] at h
    exact Fin.forall_fin_succ.2 ⟨h.1.1, Fin.forall_fin_succ.2 ⟨h.1.2, Fin.forall_fin_two.2 h.2⟩⟩
  generating {q} _ v _ := (Submodule.mem_span_range_iff_exists_fun ℝ).2
    ⟨_, sum_smul_ringFrame ![v.1.re, v.1.im, v.2.re, v.2.im] q⟩
  contMDiffOn i := contMDiffOn_vectorSpace_iff_contDiffOn.2 contDiffOn_const

/-- A smooth function on the ring. -/
structure RingHole where
  /-- The function. -/
  toFun : ℂ × ℂ → ℂ
  contDiffOn : ContDiffOn ℝ ∞ toFun (ring 3)

namespace RingHole

instance : CoeFun RingHole fun _ => ℂ × ℂ → ℂ := ⟨toFun⟩

variable (F : RingHole) (m : ℕ)

/-- The ring without the holes. -/
def part : Opens (ℂ × ℂ) where
  carrier := {q | q ∈ ring 3 ∧ F q ≠ 0}
  is_open' := F.contDiffOn.continuousOn.isOpen_inter_preimage (isOpen_ring 3) isOpen_ne

/-- The functions whose square roots define the covering. -/
def label : Fin 2 → ℂ × ℂ → ℂ := ![fun q => q.1 ^ m * F q, Prod.fst]

theorem isLabelling : IsLabelling 𝓘(ℝ, ℂ × ℂ) (F.label m) F.part where
  contMDiffOn := Fin.forall_fin_two.2 ⟨((contDiff_fst.pow m).contDiffOn.mul
    (F.contDiffOn.mono fun _ hq => hq.1)).contMDiffOn, contDiff_fst.contMDiff.contMDiffOn⟩
  ne_zero := Fin.forall_fin_two.2
    ⟨fun _ hq => mul_ne_zero (pow_ne_zero m hq.1.1) hq.2, fun _ hq => hq.1.1⟩

theorem finrank_ring : finrank ℝ (ℂ × ℂ) = 4 := by simp

/-- **The covering of the ring without the holes.** -/
def piece : Piece (Fin 2 → ℤˣ) pairTwist :=
  (F.isLabelling m).piece finrank_ring isLocalFrameOn_ringFrame

/-- The projection of the covering. -/
def base : F.piece m → ℂ × ℂ := (F.isLabelling m).base finrank_ring isLocalFrameOn_ringFrame

variable {F m}

theorem base_mem (x : F.piece m) : F.base m x ∈ F.part := IsLabelling.base_mem x

theorem base_smul (g : Fin 2 → ℤˣ) (x : F.piece m) : F.base m (g • x) = F.base m x :=
  IsLabelling.base_smul g x

theorem contMDiff_base : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞ (F.base m) := IsLabelling.contMDiff_base

theorem mfderiv_base_frame (i : Fin 4) (x : F.piece m) :
    mfderiv (𝓡 4) 𝓘(ℝ, ℂ × ℂ) (F.base m) x ((F.piece m).frame i x) = ringFrame i (F.base m x) :=
  IsLabelling.mfderiv_base_frame i x

/-- The points of the covering over one point are an orbit. -/
theorem base_eq_iff {x y : F.piece m} : F.base m x = F.base m y ↔ ∃ g : Fin 2 → ℤˣ, g • x = y :=
  IsLabelling.base_eq_iff

theorem range_base : range (F.base m) = F.part := IsLabelling.range_base

end RingHole

private theorem contDiffOn_ofReal {f : ℂ × ℂ → ℝ} (h : ContDiffOn ℝ ∞ f {q | q.1 ≠ 0}) :
    ContDiffOn ℝ ∞ (fun q => (f q : ℂ)) (ring 3) :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn (h.mono fun _ hq => hq.1)

/-- Surfaces which cross at different times. -/
def crossingRing : RingHole where
  toFun := crossingHole
  contDiffOn := (contDiff_snd.pow 2).contDiffOn.add (((contDiffOn_ofReal contDiffOn_log_norm).sub
    ((contDiffOn_ofReal contDiffOn_ringBump).mul contDiffOn_const)).pow 2)

/-- The surfaces are joined so that the orientations fit. -/
def smoothRing : RingHole where
  toFun := smoothHole
  contDiffOn := ((contDiff_snd.pow 2).contDiffOn.add ((contDiffOn_ofReal
    contDiffOn_log_norm).pow 2)).add ((contDiffOn_ofReal contDiffOn_ringBump).div_const 2)

/-- The surfaces are joined in the other way. -/
def foldRing : RingHole where
  toFun := foldHole
  contDiffOn := by
    have h := contDiffOn_ofReal contDiffOn_log_norm
    refine ((((contDiffOn_ofReal (contDiff_snd.norm_sq ℝ).contDiffOn).sub (h.pow 2)).sub
      ((((contDiffOn_const (c := (2 : ℂ))).mul h).mul (contDiffOn_ofReal
        (Complex.reCLM.contDiff.comp contDiff_snd).contDiffOn)).mul
          (contDiffOn_const (c := Complex.I)))).add
            ((contDiffOn_ofReal contDiffOn_ringBump).div_const 2)).congr fun q _ => ?_
    rw [foldHole, ← Complex.ofReal_pow]
    rfl

end FurtherProofs.PropertyP
