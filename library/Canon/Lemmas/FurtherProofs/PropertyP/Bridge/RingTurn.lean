/-
The frame over the ring in a cylinder with holes.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CircleTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingPiece
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Roots
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.CoordinateMatrix
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Descend
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameSign

/-!
# Frames over a ring

A ring in a cylinder with holes has its own frame, and the cylinder has another one.  Over the ring
the two differ by a homotopy, a change of the complex structure and a power of the function whose
root is odd along the ring.  The homotopy is cut off near the boundary of the ring, so that it is
defined on the cylinder.

## Main results

* `FurtherProofs.PropertyP.HoledCylinder.IsRing.exists_extend`: homotopies over the ring are cut
  off.
* `FurtherProofs.PropertyP.HoledCylinder.IsRing.exists_turn`: the frame over the ring.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter TopologicalSpace
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The ring is covered by the product of the line with a ball. -/
theorem ringHeight_exp (ζ z : ℂ) : ringHeight (Complex.exp ζ, z) = ζ.re ^ 2 + ‖z‖ ^ 2 := by
  rw [ringHeight, Complex.norm_exp, Real.log_exp]

theorem isLocalDiffeomorphAt_exp_prod (q : ℂ × ℂ) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ)
    𝓘(ℝ, ℂ × ℂ) ∞ (fun q : ℂ × ℂ => (Complex.exp q.1, q.2)) q := by
  have h2 := (isLocalDiffeomorphAt_of_analyticAt (f := Complex.exp) (z := q.1)
    (by fun_prop) (by rw [Complex.deriv_exp]; exact Complex.exp_ne_zero _)).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph q.2)
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2

theorem contDiffAt_div_norm {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (fun z : ℂ => z / ‖z‖) z :=
  contDiffAt_id.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℝ hz)).inv
    (by simpa using hz))

theorem norm_div_norm {z : ℂ} (hz : z ≠ 0) : ‖z / ‖z‖‖ = 1 := by
  rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]

/-- The ring is a circle times a ball. -/
theorem exists_ringPoint : ∃ P : ℝ × ℝ × ℂ → ℂ × ℂ, ContDiff ℝ ∞ P ∧ (∀ p, P p ∈ ring 3) ∧
    (∀ θ b, P (θ + 2 * Real.pi, b) = P (θ, b)) ∧
    ∀ ζ z, ringHeight (Complex.exp ζ, z) ≤ 7 → P (ζ.im, ζ.re, z) = (Complex.exp ζ, z) := by
  let s (b : ℝ × ℂ) : ℝ := Real.smoothTransition (8 - (b.1 ^ 2 + ‖b.2‖ ^ 2))
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_fst.pow 2).add (contDiff_snd.norm_sq ℝ)))
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => ((s p.2 * p.2.1 : ℝ) + p.1 * Complex.I : ℂ) :=
    (Complex.ofRealCLM.contDiff.comp ((hs.comp contDiff_snd).mul (contDiff_fst.comp
      contDiff_snd))).add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
  refine ⟨fun p => (Complex.exp ((s p.2 * p.2.1 : ℝ) + p.1 * Complex.I), s p.2 • p.2.2),
    h1.cexp.prodMk (by fun_prop), fun p => ⟨Complex.exp_ne_zero _, ?_⟩, fun θ b => ?_,
      fun ζ z hζ => ?_⟩
  · have h2 := ringHeight_exp ((s p.2 * p.2.1 : ℝ) + p.1 * Complex.I) (s p.2 • p.2.2)
    refine h2.trans_lt ?_
    have h3 : 0 ≤ s p.2 := Real.smoothTransition.nonneg _
    have h4 : s p.2 ≤ 1 := Real.smoothTransition.le_one _
    rw [norm_smul, Real.norm_of_nonneg h3]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero, mul_pow]
    rw [← mul_add]
    rcases le_total 8 (p.2.1 ^ 2 + ‖p.2.2‖ ^ 2) with h5 | h5
    · have h6 : s p.2 = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [h6]
      norm_num
    · refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ h3 h4)).trans_lt
        (h5.trans_lt (by norm_num))
  · have h2 : ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        θ * Complex.I + 2 * Real.pi * Complex.I := by
      push_cast
      ring
    simp only [h2, ← add_assoc, Complex.exp_periodic _]
  · rw [ringHeight_exp] at hζ
    have h2 : s (ζ.re, z) = 1 := Real.smoothTransition.one_of_one_le (by simp only; linarith)
    simp only [h2, one_mul, one_smul, Complex.re_add_im]

namespace HoledCylinder.IsRing

variable {C : HoledCylinder} {κ : ℂ × ℂ → ℝ × C} {F : ℂ × ℂ → ℂ} (h : C.IsRing κ F)

include h

theorem isLocalDiffeomorphAt {q : ℂ × ℂ} (hq : q ∈ ring 3) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ).prod (𝓡 3)) ∞ κ q := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (eventually_of_mem ((isOpen_ring 3).mem_nhds hq) fun p hp =>
      h.contMDiffOn.contMDiffAt ((isOpen_ring 3).mem_nhds hp)) ?_
  obtain ⟨A, hA, hA'⟩ := h.exists_matrix hq
  let b := isLocalFrameOn_ringFrame.toBasisAt (mem_univ q)
  have h1 := bijective_of_matrix ((isLocalFrameOn_cylinderFrame C.isLocalFrameOn).toBasisAt
    (mem_univ (κ q))) hA.ne' (D := (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ).prod (𝓡 3)) κ q).toLinearMap ∘ₗ
      b.equivFun.symm.toLinearMap) fun i => by
        have h2 : b.equivFun.symm (Pi.single i 1) = ringFrame i q := by
          rw [Module.Basis.equivFun_symm_apply]
          simp [b, Pi.single_apply]
        refine (congrArg (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ).prod (𝓡 3)) κ q) h2).trans ((hA' i).trans ?_)
        simp
  convert h1.comp b.equivFun.bijective using 1
  exact funext fun v => congrArg (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ).prod (𝓡 3)) κ q)
    (b.equivFun.symm_apply_apply v).symm

/-- **Homotopies over the ring are cut off** near its boundary. -/
theorem exists_extend {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : ℝ × ℂ × ℂ → V}
    (hg : ContDiff ℝ ∞ g) {c : V} (hg0 : ∀ p, g (0, p) = c)
    (hgp : ∀ t ζ z, g (t, ζ + 2 * Real.pi * Complex.I, z) = g (t, ζ, z)) :
    ∃ G : ℝ × ℝ × C → V, ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, V) ∞ G ∧
      (∀ p, G (0, p) = c) ∧ (∀ p, G p ∈ range g) ∧ ∀ t ζ z, ringHeight (Complex.exp ζ, z) ≤ 7 →
        G (t, κ (Complex.exp ζ, z)) = g (t, ζ, z) := by
  let η (p : ℂ × ℂ) : ℝ := p.1.re ^ 2 + ‖p.2‖ ^ 2
  have hη : ContDiff ℝ ∞ η := ((Complex.reCLM.contDiff.comp contDiff_fst).pow 2).add
    (contDiff_snd.norm_sq ℝ)
  have hηr (p : ℂ × ℂ) : ringHeight (Complex.exp p.1, p.2) = η p := ringHeight_exp _ _
  let β (p : ℂ × ℂ) : ℝ := Real.smoothTransition (8 - η p)
  have hβ : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp (contDiff_const.sub hη)
  let S : Set (ℝ × ℂ × ℂ) := {p | η p.2 < 9}
  have hS : IsOpen S := isOpen_lt (hη.continuous.comp continuous_snd) continuous_const
  have hSr (p) (hp : p ∈ S) : (Complex.exp p.2.1, p.2.2) ∈ ring 3 :=
    ⟨Complex.exp_ne_zero _, by
      have h1 : η p.2 < 9 := hp
      rw [← hηr] at h1
      exact h1.trans_eq (by norm_num)⟩
  let Φ (p : ℝ × ℂ × ℂ) : ℝ × ℝ × C := (p.1, κ (Complex.exp p.2.1, p.2.2))
  have hΦ (p) (hp : p ∈ S) : IsLocalDiffeomorphAt (𝓘(ℝ).prod 𝓘(ℝ, ℂ × ℂ))
      (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) ∞ Φ p :=
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1).prodMap
      ((isLocalDiffeomorphAt_exp_prod p.2).comp _ _ (h.isLocalDiffeomorphAt (hSr p hp)))
  let f (p : ℝ × ℂ × ℂ) : V := g (β p.2 * p.1, p.2)
  have hf : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ × ℂ)) 𝓘(ℝ, V) ∞ f := by
    have h1 : ContDiff ℝ ∞ f := hg.comp (by fun_prop)
    exact h1.comp_contMDiff (f := fun p => p) (contMDiff_fst.prodMk_space contMDiff_snd)
  have hηn (ζ z : ℂ) (n : ℤ) : η (ζ + n * (2 * Real.pi * Complex.I), z) = η (ζ, z) := by simp [η]
  have hfn (t ζ z) (n : ℤ) : f (t, ζ + n * (2 * Real.pi * Complex.I), z) = f (t, ζ, z) := by
    have h1 : Function.Periodic (fun ζ => g (β (ζ, z) * t, ζ, z)) (2 * Real.pi * Complex.I) :=
      fun ζ' => by
        have h2 : η (ζ' + 2 * Real.pi * Complex.I, z) = η (ζ', z) := by simpa using hηn ζ' z 1
        simp only [β, h2, hgp]
    exact h1.int_mul n ζ
  have hfΦ : ∀ p ∈ S, ∀ p' ∈ S, Φ p = Φ p' → f p = f p' := by
    rintro ⟨t, ζ, z⟩ hp ⟨t', ζ', z'⟩ hp' hpp'
    obtain rfl : t = t' := congrArg Prod.fst hpp'
    have h1 := h.injOn (hSr _ hp) (hSr _ hp') (congrArg Prod.snd hpp')
    obtain rfl : z = z' := congrArg Prod.snd h1
    obtain ⟨n, rfl⟩ := Complex.exp_eq_exp_iff_exists_int.1 (congrArg Prod.fst h1)
    exact hfn t ζ' z n
  obtain ⟨G, hG, hG0, hGs⟩ := exists_descend hS hΦ hf.contMDiffOn hfΦ fun _ => c
  let T : Set (ℂ × ℂ) := {p | η p ≤ 8 ∧ |p.1.im| ≤ Real.pi}
  have hT : IsCompact T := by
    refine ((isCompact_Icc (a := (-3 : ℝ)) (b := 3)).reProdIm (isCompact_Icc (a := -Real.pi)
      (b := Real.pi)) |>.prod (isCompact_closedBall (0 : ℂ) 3)).of_isClosed_subset
        ((isClosed_le hη.continuous continuous_const).inter (isClosed_le
          (f := fun p : ℂ × ℂ => |p.1.im|) (by fun_prop) continuous_const)) fun p hp => ?_
    have h1 : p.1.re ^ 2 + ‖p.2‖ ^ 2 ≤ 8 := hp.1
    refine ⟨⟨abs_le.1 (abs_le_of_sq_le_sq ?_ (by norm_num)), abs_le.1 hp.2⟩,
      mem_closedBall_zero_iff.2 (le_of_abs_le (abs_le_of_sq_le_sq ?_ (by norm_num)))⟩
    · nlinarith [sq_nonneg ‖p.2‖]
    · nlinarith [sq_nonneg p.1.re]
  have hK : IsClosed ((fun p : ℂ × ℂ => κ (Complex.exp p.1, p.2)) '' T) := by
    refine (hT.image_of_continuousOn (h.contMDiffOn.continuousOn.comp (by fun_prop)
      fun p hp => hSr (0, p) ?_)).isClosed
    exact hp.1.trans_lt (by norm_num)
  have hGc (t : ℝ) (y) (hy : y ∉ (fun p : ℂ × ℂ => κ (Complex.exp p.1, p.2)) '' T) :
      G (t, y) = c := by
    by_cases hy' : (t, y) ∈ Φ '' S
    · obtain ⟨⟨t', ζ, z⟩, hp, hpy⟩ := hy'
      obtain rfl : κ (Complex.exp ζ, z) = y := congrArg Prod.snd hpy
      obtain rfl : t' = t := congrArg Prod.fst hpy
      have h1 : 8 < η (ζ, z) := by
        by_contra! h1
        have h2 := Complex.exp_log (Complex.exp_ne_zero ζ)
        refine hy ⟨(Complex.log (Complex.exp ζ), z), ⟨?_, ?_⟩, by simp only [h2]⟩
        · rwa [← hηr, h2, hηr (ζ, z)]
        · rw [Complex.log_im]
          exact Complex.abs_arg_le_pi _
      refine (hG _ hp).trans ?_
      have h2 : β (ζ, z) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp only [f, h2, zero_mul, hg0]
    · exact hG0 _ hy'
  refine ⟨G, fun x => ?_, fun p => ?_, fun p => ?_, fun t ζ z hp => ?_⟩
  · by_cases hx : x ∈ Φ '' S
    · obtain ⟨p, hp, rfl⟩ := hx
      exact hGs p hp
    · have h1 : x.2 ∉ (fun p : ℂ × ℂ => κ (Complex.exp p.1, p.2)) '' T := by
        rintro ⟨p, hp, hpx⟩
        exact hx ⟨(x.1, p), hp.1.trans_lt (by norm_num), Prod.ext rfl hpx⟩
      refine (contMDiffAt_const (c := c)).congr_of_eventuallyEq ?_
      exact (continuous_snd.continuousAt.eventually (hK.isOpen_compl.mem_nhds h1)).mono
        fun y hy => hGc _ _ hy
  · by_cases hp : (0, p) ∈ Φ '' S
    · obtain ⟨p', hp', hpp'⟩ := hp
      rw [← hpp', hG _ hp']
      have h1 : p'.1 = 0 := congrArg Prod.fst hpp'
      simp only [f, h1, mul_zero, hg0]
    · exact hG0 _ hp
  · by_cases hp : p ∈ Φ '' S
    · obtain ⟨p', hp', rfl⟩ := hp
      rw [hG _ hp']
      exact mem_range_self _
    · rw [hG0 _ hp]
      exact ⟨_, hg0 0⟩
  · rw [ringHeight_exp] at hp
    have h1 : (t, ζ, z) ∈ S := hp.trans_lt (by norm_num)
    have h2 : β (ζ, z) = 1 := Real.smoothTransition.one_of_one_le (by
      have h3 : η (ζ, z) ≤ 7 := hp
      linarith)
    refine (hG _ h1).trans ?_
    simp only [f, h2, one_mul]

/-- The matrix of the coordinates of the ring. -/
theorem exists_frameMatrix : ∃ M : ℂ × ℂ → Matrix (Fin 4) (Fin 4) ℝ,
    (∀ i j, ContDiffOn ℝ ∞ (fun q => M q i j) (ring 3)) ∧ ∀ q ∈ ring 3, 0 < (M q).det ∧ ∀ i,
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ).prod (𝓡 3)) κ q (ringFrame i q) =
        ∑ j, M q i j • cylinderFrame C.frame j (κ q) := by
  choose! M hM using fun q (hq : q ∈ ring 3) => h.exists_matrix hq
  refine ⟨M, fun i j q hq => ContDiffAt.contDiffWithinAt ?_, hM⟩
  let U : Opens (ℂ × ℂ) := ⟨ring 3, isOpen_ring 3⟩
  have he' := isLocalFrameOn_cylinderFrame C.isLocalFrameOn
  obtain ⟨N, hN, -, hN1⟩ := PropertyP.exists_frameMatrix (I := 𝓘(ℝ, ℂ × ℂ)) (g := fun q : U => κ q)
    (fun q => (isLocalDiffeomorph_subtype_val U q).comp _ _ (h.isLocalDiffeomorphAt q.2))
    (IsLabelling.isLocalFrameOn_restrict isLocalFrameOn_ringFrame U) he'
  have h1 (q : U) : N q = M q := by
    refine matrix_eq_of_sum_smul_eq he' (w := κ q) fun i => (hN1 q i).symm.trans
      (Eq.trans ?_ ((hM q q.2).2 i))
    have h2 := mfderiv_comp_apply (I := 𝓘(ℝ, ℂ × ℂ)) q (g := κ) (f := (Subtype.val : U → ℂ × ℂ))
      ((h.isLocalDiffeomorphAt q.2).contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := 𝓘(ℝ, ℂ × ℂ)) (n := ∞) q).mdifferentiableAt (by simp))
        (ringFrame i q)
    rw [mfderiv_opens_subtype_val] at h2
    exact h2
  refine ContMDiffAt.contDiffAt ((contMDiffAt_subtype_iff (x := (⟨q, hq⟩ : U))).1 ?_)
  exact ((hN i j).congr fun q => congrArg (fun A => A i j) (h1 q).symm) _

/-- **The frame over the ring** is homotopic to a standard one. -/
theorem exists_turn {v : C → ℍ[ℝ]} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v)
    (hv1 : ∀ y, v y * v y = -1) :
    ∃ (m : ℕ) (γ : ℝ × ℝ × C → Matrix (Fin 4) (Fin 4) ℝ) (a : ℝ × C → ℍ[ℝ]),
      (∀ i j, ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ) ∞ fun p => γ p i j) ∧
      (∀ p, 0 < (γ p).det) ∧ (∀ p, γ (0, p) = 1) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ a ∧ (∀ p, ‖a p‖ = 1) ∧
      ∀ q ∈ ring 3, ringHeight q < 7 → a (κ q) * v (κ q).2 * star (a (κ q)) = unitI ∧ ∀ i,
        mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ).prod (𝓡 3)) κ q (ringFrame i q) =
          ∑ j, (γ (1, κ q) * (normalMatrix unitI ((C.right (κ q).2 / ‖C.right (κ q).2‖) ^ m) *
            pairTurn (a (κ q)) (a (κ q)))) i j • cylinderFrame C.frame j (κ q) := by
  obtain ⟨M, hM, hM1⟩ := h.exists_frameMatrix
  obtain ⟨P, hP, hPr, hPp, hP7⟩ := exists_ringPoint
  obtain ⟨r, hr, hr1⟩ := h.exists_right
  have hr0 (q) (hq : q ∈ ring 3) : r q ≠ 0 := fun h0 => C.right_ne_zero (κ q).2 (by
    rw [hr1 q hq, h0]
    simp)
  have hrs : ContDiffOn ℝ ∞ r (ring 3) := fun q hq => by
    have h1 := (isOpen_ring 3).mem_nhds hq
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (fun q => C.right (κ q).2) q :=
      (C.contMDiff_right _).comp q (contMDiffAt_snd.comp q (h.isLocalDiffeomorphAt hq).contMDiffAt)
    exact (contMDiffAt_of_sq_mul_eq (hr.continuousAt h1) (eventually_of_mem h1 fun q hq =>
      (hr1 q hq).symm) (C.right_ne_zero _) contDiffAt_fst.contMDiffAt
        h2).contDiffAt.contDiffWithinAt
  have hκP := h.contMDiffOn.comp_contMDiff hP.contMDiff hPr
  obtain ⟨m, γ, a, hγ, hγ0, hγ1, hγp, ha, ha1, ha0, hap, hqM⟩ := exists_circleTurn
    (M := fun p => M (P p)) (fun i j => (hM i j).comp_contDiff hP hPr) (fun p => (hM1 _ (hPr p)).1)
    (fun θ b => by rw [hPp]) (q := fun p => v (κ (P p)).2)
    (hv.comp (contMDiff_snd.comp hκP)).contDiff (fun p => hv1 _) (fun θ b => by rw [hPp])
    (r := fun p => r (P p) / ‖r (P p)‖) (contDiff_iff_contDiffAt.2 fun p =>
      (contDiffAt_div_norm (hr0 _ (hPr p))).comp p (f := fun p => r (P p))
        (hrs.comp_contDiff hP hPr).contDiffAt)
    (fun p => norm_div_norm (hr0 _ (hPr p))) (fun θ b => by rw [hPp])
  let e : ℝ × ℂ × ℂ → ℝ × ℝ × ℝ × ℂ := fun p => (p.1, p.2.1.im, p.2.1.re, p.2.2)
  have he : ContDiff ℝ ∞ e := contDiff_fst.prodMk
    ((Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).prodMk
      ((Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_snd)))
  obtain ⟨G, hG, hG0, hGr, hG7⟩ := h.exists_extend (V := (Fin 4 → Fin 4 → ℝ) × ℍ[ℝ])
    (g := fun p => (γ (e p), a (e p))) (c := ((1 : Matrix (Fin 4) (Fin 4) ℝ), 1))
      ((contDiff_pi.2 fun i => contDiff_pi.2 fun j =>
      (hγ i j).comp he).prodMk (ha.comp he)) (fun p => Prod.ext (hγ1 _) (ha0 _)) fun t ζ z => by
        have h1 : e (t, ζ + 2 * Real.pi * Complex.I, z) = (t, ζ.im + 2 * Real.pi, ζ.re, z) := by
          simp [e]
        rw [h1, hγp, hap]
  refine ⟨m, fun p => Matrix.of (G p).1, fun p => (G (1, p)).2, fun i j => ?_, fun p => ?_,
    fun p => (congrArg Prod.fst (hG0 p) :), ?_, fun p => ?_, fun q hq hq7 => ?_⟩
  · exact ((contDiff_apply_apply ℝ ℝ i j).comp contDiff_fst).comp_contMDiff hG
  · obtain ⟨p', hp'⟩ := hGr p
    simp only [← hp']
    exact hγ0 _
  · exact contDiff_snd.comp_contMDiff (hG.comp (contMDiff_const.prodMk contMDiff_id))
  · obtain ⟨p', hp'⟩ := hGr (1, p)
    simp only [← hp', ha1]
  · obtain ⟨ζ, z, rfl⟩ : ∃ ζ z, (Complex.exp ζ, z) = q :=
      ⟨Complex.log q.1, q.2, by rw [Complex.exp_log hq.1]⟩
    have h1 := hG7 1 ζ z hq7.le
    have h2 := hP7 ζ z hq7.le
    have h3 : C.right (κ (Complex.exp ζ, z)).2 / ‖C.right (κ (Complex.exp ζ, z)).2‖ =
        (r (Complex.exp ζ, z) / ‖r (Complex.exp ζ, z)‖) ^ 2 * Complex.exp (ζ.im * Complex.I) := by
      have h4 : Complex.exp ζ = Real.exp ζ.re * Complex.exp (ζ.im * Complex.I) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
      have h5 : (Real.exp ζ.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
      have h6 : (‖r (Complex.exp ζ, z)‖ : ℂ) ≠ 0 := by simpa using hr0 _ hq
      rw [hr1 _ hq, norm_mul, norm_pow, Complex.norm_exp]
      generalize r (Complex.exp ζ, z) = ρ at h6
      rw [h4, Complex.ofReal_mul, Complex.ofReal_pow]
      field_simp
    obtain ⟨h4, h5⟩ := hqM (ζ.im, ζ.re, z)
    rw [h2] at h4 h5
    simp only [h1, h3]
    refine ⟨h4, fun i => ((hM1 _ hq).2 i).trans ?_⟩
    rw [h5]
    rfl

end HoledCylinder.IsRing

end FurtherProofs.PropertyP
