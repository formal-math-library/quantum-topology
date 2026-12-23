/-
The cut cylinder over a fibration is squeezed to a neighbourhood of a fibre.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CutCylinder
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CutDisc
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CylinderMaps
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Dilation
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.DiscMap
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.TubePiece

/-!
# Cut cylinders over fibrations

If a map of a closed three-manifold to the circle has no critical points, then the three-manifold
cut open along a fibre is squeezed to a neighbourhood of the fibre.  So the cut cylinder is
contained in the cylinder over the part of the three-manifold next to the fibre.

## Main results

* `FurtherProofs.PropertyP.IsStack.exists_squeeze`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module TopologicalSpace
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {a b a' b' E : N → ℂ}

/-- **The cut cylinder is squeezed** to a neighbourhood of a fibre. -/
theorem IsStack.exists_squeeze (H : IsStack a b [(0, E)]) {φ : ℝ × H.Cut → H.Cut}
    (hφ : CyclicCover.IsDilation (𝓡 3) φ) {f f' : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hf' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f' univ)
    (hff : CarriesFrame (id : ℝ × N → ℝ × N) (cylinderFrame f) (cylinderFrame f'))
    {q : ℝ × N → ℍ[ℝ]} (hq : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ q)
    (hq1 : ∀ p, q p * q p = -1) (ha' : IsCircleMap a') (hb' : IsCircleMap b')
    (haa : IsSquareTimes univ a a') (hbb : IsSquareTimes univ b b') {δ ε : ℝ} (hδ : δ ∈ Ioo 0 1)
    (hε : ε ∈ Ioo 0 (1 / 2)) {D : Opens ℂ} (hD : ∀ w ∈ D, |w.im| < Real.pi) {h : ℂ → ℂ}
    (hh : ContDiffOn ℝ ∞ h D)
    (hDε : ∀ z : ℂ, z.re ∈ Ioo (-1) 1 → z.im ∈ Ioo (-(3 * δ)) (2 * Real.pi - δ) → ε * z ∈ D)
    (hhε : ∀ z : ℂ, h (ε * z) =
      ∏ i, (cutDisc δ (-(Complex.I * z)) - (![-1 / 4, 0, 1 / 4] i : ℝ))) :
    ∃ k : (H.cutCylinder hf δ).piece →
        (angleCylinder hf' ha' hb' H.isCircleMap hD hh).piece,
      (∀ x, (angleCylinder hf' ha' hb' H.isCircleMap hD hh).base (k x) =
          (ε * ((H.cutCylinder hf δ).base x).1,
            CyclicCover.proj (φ (ε, ((H.cutCylinder hf δ).base x).2))) ∧
        timeAngle E ((angleCylinder hf' ha' hb' H.isCircleMap hD hh).base (k x)) =
          ε * (((H.cutCylinder hf δ).base x).1 +
            CyclicCover.height ((H.cutCylinder hf δ).base x).2 * Complex.I)) ∧ Piece.IsPart k ∧
      Piece.CarriesField k (fun x => q (0, CyclicCover.proj ((H.cutCylinder hf δ).base x).2))
        fun x => q (1, ((angleCylinder hf' ha' hb' H.isCircleMap hD hh).base x).2) := by
  have hE := H.isCircleMap
  have hπ := Real.pi_gt_three
  let C := H.cutCylinder hf δ
  let C' := angleCylinder hf' ha' hb' H.isCircleMap hD hh
  let P : Opens (ℝ × H.Cut) := C.part
  let P' : Opens (ℝ × N) := C'.part
  let g : ℝ × H.Cut → ℝ × N := fun p => (ε * p.1, CyclicCover.proj (φ (ε, p.2)))
  -- the time and the angle of the image
  have hx : ∀ p ∈ P, p.2.height ∈ Ioo (-(3 * δ)) (2 * Real.pi - δ) := fun p hp => hp.1.2
  have hεx : ∀ p ∈ P, |ε * p.2.height| < Real.pi := fun p hp => by
    obtain ⟨h1, h2⟩ := hx p hp
    rw [abs_lt]
    constructor <;> nlinarith [hε.1, hε.2, hδ.1, hδ.2]
  have hT : ∀ p ∈ P, timeAngle E (g p) = ε * (p.1 + p.2.height * Complex.I) := fun p hp => by
    have h1 : E (g p).2 = Complex.exp ((ε * p.2.height : ℝ) * Complex.I) := by
      rw [← hφ.height_apply]
      exact (CyclicCover.exp_height (E := H.isCircleMap.toCircle) _).symm
    have h2 := abs_lt.1 (hεx p hp)
    rw [timeAngle, h1, Complex.arg_exp_mul_I, (toIocMod_eq_self _).2 ⟨h2.1, by linarith⟩]
    simp only [g]
    push_cast
    ring
  -- the holes
  have hF : ∀ p : ℝ × H.Cut, C.hole p =
      ((1 - p.1) - (1 + p.1) * Complex.exp (p.2.height * Complex.I)) *
        ((1 - p.1) - (1 + p.1) * Complex.exp ((p.2.height + 2 * δ : ℝ) * Complex.I)) := fun p => by
    have h1 : E p.2.proj = Complex.exp (p.2.height * Complex.I) :=
      (CyclicCover.exp_height (E := H.isCircleMap.toCircle) _).symm
    show stackHole _ _ = _
    simp only [stackHole, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h1, mul_one,
      ← Complex.exp_add]
    push_cast
    ring_nf
  have hc : Continuous fun p : ℝ × H.Cut => p.2.height :=
    CyclicCover.continuous_height.comp continuous_snd
  have hhole : ∀ p ∈ P, C'.hole (g p) = ∏ i, (cutDisc δ (p.2.height - p.1 * Complex.I) -
      (![-1 / 4, 0, 1 / 4] i : ℝ)) := fun p hp => by
    show h (timeAngle E (g p)) = _
    rw [hT p hp, hhε, show -(Complex.I * (p.1 + p.2.height * Complex.I)) =
      p.2.height - p.1 * Complex.I by linear_combination -p.2.height * Complex.I_sq]
  have hsq : IsSquareTimes (P : Set (ℝ × H.Cut)) C.hole fun p => C'.hole (g p) := by
    obtain ⟨r, hr, h1⟩ := isSquareTimes_cutDisc (U := (P : Set (ℝ × H.Cut))) hδ
      continuous_fst.continuousOn hc.continuousOn hx fun p hp h0 => by
        have h1 : C.hole p ≠ 0 := hp.2
        rw [hF, h0, Complex.ofReal_zero, sub_zero, add_zero, one_mul, one_mul, mul_ne_zero_iff,
          sub_ne_zero, sub_ne_zero] at h1
        refine ⟨fun h2 => h1.2 ?_, fun h2 => h1.1 ?_, fun h2 => h1.2 ?_⟩
        · simp [h2]
        · simp [h2]
        · rw [h2, sub_add_cancel]
          simp
    exact ⟨r, hr, fun p hp => ⟨(h1 p hp).1, ((hhole p hp).trans (h1 p hp).2).trans
      (congrArg (r p ^ 2 * ·) (hF p).symm)⟩⟩
  have hg : MapsTo g P P' := fun p hp => by
    obtain ⟨r, -, h1⟩ := hsq
    refine ⟨?_, fun h0 => mul_ne_zero (pow_ne_zero 2 (h1 p hp).1) hp.2
      ((h1 p hp).2.symm.trans h0)⟩
    show timeAngle E (g p) ∈ D
    rw [hT p hp]
    exact hDε _ (by simpa using hp.1.1) (by simpa using hx p hp)
  -- the labels
  have hφc : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) (𝓡 3) ∞ fun p : ℝ × (ℝ × H.Cut) =>
      CyclicCover.proj (φ (1 - p.1 * (1 - ε), p.2.2)) := CyclicCover.contMDiff_proj.comp
    (hφ.contMDiff.comp ((contMDiff_const.sub (contMDiff_fst.mul contMDiff_const)).prodMk
      (contMDiff_snd.comp contMDiff_snd)))
  have hφs : ContMDiff (𝓡 3) (𝓡 3) ∞ fun p => CyclicCover.proj (φ (ε, p)) :=
    CyclicCover.contMDiff_proj.comp (hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  have hcircle : ∀ {c c' : N → ℂ}, IsCircleMap c → IsSquareTimes univ c c' →
      IsSquareTimes (P : Set (ℝ × H.Cut)) (fun p => c p.2.proj) fun p => c' (g p).2 := by
    rintro c c' h ⟨r, hr, h1⟩
    have h2 := IsSquareTimes.of_homotopy (U := (P : Set (ℝ × H.Cut)))
      (K := fun p => c (CyclicCover.proj (φ (1 - p.1 * (1 - ε), p.2.2))))
      (h.contMDiff.continuous.comp hφc.continuous).continuousOn fun _ _ _ _ => h.ne_zero _
    simp only [zero_mul, sub_zero, one_mul, sub_sub_cancel, hφ.one_apply] at h2
    exact h2.trans ⟨fun p => r (g p).2, ((continuousOn_univ.1 hr).comp
      (hφs.continuous.comp continuous_snd)).continuousOn, fun p _ => h1 _ trivial⟩
  have hr : ∀ i, ∃ r : ℝ × H.Cut → ℂ, ContinuousOn r P ∧
      ∀ p ∈ P, C'.label i (g p) = r p ^ 2 * C.label i p := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · obtain ⟨r, hr, hr'⟩ := (hcircle H.left haa).mul hsq
      exact ⟨r, hr, fun p hp => (hr' p hp).2⟩
    · obtain ⟨r, hr, hr'⟩ := hcircle H.right hbb
      exact ⟨r, hr, fun p hp => (hr' p hp).2⟩
  choose r hrc hr using hr
  -- the frames
  have hgs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) ∞ g :=
    (contMDiff_const.mul contMDiff_fst).prodMk (hφs.comp contMDiff_snd)
  have hl : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (CyclicCover.liftFrame H.isCircleMap.toCircle f) univ :=
    CyclicCover.isLocalFrameOn_liftFrame hf
  have h1 := (hφ.carriesFrame hf hε.1).cylinder hφs hl hε.1 (s := fun _ => 0) contMDiff_const
  simp only [add_zero] at h1
  obtain ⟨B, hB, hB0, hB1, hBg⟩ := hff.comp h1 contMDiff_id hgs
  have key := IsLabelling.isPart_and_carriesField_map (hA := C.isLabelling) (hA' := C'.isLabelling)
    (hE := HoledCylinder.finrank_cylinder) (hE' := HoledCylinder.finrank_cylinder)
    (he := isLocalFrameOn_cylinderFrame C.isLocalFrameOn)
    (he' := isLocalFrameOn_cylinderFrame C'.isLocalFrameOn) hg hr
    hgs.contMDiffOn hrc ?_ (fun i j => (hB i j).contMDiffOn) (fun t p _ => hB0 _) (fun p _ => hB1 p)
    (fun i p _ => hBg i p) (q := fun p => q (p.1, CyclicCover.proj (φ (1 - p.1 * (1 - ε), p.2.2))))
    ?_ (fun t p _ => hq1 _) (s := fun p => q (0, CyclicCover.proj p.2)) (s' := fun p => q (1, p.2))
    (fun p _ => ?_) fun p _ => ?_
  · refine ⟨_, fun x => ?_, key⟩
    suffices h : C'.base (IsLabelling.map C.isLabelling HoledCylinder.finrank_cylinder _
        C'.isLabelling HoledCylinder.finrank_cylinder _ hg hr x) = g (C.base x) from
      ⟨h, (congrArg (timeAngle E) h).trans (hT _ (HoledCylinder.base_mem x))⟩
    exact IsLabelling.base_map _ _ x
  · intro (p : ℝ × H.Cut) hp (p' : ℝ × H.Cut) hp' h0
    have h2 : ε * p.1 = ε * p'.1 := congrArg Prod.fst h0
    have h3 : CyclicCover.proj (φ (ε, p.2)) = CyclicCover.proj (φ (ε, p'.2)) := congrArg Prod.snd h0
    obtain ⟨n, hn⟩ := CyclicCover.exists_height_eq h3
    obtain ⟨h4, h5⟩ := abs_lt.1 (hεx p hp)
    obtain ⟨h6, h7⟩ := abs_lt.1 (hεx p' hp')
    have h8 : n = 0 := by
      rw [← Int.abs_lt_one_iff, abs_lt]
      rw [hφ.height_apply, hφ.height_apply] at hn
      constructor <;> rify <;> nlinarith
    rw [h8, Int.cast_zero, zero_mul, add_zero] at hn
    have h9 := congrArg (fun x => φ (ε⁻¹, x)) (CyclicCover.ext h3 hn)
    simp only [hφ.inv_apply_apply hε.1.ne'] at h9
    exact Prod.ext (mul_left_cancel₀ hε.1.ne' h2) h9
  · exact (hq.comp (contMDiff_fst.prodMk hφc)).contMDiffOn
  · refine congrArg (fun x : H.Cut => q (0, CyclicCover.proj x)) ?_
    rw [zero_mul, sub_zero]
    exact hφ.one_apply p.2
  · refine congrArg (fun c : ℝ => q (1, CyclicCover.proj (φ (c, p.2)))) ?_
    rw [one_mul, sub_sub_cancel]

end FurtherProofs.PropertyP
