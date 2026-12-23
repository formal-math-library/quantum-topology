/-
The cylinder next to a fibre of a map to the circle inside the product of the fibre and a disc.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CollarPlane
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HoledDisc
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.LastPlaces

/-!
# Maps to the product with a disc

Next to a fibre of a map to the circle, where everything is a product, the time and the angle are
coordinates.  A holomorphic map of these coordinates to a disc gives a map of the cylinder to the
product of the disc and the fibre.

## Main definitions

* `FurtherProofs.PropertyP.angleCylinder`: the cylinder over the part of a three-manifold next to
  a fibre, with holes given by a function of the time and the angle.

## Main results

* `FurtherProofs.PropertyP.IsProductCollar.exists_discMap`
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Topology
open Set Manifold Module TopologicalSpace Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {a b E : N → ℂ}

/-- The time and the angle are smooth next to the fibre. -/
theorem IsCircleMap.contMDiffAt_timeAngle (hE : IsCircleMap E) {p : ℝ × N}
    (hp : |(timeAngle E p).im| < Real.pi) :
    ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (timeAngle E) p := by
  rw [timeAngle_im] at hp
  obtain ⟨h1, h2⟩ := hE.contMDiffOn_arg le_rfl
  have h3 : ContDiff ℝ ∞ fun z : ℝ × ℝ => (z.1 : ℂ) + z.2 * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  exact h3.contMDiff.contMDiffAt.comp p (contMDiffAt_fst.prodMk_space
    ((h2.contMDiffAt (h1.mem_nhds hp)).comp p contMDiffAt_snd))

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (ha : IsCircleMap a)
  (hb : IsCircleMap b) (hE : IsCircleMap E) {D : Opens ℂ} (hD : ∀ w ∈ D, |w.im| < Real.pi)
  {h : ℂ → ℂ} (hh : ContDiffOn ℝ ∞ h D)

/-- The cylinder over the part of a closed framed three-manifold next to a fibre of `E`, where the
time and the angle are in `D`, with holes where the function `h` of them vanishes. -/
def angleCylinder : HoledCylinder where
  carrier := N
  frame := f
  isLocalFrameOn := hf
  left := a
  right := b
  contMDiff_left := ha.contMDiff
  contMDiff_right := hb.contMDiff
  left_ne_zero := ha.ne_zero
  right_ne_zero := hb.ne_zero
  region := ⟨timeAngle E ⁻¹' D, isOpen_iff_mem_nhds.2 fun _ hp =>
    (hE.contMDiffAt_timeAngle (hD _ hp)).continuousAt (D.isOpen.mem_nhds hp)⟩
  hole p := h (timeAngle E p)
  contMDiffOn_hole p hp := ((hh.contDiffAt (D.isOpen.mem_nhds hp)).contMDiffAt.comp p
    (hE.contMDiffAt_timeAngle (hD _ hp))).contMDiffWithinAt

/-- **Maps to the product with a disc.** -/
theorem IsProductCollar.exists_discMap {K : SurfaceNeck} {J : K × ℝ → N} {r : ℝ} {v : N → ℍ[ℝ]}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hJ : IsCollar E J r) (hr : r ≤ Real.pi)
    (hp : IsProductCollar J r K.normal K.tangent f v a b) (haK : ∀ s, a (J (s, 0)) = K.left s)
    (hbK : ∀ s, b (J (s, 0)) = K.right s) (hDr : ∀ w ∈ D, |w.im| < r) {m : ℕ} {c : Fin m → ℝ}
    {γ e : ℂ → ℂ} (hγ : ∀ w ∈ D, ContDiffAt ℝ ∞ γ w ∧ HasDerivAt γ (e w * e w) w ∧
      ContDiffAt ℝ ∞ e w ∧ e w ≠ 0 ∧ ‖γ w‖ < 1) (hγi : InjOn γ D)
    (hγh : ∀ w, h w = ∏ i, (γ w - c i)) :
    ∃ k : (angleCylinder hf ha hb hE hD hh).piece → K.disc c,
      (∀ x, (K.discBase c (k x)).1 = γ (timeAngle E ((angleCylinder hf ha hb hE hD hh).base x)) ∧
        J ((K.discBase c (k x)).2, (E ((angleCylinder hf ha hb hE hD hh).base x).2).arg) =
          ((angleCylinder hf ha hb hE hD hh).base x).2) ∧ Piece.IsPart k ∧
      Piece.CarriesField k (fun x => v ((angleCylinder hf ha hb hE hD hh).base x).2)
        fun x => normalField K.normal (K.discBase c x).2 := by
  obtain ⟨q, hq, hq'⟩ := hJ.exists_projection hr
  let C := angleCylinder hf ha hb hE hD hh
  let P : Opens (ℝ × N) := C.part
  have hC : ∀ p ∈ P, timeAngle E p ∈ D := fun p hp => hp.1
  have harg : ∀ p ∈ P, |(E p.2).arg| < r := fun p hp => by
    rw [← timeAngle_im]
    exact hDr _ (hC p hp)
  let g : ℝ × N → ℂ × K := fun p => (γ (timeAngle E p), q p.2)
  have hJq : ∀ p ∈ P, J (q p.2, (E p.2).arg) = p.2 := fun p hp => (hq' _ (harg p hp)).1
  have h1 : ∀ p ∈ P, ∀ i, γ (timeAngle E p) ≠ c i := fun p hp i h0 => hp.2 <|
    (hγh _).trans (Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.2 h0))
  have hlab : ∀ i, ∀ p ∈ P, K.discLabel c i (g p) = C.label i p := by
    refine Fin.forall_fin_two.2 ⟨fun p hp' => ?_, fun p hp' => ?_⟩
    · show K.left (q p.2) * ∏ i, (γ (timeAngle E p) - c i) = a p.2 * h (timeAngle E p)
      rw [hγh, ← haK, ← hp.left_eq _ _ (abs_lt.1 (harg p hp')), hJq p hp']
    · show K.right (q p.2) = b p.2
      rw [← hbK, ← hp.right_eq _ _ (abs_lt.1 (harg p hp')), hJq p hp']
  have hvq : ∀ p ∈ P, v p.2 = normalField K.normal (q p.2) := fun p hp' => by
    rw [← hp.field_eq _ _ (abs_lt.1 (harg p hp')), hJq p hp']
  refine Exists.imp (fun k hk => ⟨fun x => ?base, hk.2⟩) <|
    IsLabelling.exists_map_of_plane (hA := C.isLabelling) (hE := HoledCylinder.finrank_cylinder)
      (he := isLocalFrameOn_cylinderFrame C.isLocalFrameOn) (hA' := K.isLabelling_disc c)
      (hE' := SurfaceNeck.finrank_neck) (he' := K.isLocalFrameOn) (g := g)
      (B := fun p => planeDeriv γ (timeAngle E p)) (s := fun p => v p.2)
      (s' := fun p => normalField K.normal p.2) (c := fun p => e (timeAngle E p))
      (a := fun _ _ => 1) (fun p hp' => ⟨(hγ _ (hC p hp')).2.2.2.2, h1 p hp'⟩)
      (hv.comp contMDiff_snd).contMDiffOn ?hs1 ?hB ?hgi ?hB0 ?hc
      (fun p hp' => (hγ _ (hC p hp')).2.2.2.1) ?hcB (fun p hp' => (hvq p hp').symm)
      (fun _ => continuousOn_const) ?haA
  case base =>
    have h2 : K.discBase c (k x) = g (C.base x) := hk.1 x
    rw [h2]
    exact ⟨rfl, hJq _ (HoledCylinder.base_mem x)⟩
  case hs1 =>
    intro (p : ℝ × N) (hp' : p ∈ P)
    rw [hvq p hp']
    exact hp.isStableFrame.normal_mul_self _
  case hB =>
    intro (p : ℝ × N) (hp' : p ∈ P)
    obtain ⟨w, s, hw, rfl⟩ : ∃ (w : ℂ) (s : K), |w.im| < r ∧ (w.re, J (s, w.im)) = p :=
      ⟨timeAngle E p, q p.2, hDr _ (hC p hp'), Prod.ext (timeAngle_re p) (by
        rw [timeAngle_im]
        exact hJq p hp')⟩
    have h2 : ∀ (w : ℂ) (s : K), |w.im| < r → timeAngle E (w.re, J (s, w.im)) = w := fun w s hw =>
      Complex.ext (timeAngle_re _) ((timeAngle_im _).trans (hJ.arg_apply hr s (abs_lt.1 hw)))
    have h3 := (hγ _ (hC _ hp')).1
    rw [h2 w s hw] at h3 ⊢
    have h4 := IsPlaneAt.of_comp (k := g) (hp.isStableFrame.normal_mul_self s)
      (hJ.isLocalDiffeomorphAt_chart hw s) (hp.isPlaneAt_chart hJ hw s) (one_mul 1)
      ((hp.isStableFrame.isPlaneAt h3 s).congr ?_)
    · rw [one_mul] at h4
      exact (hp.field_eq s w.im (abs_lt.1 hw)).symm ▸ h4
    · filter_upwards [(isOpen_lt (Complex.continuous_im.comp continuous_fst).abs
        continuous_const).mem_nhds (show |(w, s).1.im| < r from hw)] with z hz
      have h5 : |z.1.im| < r := hz
      simp only [Function.comp_apply, g, h2 z.1 z.2 hz, hq z.2 z.1.im (abs_lt.1 h5)]
  case hgi =>
    intro (p : ℝ × N) (hp' : p ∈ P) (p' : ℝ × N) (hp'' : p' ∈ P) hpp
    have h2 := hγi (hC p hp') (hC p' hp'') (congrArg Prod.fst hpp)
    have h3 : (E p.2).arg = (E p'.2).arg := by rw [← timeAngle_im, ← timeAngle_im, h2]
    refine Prod.ext (by rw [← timeAngle_re (E := E), ← timeAngle_re (E := E), h2]) ?_
    rw [← hJq p hp', ← hJq p' hp'', h3, show q p.2 = q p'.2 from congrArg Prod.snd hpp]
  case hB0 =>
    intro (p : ℝ × N) (hp' : p ∈ P)
    obtain ⟨-, h2, -, h3, -⟩ := hγ _ (hC p hp')
    rw [planeDeriv_eq_complexMatrix h2, det_complexMatrix]
    exact pow_pos (norm_pos_iff.2 (mul_self_ne_zero.2 h3)) 2
  case hc =>
    exact fun (p : ℝ × N) hp' => ((hγ _ (hC p hp')).2.2.1.contMDiffAt.comp p
      (hE.contMDiffAt_timeAngle (hD _ (hC p hp')))).contMDiffWithinAt
  case hcB =>
    intro (p : ℝ × N) (hp' : p ∈ P)
    rw [planeDeriv_eq_complexMatrix (hγ _ (hC p hp')).2.1, ← complexMatrix_mul, Complex.mul_conj]
    simpa [complexMatrix, Matrix.trace_fin_two] using
      mul_nonneg (Complex.normSq_nonneg (e (timeAngle E p))) (Complex.normSq_nonneg _)
  case haA =>
    intro i (p : ℝ × N) (hp' : p ∈ P)
    rw [hlab i p hp', one_pow, one_mul, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_pos.2 (C.isLabelling.ne_zero i p hp')

end FurtherProofs.PropertyP
