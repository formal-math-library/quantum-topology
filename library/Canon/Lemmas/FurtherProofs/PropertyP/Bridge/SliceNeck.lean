/-
The slices of a cylinder with holes are necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CircleFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SwappedLabels

/-!
# Slices of a cylinder with holes

Between two of its holes, a cylinder over the product of a surface and a circle contains a neck over
the surface, if the labels there are those of the neck in the other order.

## Main results

* `FurtherProofs.PropertyP.IsStack.exists_sliceNeck`: the neck between two holes.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Topology
open Set Manifold Module TopologicalSpace
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]}

/-- **Earlier holes** change the covering by their maps to the circle. -/
theorem isSquareTimes_earlierHoles {W : Type*} [TopologicalSpace W] {U : Set W} {t : W → ℝ}
    {y : W → N} (ht : ContinuousOn t U) (hy : ContinuousOn y U) {L : List (ℝ × (N → ℂ))}
    (hL : ∀ h ∈ L, IsCircleMap h.2 ∧ ∀ w ∈ U, h.1 < t w) :
    IsSquareTimes U (fun w => (L.map fun h => h.2 (y w)).prod) fun w => stackHole L (t w, y w) := by
  induction L with
  | nil => exact ⟨fun _ => 1, continuousOn_const, fun w _ => ⟨one_ne_zero, by simp [stackHole]⟩⟩
  | cons h L ih =>
    obtain ⟨⟨h1, h2⟩, h3⟩ := List.forall_mem_cons.1 hL
    have h0 := h1.contMDiff.continuous
    have h4 := (IsSquareTimes.const_mul U (fun w => h.2 (y w)) (neg_ne_zero.2 one_ne_zero)).mul
      (isSquareTimes_one_later (U := U) (T := fun w => -(t w - h.1))
        (z := fun w => conj (h.2 (y w))) (by fun_prop)
        (Complex.continuous_conj.comp_continuousOn (h0.comp_continuousOn hy))
        (fun w _ => (Complex.norm_conj _).trans (h1.norm_eq_one _)) fun w hw =>
          neg_neg_of_pos (sub_pos.2 (h2 w hw)))
    obtain ⟨r, hr, h5⟩ := h4.mul (ih h3)
    refine ⟨r, hr, fun w hw => ⟨(h5 w hw).1, ?_⟩⟩
    have h6 := (h5 w hw).2
    have h7 : h.2 (y w) * conj (h.2 (y w)) = 1 := by
      rw [Complex.mul_conj', h1.norm_eq_one]
      simp
    simp only [stackHole, List.map_cons, List.prod_cons, mul_one] at h6 ⊢
    rw [← h6]
    congr 1
    push_cast
    linear_combination -(1 - (t w - h.1) : ℂ) * h7

theorem IsSquareTimes.comp_univ {W W' : Type*} [TopologicalSpace W] [TopologicalSpace W']
    {F G : W' → ℂ} (h : IsSquareTimes univ F G) {U : Set W} {y : W → W'} (hy : ContinuousOn y U) :
    IsSquareTimes U (fun w => F (y w)) fun w => G (y w) := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨fun w => r (y w), hr.comp hy (mapsTo_univ _ _), fun w _ => h (y w) trivial⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {a b : N → ℂ}
  {L L₁ L₂ : List (ℝ × (N → ℂ))} {K : SurfaceNeck} {J : K × ℝ → N}

/-- **The slices of a cylinder between two holes are necks**, if the first label is given by the
second function of the neck and the second label by its first one and the circle. -/
theorem IsStack.exists_sliceNeck (H : IsStack a b L)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (hJ : IsCircleProduct J)
    (hF : K.IsTurnedFrame J f v) {p : N → K} (hp : ∀ q, p (J q) = q.1) {z : N → ℂ}
    (hz : ∀ q, z (J q) = Complex.exp (q.2 * Complex.I)) (hL : L = L₁ ++ L₂) {t ε : ℝ} (hε : 0 < ε)
    (ht : -1 ≤ t - ε) (ht' : t + ε ≤ 1) (h₁ : ∀ h ∈ L₁, h.1 ≤ t - ε) (h₂ : ∀ h ∈ L₂, t + ε ≤ h.1)
    (ha : IsSquareTimes univ (fun y => K.right (p y)) fun y => a y * (L₁.map fun h => h.2 y).prod)
    (hb : IsSquareTimes univ (fun y => K.left (p y) * z y) b) :
    ∃ m : K.piece → (H.cylinder hf).piece.relabel swapSigns, Piece.IsPart m ∧
      Piece.CarriesField m (fun x => normalField K.normal (K.base x).2)
        (fun x => v ((H.cylinder hf).base x).2) ∧
      ∀ x, (H.cylinder hf).base (m x) = annulusMap J t ε (K.base x) := by
  set C := H.cylinder hf
  let g : ℂ × K → ℝ × N := annulusMap J t ε
  obtain ⟨f', -, hf'⟩ := hJ.exists_frame K.isStableFrame
  have h0 : ∀ w ∈ K.region, w.1 ≠ 0 := fun w hw => SurfaceNeck.ne_zero_of_mem hw
  have hgs : ContMDiffOn (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 3)) ∞ g K.region := fun w hw =>
    (hJ.isPlaneAt_annulusMap K.isStableFrame hf' _ ε (h0 w hw)
      w.2).contMDiffAt.contMDiffWithinAt
  have hgt : ∀ w ∈ K.region, (g w).1 ∈ Ioo (t - ε) (t + ε) := fun w hw => by
    have h1 : 0 < ‖w.1‖ := norm_pos_iff.2 (h0 w hw)
    have h2 := (Real.lt_log_iff_exp_lt h1).2 hw.1
    have h3 := (Real.log_lt_iff_lt_exp h1).2 hw.2
    exact ⟨show t - ε < t + ε * _ by nlinarith, show t + ε * _ < t + ε by nlinarith⟩
  have hy : ContinuousOn (fun w => (g w).2) K.region := hgs.continuousOn.snd
  have hgL : ∀ q, stackHole L q = stackHole L₁ q * stackHole L₂ q := fun q => by
    simp [stackHole, hL]
  have hH : ∀ h ∈ L₁ ++ L₂, IsCircleMap h.2 := fun h hh => (H.hole h (hL ▸ hh)).2
  -- the square roots
  obtain ⟨r₀, hr₀, e₀⟩ : IsSquareTimes (K.region : Set (ℂ × K)) (fun w => K.right w.2)
      fun w => C.label 0 (g w) := by
    have h1 := isSquareTimes_earlierHoles (U := (K.region : Set (ℂ × K))) hgs.continuousOn.fst hy
      fun h hh => ⟨hH h (List.mem_append_left _ hh), fun w hw => (h₁ h hh).trans_lt (hgt w hw).1⟩
    have h2 := isSquareTimes_stackHole (U := (K.region : Set (ℂ × K))) hgs.continuousOn.fst hy
      fun h hh => ⟨hH h (List.mem_append_right _ hh), fun w hw => (hgt w hw).2.trans_le (h₂ h hh)⟩
    obtain ⟨r, hr, h3⟩ := ha.comp_univ hy
    obtain ⟨r', hr', h4⟩ := h1.mul h2
    refine ⟨fun w => r w * r' w, hr.mul hr', fun w hw =>
      ⟨mul_ne_zero (h3 w hw).1 (h4 w hw).1, ?_⟩⟩
    have h5 : a (g w).2 * (L₁.map fun h => h.2 (g w).2).prod = r w ^ 2 * K.right w.2 :=
      (h3 w hw).2.trans (congrArg (fun s => r w ^ 2 * K.right s) (hp _))
    have h6 : stackHole L₁ (g w) * stackHole L₂ (g w) =
        r' w ^ 2 * ((L₁.map fun h => h.2 (g w).2).prod * 1) := (h4 w hw).2
    show a (g w).2 * stackHole L (g w) = (r w * r' w) ^ 2 * K.right w.2
    rw [hgL, h6]
    linear_combination r' w ^ 2 * h5
  obtain ⟨r₁, hr₁, e₁⟩ : IsSquareTimes (K.region : Set (ℂ × K)) (fun w => K.left w.2 * w.1)
      fun w => C.label 1 (g w) := by
    refine IsSquareTimes.trans ⟨fun w => ((√‖w.1‖)⁻¹ : ℝ), ?_, fun w hw => ?_⟩ (hb.comp_univ hy)
    · refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.inv₀ (by fun_prop)
        fun w hw => ?_)
      exact (Real.sqrt_pos.2 (norm_pos_iff.2 (h0 w hw))).ne'
    · have h1 : 0 < ‖w.1‖ := norm_pos_iff.2 (h0 w hw)
      have h2 : z (g w).2 = w.1 / ‖w.1‖ := by
        refine (hz _).trans ?_
        rw [eq_div_iff (by simpa using h0 w hw), mul_comm, Complex.norm_mul_exp_arg_mul_I]
      refine ⟨by simpa using (Real.sqrt_pos.2 h1).ne', ?_⟩
      show K.left (p (g w).2) * z (g w).2 = _
      rw [h2, show p (g w).2 = w.2 from hp _, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt h1.le]
      push_cast
      ring
  let g' : ℂ × K → ℝ × C := g
  have hgC : MapsTo g' K.region C.part := fun w hw => by
    refine ⟨⟨⟨ht.trans_lt (hgt w hw).1, (hgt w hw).2.trans_le ht'⟩, trivial⟩, fun h1 => ?_⟩
    refine mul_ne_zero (pow_ne_zero 2 (e₀ w hw).1) (K.isLabelling.ne_zero 1 w hw) ?_
    exact (e₀ w hw).2.symm.trans (mul_eq_zero_of_right _ h1)
  have hgi : InjOn g K.region := fun w hw w' hw' h => by
    have h1 := norm_pos_iff.2 (h0 w hw)
    have h2 := norm_pos_iff.2 (h0 w' hw')
    have h3 : ‖w.1‖ = ‖w'.1‖ := Real.log_injOn_pos h1 h2
      (mul_left_cancel₀ hε.ne' (add_left_cancel (congrArg Prod.fst h)))
    have h4 := congrArg (fun q => p q.2) h
    have h5 := congrArg (fun q => z q.2) h
    refine Prod.ext ?_ ((hp _).symm.trans (h4.trans (hp _)))
    rw [← Complex.norm_mul_exp_arg_mul_I w.1, ← Complex.norm_mul_exp_arg_mul_I w'.1, h3]
    exact congrArg _ ((hz _).symm.trans (h5.trans (hz _)))
  have hK : IsLabelling (𝓘(ℝ, ℂ).prod (𝓡 2)) (fun i => K.label (Equiv.swap 0 1 i)) K.region :=
    ⟨fun i => K.isLabelling.contMDiffOn _, fun i => K.isLabelling.ne_zero _⟩
  obtain ⟨m, hm, -, hmb⟩ := K.isLabelling.exists_swap hK SurfaceNeck.finrank_neck K.isLocalFrameOn
    fun _ => rfl
  have hr : ∀ i, ∀ w ∈ K.region, C.label i (g w) =
      (![r₀, r₁] : Fin 2 → ℂ × K → ℂ) i w ^ 2 * K.label (Equiv.swap 0 1 i) w :=
    Fin.forall_fin_two.2 ⟨fun w hw => (e₀ w hw).2, fun w hw => (e₁ w hw).2⟩
  have hrc : ∀ i, ContinuousOn ((![r₀, r₁] : Fin 2 → ℂ × K → ℂ) i) K.region :=
    Fin.forall_fin_two.2 ⟨hr₀, hr₁⟩
  let M (w : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
    complexMatrix w⁻¹ * !![ε, 0; 0, 1] * complexMatrix (w / ‖w‖)
  let u (w : ℂ × K) : ℍ[ℝ] := unitQuaternion (normalField K.normal w.2) (w.1 / ‖w.1‖)
  let P (q : ℝ × (ℂ × K)) : Matrix (Fin 4) (Fin 4) ℝ := planeMatrix (normalField K.normal q.2.2)
    ((1 - Real.smoothTransition q.1) • 1 + Real.smoothTransition q.1 • M q.2.1)
  have hn : ∀ w : ℂ × K, normalField K.normal w.2 * normalField K.normal w.2 = -1 := fun w =>
    K.isStableFrame.normal_mul_self _
  have hc1 : ∀ w ∈ K.region, ‖w.1 / ‖w.1‖‖ = 1 := fun w hw => by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (h0 w hw))]
  have hu1 : ∀ w ∈ K.region, ‖u w‖ = 1 := fun w hw => norm_unitQuaternion (hn w) (hc1 w hw)
  have hM : ∀ w ∈ K.region, 0 < (M w.1).det ∧ 0 ≤ (M w.1).trace := fun w hw =>
    det_and_trace_annulus hε (h0 w hw)
  have hns : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 2)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun w : ℂ × K =>
      normalField K.normal w.2 := K.isStableFrame.contMDiff_normalField.comp contMDiff_snd
  have hcs : ∀ w ∈ K.region, ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun w : ℂ × K => w.1 / ‖w.1‖) w := fun w hw =>
    (contDiffAt_id.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (contDiffAt_norm ℝ (h0 w hw))).inv (by simpa using h0 w hw))).comp_contMDiffAt
        (f := Prod.fst) contMDiffAt_fst
  have hMs : ∀ i j, ∀ w ∈ K.region, ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓡 2)) 𝓘(ℝ) ∞
      (fun w : ℂ × K => M w.1 i j) w := fun i j w hw => by
    simp only [M, Matrix.mul_apply]
    exact ContMDiffAt.sum fun k _ => (ContMDiffAt.sum fun l _ => (contMDiffAt_complexMatrix
      ((contDiffAt_inv ℝ (h0 w hw)).comp_contMDiffAt (f := Prod.fst) contMDiffAt_fst) _ _).mul
        contMDiffAt_const).mul (contMDiffAt_complexMatrix (hcs w hw) _ _)
  have hge : ∀ i, ∀ w ∈ K.region, mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 3)) g' w
      (stableFrame planeFrame K.normal K.tangent i w) = ∑ j, (planeMatrix (normalField K.normal w.2)
        (M w.1) * pairTurn (u w) 1) i j • cylinderFrame f j (g' w) := fun i w hw =>
    hF.mfderiv_annulusMap hJ _ ε (h0 w hw) w.2 i
  have h1 := IsLabelling.isPart_map (hA := hK) (hE := SurfaceNeck.finrank_neck)
    (he := K.isLocalFrameOn) (hA' := C.isLabelling) (hE' := HoledCylinder.finrank_cylinder)
    (he' := isLocalFrameOn_cylinderFrame C.isLocalFrameOn) hgC hr hgs hrc hgi fun w hw =>
      ⟨_, ?_, fun i => hge i w hw⟩
  have h2 := IsLabelling.carriesField_map (hA := hK) (hE := SurfaceNeck.finrank_neck)
    (he := K.isLocalFrameOn) (hA' := C.isLabelling) (hE' := HoledCylinder.finrank_cylinder)
    (he' := isLocalFrameOn_cylinderFrame C.isLocalFrameOn) hgC hr hgs hrc (u := u) (v := fun _ => 1)
    (P := P) (s := fun w => normalField K.normal w.2) (s' := fun q => v q.2) ?_ contMDiffOn_const ?_
    hu1 (fun _ _ => norm_one) ?_ ?_ ?_ ?_
  · refine ⟨_, (h1.relabel swapSigns).comp hm.isPart, (h2.relabel swapSigns).comp
      (hm.carriesField fun x => ?_) (h1.relabel swapSigns) hm.isPart, fun x => ?_⟩
    · exact congrArg (fun w => normalField K.normal w.2) (hmb x)
    · exact (IsLabelling.base_map hgC hr (m x)).trans (congrArg g' (hmb x))
  · intro w hw
    exact (((Complex.reCLM.contDiff.contDiffAt.comp_contMDiffAt (hcs w hw)).smul
      contMDiffAt_const).add ((Complex.imCLM.contDiff.contDiffAt.comp_contMDiffAt (hcs w hw)).smul
        (hns w))).contMDiffWithinAt
  · intro i j q hq
    have h3 : ContMDiffAt (𝓘(ℝ).prod (𝓘(ℝ, ℂ).prod (𝓡 2))) 𝓘(ℝ) ∞
        (fun q : ℝ × (ℂ × K) => Real.smoothTransition q.1) q :=
      Real.smoothTransition.contDiff.contDiffAt.comp_contMDiffAt contMDiffAt_fst
    exact (contMDiffAt_planeMatrix ((hns q.2).comp q contMDiffAt_snd) (fun i j =>
      ((contMDiffAt_const.sub h3).mul contMDiffAt_const).add
        (h3.mul ((hMs i j q.2 hq.2).comp q contMDiffAt_snd))) i j).contMDiffWithinAt
  · intro t w hw
    rw [det_planeMatrix (hn w)]
    exact (det_segment_pos (hM w hw).1 (hM w hw).2 ⟨Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩).ne'
  · intro w hw
    simp [P, planeMatrix_one]
  · intro i w hw
    have h3 : P (1, w) = planeMatrix (normalField K.normal w.2) (M w.1) := by
      simp [P, Real.smoothTransition.one_of_one_le le_rfl]
    rw [h3]
    exact hge i w hw
  · intro w hw
    have h3 : normalField K.normal w.2 * u w = u w * normalField K.normal w.2 := by
      simp [u, unitQuaternion, mul_add, add_mul]
    rw [mul_assoc, h3, ← mul_assoc, star_mul_self_of_norm_eq_one (hu1 w hw), one_mul]
    exact hF.field_eq _
  · rw [Matrix.det_mul, det_planeMatrix (hn w), det_pairTurn, hu1 w hw, norm_one]
    simpa using (hM w hw).1

end FurtherProofs.PropertyP
