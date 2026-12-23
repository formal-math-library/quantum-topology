/-
The bundle of a Hopf map is locally that of the functions and one-forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GlobalFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FramedTwisted
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Rotor
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TwistedForms
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Twisted
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Double
import Canon.Manifold.Orientation.Euclidean

/-!
# Hopf bundles and forms

Where the second function of a Hopf map has a square root, the bundle of the map has a frame over
the regular points.  So it is the bundle of the functions and one-forms near compact parts of open
sets with coordinates.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfBy.exists_isCovered_formAlgebra`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open SingularInstanton (imUnit)

/-- A unit quaternion turns the plane of `j` and `k` by the direction of the principal root of a
complex number. -/
private theorem exists_conj_eq_signTurn (c : ℂ) : ∃ p : ℍ[ℝ], ‖p‖ = 1 ∧
    ∀ r : ℂ, r ^ 2 = c → r ≠ 0 → ∀ q : ℍ[ℝ], p * q * p⁻¹ = signTurn (rootSign r) 1
      (q.re + q.imI • imUnit 0 + (‖r‖⁻¹ * (r.re * q.imJ + r.im * -q.imK)) • imUnit 1 +
        (‖r‖⁻¹ * (r.re * q.imK + r.im * q.imJ)) • imUnit 2) := by
  obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  obtain rfl | hw := eq_or_ne w 0
  · exact ⟨1, norm_one, fun r hr hr0 => absurd (by simpa using hr) hr0⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (rootSign w : ℤ) * ‖w‖⁻¹ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (t * w) two_pos
  have h1 : ‖z‖ ^ 2 = 1 := by
    rw [← norm_pow, hz, norm_mul, ht]
    obtain h | h := Int.units_eq_one_or (rootSign w) <;> simp [h, hw]
  have h2 : z.re ^ 2 + z.im ^ 2 = 1 := by
    rw [← h1, Complex.sq_norm, Complex.normSq_apply]
    ring
  have h3 : z.re ^ 2 - z.im ^ 2 = t * w.re := by
    simpa [sq] using congrArg Complex.re hz
  have h4 : z.re * z.im + z.im * z.re = t * w.im := by
    simpa [sq] using congrArg Complex.im hz
  have hp : ‖(z : ℍ[ℝ])‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [h2]
  refine ⟨z, hp, fun r hr hr0 q => .trans ?_ (signTurn_apply _ _ _).symm⟩
  rw [inv_eq_of_mul_eq_one_right (SingularInstanton.mul_star_of_norm_eq_one hp)]
  have h5 : (rootSign r : ℤ) * (‖r‖⁻¹ * r.re) = t * w.re ∧
      (rootSign r : ℤ) * (‖r‖⁻¹ * r.im) = t * w.im := by
    obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 hr
    · exact ⟨by rw [ht, mul_assoc], by rw [ht, mul_assoc]⟩
    · have h6 := rootSign_mul (a := -1) (.inr hw)
      simp at h6
      simp [h6, ht, mul_assoc]
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;> simp <;> simp [imUnit]
  · linear_combination q.re * h2
  · linear_combination q.imI * h2
  · linear_combination q.imJ * (h3 - h5.1) - q.imK * (h4 - h5.2)
  · linear_combination q.imK * (h3 - h5.1) + q.imJ * (h4 - h5.2)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]

/-- The bundle of a Hopf map has a frame over the regular points where the second function has a
square root. -/
private theorem exists_isSmoothAt_conj [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n}
    {F : QuaternionBundle T} {ψ : M → ℂ × ℂ} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F.IsHopfBy ψ U) :
    ∃ p : M → ℍ[ℝ], (∀ x, ‖p x‖ = 1) ∧ ∀ x, (lift x : Cover I M) ∈ regular → (ψ x).1 ≠ 0 →
      (ψ x).2 ∈ Complex.slitPlane → ∀ q, F.IsSmoothAt (fun y => p y * q * (p y)⁻¹) x := by
  have h1 (x : M) : ∃ u : ℍ[ℝ], ‖u‖ = 1 ∧ ∀ q, U x q = u * q * u⁻¹ := by
    obtain ⟨u, -, hu⟩ := InstantonKnot.exists_conj_of_map_mul (P := ℝ) isOpen_univ convex_univ
      (τ := fun _ => U x) (fun _ => h.map_mul x) fun _ => contDiffOn_const
    exact ⟨u 0, hu 0 (mem_univ _)⟩
  choose u hu1 hu using h1
  choose v hv1 hv using fun x => exists_conj_eq_signTurn (ψ x).1
  refine ⟨fun x => u x * v x, fun x => by simp [hu1, hv1], fun x hx hx1 hx2 q => ?_⟩
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (ψ x).1 two_pos
  obtain ⟨d, hd, hd0⟩ : ∃ d : ℂ, d ^ 2 = (ψ x).2 ∧ 0 < d.re := by
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (ψ x).2 two_pos
    obtain h0 | h0 | h0 := lt_trichotomy d.re 0
    · exact ⟨-d, by rw [neg_sq, hd], by simpa⟩
    · rw [← hd, Complex.mem_slitPlane_iff] at hx2
      simp [sq, h0, (mul_self_nonneg d.im).not_gt] at hx2
    · exact ⟨d, hd, h0⟩
  obtain ⟨W, r, V, hxW, hr, hV, hVU, hrx⟩ := h.exists_frame_of_sq_eq (c := (c, d)) (x := x)
    (Prod.ext hc hd)
  have h2 := hr.contMDiffOn.contMDiffAt (hr.isOpen.mem_nhds hxW)
  have h3 : (r (lift x)).1 ≠ 0 := by
    rw [hrx]
    exact ne_zero_pow two_ne_zero (hc ▸ hx1)
  have h4 (a b : ℝ) : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y => ‖(r y).1‖⁻¹ * ((r y).1.re * a + (r y).1.im * b)) (lift x) := by
    have h5 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ‖p.1‖⁻¹ * (p.1.re * a + p.1.im * b))
        (r (lift x)) := by
      refine ((contDiffAt_fst.norm ℝ h3).inv (norm_ne_zero_iff.2 h3)).mul ?_
      exact (((Complex.reCLM.contDiff.comp contDiff_fst).mul contDiff_const).add
        ((Complex.imCLM.contDiff.comp contDiff_fst).mul contDiff_const)).contDiffAt
    exact h5.contMDiffAt.comp _ h2
  refine InstantonKnot.MetricBundle.IsSmoothAt.congr_of_eventuallyEq
    (((hV (q.re + q.imI • imUnit 0) _ hxW).add (.smul (h4 q.imJ (-q.imK))
      (hV (imUnit 1) _ hxW))).add (.smul (h4 q.imK q.imJ) (hV (imUnit 2) _ hxW))) ?_
  filter_upwards [hr.isOpen.mem_nhds hxW, isOpen_regular.mem_nhds hx,
    h2.continuousAt.fst.eventually_ne h3, (Complex.continuous_re.continuousAt.comp
      h2.continuousAt.snd).eventually_const_lt (u := 0) (by simpa [hrx])] with y hy hyr hy1 hy2
  have h6 : (r y).1 ^ 2 = (ψ (proj y)).1 := congrArg Prod.fst (hr.sq_eq hy)
  have h7 : rootSign (r y).2 = 1 := if_pos (.inl hy2)
  rw [← map_smul, ← map_smul, ← map_add, ← map_add, hVU y hy (.inr hyr), h7]
  refine Eq.trans ?_ (congrArg (U (proj y)) (hv _ _ h6 hy1 q))
  simp [hu, mul_assoc]

/-- The constant frame of a Euclidean space is positive. -/
private theorem exists_isOriented_euclidean (n : ℕ) :
    ∃ (e : Fin n → (x : EuclideanSpace ℝ (Fin n)) → TangentSpace (𝓡 n) x)
      (he : IsLocalFrameOn (𝓡 n) (EuclideanSpace ℝ (Fin n)) ∞ e univ),
      (InstantonKnot.MetricFrame.ofFrame he).IsOriented (Orientation.euclidean n) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  refine ⟨fun i _ => b i, ⟨fun _ => b.linearIndependent, fun _ => b.span_eq.ge, fun i =>
    (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const).contMDiffOn⟩, hn, fun x => ?_⟩
  exact (congrArg _ (b.coe_reindex _)).symm.trans (frameSign_basis_of_eq
    (V := EuclideanSpace ℝ (Fin n)) (o := (Orientation.euclidean n).toFun x)
      (b := b.reindex (finCongr hn.symm)) (Module.Basis.orientation_reindex _ _))

variable [ChartedSpace H M] [IsManifold I ∞ M] [OrbifoldSpace I M]

/-- Maps which keep the orientation have positive determinants. -/
private theorem det_derivMatrix_pos {n : ℕ} {T : MetricFrame I M n} {o : Manifold.Orientation I M}
    (hT : T.IsOver o) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold I' ∞ N] {S : InstantonKnot.MetricFrame I' N n}
    {o' : Manifold.Orientation I' N} (hS : S.IsOriented o') {r : M → N} {y : Cover I M}
    (hy : y ∈ regular) (hp : MDifferentiableAt I I (proj : Cover I M → M) y)
    (hr : MDifferentiableAt I I' r (proj y)) (hro : o.PreservesAt o' r (proj y)) :
    0 < (T.cover.derivMatrix S (r ∘ proj) y).det := by
  obtain ⟨hn, h1⟩ := hT
  obtain ⟨rfl, h2⟩ := hS
  obtain ⟨B, hB, h3⟩ := InstantonKnot.exists_matrix_of_frameSign
    ((frameSign_mfderiv_of_preservesAt hro hn.symm _).trans (h1 y hy)) (h2 (r (proj y)))
  rwa [S.eq_of_sum_smul_frame_eq (x := r (proj y)) fun i =>
    (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T.cover S (r ∘ proj) y i).symm.trans
      ((congrArg (fun L : E →L[ℝ] E' => L (T.cover.frame i y)) (mfderiv_comp y hr hp)).trans
        (h3 i))]

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] [OrbifoldSpace I M]
  {T : MetricFrame I M 3} {F : QuaternionBundle T} {ψ : M → ℂ × ℂ} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **The bundle of a Hopf map is that of the functions and one-forms** near compact parts of open
sets with coordinates, if the second function has a square root there. -/
theorem QuaternionBundle.IsHopfBy.exists_isCovered_formAlgebra (h : F.IsHopfBy ψ U)
    (hψ : IsHopfMap I ψ) (hM : IsHopfSpace I ψ) (hM' : IsLocallyDouble I M)
    {o : Manifold.Orientation I M} (hT : T.IsOver o) {O : Set M} (hO : IsOpen O)
    (hO' : ∀ x ∈ O, (ψ x).2 ∈ Complex.slitPlane) {r : M → EuclideanSpace ℝ (Fin 3)}
    (hr : ∀ x ∈ O, IsLocalDiffeomorphAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ r x ∧
      o.PreservesAt (Orientation.euclidean 3) r x) {K : Set M} (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ (A : Set M) (hA : IsOpen A) (V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), K ⊆ A ∧
      (∀ x p q, V x (p * q) = V x p * V x q) ∧
        F.IsCovered T.formAlgebra.toMetricBundle (OpenPartialHomeomorph.ofSet A hA) V := by
  have hX := hM.isSharp hψ
  have : IsNearlyDouble I M := ⟨hX, fun y => (hasOrder_two_iff.2 hM' y).of_dvd (by norm_num),
    ∅, finite_empty, fun y _ => hM'.isDoubleAt y⟩
  obtain ⟨p, hp, hpF⟩ := exists_isSmoothAt_conj h
  obtain ⟨e, he, hS⟩ := exists_isOriented_euclidean 3
  have hreg {x : M} : (lift x : Cover I M) ∈ regular ↔ (ψ x).1 ≠ 0 ∧ (ψ x).2 ≠ 0 := by
    rw [hM.mem_regular_iff, proj_lift]
  refine exists_isCovered_of_isTwistedAt hM' hX (T.isSlight_compl_regular
    (by rw [hT.choose]; decide)).isNonseparating hO hp (fun _ => norm_rotor _)
    (fun x hx hxr => ⟨hpF x hxr (hreg.1 hxr).1 (hO' x hx), T.isSmoothAt_rotor
      (S := .ofFrame he) (r := r) (fun _ => ⟨(), mem_univ _, fun _ _ => rfl⟩) ?_⟩)
    (fun x _ hx => ⟨h.isTwistedAt hψ hM (by rwa [hreg, not_and_or, not_not, not_not] at hx),
      T.isTwistedAt_formAlgebra fun W hW hi => hx (hX _ ⟨W, hW, hi⟩)⟩) hK hKO
  filter_upwards [isOpen_regular.mem_nhds hxr,
    (hO.preimage continuous_proj).mem_nhds (by rwa [mem_preimage, proj_lift])] with y hy hyO
  have h1 := (hr _ hyO).1.contMDiffAt
  exact ⟨h1.comp y (hM.contMDiff_proj y), det_derivMatrix_pos hT hS hy
    (hM.contMDiff_proj.mdifferentiable (by simp) y) (h1.mdifferentiableAt (by simp)) (hr _ hyO).2⟩

end FurtherProofs.Orbifold
