/-
Spanning surfaces of links have adapted exteriors.
-/
import Canon.Lemmas.GordonLitherland.EdgeChart
import Canon.Lemmas.GordonLitherland.EdgeTube
import Canon.Lemmas.Knot.GordonLitherland.PushIn
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.StereographicParallel
import Canon.Lemmas.SkeinStructure.StateSurface.GraphExterior

/-!
# Exteriors adapted to a spanning surface

Every neighbourhood of a link of the 3-sphere contains the tubes of an exterior adapted to a given
spanning surface.  In a tube whose positive real direction points into the surface, the surface is
near the link the graph of a continuous function over the non-negative real parts, and such a graph
has adapted exteriors.

## Main results

* `FurtherTheory.exists_tube_graph`: the graph.
* `FurtherTheory.exists_isExteriorAdaptedTo`: the exteriors.
-/

open Metric Set Filter Topology
open scoped Manifold ContDiff

namespace FurtherTheory

/-- A closed subset of `S¹ × ℂ` that contains the core and near the core has exactly one point
over each real part that is not negative, and none over the others, is near the core the graph of a
continuous function. -/
theorem exists_continuous_graph {S : Set (Circle × ℂ)} (hS : IsClosed S)
    (h0 : ∀ z, (z, (0 : ℂ)) ∈ S)
    (huniq : ∀ z₀ : Circle, ∀ᶠ p : (ℂ × ℂ) × Circle in 𝓝 (0, z₀), p.1.1.re = p.1.2.re →
      (p.2, p.1.1) ∈ S → (p.2, p.1.2) ∈ S → 0 ≤ p.1.1.re ∧ p.1.1 = p.1.2)
    (hex : ∀ z₀ : Circle, ∀ r > 0, ∀ᶠ p : ℝ × Circle in 𝓝 (0, z₀), 0 ≤ p.1 →
      ∃ y : ℝ, |y| ≤ r ∧ (p.2, (⟨p.1, y⟩ : ℂ)) ∈ S) :
    ∃ g : C(Circle × ℝ, ℝ), (∀ z, g (z, 0) = 0) ∧
      ∀ᶠ w : ℂ in 𝓝 0, ∀ z, (z, w) ∈ S ↔ 0 ≤ w.re ∧ w.im = g (z, w.re) := by
  obtain ⟨ε, hε, hu⟩ := Metric.eventually_nhds_iff.1 <|
    (isCompact_univ (X := Circle)).eventually_forall_of_forall_eventually (x₀ := (0 : ℂ × ℂ))
      (P := fun q z => q.1.re = q.2.re → (z, q.1) ∈ S → (z, q.2) ∈ S → 0 ≤ q.1.re ∧ q.1 = q.2)
      fun z _ => huniq z
  replace hu : ∀ z : Circle, ∀ w w' : ℂ, ‖w‖ < ε → ‖w'‖ < ε → w.re = w'.re → (z, w) ∈ S →
      (z, w') ∈ S → 0 ≤ w.re ∧ w = w' := fun z w w' hw hw' =>
    hu (y := (w, w')) (by rw [dist_zero_right, Prod.norm_def]; exact max_lt hw hw') z (mem_univ z)
  set r : ℝ := ε / 3 with hr
  have hr0 : 0 < r := by positivity
  have hnorm : ∀ s y : ℝ, |s| ≤ r → |y| ≤ r → ‖(⟨s, y⟩ : ℂ)‖ < ε := fun s y hs hy =>
    (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by show |s| + |y| < ε; linarith)
  obtain ⟨δ, hδ, hx⟩ := Metric.eventually_nhds_iff.1 <|
    (isCompact_univ (X := Circle)).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun s z => 0 ≤ s → ∃ y : ℝ, |y| ≤ r ∧ (z, (⟨s, y⟩ : ℂ)) ∈ S) fun z _ => hex z r hr0
  set ρ : ℝ := min (δ / 2) r with hρ
  have hρ0 : 0 < ρ := lt_min (half_pos hδ) hr0
  have hρr : ρ ≤ r := min_le_right _ _
  have hx' : ∀ p : Circle × Icc (0 : ℝ) ρ, ∃ y : Icc (-r) r, (p.1, (⟨p.2, y⟩ : ℂ)) ∈ S := by
    rintro ⟨z, s, hs0, hs1⟩
    obtain ⟨y, hy, hyS⟩ := hx (y := s) (by
      rw [dist_zero_right, Real.norm_of_nonneg hs0]
      have := min_le_left (δ / 2) r
      linarith) z (mem_univ z) hs0
    exact ⟨⟨y, abs_le.1 hy⟩, hyS⟩
  choose Y hY using hx'
  have habs : ∀ s : Icc (0 : ℝ) ρ, |(s : ℝ)| ≤ r := fun s => by
    rw [abs_of_nonneg s.2.1]
    exact s.2.2.trans hρr
  have hYu : ∀ (p : Circle × Icc (0 : ℝ) ρ) (y : Icc (-r) r),
      (p.1, (⟨p.2, y⟩ : ℂ)) ∈ S → y = Y p := fun p y hy =>
    Subtype.ext (congrArg Complex.im (hu p.1 _ _ (hnorm _ _ (habs _) (abs_le.2 y.2))
      (hnorm _ _ (habs _) (abs_le.2 (Y p).2)) rfl hy (hY p)).2)
  have hmk : Continuous fun p : (Circle × Icc (0 : ℝ) ρ) × Icc (-r) r =>
      (p.1.1, (⟨p.1.2, p.2⟩ : ℂ)) := by
    refine (continuous_fst.comp continuous_fst).prodMk ?_
    have : (fun p : (Circle × Icc (0 : ℝ) ρ) × Icc (-r) r => (⟨p.1.2, p.2⟩ : ℂ)) =
        fun p => ((p.1.2 : ℝ) : ℂ) + ((p.2 : ℝ) : ℂ) * Complex.I := by
      funext p
      exact Complex.mk_eq_add_mul_I _ _
    rw [this]
    fun_prop
  have hYc : Continuous Y := continuous_iff_isClosed.2 fun C hC => by
    have hcl : IsClosed {p : (Circle × Icc (0 : ℝ) ρ) × Icc (-r) r |
        (p.1.1, (⟨p.1.2, p.2⟩ : ℂ)) ∈ S ∧ p.2 ∈ C} :=
      (hS.preimage hmk).inter (hC.preimage continuous_snd)
    convert isClosedMap_fst_of_compactSpace _ hcl using 1
    ext p
    refine ⟨fun hp => ⟨(p, Y p), ⟨hY p, hp⟩, rfl⟩, ?_⟩
    rintro ⟨⟨p, y⟩, ⟨h1, h2⟩, rfl⟩
    exact hYu p y h1 ▸ h2
  have hY0 : ∀ z : Circle, ∀ s : Icc (0 : ℝ) ρ, (s : ℝ) = 0 → (Y (z, s) : ℝ) = 0 := by
    rintro z ⟨s, hs⟩ (rfl : s = 0)
    rw [← hYu (z, ⟨0, hs⟩) ⟨0, by constructor <;> linarith⟩ (h0 z)]
  refine ⟨⟨fun p => (Y (p.1, projIcc 0 ρ hρ0.le p.2) : ℝ), by fun_prop⟩, fun z =>
    hY0 z _ (by simp [projIcc_left]), ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ0] with w hw z
  rw [mem_ball_zero_iff] at hw
  have hre := (Complex.abs_re_le_norm w).trans_lt hw
  have him := (Complex.abs_im_le_norm w).trans_lt hw
  have hwε : ‖w‖ < ε := hnorm w.re w.im (by linarith) (by linarith)
  constructor
  · intro h
    have h1 := (hu z w w hwε hwε rfl h h).1
    refine ⟨h1, ?_⟩
    have hmem : w.re ∈ Icc 0 ρ := ⟨h1, (le_abs_self _).trans hre.le⟩
    show w.im = (Y (z, projIcc 0 ρ hρ0.le w.re) : ℝ)
    rw [projIcc_of_mem _ hmem]
    exact congrArg Subtype.val (hYu (z, ⟨w.re, hmem⟩)
      ⟨w.im, abs_le.1 (him.le.trans hρr)⟩ h)
  · rintro ⟨h1, h2⟩
    have hmem : w.re ∈ Icc 0 ρ := ⟨h1, (le_abs_self _).trans hre.le⟩
    replace h2 : w.im = (Y (z, projIcc 0 ρ hρ0.le w.re) : ℝ) := h2
    rw [projIcc_of_mem _ hmem] at h2
    have := hY (z, ⟨w.re, hmem⟩)
    rwa [← h2] at this

section Zeros

variable {A : ℝ × ℂ → ℝ} {A' : ℝ × ℂ →L[ℝ] ℝ} {t₀ : ℝ}

/-- Near a zero where the derivative in the imaginary direction does not vanish a function has at
most one zero for each real part. -/
theorem eventually_eq_of_apply_eq_zero (hA : HasStrictFDerivAt A A' (t₀, 0))
    (hI : A' (0, Complex.I) ≠ 0) :
    ∀ᶠ p : (ℂ × ℂ) × ℝ in 𝓝 (0, t₀), p.1.1.re = p.1.2.re →
      A (p.2, p.1.1) = 0 → A (p.2, p.1.2) = 0 → p.1.1 = p.1.2 := by
  have ht : Tendsto (fun p : (ℂ × ℂ) × ℝ => ((p.2, p.1.1), (p.2, p.1.2))) (𝓝 (0, t₀))
      (𝓝 ((t₀, 0), (t₀, 0))) := Continuous.tendsto' (by fun_prop) _ _ rfl
  have h := ht.eventually (hA.isLittleO.def (half_pos (norm_pos_iff.2 hI)))
  filter_upwards [h] with p hp hre h1 h2
  obtain ⟨⟨w, w'⟩, t⟩ := p
  simp only [h1, h2, sub_zero, zero_sub, norm_neg] at hp hre
  have hd : ((t, w) - (t, w') : ℝ × ℂ) = (w.im - w'.im) • ((0 : ℝ), Complex.I) := by
    refine Prod.ext (by simp) (Complex.ext (by simp [hre]) (by simp))
  rw [hd, map_smul, norm_smul, norm_smul] at hp
  have hn : ‖((0 : ℝ), Complex.I)‖ = 1 := by simp [Prod.norm_def]
  rw [hn, mul_one] at hp
  have h3 : ‖w.im - w'.im‖ = 0 := by
    by_contra hne
    have h4 : 0 < ‖w.im - w'.im‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have h5 := norm_pos_iff.2 hI
    nlinarith
  exact Complex.ext hre (sub_eq_zero.1 (norm_eq_zero.1 h3))

/-- Near a zero where the derivative in the imaginary direction does not vanish a continuous
function has a zero for each real part. -/
theorem eventually_exists_apply_eq_zero (hA : HasStrictFDerivAt A A' (t₀, 0))
    (hI : A' (0, Complex.I) ≠ 0) (h0 : A (t₀, 0) = 0) (hc : ∀ᶠ p in 𝓝 (t₀, 0), ContinuousAt A p)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, t₀), ∃ y : ℝ, |y| ≤ r ∧ A (p.2, ⟨p.1, y⟩) = 0 := by
  obtain ⟨ε, hε, hcε⟩ := Metric.eventually_nhds_iff.1 hc
  -- heights at which the values have opposite signs
  have hsign : ∀ᶠ y : ℝ in 𝓝 0, y ≠ 0 → 0 < y * (A (t₀, y * Complex.I) * A' (0, Complex.I)) := by
    have ht : Tendsto (fun y : ℝ => (t₀, (y : ℂ) * Complex.I)) (𝓝 0) (𝓝 (t₀, 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have h := ht.eventually (hA.hasFDerivAt.isLittleO.def (half_pos (norm_pos_iff.2 hI)))
    filter_upwards [h] with y hy hy0
    have hd : ((t₀, (y : ℂ) * Complex.I) - (t₀, 0) : ℝ × ℂ) = y • ((0 : ℝ), Complex.I) :=
      Prod.ext (by simp) (by simp)
    have hn : ‖((0 : ℝ), Complex.I)‖ = 1 := by simp [Prod.norm_def]
    rw [h0, sub_zero, hd, map_smul, norm_smul, hn, mul_one, smul_eq_mul] at hy
    set a := A (t₀, (y : ℂ) * Complex.I)
    set c := A' (0, Complex.I)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at hy
    have hyc : 0 < |y * c| := abs_pos.2 (mul_ne_zero hy0 hI)
    have h1 : |a - y * c| * |y * c| ≤ (y * c) ^ 2 / 2 := by
      have : |c| / 2 * |y| = |y * c| / 2 := by rw [abs_mul]; ring
      rw [this] at hy
      have := mul_le_mul_of_nonneg_right hy hyc.le
      rw [← sq_abs (y * c)]
      linarith [sq |y * c|]
    have h2 : -(|a - y * c| * |y * c|) ≤ (a - y * c) * (y * c) := by
      rw [← abs_mul]
      exact neg_abs_le _
    have h3 : 0 < (y * c) ^ 2 := by positivity
    nlinarith
  obtain ⟨δ, hδ, hs⟩ := Metric.eventually_nhds_iff.1 hsign
  set ρ : ℝ := min r (min (ε / 3) (δ / 2)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ ≤ r := min_le_left _ _
  have hρε : ρ ≤ ε / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hρδ : ρ ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hcont : ∀ s t y : ℝ, |s| ≤ ρ → |t - t₀| ≤ ρ → |y| ≤ ρ →
      ContinuousAt A (t, (⟨s, y⟩ : ℂ)) := fun s t y h1 h2 h3 => by
    refine hcε (y := (t, (⟨s, y⟩ : ℂ))) ?_
    rw [Prod.dist_eq, dist_zero_right, Real.dist_eq]
    refine max_lt (by linarith) ((Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_)
    show |s| + |y| < ε
    linarith
  have hval : ∀ e : ℝ, |e| = ρ → ∀ᶠ p : ℝ × ℝ in 𝓝 (0, t₀),
      0 < e * (A (p.2, ⟨p.1, e⟩) * A' (0, Complex.I)) := fun e he => by
    have h1 : 0 < e * (A (t₀, e * Complex.I) * A' (0, Complex.I)) := hs (y := e)
      (by rw [dist_zero_right, Real.norm_eq_abs]; linarith) (fun h => by simp [h] at he; linarith)
    have h2 : ContinuousAt (fun p : ℝ × ℝ => A (p.2, (p.1 : ℂ) + e * Complex.I)) (0, t₀) := by
      refine ContinuousAt.comp (f := fun p : ℝ × ℝ => (p.2, (p.1 : ℂ) + e * Complex.I)) (g := A)
        ?_ (by fun_prop)
      have := hcont 0 t₀ e (by simpa using hρ0.le) (by simpa using hρ0.le) he.le
      rwa [Complex.mk_eq_add_mul_I] at this
    have h3 : ContinuousAt (fun p : ℝ × ℝ =>
        e * (A (p.2, (p.1 : ℂ) + e * Complex.I) * A' (0, Complex.I))) (0, t₀) :=
      continuousAt_const.mul (h2.mul continuousAt_const)
    have h4 := h3.eventually (lt_mem_nhds (a := (0 : ℝ)) (by simpa using h1))
    filter_upwards [h4] with p hp
    rwa [Complex.mk_eq_add_mul_I]
  have hbox : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, t₀), |p.1| ≤ ρ ∧ |p.2 - t₀| ≤ ρ := by
    filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), t₀) hρ0] with p hp
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, Real.dist_eq] at hp
    exact ⟨(le_max_left _ _).trans hp.le, (le_max_right _ _).trans hp.le⟩
  filter_upwards [hval ρ (abs_of_pos hρ0), hval (-ρ) (by rw [abs_neg, abs_of_pos hρ0]), hbox]
    with p hp1 hp2 ⟨hb1, hb2⟩
  have hco : ContinuousOn (fun y : ℝ => A (p.2, ⟨p.1, y⟩) * A' (0, Complex.I)) (Icc (-ρ) ρ) := by
    intro y hy
    refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ continuousAt_const)
    refine ContinuousAt.comp (f := fun y : ℝ => (p.2, (⟨p.1, y⟩ : ℂ))) (g := A)
      (hcont _ _ _ hb1 hb2 (abs_le.2 hy)) ?_
    have : (fun y : ℝ => (p.2, (⟨p.1, y⟩ : ℂ))) =
        fun y : ℝ => (p.2, (p.1 : ℂ) + (y : ℂ) * Complex.I) :=
      funext fun y => by rw [Complex.mk_eq_add_mul_I]
    rw [this]
    fun_prop
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc (by linarith : -ρ ≤ ρ) hco
    (⟨by nlinarith, by nlinarith⟩ : (0 : ℝ) ∈ Icc _ _)
  exact ⟨y, (abs_le.2 hy).trans hρr, (mul_eq_zero.1 hy0).resolve_right hI⟩

end Zeros

section Link

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- In a tube whose positive real direction points into a spanning surface the surface is near each
point of the link the part over the non-negative real parts of the zeros of a function that is
not stationary in the imaginary direction. -/
theorem exists_hasStrictFDerivAt_tube (hF : L.IsSpanningSurface F) (T : Knot.Tube L) (i : Fin n)
    (t₀ : ℝ) {v : EuclideanSpace ℝ (Fin 3)} {c : ℝ} (hc : 0 < c)
    (hv : v ∈ posTangentConeAt F (L i t₀)) (hnt : ∀ a : ℝ, v ≠ a • deriv (L i) t₀)
    (hd : fderiv ℝ (T.discCoordE i) (L i t₀) v = (c : ℂ)) :
    ∃ (A : ℝ × ℂ → ℝ) (A' : ℝ × ℂ →L[ℝ] ℝ), HasStrictFDerivAt A A' (t₀, 0) ∧
      A' (0, Complex.I) ≠ 0 ∧ A (t₀, 0) = 0 ∧ (∀ᶠ p in 𝓝 (t₀, 0), ContinuousAt A p) ∧
      ∀ᶠ p in 𝓝 (t₀, (0 : ℂ)), T i p ∈ F ↔ A p = 0 ∧ 0 ≤ p.2.re := by
  have hpC : L i t₀ ∈ L.carrier := mem_iUnion.2 ⟨i, t₀, rfl⟩
  obtain ⟨φ, hφ, hp, hFc, hCc⟩ := hF.2.2.2 _ hpC
  have hFiff : ∀ q ∈ φ.source, (q ∈ F ↔ φ q 0 = 0 ∧ 0 ≤ φ q 1) := fun q hq =>
    ⟨fun h => (hFc ▸ mem_image_of_mem φ (show q ∈ φ.source ∩ F from ⟨hq, h⟩) :
      φ q ∈ φ.target ∩ _).2, fun h => by
      obtain ⟨q', ⟨hq', hF'⟩, he⟩ : φ q ∈ φ '' (φ.source ∩ F) := hFc ▸ ⟨φ.map_source hq, h⟩
      rwa [← φ.injOn hq' hq he]⟩
  have hCiff : ∀ q ∈ φ.source, (q ∈ L.carrier ↔ φ q 0 = 0 ∧ φ q 1 = 0) := fun q hq =>
    ⟨fun h => (hCc ▸ mem_image_of_mem φ (show q ∈ φ.source ∩ L.carrier from ⟨hq, h⟩) :
      φ q ∈ φ.target ∩ _).2, fun h => by
      obtain ⟨q', ⟨hq', hF'⟩, he⟩ : φ q ∈ φ '' (φ.source ∩ L.carrier) :=
        hCc ▸ ⟨φ.map_source hq, h⟩
      rwa [← φ.injOn hq' hq he]⟩
  obtain ⟨hp0, hp1⟩ := (hCiff _ hp).1 hpC
  have hv0 : fderiv ℝ φ (L i t₀) v 0 = 0 :=
    ((Knot.mem_posTangentConeAt_iff_of_edgeChart hφ hFc hp (hF.apply_mem i t₀) hp1).1 hv).1
  have hv1 : 0 < fderiv ℝ φ (L i t₀) v 1 :=
    Knot.Link.IsSpanningSurface.fderiv_chart_apply_one_pos hφ hFc hCc hp hv hnt
  have hcore : T i (t₀, 0) = L i t₀ := T.core i t₀
  have hrange : L i t₀ ∈ range (T i) := ⟨_, hcore⟩
  have hdiff : DifferentiableAt ℝ (T.discCoordE i) (L i t₀) :=
    ((T.contDiffOn_discCoordE i).contDiffAt ((T.isOpen_range i).mem_nhds hrange)).differentiableAt
      (by simp)
  -- the sign of the second coordinate is that of the real part
  have hsign := Knot.GordonLitherland.eventually_sign_iff hφ (T.isOpen_range i)
    (w := fun q => (T.discCoordE i q).re)
    (Complex.reCLM.contDiff.comp_contDiffOn (T.contDiffOn_discCoordE i)) hp hrange hp0 hp1
    (fun q hq h0 h1 => by
      obtain ⟨j, s, hs⟩ := mem_iUnion.1 ((hCiff q hq.1).2 ⟨h0, h1⟩)
      obtain ⟨⟨t, w⟩, hw⟩ := hq.2
      have h2 := (T.injective (i := i) (j := j) (s := t) (t := s) (w := w) (w' := 0)
        (by rw [hw, T.core]; exact hs.symm)).2.1
      show (T.discCoordE i q).re = 0
      rw [← hw, T.discCoordE_apply, h2, Complex.zero_re]) hv0 hv1 (by
      have : fderiv ℝ (fun q => (T.discCoordE i q).re) (L i t₀) =
          Complex.reCLM.comp (fderiv ℝ (T.discCoordE i) (L i t₀)) :=
        (Complex.reCLM.hasFDerivAt.comp _ hdiff.hasFDerivAt).fderiv
      rw [this]
      simpa [hd] using hc)
  -- the function
  have hφs : ContDiffAt ℝ ∞ φ (L i t₀) := by
    have h := contMDiffOn_of_mem_maximalAtlas hφ
    rw [contMDiffOn_iff_contDiffOn] at h
    exact h.contDiffAt (φ.open_source.mem_nhds hp)
  have hTs := T.contDiff_apply i
  have hA : ContDiffAt ℝ ∞ (fun p => φ (T i p) 0) (t₀, (0 : ℂ)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.comp _
      (ContDiffAt.comp (t₀, (0 : ℂ)) (hcore.symm ▸ hφs) hTs.contDiffAt)
  have hA' : ∀ u, fderiv ℝ (fun p => φ (T i p) 0) (t₀, (0 : ℂ)) u =
      fderiv ℝ φ (L i t₀) (fderiv ℝ (T i) (t₀, 0) u) 0 := fun u => by
    have h1 : HasFDerivAt φ (fderiv ℝ φ (L i t₀)) (T i (t₀, 0)) := by
      rw [hcore]
      exact (hφs.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun p => φ (T i p) 0) ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp
        ((fderiv ℝ φ (L i t₀)).comp (fderiv ℝ (T i) (t₀, 0)))) (t₀, (0 : ℂ)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp (t₀, (0 : ℂ))
        (h1.comp (t₀, (0 : ℂ)) (hTs.differentiable (by simp) _).hasFDerivAt)
    rw [h2.fderiv]
    rfl
  have hcont : ∀ᶠ p in 𝓝 (t₀, (0 : ℂ)), T i p ∈ φ.source :=
    (T.continuous i).continuousAt.eventually (by
      rw [hcore]
      exact φ.open_source.mem_nhds hp)
  refine ⟨fun p => φ (T i p) 0, _, hA.hasStrictFDerivAt (by simp), fun h0 => ?_,
    (congrArg (fun q => φ q 0) hcore).trans hp0, ?_, ?_⟩
  · -- otherwise the differential of the first coordinate would vanish
    have hbij : Function.Surjective (fderiv ℝ (T i) (t₀, 0)) := by
      have := (T.mfderiv_self_bijective i (t₀, 0)).2
      rwa [mfderiv_eq_fderiv] at this
    have hcurve : fderiv ℝ (T i) (t₀, 0) (1, 0) = deriv (L i) t₀ := by
      have h1 : HasDerivAt (fun s : ℝ => T i (s, 0)) (fderiv ℝ (T i) (t₀, 0) (1, 0)) t₀ :=
        (hTs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t₀
          ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ (0 : ℂ)))
      have h2 : (fun s : ℝ => T i (s, 0)) = L i := funext fun s => T.core i s
      rw [h2] at h1
      exact h1.deriv.symm
    have ht : fderiv ℝ φ (L i t₀) (deriv (L i) t₀) 0 = 0 :=
      Knot.fderiv_chart_apply_eq_zero_of_mem_tangentConeAt hφ hp (F := F)
        (fun q hq => by rw [((hFiff q hq.1).1 hq.2).1, hp0]) (hF.deriv_mem_tangentConeAt i t₀)
    obtain ⟨u, hu⟩ := hbij v
    have hu2 : u.2 = (c : ℂ) := by
      rw [← T.fderiv_discCoordE_apply i (t₀, 0) u, hu, hcore, hd]
    have hre : fderiv ℝ φ (L i t₀) (fderiv ℝ (T i) (t₀, 0) (0, 1)) 0 = 0 := by
      have h1 : ((0 : ℝ), (1 : ℂ)) = c⁻¹ • u - (c⁻¹ * u.1) • ((1 : ℝ), (0 : ℂ)) := by
        refine Prod.ext (by simp) ?_
        simp [hu2, hc.ne']
      rw [h1, map_sub, map_smul, map_smul, hu, hcurve, map_sub, map_smul, map_smul]
      simp [hv0, ht]
    obtain ⟨y, hy⟩ := hbij (fderiv ℝ φ.symm (φ (L i t₀)) (EuclideanSpace.single 0 1))
    have h1 : fderiv ℝ φ (L i t₀) (fderiv ℝ (T i) (t₀, 0) y) 0 = 1 := by
      rw [hy, Knot.fderiv_chart_comp_symm hφ hp]
      simp
    have h2 : y = y.1 • ((1 : ℝ), (0 : ℂ)) + y.2.re • ((0 : ℝ), (1 : ℂ)) +
        y.2.im • ((0 : ℝ), Complex.I) :=
      Prod.ext (by simp) (Complex.ext (by simp) (by simp))
    rw [h2] at h1
    simp only [map_add, map_smul, hcurve] at h1
    rw [hA'] at h0
    simp [ht, hre, h0] at h1
  · filter_upwards [hcont] with p hp'
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousAt.comp
      ((φ.continuousAt hp').comp (T.continuous i).continuousAt)
  · have h1 : ∀ᶠ p in 𝓝 (t₀, (0 : ℂ)), φ (T i p) 0 = 0 →
        (0 ≤ (T.discCoordE i (T i p)).re ↔ 0 ≤ φ (T i p) 1) := by
      have h := (T.continuous i).tendsto (t₀, (0 : ℂ))
      rw [hcore] at h
      exact (h.eventually hsign).mono fun p hp h => (hp h).1
    filter_upwards [h1, hcont] with p hp1 hp2
    rw [hFiff _ hp2, ← T.discCoordE_apply' i p]
    exact and_congr_right fun h => (hp1 h).symm

/-- A component of a tube, read on `S¹ × ℂ`, is an open embedding. -/
private theorem isOpenEmbedding_apply_arg (T : Knot.Tube L) (i : Fin n) :
    IsOpenEmbedding fun p : Circle × ℂ => T i (Complex.arg (p.1 : ℂ), p.2) := by
  refine .of_continuous_injective_isOpenMap
    (by simpa using T.continuous_apply_int_mul_arg i 1) ?_ fun U hU => ?_
  · rintro ⟨z, w⟩ ⟨z', w'⟩ h
    obtain ⟨-, h2, m, hm⟩ := T.injective h
    refine Prod.ext ?_ h2
    show z = z'
    rw [← Circle.exp_arg z, ← Circle.exp_arg z']
    exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
  · convert T.isOpenMap i _ (hU.preimage (Circle.exp.continuous.prodMap continuous_id)) using 1
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨z, w⟩, hp, rfl⟩
      exact ⟨(Complex.arg (z : ℂ), w), by simpa [Circle.exp_arg] using hp, rfl⟩
    · rintro _ ⟨⟨t, w⟩, hp, rfl⟩
      exact ⟨(Circle.exp t, w), hp, T.apply_arg_exp i t w⟩

/-- **A spanning surface is a graph near the link.** In suitable tubes about the components it is
the graph of a continuous function over the non-negative real parts. -/
theorem exists_tube_graph (hF : L.IsSpanningSurface F) :
    ∃ (T : Knot.Tube L) (g : Fin n → C(Circle × ℝ, ℝ)), (∀ i z, g i (z, 0) = 0) ∧
      ∀ i, ∀ᶠ w : ℂ in 𝓝 0, ∀ z : Circle,
        T i (Complex.arg (z : ℂ), w) ∈ F ↔ 0 ≤ w.re ∧ w.im = g i (z, w.re) := by
  obtain ⟨v, hv, hin⟩ := hF.exists_inwardField
  obtain ⟨T, hT⟩ := Knot.GordonLitherland.exists_edgeTube hv (fun j t => (hin j t).2) one_pos
  have key : ∀ i, ∃ g : C(Circle × ℝ, ℝ), (∀ z, g (z, 0) = 0) ∧ ∀ᶠ w : ℂ in 𝓝 0, ∀ z : Circle,
      T i (Complex.arg (z : ℂ), w) ∈ F ↔ 0 ≤ w.re ∧ w.im = g (z, w.re) := by
    intro i
    obtain ⟨-, c, hc, hd⟩ := hT i
    refine exists_continuous_graph
      (S := (fun p : Circle × ℂ => T i (Complex.arg (p.1 : ℂ), p.2)) ⁻¹' F)
      (hF.1.isClosed.preimage (isOpenEmbedding_apply_arg T i).continuous) (fun z => ?_)
      (fun z₀ => ?_) fun z₀ r hr => ?_
    · show T i (Complex.arg (z : ℂ), 0) ∈ F
      rw [T.core]
      exact hF.apply_mem i _
    all_goals
      obtain ⟨t₀, rfl⟩ : ∃ t₀, Circle.exp t₀ = z₀ := ⟨_, Circle.exp_arg z₀⟩
      obtain ⟨A, A', hA, hI, h0, hcont, hmem⟩ :=
        exists_hasStrictFDerivAt_tube hF T i t₀ hc (hin i t₀).1 (hin i t₀).2 (hd t₀)
    · have hopen : IsOpenMap (Prod.map id Circle.exp : (ℂ × ℂ) × ℝ → (ℂ × ℂ) × Circle) :=
        IsOpenMap.id.prodMap isLocalHomeomorph_circleExp.isOpenMap
      refine hopen.nhds_le (0, t₀) (mem_map.2 ?_)
      have h1 : Tendsto (fun p : (ℂ × ℂ) × ℝ => (p.2, p.1.1)) (𝓝 (0, t₀)) (𝓝 (t₀, 0)) :=
        Continuous.tendsto' (by fun_prop) _ _ rfl
      have h2 : Tendsto (fun p : (ℂ × ℂ) × ℝ => (p.2, p.1.2)) (𝓝 (0, t₀)) (𝓝 (t₀, 0)) :=
        Continuous.tendsto' (by fun_prop) _ _ rfl
      filter_upwards [eventually_eq_of_apply_eq_zero hA hI, h1.eventually hmem, h2.eventually hmem]
        with ⟨⟨w, w'⟩, t⟩ hu hw hw' hre hS hS'
      simp only [Prod.map_apply, mem_preimage, T.apply_arg_exp, id] at hS hS'
      exact ⟨(hw.1 hS).2, hu hre (hw.1 hS).1 (hw'.1 hS').1⟩
    · have hopen : IsOpenMap (Prod.map id Circle.exp : ℝ × ℝ → ℝ × Circle) :=
        IsOpenMap.id.prodMap isLocalHomeomorph_circleExp.isOpenMap
      refine hopen.nhds_le (0, t₀) (mem_map.2 ?_)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hmem
      have hr' : 0 < min r (ε / 3) := by positivity
      filter_upwards [eventually_exists_apply_eq_zero hA hI h0 hcont hr',
        Metric.ball_mem_nhds ((0 : ℝ), t₀) (by positivity : 0 < ε / 3)] with ⟨s, t⟩ hx hb hs
      obtain ⟨y, hy, hyA⟩ := hx
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, Real.dist_eq, max_lt_iff] at hb
      refine ⟨y, hy.trans (min_le_left _ _), ?_⟩
      simp only [Prod.map_apply, mem_preimage, T.apply_arg_exp, id]
      refine (hball (y := (t, (⟨s, y⟩ : ℂ))) ?_).2 ⟨hyA, hs⟩
      rw [Prod.dist_eq, dist_zero_right, Real.dist_eq]
      refine max_lt (hb.2.trans (by linarith))
        ((Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_)
      have := hy.trans (min_le_right _ _)
      have := hb.1
      rw [Real.norm_eq_abs] at this
      show |s| + |y| < ε
      linarith
  choose g hg hgF using key
  exact ⟨T, g, hg, hgF⟩

/-- The image in the 3-sphere of a spanning surface of `ℝ³` has an adapted exterior whose tubes lie
in a given neighbourhood of the link. -/
theorem exists_isExteriorAdaptedTo_stereoInv (hF : L.IsSpanningSurface F)
    {U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : IsOpen U)
    (hLU : L.toSphere.carrier ⊆ U) :
    ∃ E, L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E ∧ Eᶜ ⊆ U := by
  obtain ⟨T, g, hg, hgF⟩ := exists_tube_graph hF
  let μ : Fin n → Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun i p =>
    Knot.stereoInv (T i (Complex.arg (p.1 : ℂ), p.2))
  have hμ : ∀ i, IsOpenEmbedding (μ i) := fun i =>
    Knot.isOpenEmbedding_stereoInv.comp (isOpenEmbedding_apply_arg T i)
  have hcore : ∀ i, μ i '' {p | p.2 = 0} = range (L.toSphere i) := fun i => by
    ext x
    constructor
    · rintro ⟨⟨z, w⟩, (rfl : w = 0), rfl⟩
      exact ⟨Complex.arg (z : ℂ), by simp [μ, T.core]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨(Circle.exp t, 0), rfl,
        congrArg Knot.stereoInv ((T.apply_arg_exp i t 0).trans (T.core i t))⟩
  have hadapt := SkeinStructure.StateSurface.eventually_isExteriorAdaptedTo_of_graph
    (L := L.toSphere) (F := Knot.stereoInv '' F) μ hμ hcore g hg fun i => by
      filter_upwards [hgF i] with w hw z
      rw [Knot.stereoInv_injective.mem_set_image]
      exact hw z
  -- the tubes about the graph shrink to the link
  have hsmall : ∀ i, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ (z : Circle) (w : ℂ),
      ‖w - (g i (z, max w.re 0) : ℝ) * Complex.I‖ < ρ → μ i (z, w) ∈ U := fun i => by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 <|
      (isCompact_univ (X := Circle)).eventually_forall_of_forall_eventually (x₀ := (0 : ℂ))
        (P := fun w z => μ i (z, w) ∈ U) fun z _ =>
        (hU.preimage ((hμ i).continuous.comp continuous_swap)).mem_nhds
          (hLU (mem_iUnion.2 ⟨i, (hcore i).subset ⟨(z, 0), rfl, rfl⟩⟩))
    obtain ⟨δ, hδ, hgδ⟩ := Metric.eventually_nhds_iff.1 <|
      (isCompact_univ (X := Circle)).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
        (P := fun s z => |g i (z, max s 0)| < ε / 2) fun z _ => by
        have : Continuous fun p : ℝ × Circle => |g i (p.2, max p.1 0)| := by fun_prop
        exact this.continuousAt.eventually (gt_mem_nhds (by simpa [hg] using half_pos hε))
    filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hε) hδ)] with ρ hρ z w hw
    have hre : |w.re| < δ := by
      have := (Complex.abs_re_le_norm (w - (g i (z, max w.re 0) : ℝ) * Complex.I)).trans_lt hw
      simp only [Complex.sub_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, sub_zero] at this
      exact this.trans (hρ.2.trans_le (min_le_right _ _))
    have h1 := hgδ (y := w.re) (by simpa using hre) z (mem_univ z)
    refine hball (y := w) ?_ z (mem_univ z)
    rw [dist_zero_right]
    calc ‖w‖ = ‖(w - (g i (z, max w.re 0) : ℝ) * Complex.I) +
          (g i (z, max w.re 0) : ℝ) * Complex.I‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - (g i (z, max w.re 0) : ℝ) * Complex.I‖ +
          ‖((g i (z, max w.re 0) : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := by
        refine add_lt_add (hw.trans (hρ.2.trans_le (min_le_left _ _))) ?_
        rwa [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
      _ = ε := add_halves ε
  obtain ⟨ρ, hρ, hρU⟩ := (hadapt.and (eventually_all.2 hsmall)).exists
  refine ⟨_, hρ, ?_⟩
  rw [compl_compl]
  refine iUnion_subset fun i => ?_
  rintro _ ⟨⟨z, w⟩, hw, rfl⟩
  exact hρU i z w hw

end Link

section Sphere

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- A spanning surface does not fill the sphere. -/
private theorem exists_notMem_of_isSpanningSurface (hF : L.IsSpanningSurface F) : ∃ q, q ∉ F := by
  by_contra! hall
  obtain ⟨p, -, hp⟩ := hF.2.1 Knot.spherePole (hall _)
  obtain ⟨φ, -, hpφ, hφ, -⟩ := hF.2.2.2 p hp
  have h0 : ∀ y ∈ φ.target, y 0 = 0 := fun y hy =>
    (hφ.subset ⟨φ.symm y, ⟨φ.map_target hy, hall _⟩, φ.right_inv hy⟩).2.1
  have ht : Tendsto (fun s : ℝ => φ p + s • EuclideanSpace.single 0 1) (𝓝 0) (𝓝 (φ p)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨s, hs, hs0⟩ := (((ht.eventually (φ.open_target.mem_nhds (φ.map_source hpφ))).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  have := h0 _ hs
  simp [h0 _ (φ.map_source hpφ)] at this
  exact hs0 this

/-- **Spanning surfaces have adapted exteriors.** Every neighbourhood of a link of the 3-sphere
contains the tubes of an exterior adapted to a given spanning surface. -/
theorem exists_isExteriorAdaptedTo (hF : L.IsSpanningSurface F)
    {U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : IsOpen U) (hLU : L.carrier ⊆ U) :
    ∃ E, L.IsExteriorAdaptedTo F E ∧ Eᶜ ⊆ U := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨q, hq⟩ := exists_notMem_of_isSpanningSurface hF
  obtain ⟨B, hB, -⟩ := Knot.Link.exists_isometry_pole_forall_isotopic
    (q : EuclideanSpace ℝ (Fin 4)) (by simp)
  set Φ := Manifold.sphereDiffeomorph (n := 3) B.symm with hΦ
  have hΦq : Φ q = Knot.spherePole := Subtype.ext ((B.symm_apply_eq).2 hB.symm)
  have hpole : Knot.spherePole ∉ Φ '' F := by
    rintro ⟨x, hx, hxp⟩
    exact hq (Φ.injective (hxp.trans hΦq.symm) ▸ hx)
  have hLF : L.carrier ⊆ F := fun x hx => (hF.2.2.2 x hx).mem hx
  -- the rotated link and surface come from `ℝ³`
  obtain ⟨k, hk, -⟩ := (L.rotate B.symm).exists_toSphere_eq fun i t h =>
    hpole ⟨L i t, hLF (mem_iUnion.2 ⟨i, t, rfl⟩), h⟩
  have hcar : k.toSphere.carrier = Φ '' L.carrier := hk ▸ L.carrier_rotate B.symm
  have hkc : Knot.stereoInv ⁻¹' (Φ '' L.carrier) = k.carrier := by
    rw [← hcar, Knot.Link.carrier_toSphere, preimage_image_eq _ Knot.stereoInv_injective]
  have hrange : Φ '' F ⊆ range Knot.stereoInv := by
    rw [Knot.range_stereoInv_eq_compl_pole]
    exact fun y hy hyp => hpole (hyp ▸ hy)
  have himg : Knot.stereoInv '' (Knot.stereoInv ⁻¹' (Φ '' F)) = Φ '' F :=
    image_preimage_eq_of_subset hrange
  have hspan : k.IsSpanningSurface (Knot.stereoInv ⁻¹' (Φ '' F)) := by
    refine ⟨?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [Knot.isOpenEmbedding_stereoInv.isInducing.isCompact_iff, himg]
      exact hF.1.image Φ.continuous
    · obtain ⟨u, hu, hux⟩ := hx
      obtain ⟨w, hw, hwL⟩ := hF.2.1 u hu
      have hsub : Φ '' connectedComponentIn F u ⊆ Φ '' F :=
        image_mono (connectedComponentIn_subset F u)
      have hpre := (isPreconnected_connectedComponentIn.image Φ
        Φ.continuous.continuousOn).preimage_of_isOpenMap Knot.stereoInv_injective
        Knot.isOpenEmbedding_stereoInv.isOpenMap (hsub.trans hrange)
      obtain ⟨y, hy⟩ := hrange (hsub (mem_image_of_mem Φ hw))
      refine ⟨y, hpre.subset_connectedComponentIn
        (show Knot.stereoInv x ∈ _ from hux ▸ mem_image_of_mem Φ (mem_connectedComponentIn hu))
        (preimage_mono hsub) (show Knot.stereoInv y ∈ _ from hy ▸ mem_image_of_mem Φ hw), ?_⟩
      rw [← hkc]
      exact (show Knot.stereoInv y ∈ _ from hy ▸ mem_image_of_mem Φ hwL)
    · obtain ⟨⟨u, hu, hux⟩, hxk⟩ := hx
      refine Knot.IsSurfaceAt.preimage_stereoInv (hux ▸ (hF.2.2.1 u ⟨hu, fun huL => hxk ?_⟩).image
        Φ (by simp))
      rw [← hkc]
      exact (show Knot.stereoInv x ∈ _ from hux ▸ mem_image_of_mem Φ huL)
    · rw [← hkc] at hx ⊢
      obtain ⟨u, hu, hux⟩ := hx
      exact Knot.IsSurfaceWithEdgeAt.preimage_stereoInv (hux ▸ (hF.2.2.2 u hu).image Φ (by simp))
  obtain ⟨E, hE, hEU⟩ := exists_isExteriorAdaptedTo_stereoInv hspan
    (Φ.toHomeomorph.isOpenMap _ hU) (hcar.subset.trans (image_mono hLU))
  rw [himg] at hE
  -- rotate back
  obtain ⟨ν, hν, hcore, hdis, hray, hEν⟩ := hE
  refine ⟨Φ ⁻¹' E, ⟨fun i => Φ.symm ∘ ν i, fun i => Φ.symm.toHomeomorph.isOpenEmbedding.comp (hν i),
    fun i => ?_, fun i j hij => ?_, fun i => ?_, ?_⟩, ?_⟩
  · rw [image_comp, hcore, ← range_comp]
    exact congrArg range (funext fun t => Φ.symm_apply_eq.2 (by rw [hk]; rfl))
  · show Disjoint (range (Φ.symm ∘ ν i)) (range (Φ.symm ∘ ν j))
    rw [range_comp, range_comp]
    exact (disjoint_image_iff Φ.symm.injective).2 (hdis hij)
  · obtain ⟨σ, hσ⟩ := hray i
    refine ⟨σ, fun z w hw => Iff.trans ?_ (hσ z w hw)⟩
    exact ⟨fun h => ⟨_, h, Φ.apply_symm_apply _⟩, fun ⟨x, hx, hxν⟩ =>
      (show Φ.symm (ν i (z, w)) ∈ F by rwa [← hxν, Φ.symm_apply_apply])⟩
  · rw [hEν, preimage_compl, preimage_iUnion]
    refine congrArg _ (iUnion_congr fun i => ?_)
    rw [image_comp]
    exact (Φ.toEquiv.symm.image_eq_preimage_symm _).symm
  · rw [← preimage_compl]
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hEU hx
    exact Φ.injective hyx ▸ hy

end Sphere

end FurtherTheory
