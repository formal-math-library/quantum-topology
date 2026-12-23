/-
Smooth sections with compact support over the cylinder of the three-sphere, over an orbifold.
-/
import Canon.InstantonFloer.Orientation.TrajectorySign
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SliceHessian
import Canon.Lemmas.FurtherProofs.SingularForms.Paths
import Canon.Lemmas.FurtherProofs.SingularForms.Volume

/-!
# Sections with compact support over the cylinder

The three-sphere with a metric which has cone angle `π` along a link is an orbifold.  The smooth
sections with compact support over the cylinder over the complement of the link and the arc are
those over the cylinder over the orbifold which vanish near the link and the arc.  The complex
structure of a smooth vector field carries them to such sections.

## Main results

* `FurtherProofs.Orbifold.IsSphere.exists_isSmooth_readPair`,
  `FurtherProofs.Orbifold.IsSphere.exists_mem_testSections`: the sections over the orbifold.
* `FurtherProofs.Orbifold.IsSphere.complexStructure_mem_testSections`: the complex structure.
-/

open scoped Manifold ContDiff Quaternion Topology
open SingularInstanton Set Filter Manifold
open FurtherProofs.InstantonKnot (imaginary pairsIn readPair readForm valuesIn)

noncomputable section

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G : Gram} {A₀ : Form} {R : Gram} {r : X → ℍ[ℝ]}

/-- Functions with compact support over an open part of the sphere are smooth if they are so over
this part. -/
private theorem contDiffOn_ne_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : ℝ → ℍ[ℝ] → W} (hV : IsOpen {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ V})
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => g p.1 (‖p.2‖⁻¹ • p.2)) {p | ‖p.2‖⁻¹ • p.2 ∈ V})
    {K : Set (ℝ × ℍ[ℝ])} (hK : IsClosed K) (hKV : ∀ p ∈ K, p.2 ∈ V)
    (h0 : ∀ t x, (t, x) ∉ K → g t x = 0) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => g p.1 (‖p.2‖⁻¹ • p.2)) {p | p.2 ≠ 0} := fun p hp => by
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hpV : ‖p.2‖⁻¹ • p.2 ∈ V
  · exact (hg p hpV).contDiffAt ((hV.preimage continuous_snd).mem_nhds hpV)
  · have h1 : ContinuousAt (fun q : ℝ × ℍ[ℝ] => (q.1, ‖q.2‖⁻¹ • q.2)) p :=
      continuousAt_fst.prodMk ((continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.2 hp)).smul
        continuousAt_snd)
    refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [h1.preimage_mem_nhds (hK.isOpen_compl.mem_nhds fun h2 => hpV (hKV _ h2))]
      with q hq using h0 _ _ hq

/-- Paths of pairs which are smooth over the complement, with compact support in it. -/
theorem mem_testSections (h : IsSphere V G A₀ R F r) {φ : PairPath}
    (h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (φ p.1).1 (‖p.2‖⁻¹ • p.2)) {p | ‖p.2‖⁻¹ • p.2 ∈ V})
    (h2 : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (φ p.1).2 a (‖p.2‖⁻¹ • p.2))
      {p | ‖p.2‖⁻¹ • p.2 ∈ V}) (h3 : ∀ t x, ((φ t).1 x).re = 0 ∧ ∀ a, ((φ t).2 a x).re = 0)
    {K : Set (ℝ × ℍ[ℝ])} (hK : IsCompact K) (hKV : ∀ p ∈ K, p.2 ∈ V)
    (h0 : ∀ t x, (t, x) ∉ K → (φ t).1 x = 0 ∧ ∀ a, (φ t).2 a x = 0) :
    φ ∈ (cylinderData V G).testSections :=
  ⟨contDiffOn_ne_zero (g := fun t => (φ t).1) h.isReading.isOpen h1 hK.isClosed hKV
      fun t x hx => (h0 t x hx).1,
    fun a => contDiffOn_ne_zero (g := fun t => (φ t).2 a) h.isReading.isOpen (h2 a) hK.isClosed hKV
      fun t x hx => (h0 t x hx).2 a, h3, K, hK, hKV, h0⟩

/-- The points over the complement are not zero. -/
theorem subset_ne_zero (h : IsSphere V G A₀ R F r) :
    {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ V} ⊆ {p | p.2 ≠ 0} := fun p hp hp0 => by
  obtain ⟨x, hx⟩ := h.subset_range hp
  have h1 := h.norm_eq_one x
  rw [hx, hp0, smul_zero, norm_zero] at h1
  exact zero_ne_one h1

/-- Sections with compact support are smooth over the complement. -/
theorem contDiffOn_of_mem_testSections (h : IsSphere V G A₀ R F r) {φ : PairPath}
    (hφ : φ ∈ (cylinderData V G).testSections) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (φ p.1).1 (‖p.2‖⁻¹ • p.2)) {p | ‖p.2‖⁻¹ • p.2 ∈ V} ∧
      ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (φ p.1).2 a (‖p.2‖⁻¹ • p.2))
        {p | ‖p.2‖⁻¹ • p.2 ∈ V} :=
  ⟨hφ.1.mono h.subset_ne_zero, fun a => (hφ.2.1 a).mono h.subset_ne_zero⟩

/-- **The complex structure** of a smooth vector field carries sections with compact support to such
sections. -/
theorem complexStructure_mem_testSections (h : IsSphere V G A₀ R F r) {w : Fin 3 → ℍ[ℝ] → ℝ}
    (hw : ∀ a, SmoothOn (w a) V) {φ : PairPath} (hφ : φ ∈ (cylinderData V G).testSections) :
    (fun t => complexStructure G w (φ t)) ∈ (cylinderData V G).testSections := by
  obtain ⟨h5, h6⟩ := h.contDiffOn_of_mem_testSections hφ
  obtain ⟨-, -, h3, K, hK, hKV, h0⟩ := hφ
  have h4 {f : ℍ[ℝ] → ℝ} (hf : SmoothOn f V) : ContDiffOn ℝ ∞
      (fun p : ℝ × ℍ[ℝ] => f (‖p.2‖⁻¹ • p.2)) {p | ‖p.2‖⁻¹ • p.2 ∈ V} :=
    hf.comp contDiffOn_snd fun _ hp => hp
  have h7 (a) : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => ∑ d, G (‖p.2‖⁻¹ • p.2) a d *
      w d (‖p.2‖⁻¹ • p.2)) {p | ‖p.2‖⁻¹ • p.2 ∈ V} :=
    ContDiffOn.sum fun d _ => (h4 (h.isReading.smoothOn_gram a d)).mul (h4 (hw d))
  have h8 := (smoothOn_sqrt_det h.isReading.smoothOn_gram fun x hx => Real.sqrt_pos.1
    (h.isReading.sqrt_det hx ▸ inv_pos.2 (h.isReading.det_pos hx))).2.1
  refine h.mem_testSections (ContDiffOn.sum fun a _ => (h4 (hw a)).smul (h6 a)).neg (fun a =>
    ((h7 a).smul h5).add ((h4 h8).smul (ContDiffOn.sum fun d _ =>
      (h4 (h.isReading.smoothOn_gram a d)).smul (((h7 (d + 1)).smul (h6 (d + 2))).sub
        ((h7 (d + 2)).smul (h6 (d + 1)))))))
    (fun t x => ⟨imaginary.neg_mem (imaginary.sum_mem fun a _ => imaginary.smul_mem _
      ((h3 t x).2 a)), fun a => imaginary.add_mem (imaginary.smul_mem _ (h3 t x).1)
        (imaginary.smul_mem _ (imaginary.sum_mem fun d _ => imaginary.smul_mem _
          (imaginary.sub_mem (imaginary.smul_mem _ ((h3 t x).2 _))
            (imaginary.smul_mem _ ((h3 t x).2 _)))))⟩) hK hKV fun t x hx => ?_
  have h9 := h0 t x hx
  simp [complexStructure, starTwo, h9.1, h9.2]

/-- Smooth paths of pairs which vanish near the link and the arc are smooth sections. -/
private theorem isSmooth_readPair (h : IsSphere V G A₀ R F r) {φ : PairPath}
    (h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (φ p.1).1 (‖p.2‖⁻¹ • p.2)) {p | ‖p.2‖⁻¹ • p.2 ∈ V})
    (h2 : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (φ p.1).2 a (‖p.2‖⁻¹ • p.2))
      {p | ‖p.2‖⁻¹ • p.2 ∈ V}) {K : Set (ℝ × ℍ[ℝ])} (hK : IsClosed K) (hKV : ∀ p ∈ K, p.2 ∈ V)
    (h0 : ∀ t x, (t, r x) ∉ K → readPair R r (φ t) x = 0) :
    (F.prod F.forms).cylinder.IsSmooth fun p : ℝ × X => readPair R r (φ p.1) p.2 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine InstantonKnot.MetricBundle.isSmooth_iff.2 fun p => ?_
  by_cases hp : r (proj p.2) ∈ V
  · exact InstantonKnot.IsReading.isSmoothAt_readPair_path h1 h2 h.isReading p.1 hp
  · have h3 : Continuous fun p : ℝ × Cover I X => (p.1, r (proj p.2)) :=
      continuous_fst.prodMk (h.continuous.comp (continuous_proj.comp continuous_snd))
    refine InstantonKnot.MetricBundle.IsSmoothAt.congr_of_eventuallyEq
      (InstantonKnot.MetricBundle.isSmooth_zero.isSmoothAt p) ?_
    filter_upwards [(hK.preimage h3).isOpen_compl.mem_nhds fun h4 => hp (hKV _ h4)] with q hq
    exact h0 _ _ hq

/-- **Sections with compact support** over the complement as sections over the cylinder. -/
theorem exists_isSmooth_readPair [CompactSpace X] (h : IsSphere V G A₀ R F r) {φ : PairPath}
    (hφ : φ ∈ (cylinderData V G).testSections) :
    ∃ u : ℝ × X → pairsIn imaginary (valuesIn 3 imaginary), F.imaginaryPairs.cylinder.IsSmooth u ∧
      HasCompactSupport u ∧ ∀ p, (u p).1 = readPair R r (φ p.1) p.2 := by
  have : T2Space X := .of_injective_continuous h.injective h.continuous
  obtain ⟨h1, h2⟩ := h.contDiffOn_of_mem_testSections hφ
  obtain ⟨-, -, h3, K, hK, hKV, h0⟩ := hφ
  have h4 (t : ℝ) (x : X) (hp : (t, r x) ∉ K) : readPair R r (φ t) x = 0 := by
    have h5 := h0 t (r x) hp
    exact WithLp.ofLp_injective 2 (Prod.ext h5.1 (PiLp.ext fun i => by
      simp [readPair, readForm, h5.2]))
  let u : ℝ × X → pairsIn imaginary (valuesIn 3 imaginary) := fun p =>
    ⟨readPair R r (φ p.1) p.2, (h3 p.1 _).1, fun i => imaginary.sum_mem fun a _ =>
      imaginary.smul_mem _ ((h3 p.1 _).2 a)⟩
  have h5 := (MetricBundle.isParallel_projection (F.isInvariant_imaginary.prod
    F.isInvariant_imaginary.forms)).cylinder.isSmooth
      (h.isSmooth_readPair h1 h2 hK.isClosed hKV h4)
  have h6 : (fun p => (pairsIn imaginary (valuesIn 3 imaginary)).orthogonalProjectionOnto
      (u p).1) = u := funext fun p => Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (u p)
  exact ⟨u, h6 ▸ h5, .intro ((hK.image continuous_fst).prod isCompact_univ) fun p hp =>
    Subtype.ext (h4 _ _ fun h5 => hp ⟨⟨_, h5, rfl⟩, mem_univ _⟩), fun p => rfl⟩

/-- Sections over the cylinder with compact support away from the link and the arc. -/
theorem exists_mem_testSections [I.Boundaryless] (h : IsSphere V G A₀ R F r)
    {u : ℝ × X → pairsIn imaginary (valuesIn 3 imaginary)}
    (hu : F.imaginaryPairs.cylinder.IsSmooth u) (hc : HasCompactSupport u)
    (hV : ∀ p ∈ tsupport u, r p.2 ∈ V) :
    ∃ φ ∈ (cylinderData V G).testSections, ∀ p : ℝ × X, readPair R r (φ p.1) p.2 = (u p).1 := by
  have hi := F.isInvariant_imaginary.prod F.isInvariant_imaginary.forms
  have h1 : (F.toMetricBundle.prod F.forms).cylinder.IsSmooth fun p : ℝ × X => (u (p.1, p.2)).1 :=
    (MetricBundle.isParallel_subtype hi).cylinder.isSmooth hu
  obtain ⟨h2, h3⟩ := h.contDiffOn_ofSection (v := fun t x => (u (t, x)).1) h1
  have hr : Continuous fun p : ℝ × X => (p.1, r p.2) :=
    continuous_fst.prodMk (h.continuous.comp continuous_snd)
  have h4 (t : ℝ) (x : ℍ[ℝ]) (hx : x ∉ V) : (ofSection V R r fun x => (u (t, x)).1).1 x = 0 ∧
      ∀ a, (ofSection V R r fun x => (u (t, x)).1).2 a x = 0 :=
    ⟨indicator_of_notMem hx _, fun a => indicator_of_notMem hx _⟩
  have h5 (t : ℝ) (y : X) (hy : r y ∈ V) :
      (ofSection V R r fun x => (u (t, x)).1).1 (r y) = (u (t, y)).1.fst ∧
        ∀ a, (ofSection V R r fun x => (u (t, x)).1).2 a (r y) =
          ∑ j, (R (r y))⁻¹ a j • (u (t, y)).1.snd j :=
    ⟨h.ofSection_fst hy, fun a => h.ofForm_apply a hy⟩
  refine ⟨fun t => ofSection V R r fun x => (u (t, x)).1, h.mem_testSections h2 h3 (fun t x => ?_)
    (hc.isCompact.image hr) ?_ fun t x hx => ?_, fun p => ?_⟩
  · by_cases hx : x ∈ V
    · obtain ⟨y, rfl⟩ := h.subset_range hx
      rw [(h5 t y hx).1]
      refine ⟨(u (t, y)).2.1, fun a => ?_⟩
      rw [(h5 t y hx).2]
      exact imaginary.sum_mem fun j _ => imaginary.smul_mem _ ((u (t, y)).2.2 j)
    · simp only [h4 t x hx]
      exact ⟨rfl, fun _ => rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hV p hp
  · by_cases hxV : x ∈ V
    · obtain ⟨y, rfl⟩ := h.subset_range hxV
      have h6 : u (t, y) = 0 := image_eq_zero_of_notMem_tsupport fun h7 => hx ⟨_, h7, rfl⟩
      simp [h5 t y hxV, h6]
    · exact h4 t x hxV
  · by_cases hx : r p.2 ∈ V
    · exact h.readPair_ofSection _ hx
    · have h6 : u p = 0 := image_eq_zero_of_notMem_tsupport fun h7 => hx (hV p h7)
      have h7 := h4 p.1 (r p.2) hx
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun i => ?_))
      · simp [readPair, h7, h6]
      · simp [readPair, readForm, h7, h6]

end FurtherProofs.Orbifold.IsSphere
