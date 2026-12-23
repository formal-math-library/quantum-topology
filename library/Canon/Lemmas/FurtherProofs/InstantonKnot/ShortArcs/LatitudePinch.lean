/-
The projective plane is pinched off from a sum along a small circle of latitude.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CirclePerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TermSize
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.Pinch
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.VertexMetric
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.InnerCharge

/-!
# Small circles of latitude

A cylinder and the projective plane are joined along a circle of latitude, which shrinks to a vertex
of the plane.  Then the plane is pinched off, also if the metrics are changed off the line opposite
to the vertex.

## Main result

* `FurtherProofs.InstantonKnot.LatitudeSum.exists_isPinched`
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter Manifold MeasureTheory Kirby
open Kirby.ProjectivePlane
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open Circuit

/-- The tubes about the circles of latitude. -/
theorem image_latitudeMap {t r : ℝ} (ht : t ∈ Ioo 0 1) (hr : r < 1 / 8) :
    latitudeMap t '' {v | ‖v.2‖ ≤ r} = latitudeTube t r := by
  ext x
  constructor
  · rintro ⟨⟨a, y⟩, hy, rfl⟩
    have h1 : ‖y‖ < 1 / 8 := lt_of_le_of_lt hy hr
    have h2 : ‖latitudeCoord t (latitudeMap t (a, y))‖ ≤ r := by
      rw [latitudeCoord_latitudeMap ht h1 a]
      exact hy
    exact ⟨latitudeMap_mem_source ht h1 a, h2⟩
  · rintro ⟨h1, h2 : ‖latitudeCoord t x‖ ≤ r⟩
    obtain ⟨a, ha⟩ := exists_latitudeMap_eq ht h1
    generalize latitudeCoord t x = y at h2 ha
    exact ⟨(a, y), h2, ha⟩

/-- The motion of the circles carries the complements of the tubes to each other. -/
theorem IsLatitudeMotion.notMem_latitudeTube
    {ψ : ℝ → ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane} {R t : ℝ} (h : IsLatitudeMotion ψ R)
    (ht : t ∈ Ioo 0 1) {p : ProjectivePlane} (hp : p ∉ latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ R}) :
    ψ t p ∉ latitudeTube t R := by
  rintro ⟨h1, h2 : ‖latitudeCoord t (ψ t p)‖ ≤ R⟩
  obtain ⟨a, ha⟩ := exists_latitudeMap_eq ht h1
  generalize latitudeCoord t (ψ t p) = y at h2 ha
  have h3 := h.apply_latitudeMap ht (v := (a, y)) h2
  exact hp ⟨(a, y), h2, (ψ t).injective (h3.trans ha)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {N : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}

namespace LatitudeSum

variable (D : LatitudeSum W) {j : Fin 3} {K : Set M}

/-- On the side of the plane a part of the term is the term of the parallel circles. -/
theorem exists_partialTerm_inner {r : ℝ} (hr : 0 < r) (s c : ℝ) {A : M → FormSpace}
    (hA : F.IsConnection A) : ∃ B, (D.side s).IsConnection B ∧ ∀ p ∈ D.sum.inner.source,
      D.partialTerm r s c A (D.sum.inner p) = c • D.sideTerm r s B p := by
  have h1 := D.isSplit hr s
  have h2 : D.sum.radius 0 < D.sum.radius 2 := D.sum.strictMono_radius (by decide)
  have h3 := D.radius_lt
  have h4 := D.sum.radius_pos
  obtain ⟨B, hB, hBA⟩ := h1.exists_inner (D.map_tube s) one_ne_zero h2 (by linarith) hA
  have h5 (p) (hp : p ∉ latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ D.sum.radius 2}) :
      (D.metric s).components A (D.sum.inner p) = B p := by
    refine (hBA p ?_).eq_of_nhds.symm
    rwa [FlatTube.core, D.map_tube]
  refine ⟨B, hB, fun p hp => ?_⟩
  rw [partialTerm, h1.term_inner hA hB h5 hp, (D.isSplit_fixedTerm s).term_inner hA hB h5 hp,
    sub_zero, zero_add]
  rfl

/-- Between the two sides there is no term. -/
theorem partialTerm_eq_zero {r : ℝ} (hr : 0 < r) (s c : ℝ) {A : M → FormSpace} {x : M}
    (hA : F.IsConnection A) (hx : x ∉ D.sum.cylinderPart) (hx' : x ∉ D.sum.inner.target) :
    D.partialTerm r s c A x = 0 := by
  have h (q) (hq : q ∉ tubeBox D.sum.tube (D.sum.size 2)) : D.sum.outer q ≠ x :=
    fun h => hx ⟨q, hq, h⟩
  rw [partialTerm, (D.isSplit hr s).term_eq_zero hA h hx',
    (D.isSplit_fixedTerm s).term_eq_zero hA h hx', sub_self, smul_zero, add_zero]

/-- Metrics which agree on a set have the same volume there. -/
private theorem restrict_volume_eq [BoundarylessManifold I M] [SigmaCompactSpace M]
    {G G' : T.Stretch} {s : Set M} (hs : MeasurableSet s) (h : ∀ x ∈ s, G.toFun x = G'.toFun x) :
    (T.stretch G).volume.restrict s = (T.stretch G').volume.restrict s := by
  rw [G.volume_stretch, G'.volume_stretch, restrict_withDensity hs, restrict_withDensity hs]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [h x hx]

/-- **The terms tend to zero** if the circle of latitude shrinks. -/
theorem exists_integral_partialTerm_le [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
    [MeasurableSpace ProjectivePlane] [BorelSpace ProjectivePlane] :
    ∃ C : ℝ, ∀ (s c r : ℝ) (G : T.Stretch) (A : M → FormSpace) (Z : Set M), 0 < r → c ∈ Icc 0 1 →
      MeasurableSet Z → Disjoint Z D.sum.cylinderPart →
      (∀ p ∈ latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ 4 * D.width}, p ∈ D.sum.inner.source →
        D.sum.inner p ∈ Z → G.toFun (D.sum.inner p) = (D.metric s).toFun (D.sum.inner p)) →
      F.IsConnection A → ∫ x in Z, ∑ m : Fin 3, ‖D.partialTerm r s c A x m.succ‖ ^ 2
        ∂(T.stretch G).volume ≤ latitudeScale s.sigmoid ^ 2 * C := by
  obtain ⟨C, hC⟩ := exists_tubePotential_le
  have hw : 0 < D.width := by
    linarith [D.radius_lt, D.sum.radius_pos, D.sum.strictMono_radius (by decide : (0 : Fin 3) < 2)]
  refine ⟨C ^ 2 * (Real.pi * (D.width ^ 3 *
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))),
    fun s c r G A Z hr hc hZ hZc hG hA => ?_⟩
  obtain ⟨B, hB, hBA⟩ := D.exists_partialTerm_inner hr s c hA
  set U := D.tube s
  have hU : U.map = latitudeMap (1 / 2) := D.map_tube s
  have hS : IsCompact (U.shell D.width) := U.isCompact_shell Real.pi_pos (by linarith) (by linarith)
  have hSs : U.shell D.width ⊆ D.sum.inner.source := by
    rw [D.sum.source_inner, FlatTube.shell, hU]
    rintro _ ⟨v, hv, rfl⟩ ⟨v', hv', h⟩
    have h1 := D.sum.strictMono_radius (by decide : (0 : Fin 3) < 2)
    have h2 := D.radius_lt
    have h3 := D.width_lt
    have h4 : ‖v'.2‖ ≤ D.sum.radius 0 := hv'
    have h5 := ((latitudeMap_eq_iff (by norm_num) (by linarith) (by linarith [hv.2])).1 h).1
    rw [h5] at h4
    linarith [hv.1]
  set S := U.shell D.width ∩ D.sum.inner ⁻¹' Z
  have hZS : D.sum.inner '' S = D.sum.inner '' U.shell D.width ∩ Z := image_inter_preimage _ _ _
  have hZm : MeasurableSet (D.sum.inner '' S) := hZS ▸
    (hS.image_of_continuousOn (D.sum.inner.continuousOn.mono hSs)).measurableSet.inter hZ
  have h1 {p : ProjectivePlane} (hp : p ∈ D.sum.inner.source) :
      D.partialTerm r s c A (D.sum.inner p) =
        c • latitudeScale s.sigmoid • U.circleTerm (D.side s) D.width r B p := hBA p hp
  have h2 (p : ProjectivePlane) :=
    U.norm_circleTerm_le (by linarith) (by linarith) hr hB (fun y => (hC _ hw y).2) p
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hZ (hZS ▸ inter_subset_right)]
  rotate_left
  · rintro x ⟨hx, hxZ⟩
    have h3 : D.partialTerm r s c A x = 0 := by
      by_cases hx' : x ∈ D.sum.inner.target
      · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ D.sum.inner.source, D.sum.inner p = x :=
          ⟨_, D.sum.inner.map_target hx', D.sum.inner.right_inv hx'⟩
        rw [h1 hp, U.circleTerm_of_notMem _ fun h => hxZ ⟨p, ⟨h, hx⟩, rfl⟩, smul_zero, smul_zero]
      · exact D.partialTerm_eq_zero hr s c hA (disjoint_left.1 hZc hx) hx'
    simp [h3]
  have h3 : (T.stretch G).volume.restrict (D.sum.inner '' S) =
      (T.stretch (D.metric s)).volume.restrict (D.sum.inner '' S) := by
    refine restrict_volume_eq hZm ?_
    rintro _ ⟨p, hp, rfl⟩
    refine hG p ?_ (hSs hp.1) hp.2
    rw [← hU]
    obtain ⟨v, hv, rfl⟩ := hp.1
    exact ⟨v, hv.2.trans (by linarith), rfl⟩
  rw [h3, (D.isSplit hr s).isIdentification_inner.toIsIdentification.setIntegral_image
    (inter_subset_left.trans hSs)]
  refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const
    ((measure_mono inter_subset_left).trans_lt hS.measure_lt_top)
    (C := latitudeScale s.sigmoid ^ 2 * C ^ 2) fun p hp => ?_).trans ?_)
  · have h4 := h2 p
    rw [indicator_of_mem hp.1] at h4
    have h5 :
        ‖D.partialTerm r s c A (D.sum.inner p)‖ ^ 2 ≤ latitudeScale s.sigmoid ^ 2 * C ^ 2 := by
      rw [h1 (hSs hp.1), norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hc.1 hc.2)).trans ?_
      gcongr
    rw [Real.norm_of_nonneg (by positivity)]
    refine le_trans ?_ h5
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · have h4 := U.measureReal_shell_le Real.pi_pos one_pos hw (by linarith) (by linarith)
    rw [one_pow, one_mul] at h4
    rw [mul_assoc]
    gcongr
    exact (measureReal_mono inter_subset_left hS.measure_lt_top.ne).trans h4

/-- The tube about the middle circle of latitude is closed. -/
theorem isClosed_image_latitudeMap :
    IsClosed (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ 4 * D.width}) := by
  have h := D.width_lt
  rw [image_latitudeMap (by norm_num) (by linarith)]
  exact isClosed_latitudeTube (by norm_num) (by linarith)

/-- The plane without this tube is a part of the sum. -/
theorem compl_image_latitudeMap_subset :
    (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ 4 * D.width})ᶜ ⊆ D.sum.inner.source := by
  have h1 := D.sum.radius_pos
  have h2 := D.sum.strictMono_radius (show (0 : Fin 3) < 2 by decide)
  have h3 := D.radius_lt
  rw [D.sum.source_inner, compl_subset_compl]
  exact image_mono fun v (hv : ‖v.2‖ ≤ _) => hv.trans (by linarith)

/-- The tube does not meet the lines opposite to the first two vertices. -/
theorem notMem_image_latitudeMap (hj : j ≠ 2) {p : ProjectivePlane} (hp : share j p = 0) :
    p ∉ latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ 4 * D.width} := by
  rintro ⟨v, hv, rfl⟩
  linarith [D.isLatitudeMotion.le_share hv hj]

/-- The part `O` of the plane in its place on the sum, for the parameter `s`. -/
def place (s : ℝ) {O : Set ProjectivePlane} (hO : IsOpen O) :
    OpenPartialHomeomorph ProjectivePlane M :=
  (D.motion s.sigmoid).toHomeomorph.toOpenPartialHomeomorph.symm.trans (D.sum.inner.restrOpen O hO)

/-- Off the tube the metric of the plane is that of Fubini and Study, up to a factor. -/
theorem exists_isIsometry_place {s : ℝ} {O : Set ProjectivePlane} (hO : IsOpen O)
    (hO' : Disjoint O (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ 4 * D.width})) {G : T.Stretch}
    (hG : ∀ p ∈ O, p ∈ D.sum.inner.source →
      G.toFun (D.sum.inner p) = (D.metric s).toFun (D.sum.inner p)) :
    ∃ (c : ℝ) (C : latitudeFrame.Stretch), (∀ x, C.toFun x = c • 1) ∧
      (latitudeFrame.stretch C).IsIsometry (T.stretch G) (D.place s hO) := by
  have hs : s.sigmoid ∈ Ioo 0 1 := ⟨s.sigmoid_pos, s.sigmoid_lt_one⟩
  obtain ⟨G₀, G₁, hG₀, hG₁, h⟩ := (D.isLatitude s).exists_isIsometry
  have hc : 0 < √(latitudeScale s.sigmoid) :=
    Real.sqrt_pos.2 (mul_pos (mul_pos four_pos hs.1) (sub_pos.2 hs.2))
  refine ⟨_, ⟨fun _ => √(latitudeScale s.sigmoid) • 1, fun _ => by simp [hc], fun k i j => by
    simpa [latitudeFrame.turn_mul_transpose] using contMDiffOn_const⟩, fun _ => rfl,
    (h.symm.trans ((D.isSplit one_pos s).isIdentification_inner.isIsometry.restrOpen hO)).congr
      fun x hx => ⟨?_, hG _ hx.2.2 hx.2.1⟩⟩
  have hp : (D.motion s.sigmoid).symm x ∈ O := hx.2.2
  have h1 := D.isLatitudeMotion.notMem_latitudeTube hs (disjoint_left.1 hO' hp)
  rw [(D.motion s.sigmoid).apply_symm_apply] at h1
  exact ((hG₁ x).trans (congrArg _ (hG₀.eq_one h1))).symm

/-- The bundle there is the odd bundle. -/
theorem exists_isCovered_place (s : ℝ) {O : Set ProjectivePlane} (hO : IsOpen O) :
    ∃ U : ProjectivePlane → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, U x (p * q) = U x p * U x q) ∧
      latitudeBundle.IsCovered F.toMetricBundle (D.place s hO) U := by
  obtain ⟨U, hU, h1, -⟩ := (D.isLatitude s).exists_isCovered
  have h2 := (D.isSplit one_pos s).isIdentification_inner
  have h3 := MetricBundle.IsCovered.symm h1 (D.motion s.sigmoid).symm.contMDiff.contMDiffOn
  refine ⟨_, fun x p q => ?_, MetricBundle.IsCovered.trans h3 (i := D.sum.inner.restrOpen O hO)
    (F₁ := F.toMetricBundle) (fun k l x hx => h2.isCovered k l x hx.1)
      (D.motion s.sigmoid).symm.contMDiff.contMDiffOn⟩
  simp [LinearIsometryEquiv.symm_apply_eq, hU]

/-- There is no term on the plane in its place. -/
theorem partialTerm_place_eq_zero {r : ℝ} (hr : 0 < r) (s c : ℝ) {O : Set ProjectivePlane}
    (hO : IsOpen O) (hO' : Disjoint O (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ 4 * D.width}))
    {A : M → FormSpace} (hA : F.IsConnection A) {x : M} (hx : x ∈ (D.place s hO).target) :
    D.partialTerm r s c A x = 0 := by
  obtain ⟨B, -, h⟩ := D.exists_partialTerm_inner hr s c hA
  have h1 := h _ (D.sum.inner.map_target hx.1.1)
  rw [D.sum.inner.right_inv hx.1.1] at h1
  rw [h1, sideTerm, FlatTube.circleTerm_of_notMem, smul_zero, smul_zero]
  rintro ⟨v, hv, h2⟩
  rw [D.map_tube] at h2
  have h3 := norm_nonneg v.2
  exact disjoint_left.1 hO' hx.1.2 ⟨v, hv.2.trans (by linarith [hv.1, hv.2]), h2⟩

/-- The plane in its place lies off the side of the cylinder. -/
theorem disjoint_place {s : ℝ} {O : Set ProjectivePlane} (hO : IsOpen O) :
    Disjoint (D.place s hO).target D.sum.cylinderPart := by
  rw [disjoint_left]
  rintro _ hx ⟨q, hq, rfl⟩
  exact D.sum.outer_notMem hq hx.1.1

/-- A neighbourhood in the plane of the line opposite to a vertex which is off a given set. -/
theorem exists_isOpen_inner_notMem [T2Space M] (hj : j ≠ 2) (hK : IsCompact K)
    (hKj : Disjoint K (D.line j)) : ∃ O : Set ProjectivePlane, IsOpen O ∧
      Disjoint O (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ 4 * D.width}) ∧ (∀ p ∉ O, share j p ≠ 0) ∧
        ∀ p ∈ O, D.sum.inner p ∉ K := by
  obtain ⟨C, hC, -, hCj, hCK⟩ := D.exists_isCompact_inner hK hKj
  refine ⟨_, (D.isClosed_image_latitudeMap.union hC.isClosed).isOpen_compl,
    disjoint_left.2 fun p hp hp' => hp (.inl hp'), fun p hp => (not_not.1 hp).elim
      (fun hp h => D.notMem_image_latitudeMap hj h hp) (hCj p),
    fun p hp h => hp (.inr (hCK p (fun h1 => ?_) h))⟩
  obtain ⟨v, hv : ‖v.2‖ ≤ _, h2⟩ := h1
  rw [D.map_tube] at h2
  exact hp (.inl ⟨v, hv.trans (by linarith [norm_nonneg v.2]), h2⟩)

section Shrink

variable {V O : Set ProjectivePlane}

/-- Compact sets off the line opposite to a vertex come close to the vertex. -/
private theorem eventually_symm_notMem (hj : j ≠ 2) {C : Set ProjectivePlane} (hC : IsCompact C)
    (hCj : ∀ p ∈ C, share j p ≠ 0) (hV : V ∈ 𝓝 (chartInv j 0)) :
    ∀ᶠ s in comap Real.sigmoid (𝓝 ((j : ℕ) : ℝ)), ∀ p ∉ V, (D.motion s.sigmoid).symm p ∉ C := by
  have h : Tendsto Real.sigmoid (comap Real.sigmoid (𝓝 ((j : ℕ) : ℝ)))
      (𝓝[Ioo 0 1] ((j : ℕ) : ℝ)) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_comap, .of_forall fun s => ⟨s.sigmoid_pos, s.sigmoid_lt_one⟩⟩
  filter_upwards [h.eventually (D.isLatitudeMotion.eventually_image_subset hj hC hCj hV)]
    with s hs p hp hpC
  exact hp (by simpa using hs (mem_image_of_mem _ hpC))

variable (hO : IsOpen O)
  (hO' : Disjoint O (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ 4 * D.width}))
  (hOj : ∀ p ∉ O, share j p ≠ 0)
include hO' hOj

/-- **The plane without a neighbourhood of the vertex** has its place on the sum. -/
theorem eventually_compl_subset_place (hj : j ≠ 2) (hV : V ∈ 𝓝 (chartInv j 0)) :
    ∀ᶠ s in comap Real.sigmoid (𝓝 ((j : ℕ) : ℝ)), Vᶜ ⊆ (D.place s hO).source := by
  filter_upwards [D.eventually_symm_notMem hj hO.isClosed_compl.isCompact hOj hV] with s hs p hp
  have h := not_not.1 (hs p hp)
  exact ⟨mem_univ p, D.compl_image_latitudeMap_subset (disjoint_left.1 hO' h), h⟩

/-- **The other side** of the neck.  There the metrics are those of the sum or not too bad. -/
theorem isUnpinched_place [T2Space M] (hj : j ≠ 2) {ι : Type*} {l : Filter ι} {s : ι → ℝ}
    {G : ι → T.Stretch} (hs : Tendsto s l (comap Real.sigmoid (𝓝 ((j : ℕ) : ℝ)))) {L : Set M}
    (hL : IsCompact L) (hLj : Disjoint L (D.line j)) {b : ℝ}
    (hb : ∀ i, ∀ x ∈ L, (G i).toFun x = (D.metric (s i)).toFun x ∨ (G i).distortion x ≤ b) :
    IsUnpinched l G (chartInv j 0) (fun i => D.place (s i) hO) L := by
  refine ⟨fun {V} hV => ?_, ?_⟩
  · obtain ⟨C, hC, -, hCj, hCL⟩ := D.exists_isCompact_inner hL hLj
    filter_upwards [hs.eventually (D.eventually_symm_notMem hj hC hCj hV),
      hs.eventually (D.eventually_compl_subset_place hO hO' hOj hj hV)] with i hi hi'
    rw [disjoint_right]
    rintro _ ⟨p, hp, rfl⟩ hpL
    refine hi p hp (hCL _ (fun h => disjoint_left.1 hO' (hi' hp).2.2 ?_) hpL)
    obtain ⟨v, hv : ‖v.2‖ ≤ _, h3⟩ := h
    rw [D.map_tube] at h3
    exact ⟨v, hv.trans (by linarith [norm_nonneg v.2]), h3⟩
  · obtain ⟨b', hb'⟩ := D.exists_condition_metric_le hj hL hLj
    refine ⟨max b (24 * b' ^ 2), ?_⟩
    filter_upwards [hs.eventually hb'] with i hi x hx
    rcases hb i x hx with h | h
    · refine ((G i).distortion_le_condition x).trans (le_trans ?_ (le_max_right _ _))
      rw [h]
      gcongr
      exacts [condition_nonneg _, hi x hx]
    · exact h.trans (le_max_left _ _)

end Shrink

/-- **The plane is pinched off** if the circle of latitude shrinks to a vertex and the metrics are
changed off the opposite line only. -/
theorem exists_isPinched [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
    [MeasurableSpace ProjectivePlane] [BorelSpace ProjectivePlane] (hj : j ≠ 2) (hK : IsCompact K)
    (hKD : K ⊆ D.affinePart j) {ι : Type*} {l : Filter ι} {s r c : ι → ℝ} {G : ι → T.Stretch}
    (hs : Tendsto s l (comap Real.sigmoid (𝓝 ((j : ℕ) : ℝ)))) (hr : ∀ i, 0 < r i)
    (hc : ∀ i, c i ∈ Icc 0 1) (hG : ∀ i, ∀ x ∉ K, (G i).toFun x = (D.metric (s i)).toFun x) {b : ℝ}
    (hb : ∀ i, ∀ x ∈ K, (G i).distortion x ≤ b) :
    ∃ e : ι → OpenPartialHomeomorph ProjectivePlane M,
      D.sum.IsPinched l G F latitudeBundle (fun i => D.partialTerm (r i) (s i) (c i))
        (chartInv j 0) e ∧
      ∀ L, IsCompact L → Disjoint L (D.line j) → IsUnpinched l G (chartInv j 0) e L := by
  have hKt {p : ProjectivePlane} (hp : p ∈ D.sum.inner.source) (hpK : D.sum.inner p ∈ K) :
      p ∉ latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ 4 * D.width} ∧ share j p ≠ 0 := by
    obtain ⟨q, hq, h⟩ := hKD hpK
    exact D.sum.inner.injOn (D.compl_image_latitudeMap_subset hq.1) hp h ▸ hq
  obtain ⟨O, hO, hO', hOj, hOK⟩ := D.exists_isOpen_inner_notMem hj hK (disjoint_left.2 (by
    rintro _ hx ⟨p, ⟨hp, h⟩, rfl⟩
    exact (hKt hp hx).2 h))
  refine ⟨fun i => D.place (s i) hO,
    ⟨fun i => D.exists_isIsometry_place hO hO' fun p hp _ => hG i _ (hOK p hp),
      fun i => D.exists_isCovered_place (s i) hO,
      fun hV => hs.eventually (D.eventually_compl_subset_place hO hO' hOj hj hV),
      fun i => D.disjoint_place hO,
      fun hA hx => D.partialTerm_place_eq_zero (hr _) _ _ hO hO' hA hx, ?_⟩, fun L hL hLj =>
      D.isUnpinched_place hO hO' hOj hj hs hL hLj (b := b) fun i x _ => ?_⟩
  · obtain ⟨C, hC⟩ := D.exists_integral_partialTerm_le
    refine ⟨fun i => latitudeScale (s i).sigmoid ^ 2 * C, ?_, fun i A hA =>
      hC _ _ _ _ _ _ (hr i) (hc i) D.sum.isOpen_cylinderPart.measurableSet.compl
        disjoint_compl_left (fun p hp hp' _ => hG i _ fun hpK => (hKt hp' hpK).1 hp) hA⟩
    simpa using (((tendsto_latitudeScale hj).comp (tendsto_comap.comp hs)).pow 2).mul_const C
  · by_cases hxK : x ∈ K
    exacts [.inr (hb i x hxK), .inl (hG i x hxK)]

end LatitudeSum

end FurtherProofs.InstantonKnot
