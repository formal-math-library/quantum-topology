/-
Walls which cross each other.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PrescribedPieces
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Blended
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Carry
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Crossing

/-!
# Walls which cross each other

Let a bundle over a four-orbifold be given, up to isometries of the fibres, by cylinders near
finitely many hypersurfaces, which may meet each other where the bundle is the cylinder already, for
another metric.  Then the bundle can be changed such that all of them are walls.

## Main result

* `FurtherProofs.Orbifold.exists_walls_of_crossing`.
-/

open scoped Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [T2Space M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}

/-- The metric `A` near the closed part `C` of a hypersurface is carried to other frames. -/
private theorem exists_stretch_near {N : SliceDatum J} {δ a : ℝ} (ha : a < δ)
    {c : OpenPartialHomeomorph (ℝ × N.Slice) M} (hc : c.source = Ioo (-δ) δ ×ˢ univ)
    {C W : Set N.Slice} (hC : IsClosed C) (hW : IsOpen W) (hCW : C ⊆ W) {A : T.Stretch}
    (hs : ∀ p ∈ c.source, p.2 ∈ W → IsStraight (A.toFun (c p))) {T₁ : MetricFrame I M 4} {D : Set M}
    {hD : IsOpen D} (h : T.IsIdentification T₁ (.ofSet D hD)) (hcD : c.target ⊆ D) :
    ∃ (W' : Set N.Slice) (A' : T₁.Stretch), IsOpen W' ∧ C ⊆ W' ∧ W' ⊆ W ∧
      ∀ p : ℝ × N.Slice, |p.1| ≤ a → p.2 ∈ W' → A'.toFun (c p) = A.toFun (c p) := by
  obtain ⟨W', hW', hCW', hWW'⟩ := normal_exists_closure_subset hC hW hCW
  have hI : Icc (-a) a ×ˢ closure W' ⊆ c.source := fun p hp => by
    rw [hc]
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
  have hK : IsCompact (c '' (Icc (-a) a ×ˢ closure W')) :=
    (isCompact_Icc.prod isClosed_closure.isCompact).image_of_continuousOn (c.continuousOn.mono hI)
  set i := c.restrOpen (univ ×ˢ W) (isOpen_univ.prod hW)
  obtain ⟨φ, hφ, h0, h1, h01⟩ := exists_isSmoothFunction_zero_one_nhds I
    i.open_target.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 (by
      rintro _ ⟨p, hp, rfl⟩
      exact i.map_source (x := p) ⟨hI hp, mem_univ _, hWW' hp.2⟩))
  have hφs : tsupport φ ⊆ i.target := fun y hy => by_contra fun h' =>
    notMem_tsupport_iff_eventuallyEq.2 (eventually_nhdsSet_iff_forall.1 h0 y h') hy
  have hφ0 {x : M} (hx : x ∉ tsupport φ) : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
  obtain ⟨G, hG⟩ := MetricFrame.Stretch.exists_blended (G := A) hφ fun x => by
    by_cases hx : x ∈ tsupport φ
    · have h2 := i.map_target (hφs hx)
      have h3 := hs _ h2.1 h2.2.2 _ (h01 x)
      rwa [show c (i.symm x) = x from i.right_inv (hφs hx)] at h3
    · simp [hφ0 hx]
  obtain ⟨A', hA', -⟩ := h.exists_stretch G (isClosed_tsupport φ)
    (hφs.trans (Subset.trans inter_subset_left hcD)) fun x _ hx => by
      rw [hG, show φ x = 0 from hφ0 hx, sub_zero, one_smul, zero_smul, add_zero]
  refine ⟨W', A', hW', hCW', subset_closure.trans hWW', fun p hp hpW => ?_⟩
  have hpK : p ∈ Icc (-a) a ×ˢ closure W' := ⟨abs_le.1 hp, subset_closure hpW⟩
  refine (hA' _ (hcD (c.map_source (hI hpK)))).trans ?_
  rw [hG, h1.self_of_nhdsSet _ (mem_image_of_mem c hpK), sub_self, zero_smul, one_smul, zero_add]

variable [J.Boundaryless] {F : QuaternionBundle T} {ι : Type*} [Finite ι] {N : ι → SliceDatum J}

/-- **Walls which cross each other.**  Near the hypersurfaces `c z (0, y)` a bundle is given up to
isometries `n z` of the fibres.  Over the part `W z` it is the cylinder with the metric `A z`.  The
hypersurfaces meet each other and the set `D₀` only over the closed part `C z` of `W z`.  Then the
bundle can be changed near them, but not on `D₀`, so that they are walls. -/
theorem exists_walls_of_crossing {δ : ℝ} (hδ : 0 < δ)
    {c : ∀ z, OpenPartialHomeomorph (ℝ × (N z).Slice) M}
    (hc : ∀ z, (c z).source = Ioo (-δ) δ ×ˢ univ)
    (hT : ∀ z, (N z).frame.cylinder.IsPositive T (c z))
    {n : ∀ z, ℝ × (N z).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hn : ∀ z x p q, n z x (p * q) = n z x p * n z x q)
    (hF : ∀ z, (N z).bundle.cylinder.IsCovered F.toMetricBundle (c z) (n z)) {f : ι → M → ℝ}
    (hf : ∀ z, Continuous (f z)) (hfc : ∀ z, ∀ p ∈ (c z).source, f z (c z p) = p.1)
    (hft : ∀ z x, |f z x| < δ → x ∈ (c z).target) {C W : ∀ z, Set (N z).Slice}
    (hC : ∀ z, IsClosed (C z)) (hW : ∀ z, IsOpen (W z)) (hCW : ∀ z, C z ⊆ W z)
    (hnW : ∀ z p, p.2 ∈ W z → n z p = .refl ℝ ℍ[ℝ]) {A : ι → T.Stretch}
    (hA : ∀ z, (N z).bundle.cylinder.toMetricBundle.IsIdentification
      (F.stretch (A z)).toMetricBundle
        ((c z).restrOpen (univ ×ˢ W z) (isOpen_univ.prod (hW z))))
    (hs : ∀ z, ∀ p ∈ (c z).source, p.2 ∈ W z → ∀ k > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, IsStraight
      ((1 + (k - 1) • Matrix.single 0 0 1) * ((1 - t) • 1 + t • (A z).toFun (c z p))))
    {D₀ : Set M} (hD₀ : ∀ z, ∀ p ∈ (c z).source, c z p ∈ D₀ → p.2 ∈ C z)
    (hd : ∀ z z', z ≠ z' → ∀ p ∈ (c z).source, c z p ∈ (c z').target → p.2 ∈ C z) {r : ℝ}
    (hr : -4 < r) :
    ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (D : Set M)
      (hD : IsOpen D) (w : ∀ z, Wall F₁ (N z) r), T₁.IsPositive T (.refl M) ∧
        (∀ x p q, V x (p * q) = V x p * V x q) ∧ F.IsCovered F₁.toMetricBundle (.refl M) V ∧
        F.toMetricBundle.IsIdentification F₁.toMetricBundle (.ofSet D hD) ∧
        (∀ x ∈ D, V x = .refl ℝ ℍ[ℝ]) ∧ D₀ ⊆ D ∧ {x | ∀ z, δ / 2 ≤ |f z x|} ⊆ D ∧
        (∀ z, ∀ x ∈ (w z).core, |f z x| < δ / 2) ∧ ∀ z, ∃ k > 0,
          (∀ x, (w z).place x = k * f z x) ∧ ∀ p, (w z).map p = c z (k⁻¹ * p.1, p.2) := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ s : Finset ι, ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁)
      (V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (D : Set M) (hD : IsOpen D), T₁.IsPositive T (.refl M) ∧
        (∀ x p q, V x (p * q) = V x p * V x q) ∧ F.IsCovered F₁.toMetricBundle (.refl M) V ∧
        F.toMetricBundle.IsIdentification F₁.toMetricBundle (.ofSet D hD) ∧
        (∀ x ∈ D, V x = .refl ℝ ℍ[ℝ]) ∧ D₀ ⊆ D ∧ {x | ∀ z ∈ s, δ / 2 ≤ |f z x|} ⊆ D ∧
        (∀ z ∈ s, c z '' (univ ×ˢ C z ∩ (c z).source) ⊆ D) ∧
        ∀ z ∈ s, ∃ w : Wall F₁ (N z) r, (∀ x ∈ w.core, |f z x| < δ / 2) ∧ ∃ k > 0,
          (∀ x, w.place x = k * f z x) ∧ ∀ p, w.map p = c z (k⁻¹ * p.1, p.2) by
    obtain ⟨T₁, F₁, V, D, hD, h1, h2, h3, h4, h5, h6, h7, -, h8⟩ := H Finset.univ
    choose w hw using fun z => h8 z (Finset.mem_univ z)
    exact ⟨T₁, F₁, V, D, hD, w, h1, h2, h3, h4, h5, h6, fun x hx => h7 fun z _ => hx z,
      fun z => (hw z).1, fun z => (hw z).2⟩
  -- points near two hypersurfaces
  have hm {z z' : ι} (hz : z ≠ z') {x : M} (hx : x ∈ (c z).target) (hx' : x ∈ (c z').target) :
      x ∈ c z '' (univ ×ˢ C z ∩ (c z).source) :=
    ⟨_, ⟨⟨mem_univ _, hd z z' hz _ ((c z).map_target hx) (by rwa [(c z).right_inv hx])⟩,
      (c z).map_target hx⟩, (c z).right_inv hx⟩
  have hδ' {z : ι} {x : M} (hx : ¬ δ / 2 ≤ |f z x|) : x ∈ (c z).target :=
    hft z x ((not_le.1 hx).trans (half_lt_self hδ))
  intro s
  induction s using Finset.cons_induction with
  | empty =>
    have h1 := MetricBundle.AgreesAlong.refl F.toMetricBundle
    exact ⟨T, F, fun _ => .refl ℝ ℍ[ℝ], univ, isOpen_univ, h1.isPositive, fun _ _ _ => rfl,
      h1.isCovered, F.toMetricBundle.isIdentification_ofSet _, fun _ _ => rfl, subset_univ _,
      subset_univ _, by simp, by simp⟩
  | cons z s hz ih =>
    obtain ⟨T₀, F₀, V₀, D, hD, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih
    have hzs {z' : ι} (h : z' ∈ s) : z' ≠ z := fun h' => hz (h' ▸ h)
    have hzD : (c z).target ⊆ D := fun x hx => by
      by_cases h : ∀ z' ∈ s, δ / 2 ≤ |f z' x|
      · exact h7 h
      · obtain ⟨z', h⟩ := not_forall.1 h
        obtain ⟨hz', h⟩ := Classical.not_imp.1 h
        exact h8 z' hz' (hm (hzs hz') (hδ' h) hx)
    -- the metric for the changed bundle, near a smaller part of the hypersurface
    obtain ⟨W', A', hW', hCW', hWW', hA'⟩ := exists_stretch_near (a := 3 / 4 * δ) (by linarith)
      (hc z) (hC z) (hW z) (hCW z) (A := A z)
      (fun p hp hpW => by simpa using hs z p hp hpW 1 one_pos 1 (by simp)) h4.toIsIdentification hzD
    have hio : IsOpen (Ioo (-(3 / 4 * δ)) (3 / 4 * δ) ×ˢ univ : Set (ℝ × (N z).Slice)) :=
      isOpen_Ioo.prod isOpen_univ
    set i := (c z).restrOpen _ hio
    have hi : i.source = Ioo (-(3 / 4 * δ)) (3 / 4 * δ) ×ˢ univ := by
      refine inter_eq_right.2 fun p hp => ?_
      rw [hc]
      exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
    have hiA {p : ℝ × (N z).Slice} (hp : p ∈ i.source) (hpW : p.2 ∈ W') :
        A'.toFun (c z p) = (A z).toFun (c z p) := hA' p (abs_lt.2 hp.2.1).le hpW
    have hiT := ((hT z).trans h1.symm).restrOpen hio
    have hiF := (hF z).trans h3
    rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] at hiT
    rw [OpenPartialHomeomorph.trans_refl] at hiF
    have hit (x : M) (hx : |f z x| < 3 / 4 * δ) : x ∈ i.target := by
      have h' := hft z x (hx.trans (by linarith))
      have h'' := hfc z _ ((c z).map_target h')
      rw [(c z).right_inv h'] at h''
      exact ⟨h', h'' ▸ abs_lt.1 hx, mem_univ _⟩
    -- the cylinder for this metric
    set i' := i.restrOpen (univ ×ˢ W') (isOpen_univ.prod hW')
    have hi' : (N z).bundle.cylinder.toMetricBundle.IsIdentification
        (F₀.stretch A').toMetricBundle i' := by
      refine ((hA z).trans ((h4.restrOpen i'.open_target).stretch (G := A') (G' := A z)
        fun x hx => ?_)).of_eqOnSource ⟨ext fun p => ⟨fun hp => ⟨⟨hp.1.1, mem_univ _, hWW' hp.2.2⟩,
          hzD ((c z).map_source hp.1.1), i'.map_source hp⟩, fun hp => ?_⟩, fun _ _ => rfl⟩
      · have h' := i'.map_target hx.2
        have h'' := hiA h'.1 h'.2.2
        rwa [show c z (i'.symm x) = x from i'.right_inv hx.2] at h''
      · have h' := i'.map_target hp.2.2
        rwa [(c z).injOn h'.1.1 hp.1.1 (i'.right_inv hp.2.2)] at h'
    obtain ⟨T₁, F₁, V₁, D₁, hD₁, w, k1, k2, k3, k4, k5, k6, k7, k8, k, hk, k9, k10⟩ :=
      exists_wall_of_crossing (F := F₀) (δ := 3 / 4 * δ) (by linarith) hi hiT (hn z)
        (.of_forall fun p hp => ⟨_, by
          filter_upwards [(c z).open_source.mem_nhds hp.1] with q hq
          rw [h5 _ (hzD ((c z).map_source hq))]
          rfl, c z, hp.1, .rfl, hiF⟩) (hf z) (fun p hp => hfc z p hp.1) hit (hC z) hW' hCW'
        (fun p hp => hnW z p (hWW' hp)) hi'
        (fun p hp hpW => (hiA hp hpW).symm ▸ hs z p hp.1 (hWW' hpW)) hr
    have hz1 {x : M} (hx : δ / 2 ≤ |f z x|) : x ∈ D₁ :=
      k6 (show 3 / 4 * δ / 2 ≤ |f z x| by linarith)
    have hz2 : c z '' (univ ×ˢ C z ∩ (c z).source) ⊆ D₁ := by
      rintro _ ⟨p, hp, rfl⟩
      by_cases h : δ / 2 ≤ |f z (c z p)|
      · exact hz1 h
      · rw [hfc z p hp.2] at h
        exact k7 ⟨p, ⟨hp.1, hp.2, abs_lt.1 (by linarith), mem_univ _⟩, rfl⟩
    have hz3 {z' : ι} (hz' : z' ∈ s) : (c z').target ⊆ D₁ := fun x hx => by
      by_cases h : δ / 2 ≤ |f z x|
      · exact hz1 h
      · exact hz2 (hm (hzs hz').symm (hδ' h) hx)
    have hz4 : D₀ ⊆ D₁ := fun x hx => by
      by_cases h : δ / 2 ≤ |f z x|
      · exact hz1 h
      · have h' := (c z).map_target (hδ' h)
        exact hz2 ⟨_, ⟨⟨mem_univ _, hD₀ z _ h' (by rwa [(c z).right_inv (hδ' h)])⟩, h'⟩,
          (c z).right_inv (hδ' h)⟩
    refine ⟨T₁, F₁, fun x => (V₀ x).trans (V₁ x), D ∩ D₁, hD.inter hD₁, ?_, fun x p q => ?_, ?_, ?_,
      fun x hx => ?_, subset_inter h6 hz4, fun x hx => ⟨h7 fun z' hz' =>
        hx z' (Finset.mem_cons_of_mem hz'), hz1 (hx z (Finset.mem_cons_self z s))⟩,
      fun z' hz' => ?_, fun z' hz' => ?_⟩
    · simpa only [OpenPartialHomeomorph.trans_refl] using k1.trans h1
    · exact (congrArg (V₁ x) (h2 x p q)).trans (k2 x _ _)
    · have h := h3.trans k3
      rwa [OpenPartialHomeomorph.trans_refl] at h
    · simpa only [OpenPartialHomeomorph.ofSet_trans_ofSet] using h4.trans k4
    · exact congrArg₂ LinearIsometryEquiv.trans (h5 x hx.1) (k5 x hx.2)
    · obtain rfl | hz' := Finset.mem_cons.1 hz'
      · exact subset_inter (image_subset_iff.2 fun p hp => hzD ((c z').map_source hp.2)) hz2
      · exact subset_inter (h8 z' hz') (image_subset_iff.2 fun p hp =>
          hz3 hz' ((c z').map_source hp.2))
    · obtain rfl | hz' := Finset.mem_cons.1 hz'
      · exact ⟨w, fun x hx => (k8 x hx).trans (by linarith), k, hk, k9, k10⟩
      · obtain ⟨w', l1, k', hk', l2, l3⟩ := h9 z' hz'
        obtain ⟨w₁, m1, m2, m3, -⟩ := w'.exists_carry k4
          (fun x hx => hz3 hz' (hft z' x ((l1 x hx).trans (half_lt_self hδ)))) w'.continuous_place
          (fun _ _ => rfl) fun y hy => ⟨y, w'.mem_target_iff.2 hy, rfl⟩
        refine ⟨w₁, fun x hx => ?_, k', hk', fun x => m2 ▸ l2 x, fun p => m3 ▸ l3 p⟩
        rw [m1] at hx
        obtain ⟨x, hx, rfl⟩ := hx
        exact l1 x hx

end FurtherProofs.Orbifold
