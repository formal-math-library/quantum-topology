/-
Near solutions on other bundles over a four-orbifold, in which bubbles are filled in.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.InnerLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.FamilyFillings
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.GluedConnections
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Reglued

/-!
# Filling in all bubbles

Near solutions on a four-orbifold with cylindrical ends converge up to bubbles at finitely many
points.  Where gauges near these points extend, other connections of the same bundle have no bubbles
there.  The other points lie off the perturbation.  There the bundle is glued to itself by a section
which need not extend over the points, and the result has near solutions without any bubbles.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isGlued_of_eventually`: one bundle for a family
  of pairs of connections.
* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.isQuietUntil`: how the energy of connections
  on another bundle is controlled on the ends.
* `FurtherProofs.Orbifold.Family.IsAdapted.exists_isRelative`: all bubbles are filled in.
-/

open scoped Manifold Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] {P : Family F Λ} {ι : Type*} {l : Ultrafilter ι}
  {z : ι → Λ × (M → FormSpace)} {t : ι → ℝ} {l₀ : Λ} {Z : Λ → (M → FormSpace) → Φ}
  {C S O O' L : Set M} {a : ℝ≥0}

omit [T2Space M] [SigmaCompactSpace M] in
/-- **Far out** transforms of solutions are solutions, for all parameters. -/
theorem Family.IsAdapted.exists_equation_eq_zero (hP : P.IsAdapted W) (b : ℝ) :
    ∃ R, ∀ (l l' : Λ) (A A' : M → FormSpace) (u : M → ℍ[ℝ]), F.IsConnection A →
      F.IsConnection A' → (∀ x, b < W.time x → (F.IsSmoothAt u x ∧ ‖u x‖ = 1) ∧
        A' x = F.gaugeTransform u A x) → ∀ x, R < W.time x →
          (P.problem Z).equation (l, A) x = 0 → (P.problem Z).equation (l', A') x = 0 := by
  obtain ⟨R, hR, hcore, h⟩ := hP.exists_isSliceTermAfter
  have hτ := W.isEndSystem.contMDiff.continuous
  refine ⟨max R b, fun l l' A A' u hA hA' hu x hx h0 => ?_⟩
  obtain ⟨hxR, hxb⟩ := max_lt_iff.1 hx
  obtain ⟨hux, hux'⟩ := (hu x hxb).1
  have h1 : (P.problem Z).equation (l', A) x = 0 := by
    rw [← h0]
    exact congrArg₂ (· + ·) (F.equation_congr (hA.1.isSmoothAt x)
      ((P.metric_eq_one l' (hcore x hxR)).trans (P.metric_eq_one l (hcore x hxR)).symm))
        ((P.term_eq_of_notMem l' (hcore x hxR)).trans (P.term_eq_of_notMem l (hcore x hxR)).symm)
  set φ : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] := LinearMap.mulLeft ℝ (u x)⁻¹ ∘ₗ LinearMap.mulRight ℝ (u x) with hφ
  have h2 := equation_eq_map (F := F) (F' := F) (G := P.metric l') rfl (hA.1.isSmoothAt x)
    (hA'.1.isSmoothAt x) φ fun i j => (curvature_eq_of_gaugeTransform
      (isOpen_lt continuous_const hτ) (fun y _ => hA.1.isDiffAt y) hu hxb i j).trans
        (mul_assoc _ _ _)
  have h3 (i : Fin 4) : P.term l' A' x i = φ (P.term l' A x i) := by
    obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hR.trans_lt hxR)
    have h4 := W.isEndSystem.apply_map k p hp
    have h5 : 0 < ε k * p.1 := hR.trans_lt (hxR.trans_eq h4)
    exact ((h l' k).toFun_gaugeTransform hA hA' (hxR.trans_eq h4) h5 (fun y => hu _
      (hxb.trans_eq (h4.trans (W.isEndSystem.apply_map k (p.1, y)
        (((W.toEnd k).toEnd.mem_source_map _).2 h5)).symm))) i).trans (mul_assoc _ _ _)
  ext i : 1
  refine (congrArg₂ (· + ·) (h2 i) (h3 i)).trans ((map_add φ _ _).symm.trans ?_)
  exact (congrArg (fun a : FormSpace => φ (a i)) h1).trans (map_zero φ)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] in
/-- **Families of pairs of connections** which are glued by the same section belong to one
bundle. -/
theorem QuaternionBundle.exists_isGlued_of_eventually {ι : Type*} {l : Filter ι} {D K : Set M}
    (hD : IsCompact D) (hDC : Disjoint D C) (hK : IsClosed K) (hKD : K ⊆ interior D)
    {v : M → ℍ[ℝ]} (hv : ∀ x ∈ Kᶜ ∩ interior D, F.IsSmoothAt v x ∧ ‖v x‖ = 1)
    {A₁ A₂ : ι → M → FormSpace} (hA₁ : ∀ n, F.IsConnection (A₁ n))
    (hA₂ : ∀ n, F.IsConnection (A₂ n)) {g₁ g₂ : ι → M → ℍ[ℝ]}
    (h : ∀ᶠ n in l, (∀ x ∈ Kᶜ, F.IsSmoothAt (g₁ n) x ∧ ‖g₁ n x‖ = 1) ∧
      (∀ x ∈ interior D, F.IsSmoothAt (g₂ n) x ∧ ‖g₂ n x‖ = 1) ∧
      ∀ x ∈ Kᶜ ∩ interior D, F.gaugeTransform (g₂ n) (A₂ n) x =
        F.gaugeTransform v (F.gaugeTransform (g₁ n) (A₁ n)) x) :
    ∃ (T' : MetricFrame I M 4) (F' : QuaternionBundle T') (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (b b' : M → FormSpace) (A' : ι → M → FormSpace), F'.IsRelative F C ∧
        F'.IsGlued F Kᶜ (interior D) v U b b' ∧ (∀ n, F'.IsConnection (A' n)) ∧ ∀ᶠ n in l,
          (∀ x ∉ D, A' n x = F.gaugeTransform (g₁ n) (A₁ n) x) ∧
          (∀ x ∈ Kᶜ, ∀ i j, F'.curvature (A' n) i j x =
            F.curvature (F.gaugeTransform (g₁ n) (A₁ n)) i j x) ∧
          ∀ x ∈ interior D, F'.HasSameCurvature F (A' n) (A₂ n) x := by
  obtain ⟨T', F', U, b, b', hF', hG, hb⟩ := F.exists_isGlued hK.isOpen_compl isOpen_interior
    (compl_subset_iff_union.1 (by rwa [compl_compl])) hv hD hDC interior_subset
  obtain ⟨A', hA', hn⟩ := exists_forall_and_eventually (p := F'.IsConnection)
    ⟨0, isConnection_zero⟩ (h.mono fun n ⟨h1, h2, h3⟩ => hG.exists_isConnection hv (fun x hx =>
      (hA₁ n).isSmoothAt_gaugeTransform (eventually_of_mem (hK.isOpen_compl.mem_nhds hx) h1))
      (fun x hx => (hA₂ n).isSmoothAt_gaugeTransform
        (eventually_of_mem (isOpen_interior.mem_nhds hx) h2)) h3)
  refine ⟨T', F', U, b, b', A', hF', hG, hA', (h.and hn).mono fun n ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ =>
    ⟨fun x hx => ?_, h5, fun x hx => ?_⟩⟩
  · rw [h4 x fun h => hx (interior_subset (hKD h)), hb x hx, add_zero]
  · exact .trans ⟨(U x).symm, h6 x hx⟩
      (.gaugeTransform ((hA₂ n).1.isDiffAt x) (h2 x hx).1 (h2 x hx).2)

omit [T2Space M] [SigmaCompactSpace M] in
/-- The curvature of a filling. -/
private theorem eventually_hasSameCurvature {Ψ : (M → FormSpace) → M → FormSpace}
    {A A' : ι → M → FormSpace} {u : ι → M → ℍ[ℝ]} (h : F.IsFilling Ψ l A S O u A')
    (hA : ∀ n, F.IsConnection (A n)) (hO : IsOpen O) {V : Set M} (hV : V ∈ 𝓝ˢ S)
    (hVc : IsClosed V) :
    ∀ᶠ n in (l : Filter ι), ∀ x ∈ O \ V, F.HasSameCurvature F (A' n) (A n) x := by
  filter_upwards [h.eventually hV] with n hn x hx
  exact .trans (.of_eventuallyEq (eventually_of_mem ((hO.sdiff hVc).mem_nhds hx) fun y hy =>
    (hn y hy).2)) (.gaugeTransform ((hA n).1.isDiffAt x) (hn x hx).1.1 (hn x hx).1.2)

omit [J.Boundaryless] [SigmaCompactSpace M] in
/-- **Little energy far out** on another bundle, if the curvature off a compact set `D` is that of
connections on the given bundle, and no energy concentrates in `D`. -/
theorem QuaternionBundle.IsRelative.isQuietUntil {T' : MetricFrame I M 4}
    {F' : QuaternionBundle T'} (h : F'.IsRelative F C) (hWC : ∀ x, 0 < W.time x → x ∈ C)
    {l : Filter ι} (ht : Tendsto t l atTop) {A A' : ι → M → FormSpace} {D : Set M}
    (hD : IsCompact D) (hA' : ∀ x ∈ D, F'.IsCalmAt l A' x)
    (hn : ∀ᶠ n in l, ∀ x ∉ D, F'.HasSameCurvature F (A' n) (A n) x)
    (hE : ∃ b : ℝ≥0, ∀ᶠ n in l,
      ∫⁻ x in {x | x ∉ D ∧ W.time x ≤ t n}, F.endDensity W.time (A n) x ∂T.volume ≤ b)
    (hq : ∀ δ : ℝ, 0 < δ → ∃ R, ∀ r, ∀ᶠ n in l,
      ∫⁻ x in {x | R < W.time x ∧ W.time x < t n + r}, F.endDensity W.time (A n) x ∂T.volume ≤
        ENNReal.ofReal δ) : (h.ends W hWC).IsQuietUntil l A' t := by
  have hτ := W.isEndSystem.contMDiff.continuous
  have hvol : T'.volume = T.volume := h.isIdentification_frame.volume_eq
  refine ⟨ht, ?_, fun {δ} hδ => ?_⟩
  · obtain ⟨b₁, hb₁⟩ := hE
    obtain ⟨b₂, hb₂⟩ := exists_lintegral_le_of_isCalmAt (F := F') hD hA'
    refine ⟨b₂ + b₁, ?_⟩
    filter_upwards [hb₁, hb₂, hn] with n h1 h2 h3
    have h4 : {x | W.time x ≤ t n} ⊆ D ∪ {x | x ∉ D ∧ W.time x ≤ t n} := fun x hx =>
      (em (x ∈ D)).imp_right fun h => ⟨h, hx⟩
    refine (lintegral_mono_set h4).trans ((lintegral_union_le _ _ _).trans ?_)
    push_cast
    refine add_le_add ((lintegral_mono fun x => (F'.isEnergyPart_endDensity _).le _ x).trans h2) ?_
    rw [hvol]
    exact (setLIntegral_congr_fun (hD.isClosed.measurableSet.compl.inter
      (measurableSet_le hτ.measurable measurable_const)) fun x hx =>
        (h3 x hx.1).endDensity_eq W.time).trans_le h1
  · obtain ⟨R, hR⟩ := hq δ hδ
    obtain ⟨c, hc⟩ := (hD.image hτ).bddAbove
    refine ⟨max R c, fun r => ?_⟩
    filter_upwards [hR r, hn] with n h1 h2
    have h3 : {x | max R c < W.time x ∧ W.time x < t n + r} ⊆
        {x | R < W.time x ∧ W.time x < t n + r} := fun x hx =>
      ⟨(le_max_left _ _).trans_lt hx.1, hx.2⟩
    rw [hvol]
    exact (setLIntegral_congr_fun (hτ.measurable measurableSet_Ioo) fun x hx =>
      (h2 x fun h => (hc (mem_image_of_mem _ h)).not_gt
        ((le_max_right _ _).trans_lt hx.1)).endDensity_eq W.time).trans_le
          ((lintegral_mono_set h3).trans h1)

/-- **All bubbles are filled in**, if the bundle may be changed at the points off `C`.  The given
connections need not solve the equation near these points, on `L` it is enough that the left sides
are small, and the energy near the points of `S` need not be bounded. -/
theorem Family.IsAdapted.exists_isRelative (hP : P.IsAdapted W) (hPC : P.IsWithin C)
    (hC : IsClosed C) (hWC : ∀ x, 0 < W.time x → x ∈ C) (ht : Tendsto t l atTop)
    (hl : Tendsto (fun n => (z n).1) l (𝓝 l₀)) (hz : ∀ n, F.IsConnection (z n).2)
    (hS : S.Finite) (hSC : ∀ x ∈ S ∩ C, F.HasOuterExtension x)
    (hSC' : (F.stretch (P.metric l₀)).CanBeFilled l
      (fun n => (P.metric l₀).components (z n).2) (S \ C))
    (hL : IsCompact L)
    (h0 : ∀ V ∈ 𝓝ˢ (S \ C), ∀ r, ∀ᶠ n in l, ∀ x ∉ V, x ∉ L → W.time x < t n + r →
      (P.problem Z).equation (z n) x = 0)
    (hL0 : T.IsSmallOn a L l fun n => (P.problem Z).equation (z n))
    (hE : ∃ b : ℝ≥0, ∀ V ∈ 𝓝ˢ S, ∀ᶠ n in l,
      ∫⁻ x in {x | x ∉ V ∧ W.time x ≤ t n}, F.endDensity W.time (z n).2 x ∂T.volume ≤ b)
    (hq : ∀ δ : ℝ, 0 < δ → ∃ R, ∀ r, ∀ᶠ n in l,
      ∫⁻ x in {x | R < W.time x ∧ W.time x < t n + r}, F.endDensity W.time (z n).2 x ∂T.volume ≤
        ENNReal.ofReal δ)
    (hF : ∀ x ∉ S, F.IsCalmAt l (fun n => (z n).2) x)
    (hFS : ∀ x ∈ S, ∀ δ : ℝ, 0 < δ → ∃ V ∈ 𝓝 x, ∀ V' ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V \ V', ENNReal.ofReal (F.energyDensity (z n).2 y) ∂T.volume ≤ ENNReal.ofReal δ)
    (hO : IsOpen O) (hSO : S ⊆ O) (hO' : IsOpen O') (hSO' : S \ C ⊆ O') :
    ∃ N, IsOpen N ∧ S \ C ⊆ N ∧ N ⊆ O' ∧ ∀ B ∈ 𝓝ˢ (S \ C),
      ∃ (T' : MetricFrame I M 4) (F' : QuaternionBundle T') (h : F'.IsRelative F (C ∪ O'ᶜ))
        (A' A'' : ι → M → FormSpace) (g v : ι → M → ℍ[ℝ]) (D D' : Set M),
        -- the other bundle
        F'.IsReglued F N B ∧
        -- near solutions on the other bundle
        (∀ n, F'.IsConnection (A' n)) ∧ (∀ x, F'.IsCalmAt l A' x) ∧ IsCompact D' ∧
        (∀ r, ∀ᶠ n in l, ∀ x ∉ D', W.time x < t n + r →
          (((h.mono subset_union_left).carryFamily hC hPC).problem Z).equation (l₀, A' n) x = 0) ∧
        (∀ p ∈ errorExponents, Tendsto (fun n =>
          eLpNorm ((((h.mono subset_union_left).carryFamily hC hPC).problem Z).equation
            (l₀, A' n)) p (T'.volume.restrict D')) l (𝓝 0)) ∧
        ((h.mono subset_union_left).ends W hWC).IsQuietUntil l A' t ∧
        -- comparison with the given connections
        IsCompact D ∧ D ∈ 𝓝ˢ S ∧ D ⊆ O ∧ F'.IsRelative F Dᶜ ∧
        (∀ᶠ n in l, ∀ x ∉ D, (F.IsSmoothAt (g n) x ∧ ‖g n x‖ = 1) ∧
          A' n x = F.gaugeTransform (g n) (z n).2 x) ∧
        (∀ n, F.IsConnection (A'' n)) ∧
        (∀ᶠ n in l, ∀ x ∈ D, F'.energyDensity (A' n) x = F.energyDensity (A'' n) x ∧
          F'.chargeDensity (A' n) x = F.chargeDensity (A'' n) x) ∧
        ∀ V ∈ 𝓝ˢ S, ∀ᶠ n in l, ∀ x ∈ D \ V, (F.IsSmoothAt (v n) x ∧ ‖v n x‖ = 1) ∧
          A'' n x = F.gaugeTransform (v n) (z n).2 x := by
  have : LocallyCompactSpace M := locallyCompactSpace_quotient I M
  -- the sets
  have hS₁ := hS.subset (inter_subset_left (t := C))
  have hS₂ := hS.subset (sdiff_subset (t := C))
  obtain ⟨V₁, V₂, hV₁, hV₂, hSV₁, hSV₂, hV⟩ := SeparatedNhds.of_isCompact_isCompact hS₁.isCompact
    hS₂.isCompact (disjoint_left.2 fun x hx hx' => hx'.2 hx.2)
  obtain ⟨D₁, hD₁, hSD₁, hDV₁⟩ := exists_compact_between hS₁.isCompact (hO.inter hV₁)
    fun x hx => ⟨hSO hx.1, hSV₁ hx⟩
  rw [subset_interior_iff_mem_nhdsSet] at hSD₁
  obtain ⟨O₂, u₁, u₂, A₁, A₂, ⟨hO₂, hSO₂, hON⟩, h₁, h₂, hsec⟩ := hP.exists_isFilling hPC hWC ht hl
    hz hS hSC hSC' (fun V hV => (h0 V hV 0).mono fun n hn x hx hxL hxt => hn x hx hxL
      (by rwa [add_zero])) hL0 hF hFS (((hO.inter hO').inter hV₂).inter hC.isOpen_compl)
    (fun x hx => ⟨⟨⟨hSO hx.1, hSO' hx⟩, hSV₂ hx⟩, hx.2⟩) (disjoint_left.2 fun x hx => hx.2)
  obtain ⟨D₂, hD₂, hSD₂, hDO⟩ := exists_compact_between hS₂.isCompact hO₂ hSO₂
  have hDO₂ {x : M} (hx : x ∈ D₂) : (x ∈ O ∧ x ∈ O') ∧ x ∉ C :=
    ⟨(hON (hDO hx)).1.1, (hON (hDO hx)).2⟩
  have hD : Disjoint D₁ D₂ := hV.mono (fun x hx => (hDV₁ hx).2) fun x hx => (hON (hDO hx)).1.2
  refine ⟨interior D₂, isOpen_interior, hSD₂, fun x hx => (hDO₂ (interior_subset hx)).1.2,
    fun B hB => ?_⟩
  obtain ⟨K, hK', hKS, hKDB⟩ := exists_compact_between hS₂.isCompact
    (isOpen_interior.inter isOpen_interior) fun x hx =>
      ⟨hSD₂ hx, subset_interior_iff_mem_nhdsSet.2 hB hx⟩
  rw [subset_interior_iff_mem_nhdsSet] at hKS
  have hK := hK'.isClosed
  have hKD : K ⊆ interior D₂ := fun x hx => (hKDB hx).1
  have hDK {x : M} (hx : x ∈ D₁) : x ∈ Kᶜ := fun h =>
    disjoint_left.1 hD hx (interior_subset (hKD h))
  -- the bundle
  obtain ⟨v, g₁, g₂, hv, hg⟩ := hsec K (interior D₂) hK hKS isOpen_interior hKD
    ((closure_minimal interior_subset hD₂.isClosed).trans hDO)
  obtain ⟨T', F', U, b, b', A', hF, hglue, hA', hn⟩ := exists_isGlued_of_eventually hD₂
    disjoint_compl_right hK hKD hv h₁.isConnection h₂.isConnection hg
  have hrel : F'.IsRelative F (C ∪ O'ᶜ) := hF.mono fun x hx hx' =>
    hx.elim (hDO₂ hx').2 fun h => h (hDO₂ hx').1.2
  have h' : F'.IsRelative F C := hrel.mono subset_union_left
  have hvol : T'.volume = T.volume := hrel.isIdentification_frame.volume_eq
  have hKC {x : M} (hx : x ∈ K) : x ∉ C := (hDO₂ (interior_subset (hKD hx))).2
  have hSK : Kᶜ ⊆ (S \ C)ᶜ := compl_subset_compl.2 (subset_of_mem_nhdsSet hKS)
  -- the energy and the equation in both parts
  have hin₁ : ∀ᶠ n in (l : Filter ι), ∀ x ∈ Kᶜ, F'.HasSameCurvature F (A' n) (A₁ n) x ∧
      ‖((h'.carryFamily hC hPC).problem Z).equation (l₀, A' n) x‖ =
        ‖(P.problem Z).equation (l₀, A₁ n) x‖ := by
    filter_upwards [hg, hn] with n ⟨h3, _⟩ ⟨h4, h5, _⟩ x hx
    exact ⟨.trans ⟨.refl ℝ ℍ[ℝ], h5 x hx⟩ (.gaugeTransform ((h₁.isConnection n).1.isDiffAt x)
      (h3 x hx).1 (h3 x hx).2), h'.norm_equation_eq hC hPC l₀ hK.isOpen_compl
        (fun y hy h => hKC h hy) h3 (h₁.isConnection n) (hA' n)
          (fun y hy => h4 y fun h => (hDO₂ h).2 hy) hx (h5 x hx)⟩
  have hin₂ : ∀ᶠ n in (l : Filter ι), ∀ x ∈ interior D₂, F'.HasSameCurvature F (A' n) (A₂ n) x ∧
      ‖((h'.carryFamily hC hPC).problem Z).equation (l₀, A' n) x‖ =
        ‖(P.problem Z).equation (l₀, A₂ n) x‖ := by
    filter_upwards [hn] with n ⟨_, _, h3⟩ x hx
    exact ⟨h3 x hx, h'.norm_equation_eq_of_notMem hC hPC l₀ (hDO₂ (interior_subset hx)).2
      ((h₂.isConnection n).1.isSmoothAt x) ((hA' n).1.isSmoothAt x) (h3 x hx)⟩
  -- the given connections off the bubbles
  have hz₁ := eventually_hasSameCurvature h₁ hz hS₂.isClosed.isOpen_compl hSD₁ hD₁.isClosed
  have hz₂ := eventually_hasSameCurvature h₂ hz hO₂ hKS hK
  have hout : ∀ᶠ n in (l : Filter ι), ∀ x ∉ D₁ ∪ D₂,
      ((F.IsSmoothAt (u₁ n * g₁ n) x ∧ ‖(u₁ n * g₁ n) x‖ = 1) ∧
        A' n x = F.gaugeTransform (u₁ n * g₁ n) (z n).2 x) ∧
        F'.HasSameCurvature F (A' n) (z n).2 x := by
    filter_upwards [hg, hn, hin₁, hz₁, h₁.eventually hSD₁] with n h3 h4 h5 h6 h7 x hx
    have hxK : x ∈ Kᶜ := fun h => hx (.inr (interior_subset (hKD h)))
    have hxS : x ∈ (S \ C)ᶜ \ D₁ := ⟨hSK hxK, fun h => hx (.inl h)⟩
    obtain ⟨⟨h8, h9⟩, h10⟩ := h7 x hxS
    obtain ⟨h11, h12⟩ := h3.1 x hxK
    refine ⟨⟨⟨isSmoothAt_mul h8 h11, by simp [h9, h12]⟩, ?_⟩, (h5 x hxK).1.trans (h6 x hxS)⟩
    rw [h4.1 x fun h => hx (.inr h), gaugeTransform_mul_apply h8.isDiffAt h11.isDiffAt
      (norm_ne_zero_iff.1 (h9.trans_ne one_ne_zero)), gaugeTransform_apply_congr _ h10]
  -- the energy does not concentrate, and the equation
  have key (x : M) : ∃ U ∈ 𝓝 x, ∃ B : ι → M → FormSpace, F.IsCalmAt l B x ∧
      (∃ V ∈ 𝓝 x, ∀ p ∈ errorExponents, Tendsto (fun n =>
        eLpNorm ((P.problem Z).equation (l₀, B n)) p (T.volume.restrict V)) l (𝓝 0)) ∧
      ∀ᶠ n in (l : Filter ι), ∀ y ∈ U, F'.HasSameCurvature F (A' n) (B n) y ∧
        ‖((h'.carryFamily hC hPC).problem Z).equation (l₀, A' n) y‖ =
          ‖(P.problem Z).equation (l₀, B n) y‖ := by
    by_cases hx : x ∈ K
    · have hxO := hDO (interior_subset (hKD hx))
      exact ⟨_, isOpen_interior.mem_nhds (hKD hx), A₂, h₂.isCalmAt hxO, h₂.exists_tendsto hxO, hin₂⟩
    · exact ⟨_, hK.isOpen_compl.mem_nhds hx, A₁, h₁.isCalmAt (hSK hx), h₁.exists_tendsto (hSK hx),
        hin₁⟩
  have hcalm (x : M) : F'.IsCalmAt l A' x := by
    obtain ⟨U, hU, B, hB, -, hn⟩ := key x
    exact hB.of_energyDensity_eq hvol hU (hn.mono fun n hn y hy => (hn y hy).1.energyDensity_eq)
  -- the connections on the given bundle
  choose A'' w hA'' hB₁ hB₂ using fun n => exists_isConnection_eventuallyEq hD₁.isClosed
    hD₂.isClosed hD (h₁.isConnection n) (h₂.isConnection n) (u₁ n) (u₂ n)
  have hBA : ∀ᶠ n in (l : Filter ι), ∀ x ∈ D₁ ∪ D₂, F'.HasSameCurvature F (A' n) (A'' n) x := by
    filter_upwards [hin₁, hin₂, hz₁, hz₂] with n h3 h4 h5 h6 x hx
    rcases hx with hx | hx
    · exact (h3 x (hDK hx)).1.trans (.of_eventuallyEq (hB₁ n x hx).1.symm)
    · refine .trans ?_ (.of_eventuallyEq (hB₂ n x hx).1.symm)
      by_cases hxK : x ∈ K
      · exact (h4 x (hKD hxK)).1
      · exact (h3 x hxK).1.trans ((h5 x ⟨hSK hxK, fun h => disjoint_left.1 hD h hx⟩).trans
          (h6 x ⟨hDO hx, hxK⟩).symm)
  have hDc := hD₁.union hD₂
  have hDS : D₁ ∪ D₂ ∈ 𝓝ˢ S := by
    rw [← inter_union_sdiff S C, nhdsSet_union]
    exact ⟨mem_of_superset hSD₁ subset_union_left,
      mem_of_superset hKS (hKD.trans (interior_subset.trans subset_union_right))⟩
  obtain ⟨c, hc⟩ := ((hDc.union hL).image W.isEndSystem.contMDiff.continuous).bddAbove
  have hcD (x : M) (hx : c < W.time x) : x ∉ (D₁ ∪ D₂) ∪ L := fun h =>
    (hc (mem_image_of_mem _ h)).not_gt hx
  obtain ⟨R, hR⟩ := hP.exists_equation_eq_zero (Z := Z) c
  refine ⟨T', F', hrel, A', A'', fun n => u₁ n * g₁ n, w, D₁ ∪ D₂, {x | W.time x ≤ max R c},
    ⟨Kᶜ, v, U, b, b', fun x hx => interior_subset (hKDB (not_not.1 hx)).2, hv, hglue⟩, hA', hcalm,
    W.isEndSystem.isCompact_le _, fun r => ?_, fun p hp => ?_,
    h'.isQuietUntil hWC ht hDc (fun x _ => hcalm x) (hout.mono fun n hn x hx => (hn x hx).2)
      (hE.imp fun b hb => hb _ hDS) hq, hDc, hDS,
    union_subset (fun x hx => (hDV₁ hx).1) fun x hx => (hDO₂ hx).1.1,
    hF.mono (compl_subset_compl.2 subset_union_right), hout.mono fun n hn x hx => (hn x hx).1, hA'',
    hBA.mono fun n hn x hx => ⟨(hn x hx).energyDensity_eq, (hn x hx).chargeDensity_eq⟩,
    fun V hV => ?_⟩
  · filter_upwards [h0 _ (nhdsSet_mono sdiff_subset hDS) r, hin₁, h₁.eventually hSD₁]
      with n h3 h4 h5 x hx hxt
    obtain ⟨hxR, hxc⟩ := max_lt_iff.1 (not_le.1 hx)
    have hK' (y : M) (hy : c < W.time y) : y ∈ Kᶜ := fun h =>
      hcD y hy (.inl (.inr (interior_subset (hKD h))))
    exact norm_eq_zero.1 ((h4 x (hK' x hxc)).2.trans (norm_eq_zero.2 (hR (z n).1 l₀ (z n).2 (A₁ n)
      (u₁ n) (hz n) (h₁.isConnection n) (fun y hy => h5 y ⟨hSK (hK' y hy), fun h =>
        hcD y hy (.inl (.inl h))⟩) x hxR (h3 x (fun h => hcD x hxc (.inl h))
          (fun h => hcD x hxc (.inr h)) hxt))))
  · rw [hvol]
    refine PropertyP.tendsto_eLpNorm_restrict (one_le_and_ne_top hp).1 (one_le_and_ne_top hp).2
      (W.isEndSystem.isCompact_le _) fun x _ => ?_
    obtain ⟨U, hU, B, -, hB, hn⟩ := key x
    exact (exists_tendsto_eLpNorm_of_norm_eq hB hU (hn.mono fun n hn y hy => (hn y hy).2)).imp
      fun V hV => ⟨hV.1, hV.2 p hp⟩
  · have h3 {n : ι} {x : M} {A : M → FormSpace} {u : M → ℍ[ℝ]}
        (h : A'' n =ᶠ[𝓝 x] A ∧ w n =ᶠ[𝓝 x] u)
        (hu : (F.IsSmoothAt u x ∧ ‖u x‖ = 1) ∧ A x = F.gaugeTransform u (z n).2 x) :
        (F.IsSmoothAt (w n) x ∧ ‖w n x‖ = 1) ∧ A'' n x = F.gaugeTransform (w n) (z n).2 x :=
      ⟨⟨hu.1.1.congr_of_eventuallyEq h.2, (congrArg norm h.2.eq_of_nhds).trans hu.1.2⟩,
        h.1.eq_of_nhds.trans (hu.2.trans (gaugeTransform_congr h.2).symm)⟩
    filter_upwards [h₁.eventually (nhdsSet_mono inter_subset_left hV),
      h₂.eventually (nhdsSet_mono sdiff_subset hV)] with n h4 h5 x hx
    exact hx.1.elim (fun h => h3 (hB₁ n x h) (h4 x ⟨hSK (hDK h), hx.2⟩)) fun h =>
      h3 (hB₂ n x h) (h5 x ⟨hDO h, hx.2⟩)

end FurtherProofs.Orbifold
