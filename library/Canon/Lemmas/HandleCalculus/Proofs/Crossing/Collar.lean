/-
Low levels of a function at an end as level sections in the interior.
-/
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.EndBlend
import Canon.Lemmas.HandleCalculus.Proofs.Crossing.OrbitMap
import Canon.Lemmas.HandleCalculus.Proofs.Crossing.Transversal
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Interior
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.LevelCollar
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.Orientation.CollarCompare
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Ends.Defs
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.LevelBicollar.LevelManifold

/-!
# Low levels at an end as sections

A non-negative function which vanishes on an end, and only there, without being critical there is
constant on the slices of a suitable collar.  So read in the interior each of its low levels is a
slice, parametrised by the end, and a field along which it increases crosses the level upwards.

## Main results

* `HandleCalculus.preservesAt_of_bottom`: collars with one bottom have one sign;
* `HandleCalculus.exists_levelSection`: sections of arbitrarily low levels.
-/

open Set Function Filter Topology Manifold Canon
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {m : ℕ} {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanHalfSpace (m + 1)) A]
  [IsManifold (𝓡∂ (m + 1)) ∞ A] {L : Type} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) L] [IsManifold (𝓡 m) ∞ L]

/-- Two collars with one bottom have one sign. -/
theorem preservesAt_of_bottom {c c₀ : EuclideanHalfSpace 1 × L → A}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c)
    (hc₀ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c₀)
    (h0 : ∀ y, c (halfLineMk 0, y) = c₀ (halfLineMk 0, y))
    (hb : ∀ y, (𝓡∂ (m + 1)).IsBoundaryPoint (c₀ (halfLineMk 0, y)))
    {o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 m)) (EuclideanHalfSpace 1 × L)}
    {oA : Manifold.Orientation (𝓡∂ (m + 1)) A}
    (h : o.Preserves oA c₀) (p : EuclideanHalfSpace 1 × L) : o.PreservesAt oA c p := by
  obtain ⟨s, y⟩ := p
  by_contra hn
  have hbij : ∀ t : EuclideanHalfSpace 1,
      Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (t, y)) := fun t =>
    ((hc (t, y)).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hopen : ∀ o' : Manifold.Orientation (𝓡∂ (m + 1)) A,
      IsOpen {t : ℝ | o.PreservesAt o' c (halfLineMk t, y)} := fun o' =>
    isOpen_iff_eventually.2 fun t ht =>
      (continuous_halfLineMk.prodMk continuous_const).continuousAt.eventually
        (ht.eventually ((hc.contMDiff _).of_le (by simp)))
  have hbot : o.PreservesAt oA c (halfLineMk 0, y) :=
    FurtherProofs.DInvariant.Manifold.Orientation.PreservesAt.of_eventuallyEq_bottom (h _) (hc _)
      (hc₀ _) (Eventually.of_forall h0) (h0 y ▸ hb y)
  have hs : o.PreservesAt (-oA) c (halfLineMk (halfLineCoord s), y) := by
    rw [halfLineMk_coord]
    exact (Manifold.Orientation.preservesAt_or_neg o oA (hbij s)).resolve_left hn
  obtain ⟨t, -, ht, ht'⟩ := isPreconnected_univ _ _ (hopen oA) (hopen (-oA))
    (fun t _ => Manifold.Orientation.preservesAt_or_neg o oA (hbij (halfLineMk t)))
    ⟨0, trivial, hbot⟩ ⟨halfLineCoord s, trivial, hs⟩
  exact ht.not_neg ht'

variable [T2Space A] [CompactSpace A] [CompactSpace L] [T2Space L] [Nonempty L] {U : Type}
  [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) U]
  [IsManifold (𝓡 (m + 1)) ∞ U] {ι : U → A}

omit [T2Space A] in
/-- **The sections at an end.**  Near zero the levels of a non-negative function which vanishes on
the end of a collar, and only there, without being critical there, are slices of a collar with the
same bottom, and a field along which the function increases there crosses them upwards. -/
theorem exists_levelSection {c₀ : EuclideanHalfSpace 1 × L → A}
    (hc₀ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c₀) (hi₀ : Injective c₀)
    (hb : ∀ y, (𝓡∂ (m + 1)).IsBoundaryPoint (c₀ (halfLineMk 0, y)))
    {g : A → ℝ} (hg : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ g) (hnn : ∀ x, 0 ≤ g x)
    (hg0 : ∀ y, g (c₀ (halfLineMk 0, y)) = 0)
    (hzero : ∀ x, g x = 0 → ∃ y, c₀ (halfLineMk 0, y) = x)
    (hreg : ∀ y, ¬Manifold.IsCriticalPoint (𝓡∂ (m + 1)) g (c₀ (halfLineMk 0, y)))
    (hι : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ ι) (he : IsOpenEmbedding ι)
    (hr : range ι = (𝓡∂ (m + 1)).interior A) (hmem : ∀ u, g (ι u) ∈ Ioo (0 : ℝ) 1)
    {oL : Manifold.Orientation (𝓡 m) L} {oA : Manifold.Orientation (𝓡∂ (m + 1)) A}
    {oU : Manifold.Orientation (𝓡 (m + 1)) U}
    (hoc : (BordismB.halfLine.prod oL).Preserves oA c₀) (hoU : oU.Preserves oA ι)
    {X : U → EuclideanSpace ℝ (Fin (m + 1))} {φ : ℝ → U → U} (hφ : IsFlowOf φ X)
    (hsm : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ fun u => endCoord (g (ι u))) {s₁ : ℝ} (hs₁ : 0 < s₁)
    (hX : ∀ u, g (ι u) < s₁ →
      0 < differential (𝓡 (m + 1)) 𝓘(ℝ, ℝ) (fun u => endCoord (g (ι u))) u (X u)) (b : ℝ) :
    ∃ (a : ℝ) (j : L → U), a ≤ b ∧
      IsLevelSection (m := m) X (fun u => endCoord (g (ι u)) - a) j ∧
      ∀ z, (lineOrientation.prod oL).PreservesAt oU (orbitMap φ j) (0, z) := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty L)
  obtain ⟨c, hc, hi, hbot, -, hslice⟩ := FurtherProofs.DInvariant.Manifold.exists_collar_levels
    hc₀ hi₀ hb hg hnn hg0 hreg
  have hgc : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ) ∞ (g ∘ c) := hg.comp hc.contMDiff
  have hc0 : ∀ y, g (c (halfLineMk 0, y)) = 0 := fun y => by rw [hbot, hg0]
  obtain ⟨η, hη, hmono⟩ := exists_strictMonoOn_halfLine hgc fun y =>
    halfLineRate_pos_of_bottom hgc (fun q => hnn _) hc0 fun h => hreg y <| by
      rw [← hbot]
      refine ⟨hg.mdifferentiableAt (by simp), ContinuousLinearMap.ext fun v => ?_⟩
      obtain ⟨w, rfl⟩ := ((hc (halfLineMk 0, y)).mfderivToContinuousLinearEquiv
        (by simp)).surjective v
      have e := mfderiv_comp (halfLineMk 0, y) (hg.mdifferentiableAt (by simp))
        ((hc (halfLineMk 0, y)).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
      exact (DFunLike.congr_fun e w).symm.trans (DFunLike.congr_fun h.2 w)
  set γ : ℝ → ℝ := fun t => g (c (halfLineMk t, y₀))
  have hγ : ∀ p : EuclideanHalfSpace 1 × L, g (c p) = γ (halfLineCoord p.1) := fun p =>
    (hslice p.1 p.2 y₀).trans (by simp only [γ, halfLineMk_coord])
  have hγm : StrictMonoOn γ (Icc 0 η) := hmono y₀
  have hγc : Continuous γ :=
    hgc.continuous.comp (continuous_halfLineMk.prodMk continuous_const)
  have hγ0 : γ 0 = 0 := hc0 y₀
  -- away from the collar the function is bounded below
  have hK : IsCompact ((c '' {p | halfLineCoord p.1 < η})ᶜ) :=
    ((hc.isOpenMap _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
      continuous_const)).isClosed_compl).isCompact
  obtain ⟨μ, hμ, hμle⟩ := hK.exists_forall_le' hg.continuous.continuousOn fun x hx => by
    refine (hnn x).lt_of_ne fun h0 => hx ?_
    obtain ⟨y, rfl⟩ := hzero x h0.symm
    exact ⟨(halfLineMk 0, y), by simpa [halfLineCoord_mk_of_nonneg le_rfl] using hη, hbot y⟩
  obtain ⟨τ, hτ, hτη, hτμ⟩ : ∃ τ > 0, τ ≤ η ∧ ∀ t ∈ Ico 0 τ, γ t < min μ s₁ := by
    obtain ⟨τ, hτ, h⟩ := Metric.eventually_nhds_iff.1 ((hγc.tendsto 0).eventually
      (eventually_lt_nhds (show γ 0 < min μ s₁ by rw [hγ0]; exact lt_min hμ hs₁)))
    exact ⟨min τ η, lt_min hτ hη, min_le_right _ _, fun t ht => h (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_le (min_le_left _ _))⟩
  set r := Real.sigmoid b
  have hr0 : 0 < r := Real.sigmoid_pos b
  obtain ⟨s, hs, hsγ⟩ : ∃ s ∈ Ioo 0 τ, γ s ≤ r := by
    obtain ⟨s, hs, hs'⟩ := ((((hγc.tendsto 0).eventually
      (eventually_lt_nhds (show γ 0 < r by rwa [hγ0]))).filter_mono
        (nhdsWithin_le_nhds (s := Ioi 0))).and (Ioo_mem_nhdsGT hτ)).exists
    exact ⟨s, hs', hs.le⟩
  have hsμ := hτμ s (Ioo_subset_Ico_self hs)
  have hc1 : (halfLineMk s).1 0 = s := halfLineCoord_mk_of_nonneg hs.1.le
  -- the slice lies in the interior
  choose j hj using fun z : L => show c (halfLineMk s, z) ∈ range ι by
    rw [hr]
    exact ((hc _).isInteriorPoint_iff (by simp)).1
      (isInteriorPoint_of_halfLineCoord_pos (hc1.symm ▸ hs.1 : 0 < (halfLineMk s).1 0))
  have hgj : ∀ z, g (ι (j z)) = γ s := fun z => by rw [hj, hγ, halfLineCoord_mk_of_nonneg hs.1.le]
  have hrlt : γ s < 1 := hgj y₀ ▸ (hmem (j y₀)).2
  set a := endCoord (γ s)
  have hγpos : 0 < γ s := hgj y₀ ▸ (hmem (j y₀)).1
  have hlev : ∀ u, endCoord (g (ι u)) = a → ∃ z, c (halfLineMk s, z) = ι u := fun u hu => by
    have hgu : g (ι u) = γ s := by
      rw [← BordismB.sigmoid_endCoord (hmem u), hu, BordismB.sigmoid_endCoord ⟨hγpos, hrlt⟩]
    obtain ⟨p, hp, hpu⟩ := not_not.1 fun hn : ι u ∉ c '' {p | halfLineCoord p.1 < η} =>
      (hsμ.trans_le (min_le_left μ s₁)).not_ge (hgu ▸ hμle (ι u) hn)
    rw [← hpu, hγ] at hgu
    refine ⟨p.2, ?_⟩
    rw [← hγm.injOn ⟨halfLineCoord_nonneg _, hp.le⟩ ⟨hs.1.le, (hs.2.trans_le hτη).le⟩ hgu,
      halfLineMk_coord]
    exact hpu
  have hline : ∀ (t : ℝ) z, 0 < t → MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1))
      (fun q : ℝ × L => c (halfLineMk q.1, q.2)) (t, z) := fun t z ht =>
    ((hc _).mdifferentiableAt (by simp)).comp (t, z)
      (((hasMFDerivAt_halfLineMk ht).mdifferentiableAt.comp (t, z) mdifferentiableAt_fst).prodMk
        mdifferentiableAt_snd)
  have hjd : ContMDiff (𝓡 m) (𝓡 (m + 1)) ∞ j := fun z => by
    have hfun : ι ∘ j = fun z => c (halfLineMk s, z) := funext hj
    have hjc : Continuous j := he.isInducing.continuous_iff.2
      (hfun ▸ hc.contMDiff.continuous.comp (Continuous.prodMk_right _))
    have h1 : ContMDiffAt (𝓡 m) (𝓡∂ (m + 1)) ∞ (fun z => c (halfLineMk s, z)) z :=
      (hc.contMDiff _).comp z (contMDiffAt_const.prodMk contMDiffAt_id)
    refine (((hι (j z)).localInverse_contMDiffAt).comp_of_eq h1
      (hj z).symm).congr_of_eventuallyEq ?_
    filter_upwards [(hjc.tendsto z).eventually
      ((hι (j z)).localInverse_eventuallyEq_left)] with w hw
    rw [comp_apply, ← hj w]
    exact hw.symm
  -- collar coordinates in the interior
  set ρ : U → ℝ × L := Manifold.collarCoord c id ∘ ι
  have hρj : ∀ z, ρ (j z) = (s, z) := fun z => by
    simp [ρ, hj, Manifold.collarCoord_apply hi, halfLineCoord_mk_of_nonneg hs.1.le]
  have hρd : ∀ z, MDifferentiableAt (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ (j z) := fun z => by
    refine MDifferentiableAt.comp (j z) ?_ ((hι _).mdifferentiableAt (by simp))
    rw [hj]
    have h1 := (Manifold.isLocalDiffeomorphAt_invFun hc hi (halfLineMk s, z)).mdifferentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)
    exact (((hasMFDerivAt_halfLineCoord _).mdifferentiableAt.comp _ mdifferentiableAt_fst).comp _
      h1).prodMk (mdifferentiableAt_snd.comp _ h1)
  have hρ : ∀ z, ∀ᶠ v in 𝓝 (j z),
      c (halfLineMk (ρ v).1, (ρ v).2) = ι v ∧ g (ι v) = γ (ρ v).1 := fun z => by
    filter_upwards [(hc.isOpenMap.isOpen_range.preimage he.continuous).mem_nhds
      ⟨(halfLineMk s, z), (hj z).symm⟩] with v hv
    obtain ⟨p, hp⟩ := hv
    simp only [ρ, comp_apply, ← hp, Manifold.collarCoord_apply hi, id, halfLineMk_coord, hγ,
      and_self]
  have hsec : IsLevelSection (m := m) X (fun u => endCoord (g (ι u)) - a) j := by
    refine ⟨⟨hsm.sub contMDiff_const, fun u hu => ?_⟩, hjd, fun z w e => ?_, fun z v w e => ?_,
      ?_⟩
    · obtain ⟨z, hz⟩ := hlev u (sub_eq_zero.1 hu)
      have hu' := hX u (by
        rw [← hz, hγ, halfLineCoord_mk_of_nonneg hs.1.le]
        exact hsμ.trans_le (min_le_right μ s₁))
      rw [differential] at hu' ⊢
      rw [show (fun v => endCoord (g (ι v)) - a) = (fun v => endCoord (g (ι v))) - fun _ => a
        from rfl, mfderiv_sub (hsm.mdifferentiableAt (by simp)) mdifferentiableAt_const,
        mfderiv_const]
      exact (congrArg (0 < ·) (sub_zero _)).mpr hu'
    · have h2 := congrArg ρ e
      rw [hρj, hρj] at h2
      exact congrArg Prod.snd h2
    · have h1 := mfderiv_comp z (hρd z) (hjd.mdifferentiableAt (by simp))
      rw [show ρ ∘ j = fun z => (s, z) from funext hρj, mfderiv_prod_right] at h1
      have h2 := congrArg (mfderiv (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ (j z)) e
      exact congrArg Prod.snd ((DFunLike.congr_fun h1 v).trans
        (h2.trans (DFunLike.congr_fun h1 w).symm))
    · ext u
      refine ⟨?_, fun hu => ?_⟩
      · rintro ⟨z, rfl⟩
        simp [hgj, a]
      · obtain ⟨z, hz⟩ := hlev u (sub_eq_zero.1 hu)
        exact ⟨z, he.injective ((hj z).trans hz)⟩
  refine ⟨a, j, ?_, hsec, fun z => ?_⟩
  · exact (Real.sigmoid_le_iff).1 (by rw [BordismB.sigmoid_endCoord ⟨hγpos, hrlt⟩]; exact hsγ)
  have h0 : orbitMap φ j (0, z) = j z := hφ.map_zero _
  have hΦd := (hsec.contMDiff_orbitMap hφ (0, z)).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  set D : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin m) :=
    mfderiv (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ (j z)
  set α : ℝ := (D (X (j z))).1
  have hα : 0 < α := by
    have hpos := hX (j z) (hgj z ▸ hsμ.trans_le (min_le_right _ _))
    set G : ℝ → ℝ := fun t => endCoord (γ t)
    have hγd := ((hasDerivWithinAt_halfLine hgc hs.1.le y₀).hasDerivAt (Ici_mem_nhds hs.1))
    have hGd : DifferentiableAt ℝ G s :=
      ((contDiffOn_endCoord.contDiffAt (isOpen_Ioo.mem_nhds ⟨hγpos, hrlt⟩)).differentiableAt
        (by simp)).comp s hγd.differentiableAt
    have hG' : 0 ≤ deriv G s := by
      obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1
        (((hγc.tendsto s).eventually (Ioo_mem_nhds hγpos hrlt)).and
          (Ioo_mem_nhds hs.1 (hs.2.trans_le hτη)))
      rw [← derivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hε)]
      refine MonotoneOn.derivWithin_nonneg fun t ht t' ht' htt => ?_
      obtain ⟨h1, h2⟩ := hεs (show dist t s < ε from ht)
      obtain ⟨h1', h2'⟩ := hεs (show dist t' s < ε from ht')
      refine (Real.sigmoid_le_iff).1 ?_
      rw [BordismB.sigmoid_endCoord h1, BordismB.sigmoid_endCoord h1']
      exact hγm.monotoneOn (Ioo_subset_Icc_self h2) (Ioo_subset_Icc_self h2') htt
    have hev : (fun v => endCoord (g (ι v))) =ᶠ[𝓝 (j z)] (G ∘ Prod.fst) ∘ ρ :=
      (hρ z).mono fun v hv => congrArg endCoord hv.2
    have hGm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) G (ρ (j z)).1 := by
      rw [hρj]
      exact hGd.mdifferentiableAt
    rw [differential, hev.mfderiv_eq, mfderiv_comp (j z)
      (hGm.comp (ρ (j z)) mdifferentiableAt_fst) (hρd z),
      mfderiv_comp (ρ (j z)) hGm mdifferentiableAt_fst, mfderiv_fst] at hpos
    have hpos' : 0 < fderiv ℝ G s α := by
      rw [← mfderiv_eq_fderiv]
      rw [hρj] at hpos
      exact hpos
    rw [fderiv_eq_smul_deriv, smul_eq_mul] at hpos'
    exact (pos_iff_pos_of_mul_pos hpos').2 (lt_of_le_of_ne hG' fun e => by
      rw [← e, mul_zero] at hpos'
      exact lt_irrefl _ hpos')
  -- in collar coordinates, after a change of the speed, the differential is unipotent
  set β : EuclideanSpace ℝ (Fin m) := α⁻¹ • (D (X (j z))).2
  set σ : ℝ × L → ℝ × L := Prod.map (fun t => α⁻¹ * t) id
  have hσ0 : σ (0, z) = (0, z) := by simp [σ]
  have hσd : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) σ (0, z)
      ((α⁻¹ • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ
        (EuclideanSpace ℝ (Fin m)))) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => α⁻¹ * t) 0
        (α⁻¹ • ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id (0 : ℝ)).const_smul α⁻¹).hasMFDerivAt
    have h := HasMFDerivAt.prodMap (p := ((0 : ℝ), z)) h1 (hasMFDerivAt_id (I := 𝓡 m) z)
    rw [h1.mfderiv, mfderiv_id] at h
    exact h
  have hρΦ : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ((ρ ∘ orbitMap φ j) ∘ σ)
      (0, z) ((ContinuousLinearMap.id ℝ (ℝ × EuclideanSpace ℝ (Fin m)) +
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m))).smulRight ((0 : ℝ), β) :) :
        ℝ × EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin m)) := by
    have hd1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) (ρ ∘ orbitMap φ j)
        (σ (0, z)) := by
      rw [hσ0]
      exact MDifferentiableAt.comp _ (h0 ▸ hρd z) hΦd
    refine (hd1.hasMFDerivAt.comp _ hσd).congr_mfderiv (ContinuousLinearMap.ext ?_)
    rintro ⟨t, w⟩
    show differential (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) (ρ ∘ orbitMap φ j) (σ (0, z))
      (α⁻¹ * t, w) = ((t, w) + t • ((0 : ℝ), β) : ℝ × EuclideanSpace ℝ (Fin m))
    rw [hσ0, differential, mfderiv_comp (0, z) (h0 ▸ hρd z) hΦd]
    show differential (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ρ (orbitMap φ j (0, z))
      (differential (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 (m + 1)) (orbitMap φ j) (0, z) (α⁻¹ * t, w)) = _
    rw [hsec.mfderiv_orbitMap hφ, h0]
    show D ((α⁻¹ * t) • X (j z) + differential (𝓡 m) (𝓡 (m + 1)) j z w) = _
    have h1 := mfderiv_comp z (hρd z) (hjd.mdifferentiableAt (by simp))
    rw [show ρ ∘ j = fun z => (s, z) from funext hρj, mfderiv_prod_right] at h1
    have h2 : D (differential (𝓡 m) (𝓡 (m + 1)) j z w) = ((0 : ℝ), w) :=
      (DFunLike.congr_fun h1.symm w :)
    rw [map_add, map_smul, h2]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero]
      show α⁻¹ * t * α = t
      field_simp
    · simp only [Prod.snd_add, Prod.smul_snd, β, smul_smul]
      rw [mul_comm t, add_comm]
  have hL : ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m))).smulRight ((0 : ℝ), β)).comp
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m))).smulRight ((0 : ℝ), β)) = 0 :=
    ContinuousLinearMap.ext fun v => by simp
  have hρσo : (lineOrientation.prod oL).PreservesAt (lineOrientation.prod oL)
      ((ρ ∘ orbitMap φ j) ∘ σ) (0, z) := by
    refine Manifold.Orientation.preservesAt_of_hasMFDerivAt_id_add _ _ hL hρΦ ?_
    show ((lineOrientation.prod oL).toFun (ρ (orbitMap φ j (σ (0, z)))) :) = _
    rw [hσ0, h0, hρj, Manifold.Orientation.prod_toFun, Manifold.Orientation.prod_toFun]
    rfl
  have hσo : (lineOrientation.prod oL).PreservesAt (lineOrientation.prod oL) σ (0, z) :=
    Manifold.Orientation.PreservesAt.prodMap
      (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos
        (((hasDerivAt_id (0 : ℝ)).const_mul α⁻¹)) (by simpa using inv_pos.2 hα) _)
      (Manifold.Orientation.preservesAt_id _ _)
      (((hasDerivAt_id (0 : ℝ)).const_mul α⁻¹).differentiableAt.mdifferentiableAt)
      mdifferentiableAt_id
  have hΦo : (lineOrientation.prod oL).PreservesAt (lineOrientation.prod oL) (ρ ∘ orbitMap φ j)
      (0, z) := by
    have h := hσo.of_comp_right hρσo (by rw [hσ0]; exact MDifferentiableAt.comp _ (h0 ▸ hρd z) hΦd)
      hσd.mdifferentiableAt
    rwa [hσ0] at h
  have hev : (fun q : ℝ × L => c (halfLineMk q.1, q.2)) ∘ (ρ ∘ orbitMap φ j) =ᶠ[𝓝 (0, z)]
      ι ∘ orbitMap φ j := by
    have ht := (hsec.contMDiff_orbitMap hφ).continuous.tendsto ((0 : ℝ), z)
    rw [h0] at ht
    exact (ht.eventually (hρ z)).mono fun q hq => hq.1
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := ι) (hoU _) ?_
    ((hι _).mdifferentiableAt (by simp)) hΦd
  refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ hev
  have hps : (ρ ∘ orbitMap φ j) (0, z) = (s, z) := by rw [comp_apply, h0, hρj]
  refine Manifold.Orientation.PreservesAt.comp (g := fun q : ℝ × L => c (halfLineMk q.1, q.2))
    (o' := lineOrientation.prod oL) ?_ hΦo (hps ▸ hline s z hs.1)
    (MDifferentiableAt.comp _ (h0 ▸ hρd z) hΦd)
  rw [hps]
  refine Manifold.Orientation.PreservesAt.comp (g := c)
    (f := Prod.map halfLineMk id) (preservesAt_of_bottom hc hc₀ hbot hb hoc _)
    (Manifold.Orientation.PreservesAt.prodMap ?_ (Manifold.Orientation.preservesAt_id _ _)
      (hasMFDerivAt_halfLineMk hs.1).mdifferentiableAt mdifferentiableAt_id)
    ((hc _).mdifferentiableAt (by simp))
    ((hasMFDerivAt_halfLineMk hs.1).mdifferentiableAt.prodMap mdifferentiableAt_id)
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := halfLineCoord)
    (FurtherProofs.DInvariant.Manifold.preservesAt_halfLineCoord _) ?_
      (hasMFDerivAt_halfLineCoord _).mdifferentiableAt
    (hasMFDerivAt_halfLineMk hs.1).mdifferentiableAt
  refine (Manifold.Orientation.preservesAt_id lineOrientation s).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs.1] with t ht
  exact (halfLineCoord_mk_of_nonneg (le_of_lt ht)).symm

end HandleCalculus

end
