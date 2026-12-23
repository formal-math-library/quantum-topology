/-
Discs on one side of a glued sphere.
-/
import Canon.Lemmas.FurtherProofs.TightWeb.Disc
import Canon.Lemmas.FurtherProofs.TightWeb.GluingSymm
import Canon.Lemmas.FurtherProofs.TightWeb.Transverse

/-!
# Discs on one side of the glued sphere

A disc of a smooth sphere that meets the glued sphere in its rim, transversely, comes from a disc
outside one of the two spheres round the old vertices.  When the old web is tight the rim does not
separate the points of the web on the glued sphere.

## Main results

* `FurtherProofs.TightWeb.IsGluing.joinedIn_of_disc`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

variable {N N' : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace Space N]
  [TopologicalSpace N'] [ChartedSpace Space N'] {K V : Set N} {K' V' : Set N'}
  {b : Bool → Space → N} {A : Space ≃ₗᵢ[ℝ] Space} {q : N → N'}

omit [T2Space N] in
/-- The shell round the first vertex is a part of the new manifold. -/
theorem IsGluing.exists_shellChart (h : IsGluing K V K' V' b A q) :
    ∃ τ : OpenPartialHomeomorph Space N', ContMDiffOn (𝓡 3) (𝓡 3) ∞ τ τ.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ τ.symm τ.target ∧
      τ.source = {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2} ∧ (∀ z, τ z = q (b false z)) ∧
      ∀ ρ ∈ Ioo (1 / 2 : ℝ) 2, ∀ z ∈ τ.source, τ z ∈ q '' (b false '' sphere 0 ρ) ↔ ‖z‖ = ρ := by
  have hout : ∀ z ∈ {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2}, b false z ∈ outside b := fun z hz =>
    (h.mem_outside_iff _ _).2 hz.1
  have hinj : InjOn (q ∘ b false) ({z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2}) := fun z hz w hw hzw => by
    obtain e | ⟨v, -, ⟨-, e⟩ | ⟨-, e⟩⟩ := (h.eq_iff _ (hout z hz) _ (hout w hw)).1 hzw
    · exact h.injective false e
    · exact absurd e (h.ne _ _)
    · exact absurd e (h.ne _ _)
  have hloc : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (q ∘ b false) ({z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2}) :=
    fun z => by
      have hz0 : z.1 ∈ ({0}ᶜ : Set Space) := fun e => by
        have := z.2.1
        rw [mem_singleton_iff.1 e, norm_zero] at this
        norm_num at this
      exact ((h.isConeChart false).isLocalDiffeomorphOn ⟨z, hz0⟩).comp (K := 𝓡 3) (P := N')
        (h.isLocalDiffeomorphOn ⟨_, hout z z.2⟩)
  let τ := IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn' hloc hinj
    (isOpen_Ioo.preimage continuous_norm)
  refine ⟨τ.toOpenPartialHomeomorph, τ.contMDiffOn_toFun, τ.contMDiffOn_invFun, rfl, fun _ => rfl,
    fun ρ hρ z hz => ⟨?_, fun hzρ => ⟨_, ⟨z, mem_sphere_zero_iff_norm.2 hzρ, rfl⟩, rfl⟩⟩⟩
  rintro ⟨_, ⟨w, hw, rfl⟩, hwz⟩
  rw [mem_sphere_zero_iff_norm] at hw
  exact hinj (show ‖w‖ ∈ Ioo (1 / 2 : ℝ) 2 from hw ▸ hρ) hz hwz ▸ hw

omit [T2Space N] in
/-- Near its rim a disc that meets a glued sphere in its rim is on one side of the sphere. -/
theorem IsGluing.exists_side (h : IsGluing K V K' V' b A q) {ρ : ℝ} (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 2)
    {φ : Port.planeDisc → N'} (hφ : Continuous φ)
    (hrim : ∀ p, φ p ∈ q '' (b false '' sphere 0 ρ) ↔ ‖p.1‖ = 1) :
    ∃ δ < 1, (∀ p, δ < ‖p.1‖ → ‖p.1‖ < 1 → ∃ z, ‖z‖ ∈ Ioo ρ 2 ∧ φ p = q (b false z)) ∨
      ∀ p, δ < ‖p.1‖ → ‖p.1‖ < 1 → ∃ z, ‖z‖ ∈ Ioo (1 / 2) ρ ∧ φ p = q (b false z) := by
  obtain ⟨τ, -, -, hτs, hτ, -⟩ := h.exists_shellChart
  have : CompactSpace Port.planeDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  -- the disc is in the shell near its rim
  obtain ⟨δ, hδ0, hδ, hδτ⟩ : ∃ δ ≥ (0 : ℝ), δ < 1 ∧
      ∀ p : Port.planeDisc, δ < ‖p.1‖ → φ p ∈ τ.target := by
    have hC : IsCompact (φ ⁻¹' τ.target)ᶜ := (τ.open_target.preimage hφ).isClosed_compl.isCompact
    rcases (φ ⁻¹' τ.target)ᶜ.eq_empty_or_nonempty with he | hne
    · exact ⟨0, le_rfl, one_pos, fun p _ => not_not.1 fun h => (he.subset h : p ∈ (∅ : Set _))⟩
    · obtain ⟨p₀, hp₀, hmax⟩ := hC.exists_isMaxOn hne (f := fun p => ‖p.1‖) (by fun_prop)
      refine ⟨‖p₀.1‖, norm_nonneg _, (mem_closedBall_zero_iff.1 p₀.2).lt_of_ne fun h1 => hp₀ ?_,
        fun p hp => not_not.1 fun hpC => (hmax hpC).not_gt hp⟩
      obtain ⟨_, ⟨z, hz, rfl⟩, hzφ⟩ := (hrim p₀).2 h1
      rw [mem_preimage, ← hzφ, ← hτ]
      refine τ.map_source ?_
      rw [hτs, mem_ofPred_eq, mem_sphere_zero_iff_norm.1 hz]
      exact hρ
  set P : Set Port.planeDisc := {p | ‖p.1‖ ∈ Ioo δ 1}
  have hP : IsPreconnected P := by
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    have := (Port.isPathConnected_shell hδ0 hδ (isPathConnected_singleton (0 : ℝ))
      ).isConnected.isPreconnected.image Prod.fst continuous_fst.continuousOn
    convert this using 1
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, 0), ⟨hp, rfl⟩, rfl⟩
    · rintro ⟨p, ⟨hp, -⟩, rfl⟩
      exact ⟨⟨p.1, mem_closedBall_zero_iff.2 hp.2.le⟩, hp, rfl⟩
  have hR : ContinuousOn (fun p => ‖τ.symm (φ p)‖) P := continuous_norm.comp_continuousOn
    (τ.continuousOn_symm.comp hφ.continuousOn fun p hp => hδτ p hp.1)
  have hne : ∀ p ∈ P, ‖τ.symm (φ p)‖ ≠ ρ := fun p hp h => hp.2.ne ((hrim p).1
    ⟨_, ⟨_, mem_sphere_zero_iff_norm.2 h, rfl⟩, by rw [← hτ, τ.right_inv (hδτ p hp.1)]⟩)
  have hz : ∀ p ∈ P, ‖τ.symm (φ p)‖ ∈ Ioo (1 / 2 : ℝ) 2 ∧ φ p = q (b false (τ.symm (φ p))) :=
    fun p hp => ⟨hτs.subset (τ.map_target (hδτ p hp.1)), by
      rw [← hτ, τ.right_inv (hδτ p hp.1)]⟩
  refine ⟨δ, hδ, ?_⟩
  by_cases hall : ∀ p ∈ P, ρ < ‖τ.symm (φ p)‖
  · exact Or.inl fun p h1 h2 => ⟨_, ⟨hall p ⟨h1, h2⟩, (hz p ⟨h1, h2⟩).1.2⟩, (hz p ⟨h1, h2⟩).2⟩
  · push Not at hall
    obtain ⟨p₀, hp₀, hlt⟩ := hall
    refine Or.inr fun p h1 h2 => ⟨_, ⟨(hz p ⟨h1, h2⟩).1.1, not_le.1 fun hge => ?_⟩,
      (hz p ⟨h1, h2⟩).2⟩
    obtain ⟨r, hr, hrρ⟩ := hP.intermediate_value hp₀ ⟨h1, h2⟩ hR ⟨hlt, hge⟩
    exact hne r hr hrρ

omit [T2Space N] in
/-- A disc that is outside a glued sphere near its rim misses a shell inside the sphere. -/
theorem IsGluing.exists_shell (h : IsGluing K V K' V' b A q) [T2Space N'] {ρ : ℝ}
    (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 2) {φ : Port.planeDisc → N'} (hφ : Continuous φ)
    (hrim : ∀ p, φ p ∈ q '' (b false '' sphere 0 ρ) ↔ ‖p.1‖ = 1) {δ : ℝ} (hδ : δ < 1)
    (hside : ∀ p, δ < ‖p.1‖ → ‖p.1‖ < 1 → ∃ z, ‖z‖ ∈ Ioo ρ 2 ∧ φ p = q (b false z)) :
    ∃ ρ' ∈ Ioo (1 / 2) ρ, ∀ p z, ‖z‖ ∈ Ico ρ' ρ → φ p ≠ q (b false z) := by
  obtain ⟨τ, -, -, hτs, hτ, -⟩ := h.exists_shellChart
  have : CompactSpace Port.planeDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  obtain ⟨ρ₀, hρ₀⟩ := exists_between hρ.1
  set C : Set Space := {z | ‖z‖ ∈ Icc ρ₀ ρ}
  have hCs : C ⊆ τ.source := fun z hz => hτs.superset ⟨hρ₀.1.trans_le hz.1, hz.2.trans_lt hρ.2⟩
  have hC : IsCompact C := (isCompact_closedBall (0 : Space) ρ).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) fun z hz => mem_closedBall_zero_iff.2 hz.2
  set E : Set N' := φ '' {p | ‖p.1‖ ≤ δ} ∩ τ '' C
  have hE : IsCompact E := ((isClosed_le (by fun_prop) continuous_const).isCompact.image hφ).inter
    (hC.image_of_continuousOn (τ.continuousOn.mono hCs))
  have hEC : ∀ y ∈ E, τ.symm y ∈ C := by
    rintro _ ⟨-, z, hz, rfl⟩
    rwa [τ.left_inv (hCs hz)]
  have hR : ContinuousOn (fun y => ‖τ.symm y‖) E := continuous_norm.comp_continuousOn
    (τ.continuousOn_symm.mono (by
      rintro _ ⟨-, z, hz, rfl⟩
      exact τ.map_source (hCs hz)))
  -- the points of the disc far from its rim stay away from the sphere
  have hlt : ∀ y ∈ E, ‖τ.symm y‖ < ρ := fun y hy => (hEC y hy).2.lt_of_ne fun hyρ => by
    obtain ⟨⟨p, hp, rfl⟩, z, hz, hzp⟩ := hy
    refine (hp.trans_lt hδ).ne ((hrim p).1 ⟨_, ⟨z, mem_sphere_zero_iff_norm.2 ?_, rfl⟩, ?_⟩)
    · rwa [← hzp, τ.left_inv (hCs hz)] at hyρ
    · rw [← hτ, hzp]
  obtain ⟨ρ', h₀, h₁, hρE⟩ : ∃ ρ' ≥ ρ₀, ρ' < ρ ∧ ∀ y ∈ E, ‖τ.symm y‖ < ρ' := by
    rcases E.eq_empty_or_nonempty with he | hne
    · exact ⟨ρ₀, le_rfl, hρ₀.2, fun y hy => absurd (he.subset hy) (notMem_empty y)⟩
    · obtain ⟨y₀, hy₀, hmax⟩ := hE.exists_isMaxOn hne hR
      obtain ⟨ρ', h1, h2⟩ := exists_between (max_lt hρ₀.2 (hlt y₀ hy₀))
      exact ⟨ρ', (le_max_left _ _).trans h1.le, h2, fun y hy =>
        (hmax hy).trans_lt ((le_max_right _ _).trans_lt h1)⟩
  have hinj : ∀ z w, ‖z‖ ∈ Ico ρ' ρ → ‖w‖ ∈ Ico ρ 2 → q (b false z) ≠ q (b false w) := by
    intro z w hz hw hzw
    rw [← hτ, ← hτ] at hzw
    have := τ.injOn (hτs.superset ⟨hρ₀.1.trans_le (h₀.trans hz.1), hz.2.trans hρ.2⟩)
      (hτs.superset ⟨hρ.1.trans_le hw.1, hw.2⟩) hzw
    exact absurd hw.1 (not_le.2 (this ▸ hz.2))
  refine ⟨ρ', ⟨hρ₀.1.trans_le h₀, h₁⟩, fun p z hz hpz => ?_⟩
  rcases (mem_closedBall_zero_iff.1 p.2).lt_or_eq with h1 | h1
  · rcases le_or_gt ‖p.1‖ δ with h2 | h2
    · have hzC : z ∈ C := ⟨h₀.trans hz.1, hz.2.le⟩
      have := hρE (φ p) ⟨⟨p, h2, rfl⟩, z, hzC, by rw [hτ, hpz]⟩
      rw [hpz, ← hτ, τ.left_inv (hCs hzC)] at this
      exact this.not_ge hz.1
    · obtain ⟨w, hw, hpw⟩ := hside p h2 h1
      exact hinj z w hz ⟨hw.1.le, hw.2⟩ (hpz.symm.trans hpw)
  · obtain ⟨_, ⟨w, hw, rfl⟩, hpw⟩ := (hrim p).2 h1
    exact hinj z w hz ⟨(mem_sphere_zero_iff_norm.1 hw).ge, mem_sphere_zero_iff_norm.1 hw ▸ hρ.2⟩
      (hpz.symm.trans hpw.symm)

omit [T2Space N] in
/-- Every point of the disc has a neighbourhood in which the sphere, off the shell inside the glued
sphere, is the disc. -/
theorem IsGluing.exists_nhds (h : IsGluing K V K' V' b A q) [T2Space N'] {ρ : ℝ}
    (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 2) {Z : Set N'} (hZ : Nonempty (Z ≃ₜ sphere (0 : Space) 1))
    {φ : Port.planeDisc → N'} (hφ : IsEmbedding φ) (hφZ : range φ ⊆ Z)
    (hrim : ∀ p, φ p ∈ q '' (b false '' sphere 0 ρ) ↔ ‖p.1‖ = 1)
    (htr : ∀ p : Port.planeDisc, ‖p.1‖ = 1 →
      AreTransverseAt (q '' (b false '' sphere 0 ρ)) Z (φ p)) {ρ' : ℝ} (hρ' : ρ' ∈ Ioo (1 / 2) ρ)
    (hshell : ∀ p z, ‖z‖ ∈ Ico ρ' ρ → φ p ≠ q (b false z)) (p : Port.planeDisc) :
    ∃ W, IsOpen W ∧ φ p ∈ W ∧
      ∀ y ∈ Z ∩ W, (∀ z, ‖z‖ ∈ Ico ρ' ρ → y ≠ q (b false z)) → y ∈ range φ := by
  obtain ⟨O, hO, hZO⟩ := exists_isOpen_disc hZ hφ hφZ
  have : CompactSpace Port.planeDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  rcases (mem_closedBall_zero_iff.1 p.2).lt_or_eq with hp | hp
  · exact ⟨O, hO, (hZO.superset ⟨p, hp, rfl⟩).2, fun y hy _ =>
      image_subset_range _ _ (hZO.subset hy)⟩
  obtain ⟨τ, -, -, hτs, hτ, hτS⟩ := h.exists_shellChart
  obtain ⟨_, ⟨z₀, hz₀, rfl⟩, hz₀p⟩ := (hrim p).2 hp
  have hz₀ρ : ‖z₀‖ = ρ := mem_sphere_zero_iff_norm.1 hz₀
  rw [← hτ] at hz₀p
  set C : Set Space := {z | ‖z‖ ∈ Ioo ρ' 2}
  have hCs : C ⊆ τ.source := fun z hz => hτs.superset ⟨hρ'.1.trans hz.1, hz.2⟩
  have hC : IsOpen (τ '' C) := τ.isOpen_image_of_subset_source
    (isOpen_Ioo.preimage continuous_norm) hCs
  have hz₀C : z₀ ∈ C := ⟨hz₀ρ ▸ hρ'.2, hz₀ρ ▸ hρ.2⟩
  have hDS : Z ∩ O = range φ \ q '' (b false '' sphere 0 ρ) := by
    rw [hZO]
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mem_range_self p, fun h => hp.ne ((hrim p).1 h)⟩
    · rintro ⟨⟨p, rfl⟩, hy⟩
      exact ⟨p, (mem_closedBall_zero_iff.1 p.2).lt_of_ne fun h => hy ((hrim p).2 h), rfl⟩
  obtain ⟨W, hW, hpW, hWφ⟩ := (htr p hp).exists_subset (R := fun y => ‖τ.symm y‖) (ρ := ρ) hC
    (hz₀p ▸ mem_image_of_mem τ hz₀C)
    (continuous_norm.comp_continuousOn (τ.continuousOn_symm.mono (by
      rintro _ ⟨z, hz, rfl⟩
      exact τ.map_source (hCs hz)))) (by
      rintro _ ⟨z, hz, rfl⟩
      rw [τ.left_inv (hCs hz), hτS ρ hρ z (hCs hz)]) (by
      have hlim : Filter.Tendsto (fun t : ℝ => t • z₀) (𝓝[<] 1) (𝓝 z₀) :=
        ((by fun_prop : Continuous fun t : ℝ => t • z₀).tendsto' 1 z₀ (one_smul _ _)).mono_left
          nhdsWithin_le_nhds
      rw [← hz₀p]
      refine mem_closure_of_tendsto ((τ.continuousAt (hCs hz₀C)).tendsto.comp hlim) ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ),
        hlim.eventually_mem (τ.open_source.mem_nhds (hCs hz₀C))] with t ht hts
      change ‖τ.symm (τ (t • z₀))‖ < ρ
      rw [τ.left_inv hts, norm_smul, hz₀ρ, Real.norm_of_nonneg ht.1.le]
      exact mul_lt_of_lt_one_left (by linarith [hρ.1]) ht.2)
    (isCompact_range hφ.continuous).isClosed hO hDS (by
      rw [← hDS, hZO]
      refine image_closure_subset_closure_image hφ.continuous ⟨p, closure_subtype.2 ?_, rfl⟩
      have hball : Subtype.val '' {p : Port.planeDisc | ‖p.1‖ < 1} = ball 0 1 := by
        ext x
        exact ⟨fun ⟨p, hp, hpx⟩ => hpx ▸ mem_ball_zero_iff.2 hp, fun hx =>
          ⟨⟨x, ball_subset_closedBall hx⟩, mem_ball_zero_iff.1 hx, rfl⟩⟩
      rw [hball, closure_ball _ one_ne_zero]
      exact p.2) (by
      rintro _ ⟨⟨p', hp'⟩, z, hz, rfl⟩
      rw [τ.left_inv (hCs hz)]
      exact not_lt.1 fun hlt => hshell p' z ⟨hz.1.le, hlt⟩ (hp'.trans (hτ z)))
  refine ⟨W ∩ τ '' C, hW.inter hC, ⟨hpW, hz₀p ▸ mem_image_of_mem τ hz₀C⟩, ?_⟩
  rintro _ ⟨hyZ, hyW, z, hz, rfl⟩ hy
  refine hWφ _ ⟨hyZ, hyW⟩ ?_
  rw [τ.left_inv (hCs hz)]
  exact not_lt.1 fun hlt => hy z ⟨hz.1.le, hlt⟩ (hτ z)

/-- A disc that is outside a glued sphere near its rim does not separate the points of the web on
the glued sphere, when the old web is tight. -/
theorem IsGluing.joinedIn_of_disc_outside [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] [T2Space N']
    (h : IsGluing K V K' V' b A q) (hK : IsClosed K) (ht : IsTight K V) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 2) {Z : Set N'} (hZ : Port.IsLevelSphere Z) {φ : Port.planeDisc → N'}
    (hφ : IsEmbedding φ) (hφZ : range φ ⊆ Z) (hφK : Disjoint (range φ) K')
    (hrim : ∀ p, φ p ∈ q '' (b false '' sphere 0 ρ) ↔ ‖p.1‖ = 1)
    (htr : ∀ p : Port.planeDisc, ‖p.1‖ = 1 →
      AreTransverseAt (q '' (b false '' sphere 0 ρ)) Z (φ p)) {δ : ℝ} (hδ : δ < 1)
    (hside : ∀ p, δ < ‖p.1‖ → ‖p.1‖ < 1 → ∃ z, ‖z‖ ∈ Ioo ρ 2 ∧ φ p = q (b false z)) {u v : Space}
    (hu : u ∈ tripod ∩ sphere 0 ρ) (hv : v ∈ tripod ∩ sphere 0 ρ) :
    JoinedIn (sphere 0 ρ \ (fun x => q (b false x)) ⁻¹' range φ) u v := by
  have : CompactSpace Port.planeDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  obtain ⟨ρ', hρ', hshell⟩ := h.exists_shell hρ hφ.continuous hrim hδ hside
  choose W hW hφW hWφ using h.exists_nhds hρ hZ.nonempty_homeomorph hφ hφZ hrim htr hρ' hshell
  obtain ⟨-, U, f, hU, hf, hr, hZU⟩ := hZ
  -- lift the disc
  obtain ⟨Q, hQ, hQ', hQs, hQt, hQo, hQq⟩ := h.exists_complementMap ⟨hρ'.1, hρ'.2.trans hρ.2⟩
  have hbQ : ∀ z, b false z ∈ Q.source ↔ ρ' < ‖z‖ := fun z => by
    rw [hQs, mem_compl_iff, mem_union, not_or, (h.injective false).mem_set_image,
      mem_closedBall_zero_iff, not_le]
    exact and_iff_left fun ⟨y, _, e⟩ => h.ne z y e.symm
  have hφt : ∀ p, φ p ∈ Q.target := fun p => by
    rw [hQt]
    rintro ⟨_, ⟨z, hz, rfl⟩, hzp⟩
    rw [mem_sphere_zero_iff_norm] at hz
    exact hshell p z ⟨hz.ge, hz ▸ hρ'.2⟩ hzp.symm
  set ψ : Port.planeDisc → N := fun p => Q.symm (φ p)
  have hQψ : ∀ p, Q (ψ p) = φ p := fun p => Q.right_inv (hφt p)
  have hψs : ∀ p, ψ p ∈ Q.source := fun p => Q.map_target (hφt p)
  have hψ : IsEmbedding ψ := ((Q.continuousOn_symm.comp_continuous hφ.continuous
    hφt).isClosedEmbedding fun p p' hp => hφ.injective (by
      rw [← hQψ, ← hQψ]; exact congrArg Q hp)).isEmbedding
  have hlift : ∀ z, ρ' < ‖z‖ → ∀ p, φ p = q (b false z) → ψ p = b false z := fun z hz p hp => by
    change Q.symm (φ p) = _
    rw [hp, ← hQq, Q.left_inv ((hbQ z).2 hz)]
  set O : Set N := Q.source ∩ Q ⁻¹' (U ∩ ⋃ p, W p)
  have hO : IsOpen O := Q.isOpen_inter_preimage (hU.inter (isOpen_iUnion hW))
  have hG : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f ∘ Q) O :=
    hf.comp (hQ.mono inter_subset_left) fun x hx => hx.2.1
  have hφU : ∀ p, φ p ∈ U ∧ f (φ p) = 0 := fun p => hZU.subset (hφZ (mem_range_self p))
  have hrimψ : ∀ p, ψ p ∈ b false '' sphere 0 ρ ↔ ‖p.1‖ = 1 := fun p => by
    rw [← hrim p]
    constructor
    · intro hp
      rw [← hQψ, hQq]
      exact mem_image_of_mem q hp
    · rintro ⟨_, ⟨z, hz, rfl⟩, hzp⟩
      exact ⟨z, hz, (hlift z (mem_sphere_zero_iff_norm.1 hz ▸ hρ'.2) p hzp.symm).symm⟩
  refine (ht.joinedIn_of_disc hK (h.isConeChart false) hρ0 hO hG hψ ?_ ?_ hrimψ ?_ ?_ hu hv).mono ?_
  · ext x
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨⟨hψs p, ?_⟩, ?_, ?_⟩
      · rw [mem_preimage, hQψ]
        exact ⟨(hφU p).1, mem_iUnion.2 ⟨p, hφW p⟩⟩
      · rw [comp_apply, hQψ]
        exact (hφU p).2
      · rintro ⟨z, hz, hzp⟩
        refine hshell p z ⟨((hbQ z).1 (hzp ▸ hψs p)).le, mem_ball_zero_iff.1 hz⟩ ?_
        rw [← hQψ, hQq, hzp]
    · rintro ⟨⟨hxQ, hxU, hxW⟩, hx0, hxb⟩
      obtain ⟨p, hp⟩ := mem_iUnion.1 hxW
      obtain ⟨p', hp'⟩ := hWφ p (Q x) ⟨hZU.superset ⟨hxU, hx0⟩, hp⟩ fun z hz hxz => by
        rcases hz.1.eq_or_lt with hz' | hz'
        · have := hQt.subset (Q.map_source hxQ)
          rw [hxz] at this
          exact this ⟨_, ⟨z, mem_sphere_zero_iff_norm.2 hz'.symm, rfl⟩, rfl⟩
        · rw [← hQq] at hxz
          exact hxb ⟨z, mem_ball_zero_iff.2 hz.2, (Q.injOn hxQ ((hbQ z).2 hz') hxz).symm⟩
      exact ⟨p', by change Q.symm (φ p') = x; rw [hp', Q.left_inv hxQ]⟩
  · rw [disjoint_left]
    rintro _ ⟨p, rfl⟩ hp
    refine disjoint_left.1 hφK (mem_range_self p) ?_
    rwa [← hQψ, hQq, h.mem_web _ (hQo (hψs p))]
  · rintro _ ⟨p, rfl⟩
    refine Port.mfderiv_comp_ne_zero hQ hQ' (hψs p) (Filter.EventuallyEq.refl _ _) ?_ ?_
    · rw [hQψ]
      exact (hf.contMDiffAt (hU.mem_nhds (hφU p).1)).mdifferentiableAt (by simp)
    · rw [hQψ]
      exact hr _ (hφU p).1 (hφU p).2
  · rintro z hz ⟨p, hp⟩
    obtain ⟨τ, hτ1, hτ2, hτs, hτ, hτS⟩ := h.exists_shellChart
    have hzs : z ∈ τ.source := hτs.superset (by
      rw [mem_ofPred_eq, mem_sphere_zero_iff_norm.1 hz]
      exact hρ)
    have hpz : φ p = τ z := by rw [hτ, ← hp, ← hQq, hQψ]
    have hp1 : ‖p.1‖ = 1 := (hrimψ p).1 ⟨z, hz, hp.symm⟩
    obtain ⟨v, hv, hfv⟩ := AreTransverseAt.exists_fderiv_ne_zero hτ1 hτ2 (hτS ρ hρ) hzs
      (hpz ▸ htr p hp1) hU (hpz ▸ (hφU p).1) hf
      (fun y hy => ⟨fun h => (hZU.subset h).2, fun h => hZU.superset ⟨hy, h⟩⟩)
      (hpz ▸ hr _ (hφU p).1 (hφU p).2)
    refine ⟨v, hv, ?_⟩
    have : (f ∘ Q) ∘ b false = f ∘ τ := funext fun z => congrArg f ((hQq _).trans (hτ z).symm)
    rwa [this]
  · rintro z ⟨hz, hzψ⟩
    refine ⟨hz, fun ⟨p, hp⟩ => hzψ ⟨p, hlift z ?_ p hp⟩⟩
    rw [mem_sphere_zero_iff_norm.1 hz]
    exact hρ'.2

/-- A disc of a smooth sphere that is off the new web and meets a glued sphere in its rim does not
separate the points of the web on the glued sphere, when the old web is tight. -/
theorem IsGluing.joinedIn_of_disc [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] [T2Space N']
    (h : IsGluing K V K' V' b A q) (hK : IsClosed K) (ht : IsTight K V) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 2) {Z : Set N'} (hZ : Port.IsLevelSphere Z) {φ : Port.planeDisc → N'}
    (hφ : IsEmbedding φ) (hφZ : range φ ⊆ Z) (hφK : Disjoint (range φ) K')
    (hrim : ∀ p, φ p ∈ q '' (b false '' sphere 0 ρ) ↔ ‖p.1‖ = 1)
    (htr : ∀ p : Port.planeDisc, ‖p.1‖ = 1 →
      AreTransverseAt (q '' (b false '' sphere 0 ρ)) Z (φ p)) {u v : Space}
    (hu : u ∈ tripod ∩ sphere 0 ρ) (hv : v ∈ tripod ∩ sphere 0 ρ) :
    JoinedIn (sphere 0 ρ \ (fun x => q (b false x)) ⁻¹' range φ) u v := by
  obtain ⟨δ, hδ, hside | hside⟩ := h.exists_side hρ hφ.continuous hrim
  · exact h.joinedIn_of_disc_outside hK ht hρ hZ hφ hφZ hφK hrim htr hδ hside hu hv
  -- otherwise exchange the two vertices
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  have hinv : ∀ {t : ℝ}, t ∈ Ioo (1 / 2 : ℝ) 2 → t⁻¹ ∈ Ioo (1 / 2 : ℝ) 2 := fun {t} ht => by
    have ht0 : 0 < t := lt_trans (by norm_num) ht.1
    rw [mem_Ioo, one_div, inv_lt_inv₀ two_pos ht0, inv_lt_comm₀ ht0 two_pos]
    exact ⟨ht.2, by simpa using ht.1⟩
  have hne : ∀ {r : ℝ} {x : Space}, 0 < r → x ∈ sphere (0 : Space) r → x ≠ 0 := fun hr hx =>
    norm_pos_iff.1 (by rwa [mem_sphere_zero_iff_norm.1 hx])
  have hsymm : ∀ {w}, w ∈ sphere (0 : Space) ρ⁻¹ → ‖turn A.symm w‖ = ρ ∧
      q (b false (turn A.symm w)) = q (b true w) := fun {w} hw => by
    have hn : ‖turn A.symm w‖ = ρ := by rw [norm_turn, mem_sphere_zero_iff_norm.1 hw, inv_inv]
    rw [← h.map_turn (hn ▸ hρ), turn_turn_symm A (hne (inv_pos.2 hρ0) hw)]
    exact ⟨hn, rfl⟩
  have hS : q '' (b true '' sphere 0 ρ⁻¹) = q '' (b false '' sphere 0 ρ) := by
    ext y
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, mem_sphere_zero_iff_norm.2 (hsymm hw).1, rfl⟩, (hsymm hw).2⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      exact ⟨_, ⟨turn A z, mem_sphere_zero_iff_norm.2 (by rw [norm_turn, hz]), rfl⟩,
        h.map_turn (hz ▸ hρ)⟩
  have hturn : ∀ {x}, x ∈ tripod ∩ sphere 0 ρ → turn A x ∈ tripod ∩ sphere 0 ρ⁻¹ := fun hx =>
    ⟨turn_mem_tripod h.image_tripod hx.1, mem_sphere_zero_iff_norm.2 (by
      rw [norm_turn, mem_sphere_zero_iff_norm.1 hx.2])⟩
  have hjoin := h.symm.joinedIn_of_disc_outside hK ht (hinv hρ) hZ hφ hφZ hφK (by
    change ∀ p, φ p ∈ q '' (b true '' sphere 0 ρ⁻¹) ↔ _
    rwa [hS]) (by
    change ∀ p : Port.planeDisc, ‖p.1‖ = 1 → AreTransverseAt (q '' (b true '' sphere 0 ρ⁻¹)) Z (φ p)
    rwa [hS]) hδ (fun p h1 h2 => by
    obtain ⟨z, hz, hpz⟩ := hside p h1 h2
    have hz0 : 0 < ‖z‖ := lt_trans (by norm_num) hz.1
    have hz' : ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 := ⟨hz.1, hz.2.trans hρ.2⟩
    refine ⟨turn A z, ?_, hpz.trans (h.map_turn hz').symm⟩
    rw [norm_turn]
    exact ⟨(inv_lt_inv₀ hρ0 hz0).2 hz.2, (hinv hz').2⟩) (hturn hu) (hturn hv)
  have := hjoin.map_continuousOn ((continuousOn_turn A.symm).mono fun x hx =>
    hne (inv_pos.2 hρ0) hx.1)
  rw [turn_symm_turn A (hne hρ0 hu.2), turn_symm_turn A (hne hρ0 hv.2)] at this
  refine this.mono ?_
  rintro _ ⟨w, ⟨hw, hwφ⟩, rfl⟩
  refine ⟨mem_sphere_zero_iff_norm.2 (hsymm hw).1, fun hz => hwφ ?_⟩
  rwa [mem_preimage, (hsymm hw).2] at hz

end FurtherProofs.TightWeb
