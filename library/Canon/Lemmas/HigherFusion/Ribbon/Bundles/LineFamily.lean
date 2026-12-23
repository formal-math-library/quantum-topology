import Canon.Lemmas.Analysis.Calculus.OpenGluing
import Canon.Lemmas.Analysis.TangentInvariance
import Canon.Lemmas.Analysis.TrajectoryExtension
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.FlowField

/-!
# Families of manifolds with boundary over a line

A family `M` of manifolds with boundary in a normed space, with a marked part `H`, has near each of
its points a product structure over the space of parameters.  Over a line such a family has a smooth
field that is tangent to `M`, to `H` and to the boundary, and lies over the unit field of the line.
If `M` is compact over every segment, then the flow of this field identifies the fibres over the
ends of a segment (Ehresmann).

## Main definitions

* `LineFamily.IsProductAt M H B l w s s' φ κ`: the product structures near a point.
* `LineFamily.IsTangent M H z x`: the vectors tangent to `M`, to `H` and to the boundary.
* `LineFamily.HasIsomorphicEnds M H`: the fibres over the ends of the segments are isomorphic.

## Main results

* `LineFamily.exists_field`: the field.
* `LineFamily.hasIsomorphicEnds_of_isCompact`: Ehresmann's theorem.
-/

open Set Filter Topology SmoothFlow
open scoped ContDiff

noncomputable section

/-- The velocity of a curve in a set is in the tangent cone. -/
theorem HasDerivAt.mem_tangentConeAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {v : E} {S : Set E} {r : ℝ} (hg : HasDerivAt g v r) (hS : ∀ᶠ t in 𝓝 r, g t ∈ S) :
    v ∈ tangentConeAt ℝ S (g r) := by
  have h1 : (1 : ℝ) ∈ tangentConeAt ℝ (g ⁻¹' S) r := by
    rw [tangentConeAt_of_mem_nhds (s := g ⁻¹' S) hS]
    trivial
  have h := (hg.hasFDerivAt.hasFDerivWithinAt (s := g ⁻¹' S)).mapsTo_tangent_cone h1
  simpa using tangentConeAt_mono (image_preimage_subset g S) h

namespace LineFamily

variable {Z V Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Near the point `w` the set `M` is the product of the set `B` of parameters with a standard
manifold with boundary, and its part `H` is empty or the product with the points where the
coordinate `l` is zero. -/
structure IsProductAt (M H : Set (Z × V)) (B : Set V) (l : Y →L[ℝ] ℝ) (w : Z × V) (s s' : Set ℝ)
    (φ : Z × V → Y) (κ : Y × V → Z) : Prop where
  mem_models : s ∈ ({univ, Ici 0, Iic 0, {0}} : Set (Set ℝ))
  subset_zero : s' ⊆ {0}
  contDiffAt : ∀ᶠ z in 𝓝 w, ContDiffAt ℝ ∞ φ z
  contDiffAt_symm : ∀ᶠ y in 𝓝 (φ w, w.2), ContDiffAt ℝ ∞ κ y
  left_inv : ∀ᶠ y in 𝓝 (φ w, w.2), φ (κ y, y.2) = y.1
  mem : ∀ᶠ z in 𝓝 w, z ∈ M ↔ z.2 ∈ B ∧ l (φ z) ∈ s ∧ κ (φ z, z.2) = z.1
  mem_part : ∀ᶠ z in 𝓝 w, z ∈ H ↔ z ∈ M ∧ l (φ z) ∈ s'

/-- The vector `x` at the point `z` of `M` is tangent to `M` and to its part `H`, and does not leave
or enter `M`. -/
def IsTangent (M H : Set Z) (z x : Z) : Prop :=
  x ∈ Submodule.span ℝ (tangentConeAt ℝ M z) ∧
    (z ∈ H → x ∈ Submodule.span ℝ (tangentConeAt ℝ H z)) ∧
      ∀ g : Z → ℝ, DifferentiableAt ℝ g z → IsLocalMinOn g M z → fderiv ℝ g z x = 0

/-- Tangent vectors form a linear space. -/
theorem IsTangent.smul_add_smul {M H : Set Z} {z x y : Z} (hx : IsTangent M H z x)
    (hy : IsTangent M H z y) (r r' : ℝ) : IsTangent M H z (r • x + r' • y) :=
  ⟨add_mem (Submodule.smul_mem _ r hx.1) (Submodule.smul_mem _ r' hy.1),
    fun hz => add_mem (Submodule.smul_mem _ r (hx.2.1 hz)) (Submodule.smul_mem _ r' (hy.2.1 hz)),
    fun g hg hm => by simp [hx.2.2 g hg hm, hy.2.2 g hg hm]⟩

section

variable {M H : Set (Z × V)} {B : Set V} {l : Y →L[ℝ] ℝ} {w : Z × V} {s s' : Set ℝ}
  {φ : Z × V → Y} {κ : Y × V → Z}

/-- The coordinates are continuous. -/
theorem IsProductAt.tendsto (h : IsProductAt M H B l w s s' φ κ) :
    Tendsto (fun z : Z × V => (φ z, z.2)) (𝓝 w) (𝓝 (φ w, w.2)) :=
  h.contDiffAt.self_of_nhds.continuousAt.prodMk continuousAt_snd

/-- Curves in the manifolds over a line in the space of parameters. -/
theorem IsProductAt.exists_curve (h : IsProductAt M H B l w s s' φ κ) {v : V}
    (hB : ∀ b ∈ B, ∀ r : ℝ, b + r • v ∈ B) : ∀ᶠ z in 𝓝 w, z ∈ M → ∀ q, l q = 0 →
      ∃ c : ℝ → Z × V, c 0 = z ∧ HasDerivAt c (fderiv ℝ κ (φ z, z.2) (q, v), v) 0 ∧
        ∀ᶠ r in 𝓝 0, c r ∈ M ∧ l (φ (c r)) = l (φ z) ∧ (c r ∈ H ↔ z ∈ H) := by
  filter_upwards [h.tendsto.eventually h.contDiffAt_symm,
    h.tendsto.eventually h.left_inv.eventually_nhds, h.mem.eventually_nhds,
    h.mem_part.eventually_nhds] with z h1 h2 h3 h4 hz q hq
  let p : ℝ → Y × V := fun r => (φ z + r • q, z.2 + r • v)
  have hp : HasDerivAt p (q, v) 0 := HasDerivAt.prodMk
    (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add (φ z))
    (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z.2)
  have hp0 : p 0 = (φ z, z.2) := by simp [p]
  have hp' : Tendsto p (𝓝 0) (𝓝 (φ z, z.2)) := hp0 ▸ hp.continuousAt.tendsto
  have hg : HasDerivAt (fun r => (κ (p r), (p r).2)) (fderiv ℝ κ (φ z, z.2) (q, v), v) 0 :=
    (HasFDerivAt.comp_hasDerivAt (l := κ) 0
      (hp0 ▸ (h1.differentiableAt (by simp)).hasFDerivAt) hp).prodMk hp.snd
  obtain ⟨h5, h6, h7⟩ := h3.self_of_nhds.1 hz
  have h0 : (κ (p 0), (p 0).2) = z := by rw [hp0, h7]
  have hc : Tendsto (fun r => (κ (p r), (p r).2)) (𝓝 0) (𝓝 z) := h0 ▸ hg.continuousAt
  refine ⟨_, h0, hg, ?_⟩
  filter_upwards [hp'.eventually h2, hc.eventually h3, hc.eventually h4] with r h8 h9 h10
  have h8 : φ (κ (p r), (p r).2) = φ z + r • q := h8
  have h8' : l (φ (κ (p r), (p r).2)) = l (φ z) := by simp [h8, hq]
  have h11 : (κ (p r), (p r).2) ∈ M := h9.2 ⟨hB _ h5 r, by rwa [h8'], by rw [h8]⟩
  refine ⟨h11, h8', ?_⟩
  rw [h10, h4.self_of_nhds, h8']
  exact and_congr_left fun _ => iff_of_true h11 hz

/-- The product structure lifts the directions of the base to tangent vectors. -/
theorem IsProductAt.isTangent (h : IsProductAt M H B l w s s' φ κ) {v : V}
    (hB : ∀ b ∈ B, ∀ r : ℝ, b + r • v ∈ B) : ∀ᶠ z in 𝓝 w, z ∈ M →
      IsTangent M H z (fderiv ℝ κ (φ z, z.2) (0, v), v) := by
  filter_upwards [h.exists_curve hB] with z hz hzM
  obtain ⟨c, rfl, hc, hcM⟩ := hz hzM 0 l.map_zero
  refine ⟨Submodule.subset_span (hc.mem_tangentConeAt (hcM.mono fun r hr => hr.1)), fun hH =>
    Submodule.subset_span (hc.mem_tangentConeAt (hcM.mono fun r hr => hr.2.2.2 hH)),
      fun g hg hgM => ?_⟩
  have h1 : Tendsto c (𝓝 0) (𝓝[M] (c 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨hc.continuousAt, hcM.mono fun r hr => hr.1⟩
  exact IsLocalMin.hasDerivAt_eq_zero (f := fun r => g (c r)) (h1.eventually hgM)
    (hg.hasFDerivAt.comp_hasDerivAt 0 hc)

/-- Trajectories of a field that is tangent to the manifolds and to the marked part stay there. -/
theorem IsProductAt.eventually_mem (h : IsProductAt M H B l w s s' φ κ) (hw : w ∈ M) {v : V}
    (hB : ∀ b ∈ B, ∀ r : ℝ, b + r • v ∈ B) {X : Z × V → Z × V} (hX : ContDiffAt ℝ ∞ X w)
    (hXv : ∀ z, (X z).2 = v) (hXM : ∀ z ∈ M, IsTangent M H z (X z)) (hHM : H ⊆ M)
    {γ : ℝ → Z × V} {a b τ : ℝ} (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (X (γ t)) t)
    (hγB : ∀ t ∈ Icc a b, (γ t).2 ∈ B) (hτ : τ ∈ Icc a b) (hγw : γ τ = w) :
    ∀ᶠ t in 𝓝[Icc a b] τ, γ t ∈ M ∧ (γ t ∈ H ↔ w ∈ H) := by
  obtain ⟨hwB, hls, hκ⟩ := h.mem.self_of_nhds.1 hw
  have hc : Tendsto γ (𝓝[Icc a b] τ) (𝓝 w) := hγw ▸ (hγ τ hτ).continuousAt.continuousWithinAt
  obtain ⟨e, he⟩ : ∃ e : Y, ∀ y, l y = l y * l e := by
    by_cases hl : l = 0
    · exact ⟨0, fun y => by simp [hl]⟩
    · obtain ⟨e, he⟩ := DFunLike.ne_iff.1 hl
      have he : l e ≠ 0 := he
      exact ⟨(l e)⁻¹ • e, fun y => by simp [he]⟩
  by_cases hwH : w ∈ H
  · have h0 := (h.mem_part.self_of_nhds.1 hwH).2
    have h1 : l (φ w) = 0 := h.subset_zero h0
    rw [h1] at h0 hls
    have h2 := TangentFlow.eventually_mem_of_chart (S := H) (B := B) hwH he
      h.contDiffAt.self_of_nhds h.contDiffAt_symm.self_of_nhds h.left_inv (by
        filter_upwards [h.mem, h.mem_part] with z h3 h4
        rw [h4, h3]
        constructor
        · exact fun h5 => ⟨h5.1.1, h.subset_zero h5.2, h5.1.2.2⟩
        · exact fun h5 => ⟨⟨h5.1, h5.2.1 ▸ hls, h5.2.2⟩, h5.2.1 ▸ h0⟩) hX
          (fun z hz => (hXM z (hHM hz)).2.1 hz) hγ hγB hτ hγw
    exact h2.mono fun t ht => ⟨hHM ht, iff_of_true ht hwH⟩
  -- there are no points of `H` near `w`
  have h0 : l (φ w) ∉ s' := fun h' => hwH (h.mem_part.self_of_nhds.2 ⟨hw, h'⟩)
  have hl : ContinuousAt (fun z => l (φ z)) w :=
    l.continuous.continuousAt.comp h.contDiffAt.self_of_nhds.continuousAt
  have h1 : ∀ᶠ z in 𝓝 w, z ∉ H := by
    by_cases h' : l (φ w) = 0
    · refine h.mem_part.mono fun z hz hz' => h0 ?_
      have h3 := (hz.1 hz').2
      rwa [h.subset_zero h3, ← h'] at h3
    · filter_upwards [hl.eventually_ne h', h.mem_part] with z h2 h3 h4
      exact h2 (h.subset_zero (h3.1 h4).2)
  suffices h2 : ∀ᶠ t in 𝓝[Icc a b] τ, γ t ∈ M by
    filter_upwards [h2, hc.eventually h1] with t h3 h4 using ⟨h3, iff_of_false h4 hwH⟩
  by_cases hs : s ∈ 𝓝 (l (φ w))
  · refine TangentFlow.eventually_mem_of_chart (S := M) (B := B) (l := 0) (e := 0) hw
      (by simp) h.contDiffAt.self_of_nhds h.contDiffAt_symm.self_of_nhds h.left_inv ?_ hX
        (fun z hz => (hXM z hz).1) hγ hγB hτ hγw
    filter_upwards [h.mem, hl hs] with z h3 h4
    rw [h3]
    exact and_congr_right fun _ => and_congr_left fun _ => iff_of_true h4 rfl
  -- the boundary
  obtain ⟨h2, ε, hε, hεs⟩ : l (φ w) = 0 ∧ ∃ ε : ℝ, ε ≠ 0 ∧ ∀ r ∈ s, 0 ≤ ε * r := by
    rcases h.mem_models with rfl | rfl | rfl | rfl
    · exact absurd univ_mem hs
    · exact ⟨by_contra fun h => hs (Ici_mem_nhds (lt_of_le_of_ne hls (Ne.symm h))), 1, one_ne_zero,
        fun r hr => by simpa using hr⟩
    · exact ⟨by_contra fun h => hs (Iic_mem_nhds (lt_of_le_of_ne hls h)), -1, by norm_num,
        fun r hr => by simpa using hr⟩
    · exact ⟨hls, 1, one_ne_zero, fun r hr => by simp [mem_singleton_iff.1 hr]⟩
  obtain ⟨U, hU, hUo, hwU⟩ := eventually_nhds_iff.1 ((h.exists_curve hB).and
    (h.mem.eventually_nhds.and (h.contDiffAt.and (h.tendsto.eventually h.contDiffAt_symm))))
  refine (TangentFlow.eventually_mem_of_chart (S := {z | z ∈ U ∧ z ∈ M ∧ l (φ z) = 0}) (B := B)
    ⟨hwU, hw, h2⟩ he h.contDiffAt.self_of_nhds h.contDiffAt_symm.self_of_nhds h.left_inv ?_ hX
      ?_ hγ hγB hτ hγw).mono fun t ht => ht.2.1
  · filter_upwards [h.mem, hUo.mem_nhds hwU] with z h3 h4
    rw [h3]
    exact ⟨fun h5 => ⟨h5.2.1.1, h5.2.2, h5.2.1.2.2⟩,
      fun h5 => ⟨h4, ⟨h5.1, h5.2.1 ▸ h2 ▸ hls, h5.2.2⟩, h5.2.1⟩⟩
  · rintro z ⟨hzU, hzM, hz0⟩
    obtain ⟨h3, h4, h5, h6⟩ := hU z hzU
    obtain ⟨hx, -, hx'⟩ := hXM z hzM
    have hφ := (h5.differentiableAt (by simp)).hasFDerivAt
    have hκ' := (h6.differentiableAt (by simp)).hasFDerivAt
    have h7 : fderiv ℝ κ (φ z, z.2) (fderiv ℝ φ z (X z), (X z).2) = (X z).1 := by
      have h8 : HasFDerivWithinAt Prod.fst _ M z :=
        (HasFDerivAt.comp (g := κ) z hκ' (hφ.prodMk hasFDerivAt_snd)).hasFDerivWithinAt (s := M)
          |>.congr_of_eventuallyEq (eventually_nhdsWithin_iff.2 (h4.mono fun y hy hyM =>
            (hy.1 hyM).2.2.symm)) (h4.self_of_nhds.1 hzM).2.2.symm
      have h9 := h8.unique_on (hasFDerivAt_fst (𝕜 := ℝ)).hasFDerivWithinAt
      exact LinearMap.eqOn_span (f := ContinuousLinearMap.toLinearMap _)
        (g := ContinuousLinearMap.toLinearMap _) h9 hx
    have h8 : l (fderiv ℝ φ z (X z)) = 0 := by
      have h9 : HasFDerivAt (fun y => ε * l (φ y)) _ z := (l.hasFDerivAt.comp z hφ).const_mul ε
      have h10 := hx' _ h9.differentiableAt (eventually_nhdsWithin_iff.2 (h4.mono fun y hy hyM =>
        (congrArg (ε * ·) hz0).trans_le ((mul_zero ε).trans_le (hεs _ (hy.1 hyM).2.1))))
      rw [h9.fderiv] at h10
      simpa [hε] using h10
    obtain ⟨c, rfl, hc, hcM⟩ := h3 hzM _ h8
    have h9 : X (c 0) = (fderiv ℝ κ (φ (c 0), (c 0).2) (fderiv ℝ φ (c 0) (X (c 0)), v), v) :=
      Prod.ext (by rw [← h7, hXv]) (hXv _)
    rw [h9]
    refine Submodule.subset_span (hc.mem_tangentConeAt ?_)
    filter_upwards [hcM, hc.continuousAt (hUo.mem_nhds hzU)] with r h10 h11
    exact ⟨h11, h10.1, h10.2.1.trans hz0⟩

/-- The product structure of the family over other parameters. -/
theorem IsProductAt.pull {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {B' : Set V'}
    {g : V' → V} (hg : ContDiff ℝ ∞ g) (hB : MapsTo g B' B) {w : Z × V'}
    (h : IsProductAt M H B l (w.1, g w.2) s s' φ κ) :
    IsProductAt {z : Z × V' | z.2 ∈ B' ∧ (z.1, g z.2) ∈ M} {z | z.2 ∈ B' ∧ (z.1, g z.2) ∈ H} B' l w
      s s' (fun z => φ (z.1, g z.2)) fun y => κ (y.1, g y.2) := by
  have hs : ContDiff ℝ ∞ fun z : Z × V' => (z.1, g z.2) :=
    contDiff_fst.prodMk (hg.comp contDiff_snd)
  have hs' : ContDiff ℝ ∞ fun y : Y × V' => (y.1, g y.2) :=
    contDiff_fst.prodMk (hg.comp contDiff_snd)
  have h1 : ∀ {p : Z × V → Prop}, (∀ᶠ z in 𝓝 (w.1, g w.2), p z) → ∀ᶠ z in 𝓝 w, p (z.1, g z.2) :=
    fun h => hs.continuous.continuousAt.eventually h
  have h2 : ∀ {p : Y × V → Prop}, (∀ᶠ y in 𝓝 (φ (w.1, g w.2), g w.2), p y) →
      ∀ᶠ y in 𝓝 (φ (w.1, g w.2), w.2), p (y.1, g y.2) :=
    fun h => hs'.continuous.continuousAt.eventually h
  refine ⟨h.mem_models, h.subset_zero, (h1 h.contDiffAt).mono fun z hz => ContDiffAt.comp z hz
    hs.contDiffAt, (h2 h.contDiffAt_symm).mono fun y hy => ContDiffAt.comp y hy hs'.contDiffAt,
      h2 h.left_inv, ?_, ?_⟩
  · filter_upwards [h1 h.mem] with z hz
    rw [hz]
    exact and_congr_right fun h => and_iff_right (hB h)
  · filter_upwards [h1 h.mem_part] with z hz
    rw [hz, and_assoc]

end

/-- The parameters of a trajectory of a field with constant components there. -/
theorem snd_eq_of_hasDerivAt {X : Z × V → Z × V} {v : V} (hX : ∀ z, (X z).2 = v) {S : Set ℝ}
    (hS : Convex ℝ S) (h0 : 0 ∈ S) {γ : ℝ → Z × V} (hγ : ∀ t ∈ S, HasDerivAt γ (X (γ t)) t) {t : ℝ}
    (ht : t ∈ S) : (γ t).2 = (γ 0).2 + t • v := by
  have hd : ∀ s ∈ S, HasDerivWithinAt (fun s => (γ s).2 - s • v) 0 S s := fun s hs => by
    have h : HasDerivAt (fun s => (γ s).2) v s := hX (γ s) ▸ (hγ s hs).snd
    exact ((h.sub ((hasDerivAt_id s).smul_const v)).congr_deriv
      (by rw [one_smul, sub_self])).hasDerivWithinAt
  have h := hS.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd (by simp) h0 ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, zero_smul, sub_zero] at h
  rw [← h, sub_add_cancel]

/-- The fibres of the family `M` over the ends of the unit segments are isomorphic, smoothly in the
other parameters. -/
def HasIsomorphicEnds (M H : Set (Z × V × ℝ)) : Prop :=
  ∃ τ σ : Z × V → Z, ExtendsSmoothlyOn τ {z | (z.1, z.2, 0) ∈ M} ∧
    ExtendsSmoothlyOn σ {z | (z.1, z.2, 1) ∈ M} ∧
      (∀ z, (z.1, z.2, 0) ∈ M → (τ z, z.2, 1) ∈ M ∧ σ (τ z, z.2) = z.1 ∧
        ((τ z, z.2, 1) ∈ H ↔ (z.1, z.2, 0) ∈ H)) ∧
          ∀ z, (z.1, z.2, 1) ∈ M → (σ z, z.2, 0) ∈ M ∧ τ (σ z, z.2) = z.1

section

variable {M H : Set (Z × V × ℝ)} {B : Set V} {l : Y →L[ℝ] ℝ}

/-- The field that is constant in the coordinates of a product structure. -/
theorem IsProductAt.exists_local_field {w : Z × V × ℝ} {s s' : Set ℝ} {φ : Z × V × ℝ → Y}
    {κ : Y × V × ℝ → Z} (h : IsProductAt M H (B ×ˢ univ) l w s s' φ κ) :
    (∀ᶠ z in 𝓝 w, ContDiffAt ℝ ∞ (fun z => fderiv ℝ κ (φ z, z.2) (0, (0, 1))) z) ∧
      ∀ᶠ z in 𝓝 w, z ∈ M → IsTangent M H z (fderiv ℝ κ (φ z, z.2) (0, (0, 1)), (0, 1)) := by
  refine ⟨?_, h.isTangent (v := (0, 1)) fun b hb r => ⟨by simpa using hb.1, trivial⟩⟩
  filter_upwards [h.contDiffAt, h.tendsto.eventually h.contDiffAt_symm] with z h2 h3
  exact ((h3.fderiv_right (m := ∞) (by norm_cast)).comp z (h2.prodMk contDiffAt_snd)).clm_apply
    contDiffAt_const

variable [FiniteDimensional ℝ Z] [FiniteDimensional ℝ V]

/-- Local tangent fields over the unit field of the line give one field.  They may be restricted to
convex sets of vectors. -/
theorem exists_field_of_local {t : Z × V × ℝ → Set Z} (ht : ∀ z, Convex ℝ (t z))
    (h : ∀ w ∈ M, ∃ U ∈ 𝓝 w, ∃ A : Z × V × ℝ → Z, ContDiffOn ℝ ∞ A U ∧
      ∀ z ∈ U, z ∈ M → IsTangent M H z (A z, (0, 1)) ∧ A z ∈ t z) :
    ∃ (O : Set (Z × V × ℝ)) (A : Z × V × ℝ → Z), IsOpen O ∧ M ⊆ O ∧ ContDiffOn ℝ ∞ A O ∧
      ∀ z ∈ M, IsTangent M H z (A z, (0, 1)) ∧ A z ∈ t z := by
  choose! U hU A hA hAt using h
  have hO : IsOpen (⋃ w ∈ M, interior (U w)) := isOpen_biUnion fun _ _ => isOpen_interior
  obtain ⟨A', hA', hA't⟩ := exists_contDiffOn_forall_mem_convex hO
    (t := fun z => {a : Z | z ∈ M → IsTangent M H z (a, (0, 1)) ∧ a ∈ t z})
      (fun z _ a ha b hb r r' hr hr' hrr hz => ⟨by
        simpa [hrr] using (ha hz).1.smul_add_smul (hb hz).1 r r',
          ht z (ha hz).2 (hb hz).2 hr hr' hrr⟩) fun z hz => by
        obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hz
        exact ⟨interior (U w), isOpen_interior.mem_nhds hzw, A w, (hA w hw).mono interior_subset,
          fun y hy => hAt w hw y (interior_subset hy)⟩
  have hMO : M ⊆ ⋃ w ∈ M, interior (U w) := fun w hw =>
    mem_biUnion hw (mem_interior_iff_mem_nhds.2 (hU w hw))
  exact ⟨_, A', hO, hMO, hA', fun z hz => hA't z (hMO hz) hz⟩

/-- A family over the product of `B` with the line has a smooth tangent field over the unit field of
the line. -/
theorem exists_field (hM : ∀ w ∈ M, ∃ s s' φ κ, IsProductAt M H (B ×ˢ univ) l w s s' φ κ) :
    ∃ (O : Set (Z × V × ℝ)) (A : Z × V × ℝ → Z), IsOpen O ∧ M ⊆ O ∧ ContDiffOn ℝ ∞ A O ∧
      ∀ z ∈ M, IsTangent M H z (A z, (0, 1)) := by
  obtain ⟨O, A, hO, hMO, hA, h⟩ := exists_field_of_local (M := M) (H := H) (t := fun _ => univ)
    (fun _ => convex_univ) fun w hw => by
      obtain ⟨s, s', φ, κ, h⟩ := hM w hw
      exact ⟨_, h.exists_local_field.1.and h.exists_local_field.2, _,
        fun z hz => hz.1.contDiffWithinAt, fun z hz hzM => ⟨hz.2 hzM, trivial⟩⟩
  exact ⟨O, A, hO, hMO, hA, fun z hz => (h z hz).1⟩

/-- Trajectories of a tangent field over a constant field of the line exist over a part of the line
if they stay in a compact part of the manifolds.  They do not enter or leave the marked part. -/
theorem exists_isTrajectory
    (hM : ∀ w ∈ M, ∃ s s' φ κ, IsProductAt M H (B ×ˢ univ) l w s s' φ κ) (hHM : H ⊆ M)
    {O : Set (Z × V × ℝ)} (hO : IsOpen O) (hMO : M ⊆ O) {X : Z × V × ℝ → Z × V × ℝ}
    (hX : ContDiffOn ℝ ∞ X O) {c : ℝ} (hXc : ∀ z, (X z).2 = (0, c))
    (hXM : ∀ z ∈ M, IsTangent M H z (X z)) {w : Z × V × ℝ} (hw : w ∈ M) {K : Set (Z × V × ℝ)}
    (hK : IsCompact K) (hKM : K ⊆ M) (hwK : ∀ τ ∈ Ico (0 : ℝ) 1, ∀ γ : ℝ → Z × V × ℝ, γ 0 = w →
      (∀ t ∈ Icc 0 τ, γ t ∈ M ∧ HasDerivAt γ (X (γ t)) t ∧ (γ t).2 = (w.2.1, w.2.2 + t * c) ∧
        (γ t ∈ H ↔ w ∈ H)) → γ τ ∈ K) :
    ∃ γ, γ 0 = w ∧ IsTrajectory O X 1 γ ∧ γ 1 ∈ M ∧ (γ 1).2 = (w.2.1, w.2.2 + c) ∧
      (γ 1 ∈ H ↔ w ∈ H) := by
  have hB : ∀ z ∈ M, z.2 ∈ B ×ˢ (univ : Set ℝ) := fun z hz => by
    obtain ⟨s, s', φ, κ, h⟩ := hM z hz
    exact (h.mem.self_of_nhds.1 hz).1
  have hbase : ∀ {S : Set ℝ} {γ : ℝ → Z × V × ℝ} {t : ℝ}, Convex ℝ S → 0 ∈ S →
      (∀ t ∈ S, HasDerivAt γ (X (γ t)) t) → t ∈ S → (γ t).2 = ((γ 0).2.1, (γ 0).2.2 + t * c) :=
    fun hS h0 hγ ht => (snd_eq_of_hasDerivAt hXc hS h0 hγ ht).trans (by ext <;> simp)
  -- the local statement
  have hloc : ∀ {γ : ℝ → Z × V × ℝ} {T τ : ℝ}, (∀ t ∈ Icc 0 T, HasDerivAt γ (X (γ t)) t) →
      γ 0 ∈ M → τ ∈ Icc 0 T → γ τ ∈ M →
        ∀ᶠ t in 𝓝[Icc 0 T] τ, γ t ∈ M ∧ (γ t ∈ H ↔ γ τ ∈ H) := fun {γ T τ} hγ h0 hτ hγτ => by
    obtain ⟨s, s', φ, κ, h⟩ := hM _ hγτ
    refine h.eventually_mem hγτ (fun b hb r => ⟨by simpa using hb.1, trivial⟩)
      (hX.contDiffAt (hO.mem_nhds (hMO hγτ))) hXc hXM hHM hγ (fun t ht => ?_) hτ rfl
    rw [hbase (convex_Icc 0 T) ⟨le_rfl, hτ.1.trans hτ.2⟩ hγ ht]
    exact ⟨(hB _ h0).1, trivial⟩
  have hpart : ∀ {γ : ℝ → Z × V × ℝ} {T : ℝ}, 0 ≤ T →
      (∀ t ∈ Icc 0 T, γ t ∈ M ∧ HasDerivAt γ (X (γ t)) t) → ∀ t ∈ Icc 0 T, γ t ∈ H ↔ γ 0 ∈ H :=
    fun {γ T} hT hγ t ht => isPreconnected_Icc.induction₂ (fun s t => γ s ∈ H ↔ γ t ∈ H)
      (fun t ht => (hloc (fun t ht => (hγ t ht).2) (hγ 0 (left_mem_Icc.2 hT)).1 ht
        (hγ t ht).1).mono fun s hs => hs.2.symm)
          (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ht (left_mem_Icc.2 hT)
  -- short trajectories
  have hshort : ∀ y ∈ M, ∃ ε > 0, ∃ γ : ℝ → Z × V × ℝ, γ 0 = y ∧ IsTrajectory O X ε γ ∧
      ∀ t ∈ Icc 0 ε, γ t ∈ M := fun y hy => by
    obtain ⟨γ, h0, hγ⟩ := SmoothFlow.exists_isTrajectory hO hX (hMO hy)
    have h1 : Tendsto (fun ε : ℝ => (ε, y)) (𝓝[>] 0) (𝓝 (0, γ 0)) :=
      h0 ▸ (continuous_id.prodMk continuous_const).continuousAt.continuousWithinAt
    obtain ⟨ε, ⟨δ, hδ0, hδ⟩, hε⟩ :=
      ((h1.eventually (hγ.eventually_exists hO hX)).and self_mem_nhdsWithin).exists
    have hε : 0 < ε := hε
    have hδ0 : δ 0 = y := hδ0
    have h2 := hloc (γ := δ) (T := ε) (τ := 0) (fun t ht => (hδ t (Icc_subset_uIcc ht)).2)
      (hδ0.symm ▸ hy) ⟨le_rfl, hε.le⟩ (hδ0.symm ▸ hy)
    obtain ⟨ε', hε', h3⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
      (nhdsWithin_Icc_eq_nhdsGE hε ▸ h2)
    have h4 : min ε ε' ∈ uIcc 0 ε := Icc_subset_uIcc ⟨(lt_min hε hε').le, min_le_left _ _⟩
    exact ⟨min ε ε', lt_min hε hε', δ, hδ0, hδ.mono h4,
      fun t ht => (h3 ⟨ht.1, ht.2.trans (min_le_right _ _)⟩).1⟩
  obtain ⟨γ, h0, hγ, hγK⟩ := exists_isTrajectory_of_isCompact hO hX hMO hshort hw one_pos hK hKM
    fun τ hτ γ h0 hγ t ht => by
      have hγ' : ∀ r ∈ Icc 0 t, γ r ∈ M ∧ HasDerivAt γ (X (γ r)) r :=
        fun r hr => hγ r ⟨hr.1, hr.2.trans_lt ht.2⟩
      refine hwK t ⟨ht.1, ht.2.trans_le hτ⟩ γ h0 fun r hr => ⟨(hγ' r hr).1, (hγ' r hr).2, ?_,
        h0 ▸ hpart ht.1 hγ' r hr⟩
      rw [hbase (convex_Icc 0 t) (left_mem_Icc.2 ht.1) (fun r hr => (hγ' r hr).2) hr, h0]
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (X (γ t)) t :=
    fun t ht => (hγ t (Icc_subset_uIcc ht)).2
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h2 := hbase (convex_Icc 0 1) (left_mem_Icc.2 zero_le_one) hd h1
  rw [one_mul, h0] at h2
  exact ⟨γ, h0, hγ, hKM (hγK 1 h1), h2,
    h0 ▸ hpart zero_le_one (fun t ht => ⟨hKM (hγK t ht), hd t ht⟩) 1 h1⟩

/-- **A family over a line is a product.**  Let `M` be a family of manifolds with boundary over the
product of `B` with the line, with the marked part `H`, and let `A` be a field of `M` over the unit
field of the line whose trajectories stay in compact sets, forwards and backwards.  Then the fibres
over the two ends of the unit segments are isomorphic, smoothly in the parameter of `B`. -/
theorem hasIsomorphicEnds_of_field
    (hM : ∀ w ∈ M, ∃ s s' φ κ, IsProductAt M H (B ×ˢ univ) l w s s' φ κ) (hHM : H ⊆ M)
    {O : Set (Z × V × ℝ)} {A : Z × V × ℝ → Z} (hO : IsOpen O) (hMO : M ⊆ O)
    (hA : ContDiffOn ℝ ∞ A O) (hAt : ∀ z ∈ M, IsTangent M H z (A z, (0, 1)))
    (hc : ∀ c : ℝ, c * c = 1 → ∀ w ∈ M, (∀ t ∈ Icc (0 : ℝ) 1, w.2.2 + t * c ∈ Icc (0 : ℝ) 1) →
      ∃ K ⊆ M, IsCompact K ∧ ∀ τ ∈ Ico (0 : ℝ) 1, ∀ γ : ℝ → Z × V × ℝ, γ 0 = w →
        (∀ t ∈ Icc 0 τ, γ t ∈ M ∧ HasDerivAt γ (c • (A (γ t), (0, 1))) t ∧
          (γ t).2 = (w.2.1, w.2.2 + t * c) ∧ (γ t ∈ H ↔ w ∈ H)) → γ τ ∈ K) :
    HasIsomorphicEnds M H := by
  let X : Z × V × ℝ → Z × V × ℝ := fun z => (A z, (0, 1))
  have hX : ContDiffOn ℝ ∞ X O := hA.prodMk contDiffOn_const
  have key : ∀ c : ℝ, c * c = 1 → ∀ w ∈ M, (∀ t ∈ Icc (0 : ℝ) 1, w.2.2 + t * c ∈ Icc (0 : ℝ) 1) →
      (∃ γ, γ 0 = w ∧ IsTrajectory O X c γ) ∧ flow O X c w ∈ M ∧
        (flow O X c w).2 = (w.2.1, w.2.2 + c) ∧ (flow O X c w ∈ H ↔ w ∈ H) ∧
          flow O X (-c) (flow O X c w) = w := fun c hcc w hw hwc => by
    obtain ⟨K, hKM, hK, hwK⟩ := hc c hcc w hw hwc
    obtain ⟨δ, h0, hδ, h1, h2, h3⟩ := exists_isTrajectory hM hHM hO hMO (hX.const_smul c)
      (c := c) (fun z => by simp [X])
        (fun z hz => by simpa [X] using (hAt z hz).smul_add_smul (hAt z hz) c 0) hw hK hKM hwK
    have hγ : IsTrajectory O X c fun t => δ (c * t) := by
      have h := IsTrajectory.comp_mul (c := c) (T := c) (hcc.symm ▸ hδ)
      simpa only [Pi.smul_apply, smul_smul, hcc, one_smul] using h
    have e : flow O X c w = δ 1 := by
      have h := hγ.flow_eq hO hX
      simp only [mul_zero, h0, hcc] at h
      exact h
    have e' : flow O X (-c) (flow O X c w) = w := by
      have h := hγ.flow_flow hO hX (S := c) (R := -c) right_mem_uIcc (by simp)
      have h' := (hγ.mono left_mem_uIcc).flow_eq hO hX
      simp only [mul_zero, h0, add_neg_cancel] at h h'
      exact h.trans h'
    exact ⟨⟨_, (congrArg δ (mul_zero c)).trans h0, hγ⟩, e ▸ h1, e ▸ h2, e ▸ h3, e'⟩
  have h0 : ∀ z : Z × V, (z.1, z.2, 0) ∈ M → _ := fun z hz => key 1 (one_mul 1) _ hz
    fun t ht => by simpa using ht
  have h1 : ∀ z : Z × V, (z.1, z.2, 1) ∈ M → _ := fun z hz => key (-1) (by norm_num) _ hz
    fun t ht => by simpa using ht.symm
  have hs : ∀ c r : ℝ, (∀ z : Z × V, (z.1, z.2, r) ∈ M →
      ∃ γ, γ 0 = (z.1, z.2, r) ∧ IsTrajectory O X c γ) →
        ExtendsSmoothlyOn (fun z : Z × V => (flow O X c (z.1, z.2, r)).1) {z | (z.1, z.2, r) ∈ M} :=
    fun c r h => (ExtendsSmoothlyOn.of_contDiff contDiff_fst univ).comp
      ((extendsSmoothlyOn_flow hO hX c).comp (.of_contDiff (contDiff_fst.prodMk
        (contDiff_snd.prodMk contDiff_const)) _) h) fun _ _ => mem_univ _
  refine ⟨fun z => (flow O X 1 (z.1, z.2, 0)).1, fun z => (flow O X (-1) (z.1, z.2, 1)).1,
    hs _ _ fun z hz => (h0 z hz).1, hs _ _ fun z hz => (h1 z hz).1, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨-, h2, h3, h4, h5⟩ := h0 z hz
    have e : ((flow O X 1 (z.1, z.2, 0)).1, z.2, (1 : ℝ)) = flow O X 1 (z.1, z.2, 0) :=
      Prod.ext rfl (h3.trans (by simp)).symm
    simp only [e]
    exact ⟨h2, congrArg Prod.fst h5, h4⟩
  · obtain ⟨-, h2, h3, -, h5⟩ := h1 z hz
    have e : ((flow O X (-1) (z.1, z.2, 1)).1, z.2, (0 : ℝ)) = flow O X (-1) (z.1, z.2, 1) :=
      Prod.ext rfl (h3.trans (by simp)).symm
    simp only [e]
    exact ⟨h2, congrArg Prod.fst (neg_neg (1 : ℝ) ▸ h5)⟩

/-- **A family over a line is a product** if it is compact over every segment. -/
theorem hasIsomorphicEnds_of_isCompact
    (hM : ∀ w ∈ M, ∃ s s' φ κ, IsProductAt M H (B ×ˢ univ) l w s s' φ κ) (hHM : H ⊆ M)
    (hc : ∀ b ∈ B, IsCompact {z ∈ M | z.2.1 = b ∧ z.2.2 ∈ Icc (0 : ℝ) 1}) :
    HasIsomorphicEnds M H := by
  obtain ⟨O, A, hO, hMO, hA, hAt⟩ := exists_field hM
  refine hasIsomorphicEnds_of_field hM hHM hO hMO hA hAt fun c _ w hw hwc => ?_
  obtain ⟨s, s', φ, κ, h⟩ := hM w hw
  refine ⟨_, fun z hz => hz.1, hc _ (h.mem.self_of_nhds.1 hw).1.1, fun τ hτ γ _ hγ => ?_⟩
  obtain ⟨h1, -, h2, -⟩ := hγ τ (right_mem_Icc.2 hτ.1)
  exact ⟨h1, (Prod.ext_iff.1 h2).1, h2 ▸ hwc τ ⟨hτ.1, hτ.2.le⟩⟩

end

end LineFamily

end
