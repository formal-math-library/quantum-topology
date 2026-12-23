/-
Spin structures of open subsets: restriction and gluing.
-/
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.FurtherNotions.SpinSurface.LoopCharacter
import Canon.Lemmas.FurtherNotions.SpinSurface.OpenFrames

/-!
# Spin structures of open subsets

Let `V ⊆ V'` be open subsets of an oriented manifold.  The frames of `V` are the frames of `V'` over
`V`, so spin structures restrict from `V'` to `V`.  Two spin structures on open sets with connected
intersection that restrict to one spin structure of the intersection come from a spin structure of
the union.

## Main definitions

* `FurtherNotions.SpinSurface.openFrames o V`: the frames over an open set as frames of the manifold.
* `FurtherNotions.SpinSurface.IsRestriction h s t`: the spin structure `s` is the restriction of `t`.

## Main results

* `FurtherNotions.SpinSurface.isRestriction_iff`: the restriction in terms of loops of frames.
* `FurtherNotions.SpinSurface.exists_isRestriction`: every spin structure restricts to an open subset.
* `FurtherNotions.SpinSurface.exists_isRestriction_union`: gluing.
* `FurtherNotions.SpinSurface.exists_isRestriction_filling`: extension over a family of discs.
-/

open Module Manifold Set TopologicalSpace Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SpinSurface

universe v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {V V' V'' : Opens M}

open OrientedFrameBundle FundamentalGroup

/-- The frames of a connected manifold are path connected. -/
theorem pathConnectedSpace_frames [ConnectedSpace M] {o : Manifold.Orientation I M}
    (p : OrientedFrameBundle o) : PathConnectedSpace (OrientedFrameBundle o) :=
  ⟨⟨p⟩, joined⟩

/-- The frames over an open set, as frames of the manifold. -/
abbrev openFrames (o : Manifold.Orientation I M) (V : Opens M) :
    C(OrientedFrameBundle (o.restrictOpens V), OrientedFrameBundle o) :=
  push (o.restrictOpens_preserves V) contMDiff_subtype_val

variable {o : Manifold.Orientation I M}

/-- Frames are included in two steps. -/
theorem inclFrames_inclFrames (h : V ≤ V') (h' : V' ≤ V'')
    (p : OrientedFrameBundle (o.restrictOpens V)) :
    inclFrames h' (inclFrames h p) = inclFrames (h.trans h') p :=
  push_push (preserves_inclusion h) (preserves_inclusion h')
    (preserves_inclusion (h.trans h')) (contMDiff_inclusion h) (contMDiff_inclusion h') p

/-- Frames are included in the manifold in two steps. -/
theorem openFrames_inclFrames (h : V ≤ V') (p : OrientedFrameBundle (o.restrictOpens V)) :
    openFrames o V' (inclFrames h p) = openFrames o V p :=
  push_push (preserves_inclusion h) (o.restrictOpens_preserves V') (o.restrictOpens_preserves V)
    (contMDiff_inclusion h) contMDiff_subtype_val p

/-- The frames over an open set, among the frames over a larger one. -/
theorem mem_range_inclFrames (h : V ≤ V') {p : OrientedFrameBundle (o.restrictOpens V')} :
    p ∈ range (inclFrames h) ↔ (p.1.1 : M) ∈ V := by
  rw [range_push]
  exact ⟨fun ⟨x, hx⟩ => (congrArg Subtype.val hx : (x : M) = p.1.1) ▸ x.2,
    fun hp => ⟨⟨_, hp⟩, rfl⟩⟩

/-- A continuous family of frames of the manifold over an open set is one of frames of the open
set. -/
theorem exists_openFrames_eq [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X]
    (f : C(X, OrientedFrameBundle o)) (hf : ∀ x, (f x).1.1 ∈ V) :
    ∃ f' : C(X, OrientedFrameBundle (o.restrictOpens V)), ∀ x, openFrames o V (f' x) = f x := by
  have hr : ∀ x, f x ∈ range (openFrames o V) := fun x => by
    rw [range_push]
    exact ⟨⟨_, hf x⟩, rfl⟩
  choose f' hf' using hr
  have he : IsEmbedding (openFrames o V) := isEmbedding_push _ _ IsEmbedding.subtypeVal
  exact ⟨⟨f', he.isInducing.continuous_iff.2 (f.continuous.congr fun x => (hf' x).symm)⟩, hf'⟩

/-- The spin structure `s` of the open set `V` is the **restriction** of the spin structure `t` of
the larger open set `V'`. -/
abbrev IsRestriction [ConnectedSpace V] [ConnectedSpace V'] (h : V ≤ V')
    {p : OrientedFrameBundle (o.restrictOpens V)} {p' : OrientedFrameBundle (o.restrictOpens V')}
    (s : SpinStructureB (o.restrictOpens V) p)
    (t : SpinStructureB (o.restrictOpens V') p') : Prop :=
  GeneralisedSpinStructure.IsPullback (c := (-1 : ℤˣ)) s (fun x : V => (⟨x, h x.2⟩ : V')) t

section Restriction

variable [ConnectedSpace V] [ConnectedSpace V'] {h : V ≤ V'}
  {p : OrientedFrameBundle (o.restrictOpens V)} {p' : OrientedFrameBundle (o.restrictOpens V')}
  {s : SpinStructureB (o.restrictOpens V) p} {t : SpinStructureB (o.restrictOpens V') p'}

/-- A restriction has on every loop of frames the value on the included loop. -/
theorem isRestriction_iff : IsRestriction h s t ↔ IsLoopPullback (inclFrames h) s.1 t.1 := by
  refine forall_congr' fun γ => ⟨?_, fun H =>
    ⟨(inclFrames h).comp γ, fun _ => ⟨rfl, fun _ => rfl⟩, H⟩⟩
  rintro ⟨γ', hγ', H⟩ a b ha hb
  obtain rfl : γ' = (inclFrames h).comp γ := ContinuousMap.ext fun z =>
    Subtype.ext (Prod.ext (hγ' z).1 (funext (hγ' z).2))
  exact H a b ha hb

variable (h t p) in
/-- Every spin structure restricts to an open subset. -/
theorem exists_isRestriction : ∃ s : SpinStructureB (o.restrictOpens V) p, IsRestriction h s t := by
  have := pathConnectedSpace_frames p'
  obtain ⟨f, hf⟩ := exists_isLoopPullback (inclFrames h) t.1 p
  refine ⟨⟨f, fun q i j hij a ha => ?_⟩, isRestriction_iff.2 hf⟩
  obtain ⟨b, hb⟩ := exists_representsLoop p' ((inclFrames h).comp (rotationLoop q i j hij))
  rw [hf _ a b ha hb]
  rw [pushMap_comp_rotationLoop] at hb
  exact t.2 _ _ _ _ b hb

end Restriction

/-- A spin structure is its own restriction. -/
theorem isRestriction_refl [FiniteDimensional ℝ E] [ConnectedSpace V]
    {p : OrientedFrameBundle (o.restrictOpens V)} (s : SpinStructureB (o.restrictOpens V) p) :
    IsRestriction le_rfl s s := by
  have he : IsEmbedding (openFrames o V) := isEmbedding_push _ _ IsEmbedding.subtypeVal
  refine isRestriction_iff.2 fun γ a b ha hb => RepresentsLoop.map_eq s.1 ha ?_
  rwa [show (inclFrames (o := o) le_rfl).comp γ = γ from ContinuousMap.ext fun z =>
    he.injective (openFrames_inclFrames le_rfl (γ z))] at hb

/-- Restrictions compose. -/
theorem IsRestriction.trans [ConnectedSpace V] [ConnectedSpace V'] [ConnectedSpace V'']
    {h : V ≤ V'} {h' : V' ≤ V''} {p : OrientedFrameBundle (o.restrictOpens V)}
    {p' : OrientedFrameBundle (o.restrictOpens V')}
    {p'' : OrientedFrameBundle (o.restrictOpens V'')}
    {s : SpinStructureB (o.restrictOpens V) p} {t : SpinStructureB (o.restrictOpens V') p'}
    {u : SpinStructureB (o.restrictOpens V'') p''} (H : IsRestriction h s t)
    (H' : IsRestriction h' t u) : IsRestriction (h.trans h') s u := by
  have := pathConnectedSpace_frames p'
  have hc : (inclFrames (o := o) h').comp (inclFrames h) = inclFrames (h.trans h') :=
    ContinuousMap.ext (inclFrames_inclFrames h h')
  exact isRestriction_iff.2 (hc ▸ (isRestriction_iff.1 H).comp (isRestriction_iff.1 H'))

/-- A restriction to a smaller open set is a restriction in two steps. -/
theorem IsRestriction.of_trans [ConnectedSpace V] [ConnectedSpace V'] [ConnectedSpace V'']
    {h : V ≤ V'} {h' : V' ≤ V''} {p : OrientedFrameBundle (o.restrictOpens V)}
    {p' : OrientedFrameBundle (o.restrictOpens V')}
    {p'' : OrientedFrameBundle (o.restrictOpens V'')}
    {s : SpinStructureB (o.restrictOpens V) p} {t : SpinStructureB (o.restrictOpens V') p'}
    {u : SpinStructureB (o.restrictOpens V'') p''} (H : IsRestriction (h.trans h') s u)
    (H' : IsRestriction h' t u) : IsRestriction h s t := by
  have := pathConnectedSpace_frames p''
  have hc : (inclFrames (o := o) h').comp (inclFrames h) = inclFrames (h.trans h') :=
    ContinuousMap.ext (inclFrames_inclFrames h h')
  exact isRestriction_iff.2 (IsLoopPullback.of_comp (hc ▸ isRestriction_iff.1 H)
    (isRestriction_iff.1 H'))

/-- **Gluing of spin structures.**  Two spin structures of open sets with connected intersection
that restrict to one spin structure of the intersection are the restrictions of a spin structure of
the union. -/
theorem exists_isRestriction_union [FiniteDimensional ℝ E] {P Q N U : Opens M} [ConnectedSpace P]
    [ConnectedSpace Q] [ConnectedSpace N] [ConnectedSpace U] (hNP : N ≤ P) (hNQ : N ≤ Q)
    (hPU : P ≤ U) (hQU : Q ≤ U) (hN : P ⊓ Q ≤ N) (hU : U ≤ P ⊔ Q)
    {p : OrientedFrameBundle (o.restrictOpens P)} {q : OrientedFrameBundle (o.restrictOpens Q)}
    {r : OrientedFrameBundle (o.restrictOpens N)} {s : SpinStructureB (o.restrictOpens P) p}
    {t : SpinStructureB (o.restrictOpens Q) q} {u : SpinStructureB (o.restrictOpens N) r}
    (hs : IsRestriction hNP u s) (ht : IsRestriction hNQ u t)
    (w : OrientedFrameBundle (o.restrictOpens U)) :
    ∃ v : SpinStructureB (o.restrictOpens U) w, IsRestriction hPU s v ∧ IsRestriction hQU t v := by
  have := pathConnectedSpace_frames p
  have := pathConnectedSpace_frames q
  have := pathConnectedSpace_frames r
  have := pathConnectedSpace_frames w
  have hNU : (inclFrames (o := o) hPU).comp (inclFrames hNP) = inclFrames (hNP.trans hPU) :=
    ContinuousMap.ext (inclFrames_inclFrames hNP hPU)
  have hNU' : (inclFrames (o := o) hQU).comp (inclFrames hNQ) = inclFrames (hNP.trans hPU) :=
    ContinuousMap.ext (inclFrames_inclFrames hNQ hQU)
  have hcov : ∀ x : OrientedFrameBundle (o.restrictOpens U),
      x ∈ range (inclFrames hPU) ∨ x ∈ range (inclFrames hQU) := fun x =>
    (hU x.1.1.2).imp (mem_range_inclFrames hPU).2 (mem_range_inclFrames hQU).2
  obtain ⟨f, hf, hf'⟩ := exists_isLoopPullback_union (isOpenEmbedding_inclFrames hPU)
    (isOpenEmbedding_inclFrames hQU) (hNU ▸ (isOpenEmbedding_inclFrames _).isEmbedding)
    (hNU.trans hNU'.symm) (eq_univ_of_forall hcov) (fun x hx => by
      rw [hNU]
      exact (mem_range_inclFrames _).2 (hN ⟨(mem_range_inclFrames hPU).1 hx.1,
        (mem_range_inclFrames hQU).1 hx.2⟩)) (isRestriction_iff.1 hs) (isRestriction_iff.1 ht) w
  refine ⟨⟨f, fun x i j hij a ha => ?_⟩, isRestriction_iff.2 hf, isRestriction_iff.2 hf'⟩
  rcases hcov x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨b, hb⟩ := exists_representsLoop p (rotationLoop y i j hij)
    rw [← hf _ b a hb (by rw [pushMap_comp_rotationLoop]; exact ha)]
    exact s.2 _ _ _ _ b hb
  · obtain ⟨b, hb⟩ := exists_representsLoop q (rotationLoop y i j hij)
    rw [← hf' _ b a hb (by rw [pushMap_comp_rotationLoop]; exact ha)]
    exact t.2 _ _ _ _ b hb

/-- **Filling.**  The open set `Q` meets `P` in a connected set `N` whose characters extend to `Q`
when they are trivial on the loop `c`.  A spin structure of `P` extends over `Q` when it has on some
loop of frames over `c` the value of a spin structure of `Q`. -/
theorem exists_isRestriction_filling [FiniteDimensional ℝ E] {P Q N U : Opens M} [ConnectedSpace P]
    [ConnectedSpace Q] [ConnectedSpace N] [ConnectedSpace U] (hNP : N ≤ P) (hNQ : N ≤ Q)
    (hPU : P ≤ U) (hQU : Q ≤ U) (hN : P ⊓ Q ≤ N) (hU : U ≤ P ⊔ Q) {c : C(Circle, N)}
    (hc : ∀ (x : N) (f : FundamentalGroup N x →* ℤˣ), KillsLoop f c → ∀ y : Q,
      ∃ g : FundamentalGroup Q y →* ℤˣ, IsLoopPullback (ContinuousMap.inclusion hNQ) f g)
    {p : OrientedFrameBundle (o.restrictOpens P)} {q : OrientedFrameBundle (o.restrictOpens Q)}
    (s : SpinStructureB (o.restrictOpens P) p) (t : SpinStructureB (o.restrictOpens Q) q)
    {γ : C(Circle, OrientedFrameBundle (o.restrictOpens N))} (hγ : proj.comp γ = c)
    (hst : ∀ a b, RepresentsLoop a ((inclFrames hNP).comp γ) →
      RepresentsLoop b ((inclFrames hNQ).comp γ) → s.1 a = t.1 b)
    (w : OrientedFrameBundle (o.restrictOpens U)) :
    ∃ v : SpinStructureB (o.restrictOpens U) w, IsRestriction hPU s v := by
  have := pathConnectedSpace_frames p
  have := pathConnectedSpace_frames q
  obtain ⟨s₀, hs₀⟩ := exists_isRestriction hNP (γ 1) s
  obtain ⟨t₀, ht₀⟩ := exists_isRestriction hNQ (γ 1) t
  obtain ⟨t₁, ht₁⟩ := exists_isRestriction le_rfl (inclFrames hNQ (γ 1)) t
  have ht₂ : IsRestriction hNQ t₀ t₁ := IsRestriction.of_trans (h' := le_rfl) ht₀ ht₁
  obtain ⟨α, hα⟩ := SpinStructureB.exists_twist_eq t₀ s₀
  have hα' : ∀ a, s₀.1 a = t₀.1 a * α (map proj (γ 1) a) := fun a => by
    rw [← hα]
    rfl
  obtain ⟨β, hβ⟩ := hc (proj (γ 1)) α (KillsLoop.of_representsLoop
    (hγ ▸ (representsLoop_circleClass γ).map proj) (by
      obtain ⟨a, ha⟩ := exists_representsLoop p ((inclFrames hNP).comp γ)
      obtain ⟨b, hb⟩ := exists_representsLoop q ((inclFrames hNQ).comp γ)
      have h1 := isRestriction_iff.1 hs₀ γ _ a (representsLoop_circleClass γ) ha
      have h2 := isRestriction_iff.1 ht₀ γ _ b (representsLoop_circleClass γ) hb
      have h3 := hα' (circleClass γ)
      rw [h1, h2, hst a b ha hb] at h3
      exact left_eq_mul.1 h3)) (proj (inclFrames hNQ (γ 1)))
  obtain ⟨v, hv, -⟩ := exists_isRestriction_union (t := SpinStructureB.twist β t₁) hNP hNQ hPU hQU
    hN hU hs₀ (isRestriction_iff.2 fun δ a b ha hb => by
      rw [hα' a]
      refine congrArg₂ (· * ·) (isRestriction_iff.1 ht₂ δ a b ha hb) ?_
      exact hβ _ _ _ (ha.map proj) (hb.map proj)) w
  exact ⟨v, hv⟩

end FurtherNotions.SpinSurface

end
