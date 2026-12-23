/-
Every sign function comes from a spin structure.
-/
import Canon.Lemmas.Links2.SkeinSign.Barrett
import Canon.Lemmas.Links2.SkeinSign.Character
import Canon.Lemmas.Links2.SkeinSign.LoopGluing
import Canon.Lemmas.Links2.SkeinSign.SpinSign
import Canon.Lemmas.Skein.LinkingSign

/-!
# Sign functions and spin structures

A function with values `1` and `-1` on the framed links of a connected oriented 3-manifold that is
the same for isotopic links, changes when a crossing is smoothed, does not change when a trivial
framed knot is added, and is multiplicative for disjoint unions, is the sign given by a spin
structure. In particular the manifold has a spin structure if there is such a function.

If the manifold has a spin structure, the quotient of the given function by the sign of that spin
structure comes from a character of the fundamental group, and the spin structure is changed by it.
In general every point has a connected open neighbourhood with a spin structure. Changed in this
way, these local spin structures have the same signs, so they agree where they meet, and they are
glued along their characters on loops of frames.

## Main statements

* `Published2.SkeinSign.exists_spinStructure`: a manifold with such a function has a spin structure.
* `Published2.SkeinSign.isBarrettSign_iff`: the Barrett signs are these functions.
* `Published2.SkeinSign.IsBarrettSign.iff_exists_characterValue`: change of the spin structure.
-/

open Set Topology Module Manifold FundamentalGroup TopologicalSpace
open scoped Manifold ContDiff
open Skein FurtherNotions.SpinSurface Published2.Links.FrameSign

noncomputable section

namespace Published2.SkeinSign

universe v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : Manifold.Orientation I M} {s : FramedLink I M → ℤˣ}

/-- A sign function restricts to a sign function of an embedded manifold. -/
theorem IsSignFunction.comp_map {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
    {N : Type v} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    {oN : Manifold.Orientation I' N} (hs : IsSignFunction o s) {j : N → M}
    (hj : ContMDiff I' I ∞ j) (hinj : Function.Injective j) (ho : oN.Preserves o j) :
    IsSignFunction oN fun L : FramedLink I' N => s (L.map j) where
  eq_of_isotopic _ _ h := hs.eq_of_isotopic _ _ (h.map hj hinj ho)
  eq_neg_of_smoothing _ _ _ h := hs.eq_neg_of_smoothing _ _ _ (h.map hj hinj ho)
  eq_of_trivialUnion _ _ h := hs.eq_of_trivialUnion _ _ (h.map hj hinj ho)
  eq_mul_of_union _ _ _ hd h := by
    refine hs.eq_mul_of_union _ _ _ ?_ ?_
    · rw [FramedLink.coe_map hj hinj ho, FramedLink.coe_map hj hinj ho]
      exact (disjoint_image_iff hinj).2 hd
    · rw [FramedLink.coe_map hj hinj ho, FramedLink.coe_map hj hinj ho,
        FramedLink.coe_map hj hinj ho, h, image_union]

/-- Two sign functions differ by a character of the fundamental group. -/
theorem IsSignFunction.exists_characterValue [ConnectedSpace M] (hE : 3 = finrank ℝ E)
    (hs : IsSignFunction o s) {t : FramedLink I M → ℤˣ} (ht : IsSignFunction o t) (x : M) :
    ∃ χ : FundamentalGroup M x →* ℤˣ, ∀ L, t L = s L * L.characterValue x χ := by
  obtain ⟨χ, hχ⟩ := exists_eq_characterValue (r := fun L => s L * t L) o hE.symm x
    (fun L L' hL => by rw [hs.eq_of_isotopic L L' hL, ht.eq_of_isotopic L L' hL])
    (fun L L₀ L₁ hL => by
      obtain ⟨h₀, h₁⟩ := hs.eq_neg_of_smoothing L L₀ L₁ hL
      obtain ⟨h₀', h₁'⟩ := ht.eq_neg_of_smoothing L L₀ L₁ hL
      rw [h₀, h₁, h₀', h₁', neg_mul_neg]
      exact ⟨rfl, rfl⟩)
    (fun L L' hL => by rw [hs.eq_of_trivialUnion L L' hL, ht.eq_of_trivialUnion L L' hL])
    (fun L L' L'' hd hL => by
      rw [hs.eq_mul_of_union L L' L'' hd hL, ht.eq_mul_of_union L L' L'' hd hL, mul_mul_mul_comm])
  exact ⟨χ, fun L => by rw [← hχ, ← mul_assoc, Int.units_mul_self, one_mul]⟩

/-- If the manifold has a spin structure, every sign function is the sign of one. -/
theorem exists_spinSign_eq [ConnectedSpace M] (h : 3 = finrank ℝ E) (hs : IsSignFunction o s)
    {p₀ : OrientedFrameBundle o} (σ₀ : SpinStructureB o p₀) :
    ∃ σ : SpinStructureB o p₀, ∀ L, spinSign σ L = s L := by
  have ht := isBarrettSign_iff_exists_spinSign.2 ⟨h, p₀, σ₀, rfl⟩
  obtain ⟨χ, hχ⟩ := hs.exists_characterValue h ht.isSignFunction (OrientedFrameBundle.proj p₀)
  refine ⟨σ₀.twist χ, fun L => ?_⟩
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have h1 := (isSpinSign_twist_iff χ hL _).1 (isSpinSign_spinSign (σ := σ₀.twist χ) h hb hL)
  rw [isSpinSign_iff_eq_spinSign h hb hL, hχ] at h1
  exact mul_right_cancel h1

/-- A connected subset of an open set lies in a connected open part. -/
theorem exists_connectedSpace_opens {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {W : Opens X} {C : Set X} (hC : IsConnected C) (hCW : C ⊆ W) :
    ∃ N : Opens X, C ⊆ N ∧ N ≤ W ∧ ConnectedSpace N := by
  obtain ⟨x, hx⟩ := hC.nonempty
  exact ⟨⟨connectedComponentIn W x, W.isOpen.connectedComponentIn⟩,
    hC.isPreconnected.subset_connectedComponentIn hx hCW, connectedComponentIn_subset _ _,
    Subtype.connectedSpace (isConnected_connectedComponentIn_iff.2 (hCW hx))⟩

section Opens

variable {U V : Opens M} [ConnectedSpace U] [ConnectedSpace V]
  {p : OrientedFrameBundle (o.restrictOpens U)} {q : OrientedFrameBundle (o.restrictOpens V)}

/-- The signs for the spin structure `σ` of the open set `U` are the values of `s`. -/
def Fits (s : FramedLink I M → ℤˣ) (σ : SpinStructureB (o.restrictOpens U) p) : Prop :=
  ∀ K : FramedLink I U, spinSign σ K = s (K.map Subtype.val)

omit [ConnectedSpace V] in
/-- An open set with a spin structure has one whose signs are the values of a given sign function.
-/
theorem exists_fits (hE : 3 = finrank ℝ E) (hs : IsSignFunction o s)
    (σ₀ : SpinStructureB (o.restrictOpens U) p) :
    ∃ σ : SpinStructureB (o.restrictOpens U) p, Fits s σ :=
  exists_spinSign_eq hE (hs.comp_map contMDiff_subtype_val Subtype.val_injective
    (o.restrictOpens_preserves U)) σ₀

/-- Spin structures of open sets with the same signs restrict to each other. -/
theorem Fits.isRestriction (hE : 3 = finrank ℝ E) {σ : SpinStructureB (o.restrictOpens U) p}
    {τ : SpinStructureB (o.restrictOpens V) q} (hσ : Fits s σ) (hτ : Fits s τ) (h : U ≤ V) :
    IsRestriction h σ τ := by
  obtain ⟨σ', hσ'⟩ := exists_isRestriction h p τ
  suffices e : σ = σ' from e ▸ hσ'
  refine eq_of_spinSign_eq hE fun K => ?_
  obtain ⟨n, b, hb, hK⟩ := K.exists_bands
  have hi : ContMDiff I I ∞ fun x : U => (⟨x, h x.2⟩ : V) := contMDiff_inclusion h
  have hinj : Function.Injective fun x : U => (⟨x, h x.2⟩ : V) := fun x y e =>
    Subtype.ext (congrArg (fun z : V => (z : M)) e)
  have hb' := hb.comp_of_preserves hi hinj (preserves_inclusion (o := o) h)
  let K' : FramedLink I V := ⟨_, n, _, hb', rfl⟩
  have h1 := isSpinSign_push (preserves_inclusion h) hinj hi (isRestriction_iff.1 hσ')
    (isSpinSign_spinSign (σ := σ') hE hb hK)
  have h2 : (K'.map Subtype.val : FramedLink I M) = K.map Subtype.val := FramedLink.ext (by
    rw [FramedLink.coe_map contMDiff_subtype_val Subtype.val_injective
        (o.restrictOpens_preserves V), FramedLink.coe_map contMDiff_subtype_val
        Subtype.val_injective (o.restrictOpens_preserves U), show (K : Set U) = bandSet b from hK]
    ext x
    constructor
    · rintro ⟨_, ⟨i, a, t, ht, rfl⟩, rfl⟩
      exact ⟨_, ⟨i, a, t, ht, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, a, t, ht, rfl⟩, rfl⟩
      exact ⟨_, ⟨i, a, t, ht, rfl⟩, rfl⟩)
  rw [(isSpinSign_iff_eq_spinSign hE hb' (L := K') rfl _).1 h1, hσ K, hτ K', h2]

/-- Spin structures of two open sets with the same signs agree on the loops of frames over the
intersection. -/
theorem Fits.apply_eq [FiniteDimensional ℝ E] (hE : 3 = finrank ℝ E) (hs : IsSignFunction o s)
    {σ : SpinStructureB (o.restrictOpens U) p} {τ : SpinStructureB (o.restrictOpens V) q}
    (hσ : Fits s σ) (hτ : Fits s τ) {γ : C(Circle, OrientedFrameBundle (o.restrictOpens U))}
    {δ : C(Circle, OrientedFrameBundle (o.restrictOpens V))}
    (h : (openFrames o U).comp γ = (openFrames o V).comp δ)
    {a : FundamentalGroup (OrientedFrameBundle (o.restrictOpens U)) p}
    {b : FundamentalGroup (OrientedFrameBundle (o.restrictOpens V)) q}
    (ha : RepresentsLoop a γ) (hb : RepresentsLoop b δ) : σ.1 a = τ.1 b := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  have hz (z) : openFrames o U (γ z) = openFrames o V (δ z) := DFunLike.congr_fun h z
  obtain ⟨N, hCN, hN, hNc⟩ := exists_connectedSpace_opens (W := U ⊓ V)
    (isConnected_range ((OrientedFrameBundle.proj.comp ((openFrames o U).comp γ)).continuous)) (by
      rintro _ ⟨z, rfl⟩
      refine ⟨(OrientedFrameBundle.proj (γ z)).2, ?_⟩
      have h1 := congrArg OrientedFrameBundle.proj (hz z)
      exact (show OrientedFrameBundle.proj (openFrames o U (γ z)) ∈ V from
        h1 ▸ (OrientedFrameBundle.proj (δ z)).2))
  obtain ⟨ℓ, hℓ⟩ := exists_openFrames_eq (V := N) ((openFrames o U).comp γ) fun z => hCN ⟨z, rfl⟩
  have hNU : N ≤ U := hN.trans inf_le_left
  have hNV : N ≤ V := hN.trans inf_le_right
  obtain ⟨ρ₀, -⟩ := exists_isRestriction hNU (ℓ 1) σ
  obtain ⟨ρ, hρ⟩ := exists_fits hE hs ρ₀
  have key {W : Opens M} (hW : N ≤ W) {β : C(Circle, OrientedFrameBundle (o.restrictOpens W))}
      (hβ : ∀ z, openFrames o N (ℓ z) = openFrames o W (β z)) : (inclFrames hW).comp ℓ = β :=
    ContinuousMap.ext fun z =>
      (OrientedFrameBundle.isEmbedding_push (o.restrictOpens_preserves W) contMDiff_subtype_val
        IsEmbedding.subtypeVal).injective ((openFrames_inclFrames hW (ℓ z)).trans (hβ z))
  have h1 := isRestriction_iff.1 (hρ.isRestriction hE hσ hNU) ℓ _ a (representsLoop_circleClass ℓ)
    (by rwa [key hNU hℓ])
  have h2 := isRestriction_iff.1 (hρ.isRestriction hE hτ hNV) ℓ _ b (representsLoop_circleClass ℓ)
    (by rwa [key hNV fun z => (hℓ z).trans (hz z)])
  exact h1.symm.trans h2

end Opens

/-- The open set `U` is connected and has a spin structure. -/
def HasSpin (o : Manifold.Orientation I M) (U : Opens M) : Prop :=
  ∃ (_ : ConnectedSpace U) (p : OrientedFrameBundle (o.restrictOpens U)),
    Nonempty (SpinStructureB (o.restrictOpens U) p)

/-- **Gluing of spin structures.** If there is a sign function, the union of two connected open
sets with spin structures that meet has a spin structure. -/
theorem HasSpin.sup [FiniteDimensional ℝ E] (hE : 3 = finrank ℝ E) (hs : IsSignFunction o s)
    {U V : Opens M} (hU : HasSpin o U) (hV : HasSpin o V) {x : M} (hxU : x ∈ U) (hxV : x ∈ V) :
    HasSpin o (U ⊔ V) := by
  obtain ⟨_, p, ⟨σ₀⟩⟩ := hU
  obtain ⟨_, q, ⟨τ₀⟩⟩ := hV
  obtain ⟨σ, hσ⟩ := exists_fits hE hs σ₀
  obtain ⟨τ, hτ⟩ := exists_fits hE hs τ₀
  have hc : ConnectedSpace (U ⊔ V : Opens M) := Subtype.connectedSpace
    (IsConnected.union ⟨x, hxU, hxV⟩ (isConnected_iff_connectedSpace.2 ‹_›)
      (isConnected_iff_connectedSpace.2 ‹_›))
  have := pathConnectedSpace_frames p
  have := pathConnectedSpace_frames q
  let i := inclFrames (o := o) (le_sup_left : U ≤ U ⊔ V)
  let j := inclFrames (o := o) (le_sup_right : V ≤ U ⊔ V)
  have hcov : ∀ r : OrientedFrameBundle (o.restrictOpens (U ⊔ V)), r ∈ range i ∨ r ∈ range j :=
    fun r => r.1.1.2.imp (mem_range_inclFrames _).2 (mem_range_inclFrames _).2
  obtain ⟨f, hf, hf'⟩ := exists_isLoopPullback_union (isOpenEmbedding_inclFrames le_sup_left)
    (isOpenEmbedding_inclFrames le_sup_right) (eq_univ_of_forall hcov) (f := σ.1) (g := τ.1)
    (fun γ δ h a b => Fits.apply_eq hE hs hσ hτ (ContinuousMap.ext fun z => by
      have h1 := congrArg (openFrames o (U ⊔ V)) (DFunLike.congr_fun h z)
      exact ((openFrames_inclFrames le_sup_left (γ z)).symm.trans h1).trans
        (openFrames_inclFrames le_sup_right (δ z)))) (i p)
  refine ⟨hc, i p, ⟨f, fun r k l hkl a ha => ?_⟩⟩
  rcases hcov r with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨b, hb⟩ := exists_representsLoop p (OrientedFrameBundle.rotationLoop y k l hkl)
    rw [← hf _ b a hb (by rw [OrientedFrameBundle.pushMap_comp_rotationLoop]; exact ha)]
    exact σ.2 _ _ _ _ b hb
  · obtain ⟨b, hb⟩ := exists_representsLoop q (OrientedFrameBundle.rotationLoop y k l hkl)
    rw [← hf' _ b a hb (by rw [OrientedFrameBundle.pushMap_comp_rotationLoop]; exact ha)]
    exact τ.2 _ _ _ _ b hb

omit [T2Space M] in
/-- Every point of a 3-manifold has a connected open neighbourhood with a parallelization. -/
theorem exists_isParallelization (h : 3 = finrank ℝ E) (x : M) :
    ∃ (U : Opens M) (τ : TangentBundle I U → Fin 3 → ℝ), x ∈ U ∧ ConnectedSpace U ∧
      Skein.FrameSign.IsParallelization I τ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (h ▸ three_pos)
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E _ x
  let U : Opens M := ⟨connectedComponentIn e.baseSet x, e.open_baseSet.connectedComponentIn⟩
  have hU : ∀ y : U, (y : M) ∈ e.baseSet := fun y => connectedComponentIn_subset _ _ y.2
  let L : E ≃L[ℝ] (Fin 3 → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_fin_fun, h])
  let A (y : U) : TangentSpace I (y : M) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    (e.linearEquivAt ℝ (y : M) (hU y)).trans L.toLinearEquiv
  have hτ (y : U) (v : TangentSpace I y) :
      L (e (tangentMap I I (Subtype.val : U → M) ⟨y, v⟩)).2 = A y v := by
    rw [tangentMap_val]
    rfl
  refine ⟨U, fun v => L (e (tangentMap I I (Subtype.val : U → M) v)).2,
    mem_connectedComponentIn hx,
    Subtype.connectedSpace (isConnected_connectedComponentIn_iff.2 hx), ?_, fun y v w => ?_,
    fun y c v => ?_, fun y v hv => ?_⟩
  · have hc := (contMDiff_subtype_val (I := I) (n := 1) (U := U)).continuous_tangentMap le_rfl
    exact L.continuous.comp (continuous_snd.comp (e.continuousOn.comp_continuous hc fun v =>
      e.mem_source.2 (hU v.1)))
  · rw [hτ, hτ, hτ]
    exact map_add (A y) _ _
  · rw [hτ, hτ]
    exact map_smul (A y) c _
  · rw [hτ] at hv
    exact (A y).map_eq_zero_iff.1 hv

omit [T2Space M] in
/-- Every point of an oriented 3-manifold has a connected open neighbourhood with a spin
structure. -/
theorem exists_hasSpin (h : 3 = finrank ℝ E) (o : Manifold.Orientation I M) (x : M) :
    ∃ U, x ∈ U ∧ HasSpin o U := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (h ▸ three_pos)
  obtain ⟨U, τ, hx, hU, hτ⟩ := exists_isParallelization (I := I) h x
  obtain ⟨p, -⟩ := OrientedFrameBundle.exists_proj_eq (o.restrictOpens U) (h ▸ three_pos) ⟨x, hx⟩
  exact ⟨U, hx, hU, p, ⟨parallelSpin hτ h p⟩⟩

/-- **Spin structures from a sign function.** A connected 3-manifold with a sign function has a
spin structure. -/
theorem exists_spinStructure [ConnectedSpace M] (hE : 3 = finrank ℝ E) (hs : IsSignFunction o s) :
    ∃ p₀ : OrientedFrameBundle o, Nonempty (SpinStructureB o p₀) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (hE ▸ three_pos)
  have hloc := exists_hasSpin hE o
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  let ι := {U : Opens M // x₀ ∈ U ∧ HasSpin o U}
  have hsup (U V : ι) : HasSpin o (U.1 ⊔ V.1) := U.2.2.sup hE hs V.2.2 U.2.1 V.2.1
  -- the sets of the family cover the manifold
  have hcov : ⋃ U : ι, (U.1 : Set M) = univ := by
    refine IsClopen.eq_univ ⟨isClosed_of_closure_subset fun x hx => ?_,
      isOpen_iUnion fun U => U.1.isOpen⟩ ?_
    · obtain ⟨V, hxV, hV⟩ := hloc x
      obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 hx V V.isOpen hxV
      obtain ⟨U, hyU⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨⟨U.1 ⊔ V, Or.inl U.2.1, U.2.2.sup hE hs hV hyU hyV⟩, Or.inr hxV⟩
    · obtain ⟨U, hxU, hU⟩ := hloc x₀
      exact ⟨x₀, mem_iUnion.2 ⟨⟨U, hxU, hU⟩, hxU⟩⟩
  choose hc p hp using fun U : ι => U.2.2
  choose σ hσ using fun U : ι => exists_fits hE hs (hp U).some
  have (U : ι) := pathConnectedSpace_frames (p U)
  obtain ⟨U₀, -⟩ := mem_iUnion.1 (hcov.ge (mem_univ x₀))
  have : Nonempty ι := ⟨U₀⟩
  have := pathConnectedSpace_frames (openFrames o U₀.1 (p U₀))
  have hr (U : ι) (r : OrientedFrameBundle o) :
      r ∈ range (openFrames o U.1) ↔ OrientedFrameBundle.proj r ∈ U.1 := by
    rw [OrientedFrameBundle.range_push, Subtype.range_coe]
    rfl
  obtain ⟨f, hf⟩ := exists_isLoopPullback_directed (j := fun U : ι => openFrames o U.1)
    (fun U => ⟨OrientedFrameBundle.isEmbedding_push _ _ IsEmbedding.subtypeVal, by
      rw [Set.ext (hr U)]
      exact U.1.isOpen.preimage OrientedFrameBundle.proj.continuous⟩)
    (fun U V => ⟨⟨U.1 ⊔ V.1, Or.inl U.2.1, hsup U V⟩,
      fun r hr' => (hr _ r).2 (Or.inl ((hr U r).1 hr')),
      fun r hr' => (hr _ r).2 (Or.inr ((hr V r).1 hr'))⟩)
    (eq_univ_of_forall fun r => by
      obtain ⟨U, hU⟩ := mem_iUnion.1 (hcov.ge (mem_univ (OrientedFrameBundle.proj r)))
      exact mem_iUnion.2 ⟨U, (hr U r).2 hU⟩) (f := fun U => (σ U).1)
    (fun U V γ δ h a b => Fits.apply_eq hE hs (hσ U) (hσ V) h) (openFrames o U₀.1 (p U₀))
  refine ⟨_, ⟨f, fun r k l hkl a ha => ?_⟩⟩
  obtain ⟨U, hU⟩ := mem_iUnion.1 (hcov.ge (mem_univ (OrientedFrameBundle.proj r)))
  obtain ⟨y, rfl⟩ := (hr U r).2 hU
  obtain ⟨b, hb⟩ := exists_representsLoop (p U) (OrientedFrameBundle.rotationLoop y k l hkl)
  rw [← hf U _ b a hb (by rw [OrientedFrameBundle.pushMap_comp_rotationLoop]; exact ha)]
  exact (σ U).2 _ _ _ _ b hb

/-- **The Barrett signs of a connected 3-manifold** are the sign functions. -/
theorem isBarrettSign_iff [ConnectedSpace M] (hE : 3 = finrank ℝ E) :
    IsBarrettSign o s ↔ IsSignFunction o s := by
  refine ⟨fun hs => hs.isSignFunction, fun hs => ?_⟩
  obtain ⟨p₀, ⟨σ₀⟩⟩ := exists_spinStructure hE hs
  obtain ⟨σ, hσ⟩ := exists_spinSign_eq hE hs σ₀
  exact isBarrettSign_iff_exists_spinSign.2 ⟨hE, p₀, σ, funext hσ⟩

/-- **Change of the spin structure.** The products of a Barrett sign with the values of the
characters `π₁(M, x) → {1, -1}` on the core curves are exactly the Barrett signs. -/
theorem IsBarrettSign.iff_exists_characterValue [ConnectedSpace M] (hs : IsBarrettSign o s) (x : M)
    {t : FramedLink I M → ℤˣ} : IsBarrettSign o t ↔
      ∃ χ : FundamentalGroup M x →* ℤˣ, ∀ L, t L = s L * L.characterValue x χ := by
  have hE := (isBarrettSign_iff_exists_spinSign.1 hs).1
  have hs' := hs.isSignFunction
  refine ⟨fun ht => hs'.exists_characterValue hE ht.isSignFunction x,
    fun ⟨χ, hχ⟩ => (isBarrettSign_iff hE).2 ⟨fun L L' h => ?_, fun L L₀ L₁ h => ?_,
      fun L L' h => ?_, fun L L' L'' hd hu => ?_⟩⟩
  · rw [hχ, hχ, hs'.eq_of_isotopic L L' h, FramedLink.characterValue_eq_of_isotopic h x χ]
  · obtain ⟨h₀, h₁⟩ := hs'.eq_neg_of_smoothing L L₀ L₁ h
    obtain ⟨e₀, e₁⟩ := FramedLink.characterValue_skeinTriple h x χ
    rw [hχ, hχ, hχ, h₀, h₁, e₀, e₁, neg_mul]
    exact ⟨rfl, rfl⟩
  · rw [hχ, hχ, hs'.eq_of_trivialUnion L L' h, FramedLink.characterValue_trivialUnion h x χ]
  · rw [hχ, hχ, hχ, hs'.eq_mul_of_union L L' L'' hd hu, FramedLink.characterValue_union hd hu x χ,
      mul_mul_mul_comm]

end Published2.SkeinSign

end
