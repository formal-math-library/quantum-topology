/-
The kernel of a map that is one to one off disjoint discs.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Pieces
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.TorusSpan
import Mathlib.Topology.LocalAtTarget

/-!
# Tubes over disjoint discs

Let `f` be a closed map that is an isomorphism on homology with coefficients in a system of rank one
on the target, and `W` an open set whose complement consists of disjoint flat discs and of points
near which `f` is one to one.  The kernel of `f` over `W` vanishes in degree one, if the surfaces
over the discs are connected, and in degree two it is spanned by the tori over curves that span the
first homology of the surfaces with constant coefficients.

## Main definitions

* `HandleCalculus.Gompf.IsTubeFamily`: the tubes of the discs and of the surfaces over them.

## Main results

* `HandleCalculus.Gompf.IsTubeFamily.eq_zero_of_pushHomology_eq_zero`: the kernel in degree one.
* `HandleCalculus.Gompf.IsTubeFamily.ker_pushHomology_le`: the kernel is spanned by tori.
* `HandleCalculus.Gompf.bijective_pushHomology_restrictPreimage`: isomorphisms over an open part.
-/

open Canon Canon.EdgeTwist Set Function Topology Finsupp Filter
open Published2.Links.LocalCoefficients (edgeTwist_ext)

noncomputable section

namespace HandleCalculus.Gompf

/-- A closed map is a homeomorphism over a set on which it is one to one. -/
theorem isHomeomorph_restrictPreimage {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} (hf : IsClosedMap f) {O : Set Y} (hO : ∀ y ∈ O, ∃! x, f x = y) :
    IsHomeomorph (O.restrictPreimage f) := by
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨f.continuous.restrictPreimage,
    hf.restrictPreimage O, fun x x' h => Subtype.ext ?_, fun y => ?_⟩
  · exact (hO _ x.2).unique rfl (congrArg Subtype.val h).symm
  · obtain ⟨x, hx, -⟩ := hO y y.2
    exact ⟨⟨x, (congrArg (· ∈ O) hx).mpr y.2⟩, Subtype.ext hx⟩

section Family

variable {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y] {F : ι → Type}
  [∀ s, TopologicalSpace (F s)] {R : Type} [CommRing R] {f : C(X, Y)} {W : Set Y}
  {φ : ι → NormalPlane × NormalPlane → Y} {t : ∀ s, F s × NormalPlane → X}

/-- Disjoint tubes are one tube. -/
def sumTube (t : ∀ s, F s × NormalPlane → X) (ht : ∀ s, Continuous (t s)) :
    C((Σ s, F s) × NormalPlane, X) where
  toFun q := t q.1.1 (q.1.2, q.2)
  continuous_toFun :=
    (continuous_sigma (σ := fun s => F s × NormalPlane) (f := fun q => t q.1 q.2) ht).comp
    Homeomorph.sigmaProdDistrib.continuous

/-- Disjoint tubes are one tube. -/
theorem isOpenEmbedding_sumTube (ht : ∀ s, IsOpenEmbedding (t s))
    (hd : Pairwise fun s s' => Disjoint (range (t s)) (range (t s'))) :
    IsOpenEmbedding (sumTube t fun s => (ht s).continuous) := by
  refine .of_continuous_injective_isOpenMap (ContinuousMap.continuous _) ?_ ?_
  · rintro ⟨⟨s, p⟩, v⟩ ⟨⟨s', p'⟩, v'⟩ h
    change t s (p, v) = t s' (p', v') at h
    obtain rfl : s = s' := by_contra fun hs =>
      disjoint_left.1 (hd hs) (mem_range_self (p, v)) ⟨(p', v'), h.symm⟩
    cases (ht s).injective h
    rfl
  · have h : IsOpenMap fun q : (Σ s, F s × NormalPlane) => t q.1 q.2 :=
      isOpenMap_sigma.2 fun s => (ht s).isOpenMap
    exact h.comp Homeomorph.sigmaProdDistrib.isOpenMap

/-- Points of a disjoint union that can be joined lie in the same piece. -/
theorem fst_eq_of_joined {s s' : Σ s, F s} (h : Joined s s') : s.1 = s'.1 := by
  obtain ⟨i, g, -, hg⟩ := h.somePath.continuous.exists_lift_sigma
  have h0 := congrArg Sigma.fst (congrFun hg 0)
  have h1 := congrArg Sigma.fst (congrFun hg 1)
  rw [h.somePath.source] at h0
  rw [h.somePath.target] at h1
  exact h0.trans h1.symm

/-- The contraction of a disjoint union of planes. -/
def contractPlanes (ι : Type) : C(unitInterval × (Σ _ : ι, NormalPlane), Σ _ : ι, NormalPlane) where
  toFun q := ⟨q.2.1, (1 - (q.1 : ℝ)) • q.2.2⟩
  continuous_toFun := (continuous_sigma (σ := fun _ : ι => NormalPlane × unitInterval)
    (f := fun q => (⟨q.1, (1 - (q.2.2 : ℝ)) • q.2.1⟩ : Σ _ : ι, NormalPlane)) fun s =>
      continuous_sigmaMk.comp (by fun_prop)).comp
        (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)

/-- **Tubes over discs.**  The complement of `W` consists of disjoint discs `φ s (x, 0)` with tubes
`φ s`, and of points near which the map `f` is one to one.  The part of the source over a disc has a
tube `t s` with the same normal directions. -/
structure IsTubeFamily (f : C(X, Y)) (W : Set Y) (φ : ι → NormalPlane × NormalPlane → Y)
    (t : ∀ s, F s × NormalPlane → X) : Prop where
  isOpenEmbedding : ∀ s, IsOpenEmbedding (φ s)
  disjoint : Pairwise fun s s' => Disjoint (range (φ s)) (range (φ s'))
  mem_iff : ∀ s p, φ s p ∈ W ↔ p.2 ≠ 0
  isOpenEmbedding_source : ∀ s, IsOpenEmbedding (t s)
  exists_eq : ∀ s q, ∃ x, ∃ r > (0 : ℝ), φ s (x, r • q.2) = f (t s q)
  mem_range : ∀ s x y, f y = φ s (x, 0) → y ∈ range (t s)
  existsUnique : ∀ q ∉ W, (∃ s, q ∈ range (φ s)) ∨ ∀ᶠ q' in 𝓝 q, ∃! x, f x = q'

namespace IsTubeFamily

variable (h : IsTubeFamily f W φ t)
include h

/-- The pieces of the source correspond to those of the target. -/
theorem eq_of_eq {s s' p p'} (hp : f (t s p) = φ s' p') : s = s' := by
  obtain ⟨x, r, -, hx⟩ := h.exists_eq s p
  exact by_contra fun hs => disjoint_left.1 (h.disjoint hs) ⟨_, hx⟩ ⟨_, hp.symm⟩

/-- The tubes of the source are disjoint. -/
theorem disjoint_source : Pairwise fun s s' => Disjoint (range (t s)) (range (t s')) :=
  fun s s' hss => disjoint_left.2 fun x ⟨p, hp⟩ ⟨p', hp'⟩ => hss <| by
    obtain ⟨x', r', -, hx'⟩ := h.exists_eq s' p'
    exact h.eq_of_eq ((congrArg f (hp.trans hp'.symm)).trans hx'.symm)

/-- The tubes, `W` and the part over which the map is one to one cover the target. -/
theorem union_eq_univ : W ∪ range (sumTube φ fun s => (h.isOpenEmbedding s).continuous) ∪
    {q | ∀ᶠ q' in 𝓝 q, ∃! x, f x = q'} = univ := by
  refine eq_univ_iff_forall.2 fun q => ?_
  by_cases hq : q ∈ W
  · exact .inl (.inl hq)
  obtain ⟨s, p, rfl⟩ | hq' := h.existsUnique q hq
  · exact .inl (.inr ⟨(⟨s, p.1⟩, p.2), rfl⟩)
  · exact .inr hq'

/-- **The kernel in degree one vanishes.** -/
theorem eq_zero_of_pushSubset_eq_zero (η : EdgeTwist Y R) (hf : IsClosedMap f) (hW : IsOpen W)
    (hT : ∀ k, Bijective (η.pushHomology f k)) [∀ s, PathConnectedSpace (F s)]
    {x : (η.comap f).Homology (f ⁻¹' W) 1}
    (hx : pushSubset η f (mapsTo_preimage f W) 1 x = 0) : x = 0 := by
  refine Gompf.eq_zero_of_pushSubset_eq_zero η hW isOpen_setOfPred_eventually_nhds h.union_eq_univ
    (isHomeomorph_restrictPreimage hf fun q hq => hq.self_of_nhds)
    (isOpenEmbedding_sumTube h.isOpenEmbedding h.disjoint)
    (isOpenEmbedding_sumTube h.isOpenEmbedding_source h.disjoint_source) (fun q => h.mem_iff _ _)
    (fun q => ?_) (fun x j hx => ?_) hT (contractPlanes ι) (fun j => ?_) (fun j j' hj => ?_)
    (fun q q' p p' hp hp' hj => ?_) hx
  · obtain ⟨x, hx⟩ := h.exists_eq q.1.1 (q.1.2, q.2)
    exact ⟨⟨q.1.1, x⟩, hx⟩
  · obtain ⟨p, rfl⟩ := h.mem_range j.1 j.2 x hx
    exact ⟨(⟨j.1, p.1⟩, p.2), rfl⟩
  · change (⟨j.1, (1 - ((0 : unitInterval) : ℝ)) • j.2⟩ : Σ _ : ι, NormalPlane) = j
    simp
  · change (⟨j.1, (1 - ((1 : unitInterval) : ℝ)) • j.2⟩ : Σ _ : ι, NormalPlane) =
      ⟨j'.1, (1 - ((1 : unitInterval) : ℝ)) • j'.2⟩
    simp [fst_eq_of_joined hj]
  · have h1 : q.1.1 = q'.1.1 :=
      (h.eq_of_eq hp.symm).trans ((congrArg Sigma.fst hj).trans (h.eq_of_eq hp'.symm).symm)
    obtain ⟨⟨s, x⟩, v⟩ := q
    obtain ⟨⟨s', x'⟩, v'⟩ := q'
    obtain rfl : s = s' := h1
    exact (PathConnectedSpace.joined x x').map continuous_sigmaMk

/-- A tube of the source is null-homotopic in the target. -/
theorem nullhomotopic_comp (s : ι) {g : C(F s, X)} {v : NormalPlane} (hg : ∀ p, g p = t s (p, v)) :
    (f.comp g).Nullhomotopic := by
  have h0 (p : F s) : ∃ x, φ s x = f (g p) := by
    obtain ⟨x, r, -, hx⟩ := h.exists_eq s (p, v)
    exact ⟨_, hg p ▸ hx⟩
  choose x hx using h0
  let m : C(F s, NormalPlane × NormalPlane) := ⟨x,
    (h.isOpenEmbedding s).isInducing.continuous_iff.2
      ((f.comp g).continuous.congr fun p => (hx p).symm)⟩
  have h1 : ((⟨φ s, (h.isOpenEmbedding s).continuous⟩ : C(NormalPlane × NormalPlane, Y)).comp
    (ContinuousMap.id _)).comp m = f.comp g := ContinuousMap.ext hx
  exact h1 ▸ ((id_nullhomotopic (NormalPlane × NormalPlane)).comp_right _).comp_left m

/-- **The kernel is spanned by tori** over curves that span the homology of the surfaces. -/
theorem mem_iSup_range_of_pushSubset_eq_zero (η : EdgeTwist Y R) (hf : IsClosedMap f)
    (hW : IsOpen W) (hT : ∀ k, Bijective (η.pushHomology f k)) {κ : ι → Type} {A : Type}
    [TopologicalSpace A] {c : ∀ s, κ s → C(A, F s)} {k : ℕ}
    (hc : ∀ s, ⨆ j, LinearMap.range ((EdgeTwist.trivial (F s) R).pushHomology (c s j) k) = ⊤)
    {τ : ∀ s, κ s → C(A × NormalPlane, X)} (hτ : ∀ s j p, τ s j p = t s (c s j p.1, p.2))
    (hτW : ∀ s j, MapsTo (τ s j) {q | q.2 ≠ 0} (f ⁻¹' W))
    {x : (η.comap f).Homology (f ⁻¹' W) (k + 1)}
    (hx : pushSubset η f (mapsTo_preimage f W) (k + 1) x = 0) :
    x ∈ ⨆ s, ⨆ j, LinearMap.range (pushSubset (η.comap f) (τ s j) (hτW s j) (k + 1)) := by
  let t' := sumTube t fun s => (h.isOpenEmbedding_source s).continuous
  let c' (j : Σ s, κ s) : C(A, Σ s, F s) := (pieceMap j.1).comp (c j.1 j.2)
  have hτ' (j : Σ s, κ s) : tubeOver t' (c' j) = τ j.1 j.2 :=
    ContinuousMap.ext fun p => (hτ j.1 j.2 p).symm
  have key := Gompf.mem_iSup_range_of_pushSubset_eq_zero η hW isOpen_setOfPred_eventually_nhds
    h.union_eq_univ (isHomeomorph_restrictPreimage hf fun q hq => hq.self_of_nhds)
    (isOpenEmbedding_sumTube h.isOpenEmbedding h.disjoint)
    (isOpenEmbedding_sumTube h.isOpenEmbedding_source h.disjoint_source) (fun q => h.mem_iff _ _)
    (fun q => ?_) (fun x j hx => ?_) hT c' (k := k) ?_ (fun j => hτ' j ▸ hτW j.1 j.2) hx
  · refine SetLike.le_def.1 (iSup_le fun j => ?_) key
    refine le_iSup_of_le j.1 (le_iSup_of_le j.2 ?_)
    have h1 : ∀ g (_ : g = τ j.1 j.2) (hg : MapsTo g {q | q.2 ≠ 0} (f ⁻¹' W)),
        LinearMap.range (pushSubset (η.comap f) g hg (k + 1)) ≤
          LinearMap.range (pushSubset (η.comap f) (τ j.1 j.2) (hτW j.1 j.2) (k + 1)) := by
      rintro _ rfl _
      exact le_rfl
    exact h1 _ (hτ' j) _
  · obtain ⟨x, hx⟩ := h.exists_eq q.1.1 (q.1.2, q.2)
    exact ⟨⟨q.1.1, x⟩, hx⟩
  · obtain ⟨p, rfl⟩ := h.mem_range j.1 j.2 x hx
    exact ⟨(⟨j.1, p.1⟩, p.2), rfl⟩
  · rw [eq_top_iff, ← iSup_range_pushHomology_pieceMap, iSup_sigma]
    refine iSup_mono fun s => range_pushHomology_le_iSup _ (pieceMap s) ?_
    let g : C(F s, X) := (linesTube t').comp ((unitSlice _).comp ((unitSlice _).comp (pieceMap s)))
    exact iSup_range_pushHomology_of_nullhomotopic η (h.nullhomotopic_comp s (g := g)
      (v := !₂[-1, -1]) fun _ => rfl) (hc s)

end IsTubeFamily

end Family

section Square

variable {X Y P Q : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  [TopologicalSpace Q] {R : Type} [CommRing R] {k : ℕ}

/-- The homology of a space with a system that comes from a larger space, in a part of the larger
space. -/
def pushPart {θ : EdgeTwist X R} {ζ : EdgeTwist P R} {e : C(P, X)} (hζ : ζ = θ.comap e) {V : Set X}
    (he : ∀ p, e p ∈ V) (k : ℕ) : ζ.Homology univ k →ₗ[R] θ.Homology V k :=
  relMap (pushTwisted R e) (fun _ _ hc => pushTwisted_mem_within e (fun p _ => he p) hc)
    (fun _ c hc => by rw [(Submodule.mem_bot R).1 hc, map_zero]; exact zero_mem _)
    (fun k c => by rw [hζ]; exact θ.boundary_pushTwisted e c) k

/-- The homology of a space that is embedded is that of its image. -/
theorem pushPart_injective {θ : EdgeTwist X R} {ζ : EdgeTwist P R} {e : C(P, X)}
    (hζ : ζ = θ.comap e) (he : IsEmbedding e) {V : Set X} (hr : range e = V) (k : ℕ) :
    Injective (pushPart hζ (fun p => hr ▸ mem_range_self p) k) := by
  subst hζ
  exact (pushSubset_bijective θ he hr k).1

end Square

section Family

variable {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y] {F : ι → Type}
  [∀ s, TopologicalSpace (F s)] {R : Type} [CommRing R] {f : C(X, Y)} {W : Set Y}
  {φ : ι → NormalPlane × NormalPlane → Y} {t : ∀ s, F s × NormalPlane → X} {P Q : Type}
  [TopologicalSpace P] [TopologicalSpace Q]
  {η : EdgeTwist Y R} {θ : EdgeTwist Q R} {i : C(Q, Y)} {i' : C(P, X)} {g : C(P, Q)} {k : ℕ}

/-- The system on the source of a map of parts. -/
theorem comap_eq_comap_comap (hθ : θ = η.comap i) (hg : ∀ p, i (g p) = f (i' p)) :
    θ.comap g = (η.comap f).comap i' := by
  subst hθ
  exact edgeTwist_ext fun γ => congrArg η.val (ContinuousMap.ext fun p => hg _)

/-- The kernel of a map of parts lies in the kernel of the map. -/
theorem pushSubset_pushPart_eq_zero (hθ : θ = η.comap i) (hi : ∀ q, i q ∈ W)
    (hg : ∀ p, i (g p) = f (i' p)) {x : (θ.comap g).Homology univ k}
    (hx : θ.pushHomology g k x = 0) :
    pushSubset η f (mapsTo_preimage f W) k (pushPart (comap_eq_comap_comap hθ hg) (V := f ⁻¹' W)
      (fun p => (congrArg (· ∈ W) (hg p)).mp (hi (g p))) k x) = 0 := by
  refine Eq.trans ?_ ((congrArg (pushPart hθ hi k) hx).trans (map_zero _))
  obtain ⟨z, rfl⟩ := relClass_surjective x
  refine congrArg (relClass _ _ _ k) (Subtype.ext ((pushTwisted_comp f i' z.1).symm.trans
    (Eq.trans ?_ (pushTwisted_comp i g z.1))))
  exact congrArg (fun h => pushTwisted R h k z.1) (ContinuousMap.ext fun p => (hg p).symm)

/-- **The kernel in degree one vanishes.** -/
theorem IsTubeFamily.eq_zero_of_pushHomology_eq_zero (h : IsTubeFamily f W φ t)
    (hf : IsClosedMap f) (hW : IsOpen W) (hT : ∀ k, Bijective (η.pushHomology f k))
    [∀ s, PathConnectedSpace (F s)] (hθ : θ = η.comap i) (hi : ∀ q, i q ∈ W) (hi' : IsEmbedding i')
    (hr : range i' = f ⁻¹' W) (hg : ∀ p, i (g p) = f (i' p)) {x : (θ.comap g).Homology univ 1}
    (hx : θ.pushHomology g 1 x = 0) : x = 0 :=
  pushPart_injective (comap_eq_comap_comap hθ hg) hi' hr 1 <|
    (h.eq_zero_of_pushSubset_eq_zero η hf hW hT (pushSubset_pushPart_eq_zero hθ hi hg hx)).trans
      (map_zero _).symm

/-- The torus over a curve, in a part of the source. -/
theorem range_pushSubset_le {ζ : EdgeTwist P R} {θ : EdgeTwist X R} (hζ : ζ = θ.comap i')
    {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {e : C(A, B)} (he : IsEmbedding e)
    {D : Set B} (hr : range e = D) {V : Set X} (hV : ∀ p, i' p ∈ V) {T : C(B, X)}
    (hT : MapsTo T D V) {τ : C(A, P)} (hτ : ∀ a, i' (τ a) = T (e a)) :
    LinearMap.range (pushSubset θ T hT k) ≤
      (LinearMap.range (ζ.pushHomology τ k)).map (pushPart hζ hV k) := by
  rintro _ ⟨y, rfl⟩
  obtain ⟨y, rfl⟩ := (pushSubset_bijective (θ.comap T) he hr k).2 y
  obtain ⟨⟨z, hz⟩, rfl⟩ := relClass_surjective y
  have h1 : (θ.comap T).comap e = ζ.comap τ := by
    subst hζ
    exact edgeTwist_ext fun γ => congrArg θ.val (ContinuousMap.ext fun a => (hτ _).symm)
  refine ⟨_, ⟨relClass _ _ _ k ⟨z, h1 ▸ hz⟩, rfl⟩, ?_⟩
  refine congrArg (relClass _ _ _ k) (Subtype.ext ((pushTwisted_comp i' τ z).symm.trans
    (Eq.trans ?_ (pushTwisted_comp T e z))))
  exact congrArg (fun h => pushTwisted R h k z) (ContinuousMap.ext hτ)

/-- **The kernel is spanned by tori** over curves that span the homology of the surfaces. -/
theorem IsTubeFamily.ker_pushHomology_le (h : IsTubeFamily f W φ t) (hf : IsClosedMap f)
    (hW : IsOpen W) (hT : ∀ k, Bijective (η.pushHomology f k)) (hθ : θ = η.comap i)
    (hi : ∀ q, i q ∈ W) (hi' : IsEmbedding i') (hr : range i' = f ⁻¹' W)
    (hg : ∀ p, i (g p) = f (i' p)) {κ : ι → Type} {A : Type} [TopologicalSpace A]
    {c : ∀ s, κ s → C(A, F s)}
    (hc : ∀ s, ⨆ j, LinearMap.range ((EdgeTwist.trivial (F s) R).pushHomology (c s j) k) = ⊤)
    {τ : ∀ s, κ s → C(A × {v : NormalPlane // v ≠ 0}, P)}
    (hτ : ∀ s j p, i' (τ s j p) = t s (c s j p.1, p.2)) :
    LinearMap.ker (θ.pushHomology g (k + 1)) ≤
      ⨆ s, ⨆ j, LinearMap.range ((θ.comap g).pushHomology (τ s j) (k + 1)) := by
  intro x hx
  let T (s : ι) (j : κ s) : C(A × NormalPlane, X) := ⟨fun p => t s (c s j p.1, p.2),
    (h.isOpenEmbedding_source s).continuous.comp (by fun_prop)⟩
  have hT' (s j) : MapsTo (T s j) {q | q.2 ≠ 0} (f ⁻¹' W) := fun q hq => by
    obtain ⟨x, r, hr, hx⟩ := h.exists_eq s (c s j q.1, q.2)
    exact (congrArg (· ∈ W) hx).mp ((h.mem_iff s _).2 (smul_ne_zero hr.ne' hq))
  have key := h.mem_iSup_range_of_pushSubset_eq_zero η hf hW hT hc (τ := T) (fun _ _ _ => rfl) hT'
    (pushSubset_pushPart_eq_zero hθ hi hg (LinearMap.mem_ker.1 hx))
  have hr' : range (fun p : A × {v : NormalPlane // v ≠ 0} => (p.1, (p.2 : NormalPlane))) =
      {q | q.2 ≠ 0} := by
    ext q
    exact ⟨fun ⟨p, hp⟩ => hp ▸ p.2.2, fun hq => ⟨(q.1, ⟨q.2, hq⟩), rfl⟩⟩
  obtain ⟨y, hy, hyx⟩ : pushPart (comap_eq_comap_comap hθ hg) (V := f ⁻¹' W)
      (fun p => (congrArg (· ∈ W) (hg p)).mp (hi (g p))) (k + 1) x ∈ (⨆ s, ⨆ j,
        LinearMap.range ((θ.comap g).pushHomology (τ s j) (k + 1))).map (pushPart _ _ _) := by
    simp only [Submodule.map_iSup]
    exact SetLike.le_def.1 (iSup_mono fun s => iSup_mono fun j => range_pushSubset_le _
      (e := ⟨_, by fun_prop⟩) (IsEmbedding.id.prodMap .subtypeVal) hr' _ _ (hτ s j)) key
  exact pushPart_injective (comap_eq_comap_comap hθ hg) hi' hr (k + 1) hyx ▸ hy

end Family

/-- A map is an isomorphism on the homology over an open part, for every system there, if it is
homotopic to a homeomorphism by a homotopy that keeps the part. -/
theorem bijective_pushHomology_restrictPreimage {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)} (e : X ≃ₜ Y) (K : (e : C(X, Y)).Homotopy f) {Q : Set Y}
    (hK : ∀ t x, K (t, x) ∈ Q ↔ f x ∈ Q) {R : Type} [CommRing R] (η : EdgeTwist Q R) (k : ℕ) :
    Bijective (η.pushHomology (f.restrictPreimage Q) k) := by
  have he : ∀ x, e x ∈ Q ↔ f x ∈ Q := fun x => K.apply_zero x ▸ hK 0 x
  let e' : ↥(f ⁻¹' Q) ≃ₜ Q := e.subtype fun x => (he x).symm
  let H : C(unitInterval × ↥(f ⁻¹' Q), Q) :=
    ⟨fun p => ⟨K (p.1, p.2), (hK _ _).2 p.2.2⟩, (K.continuous.comp (by fun_prop)).subtype_mk _⟩
  have h : (e' : C(↥(f ⁻¹' Q), Q)).Homotopic (f.restrictPreimage Q) :=
    ⟨⟨H, fun x => Subtype.ext (K.apply_zero _), fun x => Subtype.ext (K.apply_one _)⟩⟩
  exact pushHomology_bijective_of_homotopic η h
    (pushSubset_bijective η (e := (e' : C(↥(f ⁻¹' Q), Q))) e'.isEmbedding e'.surjective.range_eq k)

end HandleCalculus.Gompf
