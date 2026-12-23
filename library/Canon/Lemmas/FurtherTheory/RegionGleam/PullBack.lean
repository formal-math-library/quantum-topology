/-
Line fields carried between cut-open surfaces of one region.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.CutSurfaceUnique
import Canon.Topology.PiecewiseLinear.Shadow.Gleam

/-!
# Line fields on a given cut-open surface

Two cut-open surfaces of a region are homeomorphic over the polyhedron, so a line field on one
gives a line field on the other with the same gleam.

## Main results

* `FurtherTheory.RegionGleam.isCutSurface`: the surface of a line field is a cut-open surface.
* `FurtherTheory.RegionGleam.pullBack`, `gleam_pullBack`: the transfer.
* `FurtherTheory.RegionGleam.exists_over`: the homeomorphism for two line fields of a region.
-/

noncomputable section

open Set Topology Filter Geometry Geometry.SimplicialComplex

namespace FurtherTheory.RegionGleam

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X D : Set E}

/-- The surface of a line field is a cut-open surface. -/
theorem isCutSurface (L : RegionLineField ω X D) : IsCutSurface X D L.surface L.map :=
  ⟨L.surface_manifold, L.map_isPL, L.map_immersive, L.map_interior, L.map_boundary⟩

section Transfer

variable {k k' : ℕ} {f : (Fin k → ℝ) → E} {f' : (Fin k' → ℝ) → E} {C B : Set (Fin k → ℝ)}
  {C' B' : Set (Fin k' → ℝ)} {φ : (Fin k → ℝ) → Fin k' → ℝ}
  (hc : ContinuousOn φ C) (hm : MapsTo φ C C') (hi : InjOn φ C) (he : EqOn (f' ∘ φ) f C)
  {x : Fin k → ℝ} (hx : x ∈ C)

include hc hm hi he hx

omit [DecidableEq E] in
/-- An adapted chart is one for the pulled back sheet. -/
theorem isAdaptedChart_pullBack {W X : Set E} {g : (Fin 4 → ℝ) → E} {N : Set (Fin k' → ℝ)}
    (h : IsAdaptedChart W X C' f' (φ x) g N) :
    IsAdaptedChart W X C f x g (C ∩ φ ⁻¹' N) := by
  obtain ⟨hg, hgW, hnhds, hg0, -, hN, hinj, hplane, hX⟩ := h
  refine ⟨hg, hgW, he hx ▸ hnhds, hg0.trans (he hx), inter_subset_left,
    inter_mem self_mem_nhdsWithin ((hc x hx).tendsto_nhdsWithin hm hN), ?_, ?_, hX⟩
  · intro a ha b hb hab
    exact hi ha.1 hb.1 (hinj ha.2 hb.2 ((he ha.1).trans (hab.trans (he hb.1).symm)))
  · intro y hy
    obtain ⟨q, hq, hq0, hgq⟩ := hplane _ hy.2
    exact ⟨q, hq, hq0, hgq.trans (he hy.1)⟩

omit [DecidableEq E] in
/-- Push-offs pull back to push-offs. -/
theorem isPushOffAt_pullBack {W X : Set E} {P : (Fin k' → ℝ) → ℝ → Sym2 E}
    (hB : ∀ y ∈ C, y ∈ B ↔ φ y ∈ B') (h : IsPushOffAt W X C' B' f' P (φ x)) :
    IsPushOffAt W X C B f (fun y => P (φ y)) x := by
  obtain ⟨g, N, ε, a, b, hg, htwo, hε, hab, h0, hpos⟩ := h
  refine ⟨g, C ∩ φ ⁻¹' N, ε, fun y => a (φ y), fun y => b (φ y),
    isAdaptedChart_pullBack hc hm hi he hx hg, fun hxB => htwo ((hB x hx).1 hxB), hε, ?_, ?_, ?_⟩
  · exact hab.comp (((hc.mono inter_subset_left).comp continuousOn_fst fun z hz => hz.1).prodMk
      continuousOn_snd) fun z hz => ⟨hz.1.2, hz.2⟩
  · intro y hy
    obtain ⟨ha, hb, hga, hgb⟩ := h0 _ hy.2
    exact ⟨ha, hb, hga.trans (he hy.1), hgb.trans (he hy.1)⟩
  · intro y hy s hs
    obtain ⟨ha, hb, hP, hna, hnb, hside, hoff⟩ := hpos _ hy.2 s hs
    exact ⟨ha, hb, hP, hna, hnb, fun hyB => hside ((hB y hy.1).1 hyB),
      fun hyB => hoff fun h => hyB ((hB y hy.1).2 h)⟩

/-- An index pulls back to the same index. -/
theorem hasIndexAt_pullBack {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E}
    {P : (Fin k' → ℝ) → ℝ → Sym2 E} {S : Finset (Fin k → ℝ)} {S' : Finset (Fin k' → ℝ)} {c : ℝ}
    (hsurj : SurjOn φ C C') (hB : ∀ y ∈ C, y ∈ B ↔ φ y ∈ B')
    (hS : ∀ y ∈ C, y ∈ S → φ y ∈ S') (h : HasIndexAt ω X C' B' f' P S' (φ x) c) :
    HasIndexAt ω X C B f (fun y => P (φ y)) S x c := by
  obtain ⟨g, N, r, hg, hpos, hr, hNS, hdisc, hev⟩ := h
  have hNC : N ⊆ C' := hg.2.2.2.2.1
  refine ⟨g, C ∩ φ ⁻¹' N, r, isAdaptedChart_pullBack hc hm hi he hx hg, hpos, hr, ?_, ?_, ?_⟩
  · exact fun y hy => ⟨fun hyB => (hNS _ hy.2).1 ((hB y hy.1).1 hyB),
      fun hyS => hi hy.1 hx ((hNS _ hy.2).2 (hS y hy.1 hyS))⟩
  · intro q hq
    obtain ⟨y', hy', hfy'⟩ := hdisc q hq
    obtain ⟨y, hy, rfl⟩ := hsurj (hNC hy')
    exact ⟨y, ⟨hy, hy'⟩, (he hy).symm.trans hfy'⟩
  · intro r' hr'
    filter_upwards [hev r' hr'] with s hs
    obtain ⟨y, a, b, θ, ha, hb, hθ, hθc, hloop⟩ := hs
    refine ⟨fun t => Function.invFunOn φ C (y t), a, b, θ, ha, hb, hθ, hθc, fun t ht => ?_⟩
    obtain ⟨hyN, hfy, hat, hbt, hP, hne, hexp⟩ := hloop t ht
    have hy := hsurj (hNC hyN)
    have hmem := Function.invFunOn_mem hy
    have heq : φ (Function.invFunOn φ C (y t)) = y t := Function.invFunOn_eq hy
    refine ⟨⟨hmem, ?_⟩, ?_, hat, hbt, ?_, hne, hexp⟩
    · show φ _ ∈ N
      rwa [heq]
    · rw [← he hmem, Function.comp_apply, heq]
      exact hfy
    · show P (φ _) s = _
      rw [heq]
      exact hP

end Transfer

/-- The maps `φ`, `ψ` are inverse to each other between the surfaces of two line fields of one
region, continuous, over the polyhedron and boundary to boundary. -/
structure IsOver (L L' : RegionLineField ω X D) (φ : (Fin L.ambientDim → ℝ) → Fin L'.ambientDim → ℝ)
    (ψ : (Fin L'.ambientDim → ℝ) → Fin L.ambientDim → ℝ) : Prop where
  cont : ContinuousOn φ L.surface.space
  cont_inv : ContinuousOn ψ L'.surface.space
  invOn : InvOn ψ φ L.surface.space L'.surface.space
  mapsTo : MapsTo φ L.surface.space L'.surface.space
  mapsTo_inv : MapsTo ψ L'.surface.space L.surface.space
  map_eq : EqOn (L'.map ∘ φ) L.map L.surface.space
  boundary : ∀ y ∈ L.surface.space,
    y ∈ (L.surface.boundary 2).space ↔ φ y ∈ (L'.surface.boundary 2).space

/-- Two line fields of a set of disc points have surfaces carried onto each other. -/
theorem exists_over (hD : D ⊆ discPoints X) (L L' : RegionLineField ω X D) :
    ∃ φ ψ, IsOver L L' φ ψ := by
  obtain ⟨φ, ψ, h1, h2, h3, h4, h5, h6, h7⟩ :=
    (isCutSurface L).exists_map_over (isCutSurface L') hD
  exact ⟨φ, ψ, h1, h2, h3, h4, h5, h6, h7⟩

variable {L L' : RegionLineField ω X D} {φ : (Fin L.ambientDim → ℝ) → Fin L'.ambientDim → ℝ}
  {ψ : (Fin L'.ambientDim → ℝ) → Fin L.ambientDim → ℝ}

/-- The inverse map is onto and one to one. -/
theorem IsOver.bijOn (h : IsOver L L' φ ψ) : BijOn φ L.surface.space L'.surface.space :=
  h.invOn.bijOn h.mapsTo h.mapsTo_inv

/-- A singular point of `L'` is interior. -/
theorem IsOver.singular_mem (h : IsOver L L' φ ψ) {y : Fin L.ambientDim → ℝ}
    (hy : y ∈ L'.singular.image ψ) :
    y ∈ L.surface.space \ (L.surface.boundary 2).space ∧ φ y ∈ L'.singular := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨hzC, hzB⟩ := L'.singular_interior hz
  have he : φ (ψ z) = z := h.invOn.2 hzC
  refine ⟨⟨h.mapsTo_inv hzC, fun hb => hzB ?_⟩, by rwa [he]⟩
  simpa only [he] using (h.boundary _ (h.mapsTo_inv hzC)).1 hb

/-- The line field `L'` carried to the surface of `L`. -/
def pullBack (h : IsOver L L' φ ψ) : RegionLineField ω X D where
  ambientDim := L.ambientDim
  surface := L.surface
  map := L.map
  singular := L'.singular.image ψ
  pair y := L'.pair (φ y)
  index y := L'.index (φ y)
  surface_manifold := L.surface_manifold
  map_isPL := L.map_isPL
  map_immersive := L.map_immersive
  map_interior := L.map_interior
  map_boundary := L.map_boundary
  singular_interior y hy := (h.singular_mem hy).1
  isPushOffAt y hy hys := by
    refine isPushOffAt_pullBack h.cont h.mapsTo h.bijOn.injOn h.map_eq hy
      h.boundary (L'.isPushOffAt _ (h.mapsTo hy) fun hs => hys ?_)
    exact Finset.mem_image.2 ⟨φ y, hs, h.invOn.1 hy⟩
  hasIndexAt y hy :=
    hasIndexAt_pullBack h.cont h.mapsTo h.bijOn.injOn h.map_eq (h.singular_mem hy).1.1
      h.bijOn.surjOn h.boundary (fun _ _ hz => (h.singular_mem hz).2)
      (L'.hasIndexAt _ (h.singular_mem hy).2)

/-- The gleam is kept. -/
theorem gleam_pullBack (h : IsOver L L' φ ψ) : (pullBack h).gleam = L'.gleam := by
  have he : ∀ z ∈ L'.singular, φ (ψ z) = z := fun z hz => h.invOn.2 (L'.singular_interior hz).1
  show ∑ y ∈ L'.singular.image ψ, L'.index (φ y) = ∑ y ∈ L'.singular, L'.index y
  rw [Finset.sum_image fun a ha b hb hab => by rw [← he a ha, ← he b hb, hab]]
  exact Finset.sum_congr rfl fun z hz => by rw [he z hz]

end FurtherTheory.RegionGleam

end
