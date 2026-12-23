import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.DerivedBlocks
import Canon.Published2.DualBlock
import Canon.Published2.OpenStar

/-!
# Blocks in derived subdivisions

The simplices of a derived subdivision belong to the chains of faces of a complex, and have their
corners at chosen points in these faces. `Canon.GluingSpines.chainSet` is the union of the simplices
that belong to chains in a given set of faces. If the points are the barycentres it is the official
`Published2.DualBlock.spannedBy`. For other points the two are related by the map that moves the
barycentres to these points and is affine on every simplex.

## Main results

* `Published2.Links.DualBlock.blockFaces_eq`: the faces around a face.
* `Published2.Links.DualBlock.chainSet_centroid`: the case of barycentres.
* `Published2.Links.DualBlock.bijOn_spannedBy`: all other points.
-/

open Canon.Ends Canon.GluingSpines Geometry Set

noncomputable section

namespace Published2.Links.DualBlock

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : SimplicialComplex ℝ E)

/-- **The faces around a face agree**: both versions collect the faces that contain `s`. -/
theorem blockFaces_eq (s : Finset E) : blockFaces K s = OpenStar.starFaces K s :=
  rfl

/-- The barycentres of the faces lie in the open faces. -/
theorem isCentreMap_centroid : IsCentreMap K fun s => s.centroid ℝ id := by
  intro s hs
  have hpos : (0 : ℝ) < s.card := Nat.cast_pos.2 (K.nonempty_of_mem_faces hs).card_pos
  refine ⟨fun _ => (s.card : ℝ)⁻¹, fun _ _ => inv_pos.2 hpos, ?_, ?_⟩
  · simp [hpos.ne']
  · change _ = s.centroid ℝ id
    rw [Finset.centroid_eq_centerMass s (K.nonempty_of_mem_faces hs)]
    simp [Finset.centerMass, hpos.ne', Finset.smul_sum]

variable [DecidableEq E]

/-- **Barycentres**: the simplices of the barycentric subdivision that belong to chains of faces in
`S` have the same union in both versions. -/
theorem chainSet_centroid (S : Set (Finset E)) :
    chainSet K (fun s => s.centroid ℝ id) S = DualBlock.spannedBy K S := by
  ext x
  simp only [chainSet, DualBlock.spannedBy, mem_iUnion, exists_prop, Finset.coe_image]
  constructor
  · rintro ⟨C, ⟨⟨hC, hch⟩, hCS⟩, hx⟩
    refine ⟨C, ⟨⟨?_, hC, fun s hs t ht _ => hch s hs t ht⟩, fun s hs => hCS hs⟩, hx⟩
    exact Finset.coe_nonempty.1 (image_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hx⟩))
  · rintro ⟨C, ⟨⟨-, hC, hch⟩, hCS⟩, hx⟩
    exact ⟨C, ⟨⟨hC, fun s hs t ht => hch.total hs ht⟩, hCS⟩, hx⟩

variable {K} {c d : Finset E → E}

/-- The map of a complex that moves the points `d s` of its faces to the points `c s` and is affine
on every simplex of the derived subdivision. -/
def recentre (hd : IsCentreMap K d) (c : Finset E → E) : E → E :=
  Canon.vertexMap (derived K d hd) fun v => c (Function.invFunOn d K.faces v)

/-- The map is affine on the simplices of the derived subdivision. -/
theorem recentre_sum (hd : IsCentreMap K d) {C : Finset (Finset E)} (hC : IsFaceChain K C)
    {l : Finset E → ℝ} (hl : ∀ s ∈ C, 0 ≤ l s) (hl1 : ∑ s ∈ C, l s = 1) :
    recentre hd c (∑ s ∈ C, l s • d s) = ∑ s ∈ C, l s • c s := by
  have hinj : InjOn d C := hd.injOn.mono hC.1
  have hinv (s : Finset E) (hs : s ∈ C) : Function.invFunOn d K.faces (d s) = s :=
    hd.injOn.leftInvOn_invFunOn (hC.1 s hs)
  have hface : C.image d ∈ (derived K d hd).faces :=
    ⟨C, hC, Finset.nonempty_of_sum_ne_zero (hl1 ▸ one_ne_zero), rfl⟩
  have hsum : ∑ v ∈ C.image d, l (Function.invFunOn d K.faces v) • v = ∑ s ∈ C, l s • d s := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun s hs => by rw [hinv s hs]
  have hbary := Canon.bary_eq hface (w := fun v => l (Function.invFunOn d K.faces v))
    (fun v hv => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv
      simpa only [hinv s hs] using hl s hs)
    (by
      rw [Finset.sum_image hinj, ← hl1]
      exact Finset.sum_congr rfl fun s hs => by rw [hinv s hs])
  rw [hsum] at hbary
  have hmem : ∑ s ∈ C, l s • d s ∈ convexHull ℝ (C.image d : Set E) :=
    (convex_convexHull ℝ _).sum_mem hl hl1 fun s hs => subset_convexHull ℝ _
      (Finset.mem_coe.2 (Finset.mem_image_of_mem d hs))
  rw [recentre, Canon.vertexMap_eq_sum hface hmem, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [hbary, if_pos (Finset.mem_image_of_mem d hs), hinv s hs]

/-- **All other points**: let `d s` and `c s` be points in the open faces `s` of a complex. The map
that moves the first ones to the second ones and is affine on the simplices carries the union of
the simplices that belong to chains in `S` bijectively onto the same union for the second ones. -/
theorem bijOn_recentre (hd : IsCentreMap K d) (hc : IsCentreMap K c) (S : Set (Finset E)) :
    BijOn (recentre hd c) (chainSet K d S) (chainSet K c S) := by
  have key {c d : Finset E → E} (hd : IsCentreMap K d) (hc : IsCentreMap K c) (x : E)
      (hx : x ∈ chainSet K d S) :
      recentre hd c x ∈ chainSet K c S ∧ recentre hc d (recentre hd c x) = x := by
    simp only [chainSet, mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨C, hC, hx⟩ := hx
    obtain ⟨l, hl, -, hl1, rfl⟩ := hd.exists_weights hC.1.1 hx
    rw [recentre_sum hd hC.1 (fun s _ => hl s) hl1, recentre_sum hc hC.1 (fun s _ => hl s) hl1]
    refine ⟨⟨C, hC, (convex_convexHull ℝ _).sum_mem (fun s _ => hl s) hl1 fun s hs => ?_⟩, rfl⟩
    exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem c hs))
  exact InvOn.bijOn ⟨fun x hx => (key hd hc x hx).2, fun x hx => (key hc hd x hx).2⟩
    (fun x hx => (key hd hc x hx).1) fun x hx => (key hc hd x hx).1

/-- **The unions of simplices correspond** for every choice of a point `c s` in each open face: the
map that moves the barycentres to these points and is affine on the simplices carries the official
union for the faces in `S` bijectively onto `Canon.GluingSpines.chainSet`. -/
theorem bijOn_spannedBy (hc : IsCentreMap K c) (S : Set (Finset E)) :
    BijOn (recentre (isCentreMap_centroid K) c) (DualBlock.spannedBy K S) (chainSet K c S) :=
  chainSet_centroid K S ▸ bijOn_recentre (isCentreMap_centroid K) hc S

omit [DecidableEq E] in
/-- The faces around `s` span the block dual to `s`. -/
theorem spannedBy_blockFaces (s : Finset E) :
    DualBlock.spannedBy K (blockFaces K s) = DualBlock.block K s := by
  refine Set.iUnion_congr fun C => Set.iUnion_congr_Prop ?_ fun _ => rfl
  exact ⟨fun h => ⟨h.1, fun t ht => (h.2 t ht).2⟩,
    fun h => ⟨h.1, fun t ht => ⟨h.1.2.1 t ht, h.2 t ht⟩⟩⟩

end Published2.Links.DualBlock
