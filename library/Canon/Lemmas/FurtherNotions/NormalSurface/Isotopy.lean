/-
Normal surfaces with equal coordinates are isotopic.
-/
import Canon.Lemmas.Checks.NormalSurface.DiscTypes
import Canon.Lemmas.Manifold3.ProperSurface
import Canon.Lemmas.FurtherNotions.NormalSurface.ElementaryDiscs
import Canon.Lemmas.FurtherNotions.NormalSurface.Pieces

/-!
# Normal surfaces with equal coordinates

Two normal surfaces of a triangulation have the same normal coordinates exactly when an isotopy of
the space that preserves every simplex carries one to the other.  The triangulated space need not be
a manifold.

## Main results

* `TriangulationB.IsNormalSurface.image_isotopy`: such an isotopy carries normal surfaces to normal
  surfaces with the same coordinates.
* `TriangulationB.IsNormalSurface.exists_isotopy_of_normalCoord_eq`: normal surfaces with the same
  coordinates are isotopic.
* `TriangulationB.IsNormalSurface.normalCoord_eq_iff`: both together.
-/

open AbstractSimplicialComplex Set Function NormalSurface Checks.SimplexIsotopy Checks.DiscTypes

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {S S' δ : Set X}

/-- The weights of the points of a subset of the triangulated space. -/
def weightSet (T : TriangulationB X) (S : Set X) : Set (stdSimplex ℝ (Fin T.numVertices)) :=
  {w | ∃ z, T.toHomeomorph z ∈ S ∧ z.1 = w.1}

/-- The corners of a tetrahedron in increasing order. -/
def corner (T : TriangulationB X)
    (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}) :
    Fin 4 → Fin T.numVertices :=
  s.1.orderEmbOfFin s.2.2

/-- The corners of a tetrahedron are different. -/
theorem corner_injective (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}) :
    Injective (T.corner s) :=
  (s.1.orderEmbOfFin s.2.2).injective

/-- The corners of a tetrahedron are its vertices. -/
theorem image_corner (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}) :
    Finset.univ.image (T.corner s) = s.1 :=
  Finset.image_orderEmbOfFin_univ s.1 s.2.2

/-- The weights of a set given by weights. -/
theorem weightSet_image {A : Set (Fin T.numVertices → ℝ)}
    (hA : A ⊆ ⋃ s ∈ T.faces, closedFace s) :
    T.weightSet (T.toHomeomorph '' (Subtype.val ⁻¹' A)) = Subtype.val ⁻¹' A := by
  ext w
  constructor
  · rintro ⟨z, hz, hzw⟩
    rw [T.toHomeomorph.injective.mem_set_image] at hz
    exact mem_preimage.2 (hzw ▸ hz)
  · exact fun hw => ⟨⟨w.1, hA hw⟩, mem_image_of_mem _ hw, rfl⟩

/-- A point lies in a set when its weights are weights of the set. -/
theorem toHomeomorph_mem_iff {z : ↥(⋃ s ∈ T.faces, closedFace s)}
    {w : stdSimplex ℝ (Fin T.numVertices)} (h : z.1 = w.1) :
    T.toHomeomorph z ∈ S ↔ w ∈ T.weightSet S := by
  refine ⟨fun hz => ⟨z, hz, h⟩, ?_⟩
  rintro ⟨z', hz', h'⟩
  rwa [Subtype.ext (h.trans h'.symm)]

/-- An isotopy of the weights that carries the weights of one set onto those of another carries the
one set onto the other. -/
theorem exists_isSimplexIsotopy_image_eq
    {H : unitInterval × stdSimplex ℝ (Fin T.numVertices) → stdSimplex ℝ (Fin T.numVertices)}
    (hH : IsFaceIsotopy H) (h : (fun w => H (1, w)) '' T.weightSet S = T.weightSet S') :
    ∃ K : unitInterval × X → X, IsSimplexIsotopy T K ∧ (fun x => K (1, x)) '' S = S' := by
  obtain ⟨K, hK, hKH⟩ := exists_isSimplexIsotopy_of_isFaceIsotopy T hH
  have hmem : ∀ z : ↥(⋃ s ∈ T.faces, closedFace s), z.1 ∈ stdSimplex ℝ (Fin T.numVertices) :=
    fun z => realization_subset_stdSimplex T.complex z.2
  refine ⟨K, hK, Subset.antisymm (image_subset_iff.2 fun x hx => ?_) fun x hx => ?_⟩
  · obtain ⟨z, rfl⟩ := T.toHomeomorph.surjective x
    have hw := h.subset (mem_image_of_mem _ ((toHomeomorph_mem_iff (w := ⟨z.1, hmem z⟩) rfl).1 hx))
    rw [← toHomeomorph_mem_iff (hKH 1 z _ rfl), T.toHomeomorph.apply_symm_apply] at hw
    exact hw
  · obtain ⟨z, rfl⟩ := T.toHomeomorph.surjective x
    obtain ⟨w, ⟨z', hz', hzw⟩, hw⟩ := h.superset
      ((toHomeomorph_mem_iff (w := ⟨z.1, hmem z⟩) rfl).1 hx)
    refine ⟨_, hz', ?_⟩
    rw [← T.toHomeomorph.symm_apply_eq]
    exact Subtype.ext ((hKH 1 z' w hzw).trans (congrArg Subtype.val hw))

variable {s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}} {k : Fin 7}

/-- An elementary disc, read in the weights at the corners, is a piece of its type. -/
theorem IsElementaryDisc.isPieceOfType (h : T.IsElementaryDisc s k δ) :
    IsPieceOfType (k.castLE (by norm_num)) (stdSimplex.map (T.corner s) ⁻¹' T.weightSet δ) := by
  obtain ⟨D, hD, rfl⟩ := FurtherNotions.ElementaryDiscs.isElementaryDisc_iff.1 h
  rw [(by decide : ∀ k : Fin 7, (Finset.univ.filter fun r : Fin 4 => (r : ℕ) ∈ cutRanks k) =
    separatedCorners k) k, ← isPieceOfType_disc] at hD
  have h1 : stdSimplex.map (T.corner s) ⁻¹'
      T.weightSet (FurtherNotions.ElementaryDiscs.tetrahedronMap T s '' D) = D := by
    ext y
    constructor
    · rintro ⟨z, ⟨y', hy', hz⟩, hzy⟩
      obtain rfl := T.toHomeomorph.injective hz
      exact map_injective (corner_injective s) (Subtype.ext hzy) ▸ hy'
    · exact fun hy => ⟨_, mem_image_of_mem _ hy, rfl⟩
  rwa [h1]

/-- The numbers of the elementary discs of the seven types in each tetrahedron, and no octagon. -/
noncomputable def pieceNumbers (T : TriangulationB X) (S : Set X)
    (p : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} × Fin 10) : ℕ :=
  if h : p.2.val < 7 then T.normalCoord S (p.1, ⟨p.2.val, h⟩) else 0

/-- **A normal surface is made of pieces** in the numbers of its coordinates. -/
theorem IsNormalSurface.hasPieces (hS : T.IsNormalSurface S) :
    HasPieces T.corner (T.pieceNumbers S) (T.weightSet S) := by
  refine ⟨?_, fun s => ?_⟩
  · rintro w ⟨z, hz, hzw⟩
    obtain ⟨s, hs⟩ := mem_iUnion.1 (hS.2.1 hz)
    rw [simplex, T.toHomeomorph.injective.mem_set_image, mem_preimage, hzw, ← image_corner s] at hs
    obtain ⟨y, -, hy⟩ := exists_map_eq_of_mem (corner_injective s) hs
    exact ⟨s, y, hy⟩
  obtain ⟨hfin, htype⟩ := hS.2.2 s
  let P (k : Fin 10) : Set (Set X) :=
    {δ | δ ∈ pieces (S ∩ T.simplex s.1) ∧ ∃ h : k.val < 7, T.IsElementaryDisc s ⟨k.val, h⟩ δ}
  have hP : ∀ k, Nat.card (P k) = T.pieceNumbers S (s, k) := fun k => by
    by_cases hk : k.val < 7
    · simp only [pieceNumbers, normalCoord, dif_pos hk, P, hk, exists_true_left]
      rfl
    · simp [pieceNumbers, hk, P]
  have hPf : ∀ k, Finite (P k) := fun k => (hfin.subset fun δ hδ => hδ.1).to_subtype
  choose e _ using fun k => exists_true_iff_nonempty.2 ⟨Finite.equivFinOfCardEq (hP k)⟩
  let δ (p : Σ k : Fin 10, Fin (T.pieceNumbers S (s, k))) : Set X := ((e p.1).symm p.2).1
  have hδ : ∀ p, δ p ∈ P p.1 := fun p => ((e p.1).symm p.2).2
  have hδt : ∀ p, IsPieceOfType p.1 (stdSimplex.map (T.corner s) ⁻¹' T.weightSet (δ p)) :=
    fun p => by
      obtain ⟨h, hp⟩ := (hδ p).2
      exact hp.isPieceOfType
  refine ⟨fun p => stdSimplex.map (T.corner s) ⁻¹' T.weightSet (δ p), hδt, fun p q hpq =>
    Set.disjoint_left.2 fun y hy hy' => hpq ?_, Subset.antisymm (fun y hy => ?_)
      (iUnion_subset fun p y hy => ?_)⟩
  · obtain ⟨z, hz, hzy⟩ := hy
    obtain ⟨z', hz', hzy'⟩ := hy'
    obtain rfl : z = z' := Subtype.ext (hzy.trans hzy'.symm)
    have heq : δ p = δ q := by
      obtain ⟨v, -, hv⟩ := (hδ p).1
      obtain ⟨v', -, hv'⟩ := (hδ q).1
      rw [hv] at hz ⊢
      rw [hv'] at hz' ⊢
      rw [connectedComponentIn_eq hz, connectedComponentIn_eq hz']
    obtain ⟨k, i⟩ := p
    obtain ⟨l, j⟩ := q
    obtain rfl : k = l := (hδt ⟨k, i⟩).unique (heq ▸ hδt ⟨l, j⟩)
    exact congrArg (Sigma.mk k) ((e k).symm.injective (Subtype.ext heq))
  · obtain ⟨z, hz, hzy⟩ := hy
    have hzs : T.toHomeomorph z ∈ S ∩ T.simplex s.1 := by
      refine ⟨hz, mem_image_of_mem _ ?_⟩
      rw [mem_preimage, hzy, ← image_corner s, map_mem_closedFace_iff (corner_injective s)]
      exact ⟨y.2, fun b hb => (hb (Finset.mem_univ b)).elim⟩
    have hmem : connectedComponentIn (S ∩ T.simplex s.1) (T.toHomeomorph z) ∈
        pieces (S ∩ T.simplex s.1) := ⟨_, hzs, rfl⟩
    obtain ⟨k, hk⟩ := htype _ hmem
    refine mem_iUnion.2 ⟨⟨k.castLE (by norm_num), e _ ⟨_, hmem, k.2, hk⟩⟩, z, ?_, hzy⟩
    simp only [δ, Equiv.symm_apply_apply]
    exact mem_connectedComponentIn hzs
  · obtain ⟨z, hz, hzy⟩ := hy
    obtain ⟨v, -, hv⟩ := (hδ p).1
    rw [hv] at hz
    exact ⟨z, (connectedComponentIn_subset _ _ hz).1, hzy⟩

/-- **Normal surfaces with equal coordinates are isotopic**, through homeomorphisms that preserve
every simplex. -/
theorem IsNormalSurface.exists_isotopy_of_normalCoord_eq (hS : T.IsNormalSurface S)
    (hS' : T.IsNormalSurface S') (h : T.normalCoord S = T.normalCoord S') :
    ∃ K : unitInterval × X → X, IsSimplexIsotopy T K ∧ (fun x => K (1, x)) '' S = S' := by
  have h' : T.pieceNumbers S = T.pieceNumbers S' := by
    unfold pieceNumbers
    rw [h]
  obtain ⟨H, hH, hHS⟩ := hS.hasPieces.exists_isFaceIsotopy corner_injective (h' ▸ hS'.hasPieces)
  exact exists_isSimplexIsotopy_image_eq hH hHS

/-- The end of an isotopy that preserves every simplex is a homeomorphism. -/
theorem exists_homeomorph_isotopy {K : unitInterval × X → X} (hK : IsSimplexIsotopy T K) :
    ∃ e : X ≃ₜ X, ⇑e = fun x => K (1, x) := by
  have : CompactSpace ↥(⋃ s ∈ T.faces, closedFace s) :=
    (inferInstance : CompactSpace T.complex.stdRealization)
  have : CompactSpace X := T.toHomeomorph.compactSpace
  have : T2Space X := T.toHomeomorph.symm.isEmbedding.t2Space
  have hb : Bijective fun x => K (1, x) := by
    refine ⟨hK.injective 1, fun x => ?_⟩
    obtain ⟨z, rfl⟩ := T.toHomeomorph.surjective x
    obtain ⟨u, hu, hz⟩ := mem_iUnion₂.1 z.2
    obtain ⟨y, -, hy⟩ := (hK.image_simplex 1 u hu).superset (mem_image_of_mem _ hz)
    exact ⟨y, hy⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb)
    (hK.continuous.comp (Continuous.prodMk_right 1)), rfl⟩

/-- A homeomorphism carries the pieces of a set to the pieces of its image. -/
theorem pieces_image (e : X ≃ₜ X) (A : Set X) : pieces (e '' A) = image e '' pieces A := by
  ext δ
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, e.image_connectedComponentIn hx⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨e x, mem_image_of_mem e hx, e.image_connectedComponentIn hx⟩

/-- **An isotopy that preserves every simplex** carries normal surfaces to normal surfaces with the
same coordinates. -/
theorem IsNormalSurface.image_isotopy (hS : T.IsNormalSurface S) {K : unitInterval × X → X}
    (hK : IsSimplexIsotopy T K) : T.IsNormalSurface ((fun x => K (1, x)) '' S) ∧
      T.normalCoord ((fun x => K (1, x)) '' S) = T.normalCoord S := by
  obtain ⟨e, he⟩ := exists_homeomorph_isotopy hK
  have hdisc : ∀ s k δ, T.IsElementaryDisc s k δ → T.IsElementaryDisc s k (e '' δ) :=
    fun s k δ h => (isElementaryDisc_iff_exists_isotopy h).2 ⟨K, hK, by rw [he]⟩
  have hsimplex : ∀ u ∈ T.complex, e '' T.simplex u = T.simplex u := fun u hu => by
    rw [he]
    exact hK.image_simplex 1 u hu
  have hpieces : ∀ s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4},
      pieces (e '' S ∩ T.simplex s.1) = image e '' pieces (S ∩ T.simplex s.1) := fun s => by
    conv_lhs => rw [← hsimplex s.1 s.2.1, ← image_inter e.injective]
    exact pieces_image e _
  rw [← he]
  refine ⟨⟨hS.1.image e, ?_, fun s => ?_⟩, funext fun ⟨s, k⟩ => ?_⟩
  · refine (image_mono hS.2.1).trans ?_
    rw [image_iUnion]
    exact iUnion_mono fun s => (hsimplex s.1 s.2.1).subset
  · rw [hpieces]
    refine ⟨(hS.2.2 s).1.image _, ?_⟩
    rintro _ ⟨δ, hδ, rfl⟩
    obtain ⟨k, hk⟩ := (hS.2.2 s).2 δ hδ
    exact ⟨k, hdisc s k δ hk⟩
  · refine Eq.trans ?_ (ncard_image_of_injective _ e.injective.image_injective)
    rw [normalCoord, hpieces]
    congr 1
    ext δ'
    constructor
    · rintro ⟨⟨δ, hδ, rfl⟩, hk⟩
      obtain ⟨l, hl⟩ := (hS.2.2 s).2 δ hδ
      have h1 := (hdisc s l δ hl).isPieceOfType.unique hk.isPieceOfType
      obtain rfl : l = k := Fin.castLE_injective _ h1
      exact ⟨δ, ⟨hδ, hl⟩, rfl⟩
    · rintro ⟨δ, ⟨hδ, hk⟩, rfl⟩
      exact ⟨⟨δ, hδ, rfl⟩, hdisc s k δ hk⟩

/-- **The normal coordinates classify the normal surfaces** up to isotopies that preserve every
simplex. -/
theorem IsNormalSurface.normalCoord_eq_iff (hS : T.IsNormalSurface S) (hS' : T.IsNormalSurface S') :
    T.normalCoord S = T.normalCoord S' ↔
      ∃ K : unitInterval × X → X, IsSimplexIsotopy T K ∧ (fun x => K (1, x)) '' S = S' := by
  refine ⟨hS.exists_isotopy_of_normalCoord_eq hS', ?_⟩
  rintro ⟨K, hK, rfl⟩
  exact (hS.image_isotopy hK).2.symm

end TriangulationB
