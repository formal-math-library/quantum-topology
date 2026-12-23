/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.BoundaryRestrict
import Canon.Lemmas.KTheory.Sections.Exact

/-!
# The suspended groups of pieces of the base and their maps

A map of twistings that takes an invariant part of one base into one of the other gives a map of
the suspended equivariant `K_0` of the two parts: pull-back when it is proper there, extension by
zero when it is an open embedding there.  A part cut into an open and a closed part gives the
long exact sequence, whose boundary commutes with both kinds of maps.

## Main definitions

* `KTheory.CompactOperatorBundle.PartK`: the suspended groups of a part.
* `KTheory.CompactOperatorBundle.IsBundleMap.pullK`, `pushK`: the two kinds of maps.
* `KTheory.CompactOperatorBundle.IsCut`: a part cut into an open and a closed part.
* `KTheory.CompactOperatorBundle.IsCut.boundary`: the boundary.

## Main results

* `KTheory.CompactOperatorBundle.IsCut.boundary_pushK`,
  `KTheory.CompactOperatorBundle.IsCut.boundary_pullK`: naturality of the boundary.
-/

open Topology
open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap

noncomputable section

namespace KTheory

/-- Two summands with exactness on one side split a group. -/
theorem add_eq_of_split {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {p : A →+ B} {q : B →+ A} {p' : C →+ B} {q' : B →+ C} (hp : ∀ y, q (p y) = y)
    (hp' : ∀ y, q' (p' y) = y) (hex : Function.Exact p' q) (h0 : ∀ y, q' (p y) = 0) (x : B) :
    p (q x) + p' (q' x) = x := by
  obtain ⟨y, hy⟩ := (hex (x - p (q x))).1 (by rw [map_sub, hp, sub_self])
  have h1 := congrArg q' hy
  rw [hp', map_sub, h0, sub_zero] at h1
  rw [← h1, hy, add_sub_cancel]

namespace CompactOperatorBundle

variable {G X X' X'' H P P' P'' : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [TopologicalSpace X''] [MulAction G X''] [ContinuousSMul G X'']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
  [TopologicalSpace P''] [MulAction G P'']
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle G X' H P'}
  {τ'' : CompactOperatorBundle G X'' H P''} {f : X' → X} {F : P' → P}
  {f' : X'' → X'} {F' : P'' → P'}

/-- A map of twistings restricted to invariant parts of the bases. -/
theorem IsBundleMap.restrictParts (hb : IsBundleMap τ' τ f F) {S' : SubMulAction G X'}
    {S : SubMulAction G X} (h : Set.MapsTo f S' S) :
    IsBundleMap (τ'.restrict S') (τ.restrict S) (h.restrict f S' S)
      (fun p => ⟨F p.1, show τ.proj (F p.1) ∈ (S : Set X) by rw [hb.proj_map]; exact h p.2⟩) :=
  ⟨(hb.continuous_map.comp continuous_subtype_val).subtype_mk _,
    fun p => Subtype.ext (hb.proj_map p.1), fun p u => Subtype.ext (hb.map_act p.1 u),
    fun g p => Subtype.ext (hb.map_smul g p.1)⟩

variable (τ) in
/-- The identity is a map of twistings. -/
theorem isBundleMap_id : IsBundleMap τ τ id id :=
  ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A frame over the image of the bases is the image of a frame. -/
theorem IsBundleMap.exists_map_eq (hb : IsBundleMap τ' τ f F) {q : P}
    (hq : τ.proj q ∈ Set.range f) : ∃ p, F p = q := by
  rwa [← Set.mem_preimage, ← hb.range_eq] at hq

variable [IsTopologicalGroup G] [CompactSpace G]

variable (τ) in
/-- The suspended equivariant `K_0` of an invariant part of the base. -/
def PartK (S : SubMulAction G X) (j : ℕ) : Type _ :=
  ↥((τ.restrict S).sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0

instance (S : SubMulAction G X) (j : ℕ) : AddCommGroup (τ.PartK S j) :=
  inferInstanceAs (AddCommGroup
    ↥((τ.restrict S).sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0)

variable {S : SubMulAction G X} {S' : SubMulAction G X'} {S'' : SubMulAction G X''}

/-- Pull-back along a map that is proper between two parts. -/
def IsBundleMap.pullK (hb : IsBundleMap τ' τ f F) (h : Set.MapsTo f S' S)
    (hp : IsProperMap (h.restrict f S' S)) (j : ℕ) : τ.PartK S j →+ τ'.PartK S' j :=
  AlgAction.k0Map (mapValues _ ((hb.restrictParts h).pullback hp)
    ((hb.restrictParts h).continuous_pullback hp))
    (((hb.restrictParts h).isEquivariant_pullback hp).mapValues _)

/-- Pull-backs along equal maps are equal. -/
theorem IsBundleMap.pullK_congr {f₁ : X' → X} {F₁ : P' → P} (hb : IsBundleMap τ' τ f F)
    (hb₁ : IsBundleMap τ' τ f₁ F₁) (hf : f = f₁) (hF : F = F₁) (h : Set.MapsTo f S' S)
    (hp : IsProperMap (h.restrict f S' S)) (h₁ : Set.MapsTo f₁ S' S)
    (hp₁ : IsProperMap (h₁.restrict f₁ S' S)) (j : ℕ) (x : τ.PartK S j) :
    hb.pullK h hp j x = hb₁.pullK h₁ hp₁ j x := by
  subst hf; subst hF; rfl

/-- Pull-back along the identity of a part is the identity. -/
theorem pullK_id
    (hp : IsProperMap ((Set.mapsTo_id (S : Set X) : Set.MapsTo id _ _).restrict id (S : Set X)
      (S : Set X)))
    (j : ℕ)
    (x : τ.PartK S j) : τ.isBundleMap_id.pullK (Set.mapsTo_id _) hp j x = x :=
  AlgAction.k0Map_eq_id _ (fun _ => rfl) x

variable [T2Space X]

/-- Extension by zero along a map that is an open embedding between two parts. -/
def IsBundleMap.pushK (hb : IsBundleMap τ' τ f F) (h : Set.MapsTo f S' S)
    (ho : IsOpenEmbedding (h.restrict f S' S)) (j : ℕ) : τ'.PartK S' j →+ τ.PartK S j :=
  AlgAction.k0Map (mapValues _ ((hb.restrictParts h).extend ho)
    ((hb.restrictParts h).continuous_extend ho))
    (((hb.restrictParts h).isEquivariant_extend ho).mapValues _)

/-- Extension by zero along the identity of a part is the identity. -/
theorem pushK_id
    (ho : IsOpenEmbedding ((Set.mapsTo_id (S : Set X) : Set.MapsTo id _ _).restrict id (S : Set X)
      (S : Set X)))
    (j : ℕ) (x : τ.PartK S j) : τ.isBundleMap_id.pushK (Set.mapsTo_id _) ho j x = x :=
  AlgAction.k0Map_eq_id _ (fun _ => ZeroAtInftyContinuousMap.ext fun _ => Sections.ext fun q =>
    (τ.isBundleMap_id.restrictParts (Set.mapsTo_id _)).extend_apply_map ho _ q) x

omit [T2Space X] in
/-- Pull-backs compose. -/
theorem IsBundleMap.pullK_pullK (hb : IsBundleMap τ' τ f F) (hb' : IsBundleMap τ'' τ' f' F')
    (h : Set.MapsTo f S' S) (hp : IsProperMap (h.restrict f S' S))
    (h' : Set.MapsTo f' S'' S') (hp' : IsProperMap (h'.restrict f' S'' S'))
    (hp'' : IsProperMap ((h.comp h').restrict (f ∘ f') S'' S)) (j : ℕ) (x : τ.PartK S j) :
    hb'.pullK h' hp' j (hb.pullK h hp j x) = (hb.comp hb').pullK (h.comp h') hp'' j x :=
  (AlgAction.k0Map_k0Map _ _ x).trans
    (AlgAction.k0Map_congr _ _ (fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl) x)

/-- Extensions by zero compose. -/
theorem IsBundleMap.pushK_pushK [T2Space X'] (hb : IsBundleMap τ' τ f F)
    (hb' : IsBundleMap τ'' τ' f' F') (h : Set.MapsTo f S' S)
    (ho : IsOpenEmbedding (h.restrict f S' S)) (h' : Set.MapsTo f' S'' S')
    (ho' : IsOpenEmbedding (h'.restrict f' S'' S'))
    (ho'' : IsOpenEmbedding ((h.comp h').restrict (f ∘ f') S'' S)) (j : ℕ) (x : τ''.PartK S'' j) :
    hb.pushK h ho j (hb'.pushK h' ho' j x) = (hb.comp hb').pushK (h.comp h') ho'' j x := by
  refine (AlgAction.k0Map_k0Map _ _ x).trans (AlgAction.k0Map_congr _ _ (fun φ =>
    ZeroAtInftyContinuousMap.ext fun y => Sections.ext fun q => ?_) x)
  show (hb.restrictParts h).extend ho ((hb'.restrictParts h').extend ho' (φ y)) q =
    ((hb.comp hb').restrictParts (h.comp h')).extend ho'' (φ y) q
  by_cases hq : (τ.restrict S).proj q ∈ Set.range ((h.comp h').restrict (f ∘ f') S'' S)
  · obtain ⟨p, rfl⟩ := ((hb.comp hb').restrictParts (h.comp h')).exists_map_eq hq
    rw [((hb.comp hb').restrictParts (h.comp h')).extend_apply_map]
    exact ((hb.restrictParts h).extend_apply_map ho _ ⟨F' p.1, _⟩).trans
      ((hb'.restrictParts h').extend_apply_map ho' _ p)
  · rw [((hb.comp hb').restrictParts (h.comp h')).extend_apply_of_not_mem ho'' _ hq]
    by_cases hq' : (τ.restrict S).proj q ∈ Set.range (h.restrict f S' S)
    · obtain ⟨p, rfl⟩ := (hb.restrictParts h).exists_map_eq hq'
      rw [(hb.restrictParts h).extend_apply_map]
      refine (hb'.restrictParts h').extend_apply_of_not_mem ho' _ ?_
      rintro ⟨z, hz⟩
      refine hq ⟨z, Subtype.ext ?_⟩
      show f (f' z.1) = τ.proj (F p.1)
      rw [hb.proj_map]
      exact congrArg f (congrArg Subtype.val hz)
    · exact (hb.restrictParts h).extend_apply_of_not_mem ho _ hq'

/-- Pull-back undoes extension by zero along the same map of parts. -/
theorem IsBundleMap.pullK_pushK (hb : IsBundleMap τ' τ f F) (h : Set.MapsTo f S' S)
    (ho : IsOpenEmbedding (h.restrict f S' S)) (hp : IsProperMap (h.restrict f S' S)) (j : ℕ)
    (x : τ'.PartK S' j) : hb.pullK h hp j (hb.pushK h ho j x) = x :=
  (AlgAction.k0Map_k0Map _ _ x).trans (AlgAction.k0Map_eq_id _
    (fun _ => ZeroAtInftyContinuousMap.ext fun _ =>
      Sections.ext fun p => (hb.restrictParts h).extend_apply_map ho _ p) x)

/-- Extension along a homeomorphism of parts undoes the pull-back. -/
theorem IsBundleMap.pushK_pullK (hb : IsBundleMap τ' τ f F) (h : Set.MapsTo f S' S)
    (ho : IsOpenEmbedding (h.restrict f S' S)) (hs : Function.Surjective (h.restrict f S' S))
    (hp : IsProperMap (h.restrict f S' S)) (j : ℕ) (x : τ.PartK S j) :
    hb.pushK h ho j (hb.pullK h hp j x) = x :=
  (AlgAction.k0Map_k0Map _ _ x).trans (AlgAction.k0Map_eq_id _
    (fun _ => ZeroAtInftyContinuousMap.ext fun _ => Sections.ext fun q => by
      obtain ⟨p, rfl⟩ := (hb.restrictParts h).exists_map_eq (hs ((τ.restrict S).proj q))
      exact (hb.restrictParts h).extend_apply_map ho _ p) x)

/-- Extension along a homeomorphism of parts is bijective. -/
theorem IsBundleMap.bijective_pushK (hb : IsBundleMap τ' τ f F) (h : Set.MapsTo f S' S)
    (ho : IsOpenEmbedding (h.restrict f S' S))
    (hs : Function.Surjective (h.restrict f S' S)) (j : ℕ) :
    Function.Bijective (hb.pushK h ho j) := by
  let e : S' ≃ₜ S := (Equiv.ofBijective _ ⟨ho.injective, hs⟩).toHomeomorphOfIsInducing
    ho.isInducing
  exact ⟨Function.LeftInverse.injective (hb.pullK_pushK h ho e.isProperMap j),
    Function.RightInverse.surjective (hb.pushK_pullK h ho hs e.isProperMap j)⟩

/-- Pull-back along a homeomorphism of parts is bijective. -/
theorem IsBundleMap.bijective_pullK (hb : IsBundleMap τ' τ f F) (h : Set.MapsTo f S' S)
    (ho : IsOpenEmbedding (h.restrict f S' S)) (hs : Function.Surjective (h.restrict f S' S))
    (hp : IsProperMap (h.restrict f S' S)) (j : ℕ) :
    Function.Bijective (hb.pullK h hp j) :=
  ⟨Function.LeftInverse.injective (hb.pushK_pullK h ho hs hp j),
    Function.RightInverse.surjective (hb.pullK_pushK h ho hp j)⟩

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space X] [ContinuousSMul G X] [TopologicalSpace G] in
/-- An invariant part `U` is cut into a part `O` open in it and a part `C` closed in it. -/
structure IsCut (O U C : SubMulAction G X) : Prop where
  left_subset : (O : Set X) ⊆ U
  right_subset : (C : Set X) ⊆ U
  cover : (U : Set X) ⊆ O ∪ C
  disjoint : Disjoint (O : Set X) C
  isOpenEmbedding : IsOpenEmbedding (Set.inclusion left_subset)
  isClosedEmbedding : IsClosedEmbedding (Set.inclusion right_subset)

variable {O U C : SubMulAction G X}

/-- Extension by zero from the open part of a cut. -/
def IsCut.push (hc : IsCut O U C) (j : ℕ) : τ.PartK O j →+ τ.PartK U j :=
  (τ.isBundleMap_id).pushK hc.left_subset hc.isOpenEmbedding j

omit [T2Space X] in
/-- Restriction to the closed part of a cut. -/
def IsCut.pull (hc : IsCut O U C) (j : ℕ) : τ.PartK U j →+ τ.PartK C j :=
  (τ.isBundleMap_id).pullK hc.right_subset hc.isClosedEmbedding.isProperMap j

variable [LocallyCompactSpace U]

variable (τ) in
/-- The extension of a cut. -/
theorem IsCut.isExtension (hc : IsCut O U C) :
    AlgAction.IsExtension (τ.restrict O).sectionsAction (τ.restrict U).sectionsAction
      (τ.restrict C).sectionsAction
      ((τ.isBundleMap_id.restrictParts (h := hc.left_subset)).extend hc.isOpenEmbedding)
      ((τ.isBundleMap_id.restrictParts (h := hc.right_subset)).pullback
        hc.isClosedEmbedding.isProperMap) :=
  IsBundleMap.isExtension _ _ hc.isClosedEmbedding hc.isOpenEmbedding <| by
    refine IsCompl.of_eq (Set.eq_empty_iff_forall_notMem.2 ?_) (Set.eq_univ_iff_forall.2 fun y => ?_)
    · rintro _ ⟨⟨x, rfl⟩, z, hz⟩
      exact Set.disjoint_left.1 hc.disjoint x.2 ((congrArg Subtype.val hz : z.1 = x.1) ▸ z.2)
    · exact (hc.cover y.2).imp (fun h => ⟨⟨y.1, h⟩, rfl⟩) fun h => ⟨⟨y.1, h⟩, rfl⟩

/-- The boundary of a cut. -/
def IsCut.boundary (hc : IsCut O U C) (j : ℕ) : τ.PartK C (j + 1) →+ τ.PartK O j :=
  (hc.isExtension τ).suspendedBoundary j

/-- Exactness at the middle part. -/
theorem IsCut.exact_push_pull (hc : IsCut O U C) (j : ℕ) :
    Function.Exact (hc.push (τ := τ) j) (hc.pull j) :=
  (hc.isExtension τ).exact_suspended j

/-- Exactness at the closed part. -/
theorem IsCut.exact_pull_boundary (hc : IsCut O U C) (j : ℕ) :
    Function.Exact (hc.pull (τ := τ) (j + 1)) (hc.boundary j) :=
  (hc.isExtension τ).exact_suspendedBoundary j

/-- Exactness at the open part. -/
theorem IsCut.exact_boundary_push (hc : IsCut O U C) (j : ℕ) :
    Function.Exact (hc.boundary (τ := τ) j) (hc.push j) :=
  (hc.isExtension τ).exact_suspendedBoundary_left j

/-- What comes from the open part dies on the closed part. -/
theorem IsCut.pull_push (hc : IsCut O U C) (j : ℕ) (x : τ.PartK O j) :
    hc.pull j (hc.push j x) = 0 :=
  (hc.exact_push_pull j _).2 ⟨x, rfl⟩

/-- A cut into two closed parts splits the groups. -/
theorem IsCut.push_pull_add (h : IsCut O U C) (h' : IsCut C U O) (j : ℕ) (x : τ.PartK U j) :
    h.push j (h'.pull j x) + h'.push j (h.pull j x) = x := by
  have hO : ∀ y, h'.pull (τ := τ) j (h.push j y) = y :=
    τ.isBundleMap_id.pullK_pushK h.left_subset h.isOpenEmbedding
      h'.isClosedEmbedding.isProperMap j
  have hC : ∀ y, h.pull (τ := τ) j (h'.push j y) = y :=
    τ.isBundleMap_id.pullK_pushK h.right_subset h'.isOpenEmbedding
      h.isClosedEmbedding.isProperMap j
  exact add_eq_of_split hO hC (h'.exact_push_pull j) (h.pull_push j) x

variable [T2Space X'] {O' U' C' : SubMulAction G X'} [LocallyCompactSpace U']

/-- **The boundary commutes with extensions by zero.** -/
theorem IsCut.boundary_pushK (hc' : IsCut O' U' C') (hc : IsCut O U C)
    (hb : IsBundleMap τ' τ f F) (hU : Set.MapsTo f U' U) (hO : Set.MapsTo f O' O)
    (hC : Set.MapsTo f C' C) (hUo : IsOpenEmbedding (hU.restrict f U' U))
    (hOo : IsOpenEmbedding (hO.restrict f O' O)) (hCo : IsOpenEmbedding (hC.restrict f C' C))
    (j : ℕ) (x : τ'.PartK C' (j + 1)) :
    hb.pushK hO hOo j (hc'.boundary j x) = hc.boundary j (hb.pushK hC hCo (j + 1) x) := by
  have iO := (τ'.isBundleMap_id).restrictParts (S := U') (S' := O') (h := hc'.left_subset)
  have iC := (τ'.isBundleMap_id).restrictParts (S := U') (S' := C') (h := hc'.right_subset)
  have kO := (τ.isBundleMap_id).restrictParts (S := U) (S' := O) (h := hc.left_subset)
  have kC := (τ.isBundleMap_id).restrictParts (S := U) (S' := C) (h := hc.right_subset)
  refine (hc'.isExtension τ').suspendedBoundary_natural (hc.isExtension τ)
    ((hb.restrictParts hO).isEquivariant_extend hOo)
    ((hb.restrictParts hU).isEquivariant_extend hUo)
    ((hb.restrictParts hC).isEquivariant_extend hCo) _
    ((hb.restrictParts hU).continuous_extend hUo) _ (fun s => Sections.ext fun q => ?_)
    (fun s => Sections.ext fun q => ?_) j x
  · by_cases hq : (τ.restrict U).proj q ∈ Set.range (hU.restrict f U' U)
    · obtain ⟨p, rfl⟩ := (hb.restrictParts hU).exists_map_eq hq
      rw [(hb.restrictParts hU).extend_apply_map]
      rcases hc'.cover p.2 with hp | hp
      · exact ((iO.extend_apply_map hc'.isOpenEmbedding s ⟨p.1, hp⟩).trans
          (((kO.extend_apply_map hc.isOpenEmbedding _ ⟨F p.1, _⟩).trans
            ((hb.restrictParts hO).extend_apply_map hOo s ⟨p.1, hp⟩)).symm))
      · refine (iO.extend_apply_of_not_mem hc'.isOpenEmbedding _ ?_).trans
          (kO.extend_apply_of_not_mem hc.isOpenEmbedding _ ?_).symm
        · rintro ⟨z, hz⟩
          exact Set.disjoint_left.1 hc'.disjoint z.2
            ((Subtype.ext_iff.1 hz : z.1 = τ'.proj p.1).symm ▸ hp)
        · rintro ⟨z, hz⟩
          refine Set.disjoint_left.1 hc.disjoint z.2 ?_
          rw [show z.1 = τ.proj (F p.1) from congrArg Subtype.val hz, hb.proj_map]
          exact hC hp
    · rw [(hb.restrictParts hU).extend_apply_of_not_mem hUo _ hq]
      by_cases hq' : τ.proj q.1 ∈ (O : Set X)
      · refine ((kO.extend_apply_map hc.isOpenEmbedding _ ⟨q.1, hq'⟩).trans
          ((hb.restrictParts hO).extend_apply_of_not_mem hOo _ ?_)).symm
        rintro ⟨z, hz⟩
        exact hq ⟨⟨z.1, hc'.left_subset z.2⟩, Subtype.ext (congrArg Subtype.val hz :)⟩
      · refine (kO.extend_apply_of_not_mem hc.isOpenEmbedding _ ?_).symm
        rintro ⟨z, hz⟩
        exact hq' ((show z.1 = τ.proj q.1 from Subtype.ext_iff.1 hz) ▸ z.2)
  · show (hb.restrictParts hC).extend hCo _ q =
      (hb.restrictParts hU).extend hUo s ⟨q.1, hc.right_subset q.2⟩
    by_cases hq : (τ.restrict C).proj q ∈ Set.range (hC.restrict f C' C)
    · obtain ⟨p, rfl⟩ := (hb.restrictParts hC).exists_map_eq hq
      rw [(hb.restrictParts hC).extend_apply_map]
      exact ((hb.restrictParts hU).extend_apply_map hUo s ⟨p.1, hc'.right_subset p.2⟩).symm
    · rw [(hb.restrictParts hC).extend_apply_of_not_mem hCo _ hq]
      refine ((hb.restrictParts hU).extend_apply_of_not_mem hUo _ ?_).symm
      rintro ⟨z, hz⟩
      have hz' : f z.1 = τ.proj q.1 := congrArg Subtype.val hz
      rcases hc'.cover z.2 with hO' | hC'
      · exact Set.disjoint_left.1 hc.disjoint (hz' ▸ hO hO') q.2
      · exact hq ⟨⟨z.1, hC'⟩, Subtype.ext hz'⟩

/-- **The boundary commutes with pull-backs.** -/
theorem IsCut.boundary_pullK (hc : IsCut O U C) (hc' : IsCut O' U' C')
    (hb : IsBundleMap τ' τ f F) (hU : Set.MapsTo f U' U) (hO : Set.MapsTo f O' O)
    (hC : Set.MapsTo f C' C) (hUp : IsProperMap (hU.restrict f U' U))
    (hOp : IsProperMap (hO.restrict f O' O)) (hCp : IsProperMap (hC.restrict f C' C))
    (j : ℕ) (x : τ.PartK C (j + 1)) :
    hb.pullK hO hOp j (hc.boundary j x) = hc'.boundary j (hb.pullK hC hCp (j + 1) x) := by
  have iO := (τ'.isBundleMap_id).restrictParts (S := U') (S' := O') (h := hc'.left_subset)
  have kO := (τ.isBundleMap_id).restrictParts (S := U) (S' := O) (h := hc.left_subset)
  refine (hc.isExtension τ).suspendedBoundary_natural (hc'.isExtension τ')
    ((hb.restrictParts hO).isEquivariant_pullback hOp)
    ((hb.restrictParts hU).isEquivariant_pullback hUp)
    ((hb.restrictParts hC).isEquivariant_pullback hCp) _
    ((hb.restrictParts hU).continuous_pullback hUp) _ (fun s => Sections.ext fun p => ?_)
    (fun _ => rfl) j x
  rcases hc'.cover p.2 with hp | hp
  · refine (kO.extend_apply_map hc.isOpenEmbedding s ⟨F p.1, show τ.proj (F p.1) ∈ (O : Set X) by
      rw [hb.proj_map]; exact hO hp⟩).trans ?_
    exact (iO.extend_apply_map hc'.isOpenEmbedding ((hb.restrictParts hO).pullback hOp s)
      ⟨p.1, hp⟩).symm
  · refine (kO.extend_apply_of_not_mem hc.isOpenEmbedding _ ?_).trans
      (iO.extend_apply_of_not_mem hc'.isOpenEmbedding _ ?_).symm
    · rintro ⟨z, hz⟩
      refine Set.disjoint_left.1 hc.disjoint z.2 ?_
      rw [show z.1 = τ.proj (F p.1) from congrArg Subtype.val hz, hb.proj_map]
      exact hC hp
    · rintro ⟨z, hz⟩
      exact Set.disjoint_left.1 hc'.disjoint z.2
            ((Subtype.ext_iff.1 hz : z.1 = τ'.proj p.1).symm ▸ hp)

end CompactOperatorBundle

end KTheory
