/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.Pieces

/-!
# Maps of twistings along a homomorphism of the groups

A map of twistings along `φ : K → G` is a map of the frames that turns the action of `k` into that
of `φ k`, as the translation by an element of the normaliser does on a torus.  It pulls the
suspended groups of parts back, and this commutes with extension by zero and with boundaries.

## Main definitions

* `KTheory.CompactOperatorBundle.IsBundleMapAlong`: maps along a homomorphism.
* `KTheory.CompactOperatorBundle.IsBundleMapAlong.pullK`: pull-back of the groups of parts.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMapAlong.pullK_pushK`: it commutes with extension.
* `KTheory.CompactOperatorBundle.IsBundleMapAlong.pullK_boundary`: it commutes with boundaries.
* `KTheory.CompactOperatorBundle.IsBundleMapAlong.pullK_pullK`: pull-backs compose.
-/

open Topology
open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap

noncomputable section

namespace KTheory

/-- A square of maps with two sides that are semilinear along a homomorphism of the groups. -/
theorem AlgAction.k0Map_k0Restrict_k0Map {G K A B A' B' : Type*} [Group G] [TopologicalSpace G]
    [Group K] [TopologicalSpace K]
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    [NonUnitalNormedRing A'] [NormedSpace ℂ A'] [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A']
    [NonUnitalNormedRing B'] [NormedSpace ℂ B'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B']
    {α : AlgAction G A} {β : AlgAction G B} {α' : AlgAction K A'} {β' : AlgAction K B'}
    {φ : K →* G} (hφ : Continuous φ) {i : A →ₙₐ[ℂ] B} (hi : α.IsEquivariant β i)
    {i' : A' →ₙₐ[ℂ] B'} (hi' : α'.IsEquivariant β' i') {f : B →ₙₐ[ℂ] B'}
    (hf : (β.comap φ hφ).IsEquivariant β' f) {g : A →ₙₐ[ℂ] A'}
    (hg : (α.comap φ hφ).IsEquivariant α' g) (h : ∀ a, f (i a) = i' (g a)) (x : α.k0) :
    k0Map f hf (β.k0Restrict φ hφ (k0Map i hi x)) =
      k0Map i' hi' (k0Map g hg (α.k0Restrict φ hφ x)) := by
  rw [k0Restrict_k0Map, k0Map_k0Map, k0Map_k0Map]
  exact k0Map_congr _ _ h _

/-- Changes of group compose. -/
theorem AlgAction.k0Restrict_k0Restrict {G K L A : Type*} [Group G] [TopologicalSpace G]
    [Group K] [TopologicalSpace K] [Group L] [TopologicalSpace L] [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (α : AlgAction G A)
    {φ : K →* G} (hφ : Continuous φ) {ψ : L →* K} (hψ : Continuous ψ) (x : α.k0) :
    (α.comap φ hφ).k0Restrict ψ hψ (α.k0Restrict φ hφ x) =
      α.k0Restrict (φ.comp ψ) (hφ.comp hψ) x := by
  refine Subtype.ext ?_
  show (α.comap φ hφ).unitK0Restrict ψ hψ (α.unitK0Restrict φ hφ x) =
    α.unitK0Restrict (φ.comp ψ) (hφ.comp hψ) x
  refine DFunLike.congr_fun (k0_hom_ext
    (φ := ((α.comap φ hφ).unitK0Restrict ψ hψ).comp (α.unitK0Restrict φ hφ))
    (ψ := α.unitK0Restrict (φ.comp ψ) (hφ.comp hψ)) fun P => ?_)
    (x : equivariantK0 α.unitAction)
  simp only [AddMonoidHom.comp_apply, unitK0Restrict, equivariantK0.lift_of]
  rfl

/-- The change of group along the identity changes nothing. -/
theorem AlgAction.k0Map_k0Restrict_id {G A : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (α : AlgAction G A) {f : A →ₙₐ[ℂ] A}
    (hf : (α.comap (MonoidHom.id G) continuous_id).IsEquivariant α f) (h : ∀ a, f a = a)
    (x : α.k0) : k0Map f hf (α.k0Restrict (MonoidHom.id G) continuous_id x) = x := by
  refine Subtype.ext ?_
  show unitK0Map f hf (α.unitK0Restrict (MonoidHom.id G) continuous_id x) = x
  refine DFunLike.congr_fun (k0_hom_ext
    (φ := (unitK0Map f hf).comp (α.unitK0Restrict (MonoidHom.id G) continuous_id))
    (ψ := AddMonoidHom.id (equivariantK0 α.unitAction)) fun P => ?_)
    (x : equivariantK0 α.unitAction)
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, unitK0Restrict,
    equivariantK0.lift_of, unitK0Map_of]
  congr 1
  simp only [EquivariantIdempotent.map, restrictIdempotent]
  congr 1
  ext i j <;> simp [h]

namespace CompactOperatorBundle

variable {G K X X' H P P' : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction K P']

/-- A map of twistings over `f` that is semilinear along a homomorphism of the groups. -/
structure IsBundleMapAlong (φ : K →* G) (τ' : CompactOperatorBundle K X' H P')
    (τ : CompactOperatorBundle G X H P) (f : X' → X) (F : P' → P) : Prop where
  continuous_map : Continuous F
  proj_map : ∀ p, τ.proj (F p) = f (τ'.proj p)
  map_act : ∀ p u, F (τ'.act p u) = τ.act (F p) u
  map_smul : ∀ (k : K) p, F (k • p) = φ k • F p

variable {τ' : CompactOperatorBundle K X' H P'} {τ : CompactOperatorBundle G X H P} {φ : K →* G}
  {f : X' → X} {F : P' → P}

namespace IsBundleMapAlong

variable (hb : IsBundleMapAlong φ τ' τ f F)

include hb

/-- A map along a homomorphism restricted to invariant parts of the bases. -/
theorem restrictParts {S' : SubMulAction K X'} {S : SubMulAction G X} (h : Set.MapsTo f S' S) :
    IsBundleMapAlong φ (τ'.restrict S') (τ.restrict S) (h.restrict f S' S)
      (fun p => ⟨F p.1, show τ.proj (F p.1) ∈ (S : Set X) by rw [hb.proj_map]; exact h p.2⟩) :=
  ⟨(hb.continuous_map.comp continuous_subtype_val).subtype_mk _,
    fun p => Subtype.ext (hb.proj_map p.1), fun p u => Subtype.ext (hb.map_act p.1 u),
    fun g p => Subtype.ext (hb.map_smul g p.1)⟩

/-- The pullback of a section along a proper map is a section. -/
theorem isSection_comp (hf : IsProperMap f) {s : P → H →L[ℂ] H} (hs : τ.IsSection s) :
    τ'.IsSection (s ∘ F) := by
  refine ⟨hs.1.comp hb.continuous_map, fun p => hs.2.1 _, fun p u => ?_, fun ε hε => ?_⟩
  · simp only [Function.comp_apply, hb.map_act, hs.2.2.1]
  · obtain ⟨C, hC, hout⟩ := hs.2.2.2 ε hε
    exact ⟨f ⁻¹' C, hf.isCompact_preimage hC, fun p hp => hout _ fun h => hp (by
      show f _ ∈ C
      rwa [← hb.proj_map])⟩

/-- The pullback of sections along a proper map. -/
def pullback (hf : IsProperMap f) : τ.Sections →ₙₐ[ℂ] τ'.Sections where
  toFun s := Sections.mk (s ∘ F) (hb.isSection_comp hf s.isSection)
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The values of a pullback. -/
@[simp]
theorem pullback_apply (hf : IsProperMap f) (s : τ.Sections) (p : P') :
    hb.pullback hf s p = s (F p) := rfl

/-- Pullback is continuous. -/
theorem continuous_pullback (hf : IsProperMap f) : Continuous (hb.pullback hf) :=
  AddMonoidHomClass.continuous_of_bound (hb.pullback hf) 1 fun s => by
    rw [one_mul]
    exact (Sections.norm_le (norm_nonneg s)).2 fun _ => s.norm_apply_le _

variable [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup K] [CompactSpace K]

/-- Pullback commutes with the actions along the homomorphism. -/
theorem isEquivariant_pullback (hφ : Continuous φ) (hf : IsProperMap f) :
    (τ.sectionsAction.comap φ hφ).IsEquivariant τ'.sectionsAction (hb.pullback hf) := fun k s =>
  Sections.ext fun p => by simp [sectionsAction, AlgAction.comap, hb.map_smul, map_inv]

variable {S O U C : SubMulAction G X} {S' O' U' C' : SubMulAction K X'}

/-- **Pull-back of the suspended groups of parts along the map.** -/
def pullK (hφ : Continuous φ) (h : Set.MapsTo f S' S) (hp : IsProperMap (h.restrict f S' S))
    (j : ℕ) : τ.PartK S j →+ τ'.PartK S' j :=
  (AlgAction.k0Map (mapValues _ ((hb.restrictParts h).pullback hp)
    ((hb.restrictParts h).continuous_pullback hp))
    (((hb.restrictParts h).isEquivariant_pullback hφ hp).mapValues _)).comp
      (((τ.restrict S).sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0Restrict φ hφ)

/-- A pull-back is the change of group followed by the map of the pull-back of sections. -/
theorem pullK_apply (hφ : Continuous φ) (h : Set.MapsTo f S' S)
    (hp : IsProperMap (h.restrict f S' S)) (j : ℕ) (x : τ.PartK S j) :
    hb.pullK hφ h hp j x = AlgAction.k0Map (mapValues _ ((hb.restrictParts h).pullback hp)
        ((hb.restrictParts h).continuous_pullback hp))
      (((hb.restrictParts h).isEquivariant_pullback hφ hp).mapValues _)
      (((τ.restrict S).sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0Restrict φ hφ x) :=
  rfl

section Comp

variable {L X'' P'' : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [CompactSpace L]
  [TopologicalSpace X''] [MulAction L X''] [ContinuousSMul L X''] [TopologicalSpace P'']
  [MulAction L P''] {τ'' : CompactOperatorBundle L X'' H P''} {ψ : L →* K} {f' : X'' → X'}
  {F' : P'' → P'}

omit [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup K] [CompactSpace K]
  [IsTopologicalGroup L] [CompactSpace L] in
/-- Maps along homomorphisms compose. -/
theorem comp (hb' : IsBundleMapAlong ψ τ'' τ' f' F') :
    IsBundleMapAlong (φ.comp ψ) τ'' τ (f ∘ f') (F ∘ F') :=
  ⟨hb.continuous_map.comp hb'.continuous_map,
    fun p => (hb.proj_map (F' p)).trans (congrArg f (hb'.proj_map p)),
    fun p u => (congrArg F (hb'.map_act p u)).trans (hb.map_act _ u),
    fun l p => (congrArg F (hb'.map_smul l p)).trans (hb.map_smul _ _)⟩

/-- **Pull-backs along maps compose.** -/
theorem pullK_pullK (hb' : IsBundleMapAlong ψ τ'' τ' f' F') (hφ : Continuous φ)
    (hψ : Continuous ψ) {S'' : SubMulAction L X''} (h : Set.MapsTo f S' S)
    (hp : IsProperMap (h.restrict f S' S)) (h' : Set.MapsTo f' S'' S')
    (hp' : IsProperMap (h'.restrict f' S'' S'))
    (hp'' : IsProperMap ((h.comp h').restrict (f ∘ f') S'' S)) (j : ℕ) (x : τ.PartK S j) :
    hb'.pullK hψ h' hp' j (hb.pullK hφ h hp j x) =
      (hb.comp hb').pullK (hφ.comp hψ) (h.comp h') hp'' j x := by
  refine (hb'.pullK_apply hψ h' hp' j _).trans (Eq.trans ?_
    ((hb.comp hb').pullK_apply (hφ.comp hψ) (h.comp h') hp'' j x).symm)
  refine (congrArg (fun z => AlgAction.k0Map _ _ (AlgAction.k0Restrict _ ψ hψ z))
    (hb.pullK_apply hφ h hp j x)).trans ?_
  refine (congrArg (AlgAction.k0Map _ _) ((AlgAction.k0Restrict_k0Map ψ hψ _ _).trans
    (congrArg (AlgAction.k0Map _ _) (AlgAction.k0Restrict_k0Restrict _ hφ hψ x)))).trans ?_
  exact (AlgAction.k0Map_k0Map _ _ _).trans
    (AlgAction.k0Map_congr _ _ (fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl) _)

end Comp

omit hb in
/-- Pull-back along the identity is the identity. -/
theorem pullK_id (hb : IsBundleMapAlong (MonoidHom.id G) τ τ id id)
    (hp : IsProperMap ((Set.mapsTo_id (S : Set X)).restrict id (S : Set X) (S : Set X))) (j : ℕ)
    (x : τ.PartK S j) : hb.pullK continuous_id (Set.mapsTo_id _) hp j x = x := by
  refine (hb.pullK_apply continuous_id (Set.mapsTo_id _) hp j x).trans ?_
  exact AlgAction.k0Map_k0Restrict_id _ _ (fun _ => rfl) x

variable [T2Space X] [T2Space X']

/-- **Pull-back commutes with extension by zero** of parts that correspond. -/
theorem pullK_pushK (hφ : Continuous φ) (hOS : (O : Set X) ⊆ S) (hOS' : (O' : Set X') ⊆ S')
    (ho : IsOpenEmbedding (Set.inclusion hOS)) (ho' : IsOpenEmbedding (Set.inclusion hOS'))
    (hS : Set.MapsTo f S' S) (hO : Set.MapsTo f O' O) (hSp : IsProperMap (hS.restrict f S' S))
    (hOp : IsProperMap (hO.restrict f O' O)) (hpre : ∀ x ∈ S', f x ∈ O → x ∈ O') (j : ℕ)
    (x : τ.PartK O j) :
    hb.pullK hφ hS hSp j (τ.isBundleMap_id.pushK hOS ho j x) =
      τ'.isBundleMap_id.pushK hOS' ho' j (hb.pullK hφ hO hOp j x) := by
  have k := τ.isBundleMap_id.restrictParts (S := S) (S' := O) hOS
  have k' := τ'.isBundleMap_id.restrictParts (S := S') (S' := O') hOS'
  refine (hb.pullK_apply hφ hS hSp j _).trans ((AlgAction.k0Map_k0Restrict_k0Map hφ
    (i := mapValues _ (k.extend ho) (k.continuous_extend ho))
    ((k.isEquivariant_extend ho).mapValues _)
    (i' := mapValues _ (k'.extend ho') (k'.continuous_extend ho'))
    ((k'.isEquivariant_extend ho').mapValues _)
    (((hb.restrictParts hS).isEquivariant_pullback hφ hSp).mapValues _)
    (g := mapValues _ ((hb.restrictParts hO).pullback hOp)
      ((hb.restrictParts hO).continuous_pullback hOp))
    (((hb.restrictParts hO).isEquivariant_pullback hφ hOp).mapValues _)
    (fun χ => ZeroAtInftyContinuousMap.ext fun y => Sections.ext fun q => ?_) x).trans
    (congrArg (τ'.isBundleMap_id.pushK hOS' ho' j) (hb.pullK_apply hφ hO hOp j x).symm))
  show k.extend ho (χ y) ⟨F q.1, _⟩ =
    k'.extend ho' ((hb.restrictParts hO).pullback hOp (χ y)) q
  by_cases hq : τ'.proj q.1 ∈ (O' : Set X')
  · exact (k.extend_apply_map ho (χ y) ⟨F q.1, show τ.proj (F q.1) ∈ (O : Set X) by
        rw [hb.proj_map]; exact hO hq⟩).trans
      (k'.extend_apply_map ho' ((hb.restrictParts hO).pullback hOp (χ y)) ⟨q.1, hq⟩).symm
  · refine (k.extend_apply_of_not_mem ho _ ?_).trans (k'.extend_apply_of_not_mem ho' _ ?_).symm
    · rintro ⟨z, hz⟩
      refine hq (hpre _ q.2 ?_)
      rw [← hb.proj_map, ← show z.1 = τ.proj (F q.1) from congrArg Subtype.val hz]
      exact z.2
    · rintro ⟨z, hz⟩
      exact hq ((show z.1 = τ'.proj q.1 from congrArg Subtype.val hz) ▸ z.2)

/-- **Pull-back commutes with the boundaries of cuts.** -/
theorem pullK_boundary (hφ : Continuous φ) [LocallyCompactSpace U] [LocallyCompactSpace U']
    (hc : IsCut O U C) (hc' : IsCut O' U' C') (hU : Set.MapsTo f U' U) (hO : Set.MapsTo f O' O)
    (hC : Set.MapsTo f C' C) (hUp : IsProperMap (hU.restrict f U' U))
    (hOp : IsProperMap (hO.restrict f O' O)) (hCp : IsProperMap (hC.restrict f C' C)) (j : ℕ)
    (x : τ.PartK C (j + 1)) :
    hb.pullK hφ hO hOp j (hc.boundary j x) = hc'.boundary j (hb.pullK hφ hC hCp (j + 1) x) := by
  have k := τ.isBundleMap_id.restrictParts (S := U) (S' := O) hc.left_subset
  have k' := τ'.isBundleMap_id.restrictParts (S := U') (S' := O') hc'.left_subset
  refine (hb.pullK_apply hφ hO hOp j _).trans (Eq.trans ?_
    (congrArg (hc'.boundary j) (hb.pullK_apply hφ hC hCp (j + 1) x).symm))
  refine (congrArg (AlgAction.k0Map (mapValues _ ((hb.restrictParts hO).pullback hOp)
    ((hb.restrictParts hO).continuous_pullback hOp))
    (((hb.restrictParts hO).isEquivariant_pullback hφ hOp).mapValues _))
    ((hc.isExtension τ).k0Restrict_suspendedBoundary φ hφ j x)).trans ?_
  refine ((hc.isExtension τ).comap φ hφ).suspendedBoundary_natural (hc'.isExtension τ')
    ((hb.restrictParts hO).isEquivariant_pullback hφ hOp)
    ((hb.restrictParts hU).isEquivariant_pullback hφ hUp)
    ((hb.restrictParts hC).isEquivariant_pullback hφ hCp) _
    ((hb.restrictParts hU).continuous_pullback hUp) _ (fun s => Sections.ext fun p => ?_)
    (fun _ => rfl) j _
  rcases hc'.cover p.2 with hp | hp
  · exact (k.extend_apply_map hc.isOpenEmbedding s ⟨F p.1, show τ.proj (F p.1) ∈ (O : Set X) by
      rw [hb.proj_map]; exact hO hp⟩).trans
      (k'.extend_apply_map hc'.isOpenEmbedding ((hb.restrictParts hO).pullback hOp s)
        ⟨p.1, hp⟩).symm
  · refine (k.extend_apply_of_not_mem hc.isOpenEmbedding _ ?_).trans
      (k'.extend_apply_of_not_mem hc'.isOpenEmbedding _ ?_).symm
    · rintro ⟨z, hz⟩
      refine Set.disjoint_left.1 hc.disjoint z.2 ?_
      rw [show z.1 = τ.proj (F p.1) from congrArg Subtype.val hz, hb.proj_map]
      exact hC hp
    · rintro ⟨z, hz⟩
      exact Set.disjoint_left.1 hc'.disjoint z.2
        ((show z.1 = τ'.proj p.1 from congrArg Subtype.val hz).symm ▸ hp)

end IsBundleMapAlong

end CompactOperatorBundle

end KTheory
