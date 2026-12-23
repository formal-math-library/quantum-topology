/-
Cutting a manifold bounded by a surface and capping the ends.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Capping
import Canon.Lemmas.UniversalPairing.Union

/-!
# Cappings of manifolds bounded by a surface

Let `A` be a compact three-manifold bounded by the surface `S` and `K` a closed subset which meets
`S` in `L`, for instance a system of spheres and properly embedded discs.  A manifold `A'` bounded
by `S'` is a capping of `A` cut along `K` when the complement of `K` is the complement of finitely
many points of `A'`, compatibly with a map of the complement of `L` to `S'`.  The points are in the
interior for ends of spheres and on the boundary for ends of discs.  If `A` and `B` are cut along
the same part of `S`, with the same cappings of `S`, then the union of the cappings is a capping of
the union.

## Main definitions and results

* `UniversalPairing.IsCapping L e K f`: the map `f : A → A'` is a capping of `A` cut along `K`.
* `UniversalPairing.IsCapping.exists_union`: cappings pass to unions.
* `UniversalPairing.IsCapping.comp`: cappings in succession.
-/

open Set Filter Function Topology BordismB KneserMilnor
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

section Glue

variable {A B X A' B' X' : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
  [TopologicalSpace A'] [TopologicalSpace B'] [TopologicalSpace X'] {i : A → X} {j : B → X}
  {i' : A' → X'} {j' : B' → X'} {U : Set A} {V : Set B} {f : A → A'} {g : B → B'}

/-- Two puncturings of closed pieces which agree where the pieces meet give a puncturing of the
union of the pieces. -/
theorem exists_isPuncturing_union (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j)
    (hi' : IsClosedEmbedding i') (hj' : IsClosedEmbedding j')
    (hcov : range i ∪ range j = univ) (hcov' : range i' ∪ range j' = univ)
    (hU : IsPuncturing U f) (hV : IsPuncturing V g) (hUo : IsOpen U) (hVo : IsOpen V)
    (hUV : ∀ x y, i x = j y → (x ∈ U ↔ y ∈ V))
    (hfg : ∀ x ∈ U, ∀ y ∈ V, i x = j y → i' (f x) = j' (g y))
    (hf : ∀ x ∈ U, ∀ b, i' (f x) = j' b → ∃ y, i x = j y ∧ g y = b)
    (hg : ∀ y ∈ V, ∀ a, i' a = j' (g y) → ∃ x, i x = j y ∧ f x = a) :
    ∃ F : X → X', IsOpen (i '' U ∪ j '' V) ∧ IsPuncturing (i '' U ∪ j '' V) F ∧
      (∀ x ∈ U, F (i x) = i' (f x)) ∧ ∀ y ∈ V, F (j y) = j' (g y) := by
  classical
  have hiU : ∀ x, i x ∈ i '' U ∪ j '' V ↔ x ∈ U := fun x =>
    ⟨fun h => h.elim (fun ⟨y, hy, h⟩ => hi.injective h ▸ hy)
      fun ⟨y, hy, h⟩ => (hUV x y h.symm).2 hy, fun h => .inl ⟨x, h, rfl⟩⟩
  have hjV : ∀ y, j y ∈ i '' U ∪ j '' V ↔ y ∈ V := fun y =>
    ⟨fun h => h.elim (fun ⟨x, hx, h⟩ => (hUV x y h).1 hx)
      fun ⟨x, hx, h⟩ => hj.injective h ▸ hx, fun h => .inr ⟨y, h, rfl⟩⟩
  have hr : ∀ z, z ∉ range i → ∃ y, j y = z := fun z hz => (hcov.superset trivial).resolve_left hz
  let F : X → X' := fun z => if h : ∃ x, i x = z then i' (f h.choose) else j' (g (hr z h).choose)
  have hFi : ∀ x, F (i x) = i' (f x) := fun x => by
    have h : ∃ x', i x' = i x := ⟨x, rfl⟩
    simp only [F, dif_pos h, hi.injective h.choose_spec]
  have hFj : ∀ y ∈ V, F (j y) = j' (g y) := fun y hy => by
    by_cases h : ∃ x, i x = j y
    · obtain ⟨x, hx⟩ := h
      rw [← hx, hFi, hfg x ((hUV x y hx).2 hy) y hy hx]
    · simp only [F, dif_neg h, hj.injective (hr _ h).choose_spec]
  -- a subset with open traces on both pieces is open
  have hopen : ∀ {s : Set X}, IsOpen (i ⁻¹' s) → IsOpen (j ⁻¹' s) → IsOpen s := by
    intro s h1 h2
    have : sᶜ = i '' (i ⁻¹' s)ᶜ ∪ j '' (j ⁻¹' s)ᶜ := by
      ext z
      constructor
      · intro hz
        rcases hcov.superset (mem_univ z) with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · exact .inl ⟨x, hz, rfl⟩
        · exact .inr ⟨y, hz, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact hx
        · exact hy
    rw [← isClosed_compl_iff, this]
    exact (hi.isClosedMap _ h1.isClosed_compl).union (hj.isClosedMap _ h2.isClosed_compl)
  have hopen' : ∀ {s : Set X'}, IsOpen (i' ⁻¹' s) → IsOpen (j' ⁻¹' s) → IsOpen s := by
    intro s h1 h2
    have : sᶜ = i' '' (i' ⁻¹' s)ᶜ ∪ j' '' (j' ⁻¹' s)ᶜ := by
      ext z
      constructor
      · intro hz
        rcases hcov'.superset (mem_univ z) with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · exact .inl ⟨x, hz, rfl⟩
        · exact .inr ⟨y, hz, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact hx
        · exact hy
    rw [← isClosed_compl_iff, this]
    exact (hi'.isClosedMap _ h1.isClosed_compl).union (hj'.isClosedMap _ h2.isClosed_compl)
  have hWo : IsOpen (i '' U ∪ j '' V) :=
    hopen (by rwa [show i ⁻¹' (i '' U ∪ j '' V) = U from ext hiU])
      (by rwa [show j ⁻¹' (i '' U ∪ j '' V) = V from ext hjV])
  refine ⟨F, hWo, ⟨.of_continuous_injective_isOpenMap ?_ ?_ ?_, ?_⟩, fun x _ => hFi x, hFj⟩
  · -- continuity
    rw [continuous_def]
    intro s hs
    have : (i '' U ∪ j '' V).domRestrict F ⁻¹' s =
        Subtype.val ⁻¹' ((i '' U ∪ j '' V) ∩ F ⁻¹' s) := by
      ext z
      exact ⟨fun h => ⟨z.2, h⟩, fun h => h.2⟩
    rw [this]
    refine IsOpen.preimage continuous_subtype_val (hopen ?_ ?_)
    · have : i ⁻¹' ((i '' U ∪ j '' V) ∩ F ⁻¹' s) = U ∩ f ⁻¹' (i' ⁻¹' s) := by
        ext x
        rw [mem_preimage, mem_inter_iff, hiU, mem_preimage, hFi]
        rfl
      rw [this]
      exact hU.continuousOn.isOpen_inter_preimage hUo (hs.preimage hi'.continuous)
    · have : j ⁻¹' ((i '' U ∪ j '' V) ∩ F ⁻¹' s) = V ∩ g ⁻¹' (j' ⁻¹' s) := by
        ext y
        rw [mem_preimage, mem_inter_iff, hjV, mem_preimage]
        exact and_congr_right fun hy => by rw [hFj y hy]; rfl
      rw [this]
      exact hV.continuousOn.isOpen_inter_preimage hVo (hs.preimage hj'.continuous)
  · -- injectivity
    have key : ∀ x ∈ U, ∀ y ∈ V, F (i x) = F (j y) → i x = j y := by
      intro x hx y hy h
      rw [hFi, hFj y hy] at h
      obtain ⟨y', hy', h'⟩ := hf x hx _ h
      rw [hy', hV.injOn ((hUV x y' hy').1 hx) hy h']
    rintro ⟨z, hz⟩ ⟨w, hw⟩ h
    replace h : F z = F w := h
    refine Subtype.ext ?_
    change z = w
    clear_value F
    rcases hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ <;> rcases hw with ⟨x', hx', rfl⟩ | ⟨y', hy', rfl⟩
    · rw [hFi, hFi] at h
      rw [hU.injOn hx hx' (hi'.injective h)]
    · exact key x hx y' hy' h
    · exact (key x' hx' y hy h.symm).symm
    · rw [hFj y hy, hFj y' hy'] at h
      rw [hV.injOn hy hy' (hj'.injective h)]
  · -- openness
    intro s hs
    obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.1 hs
    have h0 : (i '' U ∪ j '' V).domRestrict F '' (Subtype.val ⁻¹' t) =
        i' '' (f '' (U ∩ i ⁻¹' t)) ∪ j' '' (g '' (V ∩ j ⁻¹' t)) := by
      ext z
      constructor
      · rintro ⟨⟨w, hw⟩, hwt, rfl⟩
        rcases hw with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
        · exact .inl ⟨_, ⟨x, ⟨hx, hwt⟩, rfl⟩, (hFi x).symm⟩
        · exact .inr ⟨_, ⟨y, ⟨hy, hwt⟩, rfl⟩, (hFj y hy).symm⟩
      · rintro (⟨_, ⟨x, ⟨hx, hxt⟩, rfl⟩, rfl⟩ | ⟨_, ⟨y, ⟨hy, hyt⟩, rfl⟩, rfl⟩)
        · exact ⟨⟨i x, (hiU x).2 hx⟩, hxt, hFi x⟩
        · exact ⟨⟨j y, (hjV y).2 hy⟩, hyt, hFj y hy⟩
    rw [h0]
    refine hopen' ?_ ?_
    · have : i' ⁻¹' (i' '' (f '' (U ∩ i ⁻¹' t)) ∪ j' '' (g '' (V ∩ j ⁻¹' t))) =
          f '' (U ∩ i ⁻¹' t) := by
        ext a
        constructor
        · rintro (⟨a', ha', h⟩ | ⟨_, ⟨y, ⟨hy, hyt⟩, rfl⟩, h⟩)
          · exact hi'.injective h ▸ ha'
          · obtain ⟨x, hx, rfl⟩ := hg y hy a h.symm
            exact ⟨x, ⟨(hUV x y hx).2 hy, by rw [mem_preimage, hx]; exact hyt⟩, rfl⟩
        · exact fun h => .inl ⟨a, h, rfl⟩
      rw [this]
      exact hU.isOpen_image inter_subset_left (hUo.inter (ht.preimage hi.continuous))
    · have : j' ⁻¹' (i' '' (f '' (U ∩ i ⁻¹' t)) ∪ j' '' (g '' (V ∩ j ⁻¹' t))) =
          g '' (V ∩ j ⁻¹' t) := by
        ext b
        constructor
        · rintro (⟨_, ⟨x, ⟨hx, hxt⟩, rfl⟩, h⟩ | ⟨b', hb', h⟩)
          · obtain ⟨y, hy, rfl⟩ := hf x hx b h
            exact ⟨y, ⟨(hUV x y hy).1 hx, by rw [mem_preimage, ← hy]; exact hxt⟩, rfl⟩
          · exact hj'.injective h ▸ hb'
        · exact fun h => .inr ⟨b, h, rfl⟩
      rw [this]
      exact hV.isOpen_image inter_subset_left (hVo.inter (ht.preimage hj.continuous))
  · -- finitely many points are missing
    refine ((hU.2.image i').union (hV.2.image j')).subset fun z hz => ?_
    rcases hcov'.superset (mem_univ z) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · refine .inl ⟨a, fun ⟨x, hx, h⟩ => hz ⟨i x, .inl ⟨x, hx, rfl⟩, ?_⟩, rfl⟩
      rw [hFi, h]
    · refine .inr ⟨b, fun ⟨y, hy, h⟩ => hz ⟨j y, .inr ⟨y, hy, rfl⟩, ?_⟩, rfl⟩
      rw [hFj y hy, h]

end Glue

variable {S S' : ClosedOrientedManifold 2}

/-- The manifold `A'`, bounded by `S'`, is by the map `f` the manifold `A`, bounded by `S`, cut
along the closed set `K` and with its ends capped by finitely many points.  On the surfaces this is
the map `e` of `S`, cut along `L`, to `S'`. -/
structure IsCapping {A : SigmaManifold S} {A' : SigmaManifold S'} (L : Set S.carrier)
    (e : S.carrier → S'.carrier) (K : Set A.carrier) (f : A.carrier → A'.carrier) : Prop where
  /-- The cut is along a closed set. -/
  isClosed : IsClosed K
  /-- The complement of the cut is the complement of finitely many points. -/
  isPuncturing : IsPuncturing Kᶜ f
  /-- The cut meets the surface in `L`. -/
  boundaryMap_mem_iff : ∀ p, A.boundaryMap p ∈ K ↔ p ∈ L
  /-- On the surface the map is `e`. -/
  apply_boundaryMap : ∀ p ∉ L, f (A.boundaryMap p) = A'.boundaryMap (e p)
  /-- The map is smooth, with smooth inverse, off the cut. -/
  isLocalDiffeomorphAt : ∀ x ∉ K, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ f x
  /-- The map preserves orientation off the cut. -/
  preservesAt : ∀ x ∉ K, A.orientation.PreservesAt A'.orientation f x

variable {A B : SigmaManifold S} {A' B' : SigmaManifold S'} {L : Set S.carrier}
  {e : S.carrier → S'.carrier} {K : Set A.carrier} {f : A.carrier → A'.carrier}
  {K' : Set B.carrier} {g : B.carrier → B'.carrier}

/-- Off the cut the map to the capping sends only the boundary to the boundary. -/
theorem IsCapping.exists_of_apply_eq (hf : IsCapping L e K f) {x : A.carrier} (hx : x ∉ K)
    {q : S'.carrier} (h : f x = A'.boundaryMap q) : ∃ p ∉ L, A.boundaryMap p = x ∧ e p = q := by
  have hb : (𝓡∂ 3).IsBoundaryPoint (f x) := by
    have : f x ∈ range A'.boundaryMap := ⟨q, h.symm⟩
    rwa [A'.isBoundary_boundaryMap.2.2.1] at this
  rw [← (hf.isLocalDiffeomorphAt x hx).isBoundaryPoint_iff (by simp)] at hb
  obtain ⟨p, rfl⟩ : x ∈ range A.boundaryMap := by
    rw [A.isBoundary_boundaryMap.2.2.1]
    exact hb
  have hp : p ∉ L := fun hp => hx ((hf.boundaryMap_mem_iff p).2 hp)
  exact ⟨p, hp, rfl,
    A'.isBoundary_boundaryMap.2.1.injective ((hf.apply_boundaryMap p hp).symm.trans h)⟩

/-- A map of a manifold bounded by a surface into a closed manifold which preserves orientation is
a local diffeomorphism off the boundary. -/
private theorem isLocalDiffeomorphAt_of_preservesAt {X : ClosedOrientedManifold 3}
    {o : Manifold.Orientation (𝓡 3) X.carrier} {i : A.carrier → X.carrier}
    (hi : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ i) {x : A.carrier} (hx : x ∉ range A.boundaryMap)
    (ho : A.orientation.PreservesAt o i x) : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ i x := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) ?_ (.of_forall hi) ?_
  · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    apply hx
    rw [A.isBoundary_boundaryMap.2.2.1]
    exact hb
  · obtain ⟨L, hL, -⟩ := ho
    rw [show ⇑(mfderiv (𝓡∂ 3) (𝓡 3) i x) = ⇑L from funext fun v => (hL v).symm]
    exact L.bijective

private theorem IsCapping.of_comp (hf : IsCapping L e K f) {X X' : ClosedOrientedManifold 3}
    {o : Manifold.Orientation (𝓡 3) X.carrier} {o' : Manifold.Orientation (𝓡 3) X'.carrier}
    {i : A.carrier → X.carrier} {i' : A'.carrier → X'.carrier}
    (hi : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ i) (hi' : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ i')
    (ho : A.orientation.Preserves o i) (ho' : A'.orientation.Preserves o' i')
    {F : X.carrier → X'.carrier} (hF : ∀ x ∉ K, F (i x) = i' (f x)) {x : A.carrier} (hx : x ∉ K)
    (hxb : x ∉ range A.boundaryMap) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F (i x) ∧ o.PreservesAt o' F (i x) := by
  have hx' : f x ∉ range A'.boundaryMap := fun ⟨q, hq⟩ =>
    let ⟨p, _, hp, _⟩ := hf.exists_of_apply_eq hx hq.symm
    hxb ⟨p, hp⟩
  have hl := isLocalDiffeomorphAt_of_preservesAt hi hxb (ho x)
  have hl' := isLocalDiffeomorphAt_of_preservesAt hi' hx' (ho' (f x))
  have hfl := hf.isLocalDiffeomorphAt x hx
  have heq : i' ∘ f =ᶠ[𝓝 x] F ∘ i := by
    filter_upwards [hf.isClosed.isOpen_compl.mem_nhds hx] with y hy using (hF y hy).symm
  have hFl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F (i x) :=
    Manifold.isLocalDiffeomorphAt_of_comp_right hl
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hfl.comp (𝓡 3) X'.carrier hl') heq)
  exact ⟨hFl, (ho x).of_comp_right (((ho' (f x)).comp (hf.preservesAt x hx)
    (hl'.mdifferentiableAt (by simp)) (hfl.mdifferentiableAt (by simp))).congr_of_eventuallyEq heq)
    (hFl.mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))⟩

/-- **The union of two cappings is a capping of the union**, if the surface is cut and capped in
the same way for both. -/
theorem IsCapping.exists_union (hf : IsCapping L e K f) (hg : IsCapping L e K' g)
    {X X' : ClosedOrientedManifold 3} {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
    {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {i : A.carrier → X.carrier}
    {j : B.carrier → X.carrier} (h : A.IsUnionAlong B a b X i j)
    {a' : EuclideanHalfSpace 1 × S'.carrier → A'.carrier}
    {b' : EuclideanHalfSpace 1 × S'.carrier → B'.carrier} {i' : A'.carrier → X'.carrier}
    {j' : B'.carrier → X'.carrier} (h' : A'.IsUnionAlong B' a' b' X' i' j') :
    ∃ F : X.carrier → X'.carrier, IsClosed (i '' K ∪ j '' K') ∧
      IsPuncturing (i '' K ∪ j '' K')ᶜ F ∧ (∀ x ∉ K, F (i x) = i' (f x)) ∧
      (∀ y ∉ K', F (j y) = j' (g y)) ∧
      ∀ z ∉ i '' K ∪ j '' K', z ∉ range (i ∘ A.boundaryMap) →
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F z ∧ X.orientation.PreservesAt X'.orientation F z := by
  obtain ⟨-, -, hi, hj, hii, hji, hcov, heq, hio, hjo, -⟩ := h
  obtain ⟨-, -, hi', hj', hii', hji', hcov', heq', hio', hjo', -⟩ := h'
  have hmem : ∀ x y, i x = j y → (x ∈ Kᶜ ↔ y ∈ K'ᶜ) := by
    intro x y hxy
    obtain ⟨p, rfl, rfl⟩ := (heq x y).1 hxy
    rw [mem_compl_iff, mem_compl_iff, hf.boundaryMap_mem_iff, hg.boundaryMap_mem_iff]
  obtain ⟨F, hFo, hF, hFi, hFj⟩ := exists_isPuncturing_union
    (hi.continuous.isClosedEmbedding hii) (hj.continuous.isClosedEmbedding hji)
    (hi'.continuous.isClosedEmbedding hii') (hj'.continuous.isClosedEmbedding hji') hcov hcov'
    hf.isPuncturing hg.isPuncturing hf.isClosed.isOpen_compl hg.isClosed.isOpen_compl hmem
    (fun x hx y hy hxy => by
      obtain ⟨p, rfl, rfl⟩ := (heq x y).1 hxy
      have hp : p ∉ L := fun hp => hx ((hf.boundaryMap_mem_iff p).2 hp)
      rw [hf.apply_boundaryMap p hp, hg.apply_boundaryMap p hp]
      exact (heq' _ _).2 ⟨_, rfl, rfl⟩)
    (fun x hx b hb => by
      obtain ⟨q, hq, rfl⟩ := (heq' _ _).1 hb
      obtain ⟨p, hp, rfl, rfl⟩ := hf.exists_of_apply_eq hx hq
      exact ⟨_, (heq _ _).2 ⟨p, rfl, rfl⟩, hg.apply_boundaryMap p hp⟩)
    fun y hy a ha => by
      obtain ⟨q, rfl, hq⟩ := (heq' _ _).1 ha
      obtain ⟨p, hp, rfl, rfl⟩ := hg.exists_of_apply_eq hy hq
      exact ⟨_, (heq _ _).2 ⟨p, rfl, rfl⟩, hf.apply_boundaryMap p hp⟩
  have hset : i '' Kᶜ ∪ j '' K'ᶜ = (i '' K ∪ j '' K')ᶜ := by
    ext z
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩) (⟨x', hx', h⟩ | ⟨y', hy', h⟩)
      · exact hx (hii h ▸ hx')
      · exact (hmem x y' h.symm).1 hx hy'
      · exact (hmem x' y h).2 hy hx'
      · exact hy (hji h ▸ hy')
    · intro hz
      rcases hcov.superset (mem_univ z) with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact .inl ⟨x, fun hx => hz (.inl ⟨x, hx, rfl⟩), rfl⟩
      · exact .inr ⟨y, fun hy => hz (.inr ⟨y, hy, rfl⟩), rfl⟩
  rw [hset] at hFo hF
  refine ⟨F, isOpen_compl_iff.1 hFo, hF, hFi, hFj, fun z hz hzb => ?_⟩
  rcases hcov.superset (mem_univ z) with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact hf.of_comp hi hi' hio hio' hFi (fun hx => hz (.inl ⟨x, hx, rfl⟩))
      fun ⟨p, hp⟩ => hzb ⟨p, congrArg i hp⟩
  · obtain ⟨h1, h2⟩ := hg.of_comp hj hj' hjo hjo' hFj (fun hy => hz (.inr ⟨y, hy, rfl⟩))
      fun ⟨p, hp⟩ => hzb ⟨p, (heq _ _).2 ⟨p, rfl, hp.symm⟩⟩
    exact ⟨h1, Manifold.Orientation.preservesAt_neg_neg_iff.1 h2⟩

/-- Two puncturings in succession. -/
theorem isPuncturing_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {K : Set X} {K' : Set Y} {f : X → Y} {g : Y → Z} (hK : IsClosed K)
    (hf : IsPuncturing Kᶜ f) (hg : IsPuncturing K'ᶜ g) (hK' : IsClosed K') :
    IsClosed (K ∪ f ⁻¹' K') ∧ IsPuncturing (K ∪ f ⁻¹' K')ᶜ (g ∘ f) := by
  have hset : (K ∪ f ⁻¹' K')ᶜ = Kᶜ ∩ f ⁻¹' K'ᶜ := by rw [compl_union, preimage_compl]
  have ho : IsOpen (K ∪ f ⁻¹' K')ᶜ := by
    rw [hset]
    exact hf.continuousOn.isOpen_inter_preimage hK.isOpen_compl hK'.isOpen_compl
  refine ⟨isOpen_compl_iff.1 ho, ?_, ?_⟩
  · let r : ↥(K ∪ f ⁻¹' K')ᶜ → ↥K'ᶜ := fun x => ⟨f x, fun h => x.2 (.inr h)⟩
    have h1 : IsOpenEmbedding (Subtype.val ∘ r) := by
      have hsub : (K ∪ f ⁻¹' K')ᶜ ⊆ Kᶜ := compl_subset_compl.2 subset_union_left
      exact hf.1.comp (IsOpenEmbedding.inclusion hsub (ho.preimage continuous_subtype_val))
    exact hg.1.comp (IsOpenEmbedding.of_comp _ hK'.isOpen_compl.isOpenEmbedding_subtypeVal h1)
  · refine (hg.2.union (hf.2.image g)).subset fun z hz => ?_
    by_cases h : z ∈ g '' K'ᶜ
    · obtain ⟨y, hy, rfl⟩ := h
      refine .inr ⟨y, fun ⟨x, hx, hxy⟩ => hz ⟨x, ?_, congrArg g hxy⟩, rfl⟩
      rw [hset]
      exact ⟨hx, by rw [mem_preimage, hxy]; exact hy⟩
    · exact .inl h

section Comp

variable {S S' S'' : ClosedOrientedManifold 2} {A : SigmaManifold S} {A' : SigmaManifold S'}
  {A'' : SigmaManifold S''} {L : Set S.carrier} {L' : Set S'.carrier} {e : S.carrier → S'.carrier}
  {e' : S'.carrier → S''.carrier} {K : Set A.carrier} {K' : Set A'.carrier}
  {f : A.carrier → A'.carrier} {g : A'.carrier → A''.carrier}

/-- Two cappings in succession are a capping. -/
theorem IsCapping.comp (hf : IsCapping L e K f) (hg : IsCapping L' e' K' g) :
    IsCapping (L ∪ e ⁻¹' L') (e' ∘ e) (K ∪ f ⁻¹' K') (g ∘ f) := by
  obtain ⟨h1, h2⟩ := isPuncturing_comp hf.isClosed hf.isPuncturing hg.isPuncturing hg.isClosed
  have hmem : ∀ {x}, x ∉ K ∪ f ⁻¹' K' → x ∉ K ∧ f x ∉ K' := fun h =>
    ⟨fun h' => h (.inl h'), fun h' => h (.inr h')⟩
  refine ⟨h1, h2, fun p => ?_, fun p hp => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hp : p ∈ L
    · exact iff_of_true (.inl ((hf.boundaryMap_mem_iff p).2 hp)) (.inl hp)
    · rw [mem_union, mem_union, hf.boundaryMap_mem_iff, mem_preimage, mem_preimage,
        hf.apply_boundaryMap p hp, hg.boundaryMap_mem_iff]
  · have hp1 : p ∉ L := fun h => hp (.inl h)
    rw [comp_apply, hf.apply_boundaryMap p hp1, hg.apply_boundaryMap _ fun h => hp (.inr h)]
    rfl
  · exact (hf.isLocalDiffeomorphAt x (hmem hx).1).comp (𝓡∂ 3) A''.carrier
      (hg.isLocalDiffeomorphAt _ (hmem hx).2)
  · exact (hg.preservesAt _ (hmem hx).2).comp (hf.preservesAt x (hmem hx).1)
      ((hg.isLocalDiffeomorphAt _ (hmem hx).2).mdifferentiableAt (by simp))
      ((hf.isLocalDiffeomorphAt x (hmem hx).1).mdifferentiableAt (by simp))

end Comp

end UniversalPairing
