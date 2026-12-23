/-
The fundamental groups of the spaces that are made of the pieces of a tree.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.OpenCollar
import Canon.Lemmas.FurtherProofs.GraphManifold.PantsGroup

/-!
# The fundamental groups of the spaces of a tree of pieces

The fundamental group of a space that is made of the pieces of a tree is the amalgam of those of the
pieces: it satisfies `GraphManifold.Code.IsGroup`, with the map of the boundary torus.  This is the
theorem of Seifert and van Kampen, applied to one torus after the other.

## Main results

* `GraphManifold.IsGluedAlong.existsUnique_monoidHom_three`: the group of a space that is glued from
  a piece and two others attached to it.
* `GraphManifold.Code.Realises.isGroup`: the group of a space bounded by a torus.
* `GraphManifold.ClosedCode.Realises.isGroup`: the group of a closed space.
-/

open Set Topology unitInterval Manifold3 FundamentalGroup

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

section Three

variable {P K L T M : Type*} [TopologicalSpace P] [TopologicalSpace K] [TopologicalSpace L]
  [TopologicalSpace T] [TopologicalSpace M]

/-- Maps that are induced along paths compose. -/
theorem map_pathMap (i : C(P, M)) (k : C(K, P)) {x y : P} (γ : Path x y) {q : K} (h : k q = y)
    (c : FundamentalGroup K q) :
    map i x (pathMap k γ h c) = pathMap (i.comp k) (γ.map i.continuous) (congrArg i h) c := by
  subst h
  refine (fundamentalGroupMulEquivOfPath (γ.map i.continuous)).injective ?_
  rw [← map_fundamentalGroupMulEquivOfPath]
  refine (congrArg (map i (k q)) ((fundamentalGroupMulEquivOfPath γ).apply_symm_apply _)).trans
    (((fundamentalGroupMulEquivOfPath (γ.map i.continuous)).apply_symm_apply _).trans ?_).symm
  exact (mapOfEq_rfl_apply (i.comp k) c).trans ((map_comp_apply i k q c).trans
    (congrArg (map i (k q)) (mapOfEq_rfl_apply k c)).symm)

/-- A map that is induced along a path, after one that is induced. -/
theorem pathMap_map (k : C(K, M)) (f : C(T, K)) {x y : M} (γ : Path x y) {t : T} (h : k (f t) = y)
    (c : FundamentalGroup T t) : pathMap k γ h (map f t c) = pathMap (k.comp f) γ h c := by
  subst h
  refine congrArg (fundamentalGroupMulEquivOfPath γ).symm ((mapOfEq_rfl_apply k _).trans
    ((map_comp_apply k f t c).symm.trans (mapOfEq_rfl_apply (k.comp f) c).symm))

/-- A map that is induced along a path, after one that preserves base points. -/
theorem pathMap_mapOfEq (k : C(K, M)) (f : C(T, K)) {x : M} {q : K} (γ : Path x (k q)) {t : T}
    (h : f t = q) (c : FundamentalGroup T t) :
    pathMap (k.comp f) (γ.cast rfl (congrArg k h)) rfl c = pathMap k γ rfl (mapOfEq f h c) := by
  subst h
  rw [mapOfEq_rfl_apply]
  exact (pathMap_map k f γ rfl c).symm

/-- The maps that two glued pieces induce agree on the seam. -/
theorem pathMap_map_eq {j : C(P, M)} {k : C(K, M)} {a : C(T, P)} {f : C(T, K)}
    (h : ∀ t, k (f t) = j (a t)) {p : P} {t : T} (γ : Path p (a t)) (c : FundamentalGroup T t) :
    pathMap k (γ.map j.continuous) (h t) (map f t c) = map j p (pathMap a γ rfl c) := by
  have key : ∀ u : C(T, M), j.comp a = u → ∀ h' : u t = j (a t),
      pathMap u (γ.map j.continuous) h' c = map j p (pathMap a γ rfl c) := by
    rintro _ rfl h'
    exact (map_pathMap j a γ rfl c).symm
  exact (pathMap_map k f _ (h t) c).trans
    (key (k.comp f) (ContinuousMap.ext fun t => (h t).symm) (h t))

omit [TopologicalSpace T] in
/-- If two pieces are attached to a third one, then that and the first of them make a closed
subspace, to which the second is attached. -/
theorem IsGluedAlong.split {j : C(P, M)} {k : C(K, M)} {l : L → M} {a b : T → P} {f : T → K}
    {g : T → L} (h : IsGluedAlong j (Sum.elim k l) (Sum.elim a b) (Sum.map f g)) :
    IsGluedAlong (toSubset j (range j ∪ range k) fun p => .inl ⟨p, rfl⟩)
      (toSubset k (range j ∪ range k) fun p => .inr ⟨p, rfl⟩) a f ∧
    IsGluedAlong (Subtype.val : ↥(range j ∪ range k) → M) l
      (toSubset j (range j ∪ range k) (fun p => .inl ⟨p, rfl⟩) ∘ b) g := by
  have hk : IsClosedEmbedding k := h.right.comp .inl
  have hS := (h.left.isClosed_range.union hk.isClosed_range).isClosedEmbedding_subtypeVal
  have hjk : ∀ p q, j p = k q ↔ ∃ t, p = a t ∧ q = f t := fun p q => by
    refine (h.eq_iff p (.inl q)).trans ⟨?_, fun ⟨t, h1, h2⟩ => ⟨.inl t, h1, congrArg _ h2⟩⟩
    rintro ⟨t | t, h1, h2⟩
    exacts [⟨t, h1, Sum.inl_injective h2⟩, absurd h2 Sum.inl_ne_inr]
  have hjl : ∀ p q, j p = l q ↔ ∃ t, p = b t ∧ q = g t := fun p q => by
    refine (h.eq_iff p (.inr q)).trans ⟨?_, fun ⟨t, h1, h2⟩ => ⟨.inr t, h1, congrArg _ h2⟩⟩
    rintro ⟨t | t, h1, h2⟩
    exacts [absurd h2 Sum.inr_ne_inl, ⟨t, h1, Sum.inr_injective h2⟩]
  refine ⟨⟨hS.of_comp_iff.1 h.left, hS.of_comp_iff.1 hk, eq_univ_of_forall ?_, fun p q =>
    Subtype.ext_iff.trans (hjk p q)⟩, ⟨hS, h.right.comp .inr, ?_, ?_⟩⟩
  · rintro ⟨_, ⟨p, rfl⟩ | ⟨p, rfl⟩⟩
    exacts [.inl ⟨p, rfl⟩, .inr ⟨p, rfl⟩]
  · rw [Subtype.range_coe, union_assoc, ← Sum.elim_range, h.cover]
  · rintro ⟨_, ⟨p, rfl⟩ | ⟨p, rfl⟩⟩ q
    · exact (hjl p q).trans (exists_congr fun t => and_congr_left fun _ =>
        ⟨fun e => Subtype.ext (congrArg j e), fun e => h.left.injective (congrArg Subtype.val e)⟩)
    · refine ⟨fun e => absurd (h.right.injective (a₁ := .inl p) (a₂ := .inr q) e)
        Sum.inl_ne_inr, ?_⟩
      rintro ⟨t, h1, rfl⟩
      exact (congrArg Subtype.val h1).trans ((hjl _ _).2 ⟨t, rfl, rfl⟩)

/-- **The group of a space that is glued from a piece and two others attached to it**: the amalgam
of the three fundamental groups. -/
theorem IsGluedAlong.existsUnique_monoidHom_three [PathConnectedSpace P] [PathConnectedSpace K]
    [PathConnectedSpace L] [PathConnectedSpace T] {j : C(P, M)} {k : C(K, M)} {l : C(L, M)}
    {a b : C(T, P)} {f : C(T, K)} {g : C(T, L)}
    (h : IsGluedAlong j (Sum.elim k l) (Sum.elim a b) (Sum.map f g)) (ha : HasOpenCollar a)
    (hf : HasOpenCollar f) (hg : HasOpenCollar g) {β : T × CollarHeight → P}
    (hβ : IsOpenEmbedding β) (hb : ∀ t, β (t, .zero) = b t) (hβa : ∀ t, a t ∉ range β) {t₀ : T}
    {p₀ : P} (γ : Path p₀ (a t₀)) (δ : Path p₀ (b t₀)) (hγ : k (f t₀) = j (a t₀))
    (hδ : l (g t₀) = j (b t₀)) {H : Type*} [Group H] (p' : FundamentalGroup P p₀ →* H)
    (k' : FundamentalGroup K (f t₀) →* H) (l' : FundamentalGroup L (g t₀) →* H)
    (hk : p'.comp (pathMap a γ rfl) = k'.comp (map f t₀))
    (hl : p'.comp (pathMap b δ rfl) = l'.comp (map g t₀)) :
    ∃! h : FundamentalGroup M (j p₀) →* H, h.comp (map j p₀) = p' ∧
      h.comp (pathMap k (γ.map j.continuous) hγ) = k' ∧
        h.comp (pathMap l (δ.map j.continuous) hδ) = l' := by
  obtain ⟨h₁, h₂⟩ := h.split
  set X := range j ∪ range k
  let i : C(P, X) := toSubset j X fun p => .inl ⟨p, rfl⟩
  let i' : C(K, X) := toSubset k X fun p => .inr ⟨p, rfl⟩
  let v : C(X, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hX : PathConnectedSpace X := isPathConnected_iff_pathConnectedSpace.1
    ((isPathConnected_range j.continuous).union (isPathConnected_range k.continuous)
      ⟨_, ⟨_, rfl⟩, _, hγ⟩)
  have hγ' : i' (f t₀) = i (a t₀) := Subtype.ext hγ
  obtain ⟨u, ⟨hu, hu'⟩, huniq⟩ := h₁.existsUnique_monoidHom ha hf γ hγ' p' k' hk
  have hmap : (map i p₀).comp (pathMap b δ rfl) = pathMap (i.comp b) (δ.map i.continuous) rfl :=
    MonoidHom.ext (map_pathMap i b δ rfl)
  obtain ⟨w, ⟨hw, hw'⟩, hwuniq⟩ := IsGluedAlong.existsUnique_monoidHom (i := v) (a := i.comp b) h₂
    ⟨i ∘ β, h₁.isOpenEmbedding_comp hβ hβa, fun t => congrArg i (hb t)⟩ hg
    (δ.map i.continuous) hδ u l' (by rw [← hmap, ← MonoidHom.comp_assoc, hu, hl])
  have hj : map j p₀ = (map v (i p₀)).comp (map i p₀) := MonoidHom.ext (map_comp_apply v i p₀)
  have hk₀ : pathMap k (γ.map j.continuous) hγ =
      (map v (i p₀)).comp (pathMap i' (γ.map i.continuous) hγ') :=
    MonoidHom.ext fun c => (map_pathMap v i' (γ.map i.continuous) hγ' c).symm
  refine ⟨w, ⟨?_, ?_, hw'⟩, fun w' ⟨h1, h2, h3⟩ => hwuniq w' ⟨huniq _ ⟨?_, ?_⟩, h3⟩⟩
  · rw [hj, ← hu, ← hw]
    rfl
  · rw [hk₀, ← hu', ← hw]
    rfl
  · rw [← h1, hj]
    rfl
  · rw [← h2, hk₀]
    rfl

end Three

/-- A space that is made of the pieces of a tree is path connected. -/
theorem Code.Realises.pathConnectedSpace {c : Code} {M : Type u} [TopologicalSpace M]
    {φ : Circle × Circle → M} (h : c.Realises M φ) : PathConnectedSpace M := by
  induction c generalizing M φ with
  | solid =>
    obtain ⟨e, -⟩ := h
    have := Metric.simplyConnectedSpace_closedBall (0 : ℂ) zero_le_one
    exact e.surjective.pathConnectedSpace e.continuous
  | node A s B t ihs iht =>
    obtain ⟨j, K, L, f, g, hj, hK, hs, hL, ht, -, hcov, rfl⟩ := h
    rw [pathConnectedSpace_iff_univ, ← hcov]
    exact ((isPathConnected_range hj.continuous).union
      (isPathConnected_iff_pathConnectedSpace.2 (ihs hs))
        ⟨f (1, 1), ⟨_, (hK.apply_eq _).symm⟩, (f _).2⟩).union
      (isPathConnected_iff_pathConnectedSpace.2 (iht ht))
        ⟨g (1, 1), .inl ⟨_, (hL.apply_eq _).symm⟩, (g _).2⟩

/-- The map that a continuous map of the torus induces on fundamental groups. -/
def torusHom {M : Type*} [TopologicalSpace M] (φ : C(Circle × Circle, M)) :
    Lattice →* FundamentalGroup M (φ (1, 1)) :=
  (map φ (1, 1)).comp latticeEquiv.toMonoidHom

/-- The fundamental group of the solid torus. -/
theorem isGroup_solid {M : Type u} [TopologicalSpace M] {φ : C(Circle × Circle, M)}
    (h : Code.solid.Realises M φ) : Code.solid.IsGroup _ (torusHom φ) := by
  obtain ⟨e, he⟩ := h
  let D := Metric.closedBall (0 : ℂ) 1
  have hD : SimplyConnectedSpace D := Metric.simplyConnectedSpace_closedBall 0 zero_le_one
  let i : C(Circle, D) := ⟨fun z => ⟨z, by simp [D, z.norm_coe]⟩, by fun_prop⟩
  obtain rfl : (e : C(D × Circle, M)).comp (i.prodMap (.id Circle)) = φ :=
    ContinuousMap.ext fun x => (he x.1 x.2).symm
  let _ : Unique (FundamentalGroup D (i 1)) := uniqueOfSubsingleton 1
  let E : FundamentalGroup (D × Circle) (i 1, 1) ≃* Multiplicative ℤ :=
    ((prodMulEquiv (i 1) 1).trans .uniqueProd).trans (Circle.fundamentalGroupEquiv 1)
  have hE₀ : ∀ c, E c = Circle.fundamentalGroupEquiv 1 (prodMulEquiv (i 1) 1 c).2 := fun c => rfl
  have hE : ∀ v, E (map (i.prodMap (.id Circle)) (1, 1) (latticeEquiv v)) = .ofAdd (v.toAdd 1) := by
    intro v
    have h1 := congrArg Prod.snd (prodMulEquiv_map_prodMap i (.id Circle) (latticeEquiv v))
    have h2 := congrArg Prod.snd (torusEquiv_latticeEquiv v)
    exact (hE₀ _).trans ((congrArg (Circle.fundamentalGroupEquiv 1)
      (h1.trans (map_id_apply _ _))).trans h2)
  refine ⟨E.symm.trans (MulEquiv.ofBijective (map (e : C(D × Circle, M)) (i 1, 1))
    (map_homeomorph_bijective e _)), fun v => ?_⟩
  exact (map_comp_apply _ _ _ _).trans (congrArg (map (e : C(D × Circle, M)) (i 1, 1))
    (E.eq_symm_apply.2 (hE v)))

/-- The torus to which a tree is attached by a gluing, with a path from the base point. -/
theorem exists_path_gluing {e : PantsGroup ≃* FundamentalGroup _ (pantsTorusMap 0 (1, 1))}
    {i : Fin 3} {γ : Path (pantsTorusMap 0 (1, 1)) (pantsTorusMap i (1, 1))}
    (h : ∀ v, fundamentalGroupMulEquivOfPath γ (e (peripheral i v)) =
      map (pantsTorusMap i) (1, 1) (latticeEquiv v)) (A : Gluing) :
    ∃ δ : Path (pantsTorusMap 0 (1, 1))
        ((pantsTorusMap i).comp (A.homeo : C(Circle × Circle, Circle × Circle)) (1, 1)),
      ∀ v, pathMap ((pantsTorusMap i).comp (A.homeo : C(Circle × Circle, Circle × Circle))) δ rfl
        (latticeEquiv v) = e (peripheral i (A.hom v)) := by
  refine ⟨γ.cast rfl (congrArg (pantsTorusMap i) A.homeo_one), fun v =>
    (pathMap_mapOfEq _ _ γ A.homeo_one _).trans ?_⟩
  rw [A.mapOfEq_homeo]
  exact (MulEquiv.symm_apply_eq _).2 ((mapOfEq_rfl_apply _ _).trans (h _).symm)

/-- **The fundamental group of a space that is made of the pieces of a tree** is that of the tree,
with the map of the group of the boundary torus. -/
theorem Code.Realises.isGroup {c : Code} {M : Type u} [TopologicalSpace M]
    {φ : C(Circle × Circle, M)} (h : c.Realises M φ) : c.IsGroup _ (torusHom φ) := by
  induction c generalizing M with
  | solid => exact isGroup_solid h
  | node A s B t ihs iht =>
    obtain ⟨j, K, L, f, g, hj, hK, hs, hL, ht, hKL, hcov, hφ⟩ := h
    have hglue := isGluedAlong_of_isAttached hj hK hL hKL hcov
    let j' : C(holedAnnulus 1 × Circle, M) := ⟨j, hj.continuous⟩
    let f' : C(Circle × Circle, K) := ⟨f, hs.compact.2.2.continuous⟩
    let g' : C(Circle × Circle, L) := ⟨g, ht.compact.2.2.continuous⟩
    let k' : C(K, M) := ⟨Subtype.val, continuous_subtype_val⟩
    let l' : C(L, M) := ⟨Subtype.val, continuous_subtype_val⟩
    obtain rfl : φ = j'.comp (pantsTorusMap 0) := ContinuousMap.ext (congrFun hφ)
    obtain ⟨e, he₀, he⟩ := exists_pantsGroup_mulEquiv
    obtain ⟨γ, hγ⟩ := he 1
    obtain ⟨γ, hγ⟩ := exists_path_gluing hγ A
    obtain ⟨δ, hδ⟩ := he 2
    obtain ⟨δ, hδ⟩ := exists_path_gluing hδ B
    obtain ⟨α, hα, ha, -⟩ := exists_openCollar_pantsTorus 1
    obtain ⟨β, hβ, hb, hβa⟩ := exists_openCollar_pantsTorus 2
    have := hs.pathConnectedSpace
    have := ht.pathConnectedSpace
    refine ⟨_, _, _, _, torusHom f', torusHom g', (map j' _).comp e.toMonoidHom,
      pathMap k' (γ.map j'.continuous) (hK.apply_eq _),
      pathMap l' (δ.map j'.continuous) (hL.apply_eq _), ihs hs, iht ht, MonoidHom.ext fun v => ?_,
      MonoidHom.ext fun v => ?_, MonoidHom.ext fun v => ?_, fun H _ p₁ k₁ l₁ hk₁ hl₁ => ?_⟩
    · exact (pathMap_map_eq (f := f') hK.apply_eq γ _).trans (congrArg (map j' _) (hγ v))
    · exact (pathMap_map_eq (f := g') hL.apply_eq δ _).trans (congrArg (map j' _) (hδ v))
    · exact (map_comp_apply _ _ _ _).trans (congrArg (map j' _) (he₀ v).symm)
    · have hsymm : ∀ w, (p₁.comp e.symm.toMonoidHom) (e w) = p₁ w := fun w =>
        congrArg p₁ (e.symm_apply_apply w)
      obtain ⟨u, ⟨hu, hu'⟩, huniq⟩ := IsGluedAlong.existsUnique_monoidHom_three (j := j') (k := k')
        (l := l') (f := f') (g := g')
        (a := (pantsTorusMap 1).comp (A.homeo : C(Circle × Circle, Circle × Circle)))
        (b := (pantsTorusMap 2).comp (B.homeo : C(Circle × Circle, Circle × Circle)))
        hglue (.comp_homeomorph ⟨α, hα, ha⟩ A.homeo) hs.hasOpenCollar
        ht.hasOpenCollar (hβ.comp (B.homeo.prodCongr (.refl _)).isOpenEmbedding)
        (fun t => hb (B.homeo t)) (fun t ⟨q, hq⟩ => hβa 1 (by decide) (A.homeo t) ⟨_, hq⟩) γ δ
        (hK.apply_eq _) (hL.apply_eq _) (p₁.comp e.symm.toMonoidHom) k₁ l₁
        (MonoidHom.ext fun c => by
          obtain ⟨v, rfl⟩ := latticeEquiv.surjective c
          exact (congrArg _ (hγ v)).trans ((hsymm _).trans (DFunLike.congr_fun hk₁ v).symm))
        (MonoidHom.ext fun c => by
          obtain ⟨v, rfl⟩ := latticeEquiv.surjective c
          exact (congrArg _ (hδ v)).trans ((hsymm _).trans (DFunLike.congr_fun hl₁ v).symm))
      refine ⟨u, ⟨?_, hu'⟩, fun w ⟨hw, hw'⟩ => huniq w ⟨?_, hw'⟩⟩
      · exact MonoidHom.ext fun c => (DFunLike.congr_fun hu (e c)).trans (hsymm c)
      · refine MonoidHom.ext fun c => ?_
        obtain ⟨c, rfl⟩ := e.surjective c
        exact (DFunLike.congr_fun hw c).trans (hsymm c).symm

/-! ### Closed spaces -/

/-- The property to be the group of a closed tree is invariant under isomorphisms. -/
theorem ClosedCode.IsGroup.of_mulEquiv {c : ClosedCode} {G G' : Type u} [Group G] [Group G']
    (h : c.IsGroup G) (e : G ≃* G') : c.IsGroup G' := by
  obtain ⟨S, T, _, _, f, g, k, l, hf, hg, hkl, hu⟩ := h
  refine ⟨S, T, _, _, f, g, e.toMonoidHom.comp k, e.toMonoidHom.comp l, hf, hg, ?_,
    fun H _ k' l' h => ?_⟩
  · rw [MonoidHom.comp_assoc, hkl]
    rfl
  · obtain ⟨u, ⟨h1, h2⟩, h3⟩ := hu H k' l' h
    refine ⟨u.comp e.symm.toMonoidHom, ⟨MonoidHom.ext fun c => ?_, MonoidHom.ext fun c => ?_⟩,
      fun u' hu' => ?_⟩
    · exact (congrArg u (e.symm_apply_apply _)).trans (DFunLike.congr_fun h1 c)
    · exact (congrArg u (e.symm_apply_apply _)).trans (DFunLike.congr_fun h2 c)
    · rw [← h3 (u'.comp e.toMonoidHom) hu']
      exact MonoidHom.ext fun c => congrArg u' (e.apply_symm_apply c).symm

/-- **The fundamental group of a closed space that is made of the pieces of a tree** is that of the
tree. -/
theorem ClosedCode.Realises.isGroup {c : ClosedCode} {Y : Type u} [TopologicalSpace Y]
    (h : c.Realises Y) (y : Y) : c.IsGroup (FundamentalGroup Y y) := by
  obtain ⟨K, L, f, g, hK, hL, hf, hg, hcov, hKL, hfg⟩ := h
  have hglue := isGluedAlong_of_closedCode hK hL hcov hKL hfg
  let f' : C(Circle × Circle, K) := ⟨f, hf.compact.2.2.continuous⟩
  let g' : C(Circle × Circle, L) := ⟨g, hg.compact.2.2.continuous⟩
  let k : C(K, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let l : C(L, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let a : C(Circle × Circle, K) := f'.comp (c.gluing.homeo : C(Circle × Circle, Circle × Circle))
  let γ : Path (f' (1, 1)) (a (1, 1)) := (Path.refl _).cast rfl (congrArg f' c.gluing.homeo_one)
  have hKc := hf.pathConnectedSpace
  have hLc := hg.pathConnectedSpace
  have hY : PathConnectedSpace Y := by
    rw [pathConnectedSpace_iff_univ, ← hcov]
    exact (isPathConnected_iff_pathConnectedSpace.2 hKc).union
      (isPathConnected_iff_pathConnectedSpace.2 hLc) ⟨g (1, 1), hfg _ ▸ (f _).2, (g _).2⟩
  have hγ : ∀ v, pathMap a γ rfl (latticeEquiv v) =
      map f' (1, 1) (latticeEquiv (c.gluing.hom v)) := fun v => by
    refine (pathMap_mapOfEq f' _ (.refl _) c.gluing.homeo_one _).trans ?_
    rw [c.gluing.mapOfEq_homeo]
    exact (MulEquiv.symm_apply_eq _).2 ((mapOfEq_rfl_apply _ _).trans
      (fundamentalGroupMulEquivOfPath_refl _).symm)
  refine ClosedCode.IsGroup.of_mulEquiv (G := FundamentalGroup Y (k (f' (1, 1)))) ?_
    (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath _ _))
  refine ⟨_, _, _, _, torusHom f', torusHom g', map k _, pathMap l (γ.map k.continuous) (hfg _),
    hf.isGroup, hg.isGroup, MonoidHom.ext fun v => ?_, fun H _ k' l' h => ?_⟩
  · exact (pathMap_map_eq (f := g') (a := a) hfg γ _).trans (congrArg (map k _) (hγ v))
  · exact IsGluedAlong.existsUnique_monoidHom (i := k) (k := l) (a := a) (b := g') hglue
      (hf.hasOpenCollar.comp_homeomorph c.gluing.homeo) hg.hasOpenCollar γ (hfg _) k' l'
      (MonoidHom.ext fun c => by
        obtain ⟨v, rfl⟩ := latticeEquiv.surjective c
        exact (congrArg k' (hγ v)).trans (DFunLike.congr_fun h v).symm)

end FurtherProofs.GraphManifold
