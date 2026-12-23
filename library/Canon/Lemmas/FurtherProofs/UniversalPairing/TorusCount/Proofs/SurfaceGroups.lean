/-
The groups of the components of a closed surface: tori, and those with cyclic commutative subgroups.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.TorusTheorem.Surface.SurfaceGroup
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.SurfaceTori

/-!
# The groups of the components of a surface

The fundamental group of a torus is commutative and has two classes of powers.  Each other closed
orientable surface is a sphere, or its group is not commutative.  Then two elements which commute
are in one cyclic subgroup, and some homomorphism to a free group does not vanish on a given
element, so it is injective on the elements which commute with this one.  Subgroups of free groups
are free.  So the commutative subgroups of the group of the surface are cyclic.

## Main results

* `UniversalPairing.isCyclic_of_le_range`: the commutative subgroups.
* `UniversalPairing.isTorusGroup_range_iff`: a component of a surface is a torus exactly when its
  group is a torus group.
-/

open BordismB Function Set Topology

open scoped Manifold

namespace UniversalPairing

/-- A commutative free group is cyclic. -/
theorem isCyclic_of_isFreeGroup {F : Type*} [Group F] [IsFreeGroup F]
    (h : ∀ x y : F, Commute x y) : IsCyclic F := by
  let e := IsFreeGroup.toFreeGroup F
  have hs := Canon.subsingleton_of_forall_commute_freeGroup fun u v => by
    simpa using (h (e.symm u) (e.symm v)).map e.toMonoidHom
  suffices IsCyclic (FreeGroup (IsFreeGroup.Generators F)) from
    isCyclic_of_injective e.toMonoidHom e.injective
  rcases isEmpty_or_nonempty (IsFreeGroup.Generators F) with _ | ⟨⟨a⟩⟩
  · infer_instance
  · refine ⟨FreeGroup.of a, fun x => ?_⟩
    have hr : range (FreeGroup.of : IsFreeGroup.Generators F → _) = {FreeGroup.of a} :=
      (range_subset_iff.2 fun b => congrArg _ (Subsingleton.elim b a)).antisymm
        (singleton_subset_iff.2 ⟨a, rfl⟩)
    change x ∈ Subgroup.zpowers _
    rw [Subgroup.zpowers_eq_closure, ← hr, FreeGroup.closure_range_of]
    trivial

/-- Let elements that commute be in one cyclic subgroup, and let every element be seen in a free
group.  Then commutative subgroups are cyclic. -/
theorem isCyclic_of_inCyclic {G F : Type*} [Group G] [Group F] [IsFreeGroup F]
    (hG : ∀ x y : G, Commute x y → Canon.InCyclic x y)
    (hF : ∀ x : G, x ≠ 1 → ∃ f : G →* F, f x ≠ 1) {H : Subgroup G}
    (hH : ∀ x ∈ H, ∀ y ∈ H, Commute x y) : IsCyclic H := by
  rcases subsingleton_or_nontrivial H with _ | _
  · infer_instance
  obtain ⟨⟨x, hx⟩, hx1⟩ := exists_ne (1 : H)
  obtain ⟨f, hf⟩ := hF x fun h => hx1 (Subtype.ext h)
  have := Canon.isMulTorsionFree_of_isFreeGroup (G := F)
  have hinj : Injective (f.comp H.subtype) := (injective_iff_map_eq_one _).2 fun ⟨y, hy⟩ h => by
    obtain ⟨c, ⟨m, rfl⟩, ⟨n, rfl⟩⟩ := hG x y (hH x hx y hy)
    have h' : f c ^ n = 1 := (map_zpow f c n).symm.trans h
    rcases eq_or_ne n 0 with rfl | hn
    · exact Subtype.ext (zpow_zero c)
    · refine (hf ?_).elim
      simp only [map_zpow, (IsMulTorsionFree.zpow_eq_one_iff_left hn).1 h', one_zpow]
  have : IsCyclic (f.comp H.subtype).range := isCyclic_of_isFreeGroup <| by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    exact Subtype.ext ((hH a a.2 b b.2).map f)
  exact isCyclic_of_injective (f.comp H.subtype).rangeRestrict
    fun a b hab => hinj (congrArg Subtype.val hab)

section Surface

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]

/-- The commutative subgroups of the group of a closed orientable surface are cyclic if this group
is not commutative. -/
theorem isCyclic_of_not_commute (hor : Canon.IsOrientableManifold 2 X)
    (hint : Canon.manifoldInterior 2 X = univ) {x : X}
    (hna : ∃ a b : FundamentalGroup X x, ¬ Commute a b) {H : Subgroup (FundamentalGroup X x)}
    (hH : ∀ a ∈ H, ∀ b ∈ H, Commute a b) : IsCyclic H := by
  have := hor.1.t2Space
  obtain ⟨cs, hcs⟩ := Canon.exists_chartedSpace_isManifold_of_surface hint
  obtain ⟨o⟩ := hor.isSmoothlyOrientable (n := 2) (M := X)
  let S : Canon.ClosedOrientedManifold 2 := { carrier := X, orientation := o }
  have : ConnectedSpace S.carrier := ‹ConnectedSpace X›
  obtain ⟨g, -, hπ⟩ := hor.exists_surfaceGroup hint
  obtain ⟨d⟩ := hπ x
  refine isCyclic_of_inCyclic (F := FreeGroup (Fin 2))
    (fun a b => Canon.inCyclic_of_commute_of_not_commute (S := S) hna) (fun w hw => ?_) hH
  obtain ⟨f, hf⟩ := Canon.SurfaceWord.exists_hom_freeGroup_orientableWord g (w := d w) fun h =>
    hw (d.injective (h.trans (map_one d).symm))
  exact ⟨f.comp d.toMonoidHom, hf⟩

end Surface

/-- The group of the torus. -/
theorem isTorusGroup_range_of_int {Γ : Type*} [Group Γ]
    {φ : Multiplicative ℤ × Multiplicative ℤ →* Γ} (hφ : Injective φ) : IsTorusGroup φ.range where
  commute := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact (Commute.all x y).map φ
  exists_ne := by
    have h : Multiplicative.ofAdd (1 : ℤ) ≠ 1 := by decide
    refine ⟨_, ⟨(.ofAdd 1, 1), rfl⟩, _, ⟨(1, .ofAdd 1), rfl⟩, fun e => h ?_, fun e => h ?_,
      fun e => ?_⟩
    · exact congrArg Prod.fst (hφ (e.trans (map_one φ).symm))
    · exact congrArg Prod.snd (hφ (e.trans (map_one φ).symm))
    · obtain ⟨m, n, hm, -, e⟩ := PowerClass.mk_eq_mk.1 e
      rw [← map_zpow, ← map_zpow] at e
      exact hm (by simpa using congrArg Prod.fst (hφ e))

section Component

variable {S : ClosedOrientedManifold 2} {s : S.carrier}

variable (s) in
/-- The components of a surface are orientable. -/
theorem isOrientableManifold_component :
    Canon.IsOrientableManifold 2 (connectedComponent s) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : Nonempty (connectedComponent s) := ⟨componentPoint s⟩
  exact S.isOrientableManifold_other.of_isOpenEmbedding
    isOpen_connectedComponent.isOpenEmbedding_subtypeVal

variable (s) in
/-- The components of a surface have no boundary. -/
theorem manifoldInterior_component : Canon.manifoldInterior 2 (connectedComponent s) = univ := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  exact Canon.manifoldInterior_eq_univ_of_chartedSpace
    (M := (⟨connectedComponent s, isOpen_connectedComponent⟩ : TopologicalSpace.Opens S.carrier))

variable {Γ : Type*} [Group Γ] {f : FundamentalGroup S.carrier s →* Γ} (hf : Injective f)
include hf

/-- The commutative subgroups of the group of a component that is no torus are cyclic. -/
theorem isCyclic_of_le_range (hs : IsEmpty (connectedComponent s ≃ₜ Circle × Circle))
    {H : Subgroup Γ} (hH : H ≤ f.range) (hc : ∀ x ∈ H, ∀ y ∈ H, Commute x y) : IsCyclic H := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : CompactSpace (connectedComponent s) :=
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace (connectedComponent s) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  let g := f.comp (componentEquiv s).toMonoidHom
  have hg : Injective g := hf.comp (componentEquiv s).injective
  have hr : H ≤ g.range := fun x hx => by
    obtain ⟨y, rfl⟩ := hH hx
    exact ⟨(componentEquiv s).symm y, congrArg f ((componentEquiv s).apply_symm_apply y)⟩
  have hcyc : IsCyclic (H.comap g) := by
    have hcom : ∀ x ∈ H.comap g, ∀ y ∈ H.comap g, Commute x y := fun x hx y hy =>
      hg ((map_mul g x y).trans ((hc _ hx _ hy).eq.trans (map_mul g y x).symm))
    by_cases hna : ∃ a b : FundamentalGroup (connectedComponent s) (componentPoint s), ¬ Commute a b
    · exact isCyclic_of_not_commute (isOrientableManifold_component s)
        (manifoldInterior_component s) hna hcom
    push Not at hna
    have : Subsingleton (FundamentalGroup (connectedComponent s) (componentPoint s)) := by
      by_contra h
      rw [not_subsingleton_iff_nontrivial] at h
      exact hs.false (TorusTheorem.nonempty_homeomorph_torus_of_commute
        (isOrientableManifold_component s) (manifoldInterior_component s) hna).some
    infer_instance
  have e := (H.comap g).equivMapOfInjective g hg
  rw [Subgroup.map_comap_eq, inf_eq_right.2 hr] at e
  exact isCyclic_of_surjective e e.surjective

/-- **A component of a surface is a torus** exactly when its group is a torus group. -/
theorem isTorusGroup_range_iff :
    IsTorusGroup f.range ↔ Nonempty (connectedComponent s ≃ₜ Circle × Circle) := by
  refine ⟨fun h => ?_, fun ⟨τ⟩ => ?_⟩
  · by_contra hs
    exact h.not_isCyclic (isCyclic_of_le_range hf (not_nonempty_iff.1 hs) le_rfl fun x hx y hy =>
      h.commute hx hy)
  · have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
    let e := ((FundamentalGroup.torusEquiv _ _).symm.trans (MulEquiv.ofBijective _
      (FundamentalGroup.map_homeomorph_bijective τ (componentPoint s))).symm).trans
        (componentEquiv s)
    have h := isTorusGroup_range_of_int (φ := f.comp e.toMonoidHom) (hf.comp e.injective)
    rwa [MonoidHom.range_comp, MonoidHom.range_eq_top.2 e.surjective, ← MonoidHom.range_eq_map] at h

/-- The group of a component is a torus group, or its commutative subgroups are cyclic. -/
theorem isTorusGroup_range_or : IsTorusGroup f.range ∨
    ∀ H ≤ f.range, (∀ x ∈ H, ∀ y ∈ H, Commute x y) → IsCyclic H := by
  rw [isTorusGroup_range_iff hf, or_iff_not_imp_left, not_nonempty_iff]
  exact fun hs H hH hc => isCyclic_of_le_range hf hs hH hc

end Component

end UniversalPairing
