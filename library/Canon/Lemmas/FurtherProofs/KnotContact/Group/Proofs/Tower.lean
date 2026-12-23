/-
Maps of complexes without circle maps to immersed irreducible 3-manifolds are contractible.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Group.Proofs.BallCriterion
import Canon.Lemmas.FurtherProofs.KnotContact.Group.FilledArguments
import Canon.Lemmas.FurtherProofs.KnotContact.Group.FilledIrreducible
import Canon.Lemmas.FurtherProofs.KnotContact.Group.Filling
import Canon.Lemmas.FurtherProofs.KnotContact.Group.Proofs.FlatDomain
import Canon.Lemmas.FurtherProofs.KnotContact.Group.FlatUnion
import Canon.Lemmas.FurtherProofs.KnotContact.Group.Arguments
import Canon.Lemmas.FurtherProofs.KnotContact.Group.Proofs.MapCover

/-!
# The tower

Let `K` be a compact space on which maps to the circle have arguments, and `f` a map from `K` to an
irreducible 3-manifold `M` immersed in `ℝ³`, where maps to the circle with compact support have
arguments.  Finitely many balls of `M` cover `f (K)`; their union, filled, is a compact irreducible
domain `P`, and `f` lifts to the cover of `P` that belongs to the image of the fundamental group of
`K`.  If fewer of the balls meet there, one goes on with this cover.  Otherwise the union of the
balls lifts to the cover, so maps from `P` to the circle have arguments, and `P` is a ball.

## Main results

* `Manifold3.nullhomotopic_of_isBallLift`
-/

open Set Topology Metric TopManifold

namespace Manifold3

variable {K : Type} [TopologicalSpace K]

/-- The image of a point lies in the lifted ball of a centre to which it is joined by a small
connected set. -/
theorem IsBallLift.apply_eq_of_isPreconnected {M ι : Type*} [TopologicalSpace M] [T2Space M]
    {δ : M → EuclideanSpace ℝ (Fin 3)} (hδ : IsLocalHomeomorph δ)
    {v : ι → EuclideanSpace ℝ (Fin 3)} {r : ℝ} {σ : ι → EuclideanSpace ℝ (Fin 3) → M}
    (hσ : IsBallLift δ v r σ) (f : C(K, M)) {a : ι} {c k : K} (hc : σ a (δ (f c)) = f c) {O : Set K}
    (hO : IsPreconnected O) (hcO : c ∈ O) (hkO : k ∈ O)
    (h : ∀ x ∈ O, δ (f x) ∈ closedBall (v a) r) : σ a (δ (f k)) = f k :=
  (T2Space.isSeparatedMap δ).eqOn_of_comp_eqOn hδ.isLocallyInjective hO
    ((hσ.continuousOn a).comp (hδ.continuous.comp f.continuous).continuousOn h)
    f.continuous.continuousOn (fun x hx => hσ.apply_eq a (h x hx)) hcO hc hkO

/-- The lifted open balls are open. -/
theorem IsBallLift.isOpen_image_ball {M ι : Type*} [TopologicalSpace M]
    {δ : M → EuclideanSpace ℝ (Fin 3)} (hδ : IsLocalHomeomorph δ)
    {v : ι → EuclideanSpace ℝ (Fin 3)} {r : ℝ} {σ : ι → EuclideanSpace ℝ (Fin 3) → M}
    (hσ : IsBallLift δ v r σ) (a : ι) : IsOpen (σ a '' ball (v a) r) := by
  have h : IsLocalHomeomorph fun y : ball (v a) r => σ a y := by
    refine IsLocalHomeomorph.of_comp (g := δ) ?_ hδ
      (((hσ.continuousOn a).mono ball_subset_closedBall).domRestrict)
    rw [show δ ∘ (fun y : ball (v a) r => σ a y) = Subtype.val from
      funext fun y => hσ.apply_eq a (ball_subset_closedBall y.2)]
    exact isOpen_ball.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  rw [image_eq_range]
  exact h.isOpenMap.isOpen_range

/-- The union of lifted balls whose centres lie in a connected set that it contains is connected. -/
theorem IsBallLift.isConnected_liftedUnion {M ι : Type*} [TopologicalSpace M]
    {δ : M → EuclideanSpace ℝ (Fin 3)} {v : ι → EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r)
    {σ : ι → EuclideanSpace ℝ (Fin 3) → M} (hσ : IsBallLift δ v r σ) {C : Set M}
    (hC : IsConnected C) (hCσ : C ⊆ liftedUnion v r σ) (hv : ∀ a, σ a (v a) ∈ C) :
    IsConnected (liftedUnion v r σ) := by
  obtain ⟨x, hx⟩ := hC.nonempty
  have h : liftedUnion v r σ = ⋃ a, (σ a '' closedBall (v a) r ∪ C) := by
    refine Subset.antisymm (iUnion_mono fun a => subset_union_left) (iUnion_subset fun a =>
      union_subset (subset_iUnion (fun a => σ a '' closedBall (v a) r) a) hCσ)
  refine ⟨⟨x, hCσ hx⟩, h ▸ isPreconnected_iUnion ⟨x, mem_iInter.2 fun a => Or.inr hx⟩ fun a =>
    IsPreconnected.union (σ a (v a)) (mem_image_of_mem _ (mem_closedBall_self hr)) (hv a)
      ((convex_closedBall _ _).isPreconnected.image _ (hσ.continuousOn a)) hC.isPreconnected⟩

/-- **The tower.** -/
theorem nullhomotopic_of_isBallLift [PathConnectedSpace K] [LocallyPathConnectedSpace K]
    (hK : HasArguments K) {ι : Type} [Finite ι] (c : ι → K) (ρ : K → EuclideanSpace ℝ (Fin 3))
    {R : ℝ} (hR : 0 ≤ R)
    (hc : ∀ k, ∃ a, ∃ O : Set K, IsPreconnected O ∧ c a ∈ O ∧ k ∈ O ∧
      ∀ x ∈ O, ρ x ∈ closedBall (ρ (c a)) R) (n : ℕ) :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
      (δ : M → EuclideanSpace ℝ (Fin 3)), IsLocalHomeomorph δ → IsIrreducible M →
      (∀ u : C(M, Circle), HasCompactMulSupport u →
        ∃ g : C(M, ℝ), ∀ x, Circle.exp (g x) = u x) →
      ∀ f : C(K, M), (∀ k, δ (f k) = ρ k) → ∀ r, R < r →
        ∀ σ : ι → EuclideanSpace ℝ (Fin 3) → M, IsBallLift δ (fun a => ρ (c a)) r σ →
          (∀ a, σ a (ρ (c a)) = f (c a)) → (overlaps (fun a => ρ (c a)) r σ).ncard = n →
            f.Nullhomotopic := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M _ _ _ δ hδ hirr hM f hf r hr σ hσ hσf hn
  set v : ι → EuclideanSpace ℝ (Fin 3) := fun a => ρ (c a) with hv
  have := hδ.locallyPathConnectedSpace
  -- a domain of lifted balls, and its filling
  obtain ⟨s, hs, hflat⟩ := hσ.exists_isFlatSideAt hδ hr
  have hσs := hσ.mono hs.2.le
  have hcover : ∀ k, ∃ a, ρ k ∈ closedBall (v a) R ∧ σ a (ρ k) = f k := fun k => by
    obtain ⟨a, O, hO, hcO, hkO, h⟩ := hc k
    refine ⟨a, h k hkO, ?_⟩
    rw [← hf k]
    exact (hσ.mono hr.le).apply_eq_of_isPreconnected hδ f (by rw [hf]; exact hσf a) hO hcO hkO
      fun x hx => by rw [hf]; exact h x hx
  have hcomp : IsCompact (liftedUnion v s σ) := isCompact_iUnion fun a =>
    (isCompact_closedBall _ _).image_of_continuousOn (hσs.continuousOn a)
  have hconn : IsConnected (liftedUnion v s σ) :=
    hσs.isConnected_liftedUnion (hR.trans hs.1.le) (isConnected_range f.continuous)
      (range_subset_iff.2 fun k => by
        obtain ⟨a, ha, h⟩ := hcover k
        exact h ▸ apply_mem_liftedUnion a (closedBall_subset_closedBall hs.1.le ha))
      fun a => ⟨c a, (hσf a).symm⟩
  obtain ⟨P, hP, hPc, hDP, hPD, ⟨z, hz⟩, hPflat, hPC⟩ :=
    exists_filling (not_compactSpace_of_isLocalHomeomorph (M := M) hδ) hcomp hconn hflat
  have := isCompact_iff_compactSpace.1 hP
  have := isConnected_iff_connectedSpace.1 hPc
  have hchart : ∀ x : M, ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (2 + 1))),
      x ∈ φ.source := fun x => (hδ x).imp fun _ h => h.1
  have hor := isOrientableManifold_of_isFlatSideAt hδ hP hPflat
  have hPirr := isIrreducible_of_filled hchart hirr hPC
  have hbd : boundary 3 P = Subtype.val ⁻¹' frontier P := boundary_of_flatSide (n := 2) hchart hPflat
  have hbdn : (boundary 3 P).Nonempty := ⟨⟨z, hP.isClosed.frontier_subset hz⟩, hbd ▸ hz⟩
  -- points of smaller balls are interior points
  set s' := (R + s) / 2 with hs'
  have hRs' : R < s' := by linarith [hs.1]
  have hs's : s' < s := by linarith [hs.1]
  have hint : ∀ a, ∀ y ∈ closedBall (v a) s', σ a y ∈ interior P := fun a y hy =>
    interior_maximal ((image_mono ball_subset_closedBall).trans
      ((subset_iUnion (fun a => σ a '' closedBall (v a) s) a).trans hDP))
      (hσs.isOpen_image_ball hδ a) (mem_image_of_mem _ (closedBall_subset_ball hs's hy))
  have hfint : ∀ k, f k ∈ interior P := fun k => by
    obtain ⟨a, ha, h⟩ := hcover k
    exact h ▸ hint a _ (closedBall_subset_closedBall hRs'.le ha)
  let fP : C(K, P) := ⟨fun k => ⟨f k, interior_subset (hfint k)⟩, by fun_prop⟩
  have hnb : ∀ x : P, (x : M) ∈ interior P ↔ x ∉ boundary 3 P := fun x => by
    rw [hbd]
    exact ⟨fun h h' => h'.2 h, fun h => by_contra fun h' => h ⟨subset_closure x.2, h'⟩⟩
  -- the cover of the filling that belongs to the map
  obtain ⟨M', _, π, f', _, _, hπ, hπb, hπf, hirr', hM', hN, hlift⟩ :=
    exists_cover_of_map hK hor hPirr hbdn fP fun k => (hnb _).1 (hfint k)
  let δ' : M' → EuclideanSpace ℝ (Fin 3) := fun m => δ (π m)
  have hδ' : IsLocalHomeomorph δ' := isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2
    ((hδ.isLocalHomeomorphOn.comp (isLocalHomeomorphOn_val P) (mapsTo_univ _ _)).comp
      hπ.isLocalHomeomorphOn fun m _ => (hnb _).2 (hπb m))
  -- the balls lift
  classical
  let σP : ι → EuclideanSpace ℝ (Fin 3) → P := fun a y =>
    if h : σ a y ∈ P then ⟨σ a y, h⟩ else fP (c a)
  have hσP : ∀ a, ∀ y ∈ closedBall (v a) s', (σP a y : M) = σ a y := fun a y hy => by
    simp [σP, interior_subset (hint a y hy)]
  have hσPc : ∀ a, ContinuousOn (σP a) (closedBall (v a) s') := fun a =>
    IsInducing.subtypeVal.continuousOn_iff.2
      (((hσs.mono hs's.le).continuousOn a).congr fun y hy => hσP a y hy)
  have hv' : ∀ a, v a ∈ closedBall (v a) s' := fun a => mem_closedBall_self (hR.trans hRs'.le)
  choose σ' hσ'c hσ'v hσ'π using fun a => hlift (v a) s' (σP a) (hR.trans hRs'.le) (hσPc a)
    (fun y hy => (hnb _).1 (by rw [hσP a y hy]; exact hint a y hy)) (f' (c a))
    (Subtype.ext ((congrArg Subtype.val (hπf (c a))).trans
      ((hσf a).symm.trans (hσP a _ (hv' a)).symm)))
  have hσ' : IsBallLift δ' v s' σ' :=
    ⟨hσ'c, fun a y hy => by
      show δ (π (σ' a y)) = y
      rw [hσ'π a y hy, hσP a y hy]
      exact (hσs.mono hs's.le).apply_eq a hy⟩
  have hover : overlaps v s' σ' ⊆ overlaps v r σ := fun p ⟨y, hy, h⟩ =>
    overlaps_mono (hs's.le.trans hs.2.le) ⟨y, hy, by
      rw [← hσP _ y hy.1, ← hσP _ y hy.2, ← hσ'π _ y hy.1, ← hσ'π _ y hy.2, h]⟩
  have hfin : (overlaps v r σ).Finite := toFinite _
  have hff' : f = (⟨fun m => (π m : M), by fun_prop⟩ : C(M', M)).comp f' := by
    ext k
    exact (congrArg Subtype.val (hπf k)).symm
  by_cases heq : overlaps v s' σ' = overlaps v r σ
  · -- the balls lift with the same overlaps: the filling is a ball
    have hargs : HasArguments P := fun u => by
      obtain ⟨g, hg⟩ := hN u
      obtain ⟨k, hk⟩ := hσs.exists_argument hδ (hR.trans hRs'.le) hs's.le
        (u.comp ⟨inclusion hDP, continuous_inclusion hDP⟩) (fun a y => g (σ' a y))
        (fun a => g.continuous.comp_continuousOn (hσ'c a)) (fun a y hy => by
          rw [hg, hσ'π a y hy]
          exact congrArg u (Subtype.ext (hσP a y hy))) fun a b hab => by
        obtain ⟨y, hy, h⟩ : (a, b) ∈ overlaps v s' σ' := heq ▸ overlaps_mono hs.2.le hab
        exact ⟨y, hy, congrArg g h⟩
      exact exists_argument_of_frontier_subset hM hP hcomp.isClosed hDP hPD u k hk
    obtain ⟨e⟩ := nonempty_homeomorph_closedBall_of_hasArguments hor hPirr hbdn hargs
    have : ContractibleSpace P := by
      have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
      exact e.contractibleSpace
    exact ((id_nullhomotopic P).comp_left fP).comp_right ⟨Subtype.val, continuous_subtype_val⟩
  · -- fewer balls meet
    have hlt : (overlaps v s' σ').ncard < n := hn ▸ ncard_lt_ncard (hover.ssubset_of_ne heq) hfin
    rw [hff']
    exact (ih _ hlt M' δ' hδ' hirr' hM' f' (fun k => by
      show δ (π (f' k)) = ρ k
      rw [hπf k]
      exact hf k) s' hRs' σ' hσ' hσ'v rfl).comp_right _

end Manifold3
