/-
Points over a surface of the target joined near points over which the map is standard.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Joins
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.LocalPaths

/-!
# Local joins

Let `K` be a two-dimensional union of open simplices of a triangulated closed four-manifold, and let
a map to it have a two-dimensional part over `K`.  Near points over which the map is standard, pairs
of points are joined by connected sets: the map is changed a little, off `K`, and sends these sets
into given connected open sets.

## Main result

* `HandleCalculus.Gompf.exists_local_joins`
-/

open Set Function Filter Topology
open HandleCalculus.Wall (ClosedFour)
open EulerVect (carrier)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {T : TriangulationB N.carrier}

/-- Points of finitely many sets, each of them infinite, are chosen different from each other. -/
theorem exists_injective_forall_mem {ι α : Type*} [Finite ι] {U : ι → Set α}
    (h : ∀ i (F : Set α), F.Finite → (U i \ F).Nonempty) :
    ∃ x : ι → α, Injective x ∧ ∀ i, x i ∈ U i := by
  classical
  cases nonempty_fintype ι
  have : Nonempty α ∨ IsEmpty ι := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    exacts [.inr hι, .inl ⟨(h i ∅ finite_empty).some⟩]
  rcases this with ⟨⟨a₀⟩⟩ | hι
  · have key : ∀ s : Finset ι, ∃ x : ι → α, InjOn x s ∧ ∀ i ∈ s, x i ∈ U i := fun s => by
      induction s using Finset.induction_on with
      | empty => exact ⟨fun _ => a₀, by simp, by simp⟩
      | insert a s ha ih =>
        obtain ⟨x, hx, hxU⟩ := ih
        obtain ⟨y, hy, hyx⟩ := h a (x '' s) (s.finite_toSet.image x)
        have hne : ∀ i ∈ s, update x a y i = x i := fun i hi =>
          update_of_ne (ne_of_mem_of_not_mem hi ha) y x
        refine ⟨update x a y, ?_, fun i hi => ?_⟩
        · rw [Finset.coe_insert, injOn_insert (by simpa using ha)]
          refine ⟨(hx.congr fun i hi => (hne i hi).symm), ?_⟩
          rw [update_self, image_congr fun i hi => hne i hi]
          exact hyx
        · rcases Finset.mem_insert.1 hi with rfl | hi
          · rwa [update_self]
          · rw [hne i hi]
            exact hxU i hi
    obtain ⟨x, hx, hxU⟩ := key Finset.univ
    exact ⟨x, fun i j h => hx (by simp) (by simp) h, fun i => hxU i (Finset.mem_univ i)⟩
  · exact ⟨fun i => hι.elim i, fun i => hι.elim i, fun i => hι.elim i⟩

/-- **Local joins.** -/
theorem exists_local_joins {ι : Type*} [Finite ι] (f : C(M.carrier, N.carrier)) {K : Set N.carrier}
    (hK : IsClosed K) (hKT : ∀ x y, carrier T x = carrier T y → x ∈ K → y ∈ K)
    (hKN : IsCoveredBy (EuclideanSpace ℝ (Fin 2)) (𝓡∂ 4) K)
    (hKM : IsCoveredBy (EuclideanSpace ℝ (Fin 2)) (𝓡∂ 4) (f ⁻¹' K)) {w : ι → N.carrier}
    (hw : ∀ i, IsStandardAt f (w i)) {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hrw : ∀ i, ∀ x ∈ coordsBall T (w i) (r i), carrier T (w i) ⊆ carrier T x)
    {V : ι → Set M.carrier} (hV : ∀ i, IsOpen (V i)) (hVc : ∀ i, IsPreconnected (V i))
    (hVr : ∀ i, MapsTo f (V i) (coordsBall T (w i) (r i))) (hVw : ∀ i, f ⁻¹' {w i} ⊆ V i)
    {Ω : ι → Set N.carrier} (hΩ : ∀ i, IsOpen (Ω i)) (hΩc : ∀ i, IsPreconnected (Ω i))
    (hΩr : ∀ i, Ω i ⊆ coordsBall T (w i) (r i)) {a b : ι → M.carrier}
    (ha : ∀ i, a i ∈ V i ∩ f ⁻¹' Ω i) (hb : ∀ i, b i ∈ V i ∩ f ⁻¹' Ω i) :
    ∃ (g : C(M.carrier, N.carrier)) (F : f.Homotopy g),
      (∀ t x, F (t, x) = f x ∨ ∃ i, x ∈ V i ∧ F (t, x) ∈ coordsBall T (w i) (r i)) ∧
      (∀ x, f x ∈ K ∨ g x ∈ K → g =ᶠ[𝓝 x] f) ∧
      ∀ i, ∃ X, IsPreconnected X ∧ a i ∈ X ∧ b i ∈ X ∧ MapsTo g X (Ω i) := by
  have hM : ∀ x : M.carrier, (𝓡∂ 4).IsInteriorPoint x := fun x =>
    BoundarylessManifold.isInteriorPoint
  have hN : ∀ x : N.carrier, (𝓡∂ 4).IsInteriorPoint x := fun x =>
    BoundarylessManifold.isInteriorPoint
  have : LocallyPathConnectedSpace N.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) N.carrier
  have : LocallyPathConnectedSpace M.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) M.carrier
  have hW : ∀ i, IsOpen (V i ∩ f ⁻¹' Ω i) := fun i => (hV i).inter ((hΩ i).preimage f.continuous)
  -- small connected sets about the ends
  let c : ι ⊕ ι → M.carrier := Sum.elim a b
  let A : ι ⊕ ι → Set M.carrier := fun k =>
    connectedComponentIn (V (k.elim id id) ∩ f ⁻¹' Ω (k.elim id id)) (c k)
  have hc : ∀ k, c k ∈ V (k.elim id id) ∩ f ⁻¹' Ω (k.elim id id) := by
    rintro (i | i)
    exacts [ha i, hb i]
  have hAW : ∀ k, A k ⊆ V (k.elim id id) ∩ f ⁻¹' Ω (k.elim id id) := fun k =>
    connectedComponentIn_subset _ _
  have hA : ∀ k, IsOpen (A k) := fun k => (hW _).connectedComponentIn
  have hcA : ∀ k, c k ∈ A k := fun k => mem_connectedComponentIn (hc k)
  -- other ends, off the part over `K`
  obtain ⟨x, hx, hxA⟩ := exists_injective_forall_mem (U := fun k => A k \ f ⁻¹' K) fun k F hF => by
    rw [sdiff_sdiff]
    exact (hKM.union (.of_countable hF.countable)).nonempty_sdiff (by simp) (hA k)
      (fun x _ => hM x) ⟨c k, hcA k⟩
  -- thin sets that lead there
  have hY := fun k => exists_isPreconnected_thin (I := 𝓡∂ 4) (by simp) (hA k)
    isPreconnected_connectedComponentIn (fun x _ => hM x) (isThin_singleton (c k)) (S := {c k, x k})
    (by simp) (by
      rintro y (rfl | rfl)
      exacts [hcA k, (hxA k).1])
  choose Y hY hYc hYt hcY hYA hYe using hY
  -- the paths
  have hα : ∀ i, ∃ α : Path (f (x (.inl i))) (f (x (.inr i))), ∀ t, α t ∈ Ω i \ K := fun i => by
    have h1 : f (x (.inl i)) ∈ Ω i \ K := ⟨(hAW _ (hxA (.inl i)).1).2, (hxA (.inl i)).2⟩
    have h2 : f (x (.inr i)) ∈ Ω i \ K := ⟨(hAW _ (hxA (.inr i)).1).2, (hxA (.inr i)).2⟩
    have h3 := hKN.isPreconnected_sdiff (by simp) (hΩ i) (hΩc i) fun x _ => hN x
    obtain ⟨α, hα⟩ := (((hΩ i).sdiff hK).isConnected_iff_isPathConnected.1 ⟨⟨_, h1⟩, h3⟩).joinedIn
      _ h1 _ h2
    exact ⟨α, hα⟩
  choose α hα using hα
  choose γ h hγ h0 h1 hp hq hh using fun i => exists_path_of_isStandardAt (hw i) hK hKT (hr i)
    (hrw i) (hV i) (hKM.isPreconnected_sdiff (by simp) (hV i) (hVc i) fun x _ => hM x) (hVr i)
    (hVw i) ⟨(hAW _ (hxA (.inl i)).1).1, (hxA (.inl i)).2⟩
    ⟨(hAW _ (hxA (.inr i)).1).1, (hxA (.inr i)).2⟩ (α i) fun t => ⟨hΩr i (hα i t).1, (hα i t).2⟩
  let Q : Set (M.carrier × N.carrier) :=
    ⋂ k, (Y k)ᶜ ×ˢ univ ∪ univ ×ˢ Ω (k.elim id id)
  have hQ : IsOpen Q := isOpen_iInter_of_finite fun k =>
    ((hY k).isClosed.isOpen_compl.prod isOpen_univ).union (isOpen_univ.prod (hΩ _))
  obtain ⟨g, F, hF, hgK, hFQ, hX⟩ := exists_joins f hK hV (fun i => isOpen_coordsBall) hVr
    (p := fun i => x (.inl i)) (q := fun i => x (.inr i)) (by
      rwa [show Sum.elim (fun i => x (.inl i)) (fun i => x (.inr i)) = x from
        Sum.elim_comp_inl_inr x]) γ hγ h h0 hp hq hh (Ω := Ω) (fun i s => h1 i s ▸ (hα i s).1)
    (Z := ⋃ k, Y k) (.iUnion hYt) (isClosed_iUnion_of_finite fun k => (hY k).isClosed) hQ
    fun y _ => mem_iInter.2 fun k => by
      by_cases hyk : y ∈ Y k
      exacts [.inr ⟨trivial, (hAW k (hYA k hyk)).2⟩, .inl ⟨hyk, trivial⟩]
  have hYΩ : ∀ k, MapsTo g (Y k) (Ω (k.elim id id)) := fun k y hy => by
    have h2 := hFQ 1 y (mem_iUnion.2 ⟨k, hy⟩)
    rw [F.apply_one] at h2
    exact ((mem_iInter.1 h2 k).resolve_left fun h3 => h3.1 hy).2
  refine ⟨g, F, hF, hgK, fun i => ?_⟩
  obtain ⟨X, hXc, hpX, hqX, hXΩ⟩ := hX i
  refine ⟨Y (.inl i) ∪ X ∪ Y (.inr i), ((hYc (.inl i)).union (x (.inl i)) (hcY _ (.inr rfl)) hpX
    hXc).union (x (.inr i)) (.inr hqX) (hcY _ (.inr rfl)) (hYc _), .inl (.inl (hcY (.inl i)
      (.inl rfl))), .inr (hcY (.inr i) (.inl rfl)), ?_⟩
  rintro y ((hy | hy) | hy)
  exacts [hYΩ _ hy, hXΩ hy, hYΩ _ hy]

end HandleCalculus.Gompf
