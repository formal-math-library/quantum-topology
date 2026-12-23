/-
The pieces of a surface cut along disjoint curves are surfaces, planar when their genus is zero.
-/
import Canon.Lemmas.FurtherTheory.CutPieces.Minimal
import Canon.Lemmas.FurtherNotions.CutComplex.Capping

/-!
# The genus of the pieces of a cut surface

Disjoint simple closed curves in the interior of a compact surface cut it into surfaces, each with
a genus, with boundary circles and with ends at the curves.  Such a piece embeds in the sphere
exactly when its genus is zero.

## Main results

* `FurtherNotions.CutComplex.exists_isEmbedding_sphere_iff_eq_zero`: planar means genus zero, for
  surfaces with boundary and punctures.
* `FurtherNotions.CutComplex.exists_isOfType_connectedComponentIn`: the pieces are surfaces.
-/

open Set Metric Topology Function Surface FurtherTheory

noncomputable section

namespace FurtherNotions.CutComplex

/-- **Planar means genus zero.**  A surface of type `(h, b, m)` embeds in the sphere exactly when
its genus `h` is zero. -/
theorem exists_isEmbedding_sphere_iff_eq_zero {V : Type*} [TopologicalSpace V] {h b m : ℕ}
    (hV : IsOfType V h b m) :
    (∃ f : V → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f) ↔ h = 0 := by
  refine ⟨fun ⟨f, hf⟩ => ?_, fun h0 => by subst h0; exact hV.exists_isEmbedding_sphere⟩
  exact (CutPieces.exists_isEmbedding_sphere_iff hV.setOf_isPlanarAt).1
    ⟨_, hf.comp IsEmbedding.subtypeVal⟩

/-- A surface without boundary from which open discs with disjoint closures are removed has a
boundary circle for each disc. -/
theorem isOfType_compl_iUnion_ball {V : Type*} [TopologicalSpace V] {h m : ℕ}
    (hV : IsOfType V h 0 m) {ι : Type*} [Finite ι] {D : ι → EuclideanSpace ℝ (Fin 2) → V}
    (hD : ∀ i, IsOpenEmbedding (D i))
    (hd : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)) :
    IsOfType ↥(⋃ i, D i '' ball 0 1)ᶜ h (Nat.card ι) m := by
  obtain ⟨D₀, P, -, -, -, hP, ⟨e⟩⟩ := hV
  have hr : ((⋃ j, D₀ j '' ball 0 1) ∪ (P : Set (standard h)))ᶜ = (P : Set (standard h))ᶜ := by simp
  let j : V → standard h := fun x => e x
  have hjr : range j = (P : Set (standard h))ᶜ := by
    rw [← hr]
    exact (e.surjective.range_comp _).trans Subtype.range_coe
  have hj : IsOpenEmbedding j := by
    refine ⟨IsEmbedding.subtypeVal.comp e.isEmbedding, ?_⟩
    rw [hjr]
    exact P.finite_toSet.isClosed.isOpen_compl
  let f := (Finite.equivFin ι).symm
  refine ⟨fun i => j ∘ D (f i), P, fun i => hj.comp (hD _), fun i k hik => ?_, fun i => ?_, hP,
    ⟨?_⟩⟩
  · have := (disjoint_image_iff hj.injective).2 (hd (f.injective.ne hik))
    rwa [← image_comp, ← image_comp] at this
  · rw [disjoint_left]
    rintro _ ⟨v, -, rfl⟩ hv
    exact (hjr ▸ mem_range_self (D (f i) v) : j (D (f i) v) ∈ (P : Set (standard h))ᶜ) hv
  · refine (hj.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr ?_)
    rw [image_compl_eq_range_sdiff_image hj.injective, hjr, image_iUnion, sdiff_eq, ← compl_union,
      union_comm, ← f.surjective.iUnion_comp]
    simp only [image_comp]

/-- **The pieces are surfaces.**  A piece of a compact surface cut along disjoint simple closed
curves in the interior has some genus, some boundary circles and some ends. -/
theorem exists_isOfType_connectedComponentIn {S : Type*} [TopologicalSpace S] {g n : ℕ}
    (hS : IsOfType S g n 0) {ι : Type*} [Finite ι] {c : ι → Set S}
    (hc : ∀ i, IsSimpleClosedCurve (c i)) (hci : ∀ i, ∀ x ∈ c i, IsPlanarAt x)
    (hd : Pairwise (Disjoint on c)) {x : S} (hx : x ∈ (⋃ i, c i)ᶜ) :
    ∃ h b m, IsOfType ↥(connectedComponentIn (⋃ i, c i)ᶜ x) h b m := by
  obtain ⟨D, P, hD, hDd, -, hP, ⟨e⟩⟩ := hS
  obtain rfl := Finset.card_eq_zero.1 hP
  have hM : ∀ y : standard g, IsPlanarAt y := StandardModel.exists_chart g
  let j : S → standard g := fun x => e x
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hr : range j = (⋃ i, D i '' ball 0 1)ᶜ := by
    refine (e.surjective.range_comp _).trans ?_
    rw [Subtype.range_coe, Finset.coe_empty, union_empty]
  have hjD : ∀ i k, Disjoint (D i '' closedBall 0 1) (j '' c k) := fun i k =>
    disjoint_right.2 (by
      rintro _ ⟨x, hx, rfl⟩
      exact fun h => (isPlanarAt_compl_discs_iff D _ hM (fun i => (hD i).continuous)
        (Finset.finite_toSet _) (e x)).1 ((isPlanarAt_homeomorph_iff e).2 (hci k x hx))
          (.inl (mem_iUnion.2 ⟨i, h⟩)))
  -- the pieces of the closed surface
  have hG : IsOfType (standard g) g 0 0 := isOfType_of_homeomorph_standard (.refl _)
  obtain ⟨b, hb, hbd, hbc⟩ := CutPieces.exists_annuli hG (fun i => (hc i).image hj)
    fun i k hik => (disjoint_image_iff hj.injective).2 (hd hik)
  obtain ⟨J, _, K, h, m, hK, hKd, hKu, hKt, -⟩ := CutPieces.exists_pieces hG hb hbd
  simp only [hbc] at hKu
  have hKj : ∀ y, j y ∈ ⋃ k, K k ↔ y ∈ (⋃ i, c i)ᶜ := fun y => by
    rw [hKu, ← image_iUnion, mem_compl_iff, hj.injective.mem_set_image, mem_compl_iff]
  obtain ⟨k, hk⟩ := mem_iUnion.1 ((hKj x).2 hx)
  -- the discs in the piece
  let I := {i : Fin n // D i '' closedBall 0 1 ⊆ K k}
  have hI : ∀ i v, v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → D i v ∈ K k →
      D i '' closedBall 0 1 ⊆ K k := fun i v hv hvk => by
    obtain ⟨k', hk'⟩ := CutPieces.exists_subset_of_isPreconnected hK hKd
      (A := D i '' closedBall 0 1) (((convex_closedBall _ _).isConnected ⟨0, by simp⟩).image _
        (hD i).continuous.continuousOn) (by
          rw [hKu]
          exact fun y hy hyc => by
            obtain ⟨l, hl⟩ := mem_iUnion.1 hyc
            exact disjoint_left.1 (hjD i l) hy hl)
    obtain rfl : k' = k := by_contra fun hne =>
      disjoint_left.1 (hKd hne) (hk' (mem_image_of_mem _ hv)) hvk
    exact hk'
  choose D' hD' hr' he using fun i : I => exists_plane_eqOn_closedBall (hD i) (hK k) i.2
  let δ : I → EuclideanSpace ℝ (Fin 2) → K k := fun i v => ⟨D' i v, hr' i (mem_range_self v)⟩
  have hT := isOfType_compl_iUnion_ball (hKt k) (D := δ)
    (fun i => .of_comp _ (hK k).isOpenEmbedding_subtypeVal (hD' i)) fun i l hil => by
      refine disjoint_left.2 ?_
      rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hvw⟩
      exact disjoint_left.1 (hDd (Subtype.val_injective.ne hil)) ⟨v, hv, (he i hv).symm⟩
        ⟨w, hw, (he l hw).symm.trans (congrArg Subtype.val hvw)⟩
  have hval : Subtype.val '' (⋃ i, δ i '' ball 0 1)ᶜ = j '' (j ⁻¹' K k) := by
    rw [image_preimage_eq_inter_range, hr]
    ext y
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.2, fun hy' => hy ?_⟩
      obtain ⟨i, v, hv, hvy⟩ := mem_iUnion.1 hy'
      have hi := hI i v (ball_subset_closedBall hv) (hvy ▸ y.2)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, v, hv,
        Subtype.ext ((he ⟨i, hi⟩ (ball_subset_closedBall hv)).trans hvy)⟩
    · rintro ⟨hy, hy'⟩
      refine ⟨⟨y, hy⟩, fun h => hy' ?_, rfl⟩
      obtain ⟨i, v, hv, hvy⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨i, v, hv,
        (he i (ball_subset_closedBall hv)).symm.trans (congrArg Subtype.val hvy)⟩
  have hT' := hT.of_homeomorph ((IsEmbedding.subtypeVal.homeomorphImage _).trans
    ((Homeomorph.setCongr hval).trans (hj.homeomorphImage _).symm))
  have hcomp : connectedComponentIn (⋃ i, c i)ᶜ x = j ⁻¹' K k := by
    refine subset_antisymm (fun y hy => ?_) ?_
    · rw [mem_preimage, ← CutPieces.connectedComponentIn_iUnion hK hKd (j := k) ?_ hk]
      · refine (isPreconnected_connectedComponentIn.image j
          hj.continuous.continuousOn).subset_connectedComponentIn
            (mem_image_of_mem _ (mem_connectedComponentIn hx)) ?_ (mem_image_of_mem _ hy)
        rintro _ ⟨z, hz, rfl⟩
        exact (hKj z).2 (connectedComponentIn_subset _ _ hz)
      · have := (hKt k).connectedSpace
        exact isPreconnected_iff_preconnectedSpace.2 inferInstance
    · have := hT'.connectedSpace
      exact (isPreconnected_iff_preconnectedSpace.2 inferInstance).subset_connectedComponentIn hk
        fun y hy => (hKj y).1 (mem_iUnion.2 ⟨k, hy⟩)
  exact ⟨_, _, _, hcomp ▸ hT'⟩

end FurtherNotions.CutComplex

end
