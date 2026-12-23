/-
Colourings pass through elementary moves.
-/
import Canon.Lemmas.LinkHomotopy.Colouring.Basic
import Canon.Lemmas.LinkHomotopy.Colouring.Naturality

/-!
# Colourings pass through elementary moves

A move changes one component along the rim of a tile that misses the other components.  A
colouring before the move gives one after it, with the same values away from the tile.

## Main results

* `LinkHomotopy.Colouring.exists_move`: the new colouring.
-/

open Set Filter Metric
open scoped Topology

namespace LinkHomotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type*} [Group G] {ι : Type*} [Finite ι] [DecidableEq ι]
variable {A : ι → Subgroup G}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq ι] [Finite ι] in
/-- Mapping the choices of a transport twice is mapping them by the composite. -/
theorem Sweep.Frame.map_map {H H' H'' : Type*} (F : Sweep.Frame E H) (φ : H → H') (φ' : H' → H'')
    (χ : H → H'') (h : ∀ g, φ' (φ g) = χ g) : (F.map φ).map φ' = F.map χ := by
  simp only [Sweep.Frame.map, h, Function.comp_def]

/-- The hypotheses of a move of the component `i` from `X` to `X'` along the rim of a tile. -/
structure IsMove (S : Sweep E) (i : ι) (X X' : ι → Set E) : Prop where
  isClosed : ∀ j, IsClosed (X j)
  isClosed' : IsClosed (X' i)
  eq_of_ne : ∀ j, j ≠ i → X' j = X j
  disjoint_tile : ∀ j, j ≠ i → Disjoint (X j) S.tile
  sdiff_subset : X i \ X' i ⊆ S.rim
  rim_subset : S.rim ⊆ X i ∪ X' i
  isPreconnected : IsPreconnected (S.rim \ X' i)

namespace IsMove

variable {S : Sweep E} {i : ι} {X X' : ι → Set E} (M : IsMove S i X X')
include M

omit [DecidableEq ι] [Finite ι] in
/-- Outside a set containing the moving component nothing changes. -/
theorem otherComponents_eq {T : Finset ι} (hi : i ∈ T) :
    otherComponents X' T = otherComponents X T := by
  ext x
  simp only [mem_otherComponents]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  rw [M.eq_of_ne j fun e => hj (e ▸ hi)]

omit [Finite ι] in
/-- The other components stay. -/
theorem otherComponents_insert_subset (T : Finset ι) :
    otherComponents X (insert i T) ⊆ otherComponents X' T :=
  (M.otherComponents_eq (Finset.mem_insert_self i T)).symm.subset.trans
    (otherComponents_anti (Finset.subset_insert i T))

/-- The data of the transport for a set without the moving component. -/
theorem data [∀ j, (A j).Normal] (hA : ∀ j, ∀ a ∈ A j, ∀ b ∈ A j, Commute a b)
    (C : Colouring A X) {T : Finset ι} (hi : i ∉ T) :
    S.Data (project (A := A) (Finset.subset_insert i T)) (otherComponents X T)
      (otherComponents X' T) (otherComponents X (insert i T)) (C.val T)
      (C.val (insert i T)) where
  isClosed₀ := isClosed_otherComponents M.isClosed T
  isClosed₁ := isClosed_otherComponents (fun j => by
    by_cases h : j = i
    · exact h ▸ M.isClosed'
    · exact (M.eq_of_ne j h).symm ▸ M.isClosed j) T
  subset₀ := otherComponents_anti (Finset.subset_insert i T)
  subset₁ := M.otherComponents_insert_subset T
  disjoint_tile := Set.disjoint_left.2 fun x hx => by
    obtain ⟨j, hj, hx⟩ := mem_otherComponents.1 hx
    exact Set.disjoint_left.1 (M.disjoint_tile j fun e => hj (by simp [e])) hx
  sdiff_subset := by
    rintro x ⟨hx, hx'⟩
    obtain ⟨j, hj, hx⟩ := mem_otherComponents.1 hx
    by_cases h : j = i
    · subst h
      exact M.sdiff_subset ⟨hx, fun h' => hx' (mem_otherComponents.2 ⟨j, hj, h'⟩)⟩
    · exact absurd (mem_otherComponents.2 ⟨j, hj, (M.eq_of_ne j h).symm ▸ hx⟩) hx'
  rim_subset := fun x hx => by
    rcases M.rim_subset hx with h | h
    · exact Or.inl (mem_otherComponents.2 ⟨i, hi, h⟩)
    · exact Or.inr (mem_otherComponents.2 ⟨i, hi, h⟩)
  isPreconnected := by
    convert M.isPreconnected using 1
    refine Set.ext fun x => and_congr_right fun hx => not_congr ?_
    rw [mem_otherComponents]
    refine ⟨fun ⟨j, hj, hxj⟩ => ?_, fun h => ⟨i, hi, h⟩⟩
    by_cases h : j = i
    · exact h ▸ hxj
    · exact absurd (S.rim_subset_tile hx)
        (Set.disjoint_left.1 (M.disjoint_tile j h) (M.eq_of_ne j h ▸ hxj))
  commKernel := project_commKernel (hA i) T
  surjective := project_surjective _
  flat := C.flat T
  flatQuot := C.flat _
  compat := C.compat _ _ _

/-- The choices of a transport made once for the smallest quotient serve for all of them. -/
theorem exists_frame [∀ j, (A j).Normal] (hA : ∀ j, ∀ a ∈ A j, ∀ b ∈ A j, Commute a b)
    (C : Colouring A X) :
    ∃ F : Sweep.Frame E (G ⧸ subgroupSpan A (∅ : Finset ι)), ∀ (T : Finset ι), i ∉ T →
      S.IsFrame (project (A := A) (Finset.subset_insert i T)) (otherComponents X T)
        (otherComponents X' T) (C.val T) (C.val (insert i T))
        (F.map (project (A := A) (Finset.empty_subset T))) := by
  classical
  have D := M.data hA C (T := ∅) (Finset.notMem_empty i)
  obtain ⟨a, ha, hmer⟩ := D.exists_meridian
  obtain ⟨d, hd⟩ := S.exists_height_neg
  have hbase : ∀ x ∈ otherComponents X (∅ : Finset ι) \ otherComponents X' (∅ : Finset ι),
      ∃ b, ∃ r > 0, ball x r ⊆ (otherComponents X' (∅ : Finset ι))ᶜ ∧ b ∈ ball x r ∧
        S.height b < 0 := by
    intro x hx
    obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 D.isClosed₁.isOpen_compl x hx.2
    obtain ⟨u, hu, -, -, -, -, -, -, hhu, -⟩ := Sweep.exists_probe (D.sdiff_subset hx) hr
    exact ⟨u, r, hr, hB, hu, hhu⟩
  choose! b hb using hbase
  have hsurj := project_surjective (A := A) (Finset.subset_insert i (∅ : Finset ι))
  refine ⟨⟨a, b, fun x => Function.surjInv hsurj (C.val (insert i ∅) x (b x))⟩, fun T hi => ?_⟩
  have DT := M.data hA C hi
  have hsub : (∅ : Finset ι) ⊆ T := Finset.empty_subset T
  have hins : insert i (∅ : Finset ι) ⊆ insert i T := Finset.insert_subset_insert i hsub
  have hrim : S.rim \ otherComponents X' T ⊆ S.rim \ otherComponents X' (∅ : Finset ι) := by
    refine fun x hx => ⟨hx.1, fun h => hx.2 ?_⟩
    obtain ⟨j, -, hxj⟩ := mem_otherComponents.1 h
    by_cases hji : j = i
    · exact mem_otherComponents.2 ⟨i, hi, hji ▸ hxj⟩
    · exact absurd (S.rim_subset_tile hx.1)
        (Set.disjoint_left.1 (M.disjoint_tile j hji) (M.eq_of_ne j hji ▸ hxj))
  have hold : otherComponents X T \ otherComponents X' T ⊆
      otherComponents X (∅ : Finset ι) \ otherComponents X' (∅ : Finset ι) := fun x hx =>
    ⟨otherComponents_anti hsub hx.1, (hrim ⟨DT.sdiff_subset hx, hx.2⟩).2⟩
  refine ⟨?_, fun p hp => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [MonoidHom.mem_ker]
    change project _ (project _ a) = 1
    rw [project_project, ← project_project (Finset.subset_insert i ∅) hins,
      MonoidHom.mem_ker.1 ha, map_one]
  · refine D.isMeridianAt_map (ψ := project hins) DT.commKernel (fun g => ?_) (C.compat _ _ hsub)
      (C.compat _ _ hins) (hrim hp) ha (hmer p (hrim hp))
    rw [project_project, project_project]
  · obtain ⟨r, hr, hB, hbx, hbn⟩ := hb x (hold hx)
    exact ⟨r, hr, hB.trans (compl_subset_compl.2 (otherComponents_anti hsub)), hbx, hbn⟩
  · obtain ⟨r, hr, hB, hbx, -⟩ := hb x (hold hx)
    change project _ (project _ (Function.surjInv hsurj _)) = _
    rw [project_project, ← project_project (Finset.subset_insert i ∅) hins,
      Function.surjInv_eq hsurj]
    refine C.compat _ _ hins _ _ ?_
    exact ((convex_ball x r).segment_subset (mem_ball_self hr) hbx).trans
      (hB.trans (compl_subset_compl.2 (M.otherComponents_insert_subset ∅)))

end IsMove

/-- **Colourings pass through moves.**  A colouring of the components before a move gives one of
those after it, which has the same values on segments that miss the components and the tile. -/
theorem Colouring.exists_move [∀ j, (A j).Normal]
    (hA : ∀ j, ∀ a ∈ A j, ∀ b ∈ A j, Commute a b) {S : Sweep E} {i : ι} {X X' : ι → Set E}
    (C : Colouring A X) (M : IsMove S i X X') :
    ∃ C' : Colouring A X', ∀ T x y, segment ℝ x y ⊆ (otherComponents X T)ᶜ →
      segment ℝ x y ⊆ S.tileᶜ → C'.val T x y = C.val T x y := by
  classical
  obtain ⟨F, hF⟩ := M.exists_frame hA C
  let val : ∀ T : Finset ι, E → E → G ⧸ subgroupSpan A T := fun T =>
    if i ∈ T then C.val T
    else S.transport (project (A := A) (Finset.subset_insert i T)) (otherComponents X T) (C.val T)
      (C.val (insert i T)) (F.map (project (A := A) (Finset.empty_subset T)))
  refine ⟨⟨val, fun T => ?_, fun T T' h x y hxy => ?_⟩, fun T x y h₀ ht => ?_⟩
  · by_cases hi : i ∈ T
    · rw [M.otherComponents_eq hi]
      simpa only [val, if_pos hi] using C.flat T
    · simpa only [val, if_neg hi] using (M.data hA C hi).isFlatOn_transport (hF T hi)
  · by_cases hi : i ∈ T
    · rw [M.otherComponents_eq hi] at hxy
      simpa only [val, if_pos hi, if_pos (h hi)] using C.compat T T' h x y hxy
    have D := M.data hA C hi
    by_cases hi' : i ∈ T'
    · have hins : insert i T ⊆ T' := Finset.insert_subset hi' h
      simp only [val, if_neg hi, if_pos hi']
      rw [← project_project (Finset.subset_insert i T) hins, D.map_transport (hF T hi) hxy]
      exact C.compat _ _ hins x y (hxy.trans (compl_subset_compl.2 D.subset₁))
    · have D' := M.data hA C hi'
      have hins : insert i T ⊆ insert i T' := Finset.insert_subset_insert i h
      simp only [val, if_neg hi, if_neg hi']
      have hX' : otherComponents X T \ otherComponents X' T ⊆ otherComponents X T' := by
        rintro z ⟨hz, hz'⟩
        obtain ⟨j, hj, hzj⟩ := mem_otherComponents.1 hz
        by_cases hji : j = i
        · exact mem_otherComponents.2 ⟨i, hi', hji ▸ hzj⟩
        · exact absurd (mem_otherComponents.2 ⟨j, hj, (M.eq_of_ne j hji).symm ▸ hzj⟩) hz'
      rw [D.map_transport_eq (hF T hi) (ψ := project hins) D'.commKernel (fun g => by
        rw [project_project, project_project]) (otherComponents_anti h) hX' (C.compat _ _ h)
        (C.compat _ _ hins) hxy]
      rw [Sweep.Frame.map_map _ _ _ (project (A := A) (Finset.empty_subset T'))
        fun g => project_project _ _ g]
  · by_cases hi : i ∈ T
    · simp only [val, if_pos hi]
    · simpa only [val, if_neg hi] using (M.data hA C hi).transport_eq_of_disjoint h₀ ht

end LinkHomotopy
