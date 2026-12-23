/-
Null Y-claspers after surgery on some of them.
-/
import Canon.Lemmas.FurtherTheory.NullMove.HomologySphere
import Canon.Lemmas.FurtherTheory.NullMove.OffKnot
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.FurtherNotions.NullClaspers.Surgery
import Canon.Lemmas.StatementNotions.NullType.TwistedNull

/-!
# Null Y-claspers after surgery on some of them

Let `S i` be disjoint null Y-claspers for a knot in an integral homology sphere.  Surgery on some of
them carries the others to disjoint null Y-claspers for the new knot, and surgery on these has the
same results as the simultaneous surgery.

## Main results

* `FurtherNotions.NullClaspers.exists_baseChange`: the statement.
-/

open Set Clasper
open FurtherTheory.NullMove
open SkeinStructure.NullType (isFramedTubes_sigma)
open StatementNotions.NullType (exists_link_of_isFramedSurgery isNullSurgeryResult_empty)
open scoped Manifold ContDiff

namespace FurtherNotions.NullClaspers

/-- A union of types over a set of indices is the one over its image under an embedding. -/
theorem exists_equiv_sigma_map {α α' : Type*} {β : α' → Type*} (a : α ↪ α') (I : Finset α) :
    ∃ e : (Σ i : I, β (a i)) ≃ Σ j : ↥(I.map a), β j,
      ∀ x, e x = ⟨⟨a x.1, Finset.mem_map_of_mem a x.1.2⟩, x.2⟩ := by
  refine ⟨Equiv.ofBijective (fun x => ⟨⟨a x.1, Finset.mem_map_of_mem a x.1.2⟩, x.2⟩) ⟨?_, ?_⟩,
    fun x => rfl⟩
  · rintro ⟨⟨i, hi⟩, x⟩ ⟨⟨i', hi'⟩, x'⟩ h
    obtain rfl : i = i' := a.injective (congrArg (fun x => (x.1 : α')) h)
    have h : (⟨a i, x⟩ : Σ i, β i) = ⟨a i, x'⟩ :=
      congrArg (fun x : Σ j : ↥(I.map a), β j => (⟨x.1, x.2⟩ : Σ i, β i)) h
    cases h
    rfl
  · rintro ⟨⟨j, hj⟩, y⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    exact ⟨⟨⟨i, hi⟩, y⟩, rfl⟩

section Reindex

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) M'}
  {K : Knot.Link (𝓡 3) M 1} {K' : Knot.Link (𝓡 3) M' 1} {m n : ℕ}

/-- Simultaneous surgery on some claspers of a family is one of the family of these. -/
theorem isNullSurgeryResult_comp {G : Fin m → GraphClasper o K.carrier} (a : Fin n ↪ Fin m)
    {I : Finset (Fin n)} (h : IsNullSurgeryResult K G (I.map a) o' K') :
    IsNullSurgeryResult K (fun i => G (a i)) I o' K' := by
  obtain ⟨U, κ, f, ν, K₁, hκ, hU, hF, hK₁, hi⟩ := h
  obtain ⟨e, he⟩ := exists_equiv_sigma_map (β := fun i => Fin (G i).numEdges × Bool) a I
  refine ⟨fun i => U (a i), fun i => κ (a i), f, fun x => ν (e x), K₁,
    fun i hi => hκ _ (Finset.mem_map_of_mem a hi), fun i hi j hj hij =>
      hU (Finset.mem_map_of_mem a hi) (Finset.mem_map_of_mem a hj) (a.injective.ne hij), ?_, hK₁,
    hi⟩
  convert hF.reindex e using 1
  exact funext fun x => by rw [he]

end Reindex

variable {Y : BordismB.ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) Y.carrier 1} {m n : ℕ}

/-- Simultaneous surgery on some claspers of a family has the results of the one of the family of
these. -/
theorem isNullSurgeryResult_comp_iff {G : Fin m → GraphClasper Y.orientation K.carrier}
    (hd : Pairwise fun i j => Disjoint (G i).carrier (G j).carrier)
    (hG : ∀ i, (G i).numDiskLeaves = 0) (a : Fin n ↪ Fin m) {I : Finset (Fin n)}
    {P : BordismB.ClosedOrientedManifold 3} {K' : Knot.Link (𝓡 3) P.carrier 1} :
    IsNullSurgeryResult K (fun i => G (a i)) I P.orientation K' ↔
      IsNullSurgeryResult K G (I.map a) P.orientation K' := by
  obtain ⟨N, K₁, h₁⟩ := exists_isNullSurgeryResult Y G (I.map a) (fun i _ j _ hij => hd hij)
    fun i _ => disjoint_carrier (hG i)
  exact (isNullSurgeryResult_iff (isNullSurgeryResult_comp a h₁)).trans
    (isNullSurgeryResult_iff h₁).symm

/-- **Surgery on one null Y-clasper** of a family. -/
theorem exists_baseChange_one [PathConnectedSpace Y.carrier]
    {S : Fin (n + 1) → GraphClasper Y.orientation K.carrier}
    (hS : ∀ i, (S i).IsYGraph ∧ (S i).IsNullClasper K)
    (hd : Pairwise fun i j => Disjoint (S i).carrier (S j).carrier) :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (K₁ : Knot.Link (𝓡 3) N.carrier 1)
      (C : Fin n → GraphClasper N.orientation K₁.carrier),
      (∀ i, (C i).IsYGraph ∧ (C i).IsNullClasper K₁) ∧
        (Pairwise fun i j => Disjoint (C i).carrier (C j).carrier) ∧
        ∀ (I : Finset (Fin n)) (P : BordismB.ClosedOrientedManifold 3)
          (K₂ : Knot.Link (𝓡 3) P.carrier 1), IsNullSurgeryResult K₁ C I P.orientation K₂ ↔
            IsNullSurgeryResult K S (insert 0 (I.map (Fin.succEmb n))) P.orientation K₂ := by
  obtain ⟨U₀, κ₀, hκ₀, hU₀, hKU₀⟩ := exists_systems (G := S) (I := Finset.univ)
    (fun i _ j _ hij => hd hij) fun i _ => disjoint_carrier (hS i).1.2.2.1
  let U : Fin (n + 1) → Set Y.carrier := fun i => U₀ ⟨i, Finset.mem_univ i⟩
  let κ : (i : Fin (n + 1)) → Fin (S i).numEdges × Bool → ℝ × ℂ → Y.carrier := fun i =>
    κ₀ ⟨i, Finset.mem_univ i⟩
  have hκ : ∀ i, (S i).IsSurgeryTube (U i) (κ i) := fun i => hκ₀ ⟨i, Finset.mem_univ i⟩
  have hU : Pairwise fun i j => Disjoint (U i) (U j) := fun i j hij =>
    hU₀ fun e => hij (Subtype.mk.inj e)
  have hKU : ∀ i t, K 0 t ∉ U i := fun i => hKU₀ _
  -- the surgery on the first clasper
  obtain ⟨N, f₁, ν₁, h₁⟩ : ∃ (N : BordismB.ClosedOrientedManifold 3) (f₁ : Y.carrier → N.carrier)
      (ν₁ : Fin (S 0).numEdges × Bool → ℝ × ℂ → N.carrier),
      IsFramedSurgery Y.orientation (κ 0) N.orientation f₁ ν₁ := by
    obtain ⟨N, f₁, ν₁, h₁⟩ := exists_isFramedSurgery Y (ι := Unit) (fun _ => hκ 0) fun i j hij =>
      absurd (Subsingleton.elim i j) hij
    exact ⟨N, f₁, _, h₁.reindex
      (Equiv.uniqueSigma fun _ : Unit => Fin (S 0).numEdges × Bool).symm⟩
  have hcore : ∀ p, p ∉ U 0 → p ∉ GraphClasper.tubeCores (κ 0) := fun p hp hm => by
    obtain ⟨x, s, hx⟩ := mem_iUnion.1 hm
    exact hp (hx ▸ (hκ 0).apply_mem x s (by simp))
  have hKc := fun t => hcore (K 0 t) (hKU 0 t)
  obtain ⟨K₁, hK₁⟩ := exists_link_of_isFramedSurgery h₁ K fun i t => by
    obtain rfl := Subsingleton.elim i 0
    exact hKc t
  have hUc : ∀ i : Fin n, U i.succ ⊆ (GraphClasper.tubeCores (κ 0))ᶜ := fun i p hp =>
    hcore p fun h0 => disjoint_left.1 (hU (Fin.succ_ne_zero i)) hp h0
  -- the images of the others
  choose C e hC hCc hCl hCd hCn using fun i : Fin n =>
    exists_clasper_image h₁ hKc (hK₁ 0) (hκ i.succ) (hUc i)
  have hKC : ∀ i t, K₁ 0 t ∉ f₁ '' U (Fin.succ i) := by
    rintro i t ⟨p, hp, hpt⟩
    rw [hK₁] at hpt
    exact hKU i.succ t (h₁.2.2.1 (hUc i hp) (hKc t) hpt ▸ hp)
  have hdU : ∀ i j : Fin n, i ≠ j → Disjoint (f₁ '' U i.succ) (f₁ '' U j.succ) := fun i j hij =>
    disjoint_image_image fun p hp q hq hpq => disjoint_left.1 (hU fun h => hij (Fin.succ_inj.1 h))
      hp (h₁.2.2.1 (hUc i hp) (hUc j hq) hpq ▸ hq)
  have hY : ∀ i, (C i).IsYGraph := fun i => by
    refine ⟨(hCn i).trans (hS _).1.1, (hCl i).trans (hS _).1.2.1, (hCd i).trans (hS _).1.2.2.1, ?_⟩
    rw [hCc]
    exact (hS _).1.2.2.2.image _ (h₁.2.1.continuousOn.mono
      ((hκ i.succ).carrier_subset_tube.trans (hUc i)))
  have hpos : ∀ i, 0 < (C i).numNodes := fun i => by rw [(hY i).1]; exact one_pos
  obtain ⟨T⟩ := K.nonempty_tube_of_compactSpace Y.orientation
  have : PathConnectedSpace K.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_complement_of_tube T)
  refine ⟨N, K₁, C, fun i => ⟨hY i, isNullClasper_image (hS 0).1.2.2.2 (hS 0).2 (hκ 0) h₁ (hK₁ 0)
    (hS i.succ).2 (hκ i.succ) (hUc i) ((GraphClasper.isAllowable_iff_of_isConnected
      (hY i).2.2.2).2 ⟨(hY i).2.2.1, hpos i⟩) (hpos i) (hC i)⟩, fun i j hij => ?_, fun I P K₃ => ?_⟩
  · exact (hdU i j hij).mono (hC i).carrier_subset_tube (hC j).carrier_subset_tube
  · -- the surgery on some of the images
    obtain ⟨N₂, f₂, ν₂, h₂⟩ := exists_isFramedSurgery N (ι := I) (fun i => hC i) fun i j hij =>
      hdU i j fun h => hij (Subtype.ext h)
    obtain ⟨K₂, hK₂⟩ := exists_link_of_isFramedSurgery h₂ K₁ fun i t hm => by
      obtain rfl := Subsingleton.elim i 0
      obtain ⟨x, s, hx⟩ := mem_iUnion.1 hm
      exact hKC x.1 t (hx ▸ ⟨_, (hκ (Fin.succ x.1)).apply_mem (e _ x.2) s (by simp), rfl⟩)
    have r₂ : IsNullSurgeryResult K₁ C I N₂.orientation K₂ :=
      isNullSurgeryResult_of_isFramedSurgery (fun i => hC i)
        (fun i j hij => hdU i j fun h => hij (Subtype.ext h)) (fun i => hKC i) h₂ (hK₂ 0)
    -- together they are the surgery on the first clasper and those
    obtain ⟨ν₃, h₂'⟩ : ∃ ν, IsFramedSurgery N.orientation
        (fun x : Σ i : I, Fin (S (Fin.succ i.1)).numEdges × Bool => f₁ ∘ κ (Fin.succ x.1.1) x.2)
        N₂.orientation f₂ ν := by
      have h := h₂.reindex (Equiv.sigmaCongrRight fun i : I => (e i).symm)
      have hκe : (fun x : Σ i : I, Fin (S (Fin.succ i.1)).numEdges × Bool =>
          f₁ ∘ κ (Fin.succ x.1.1) (e x.1 ((e x.1).symm x.2))) =
          fun x => f₁ ∘ κ (Fin.succ x.1.1) x.2 := funext fun x => by rw [Equiv.apply_symm_apply]
      exact ⟨_, hκe ▸ h⟩
    have h₃ := isFramedSurgery_sumElim
      (isFramedTubes_sigma (fun i : I => (hκ (Fin.succ i.1)).isFramedTubes)
        (fun i z t w hw => (hκ (Fin.succ i.1)).apply_mem z t hw) fun i j hij =>
          hU fun h => hij (Subtype.ext (Fin.succ_inj.1 h)))
      (fun x y q q' hq hq' h => disjoint_left.1 (hU (Fin.succ_ne_zero y.1.1))
        ((show κ 0 x q = κ (Fin.succ y.1.1) y.2 q' from h) ▸ (hκ _).apply_mem y.2 q'.1 hq')
        ((hκ 0).apply_mem x q.1 hq)) h₁ h₂'
    obtain ⟨a, ha⟩ := exists_equiv_sigma_map (β := fun i => Fin (S i).numEdges × Bool)
      (Fin.succEmb n) I
    obtain ⟨b, hb₁, hb₂⟩ := exists_equiv_sigma_insert (β := fun i => Fin (S i).numEdges × Bool)
      (I := I.map (Fin.succEmb n)) (j := 0) (by simp [Fin.succ_ne_zero])
    let E := b.trans ((Equiv.sumCongr a.symm (Equiv.refl _)).trans (Equiv.sumComm _ _))
    obtain ⟨ν₄, h₄⟩ : ∃ ν, IsFramedSurgery Y.orientation
        (fun x : Σ i : ↥(insert 0 (I.map (Fin.succEmb n))), Fin (S i).numEdges × Bool => κ x.1 x.2)
        N₂.orientation (f₂ ∘ f₁) ν := by
      have h := h₃.reindex E
      have hE : (fun x => Sum.elim (κ 0) (fun y : Σ i : I, Fin (S (Fin.succ i.1)).numEdges × Bool =>
          κ (Fin.succ y.1.1) y.2) (E x)) =
          fun x : Σ i : ↥(insert 0 (I.map (Fin.succEmb n))), Fin (S i).numEdges × Bool =>
            κ x.1 x.2 := by
        refine funext fun x => ?_
        obtain ⟨y, rfl⟩ := E.symm.surjective x
        rw [E.apply_symm_apply]
        rcases y with y | y
        · exact (congrArg (fun x : Σ i : ↥(insert 0 (I.map (Fin.succEmb n))),
            Fin (S i).numEdges × Bool => κ x.1 x.2) (hb₂ y)).symm
        · refine ((congrArg (fun x : Σ i : ↥(insert 0 (I.map (Fin.succEmb n))),
            Fin (S i).numEdges × Bool => κ x.1 x.2) (hb₁ (a y))).trans ?_).symm
          rw [ha]
          rfl
      exact ⟨_, hE ▸ h⟩
    have r₁ : IsNullSurgeryResult K S (insert 0 (I.map (Fin.succEmb n))) N₂.orientation K₂ :=
      isNullSurgeryResult_of_isFramedSurgery (fun i => hκ i) (fun i j hij => hU fun h =>
        hij (Subtype.ext h)) (fun i => hKU i) h₄ fun t => by
          rw [hK₂, hK₁]
          rfl
    exact (isNullSurgeryResult_iff r₂).trans (isNullSurgeryResult_iff r₁).symm

/-- **Surgery on some null Y-claspers of a family** carries the others to null Y-claspers for the
new knot, and surgery on these has the same results as the simultaneous surgery. -/
theorem exists_baseChange (hY : Manifold3.IsIntegralHomologySphere (𝓡 3) Y.carrier)
    {S : Fin m → GraphClasper Y.orientation K.carrier}
    (hS : ∀ i, (S i).IsYGraph ∧ (S i).IsNullClasper K)
    (hd : Pairwise fun i j => Disjoint (S i).carrier (S j).carrier) {J : Finset (Fin m)}
    {a : Fin n ↪ Fin m} (ha : ∀ i, a i ∉ J) :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (K₁ : Knot.Link (𝓡 3) N.carrier 1)
      (C : Fin n → GraphClasper N.orientation K₁.carrier),
      Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier ∧
        (∀ i, (C i).IsYGraph ∧ (C i).IsNullClasper K₁) ∧
        (Pairwise fun i j => Disjoint (C i).carrier (C j).carrier) ∧
        ∀ (I : Finset (Fin n)) (P : BordismB.ClosedOrientedManifold 3)
          (K₂ : Knot.Link (𝓡 3) P.carrier 1), IsNullSurgeryResult K₁ C I P.orientation K₂ ↔
            IsNullSurgeryResult K S (J ∪ I.map a) P.orientation K₂ := by
  induction J using Finset.induction_on generalizing n with
  | empty =>
    refine ⟨Y, K, fun i => S (a i), hY, fun i => hS _, fun i j hij => hd (a.injective.ne hij),
      fun I P K₂ => ?_⟩
    rw [Finset.empty_union]
    exact isNullSurgeryResult_comp_iff hd (fun i => (hS i).1.2.2.1) a
  | insert j J hj ih =>
    have hja : j ∉ Set.range a := fun ⟨i, hi⟩ => ha i (hi ▸ Finset.mem_insert_self j J)
    let b : Fin (n + 1) ↪ Fin m := ⟨Fin.cons j a, Fin.cons_injective_iff.2 ⟨hja, a.injective⟩⟩
    obtain ⟨N₀, K₀, C₀, hN₀, hC₀, hd₀, h₀⟩ := ih (a := b) (Fin.cases hj fun i h =>
      ha i (Finset.mem_insert_of_mem h))
    have := hN₀.2.2.2.2.1
    have : LocallyPathConnectedSpace N₀.carrier :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N₀.carrier
    have : PathConnectedSpace N₀.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    obtain ⟨N, K₁, C, hC, hd₁, h₁⟩ := exists_baseChange_one hC₀ hd₀
    have key : ∀ I : Finset (Fin n), J ∪ (insert 0 (I.map (Fin.succEmb n))).map b =
        insert j J ∪ I.map a := fun I => by
      rw [Finset.map_insert, Finset.map_map, Finset.union_insert, Finset.insert_union]
      rfl
    have h₂ : ∀ (I : Finset (Fin n)) (P : BordismB.ClosedOrientedManifold 3)
        (K₂ : Knot.Link (𝓡 3) P.carrier 1), IsNullSurgeryResult K₁ C I P.orientation K₂ ↔
          IsNullSurgeryResult K S (insert j J ∪ I.map a) P.orientation K₂ := fun I P K₂ => by
      rw [h₁, h₀, key]
    refine ⟨N, K₁, C, ?_, hC, hd₁, h₂⟩
    exact (isIntegralHomologySphere_iff (fun i _ => ⟨(hS i).1.2.2.2, (hS i).2.1⟩)
      (fun i _ j _ hij => hd hij) (fun i _ => disjoint_carrier (hS i).1.2.2.1)
      ((h₂ ∅ N K₁).1 (isNullSurgeryResult_empty C))).1 hY

end FurtherNotions.NullClaspers
