/-
Surgery on null claspers which split into null Y-graphs, and its alternating sums.
-/
import Canon.Lemmas.FurtherNotions.NullClaspers.Telescope
import Canon.Lemmas.FurtherNotions.NullFission.Basic

/-!
# Surgery on null claspers which split

Let disjoint claspers split into null Y-graphs near them.  Then simultaneous surgery on some of the
claspers is surgery on the Y-graphs into which they split.  So a function of the knots in integral
homology spheres which vanishes on the alternating sums of `n` disjoint null Y-graphs also vanishes
on the alternating sum of `n` disjoint claspers which split.

## Main results

* `FurtherNotions.NullFission.exists_yGraphs_of_isNullFission`: the groups of Y-graphs.
* `FurtherNotions.NullFission.sum_eq_zero_of_isNullFission`: the alternating sum.
-/

open Set Metric Clasper FurtherTheory.NullMove
open scoped Manifold ContDiff

namespace FurtherNotions.NullFission

section Several

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1}

/-- Several claspers with disjoint neighbourhoods are split one after the other. -/
theorem exists_isFramedSurgery_of_forall_isNullFission {ι : Type} {α β : ι → Type} {U : ι → Set M}
    {κ : ∀ i, α i → ℝ × ℂ → M} {S : ∀ i, β i → GraphClasper o K.carrier} {V : ∀ i, β i → Set M}
    {θ : ∀ i v, Fin (S i v).numEdges × Bool → ℝ × ℂ → M}
    (h : ∀ i, IsNullFission K (U i) (κ i) (S i) (V i) (θ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hκ : ∀ i x, ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, κ i x q ∈ U i) (I : Finset ι) :
    ∀ {ι' : Type} {μ : ι' → ℝ × ℂ → M} {M' : Type} [TopologicalSpace M'] [T2Space M']
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
      {o' : Manifold.Orientation (𝓡 3) M'} {f : M → M'} {ν : (ι' ⊕ Σ i : I, α i) → ℝ × ℂ → M'},
      (∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, ∀ i ∈ I, μ x q ∉ U i) →
      IsFramedSurgery o (Sum.elim μ fun x : Σ i : I, α i => κ x.1 x.2) o' f ν →
      ∃ f' ν', IsFramedSurgery o (Sum.elim μ fun x : Σ i : I, Σ v, Fin (S i v).numEdges × Bool =>
        θ x.1 x.2.1 x.2.2) o' f' ν' ∧ ∀ p, (∀ i ∈ I, p ∉ U i) → f' p = f p := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro ι' μ M' _ _ _ _ o' f ν _ hf
    obtain ⟨ν', h'⟩ := exists_isFramedSurgery_of_equiv (κ₁ := Sum.elim μ
      fun x : Σ i : (∅ : Finset ι), Σ v, Fin (S i v).numEdges × Bool => θ x.1 x.2.1 x.2.2) hf
      ((Equiv.refl _).sumCongr (Equiv.equivOfIsEmpty _ _)) (Sum.rec (fun _ => rfl) isEmptyElim)
    exact ⟨f, ν', h', fun _ _ => rfl⟩
  | insert j I hj ih =>
    intro ι' μ M' _ _ _ _ o' f ν hμ hf
    obtain ⟨b, hb₁, hb₂⟩ := exists_equiv_sigma_insert (β := α) hj
    obtain ⟨c, hc₁, hc₂⟩ :=
      exists_equiv_sigma_insert (β := fun i => Σ v, Fin (S i v).numEdges × Bool) hj
    obtain ⟨ν₁, h₁⟩ := exists_isFramedSurgery_of_equiv
      (κ₁ := Sum.elim (Sum.elim μ fun x : Σ i : I, α i => κ x.1 x.2) (κ j)) hf
      ((Equiv.sumAssoc _ _ _).trans ((Equiv.refl _).sumCongr b.symm))
      (Sum.rec (Sum.rec (fun _ => rfl) fun x => by simp [hb₁]) fun x => by simp [hb₂])
    obtain ⟨f₁, ν₂, h₂, he₁⟩ := (h j).exists_isFramedSurgery (Sum.rec
      (fun x q hq => hμ x q hq j (Finset.mem_insert_self j I)) fun x q hq hm => disjoint_left.1
        (hU fun e : (x.1 : ι) = j => hj (e ▸ x.1.2)) (hκ x.1 x.2 q hq) hm) h₁
    obtain ⟨ν₃, h₃⟩ := exists_isFramedSurgery_of_equiv (κ₁ := Sum.elim (Sum.elim μ
      fun x : Σ v, Fin (S j v).numEdges × Bool => θ j x.1 x.2)
      fun x : Σ i : I, α i => κ x.1 x.2) h₂
      ((Equiv.sumAssoc _ _ _).trans (((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans
        (Equiv.sumAssoc _ _ _).symm)) (Sum.rec (Sum.rec (fun _ => rfl) fun _ => rfl) fun _ => rfl)
    obtain ⟨f₂, ν₄, h₄, he₂⟩ := ih (Sum.rec
      (fun x q hq i hi => hμ x q hq i (Finset.mem_insert_of_mem hi)) fun x q hq i hi hm =>
        disjoint_left.1 (hU fun e : j = i => hj (e ▸ hi)) ((h j).subset x.1
          (((h j).isSurgeryTube x.1).apply_mem x.2 q.1 (mem_closedBall_zero_iff.1 hq.2))) hm) h₃
    obtain ⟨ν₅, h₅⟩ := exists_isFramedSurgery_of_equiv (κ₁ := Sum.elim μ
      fun x : Σ i : ↥(insert j I), Σ v, Fin (S i v).numEdges × Bool => θ x.1 x.2.1 x.2.2) h₄
      (((Equiv.refl _).sumCongr (c.trans (Equiv.sumComm _ _))).trans (Equiv.sumAssoc _ _ _).symm)
      (Sum.rec (fun _ => rfl) fun x => by
        obtain ⟨y, rfl⟩ := c.symm.surjective x
        simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.apply_symm_apply]
        rcases y with y | y
        · simp [hc₁]
        · simp [hc₂])
    exact ⟨f₂, ν₅, h₅, fun p hp => (he₂ p fun i hi => hp i (Finset.mem_insert_of_mem hi)).trans
      (he₁ p (hp j (Finset.mem_insert_self j I)))⟩

end Several

section Groups

variable {Y : BordismB.ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) Y.carrier 1} {n : ℕ}
  {G : Fin n → GraphClasper Y.orientation K.carrier}

/-- The neighbourhoods of the Y-graphs into which claspers with disjoint neighbourhoods split are
disjoint. -/
theorem disjoint_of_isNullFission {U : Fin n → Set Y.carrier} {α β : Fin n → Type}
    {κ : ∀ i, α i → ℝ × ℂ → Y.carrier} {S : ∀ i, β i → GraphClasper Y.orientation K.carrier}
    {W : ∀ i, β i → Set Y.carrier}
    {θ : ∀ i v, Fin (S i v).numEdges × Bool → ℝ × ℂ → Y.carrier}
    (hS : ∀ i, IsNullFission K (U i) (κ i) (S i) (W i) (θ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) {x y : Σ i, β i} (hxy : x ≠ y) :
    Disjoint (W x.1 x.2) (W y.1 y.2) := by
  obtain ⟨i, v⟩ := x
  obtain ⟨j, w⟩ := y
  by_cases hij : i = j
  · subst hij
    exact (hS i).disjoint fun h => hxy (congrArg _ h)
  · exact (hU hij).mono ((hS i).subset v) ((hS j).subset w)

/-- **Surgery on claspers which split** into Y-graphs is surgery on these Y-graphs. -/
theorem isNullSurgeryResult_biUnion {U : Fin n → Set Y.carrier}
    {κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → Y.carrier}
    (hκ : ∀ i, (G i).IsSurgeryTube (U i) (κ i)) (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hK : ∀ i t, K 0 t ∉ U i) {β : Fin n → Type}
    {S : ∀ i, β i → GraphClasper Y.orientation K.carrier} {W : ∀ i, β i → Set Y.carrier}
    {θ : ∀ i v, Fin (S i v).numEdges × Bool → ℝ × ℂ → Y.carrier}
    (hS : ∀ i, IsNullFission K (U i) (κ i) (S i) (W i) (θ i)) {m : ℕ} (e : (Σ i, β i) ≃ Fin m)
    {I : Finset (Fin n)} {P : Type} [TopologicalSpace P] [T2Space P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
    {oP : Manifold.Orientation (𝓡 3) P} {L : Knot.Link (𝓡 3) P 1}
    (hL : IsNullSurgeryResult K G I oP L) :
    IsNullSurgeryResult K (fun k => S (e.symm k).1 (e.symm k).2)
      (I.biUnion fun i => Finset.univ.filter fun k => (e.symm k).1 = i) oP L := by
  -- the surgery on the claspers
  have hd : Pairwise fun i j : I => Disjoint (U i) (U j) := fun i j hij =>
    hU fun h => hij (Subtype.ext h)
  obtain ⟨N', f₁, ν, h₁⟩ := exists_isFramedSurgery Y (ι := I) (fun i => hκ i) hd
  obtain ⟨K', hK'⟩ := StatementNotions.NullType.exists_link_of_isFramedSurgery h₁ K
    fun i t ht => by
      obtain rfl := Subsingleton.elim i 0
      obtain ⟨x, s, hx⟩ := mem_iUnion.1 ht
      exact hK x.1 t (hx ▸ (hκ x.1).apply_mem x.2 s (by simp))
  refine (isNullSurgeryResult_iff ?_).2 ((isNullSurgeryResult_iff
    (isNullSurgeryResult_of_isFramedSurgery (fun i => hκ i) hd (fun i => hK i) h₁ (hK' 0))).1 hL)
  -- it is the one on the Y-graphs
  obtain ⟨ν₁, h₂⟩ := exists_isFramedSurgery_of_equiv
    (κ₁ := Sum.elim Empty.elim fun x : Σ i : I, Fin (G i).numEdges × Bool => κ x.1 x.2) h₁
    (Equiv.emptySum _ _) (Sum.rec isEmptyElim fun _ => rfl)
  obtain ⟨f₂, ν₂, h₃, he⟩ := exists_isFramedSurgery_of_forall_isNullFission hS hU
    (fun i x q hq => (hκ i).apply_mem x q.1 (mem_closedBall_zero_iff.1 hq.2)) I isEmptyElim h₂
  let F : (Σ i, β i) → Type := fun x => Fin (S x.1 x.2).numEdges × Bool
  let a : (Σ x : {x : Σ i, β i // x.1 ∈ I}, F x) ≃ Σ i : I, Σ v, Fin (S i v).numEdges × Bool :=
    ⟨fun x => ⟨⟨x.1.1.1, x.1.2⟩, x.1.1.2, x.2⟩, fun x => ⟨⟨⟨x.1, x.2.1⟩, x.1.2⟩, x.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  let b : ↥(I.biUnion fun i => Finset.univ.filter fun k => (e.symm k).1 = i) ≃
      {x : Σ i, β i // x.1 ∈ I} := e.symm.subtypeEquiv fun k => by simp
  obtain ⟨ν₃, h₄⟩ := exists_isFramedSurgery_of_equiv
    (κ₁ := fun x : Σ k : ↥(I.biUnion fun i => Finset.univ.filter fun k => (e.symm k).1 = i),
      F (e.symm k) => θ (e.symm x.1).1 (e.symm x.1).2 x.2) h₃
    (((b.sigmaCongrLeft (β := fun x : {x : Σ i, β i // x.1 ∈ I} => F x)).trans a).trans
      (Equiv.emptySum Empty _).symm)
    fun _ => rfl
  exact isNullSurgeryResult_of_isFramedSurgery (fun k => (hS _).isSurgeryTube _)
    (fun k l hkl => disjoint_of_isNullFission hS hU (e.symm.injective.ne fun h =>
      hkl (Subtype.ext h)))
    (fun k t ht => hK _ t ((hS _).subset _ ht)) h₄ fun t =>
      (hK' 0 t).trans (he _ fun i _ => hK i t).symm

/-- **Groups of null Y-graphs.**  Disjoint claspers which split give disjoint null Y-graphs, in one
group for each clasper, such that simultaneous surgery on some of the claspers is surgery on the
Y-graphs in their groups. -/
theorem exists_yGraphs_of_isNullFission {U : Fin n → Set Y.carrier}
    {κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → Y.carrier}
    (hκ : ∀ i, (G i).IsSurgeryTube (U i) (κ i)) (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hK : ∀ i t, K 0 t ∉ U i) {β : Fin n → Type} [∀ i, Finite (β i)] [∀ i, Nonempty (β i)]
    {S : ∀ i, β i → GraphClasper Y.orientation K.carrier} {W : ∀ i, β i → Set Y.carrier}
    {θ : ∀ i v, Fin (S i v).numEdges × Bool → ℝ × ℂ → Y.carrier}
    (hS : ∀ i, IsNullFission K (U i) (κ i) (S i) (W i) (θ i)) :
    ∃ (m : ℕ) (C : Fin m → GraphClasper Y.orientation K.carrier) (A : Fin n → Finset (Fin m)),
      (∀ k, (C k).IsYGraph ∧ (C k).IsNullClasper K) ∧
      (Pairwise fun k l => Disjoint (C k).carrier (C l).carrier) ∧ (∀ i, (A i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (A i) (A j)) ∧
      ∀ (I : Finset (Fin n)) {P : Type} [TopologicalSpace P] [T2Space P]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
        {oP : Manifold.Orientation (𝓡 3) P} {L : Knot.Link (𝓡 3) P 1},
        IsNullSurgeryResult K G I oP L → IsNullSurgeryResult K C (I.biUnion A) oP L := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ i, β i)
  exact ⟨m, fun k => S (e.symm k).1 (e.symm k).2,
    fun i => Finset.univ.filter fun k => (e.symm k).1 = i,
    fun k => ⟨(hS _).isYGraph _, (hS _).isNullClasper _⟩,
    fun k l hkl => (disjoint_of_isNullFission hS hU (e.symm.injective.ne hkl)).mono
      ((hS _).isSurgeryTube _).carrier_subset_tube ((hS _).isSurgeryTube _).carrier_subset_tube,
    fun i => ⟨e ⟨i, Classical.arbitrary _⟩, by simp⟩,
    fun i j hij => Finset.disjoint_filter.2 fun k _ hi hj => hij (hi.symm.trans hj),
    fun I => isNullSurgeryResult_biUnion hκ hU hK hS e⟩

end Groups

/-- **Null claspers which split.**  A function of the knots in integral homology spheres which
vanishes on the alternating sums of `n` disjoint null Y-graphs vanishes on the alternating sum of
the results of surgery on `n` disjoint claspers which split into null Y-graphs near them. -/
theorem sum_eq_zero_of_isNullFission {V : Type*} [AddCommGroup V] {n : ℕ}
    {f : NullClaspers.SpherePair → V} (hf : NullClaspers.VanishesOnYGraphs n f)
    {Y : BordismB.ClosedOrientedManifold 3}
    (hY : Manifold3.IsIntegralHomologySphere (𝓡 3) Y.carrier) {K : Knot.Link (𝓡 3) Y.carrier 1}
    {G : Fin n → GraphClasper Y.orientation K.carrier} {U : Fin n → Set Y.carrier}
    {κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → Y.carrier}
    (hκ : ∀ i, (G i).IsSurgeryTube (U i) (κ i)) (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hK : ∀ i t, K 0 t ∉ U i) {β : Fin n → Type} [∀ i, Finite (β i)] [∀ i, Nonempty (β i)]
    {S : ∀ i, β i → GraphClasper Y.orientation K.carrier} {W : ∀ i, β i → Set Y.carrier}
    {θ : ∀ i v, Fin (S i v).numEdges × Bool → ℝ × ℂ → Y.carrier}
    (hS : ∀ i, IsNullFission K (U i) (κ i) (S i) (W i) (θ i))
    {P : Finset (Fin n) → {M : BordismB.ClosedOrientedManifold 3 //
      Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier}}
    {L : ∀ I, Knot.Link (𝓡 3) (P I).1.carrier 1}
    (hL : ∀ I, IsNullSurgeryResult K G I (P I).1.orientation (L I)) :
    ∑ I : Finset (Fin n), (-1 : ℤ) ^ I.card • f ⟨P I, L I⟩ = 0 := by
  obtain ⟨m, C, A, hC, hd, hA, hdA, h⟩ := exists_yGraphs_of_isNullFission hκ hU hK hS
  exact hf.sum_biUnion_eq_zero hY hC hd hA hdA fun I => h I (hL I)

end FurtherNotions.NullFission
