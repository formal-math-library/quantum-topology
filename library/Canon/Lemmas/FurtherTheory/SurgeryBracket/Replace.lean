/-
Simultaneous replacement of the solid tori of a surgery in disjoint open sets.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.DegreeMono

/-!
# Replacement in every member of a family

A finite family of disjoint sets of a piece holds two families of framed solid tori.  If in each
set the first ones may be replaced by the second ones, whatever surgery is made outside this set,
then all of them may be replaced at once.

## Main results

* `FurtherTheory.SurgeryBracket.isSurgeryAlong_iff_of_bijective`: renumbered solid tori.
* `FurtherTheory.SurgeryBracket.isSurgeryAlong_replace`
-/

open Set Metric Clasper FiniteTypeFoundations
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.SurgeryBracket

variable {g f : ℕ} {M : Cobordism g f} {P : M.InteriorPiece}

/-- Surgery does not see a renumbering of the solid tori. -/
theorem isSurgeryAlong_iff_of_bijective {ι ι' : Type} {e : ι' → ι} (he : Function.Bijective e)
    {κ : ι → ℝ × ℂ → P.space.carrier} {κ' : ι' → ℝ × ℂ → P.space.carrier}
    (h : ∀ i, κ (e i) = κ' i) {N : Cobordism g f} :
    M.IsSurgeryAlong P κ' N ↔ M.IsSurgeryAlong P κ N := by
  obtain rfl : (fun i => κ (e i)) = κ' := funext h
  exact ⟨Cobordism.IsSurgeryAlong.of_bijective he,
    fun hN => IsSurgeryRelBoundary.reindex (Equiv.ofBijective e he) hN⟩

/-- Surgery along the members of a finite set does not see a renumbering of the family. -/
theorem isSurgeryAlong_map_iff {J K : Type} (e : J ≃ K) {F : K → Type}
    (κ : ∀ y, F y → ℝ × ℂ → P.space.carrier) (p : Finset J) {N : Cobordism g f} :
    M.IsSurgeryAlong P (fun x : (Σ j : p, F (e j)) => κ (e x.1) x.2) N ↔
      M.IsSurgeryAlong P (fun x : (Σ y : p.map e.toEmbedding, F y) => κ x.1 x.2) N :=
  isSurgeryAlong_iff_of_bijective (κ := fun x : (Σ y : p.map e.toEmbedding, F y) => κ x.1 x.2)
    (Equiv.sigmaCongrLeft (β := fun y : p.map e.toEmbedding => F y)
      (e.subtypeEquiv (p := (· ∈ p)) (q := (· ∈ p.map e.toEmbedding)) fun j => by simp)).bijective
    fun _ => rfl

/-- A subfamily of framed solid tori is framed. -/
theorem isFramedTubes_comp_injective {W : Type} [TopologicalSpace W] [ChartedSpace Space W]
    [IsManifold (𝓡 3) 1 W] {o : Manifold.Orientation (𝓡 3) W} {ι ι' : Type}
    {κ : ι → ℝ × ℂ → W} (h : IsFramedTubes o κ) {e : ι' → ι} (he : Function.Injective e)
    {κ' : ι' → ℝ × ℂ → W} (hκ' : ∀ i, κ' i = κ (e i)) : IsFramedTubes o κ' := by
  obtain rfl : κ' = fun i => κ (e i) := funext hκ'
  have := h.1
  exact ⟨Finite.of_injective e he, fun x => h.2.1 _, fun x => h.2.2.1 _, fun x x' q hq q' hq' =>
    (h.2.2.2 _ _ q hq q' hq').trans (and_congr_left' he.eq_iff)⟩

/-- Two families of framed solid tori which do not meet are one. -/
theorem isFramedTubes_sumElim {W : Type} [TopologicalSpace W] [ChartedSpace Space W]
    [IsManifold (𝓡 3) 1 W] {o : Manifold.Orientation (𝓡 3) W} {ι ι₂ : Type} {μ : ι → ℝ × ℂ → W}
    {κ : ι₂ → ℝ × ℂ → W} (hμ : IsFramedTubes o μ) (hκ : IsFramedTubes o κ)
    (hd : ∀ x y, ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, μ x q ≠ κ y q') :
    IsFramedTubes o (Sum.elim μ κ) := by
  have := hμ.1
  have := hκ.1
  refine ⟨inferInstance, Sum.rec hμ.2.1 hκ.2.1, Sum.rec hμ.2.2.1 hκ.2.2.1, ?_⟩
  rintro (x | x) (y | y) q hq q' hq'
  · exact (hμ.2.2.2 x y q hq q' hq').trans (and_congr_left' Sum.inl_injective.eq_iff.symm)
  · exact iff_of_false (hd x y q hq q' hq') fun e => Sum.inl_ne_inr e.1
  · exact iff_of_false (fun e => hd y x q' hq' q hq e.symm) fun e => Sum.inr_ne_inl e.1
  · exact (hκ.2.2.2 x y q hq q' hq').trans (and_congr_left' Sum.inr_injective.eq_iff.symm)

/-- Framed solid tori in disjoint sets are one family of framed solid tori. -/
theorem isFramedTubes_of_disjoint {W : Type} [TopologicalSpace W] [ChartedSpace Space W]
    [IsManifold (𝓡 3) 1 W] {o : Manifold.Orientation (𝓡 3) W} {ι : Type} [Finite ι]
    {Z : ι → Type} {U : ι → Set W} {τ : ∀ i, Z i → ℝ × ℂ → W}
    (hτ : ∀ i, IsFramedTubes o (τ i)) (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (hmem : ∀ i z, ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, τ i z q ∈ U i) :
    IsFramedTubes o fun z : Σ i, Z i => τ z.1 z.2 := by
  have := fun i => (hτ i).1
  refine ⟨inferInstance, fun z => (hτ z.1).2.1 z.2, fun z => (hτ z.1).2.2.1 z.2,
    fun ⟨i, y⟩ ⟨i', y'⟩ q hq q' hq' => ?_⟩
  rcases eq_or_ne i i' with rfl | hne
  · rw [(hτ i).2.2.2 y y' q hq q' hq']
    simp
  · refine iff_of_false (fun e => ?_) fun e => hne (congrArg Sigma.fst e.1)
    exact disjoint_left.1 (hd hne) (hmem i y q hq)
      ((show τ i y q = τ i' y' q' from e) ▸ hmem i' y' q' hq')

/-- **Replacement in every member of a family**: when the solid tori `A i` in the set `U i` may be
replaced by `B i`, whatever is done outside `U i`, all of them may be replaced at once. -/
theorem isSurgeryAlong_replace {ι : Type} [Finite ι] {Z : ι → Type}
    {U : ι → Set P.space.carrier} (hd : Pairwise fun i j => Disjoint (U i) (U j))
    {τ : ∀ i, Z i → ℝ × ℂ → P.space.carrier} {A B : ∀ i, Set (Z i)}
    (hmem : ∀ i z, ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, τ i z q ∈ U i)
    (hA : ∀ i, IsFramedTubes P.space.orientation fun z : A i => τ i z)
    (hB : ∀ i, IsFramedTubes P.space.orientation fun z : B i => τ i z)
    (hrep : ∀ i {κ : Type} {μ : κ → ℝ × ℂ → P.space.carrier},
      IsFramedTubes P.space.orientation μ →
      (∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, μ x q ∉ U i) →
      ∀ N, M.IsSurgeryAlong P (Sum.elim μ fun z : A i => τ i z) N →
        M.IsSurgeryAlong P (Sum.elim μ fun z : B i => τ i z) N)
    {N : Cobordism g f} (h : M.IsSurgeryAlong P (fun z : Σ i, A i => τ z.1 z.2) N) :
    M.IsSurgeryAlong P (fun z : Σ i, B i => τ z.1 z.2) N := by
  classical
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : Fintype ι := Fintype.ofFinite ι
  let C : Finset ι → ∀ i, Set (Z i) := fun s i => if i ∈ s then B i else A i
  have hC : ∀ s i, IsFramedTubes P.space.orientation fun z : C s i => τ i z := fun s i => by
    have key : ∀ X : Set (Z i), X = A i ∨ X = B i →
        IsFramedTubes P.space.orientation fun z : X => τ i z := by
      rintro _ (rfl | rfl)
      exacts [hA i, hB i]
    exact key _ (by by_cases hi : i ∈ s <;> simp [C, hi])
  suffices hs : ∀ s, M.IsSurgeryAlong P (fun z : Σ i, C s i => τ z.1 z.2) N by
    have hu : C Finset.univ = B := funext fun i => by simp [C]
    have := hs Finset.univ
    rwa [hu] at this
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have hu : C ∅ = A := funext fun i => by simp [C]
    rwa [hu]
  | @insert a s ha ih =>
    let μ : (Σ i : {i // i ≠ a}, C s i) → ℝ × ℂ → P.space.carrier := fun z => τ z.1 z.2
    have hμ : IsFramedTubes P.space.orientation μ :=
      isFramedTubes_of_disjoint (ι := {i // i ≠ a}) (Z := fun i => C s i) (U := fun i => U i)
        (τ := fun i z => τ i z) (fun i => hC s i) (fun i j hij => hd fun e => hij (Subtype.ext e))
        fun i z => hmem i z
    have hμU : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, μ x q ∉ U a := fun x q hq =>
      disjoint_left.1 (hd x.1.2) (hmem x.1 x.2 q hq)
    have haA : ∀ {z}, z ∈ C s a ↔ z ∈ A a := fun {z} => by simp [C, ha]
    have haB : ∀ {z}, z ∈ C (insert a s) a ↔ z ∈ B a := fun {z} => by simp [C]
    have hne : ∀ {i}, i ≠ a → ∀ {z}, z ∈ C (insert a s) i ↔ z ∈ C s i := fun {i} hi {z} => by
      simp [C, hi]
    let e : (Σ i : {i // i ≠ a}, C s i) ⊕ A a → Σ i, C s i :=
      Sum.elim (fun z => ⟨z.1, z.2⟩) fun z => ⟨a, ⟨z, haA.2 z.2⟩⟩
    have he : Function.Bijective e := by
      refine ⟨?_, fun ⟨i, z⟩ => ?_⟩
      · rintro (⟨⟨i, hi⟩, z⟩ | z) (⟨⟨j, hj⟩, w⟩ | w) h <;>
          simp only [e, Sum.elim_inl, Sum.elim_inr, Sigma.mk.inj_iff] at h
        · obtain ⟨rfl, h⟩ := h
          rw [eq_of_heq h]
        · exact absurd h.1 hi
        · exact absurd h.1.symm hj
        · exact congrArg Sum.inr (Subtype.ext (Subtype.mk.inj (eq_of_heq h.2)))
      · by_cases hi : i = a
        · subst hi
          exact ⟨Sum.inr ⟨z, haA.1 z.2⟩, rfl⟩
        · exact ⟨Sum.inl ⟨⟨i, hi⟩, z⟩, rfl⟩
    let e' : (Σ i : {i // i ≠ a}, C s i) ⊕ B a → Σ i, C (insert a s) i :=
      Sum.elim (fun z => ⟨z.1, ⟨z.2, (hne z.1.2).2 z.2.2⟩⟩) fun z => ⟨a, ⟨z, haB.2 z.2⟩⟩
    have he' : Function.Bijective e' := by
      refine ⟨?_, fun ⟨i, z⟩ => ?_⟩
      · rintro (⟨⟨i, hi⟩, z⟩ | z) (⟨⟨j, hj⟩, w⟩ | w) h <;>
          simp only [e', Sum.elim_inl, Sum.elim_inr, Sigma.mk.inj_iff] at h
        · obtain ⟨rfl, h⟩ := h
          rw [show z = w from Subtype.ext (Subtype.mk.inj (eq_of_heq h))]
        · exact absurd h.1 hi
        · exact absurd h.1.symm hj
        · exact congrArg Sum.inr (Subtype.ext (Subtype.mk.inj (eq_of_heq h.2)))
      · by_cases hi : i = a
        · subst hi
          exact ⟨Sum.inr ⟨z, haB.1 z.2⟩, rfl⟩
        · exact ⟨Sum.inl ⟨⟨i, hi⟩, ⟨z, (hne hi).1 z.2⟩⟩, rfl⟩
    exact (isSurgeryAlong_iff_of_bijective he' fun z => by rcases z with z | z <;> rfl).1
      (hrep a hμ hμU N ((isSurgeryAlong_iff_of_bijective he fun z => by
        rcases z with z | z <;> rfl).2 ih))

end FurtherTheory.SurgeryBracket

end
