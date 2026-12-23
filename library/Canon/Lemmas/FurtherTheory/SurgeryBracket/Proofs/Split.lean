/-
A family of disjoint claspers splits into Y-graphs, one for each node.
-/
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Proofs.Beside
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Replace

/-!
# Fission of a family of claspers

The members of a family of disjoint connected claspers in an interior piece of a cobordism split
into Y-graphs, each near its clasper.  The surgery along a set of these Y-graphs is the surgery
along the claspers all of whose Y-graphs are in the set.

## Main results

* `FurtherTheory.SurgeryBracket.isSurgeryAlong_split`, `exists_split`
-/

open Set Metric Clasper FiniteTypeFoundations
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.SurgeryBracket

variable {g f : ℕ} {M : Cobordism g f} {P : M.InteriorPiece}

/-- **Surgery along some of the Y-graphs of several splits**: for solid tori `κ i` in disjoint sets,
each split into Y-graphs there, the surgery along a set of the Y-graphs is that along the `κ i` whose
Y-graphs are all in it. -/
theorem isSurgeryAlong_split {m : ℕ} {n : Fin m → ℕ} {ι : Fin m → Type}
    {U : Fin m → Set P.space.carrier} (hd : Pairwise fun i j => Disjoint (U i) (U j))
    {κ : ∀ i, ι i → ℝ × ℂ → P.space.carrier} (hκ : ∀ i, IsFramedTubes P.space.orientation (κ i))
    (hκU : ∀ i x, ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, κ i x q ∈ U i)
    {S : ∀ i, Fin (n i) → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {V : ∀ i, Fin (n i) → Set P.space.carrier}
    {θ : ∀ i a, Fin (S i a).numEdges × Bool → ℝ × ℂ → P.space.carrier}
    (hS : ∀ i, IsFissionBeside P (U i) (κ i) (S i) (V i) (θ i)) (p : Finset (Σ i, Fin (n i)))
    {N : Cobordism g f}
    (hN : M.IsSurgeryAlong P (fun x : (Σ i : (Finset.univ.filter fun i => ∀ a, ⟨i, a⟩ ∈ p :
      Finset (Fin m)), ι i) => κ x.1 x.2) N) :
    M.IsSurgeryAlong P (fun x : (Σ y : p, Fin (S y.1.1 y.1.2).numEdges × Bool) =>
      θ x.1.1.1 x.1.1.2 x.2) N := by
  classical
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  let q : ∀ i, Finset (Fin (n i)) := fun i => Finset.univ.filter fun a => ⟨i, a⟩ ∈ p
  let Z : Fin m → Type := fun i => ι i ⊕ (Σ a : Fin (n i), Fin (S i a).numEdges × Bool)
  let τ : ∀ i, Z i → ℝ × ℂ → P.space.carrier := fun i => Sum.elim (κ i) fun x => θ i x.1 x.2
  let A : ∀ i, Set (Z i) := fun i => {z | q i = Finset.univ ∧ ∃ x, Sum.inl x = z}
  let B : ∀ i, Set (Z i) := fun i => {z | ∃ x, x.1 ∈ q i ∧ Sum.inr x = z}
  have hmem : ∀ i z, ∀ t ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, τ i z t ∈ U i := by
    rintro i (x | x) t ht
    · exact hκU i x t ht
    · exact (hS i).subset x.1
        (((hS i).isSurgeryTube x.1).apply_mem x.2 t.1 (mem_closedBall_zero_iff.1 ht.2))
  have hA : ∀ i, IsFramedTubes P.space.orientation fun z : A i => τ i z := fun i =>
    isFramedTubes_comp_injective (hκ i) (e := fun z : A i => z.2.2.choose)
      (fun z w e => Subtype.ext (z.2.2.choose_spec.symm.trans
        ((congrArg Sum.inl e).trans w.2.2.choose_spec))) fun z => by
          conv_lhs => rw [← z.2.2.choose_spec]
          rfl
  have hB : ∀ i, IsFramedTubes P.space.orientation fun z : B i => τ i z := fun i =>
    isFramedTubes_comp_injective (isFramedTubes_sigma (hS i).isSurgeryTube (hS i).disjoint)
      (e := fun z : B i => z.2.choose) (fun z w e => Subtype.ext (z.2.choose_spec.2.symm.trans
        ((congrArg Sum.inr e).trans w.2.choose_spec.2))) fun z => by
          conv_lhs => rw [← z.2.choose_spec.2]
          rfl
  have hfull : ∀ i, q i = Finset.univ ↔ ∀ a, ⟨i, a⟩ ∈ p := fun i => by
    simp [q, Finset.ext_iff]
  have hall : M.IsSurgeryAlong P (fun z : Σ i, B i => τ z.1 z.2) N := by
    refine isSurgeryAlong_replace (M := M) hd (A := A) (B := B) hmem hA hB
      (fun i {κ'} {μ} hμ hμU N h => ?_) ((isSurgeryAlong_iff_of_bijective
        (e := fun x : (Σ i : (Finset.univ.filter fun i => ∀ a, ⟨i, a⟩ ∈ p : Finset (Fin m)),
          ι i) => (⟨x.1, ⟨Sum.inl x.2,
            (hfull _).2 (Finset.mem_filter.1 x.1.2).2, x.2, rfl⟩⟩ : Σ i, A i)) ?_ ?_).1 hN)
    · have key : M.IsSurgeryAlong P
          (Sum.elim μ fun x : (Σ a : q i, Fin (S i a).numEdges × Bool) => θ i x.1 x.2) N := by
        by_cases hq : q i = Finset.univ
        · rw [hq]
          refine (hS i).all hμ hμU N ((isSurgeryAlong_iff_of_bijective
            (e := Sum.map id fun x => (⟨Sum.inl x, hq, x, rfl⟩ : A i)) ⟨?_, ?_⟩ ?_).2 h)
          · exact Function.injective_id.sumMap fun x y e => Sum.inl_injective (Subtype.mk.inj e)
          · exact Function.surjective_id.sumMap fun ⟨_, _, x, hx⟩ => ⟨x, Subtype.ext hx⟩
          · rintro (x | x) <;> rfl
        · refine (hS i).part hμ hμU _ hq N ((isSurgeryAlong_iff_of_bijective
            (e := (Sum.inl : κ' → κ' ⊕ A i)) ⟨Sum.inl_injective, ?_⟩ fun _ => rfl).2 h)
          rintro (x | x)
          exacts [⟨x, rfl⟩, absurd x.2.1 hq]
      refine (isSurgeryAlong_iff_of_bijective (e := Sum.map id
        fun x : (Σ a : q i, Fin (S i a).numEdges × Bool) =>
          (⟨Sum.inr ⟨x.1, x.2⟩, ⟨x.1, x.2⟩, x.1.2, rfl⟩ : B i)) ⟨?_, ?_⟩ ?_).1 key
      · refine Function.injective_id.sumMap ?_
        rintro ⟨⟨a, ha⟩, x⟩ ⟨⟨b, hb⟩, y⟩ h
        obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (Sum.inr_injective (Subtype.mk.inj h))
        exact congrArg (Sigma.mk (⟨a, ha⟩ : q i)) (eq_of_heq h')
      · refine Function.surjective_id.sumMap ?_
        rintro ⟨_, ⟨a, x⟩, ha, rfl⟩
        exact ⟨⟨⟨a, ha⟩, x⟩, rfl⟩
      · rintro (x | x) <;> rfl
    · refine ⟨?_, ?_⟩
      · rintro ⟨⟨i, hi⟩, x⟩ ⟨⟨j, hj⟩, y⟩ h
        obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
        rw [show x = y from Sum.inl_injective (Subtype.mk.inj (eq_of_heq h'))]
      · rintro ⟨i, _, hq, x, rfl⟩
        exact ⟨⟨⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hfull i).1 hq⟩⟩, x⟩, rfl⟩
    · exact fun _ => rfl
  refine (isSurgeryAlong_iff_of_bijective
    (e := fun x : (Σ y : p, Fin (S y.1.1 y.1.2).numEdges × Bool) =>
      (⟨x.1.1.1, ⟨Sum.inr ⟨x.1.1.2, x.2⟩, ⟨x.1.1.2, x.2⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, x.1.2⟩, rfl⟩⟩ : Σ i, B i))
    ⟨?_, ?_⟩ fun _ => rfl).2 hall
  · rintro ⟨⟨⟨i, a⟩, hi⟩, x⟩ ⟨⟨⟨j, b⟩, hj⟩, y⟩ h
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨rfl, h''⟩ := Sigma.mk.inj_iff.1 (Sum.inr_injective (Subtype.mk.inj (eq_of_heq h')))
    exact congrArg (Sigma.mk (⟨⟨i, a⟩, hi⟩ : p)) (eq_of_heq h'')
  · rintro ⟨i, _, ⟨a, x⟩, ha, rfl⟩
    exact ⟨⟨⟨⟨i, a⟩, (Finset.mem_filter.1 ha).2⟩, x⟩, rfl⟩

/-- **A family of disjoint connected claspers splits into Y-graphs**, one for each node: the
surgery along a set of the Y-graphs is that along the claspers whose Y-graphs are all in it. -/
theorem exists_split {m : ℕ}
    {H : Fin m → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {U : Fin m → Set P.space.carrier}
    {κ : ∀ i, Fin (H i).numEdges × Bool → ℝ × ℂ → P.space.carrier}
    (hH : ∀ i, IsConnected (H i).carrier ∧ (H i).IsAllowable ∧ (H i).IsSurgeryTube (U i) (κ i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) :
    ∃ (S : (Σ i, Fin (H i).numNodes) → GraphClasper P.space.orientation (∅ : Set P.space.carrier))
      (V : (Σ i, Fin (H i).numNodes) → Set P.space.carrier)
      (θ : ∀ y, Fin (S y).numEdges × Bool → ℝ × ℂ → P.space.carrier),
      (∀ y, (S y).IsYGraph ∧ (S y).IsSurgeryTube (V y) (θ y)) ∧
      Pairwise (fun y z => Disjoint (V y) (V z)) ∧
      ∀ (p : Finset (Σ i, Fin (H i).numNodes)) (N : Cobordism g f),
        M.IsSurgeryAlong P (fun x : (Σ i : (Finset.univ.filter fun i => ∀ a, ⟨i, a⟩ ∈ p :
          Finset (Fin m)), Fin (H i).numEdges × Bool) => κ x.1 x.2) N →
        M.IsSurgeryAlong P (fun x : (Σ y : p, Fin (S y).numEdges × Bool) => θ x.1 x.2) N := by
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  choose S V θ hS using fun i =>
    exists_fission_beside (M := M) (hH i).1 (hH i).2.1 rfl (hH i).2.2
  refine ⟨fun y => S y.1 y.2, fun y => V y.1 y.2, fun y => θ y.1 y.2,
    fun y => ⟨(hS y.1).isYGraph y.2, (hS y.1).isSurgeryTube y.2⟩, fun y z hyz => ?_,
    fun p N hN => isSurgeryAlong_split hd (fun i => (hH i).2.2.isFramedTubes)
      (fun i x q hq => (hH i).2.2.apply_mem x q.1 (mem_closedBall_zero_iff.1 hq.2)) hS p hN⟩
  obtain ⟨i, a⟩ := y
  obtain ⟨j, b⟩ := z
  rcases eq_or_ne i j with rfl | hij
  · exact (hS i).disjoint fun e => hyz (congrArg (Sigma.mk i) e)
  · exact (hd hij).mono ((hS i).subset a) ((hS j).subset b)

end FurtherTheory.SurgeryBracket

end
