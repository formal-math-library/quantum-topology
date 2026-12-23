/-
Existence of surgery brackets, and Y-graphs in blocks.
-/
import Canon.FiniteTypeFoundations.FiniteType.Filtration
import Canon.Lemmas.FiniteTypeFoundations.Topology.YGraphClassSurgery
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Blocks
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Replace
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Tubes
import Canon.Lemmas.Manifold3.YBracketExists

/-!
# Surgery brackets of families of Y-graphs

Disjoint Y-graphs in a member of a Y-equivalence class have exactly one surgery bracket.  If the
Y-graphs come in blocks, of which a proper part changes nothing, the bracket is the alternating sum
over the sets of blocks, up to a sign.

## Main results

* `FurtherTheory.SurgeryBracket.existsUnique_isSurgeryBracket`: the bracket of a family.
* `FurtherTheory.SurgeryBracket.isSurgeryBracket_of_blocks`: Y-graphs in blocks.
-/

open Clasper FiniteTypeFoundations
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.SurgeryBracket

variable {g f : ℕ} {M₀ : LagrangianClass g f} {M : Cobordism g f} {P : M.InteriorPiece}

/-- Surgery along disjoint Y-graphs in a member of a Y-equivalence class gives a member. -/
theorem exists_yGraphClass (c : yGraphClass M₀) (hM : Quot.mk _ M = c.1.1) {ι : Type} [Finite ι]
    {G : ι → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {U : ι → Set P.space.carrier}
    {κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → P.space.carrier}
    (hG : ∀ i, (G i).IsYGraph ∧ (G i).IsSurgeryTube (U i) (κ i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) {R : Cobordism g f}
    (hR : M.IsSurgeryAlong P (fun x : (Σ i, Fin (G i).numEdges × Bool) => κ x.1 x.2) R) :
    ∃ d : yGraphClass M₀, Quot.mk _ R = d.1.1 := by
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have hd' : Pairwise fun i j => Disjoint (U (e.symm i)) (U (e.symm j)) := fun i j hij =>
    hd (e.symm.injective.ne hij)
  obtain ⟨d, ⟨R', hR', hs⟩, -⟩ := existsUnique_yGraphClass_isSurgeryAlong c hM P
    (G := fun i => G (e.symm i)) (fun i => hG (e.symm i)) hd'
  have hs' := (isSurgeryAlong_iff_of_bijective (Equiv.sigmaCongrLeft
    (β := fun i => Fin (G i).numEdges × Bool) e.symm).bijective
      (κ := fun x => κ x.1 x.2) fun _ => rfl).1 hs
  exact ⟨d, (Quot.sound (hR.equivalent_of_isFramedTubes
    (isFramedTubes_sigma (fun i => (hG i).2) hd) hs')).trans hR'⟩

/-- The results of surgery along one part of a family of disjoint claspers, for two systems of solid
tori, are one class. -/
theorem mk_eq_of_isSurgeryTube {ι : Type} [Finite ι]
    {G : ι → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {U U' : ι → Set P.space.carrier}
    {κ κ' : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → P.space.carrier}
    (hκ : ∀ i, (G i).IsSurgeryTube (U i) (κ i)) (hκ' : ∀ i, (G i).IsSurgeryTube (U' i) (κ' i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (hd' : Pairwise fun i j => Disjoint (U' i) (U' j)) (p : Finset ι) {R R' : Cobordism g f}
    (hR : M.IsSurgeryAlong P (fun x : (Σ i : p, Fin (G i).numEdges × Bool) => κ x.1 x.2) R)
    (hR' : M.IsSurgeryAlong P (fun x : (Σ i : p, Fin (G i).numEdges × Bool) => κ' x.1 x.2) R') :
    (Quot.mk _ R : CobordismClass g f) = Quot.mk _ R' := by
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hp : Pairwise fun i j : p => Disjoint (U' i) (U' j) := fun i j hij =>
    hd' (Subtype.val_injective.ne hij)
  exact Quot.sound ((isSurgeryAlong_of_isSurgeryTube (G := fun i : p => G i) (fun i => hκ i)
    (fun i => hκ' i) (fun i j hij => hd (Subtype.val_injective.ne hij)) hp
      hR).equivalent_of_isFramedTubes (isFramedTubes_sigma (G := fun i : p => G i)
        (fun i => hκ' i) hp) hR')

/-- **Disjoint Y-graphs in a member of a class have exactly one surgery bracket.** -/
theorem existsUnique_isSurgeryBracket (c : yGraphClass M₀) (hM : Quot.mk _ M = c.1.1) {k : ℕ}
    {G : Fin k → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    (hG : ∀ i, (G i).IsYGraph) (hd : Pairwise fun i j => Disjoint (G i).carrier (G j).carrier) :
    ∃! x, IsSurgeryBracket M₀ P G x := by
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨U, κ, hκ, hU, -⟩ := GraphClasper.exists_isSurgeryTube_disjoint G hd
  have h : ∀ p : Finset (Fin k), ∃ (R : Cobordism g f) (d : yGraphClass M₀),
      Quot.mk _ R = d.1.1 ∧ M.IsSurgeryAlong P
        (fun x : (Σ i : p, Fin (G i).numEdges × Bool) => κ x.1 x.2) R := fun p => by
    have hp : Pairwise fun i j : p => Disjoint (U i) (U j) := fun i j hij =>
      hU (Subtype.val_injective.ne hij)
    obtain ⟨R, hR⟩ := M.exists_isSurgeryAlong P
      (isFramedTubes_sigma (G := fun i : p => G i) (fun i => hκ i) hp)
    obtain ⟨d, hd⟩ := exists_yGraphClass c hM (G := fun i : p => G i) (fun i => ⟨hG i, hκ i⟩) hp hR
    exact ⟨R, d, hd, hR⟩
  choose R W hR using h
  refine ⟨_, ⟨U, κ, R, W, fun i => ⟨hG i, hκ i⟩, hU, hR, rfl⟩, ?_⟩
  rintro _ ⟨U', κ', R', W', hκ', hU', hR', rfl⟩
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show W' p = W p from Subtype.ext (Subtype.ext ((hR' p).1.symm.trans
    ((mk_eq_of_isSurgeryTube (fun i => (hκ' i).2) hκ hU' hU p (hR' p).2 (hR p).2).trans
      (hR p).1)))]

/-- **Y-graphs in blocks**: if surgery along a part of a family of disjoint Y-graphs, which come in
`m` blocks, is surgery along the blocks inside this part, the alternating sum over the sets of
blocks is up to a sign the surgery bracket of the family, numbered in any way. -/
theorem isSurgeryBracket_of_blocks {k m : ℕ} {n : Fin m → ℕ} (hn : ∀ i, 0 < n i)
    (e : Fin k ≃ Σ i, Fin (n i))
    {S : (Σ i, Fin (n i)) → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {V : (Σ i, Fin (n i)) → Set P.space.carrier}
    {θ : ∀ y, Fin (S y).numEdges × Bool → ℝ × ℂ → P.space.carrier}
    (hS : ∀ y, (S y).IsYGraph ∧ (S y).IsSurgeryTube (V y) (θ y))
    (hV : Pairwise fun y z => Disjoint (V y) (V z)) {R : Finset (Fin m) → Cobordism g f}
    {W : Finset (Fin m) → yGraphClass M₀} (hW : ∀ p, Quot.mk _ (R p) = (W p).1.1)
    (hR : ∀ q : Finset (Σ i, Fin (n i)),
      M.IsSurgeryAlong P (fun x : (Σ y : q, Fin (S y).numEdges × Bool) => θ x.1 x.2)
        (R (Finset.univ.filter fun i => ∀ a, ⟨i, a⟩ ∈ q))) :
    IsSurgeryBracket M₀ P (fun j => S (e j)) ((-1 : ℚ) ^ (k + m) •
      ∑ p : Finset (Fin m), (-1 : ℚ) ^ p.card • Finsupp.single (W p) 1) := by
  let full : Finset (Fin k) → Finset (Fin m) := fun p =>
    Finset.univ.filter fun i => ∀ a, ⟨i, a⟩ ∈ p.map e.toEmbedding
  refine ⟨fun j => V (e j), fun j => θ (e j), fun p => R (full p),
    fun p => W (full p), fun j => hS (e j), fun i j hij => hV (e.injective.ne hij),
    fun p => ⟨hW _, (isSurgeryAlong_map_iff e θ p).2 (hR _)⟩, ?_⟩
  have : ∀ i, Nonempty (Fin (n i)) := fun i => ⟨⟨0, hn i⟩⟩
  have h := sum_neg_one_pow_blocks (R := ℚ) (α := fun i => Fin (n i))
    fun p => Finsupp.single (W p) (1 : ℚ)
  rw [← Fintype.card_congr e, Fintype.card_fin, Fintype.card_fin] at h
  rw [← h, ← e.finsetCongr.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Equiv.finsetCongr_apply, Finset.card_map]
  congr!

/-- Y-graphs in blocks have as their bracket, up to a sign, the alternating sum over the sets of
blocks. -/
theorem exists_isSurgeryBracket_of_blocks {m : ℕ} {n : Fin m → ℕ} (hn : ∀ i, 0 < n i)
    {S : (Σ i, Fin (n i)) → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {V : (Σ i, Fin (n i)) → Set P.space.carrier}
    {θ : ∀ y, Fin (S y).numEdges × Bool → ℝ × ℂ → P.space.carrier}
    (hS : ∀ y, (S y).IsYGraph ∧ (S y).IsSurgeryTube (V y) (θ y))
    (hV : Pairwise fun y z => Disjoint (V y) (V z)) {R : Finset (Fin m) → Cobordism g f}
    {W : Finset (Fin m) → yGraphClass M₀} (hW : ∀ p, Quot.mk _ (R p) = (W p).1.1)
    (hR : ∀ q : Finset (Σ i, Fin (n i)),
      M.IsSurgeryAlong P (fun x : (Σ y : q, Fin (S y).numEdges × Bool) => θ x.1 x.2)
        (R (Finset.univ.filter fun i => ∀ a, ⟨i, a⟩ ∈ q))) :
    ∃ G : Fin (∑ i, n i) → GraphClasper P.space.orientation (∅ : Set P.space.carrier),
      IsSurgeryBracket M₀ P G ((-1 : ℚ) ^ (∑ i, n i + m) •
        ∑ p : Finset (Fin m), (-1 : ℚ) ^ p.card • Finsupp.single (W p) 1) :=
  ⟨_, isSurgeryBracket_of_blocks hn finSigmaFinEquiv.symm hS hV hW hR⟩

end FurtherTheory.SurgeryBracket

end
