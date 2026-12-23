/-
The brackets of claspers with `k` nodes span the step `k` of the Y-filtration.
-/
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Composite
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Families
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Proofs.Split

/-!
# Brackets of claspers

A clasper with nodes has one surgery bracket, the alternating sum of the surgeries along the sets of
its components.  It is, up to a sign, the bracket of the Y-graphs into which the components split.
So the brackets of the claspers with `k` nodes span the step `k` of the Y-filtration, which is
defined by those of `k` Y-graphs.

## Main results

* `FurtherTheory.SurgeryBracket.IsClasperBracket`: the bracket of a clasper.
* `FurtherTheory.SurgeryBracket.existsUnique_isClasperBracket`: there is exactly one.
* `FurtherTheory.SurgeryBracket.yFiltration_eq_span_isClasperBracket`: the Y-filtration.
-/

open Set Clasper FiniteTypeFoundations
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.SurgeryBracket

variable {g f : ℕ} {M₀ : LagrangianClass g f} {M : Cobordism g f} {P : M.InteriorPiece} {m : ℕ}
  {H : Fin m → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}

/-- `x` is the alternating sum of the surgeries on `M` along the sets of members of the family `H`
of disjoint connected claspers with nodes, which are the components of one clasper. -/
def IsClasperBracket (M₀ : LagrangianClass g f) {M : Cobordism g f} (P : M.InteriorPiece) {m : ℕ}
    (H : Fin m → GraphClasper P.space.orientation (∅ : Set P.space.carrier))
    (x : yGraphClass M₀ →₀ ℚ) : Prop :=
  ∃ (U : Fin m → Set P.space.carrier)
    (κ : ∀ i, Fin (H i).numEdges × Bool → ℝ × ℂ → P.space.carrier)
    (R : Finset (Fin m) → Cobordism g f) (W : Finset (Fin m) → yGraphClass M₀),
    (∀ i, IsConnected (H i).carrier ∧ (H i).IsAllowable ∧ (H i).IsSurgeryTube (U i) (κ i)) ∧
    Pairwise (fun i j => Disjoint (U i) (U j)) ∧
    (∀ p : Finset (Fin m), Quot.mk _ (R p) = (W p).1.1 ∧
      M.IsSurgeryAlong P (fun x : (Σ i : p, Fin (H i).numEdges × Bool) => κ x.1 x.2) (R p)) ∧
    x = ∑ p : Finset (Fin m), ((-1 : ℚ) ^ p.card) • Finsupp.single (W p) 1

/-- Surgery along some of the members of a family of disjoint connected claspers in a member of a
Y-equivalence class has a result, and this is a member. -/
theorem exists_isSurgeryAlong_yGraphClass (c : yGraphClass M₀) (hM : Quot.mk _ M = c.1.1)
    {U : Fin m → Set P.space.carrier} {κ : ∀ i, Fin (H i).numEdges × Bool → ℝ × ℂ → P.space.carrier}
    (hH : ∀ i, IsConnected (H i).carrier ∧ (H i).IsAllowable ∧ (H i).IsSurgeryTube (U i) (κ i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) (p : Finset (Fin m)) :
    ∃ (R : Cobordism g f) (d : yGraphClass M₀), Quot.mk _ R = d.1.1 ∧
      M.IsSurgeryAlong P (fun x : (Σ i : p, Fin (H i).numEdges × Bool) => κ x.1 x.2) R := by
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨R, hR⟩ := M.exists_isSurgeryAlong P (isFramedTubes_sigma (G := fun i : p => H i)
    (fun i => (hH i).2.2) fun i j hij => hd fun e => hij (Subtype.ext e))
  obtain ⟨S, V, θ, hS, hV, hall⟩ := exists_split (M := M) hH hd
  let q : Finset (Σ i, Fin (H i).numNodes) := Finset.univ.filter fun y => y.1 ∈ p
  have hq : (Finset.univ.filter fun i => ∀ a, (⟨i, a⟩ : Σ i, Fin (H i).numNodes) ∈ q) = p := by
    ext i
    have : Nonempty (Fin (H i).numNodes) := ⟨⟨0, (hH i).2.1.numNodes_pos (hH i).1.nonempty⟩⟩
    simp [q]
  obtain ⟨d, hd'⟩ := exists_yGraphClass c hM (ι := q) (fun y => hS y)
    (fun y z hyz => hV fun e => hyz (Subtype.ext e)) (hall q R (by rw [hq]; exact hR))
  exact ⟨R, d, hd', hR⟩

/-- **The bracket is determined by the clasper**: disjoint connected claspers with nodes in a member
of the class have exactly one bracket, whatever solid tori and results of surgeries are used. -/
theorem existsUnique_isClasperBracket (c : yGraphClass M₀) (hM : Quot.mk _ M = c.1.1)
    (hH : ∀ i, IsConnected (H i).carrier ∧ (H i).IsAllowable)
    (hd : Pairwise fun i j => Disjoint (H i).carrier (H j).carrier) :
    ∃! x, IsClasperBracket M₀ P H x := by
  obtain ⟨U, κ, hκ, hU, -⟩ := GraphClasper.exists_isSurgeryTube_disjoint H hd
  choose R W hR using exists_isSurgeryAlong_yGraphClass c hM
    (fun i => ⟨(hH i).1, (hH i).2, hκ i⟩) hU
  refine ⟨_, ⟨U, κ, R, W, fun i => ⟨(hH i).1, (hH i).2, hκ i⟩, hU, hR, rfl⟩, ?_⟩
  rintro _ ⟨U', κ', R', W', hH', hU', hR', rfl⟩
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show W' p = W p from Subtype.ext (Subtype.ext ((hR' p).1.symm.trans
    ((mk_eq_of_isSurgeryTube (fun i => (hH' i).2.2) hκ hU' hU p (hR' p).2 (hR p).2).trans
      (hR p).1)))]

/-- The surgery bracket is the bracket of the clasper whose components are the Y-graphs. -/
theorem isSurgeryBracket_iff {x : yGraphClass M₀ →₀ ℚ} :
    IsSurgeryBracket M₀ P H x ↔ (∀ i, (H i).IsYGraph) ∧ IsClasperBracket M₀ P H x := by
  constructor
  · rintro ⟨U, κ, R, W, hH, h⟩
    refine ⟨fun i => (hH i).1, U, κ, R, W, fun i => ?_, h⟩
    obtain ⟨⟨h1, -, h3, h4⟩, hκ⟩ := hH i
    exact ⟨h4, (GraphClasper.isAllowable_iff_of_isConnected h4).2 ⟨h3, by omega⟩, hκ⟩
  · rintro ⟨hY, U, κ, R, W, hH, h⟩
    exact ⟨U, κ, R, W, fun i => ⟨hY i, (hH i).2.2⟩, h⟩

/-- **The Y-filtration by claspers**: the step `k` is spanned by the brackets of the claspers with
`k` nodes in members of the class. -/
theorem yFiltration_eq_span_isClasperBracket (M₀ : LagrangianClass g f) (k : ℕ) :
    yFiltration M₀ k = Submodule.span ℚ {x | ∃ (c : yGraphClass M₀) (M : Cobordism g f)
      (_ : Quot.mk _ M = c.1.1) (P : M.InteriorPiece) (m : ℕ)
      (H : Fin m → GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
      ∑ i, (H i).numNodes = k ∧ IsClasperBracket M₀ P H x} := by
  rw [yFiltration_eq_span]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro x ⟨c, M, hM, P, G, hx⟩
    obtain ⟨hG, hx'⟩ := isSurgeryBracket_iff.1 hx
    exact ⟨c, M, hM, P, k, G, by simp [(hG _).1], hx'⟩
  · rintro _ ⟨c, M, hM, P, m, H, rfl, U, κ, R, W, hH, hU, hR, rfl⟩
    obtain ⟨S, V, θ, hS, hV, hall⟩ := exists_split (M := M) hH hU
    obtain ⟨G, hG⟩ := exists_isSurgeryBracket_of_blocks
      (fun i => (hH i).2.1.numNodes_pos (hH i).1.nonempty) hS hV (fun p => (hR p).1)
      fun q => hall q _ (hR _).2
    exact (Submodule.smul_mem_iff _ (pow_ne_zero _ (by norm_num))).1
      (Submodule.subset_span ⟨c, M, hM, P, G, hG⟩)

end FurtherTheory.SurgeryBracket

end
