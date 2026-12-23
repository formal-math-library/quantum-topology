import Canon.DefectTQFT.TrivialRT.Coordinates
import Canon.Lemmas.DefectTQFT.TrivialRT.Coordinates
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# A disc in a surface

A triangle with its faces in a surface and the circle of its edges.

## Main definitions

* `FurtherTheory.EulerExamples.disc σ c`: the disc (`c = 0`) and the circle of its edges (`c = 1`).
-/

open Finset DefectTQFT

universe u

noncomputable section

namespace FurtherTheory.EulerExamples

variable {k : Type u} [Field k] (σ : SurfaceLabel k)

/-- The triangle `012` with its faces in a surface (`c = 0`), or the circle of its edges (`c = 1`).
Each simplex is oriented by the increasing order of its vertices, so the circle does not carry the
orientation of the boundary: there the edge `02` has the opposite one. -/
def disc (c : ℕ) : StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) c where
  label s := if s ⊆ range 3 ∧ s.Nonempty ∧ s.card + c ≤ 3 then some ⟨2, σ⟩ else none
  label_empty := if_neg fun h => by simpa using h.2.1
  finite_faces := (range 3).powerset.finite_toSet.subset fun s hs => by
    by_contra h
    rw [Set.mem_ofPred_eq, if_neg fun h' => h (mem_powerset.2 h'.1)] at hs
    simp at hs
  isSome_of_subset s t hs hts ht := by
    split_ifs at hs with h
    · rw [if_pos ⟨hts.trans h.1, ht, (Nat.add_le_add_right (card_le_card hts) c).trans h.2.2⟩]
      rfl
    · simp at hs
  card_le s x hx := by
    split_ifs at hx with h
    obtain rfl := Option.some_inj.1 hx
    exact h.2.2
  orient _ := 1
  orient_eq_one _ _ := rfl

variable {σ} {c : ℕ}

theorem label_disc_eq {s : Finset ℕ} {x : Σ i, trivialRTLabels k PEmpty.{u + 2} i}
    (h : (disc σ c).label s = some x) :
    x = ⟨2, σ⟩ ∧ s ⊆ range 3 ∧ s.Nonempty ∧ s.card + c ≤ 3 := by
  simp only [disc] at h
  split_ifs at h with h₀
  exact ⟨(Option.some_inj.1 h).symm, h₀⟩

theorem label_disc {s : Finset ℕ} (h : s ⊆ range 3 ∧ s.Nonempty ∧ s.card + c ≤ 3) :
    (disc σ c).label s = some ⟨2, σ⟩ :=
  if_pos h

instance : IsEmpty (LineCell (disc σ c)) := ⟨fun e =>
  absurd (congrArg Sigma.fst (label_disc_eq e.label_eq).1) (by simp)⟩

variable (σ)

/-- The triangle. -/
def triangle : SurfaceCell (disc σ 0) :=
  .mk (range 3) σ (label_disc (by decide)) rfl

/-- The edge opposite to the vertex `i`. -/
def edge (i : Fin 3) : SurfaceCell (disc σ 1) :=
  .mk ((range 3).erase i) σ (label_disc (by revert i; decide)) (by revert i; decide)

theorem eq_triangle (t : SurfaceCell (disc σ 0)) : t = triangle σ :=
  SurfaceCell.ext_cell (eq_of_subset_of_card_le (label_disc_eq t.label_eq).2.1
    (show (range 3).card ≤ t.cell.card from (show t.cell.card = 3 from t.card_eq).ge))

theorem edge_bijective : Function.Bijective (edge σ) := by
  refine ⟨fun i j h => ?_, fun s => ?_⟩
  · have h' : (range 3).erase (i : ℕ) = (range 3).erase (j : ℕ) := congrArg SurfaceCell.cell h
    clear h
    revert i j
    decide
  · have h := (label_disc_eq s.label_eq).2.1
    have hc : s.cell.card = 2 := Nat.add_right_cancel s.card_eq
    obtain ⟨v, hv⟩ := card_eq_one.1 (by rw [card_sdiff_of_subset h, hc, card_range] :
      (range 3 \ s.cell).card = 1)
    have hv' : v ∈ range 3 := (mem_sdiff.1 (hv ▸ mem_singleton_self v)).1
    refine ⟨⟨v, mem_range.1 hv'⟩, SurfaceCell.ext_cell ?_⟩
    change (range 3).erase v = s.cell
    rw [erase_eq, ← hv, Finset.sdiff_sdiff_eq_self h]

/-- Basis indices on the boundary. -/
abbrev CircleColouring : Type (u + 1) :=
  (∀ s : SurfaceCell (disc σ 1), Fin s.label.rank) × ∀ p : LineCell (disc σ 1), Fin p.label.rank

theorem colouring_bijective : Function.Bijective
    fun (a : CircleColouring σ) (i : Fin 3) => (a.1 (edge σ i) : Fin σ.rank) := by
  let e := Equiv.ofBijective _ (edge_bijective σ)
  refine ⟨fun a b h => Prod.ext (funext fun s => ?_) (Subsingleton.elim _ _), fun r => ?_⟩
  · obtain ⟨i, rfl⟩ := (edge_bijective σ).2 s
    exact congrFun h i
  · exact ⟨(e.piCongrLeft (fun s => Fin s.label.rank) r, isEmptyElim), funext fun i =>
      e.piCongrLeft_apply_apply (fun s => Fin s.label.rank) r i⟩

/-- A sum over the basis indices on the boundary gives back a trilinear map. -/
theorem sum_coord_disc (T : MultilinearMap k (fun _ : Fin 3 => σ.carrier) k)
    (x : Fin 3 → σ.carrier) [Fintype (CircleColouring σ)] :
    ∑ a : CircleColouring σ, T (fun i => σ.vec (a.1 (edge σ i))) *
      ∏ i, σ.coord (a.1 (edge σ i)) (x i) = T x := by
  have hx : x = fun i => ∑ j : Fin σ.rank, σ.coord j (x i) • σ.vec j := funext fun i => by
    rw [Fin.sum_univ_eq_sum_range fun j => σ.coord j (x i) • σ.vec j]
    exact (σ.toSurfaceAlgebra.sum_coord_smul_vec (x i)).symm
  conv_rhs => rw [hx, MultilinearMap.map_sum]
  refine Fintype.sum_bijective _ (colouring_bijective σ) _ _ fun a => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]

/-- The counit of a product of three vectors after the multiplication with `z`. -/
def productForm (z : σ.carrier) : MultilinearMap k (fun _ : Fin 3 => σ.carrier) k :=
  (σ.frobenius.counit ∘ₗ LinearMap.mulLeft k z).compMultilinearMap
    (MultilinearMap.mkPiAlgebraFin k 3 σ.carrier)

theorem productForm_apply (z : σ.carrier) (x : Fin 3 → σ.carrier) :
    productForm σ z x = σ.frobenius.counit (z * (x 0 * x 1 * x 2)) := by
  simp only [productForm, LinearMap.compMultilinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_cons,
    List.prod_cons, List.prod_nil, mul_one]
  exact congrArg (fun y => σ.frobenius.counit (z * y)) (mul_assoc _ _ _).symm

/-- A sum over the simplices of the disc. -/
theorem finsum_disc (t : SurfaceCell (disc σ 0)) (w : Finset ℕ → ℤ) :
    ∑ᶠ s : {s // (∃ τ, (disc σ 0).label s = some ⟨2, τ⟩) ∧
      ∃ t' : SurfaceCell (disc σ 0), SurfaceJoined (disc σ 0) ∅ t t' ∧ s ⊆ t'.cell}, w s =
      ∑ s ∈ (range 3).powerset.erase ∅, w s := by
  have h : ∀ s, ((∃ τ, (disc σ 0).label s = some ⟨2, τ⟩) ∧
      ∃ t' : SurfaceCell (disc σ 0), SurfaceJoined (disc σ 0) ∅ t t' ∧ s ⊆ t'.cell) ↔
        s ∈ (range 3).powerset.erase ∅ := fun s => by
    refine ⟨fun ⟨⟨τ, hτ⟩, _⟩ => ?_, fun hs => ?_⟩
    · obtain ⟨-, h, h', -⟩ := label_disc_eq hτ
      exact mem_erase.2 ⟨h'.ne_empty, mem_powerset.2 h⟩
    · have hs' := mem_powerset.1 (mem_erase.1 hs).2
      exact ⟨⟨σ, label_disc ⟨hs', nonempty_iff_ne_empty.2 (mem_erase.1 hs).1, card_le_card hs'⟩⟩, t,
        .refl, by rw [eq_triangle σ t]; exact hs'⟩
  refine (finsum_set_coe_eq_finsum_mem (f := w) {s | (∃ τ, (disc σ 0).label s = some ⟨2, τ⟩) ∧
    ∃ t' : SurfaceCell (disc σ 0), SurfaceJoined (disc σ 0) ∅ t t' ∧ s ⊆ t'.cell}).trans ?_
  rw [show {s | (∃ τ, (disc σ 0).label s = some ⟨2, τ⟩) ∧
      ∃ t' : SurfaceCell (disc σ 0), SurfaceJoined (disc σ 0) ∅ t t' ∧ s ⊆ t'.cell} =
        ((range 3).powerset.erase ∅ : Finset (Finset ℕ)) from Set.ext h, finsum_mem_coe_finset]

end FurtherTheory.EulerExamples
