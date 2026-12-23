import Canon.Jacobi.GaussianIntegral
import Canon.Lemmas.Jacobi.ConnSum
import Canon.Lemmas.Jacobi.Wheeling.StrutGlue
import Canon.Lemmas.LMO.GlueGraft
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Sym.Sym2

/-!
# Gluing through struts as a sum over pairings of the legs

A pairing of the legs of a graph is an involution of the legs; the legs that it fixes stay free.
Gluing all legs of a graph through struts weighted by a matrix is the sum, over the pairings
without free legs, of the graph glued along the pairing times the product, over the pairs, of
minus the symmetrised entries of the matrix.

## Main definitions and results

* `Jacobi.GaussianParts.LegPairs`: the involutions of the legs.
* `Jacobi.GaussianParts.pairWeight`: the product of the weights of the pairs.
* `Jacobi.GaussianParts.closeUp`: gluing along a pairing without free legs.
* `Jacobi.GaussianParts.glueThroughStruts_eq_sum`: the expansion.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

/-- A pairing of some of the legs: an involution, whose fixed legs stay free. -/
abbrev LegPairs (L : Type*) : Type _ := {m : L → L // ∀ l, m (m l) = l}

section combinatorics

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The pairs of a map of the legs: the two-element sets of a moved leg and its image. -/
def movedPairs (m : L → L) : Finset (Sym2 L) :=
  (Finset.univ.filter fun l => m l ≠ l).image fun l => s(l, m l)

/-- The product of the weights of the pairs of a map of the legs. -/
def pairWeight {k : Type*} [CommMonoid k] (w : Sym2 L → k) (m : L → L) : k :=
  ∏ z ∈ movedPairs m, w z

/-- A moved leg and its image form a moved pair. -/
theorem mk_mem_movedPairs {m : L → L} {l : L} (h : m l ≠ l) : s(l, m l) ∈ movedPairs m :=
  Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩, rfl⟩

/-- The representative of a pair of an involution is moved to the other leg of the pair. -/
theorem eq_mk_out_of_mem (m : LegPairs L) {z : Sym2 L} (hz : z ∈ movedPairs m.1) :
    s(z.out.1, m.1 z.out.1) = z ∧ m.1 z.out.1 ≠ z.out.1 := by
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hz
  rw [Finset.mem_filter] at hl
  rcases Sym2.mem_iff.mp (Sym2.out_fst_mem s(l, m.1 l)) with h | h <;> rw [h]
  · exact ⟨rfl, hl.2⟩
  · rw [m.2]
    exact ⟨Sym2.eq_swap, hl.2.symm⟩

/-- The two ends of the pairs of an involution are the legs that it moves. -/
def pairEnds (m : LegPairs L) : movedPairs m.1 × Bool ≃ {l : L // m.1 l ≠ l} where
  toFun x :=
    ⟨cond x.2 (m.1 x.1.1.out.1) x.1.1.out.1, by
      obtain ⟨-, h⟩ := eq_mk_out_of_mem m x.1.2
      cases x.2
      · exact h
      · simpa [m.2] using h.symm⟩
  invFun l :=
    (⟨s(l.1, m.1 l.1), mk_mem_movedPairs l.2⟩, decide (s(l.1, m.1 l.1).out.1 ≠ l.1))
  left_inv := by
    rintro ⟨⟨z, hz⟩, b⟩
    obtain ⟨h1, h2⟩ := eq_mk_out_of_mem m hz
    cases b
    · refine Prod.ext (Subtype.ext h1) ?_
      simp [h1]
    · have e : s(m.1 z.out.1, m.1 (m.1 z.out.1)) = z := by
        rw [m.2, Sym2.eq_swap]
        exact h1
      refine Prod.ext (Subtype.ext e) ?_
      simp [e, h2.symm]
  right_inv := by
    rintro ⟨l, hl⟩
    refine Subtype.ext ?_
    rcases Sym2.mem_iff.mp (Sym2.out_fst_mem s(l, m.1 l)) with h | h
    · simp [h]
    · simp [h, hl, m.2]

/-- The two ends of a moved pair are images of each other. -/
theorem pairEnds_not (m : LegPairs L) (z : movedPairs m.1) (b : Bool) :
    (pairEnds m (z, !b)).1 = m.1 (pairEnds m (z, b)).1 := by
  cases b
  · rfl
  · exact (m.2 _).symm

end combinatorics

/-- The weight of a pair of legs for a matrix on their colours: the symmetrised entry. -/
def symEntry {k : Type*} [Field k] {ι L : Type*} (B : Matrix ι ι k) (col : L → ι) : Sym2 L → k :=
  Sym2.lift ⟨fun a b => (B (col a) (col b) + B (col b) (col a)) / 2,
    fun _ _ => congrArg (· / (2 : k)) (add_comm _ _)⟩

/-- For a symmetric matrix the entry at a pair is the entry at its two colours. -/
theorem symEntry_mk {k : Type*} [Field k] [CharZero k] {ι L : Type*} {B : Matrix ι ι k}
    (hB : B.IsSymm) (col : L → ι) (a b : L) :
    symEntry B col s(a, b) = B (col a) (col b) := by
  rw [symEntry, Sym2.lift_mk]
  change (B (col a) (col b) + B (col b) (col a)) / 2 = _
  rw [hB.apply (col a) (col b), ← two_mul]
  exact mul_div_cancel_left₀ _ two_ne_zero

section closeUp

variable {k : Type*} [CommRing k] {L : Type*} [Fintype L] [DecidableEq L]

/-- Gluing along a pairing without free legs, with values in the graphs without legs; zero for a
pairing with a free leg. -/
def closeUp (m : LegPairs L) : Space k L →ₗ[k] Space k Empty :=
  if h : ∀ l, m.1 l ≠ l then
    haveI : IsEmpty {l // m.1 l = l} := ⟨fun l => h l.1 l.2⟩
    (Space.relabelLegs k (Equiv.equivOfIsEmpty {l // m.1 l = l} Empty)).comp
      (Space.contract k 0 m.1 m.2)
  else 0

/-- Closing up along a pairing without free legs is contracting along it. -/
theorem closeUp_of_ne (m : LegPairs L) [IsEmpty {l : L // m.1 l = l}] (x : Space k L) :
    closeUp m x = Space.relabelLegs k (Equiv.equivOfIsEmpty {l // m.1 l = l} Empty)
      (Space.contract k 0 m.1 m.2 x) := by
  rw [closeUp, dif_pos fun l hl => IsEmpty.false (⟨l, hl⟩ : {l : L // m.1 l = l})]
  rfl

/-- Closing up along a pairing with a free leg is zero. -/
theorem closeUp_of_fixed (m : LegPairs L) {l : L} (hl : m.1 l = l) :
    closeUp (k := k) m = 0 :=
  dif_neg fun h => h l hl

end closeUp

section expansion

variable {k : Type*} [Field k] [CharZero k] {p : ℕ} {L : Type} [Fintype L] [DecidableEq L]

/-- The pairing of the legs given by a bijection with the ends of struts. -/
def strutLegPairs {N : ℕ} (e : Fin N × Bool ≃ L) : LegPairs L :=
  ⟨fun l => e (flipEnds (e.symm l)), fun l => by simp [flipEnds_flipEnds]⟩

omit [Fintype L] [DecidableEq L] in
/-- The pairing by struts has no free leg. -/
theorem strutLegPairs_ne {N : ℕ} (e : Fin N × Bool ≃ L) (l : L) :
    (strutLegPairs e).1 l ≠ l := fun h =>
  (isEmpty_fixed_flipEnds N).false ⟨e.symm l, e.injective (h.trans (e.apply_symm_apply l).symm)⟩

/-- The symmetries of the ends of `N` struts. -/
def strutSymmetry {N : ℕ} (σ : Equiv.Perm (Fin N) × (Fin N → Bool)) :
    Fin N × Bool ≃ Fin N × Bool where
  toFun x := (σ.1 x.1, xor (σ.2 x.1) x.2)
  invFun x := (σ.1.symm x.1, xor (σ.2 (σ.1.symm x.1)) x.2)
  left_inv x := by simp
  right_inv x := by simp

omit [CharZero k] in
/-- Closing up along the pairing by struts is joining the ends. -/
theorem closeUp_strutLegPairs {N : ℕ} (e : Fin N × Bool ≃ L) (x : Space k L) :
    closeUp (strutLegPairs e) x = joinEnds N (Space.relabelLegs k e.symm x) := by
  have : IsEmpty {l : L // (strutLegPairs e).1 l = l} := ⟨fun l => strutLegPairs_ne e l.1 l.2⟩
  rw [closeUp_of_ne, joinEnds, LinearMap.comp_apply,
    Space.contract_relabelLegs k 0 e.symm (strutLegPairs e).2 flipEnds_flipEnds
      (fun l => by simp [strutLegPairs]), Space.relabelLegs_relabelLegs]
  exact LinearMap.congr_fun (congrArg (Space.relabelLegs k) (Subsingleton.elim _ _)) _

omit [CharZero k] in
/-- The weights of the bijections with the ends of struts that give one pairing. -/
theorem sum_fibre_strutLegPairs {N : ℕ} (A : Matrix (Colour p) (Colour p) k) (col : L → Colour p)
    (e₀ : Fin N × Bool ≃ L) :
    ∑ e ∈ Finset.univ.filter (fun e : Fin N × Bool ≃ L => strutLegPairs e = strutLegPairs e₀),
        ∏ j, A (col (e (j, false))) (col (e (j, true))) =
      (N.factorial : k) * ∏ j, (A (col (e₀ (j, false))) (col (e₀ (j, true))) +
        A (col (e₀ (j, true))) (col (e₀ (j, false)))) := by
  have h : ∑ σ : Equiv.Perm (Fin N) × (Fin N → Bool),
      ∏ j, A (col (e₀ (σ.1 j, σ.2 j))) (col (e₀ (σ.1 j, !σ.2 j))) =
    ∑ e ∈ Finset.univ.filter (fun e : Fin N × Bool ≃ L => strutLegPairs e = strutLegPairs e₀),
      ∏ j, A (col (e (j, false))) (col (e (j, true))) := by
    refine Finset.sum_bij (fun σ _ => (strutSymmetry σ).trans e₀) (fun σ _ => ?_)
      (fun σ _ τ _ hστ => ?_) (fun e he => ?_) (fun σ _ => ?_)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (funext fun l => ?_)⟩
      simp [strutLegPairs, strutSymmetry, flipEnds]
    · have h' := fun j => congrArg (fun f : Fin N × Bool ≃ L => e₀.symm (f (j, false))) hστ
      simp [strutSymmetry, Prod.ext_iff] at h'
      exact Prod.ext (Equiv.ext fun j => (h' j).1) (funext fun j => (h' j).2)
    · set σ : Fin N × Bool ≃ Fin N × Bool := e.trans e₀.symm with hσ
      have hc : ∀ x, σ (flipEnds x) = flipEnds (σ x) := fun x => by
        have := congrFun (congrArg Subtype.val (Finset.mem_filter.mp he).2) (e x)
        simp only [strutLegPairs, Equiv.symm_apply_apply] at this
        simp [hσ, this]
      have hτ : Function.Bijective fun j => (σ (j, false)).1 := by
        refine Finite.injective_iff_bijective.mp fun i j hij => ?_
        by_cases hb : (σ (i, false)).2 = (σ (j, false)).2
        · exact congrArg Prod.fst (σ.injective (Prod.ext hij hb))
        · have : σ (i, false) = flipEnds (σ (j, false)) :=
            Prod.ext hij (by simpa [flipEnds] using Bool.eq_not.mpr hb)
          rw [← hc] at this
          exact congrArg Prod.fst (σ.injective this)
      refine ⟨(Equiv.ofBijective _ hτ, fun j => (σ (j, false)).2), Finset.mem_univ _,
        Equiv.ext fun x => ?_⟩
      obtain ⟨j, b⟩ := x
      have h1 : σ (j, b) = ((σ (j, false)).1, xor (σ (j, false)).2 b) := by
        cases b
        · simp
        · have := hc (j, false)
          simpa [flipEnds] using this
      change e₀ (_, _) = e (j, b)
      rw [← e₀.eq_symm_apply]
      exact h1.symm
    · simp [strutSymmetry]
  rw [← h, Fintype.sum_prod_type]
  have hτ : ∀ τ : Equiv.Perm (Fin N),
      ∑ s : Fin N → Bool, ∏ j, A (col (e₀ (τ j, s j))) (col (e₀ (τ j, !s j))) =
      ∏ j, (A (col (e₀ (j, false))) (col (e₀ (j, true))) +
        A (col (e₀ (j, true))) (col (e₀ (j, false)))) := fun τ => by
    rw [← Fintype.prod_sum fun j b => A (col (e₀ (τ j, b))) (col (e₀ (τ j, !b)))]
    refine Eq.trans (Finset.prod_congr rfl fun j _ => ?_)
      (Equiv.prod_comp τ fun j => A (col (e₀ (j, false))) (col (e₀ (j, true))) +
        A (col (e₀ (j, true))) (col (e₀ (j, false))))
    simp [add_comm]
  simp only [hτ]
  simp [Fintype.card_perm]

/-- **Gluing through struts is the sum over the pairings of all legs** of the glued graphs, each
pair weighted by minus the symmetrised entry of the matrix. -/
theorem glueThroughStruts_eq_sum (A : Matrix (Colour p) (Colour p) k) (col : L → Colour p)
    (x : Space k L) :
    glueThroughStruts A col x =
      ∑ m : LegPairs L, pairWeight (symEntry (-A) col) m.1 • closeUp m x := by
  classical
  set N := Fintype.card L / 2 with hN
  rw [glueThroughStruts, LinearMap.smul_apply, LinearMap.sum_apply, ← hN]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, ← closeUp_strutLegPairs]
  rw [← Finset.sum_fiberwise Finset.univ strutLegPairs, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2], ← Finset.sum_smul,
    smul_smul]
  by_cases hm : ∀ l, m.1 l ≠ l
  swap
  · obtain ⟨l, hl⟩ := not_forall_not.mp hm
    simp [closeUp_of_fixed m hl]
  congr 1
  have hcard : Fintype.card (movedPairs m.1) = N := by
    have h1 := Fintype.card_congr ((pairEnds m).trans (Equiv.subtypeUnivEquiv hm))
    rw [Fintype.card_prod, Fintype.card_bool] at h1
    omega
  let ι : Fin N ≃ movedPairs m.1 := (Fintype.equivFinOfCardEq hcard).symm
  let e₀ : Fin N × Bool ≃ L := (Equiv.prodCongr ι (Equiv.refl Bool)).trans
    ((pairEnds m).trans (Equiv.subtypeUnivEquiv hm))
  have h0 : strutLegPairs e₀ = m := Subtype.ext (funext fun l => by
    obtain ⟨⟨j, b⟩, rfl⟩ := e₀.surjective l
    simp only [strutLegPairs, Equiv.symm_apply_apply, flipEnds]
    exact pairEnds_not m (ι j) b)
  rw [← h0, sum_fibre_strutLegPairs A col e₀, h0]
  have hw : pairWeight (symEntry (-A) col) m.1 =
      ∏ j, symEntry (-A) col s(e₀ (j, false), e₀ (j, true)) := by
    rw [pairWeight, ← Finset.prod_coe_sort, ← Equiv.prod_comp ι]
    exact Finset.prod_congr rfl fun j _ =>
      congrArg _ (eq_mk_out_of_mem m (ι j).2).1.symm
  have hfac : ∀ a b : L, A (col a) (col b) + A (col b) (col a) =
      -2 * symEntry (-A) col s(a, b) := fun a b => by
    simp [symEntry]
    ring
  rw [hw]
  simp only [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    inv_pow]
  field_simp
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr N.factorial_ne_zero)

end expansion

end GaussianParts

end Jacobi

end
