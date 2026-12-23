/-
Cycle steps along whose sides the first web runs backwards or not at all.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepEuler
import Canon.Lemmas.LinkPoly.FoamEvaluation.FarColours

/-!
# Cycle steps that fill up the sides

Along the sides of the cycle of such a step the first web runs backwards or not at all, and by no
more than the thickness of the membrane.  Then a colouring of the first web and a set of pigments
for the membrane are those of exactly one colouring of the step if and only if the pigments along
the sides are among them.  The pairs parted at a leg follow from the changes of the flows along the
sides, so the squares of the weights are explicit products, the same for the step read backwards.

* `GlFoam.exists_pigmentStep`: the colouring of the second web.
* `GlFoam.mem_of_pigmentFlow_ne_zero`: the pigments along the sides are among those of the membrane.
* `GlFoam.turnFlow_rev`: the legs of the step read backwards.
* `GlFoam.IsCycleStep.exists_colouring_of_mem`: the colouring with given pigments of the membrane.
* `GlFoam.IsCycleStep.exists_colouring_of_top`: that from the second web.
* `GlFoam.IsCycleStep.squareWeight_sq`: the numbers of the squares by the pigments of the membrane.
* `GlFoam.IsCycleStep.transferWeight_mul_sq`: the square of the weights there and back.
-/

namespace GlFoam

open Triangulation

variable {n : ℕ} [NeZero n] {N : ℕ} {Γ Γ' : PlaneWeb} {m : ℕ} {P : Fin n → ℝ × ℝ}

/-- Turning round a cycle balances at every point. -/
theorem sum_polygonTurns {X : Finset (ℝ × ℝ)} (hX : ∀ j, P j ∈ X) (p : ℝ × ℝ) :
    ∑ q ∈ X, polygonTurns P p q = 0 := by
  classical
  simp only [polygonTurns]
  rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib, ite_and, Finset.sum_ite_eq, hX, if_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  exact sub_eq_zero.2 (Equiv.sum_comp (Equiv.addRight (1 : Fin n))
    fun j => if P j = p then (1 : ℤ) else 0).symm

variable {γ : Fin Γ.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}
  {S : Finset (Fin N)}

/-- **The filled web is coloured.**  If the first web runs backwards or not at all along the sides
of the cycle and the pigments there are among the `m` of `S`, one colouring of the second web
differs from that of the first by `S` round the cycle. -/
theorem exists_pigmentStep (hP : Function.Injective P) (hn : 3 ≤ n)
    (hflow : ∀ p q, Γ'.netFlow p q = Γ.netFlow p q + (m : ℤ) * polygonTurns P p q)
    (hγ : Γ.IsColouring γ) (hS : S.card = m)
    (hle : ∀ k, Γ.netFlow (P k) (P (k + 1)) ≤ 0)
    (hmem : ∀ k i, Γ.pigmentFlow γ i (P k) (P (k + 1)) ≠ 0 → i ∈ S) :
    ∃ γ' : Fin Γ'.numEdges → Finset (Fin N), Γ'.IsColouring γ' ∧ IsPigmentStep γ γ' S P := by
  classical
  let x : Fin N → ℝ × ℝ → ℝ × ℝ → ℤ := fun i p q =>
    Γ.pigmentFlow γ i p q + if i ∈ S then polygonTurns P p q else 0
  have hswap : ∀ p q, polygonTurns P q p = -polygonTurns P p q := fun p q => by
    simp only [polygonTurns, ← Finset.sum_neg_distrib, neg_sub]
  have hxswap : ∀ i p q, x i q p = -x i p q := fun i p q => by
    simp only [x, Γ.pigmentFlow_swap γ i p q, hswap p q]
    by_cases hi : i ∈ S <;> simp [hi]; exact add_comm _ _
  have hside : ∀ k i, x i (P k) (P (k + 1)) = 0 ∨ x i (P k) (P (k + 1)) = 1 := fun k i => by
    have hsum := Γ.sum_pigmentFlow γ hγ.1 (P k) (P (k + 1))
    have hnp : ∀ j, Γ.pigmentFlow γ j (P k) (P (k + 1)) = 0 ∨
        Γ.pigmentFlow γ j (P k) (P (k + 1)) = -1 := by
      rcases Γ.pigmentFlow_sign γ (P k) (P (k + 1)) with h | h
      · intro j
        refine Or.inl ((Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
          (f := fun j => Γ.pigmentFlow γ j (P k) (P (k + 1))) fun j _ => by
          rcases h j with h | h <;> omega).1 ?_ j (Finset.mem_univ j))
        have := Finset.sum_nonneg (s := Finset.univ) (f := fun j =>
          Γ.pigmentFlow γ j (P k) (P (k + 1))) fun j _ => by rcases h j with h | h <;> omega
        have := hle k
        omega
      · exact h
    simp only [x, polygonTurns_side hP hn]
    rcases hnp i with h | h
    · by_cases hi : i ∈ S <;> simp [h, hi]
    · simp [h, hmem k i (by omega)]
  have hsign : ∀ p q, (∀ i, x i p q = 0 ∨ x i p q = 1) ∨ ∀ i, x i p q = 0 ∨ x i p q = -1 := by
    intro p q
    by_cases hf : ∃ k, P k = p ∧ P (k + 1) = q
    · obtain ⟨k, rfl, rfl⟩ := hf
      exact Or.inl (hside k)
    by_cases hb : ∃ k, P k = q ∧ P (k + 1) = p
    · obtain ⟨k, rfl, rfl⟩ := hb
      refine Or.inr fun i => ?_
      rw [hxswap]
      rcases hside k i with h | h <;> simp [h]
    simp only [not_exists] at hf hb
    have h0 : polygonTurns P p q = 0 := Finset.sum_eq_zero fun k _ => by simp [hf k, hb k]
    simp only [x, h0, ite_self, add_zero]
    exact Γ.pigmentFlow_sign γ p q
  set X := Γ.points ∪ Γ'.points ∪ Finset.univ.image P
  have hX : ∀ e, Γ.tail e ∈ X ∧ Γ.head e ∈ X := fun e => by simp [X, PlaneWeb.points]
  have hX' : ∀ e, Γ'.tail e ∈ X ∧ Γ'.head e ∈ X := fun e => by simp [X, PlaneWeb.points]
  obtain ⟨γ', hγ', hflows⟩ := Γ'.exists_colouring_of_flows (x := x) hxswap hsign (fun p q => by
    simp [x, Finset.sum_add_distrib, Γ.sum_pigmentFlow γ hγ.1, hS, hflow p q]) hX' fun i p => by
    simp only [x, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
      sum_polygonTurns (P := P) (X := X) (by simp [X]), ite_self, add_zero,
      Γ.sum_pigmentFlow_out γ i p hX]
    exact hγ.sum_out_sub_in p i
  exact ⟨γ', hγ', hflows⟩

/-- Pigments that run backwards along a side which the second web does not pass backwards are
those of the membrane. -/
theorem mem_of_pigmentFlow_ne_zero (hγ : Γ.IsColouring γ) (hγ' : Γ'.IsColouring γ')
    (hstep : IsPigmentStep γ γ' S P) {k : Fin n}
    (hle : Γ.netFlow (P k) (P (k + 1)) ≤ 0) (hle' : 0 ≤ Γ'.netFlow (P k) (P (k + 1))) {i : Fin N}
    (hi : Γ.pigmentFlow γ i (P k) (P (k + 1)) ≠ 0) : i ∈ S := by
  by_contra hiS
  have e := hstep i (P k) (P (k + 1))
  rw [if_neg hiS, add_zero] at e
  have key : ∀ {Δ : PlaneWeb} {δ : Fin Δ.numEdges → Finset (Fin N)}, Δ.IsColouring δ →
      ∀ {p q}, Δ.pigmentFlow δ i p q ≠ 0 →
        (0 < Δ.netFlow p q ↔ 0 < Δ.pigmentFlow δ i p q) ∧ Δ.netFlow p q ≠ 0 := by
    intro Δ δ hδ p q hne
    have hsum := Δ.sum_pigmentFlow δ hδ.1 p q
    rcases Δ.pigmentFlow_sign δ p q with h | h
    · have hs := Finset.single_le_sum (f := fun j => Δ.pigmentFlow δ j p q)
        (fun j _ => by rcases h j with h | h <;> omega) (Finset.mem_univ i)
      rcases h i with h | h <;> omega
    · have hs := Finset.single_le_sum (f := fun j => -Δ.pigmentFlow δ j p q)
        (fun j _ => by rcases h j with h | h <;> omega) (Finset.mem_univ i)
      simp only [Finset.sum_neg_distrib] at hs
      rcases h i with h | h <;> omega
  have h₁ := key hγ hi
  have h₂ := key hγ' (e ▸ hi)
  omega

/-- **Legs backwards.**  Read backwards the changes at a point are those forwards. -/
theorem turnFlow_rev (hP : Function.Injective P) (hn : 3 ≤ n) (hstep : IsPigmentStep γ γ' S P)
    (i : Fin N) (k : Fin n) :
    turnFlow Γ' γ' (P ∘ Fin.rev) i k = turnFlow Γ γ P i k.rev := by
  have hrev : ∀ j : Fin n, (j + 1).rev = j.rev - 1 ∧ (j - 1).rev = j.rev + 1 := fun j =>
    ⟨by rw [eq_sub_iff_add_eq, rev_add_one_add_one], by
      rw [← rev_add_one_add_one (j - 1), sub_add_cancel]⟩
  simp only [turnFlow, Function.comp_apply, hrev]
  have e₁ := hstep i (P k.rev) (P (k.rev + 1))
  have e₂ := hstep i (P (k.rev - 1)) (P (k.rev - 1 + 1))
  rw [polygonTurns_side hP hn] at e₁ e₂
  rw [sub_add_cancel] at e₂
  rw [Γ'.pigmentFlow_swap γ' i (P k.rev) (P (k.rev + 1)),
    Γ'.pigmentFlow_swap γ' i (P (k.rev - 1)) (P k.rev)]
  split_ifs at e₁ e₂ <;> omega

/-- The legs of the second web are those of the first. -/
theorem turnFlow_step (hP : Function.Injective P) (hn : 3 ≤ n) (hstep : IsPigmentStep γ γ' S P)
    (i : Fin N) (k : Fin n) : turnFlow Γ' γ' P i k = turnFlow Γ γ P i k := by
  simp only [turnFlow]
  have e₁ := hstep i (P k) (P (k + 1))
  have e₂ := hstep i (P (k - 1)) (P (k - 1 + 1))
  rw [polygonTurns_side hP hn] at e₁ e₂
  rw [sub_add_cancel] at e₂
  omega

/-- Turning round the reversed cycle. -/
theorem polygonTurns_rev (p q : ℝ × ℝ) :
    polygonTurns (P ∘ Fin.rev) p q = -polygonTurns P p q := by
  classical
  simp only [polygonTurns, Function.comp_apply, ← Finset.sum_neg_distrib, neg_sub]
  refine Fintype.sum_equiv ((Equiv.addRight (1 : Fin n)).trans Fin.revPerm) _ _ fun k => ?_
  simp only [Equiv.trans_apply, Equiv.coe_addRight, Fin.revPerm_apply, rev_add_one_add_one]
  congr 1 <;> exact if_congr and_comm rfl rfl

/-- A change of the pigments round a cycle read backwards. -/
theorem IsPigmentStep.rev (h : IsPigmentStep γ γ' S P) :
    IsPigmentStep γ' γ S (P ∘ Fin.rev) := fun i p q => by
  rw [h i p q, polygonTurns_rev]
  by_cases hi : i ∈ S <;> simp [hi]

namespace IsCycleStep

variable {left : Bool} (h : IsCycleStep Γ Γ' m P left)
  (D D' : MvPolynomial.symmetricSubalgebra (Fin m) ℤ)

open Classical in
/-- **Colourings from the first web and the membrane.** -/
theorem exists_colouring_of_mem (hγ : Γ.IsColouring γ) (hS : S.card = m)
    (hle : ∀ k, Γ.netFlow (P k) (P (k + 1)) ≤ 0)
    (hmem : ∀ k i, Γ.pigmentFlow γ i (P k) (P (k + 1)) ≠ 0 → i ∈ S) :
    ∃ c : Colouring N h.foam, (h.slab D).bottomPigments c = γ ∧ c.1 h.membraneFacet = S := by
  obtain ⟨γ', hγ', hstep⟩ := exists_pigmentStep (Γ' := Γ') h.injective h.three_le (fun p q => by
    rw [h.step p q, polygonTurns, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole])
    hγ hS hle hmem
  obtain ⟨c, hb, -, hc⟩ := h.exists_colouring D hγ hγ' hS hstep
  exact ⟨c, hb, hc⟩

/-- The first web and the membrane determine the colouring. -/
theorem colouring_eq_of_bottom {c c' : Colouring N h.foam}
    (hb : (h.slab D).bottomPigments c = (h.slab D).bottomPigments c')
    (hS : c.1 h.membraneFacet = c'.1 h.membraneFacet) : c = c' :=
  h.colouring_ext D hb (exchanged_colouring_unique (h.isPigmentStep D c)
    (hb ▸ hS ▸ h.isPigmentStep D c'))

open Classical in
/-- **Colourings from the second web and the membrane.** -/
theorem exists_colouring_of_top {γ' : Fin Γ'.numEdges → Finset (Fin N)} (hγ' : Γ'.IsColouring γ')
    (hS : S.card = m) (hle : ∀ k, 0 ≤ Γ'.netFlow (P k) (P (k + 1)))
    (hmem : ∀ k i, Γ'.pigmentFlow γ' i (P k) (P (k + 1)) ≠ 0 → i ∈ S) :
    ∃ c : Colouring N h.foam, (h.slab D).topPigments c = γ' ∧ c.1 h.membraneFacet = S := by
  have hswap : ∀ k, Γ'.netFlow ((P ∘ Fin.rev) k) ((P ∘ Fin.rev) (k + 1)) =
        -Γ'.netFlow (P (k + 1).rev) (P ((k + 1).rev + 1)) ∧
      ∀ i, Γ'.pigmentFlow γ' i ((P ∘ Fin.rev) k) ((P ∘ Fin.rev) (k + 1)) =
        -Γ'.pigmentFlow γ' i (P (k + 1).rev) (P ((k + 1).rev + 1)) := fun k => by
    rw [rev_add_one_add_one]
    exact ⟨by simp [PlaneWeb.netFlow], fun i => Γ'.pigmentFlow_swap γ' i _ _⟩
  obtain ⟨γ, hγ, hstep⟩ := exists_pigmentStep (Γ := Γ') (Γ' := Γ) h.symm.injective h.three_le
    (fun p q => by
      rw [h.symm.step p q, polygonTurns, Finset.sum_sub_distrib, Finset.sum_boole,
        Finset.sum_boole]) hγ' hS
    (fun k => by
      rw [(hswap k).1]
      exact neg_nonpos.2 (hle _))
    fun k i hi => hmem (k + 1).rev i (by
      rw [(hswap k).2] at hi
      omega)
  have hback : IsPigmentStep γ γ' S P := fun i p q => by
    rw [hstep i p q, polygonTurns_rev]
    by_cases hi : i ∈ S <;> simp [hi]
  obtain ⟨c, -, ht, hc⟩ := h.exists_colouring D hγ hγ' hS hback
  exact ⟨c, ht, hc⟩

/-- **The number of a colouring, squared, as a product over the membrane and the other
pigments.** -/
theorem squareWeight_sq (c : Colouring N h.foam) :
    c.squareWeight ^ 2 = (∏ s ∈ c.1 h.membraneFacet, ∏ j ∈ (c.1 h.membraneFacet)ᶜ,
      LinkPoly.FoamEvaluation.diagonal ℤ s j ^
        (-eulerChar (h.slab D).vertex (c.bichrome s j))) ^ 2 := by
  classical
  set S₀ := c.1 h.membraneFacet with hS₀
  set g : Fin N → Fin N → FractionRing (MvPolynomial (Fin N) ℤ) := fun a b =>
    (LinkPoly.FoamEvaluation.diagonal ℤ a b ^
      (-eulerChar (h.slab D).vertex (c.bichrome a b))) ^ 2
  have hcomm : ∀ a b, g a b = g b a := fun a b => by
    have hd : LinkPoly.FoamEvaluation.diagonal ℤ b a = -LinkPoly.FoamEvaluation.diagonal ℤ a b := by
      simp only [LinkPoly.FoamEvaluation.diagonal, ← map_neg, neg_sub]
    have hc : c.bichrome b a = c.bichrome a b := by
      ext t
      simp only [Colouring.bichrome, Finset.mem_filter]
      tauto
    simp only [g, hc, hd]
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm, zpow_mul, zpow_mul]
    simp
  simp only [Colouring.squareWeight, ← Finset.prod_pow]
  have hzero : ∀ p ∈ pigmentPairs N, g p.1 p.2 ≠ 1 → ¬ (p.1 ∈ S₀ ↔ p.2 ∈ S₀) := fun p _ hp h' =>
    hp (by simp [g, h.eulerChar_bichrome D c p.1 p.2, hS₀ ▸ h'])
  refine Eq.trans (Finset.prod_filter_of_ne hzero).symm ?_
  refine Eq.trans ?_ (Finset.prod_product S₀ S₀ᶜ fun x => g x.1 x.2)
  refine Finset.prod_nbij' (fun p => if p.1 ∈ S₀ then p else p.swap)
    (fun x => if x.1 < x.2 then x else x.swap) ?_ ?_ ?_ ?_ ?_
  all_goals
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, pigmentPairs,
      Finset.mem_univ, true_and] at hp ⊢
  · split_ifs with h1
    · exact ⟨h1, fun h2 => hp.2 (iff_of_true h1 h2)⟩
    · exact ⟨by_contra fun h2 => hp.2 (iff_of_false h1 h2), h1⟩
  · have hne : p.1 ≠ p.2 := fun e => hp.2 (e ▸ hp.1)
    split_ifs with h1
    · exact ⟨h1, fun h2 => hp.2 (h2.1 hp.1)⟩
    · exact ⟨lt_of_le_of_ne (not_lt.1 h1) hne.symm, fun h2 => hp.2 (h2.2 hp.1)⟩
  · by_cases h1 : p.1 ∈ S₀
    · simp [h1, hp.1]
    · simp [h1, hp.1.not_gt]
  · by_cases h1 : p.1 < p.2
    · simp [h1, hp.1]
    · simp [h1, hp.2]
  · split_ifs
    · rfl
    · exact hcomm _ _

variable {c : Colouring N h.foam} {c' : Colouring N h.symm.foam}
  (hb : (h.symm.slab D').bottomPigments c' = (h.slab D).topPigments c)
  (ht : (h.symm.slab D').topPigments c' = (h.slab D).bottomPigments c)

include hb ht

/-- The membrane of the step read backwards has the pigments of that forwards. -/
theorem membrane_symm : c'.1 h.symm.membraneFacet = c.1 h.membraneFacet :=
  h.symm.step_unique (hb ▸ ht ▸ h.symm.isPigmentStep D' c') (h.isPigmentStep D c).rev

/-- **The surfaces of the step read backwards.**  They have the Euler characteristics of those
forwards. -/
theorem eulerChar_bichrome_symm (i j : Fin N) :
    eulerChar (h.symm.slab D').vertex (c'.bichrome i j) =
      eulerChar (h.slab D).vertex (c.bichrome i j) := by
  classical
  refine mul_left_cancel₀ (two_ne_zero' ℤ) ?_
  rw [h.symm.two_mul_eulerChar_bichrome D' c' i j, h.two_mul_eulerChar_bichrome D c i j,
    h.membrane_symm D D' hb ht, hb]
  split_ifs
  · rfl
  · simp only [turnFlow_rev h.injective h.three_le (h.isPigmentStep D c)]
    congr 2
    exact Finset.card_equiv Fin.revPerm fun k => by simp

/-- The numbers of the squares are the same. -/
theorem squareWeight_symm : c'.squareWeight = c.squareWeight :=
  Finset.prod_congr rfl fun p _ =>
    congrArg (fun z : ℤ => algebraMap (MvPolynomial (Fin N) ℤ)
      (FractionRing (MvPolynomial (Fin N) ℤ)) (MvPolynomial.X p.1 - MvPolynomial.X p.2) ^ (-z))
      (h.eulerChar_bichrome_symm D D' hb ht p.1 p.2)

/-- **There and back.**  The product of the weights of a colouring and of the one read backwards
squares to the square of the number of the first. -/
theorem transferWeight_mul_sq
    (hf : FoamBetween.IsFillable ((h.slab D).bottomPigments c))
    (hf' : FoamBetween.IsFillable ((h.slab D).topPigments c)) :
    (SlabFoam.transferWeight (h.slab D) c * SlabFoam.transferWeight (h.symm.slab D') c') ^ 2 =
      c.squareWeight ^ 2 := by
  have e : SlabFoam.transferWeight (h.slab D) c ^ 2 *
      FoamBetween.webSquare ((h.slab D).bottomPigments c) =
        Colouring.squareWeight (F := h.foam) c *
          FoamBetween.webSquare ((h.slab D).topPigments c) :=
    SlabFoam.transferWeight_sq (h.slab D) c hf hf'
  have e' := SlabFoam.transferWeight_sq (h.symm.slab D') c' (hb ▸ hf') (ht ▸ hf)
  rw [hb, ht] at e'
  erw [h.squareWeight_symm D D' hb ht] at e'
  refine mul_right_cancel₀ (mul_ne_zero ((FoamBetween.webSquare_ne_zero_iff _).2 hf)
    ((FoamBetween.webSquare_ne_zero_iff _).2 hf')) ?_
  refine Eq.trans (Eq.trans ?_ (congrArg₂ (· * ·) e e')) ?_ <;> ring

end IsCycleStep

end GlFoam
