import Canon.Lemmas.FurtherTheory.ColouredUnknot.Circle
import Canon.Lemmas.FurtherTheory.MarkedWeb.Homology
import Canon.Lemmas.FurtherTheory.SymmetricFunctionRing.ElementaryComplete
import Canon.Lemmas.FoamCategories.CrossingLine.NilpotentAlphabet
import Canon.Topology.Knot.KhovanovRozansky.MOY

/-!
# The homology of a loop

The rows of a marked loop of colour `a` are the derivatives of the power sum `p_{N+1}` by the
elementary symmetric polynomials of the alphabet of the loop and zeros.  Up to units these
derivatives are complete symmetric polynomials, so the homology of the loop is the cohomology of
the Grassmannian `Gr(a, N)`.

## Main definitions

* `FurtherTheory.MarkedWeb.colouredLoop`: an oriented loop of colour `a` with one mark.

## Main results

* `FurtherTheory.MarkedWeb.aeval_esymm_pderiv_powerSum`: the derivatives of a power sum.
* `FurtherTheory.MarkedWeb.homology_colouredLoop`: the homology of a loop.
-/

open MvPolynomial FoamCat FoamCat.MarkedWeb

namespace FurtherTheory.MarkedWeb

/-- **The derivatives of a power sum are complete symmetric polynomials.**  In the variables of
the alphabet the derivative of `p_{N+1}` by `e_{j+1}` is `(-1)ʲ (N + 1) h_{N-j}`. -/
theorem aeval_esymm_pderiv_powerSum (k : Type) [CommRing k] {a : ℕ} (N : ℕ) (j : Fin a) :
    aeval (fun i : Fin a => esymm (Fin a) k ((i : ℕ) + 1)) (pderiv j (powerSumInElementary k a N)) =
      if (j : ℕ) ≤ N then (-1) ^ (j : ℕ) * ((N : MvPolynomial (Fin a) k) + 1) *
        hsymm (Fin a) k (N - j) else 0 := by
  set g := fun i : Fin a => esymm (Fin a) k ((i : ℕ) + 1) with hg
  set ψ : MvPolynomial (Fin a) k →+* MvPolynomial (Fin a) k := (aeval g).toRingHom
  set E := alphabetPoly (X : Fin a → MvPolynomial (Fin a) k)
  set F := PowerSeries.invOfUnit (E : PowerSeries (MvPolynomial (Fin a) k)) 1
  have hF : (E : PowerSeries (MvPolynomial (Fin a) k)) * F = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp [E, coeff_zero_alphabetPoly])
  have hE : PowerSeries.map ψ (E : PowerSeries (MvPolynomial (Fin a) k)) =
      PowerSeries.mk fun m => esymm (Fin a) k m := by
    ext1 m
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, PowerSeries.coeff_mk]
    rcases m with _ | m
    · simp [E, coeff_zero_alphabetPoly]
    · rw [coeff_succ_alphabetPoly]
      split_ifs with h
      · simp [ψ, hg]
      · rw [map_zero, esymm, Finset.powersetCard_eq_empty.2 (by simpa using h), Finset.sum_empty]
  have hinv : (PowerSeries.mk fun m => esymm (Fin a) k m) *
      (PowerSeries.mk fun m => (-1) ^ m * hsymm (Fin a) k m) = 1 := by
    have h := congrArg (PowerSeries.rescale (-1 : MvPolynomial (Fin a) k))
      (SymmetricLimit.mk_esymm_mul_mk_hsymm (σ := Fin a) (R := k))
    rw [map_mul, map_one] at h
    refine Eq.trans (congrArg₂ (· * ·) (PowerSeries.ext fun m => ?_)
      (PowerSeries.ext fun m => ?_)) h
    · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← mul_assoc,
        ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hψF : PowerSeries.map ψ F = PowerSeries.mk fun m => (-1) ^ m * hsymm (Fin a) k m := by
    have h := congrArg (PowerSeries.map ψ) hF
    rw [map_mul, map_one, hE] at h
    calc _ = ((PowerSeries.mk fun m => (-1) ^ m * hsymm (Fin a) k m) *
          (PowerSeries.mk fun m => esymm (Fin a) k m)) * PowerSeries.map ψ F := by
          rw [mul_comm (PowerSeries.mk fun m => (-1) ^ m * hsymm (Fin a) k m), hinv, one_mul]
      _ = _ := by rw [mul_assoc, h, mul_one]
  have e := congrArg ψ (coeff_pderiv_powerSums k a j N hF)
  rw [pderiv_mul, show pderiv j ((-1 : MvPolynomial (Fin a) k) ^ N) = 0 by simp, zero_mul,
    zero_add, map_mul, map_mul] at e
  have hsign : ψ ((-1) ^ N) * ψ ((-1) ^ N) = 1 := by
    rw [← map_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow, map_one]
  have e' := congrArg (ψ ((-1) ^ N) * ·) e
  simp only [← mul_assoc, hsign, one_mul] at e'
  refine (show _ = ψ (pderiv j (powerSumInElementary k a N)) from rfl).trans (e'.trans ?_)
  split_ifs with h
  · rw [show N + 1 = N - j + ((j : ℕ) + 1) by omega, PowerSeries.coeff_X_pow_mul,
      ← PowerSeries.coeff_map, hψF, PowerSeries.coeff_mk]
    have h2 : (-1 : MvPolynomial (Fin a) k) ^ N * (-1) ^ (N - j : ℕ) = (-1) ^ (j : ℕ) := by
      obtain ⟨q, hq⟩ : ∃ q, N = q + j := ⟨N - j, by omega⟩
      rw [hq, Nat.add_sub_cancel, pow_add, mul_right_comm, ← mul_pow, neg_one_mul, neg_neg,
        one_pow, one_mul]
    simp only [map_pow, map_neg, map_one, map_add, map_natCast]
    rw [← mul_assoc, h2]
    ring
  · rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega), map_zero, mul_zero, zero_mul]

section Closed

variable {B : Type} {col : B → ℕ} (W : FoamCat.MarkedWeb B col)

variable {k : Type} [Field k] {N : ℕ}

/-- **The homology of a closed web whose second entries are `0`.**  If the cycles are concentrated
at the full set, it is the quotient by the first entries, at the parity and degree of that set. -/
theorem homology_of_rowRight_eq_zero [IsEmpty B] (h0 : ∀ r, W.rowRight k r = 0)
    (hconc : ∀ x, Koszul.raising (W.rowLeft k N) x = 0 →
      ∃ y, Koszul.AtLeast W.numRows (x - Koszul.raising (W.rowLeft k N) y)) :
    (∀ ε j, ε ≠ (W.numRows : ZMod 2) → Subsingleton ((W.piece k N).homology ε j)) ∧
      ∀ j, Nonempty ((W.piece k N).homology (W.numRows : ZMod 2) j ≃ₗ[k]
        ↥((weightedHomogeneousSubmodule k varDegree (j - W.genDegree N Finset.univ)).map
          (Ideal.Quotient.mkₐ k (Ideal.span (Set.range (W.rowLeft k N)))).toLinearMap)) := by
  classical
  let A := W.rowLeft k N
  let J := Ideal.span (Set.range A)
  have hd : ∀ x, W.differential k N x = Koszul.raising A x := fun x => by
    have h : W.differential k N = Koszul.differential A (W.rowRight k) := rfl
    rw [h, show W.rowRight k = 0 from funext h0, Koszul.differential_eq]
    simp [Koszul.lowering]
  have hcyc : ∀ x, x ∈ W.cycles k N ↔ Koszul.raising A x = 0 := fun x => by
    rw [cycles, boundaryMultiples_eq_bot, ← hd]
    rfl
  have hbd : ∀ x, x ∈ W.boundaries k N ↔ ∃ y, Koszul.raising A y = x := fun x => by
    rw [boundaries, boundaryMultiples_eq_bot, sup_bot_eq]
    exact exists_congr fun y => by rw [← hd]; rfl
  have hred : ∀ x, Koszul.raising A x = 0 → x Finset.univ ∈ J → x ∈ W.boundaries k N := by
    intro x hx hxJ
    obtain ⟨y, hy⟩ := hconc x hx
    set x' := x - Koszul.raising A y with hx'
    have hsingle : x' = Finsupp.single Finset.univ (x' Finset.univ) := Finsupp.ext fun S => by
      by_cases hS : S = Finset.univ
      · subst hS
        rw [Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne' (Ne.symm hS)]
        refine hy S ?_
        have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hS)
        simpa using this
    obtain ⟨z, hz⟩ := ColouredUnknot.exists_raising_eq_single (A := A) (p := x' Finset.univ) <| by
      rw [hx', Finsupp.sub_apply]
      exact sub_mem hxJ (ColouredUnknot.raising_univ_mem A y)
    exact (hbd x).2 ⟨y + z, by rw [map_add, hz, ← hsingle, hx', add_sub_cancel]⟩
  refine ⟨fun ε j hε => ?_, fun j => ?_⟩
  · have hzero : ∀ w : ↥((W.piece k N ε j ⊓ W.cycles k N).map (W.boundaries k N).mkQ), w = 0 := by
      rintro ⟨_, x, hx, rfl⟩
      refine Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2
        (hred x ((hcyc x).1 hx.2) ?_))
      rw [(hx.1 Finset.univ).1 (by simpa using hε.symm)]
      exact zero_mem _
    exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩
  · let C := W.piece k N (W.numRows : ZMod 2) j ⊓ W.cycles k N
    let f : W.Space k →ₗ[k] MvPolynomial W.Var k ⧸ J :=
      (Ideal.Quotient.mkₐ k J).toLinearMap ∘ₗ Finsupp.lapply Finset.univ
    obtain ⟨E⟩ := ColouredUnknot.nonempty_map_equiv C (W.boundaries k N) f fun x hx => by
      simp only [f, LinearMap.comp_apply, Finsupp.lapply_apply, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      refine ⟨fun h => ?_, hred x ((hcyc x).1 hx.2)⟩
      obtain ⟨y, rfl⟩ := (hbd x).1 h
      exact ColouredUnknot.raising_univ_mem A y
    refine ⟨E.trans (LinearEquiv.ofEq _ _ (le_antisymm ?_ ?_))⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x Finset.univ, (hx.1 Finset.univ).2, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨Finsupp.single Finset.univ p, ⟨single_mem_piece (by simp) hp, (hcyc _).2 ?_⟩, ?_⟩
      · simp [Koszul.raising, Koszul.wedge]
      · exact congrArg (Ideal.Quotient.mk J) Finsupp.single_eq_same

/-- Cycles are concentrated at the full set if powers of different variables, one for each row,
lie in the ideal of the entries. -/
theorem exists_atLeast_raising {σ : Type} {c : ℕ} (A : Fin c → MvPolynomial σ k) (v : Fin c → σ)
    (hv : Function.Injective v) (m : Fin c → ℕ)
    (hm : ∀ r, X (v r) ^ m r ∈ Ideal.span (Set.range A)) (x : Finset (Fin c) →₀ MvPolynomial σ k)
    (hx : Koszul.raising A x = 0) : ∃ y, Koszul.AtLeast c (x - Koszul.raising A y) := by
  classical
  have hd : Koszul.differential A (0 : Fin c → MvPolynomial σ k) = Koszul.raising A := by
    rw [Koszul.differential_eq]
    simp [Koszul.lowering]
  have hbot : Ideal.span ((0 : Fin c → MvPolynomial σ k) '' ↑(∅ : Finset (Fin c))) = ⊥ := by
    simp
  rw [← hd] at hx ⊢
  refine Koszul.exists_atLeast_sub_differential (T₀ := ∅) (by simp) ?_ (fun r => by simp)
    (g := fun r => X (v r) ^ m r) (fun r => Ideal.mem_sup_left (hm r)) (fun r p hp => ?_) hx
  · refine fun x hsub h0 _ => ⟨0, fun _ _ => rfl, (map_zero _).trans (Finsupp.ext fun S => ?_)⟩
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact h0.symm
    · exact (hsub S fun h => hS.ne_empty (Finset.subset_empty.1 h)).symm
  · rw [hbot, bot_sup_eq] at hp ⊢
    exact mem_span_pow_of_X_pow_mul {s | s < r} v m (fun s hs e => (ne_of_lt hs) (hv e)) (m r) hp

end Closed

/-- An oriented loop of colour `a` with one mark. -/
@[reducible] def colouredLoop (a : ℕ) : FoamCat.MarkedWeb Empty Empty.elim where
  Inner := Unit
  colInner _ := a
  numVertices := 1
  outs _ := [Sum.inr ()]
  ins _ := [Sum.inr ()]
  outs_ne_nil _ := List.cons_ne_nil _ _
  ins_ne_nil _ := List.cons_ne_nil _ _
  balanced _ := rfl
  outs_nodup := by decide
  ins_nodup := by decide
  inner_mem s := by simp
  boundary_mem b := b.elim

variable (a : ℕ)

/-- The rows of a loop correspond to the indices below its colour. -/
def loopRows : Fin (colouredLoop a).numRows ≃ Fin a :=
  finSigmaFinEquiv.symm.trans
    { toFun := fun r => r.2
      invFun := fun i => ⟨(0 : Fin 1), i⟩
      left_inv := fun _ => ColouredKR.sigma_fin_ext (Subsingleton.elim (α := Fin 1) _ _) rfl
      right_inv := fun _ => rfl }

/-- The variables of a loop are the elementary symmetric polynomials of its alphabet. -/
def loopVars : (colouredLoop a).Var ≃ Fin a where
  toFun v := match v with
    | ⟨Sum.inr (), i⟩ => i
  invFun i := ⟨Sum.inr (), i⟩
  left_inv v := match v with
    | ⟨Sum.inr (), _⟩ => rfl
  right_inv _ := rfl

variable (k : Type)

/-- The rows of a loop: the second entry is `0`, the first a telescoping quotient on the
diagonal. -/
theorem rows_colouredLoop [CommRing k] (N : ℕ) (r : Fin (colouredLoop a).numRows) :
    (colouredLoop a).rowRight k r = 0 ∧ (colouredLoop a).rowLeft k N r =
      telescopingQuotient k (powerSumInElementary k a N) (fun i => X ((loopVars a).symm i))
        (fun i => X ((loopVars a).symm i)) (loopRows a r) := by
  refine ⟨sub_self _, ?_⟩
  have he : ∀ i : Fin a, (colouredLoop a).esymmUnion k [Sum.inr ()] ((i : ℕ) + 1) =
      X ((loopVars a).symm i) := fun i => by
    rw [esymmUnion_eq, unionPoly_singleton, coeff_succ_segmentPoly,
      dif_pos (show (i : ℕ) < (colouredLoop a).colour (Sum.inr ()) from i.isLt)]
    rfl
  rw [← funext he]
  rfl

/-- The degree of the set of all rows of a loop. -/
theorem genDegree_colouredLoop_univ (N : ℕ) :
    (colouredLoop a).genDegree N Finset.univ = -((a : ℤ) * ((N : ℤ) - a)) := by
  have hs : (colouredLoop a).shift = 0 := by
    simp [MarkedWeb.shift, MarkedWeb.pairProductSum, MarkedWeb.colour]
  have hr : ∀ r, (colouredLoop a).rowDegree N r = 2 * ((loopRows a r : ℕ) + 1 : ℤ) - N - 1 :=
    fun _ => rfl
  rw [MarkedWeb.genDegree, hs, zero_add, Finset.sum_congr rfl fun r _ => hr r,
    Equiv.sum_comp (loopRows a) fun i : Fin a => 2 * ((i : ℕ) + 1 : ℤ) - N - 1,
    Fin.sum_univ_eq_sum_range fun i : ℕ => 2 * ((i : ℤ) + 1) - N - 1]
  clear hs hr
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Powers of the variables of a loop lie in the ideal of its first entries. -/
theorem exists_pow_mem_colouredLoop [Field k] [CharZero k] (N : ℕ) (i : Fin a) :
    ∃ m, (X ((loopVars a).symm i) : MvPolynomial (colouredLoop a).Var k) ^ m ∈
      Ideal.span (Set.range ((colouredLoop a).rowLeft k N)) := by
  set J := Ideal.span (Set.range ((colouredLoop a).rowLeft k N))
  obtain ⟨m, hm⟩ := isNilpotent_of_telescopingQuotient_eq_zero (k := k) (N := N)
    (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.succ_ne_zero N)))
    (Ideal.Quotient.mkₐ k J ∘ fun i => X ((loopVars a).symm i)) (fun j => by
      rw [← map_telescopingQuotient, ← (loopRows a).apply_symm_apply j,
        ← (rows_colouredLoop a k N _).2]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨_, rfl⟩)) i
  refine ⟨m, Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
  rw [map_pow]
  exact hm

/-- The ring of a loop as the symmetric polynomials in its alphabet. -/
noncomputable def loopRing [CommRing k] :
    MvPolynomial (colouredLoop a).Var k ≃ₐ[k] symmetricSubalgebra (Fin a) k :=
  (renameEquiv k (loopVars a)).trans (esymmAlgEquiv (Fin a) k (Fintype.card_fin a))

/-- The first entries of a loop as symmetric polynomials. -/
theorem loopRing_rowLeft [CommRing k] (N : ℕ) (r : Fin (colouredLoop a).numRows) :
    (loopRing a k ((colouredLoop a).rowLeft k N r) : MvPolynomial (Fin a) k) =
      if (loopRows a r : ℕ) ≤ N then (-1) ^ (loopRows a r : ℕ) *
        ((N : MvPolynomial (Fin a) k) + 1) * hsymm (Fin a) k (N - loopRows a r) else 0 := by
  rw [← aeval_esymm_pderiv_powerSum, (rows_colouredLoop a k N r).2, telescopingQuotient_self]
  have h : ∀ p : MvPolynomial (Fin a) k,
      (loopRing a k (aeval (fun i => X ((loopVars a).symm i)) p) : MvPolynomial (Fin a) k) =
        aeval (fun i : Fin a => esymm (Fin a) k ((i : ℕ) + 1)) p := fun p => by
    refine AlgHom.congr_fun (φ₁ := (symmetricSubalgebra (Fin a) k).val.comp
      ((loopRing a k).toAlgHom.comp (aeval fun i => X ((loopVars a).symm i)))) ?_ p
    ext1 i
    simp only [loopRing, AlgHom.comp_apply, aeval_X, AlgEquiv.toAlgHom_apply, AlgEquiv.trans_apply,
      renameEquiv_apply, rename_X, Equiv.apply_symm_apply]
    exact (esymmAlgHom_apply (X i)).trans (aeval_X _ i)
  exact h _

/-- **The ideal of a loop** is that of the relations of the cohomology of a Grassmannian. -/
theorem map_loopRing_span [Field k] [CharZero k] (N : ℕ) :
    (Ideal.span (Set.range ((colouredLoop a).rowLeft k N))).map (loopRing a k) =
      if N < a then ⊤ else Ideal.span (Set.range fun j : Fin a =>
        (⟨hsymm (Fin a) k (N - a + 1 + j), (mem_symmetricSubalgebra _).2
          (hsymm_isSymmetric _ _ _)⟩ : symmetricSubalgebra (Fin a) k)) := by
  let h : ℕ → symmetricSubalgebra (Fin a) k := fun m =>
    ⟨hsymm (Fin a) k m, (mem_symmetricSubalgebra _).2 (hsymm_isSymmetric _ _ _)⟩
  have hunit : ∀ j : ℕ, IsUnit ((-1) ^ j * ((N : symmetricSubalgebra (Fin a) k) + 1)) := fun j => by
    have e : algebraMap k (symmetricSubalgebra (Fin a) k) ((-1) ^ j * ((N : k) + 1)) =
        (-1) ^ j * ((N : symmetricSubalgebra (Fin a) k) + 1) := by
      rw [map_mul, map_pow, map_neg, map_one, map_add, map_natCast, map_one]
    rw [← e]
    exact (isUnit_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (Nat.cast_add_one_ne_zero N))).map _
  have hrow : ∀ r, loopRing a k ((colouredLoop a).rowLeft k N r) =
      if (loopRows a r : ℕ) ≤ N then (-1) ^ (loopRows a r : ℕ) *
        ((N : symmetricSubalgebra (Fin a) k) + 1) * h (N - loopRows a r) else 0 := fun r => by
    refine Subtype.ext ((loopRing_rowLeft a k N r).trans ?_)
    split_ifs <;> simp [h]
  have hmem : ∀ j : Fin a, (j : ℕ) ≤ N → h (N - j) ∈
      (Ideal.span (Set.range ((colouredLoop a).rowLeft k N))).map (loopRing a k) := fun j hj => by
    have e := hrow ((loopRows a).symm j)
    rw [Equiv.apply_symm_apply, if_pos hj] at e
    refine (Ideal.unit_mul_mem_iff_mem _ (hunit j)).1 (e ▸ Ideal.mem_map_of_mem _ ?_)
    exact Ideal.subset_span ⟨_, rfl⟩
  split_ifs with hN
  · refine (Ideal.eq_top_iff_one _).2 ?_
    have := hmem ⟨N, hN⟩ le_rfl
    rwa [show h (N - N) = 1 from Subtype.ext (by simp [h])] at this
  · refine le_antisymm ?_ (Ideal.span_le.2 ?_)
    · rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
      refine (congrArg (· ∈ _) (hrow r)).mpr ?_
      have hr := (loopRows a r).isLt
      rw [if_pos (by omega)]
      refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨a - 1 - loopRows a r, by omega⟩, ?_⟩)
      exact congrArg h (by simp only; omega)
    · rintro _ ⟨j, rfl⟩
      have hj := j.isLt
      have := hmem ⟨a - 1 - j, by omega⟩ (by simp only; omega)
      rwa [show N - (a - 1 - (j : ℕ)) = N - a + 1 + j by omega] at this

/-- The homogeneous elements of the ring of a loop are the homogeneous symmetric polynomials. -/
theorem map_loopRing_weightedHomogeneousSubmodule [CommRing k] (w : ℤ) :
    (weightedHomogeneousSubmodule k varDegree w).map (loopRing a k).toLinearMap =
      evenGrading (symmetricSubalgebra (Fin a) k) w := by
  set φ := (symmetricSubalgebra (Fin a) k).val.comp (loopRing a k).toAlgHom
  have hφ : φ = aeval fun v => esymm (Fin a) k ((loopVars a v : ℕ) + 1) := by
    ext1 v
    rw [aeval_X]
    exact congrArg Subtype.val (congrArg (esymmAlgEquiv (Fin a) k (Fintype.card_fin a))
      (rename_X (loopVars a) v)) |>.trans
        ((esymmAlgHom_apply (X (loopVars a v))).trans (aeval_X _ _))
  have hdeg : ∀ v, IsWeightedHomogeneous (fun _ => (2 : ℤ))
      (esymm (Fin a) k ((loopVars a v : ℕ) + 1)) (varDegree v) := by
    rintro ⟨b | _, i⟩
    · exact b.elim
    refine IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
    have h := IsWeightedHomogeneous.prod s (fun j => (X j : MvPolynomial (Fin a) k)) (fun _ => 2)
      (fun j _ => isWeightedHomogeneous_X k (fun _ => (2 : ℤ)) j)
    rw [Finset.sum_const, (Finset.mem_powersetCard.1 hs).2, nsmul_eq_mul, mul_comm] at h
    exact (congrArg (fun e : ℤ => IsWeightedHomogeneous (fun _ => (2 : ℤ)) _ (2 * e))
      (Nat.cast_succ (i : ℕ)).symm).mpr h
  have hcomm : ∀ e p, φ (weightedHomogeneousComponent varDegree e p) =
      weightedHomogeneousComponent (fun _ => 2) e (φ p) := fun e p => by
    induction p using MvPolynomial.induction_on' with
    | monomial μ c =>
      have hm := isWeightedHomogeneous_monomial varDegree μ c (m := Finsupp.weight varDegree μ) rfl
      rw [weightedHomogeneousComponent_of_mem hm, hφ,
        weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_aeval hdeg hm)]
      split_ifs <;> simp
    | add p q hp hq => simp only [map_add, hp, hq]
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨p, hp, rfl⟩
    show IsWeightedHomogeneous _ (φ p) w
    rw [hφ]
    exact isWeightedHomogeneous_aeval hdeg hp
  · refine ⟨(loopRing a k).symm y, ?_, (loopRing a k).apply_symm_apply y⟩
    have hφy : φ ((loopRing a k).symm y) = y :=
      congrArg Subtype.val ((loopRing a k).apply_symm_apply y)
    have hinj : Function.Injective φ := Subtype.val_injective.comp (loopRing a k).injective
    have h := hcomm w ((loopRing a k).symm y)
    rw [hφy, (show IsWeightedHomogeneous (fun _ => (2 : ℤ)) (y : MvPolynomial (Fin a) k) w from
      hy).weightedHomogeneousComponent_same, ← hφy] at h
    rw [← hinj h]
    exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

/-- **The homology of a loop of colour `a` is the cohomology of the Grassmannian `Gr(a, N)`**, in
parity `a` and with its lowest class in degree `-a (N - a)`. -/
theorem homology_colouredLoop [Field k] [CharZero k] (N : ℕ) :
    (∀ ε j, ε ≠ (a : ZMod 2) → Subsingleton (((colouredLoop a).piece k N).homology ε j)) ∧
      ∀ j, Nonempty (((colouredLoop a).piece k N).homology a j ≃ₗ[k]
        ↥((evenGrading (symmetricSubalgebra (Fin a) k) (j + a * (N - a))).map
          (Ideal.Quotient.mkₐ k _ :
            symmetricSubalgebra (Fin a) k →ₐ[k] grassmannianCohomology k a N).toLinearMap)) := by
  have hc : ((colouredLoop a).numRows : ZMod 2) = a :=
    congrArg _ (by simpa using Fintype.card_congr (loopRows a))
  choose m hm using exists_pow_mem_colouredLoop a k N
  obtain ⟨hzero, hline⟩ := homology_of_rowRight_eq_zero (colouredLoop a)
    (fun r => (rows_colouredLoop a k N r).1) (exists_atLeast_raising _
      (fun r => (loopVars a).symm (loopRows a r))
      ((loopVars a).symm.injective.comp (loopRows a).injective) _ fun r => hm (loopRows a r))
  rw [hc] at hzero hline
  refine ⟨hzero, fun j => ?_⟩
  obtain ⟨E⟩ := hline j
  rw [genDegree_colouredLoop_univ, sub_neg_eq_add] at E
  set w : ℤ := j + a * (N - a)
  let q := Ideal.quotientEquivAlg _ _ (loopRing a k) (map_loopRing_span a k N).symm
  have key : ((weightedHomogeneousSubmodule k varDegree w).map (Ideal.Quotient.mkₐ k
      (Ideal.span (Set.range ((colouredLoop a).rowLeft k N)))).toLinearMap).map
        q.toLinearEquiv.toLinearMap = (evenGrading (symmetricSubalgebra (Fin a) k) w).map
          (Ideal.Quotient.mkₐ k _ :
            symmetricSubalgebra (Fin a) k →ₐ[k] grassmannianCohomology k a N).toLinearMap := by
    rw [← map_loopRing_weightedHomogeneousSubmodule, ← Submodule.map_comp, ← Submodule.map_comp]
    rfl
  exact ⟨E.trans ((q.toLinearEquiv.submoduleMap _).trans (LinearEquiv.ofEq _ _ key))⟩

end FurtherTheory.MarkedWeb
