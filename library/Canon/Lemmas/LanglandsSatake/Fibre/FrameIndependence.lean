import Canon.Lemmas.LanglandsSatake.Fibre.FrameChart
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# The rows near frames are independent

Let `S` be a change of coordinates of the lattice, `e` degrees and `B` a matrix of polynomials
whose row `a` in these coordinates has degree at most `e a` and leading coefficient the unit
vector, as a frame in a translate of the opposite big cell has.  If `M` is normalised in the slots
of degree at least `e a`, the rows of the image and of the image of zero are independent over every
point: the highest degree of a relation, measured from `e`, is a relation of unit vectors.

## Main definitions

* `LanglandsSatake.weightColumns`: the coordinates of these slots.

## Main results

* `LanglandsSatake.exists_rightInverse_of_forall_maximal`: right inverses from closed points.
* `LanglandsSatake.exists_rightInverse_sliceRows`: the independence.
-/

noncomputable section

open Polynomial Matrix

namespace LanglandsSatake

section Criterion

variable {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- Rows independent at every closed point have a right inverse. -/
theorem exists_rightInverse_of_forall_maximal (G : Matrix ι κ R)
    (h : ∀ m : Ideal R, m.IsMaximal →
      Function.Injective (G.map (Ideal.Quotient.mk m)).vecMul) :
    ∃ D : Matrix κ ι R, G * D = 1 := by
  classical
  let I : Ideal R :=
    { carrier := {r | ∃ D : Matrix κ ι R, G * D = r • 1}
      add_mem' := fun {r s} ⟨D, hD⟩ ⟨E, hE⟩ =>
        ⟨D + E, by rw [Matrix.mul_add, hD, hE, add_smul]⟩
      zero_mem' := ⟨0, by rw [Matrix.mul_zero, zero_smul]⟩
      smul_mem' := fun c r ⟨D, hD⟩ =>
        ⟨c • D, by rw [Matrix.mul_smul, hD, smul_smul, smul_eq_mul]⟩ }
  suffices hI : I = ⊤ by
    obtain ⟨D, hD⟩ := (Ideal.eq_top_iff_one I).1 hI
    exact ⟨D, hD.trans (one_smul _ _)⟩
  by_contra hI
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  let := Ideal.Quotient.field m
  set q := Ideal.Quotient.mk m
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (G.map q).vecMulLinear
    (LinearMap.ker_eq_bot.2 (h m hm))
  obtain ⟨D, hD⟩ := exists_mul_eq_one_of_leftInverse (G.map q) g fun y => LinearMap.congr_fun hg y
  choose D' hD' using fun i j => Ideal.Quotient.mk_surjective (D i j)
  have hmap : (G * Matrix.of D').map q = 1 := by
    rw [Matrix.map_mul, show (Matrix.of D').map q = D from Matrix.ext fun i j => hD' i j, hD]
  have hdet : q (G * Matrix.of D').det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap, Matrix.det_one]
  have hmem : (G * Matrix.of D').det ∈ I :=
    ⟨Matrix.of D' * (G * Matrix.of D').adjugate, by rw [← Matrix.mul_assoc, Matrix.mul_adjugate]⟩
  exact zero_ne_one ((Ideal.Quotient.eq_zero_iff_mem.2 (hIm hmem)).symm.trans hdet)

end Criterion

variable {R : Type*} [CommRing R] {n N a d : ℕ} {h f : R[X]}

/-- The coordinates, after the change of coordinates `S'`, in the slots `J`. -/
def weightColumns (S' : Matrix (Fin n) (Fin n) R) (J : Fin d → Fin n × Fin (2 * N)) :
    Matrix (Fin n × Fin (2 * N)) (Fin d) R :=
  Matrix.of fun q i => if q.2 = (J i).2 then S' (J i).1 q.1 else 0

/-- Their values are coefficients. -/
theorem vecMul_weightColumns (S' : Matrix (Fin n) (Fin n) R) (J : Fin d → Fin n × Fin (2 * N))
    (w : Fin n × Fin (2 * N) → R) (i : Fin d) :
    (w ᵥ* weightColumns S' J) i =
      ((S'.map Polynomial.C *ᵥ windowLift n (2 * N) w) (J i).1).coeff (J i).2 := by
  simp only [Matrix.vecMul, dotProduct, weightColumns, Matrix.of_apply, Fintype.sum_prod_type,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.mulVec,
    Matrix.map_apply, finsetSum_coeff, coeff_C_mul, coeff_windowLift]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- The coordinates commute with a change of rings. -/
theorem map_weightColumns {T : Type*} [CommRing T] (φ : R →+* T) (S' : Matrix (Fin n) (Fin n) R)
    (J : Fin d → Fin n × Fin (2 * N)) :
    (weightColumns S' J).map φ = weightColumns (S'.map φ) J := by
  ext q i
  simp [weightColumns, apply_ite φ]

/-- The projection of a lattice vector, as a class. -/
theorem latticeCoordinates_vecMul_latticeRows_eq (hh : h.Monic) (hN : h.natDegree = N)
    (hf : f.Monic) (ha : f.natDegree = a) (M : Matrix (Fin d) (Fin n × Fin (2 * N)) R)
    (D : Matrix (Fin n × Fin (2 * N)) (Fin d) R) (w : Fin n → R[X]) :
    latticeCoordinates f hh N a D w ᵥ* latticeRows h f N a M =
      windowRemainder ((h * f) ^ 2) n (2 * (N + a)) (f • w - f • windowLift n (2 * N)
        (windowRemainder (h ^ 2) n (2 * N) w -
          windowRemainder (h ^ 2) n (2 * N) w ᵥ* D ᵥ* M)) := by
  nontriviality R
  rw [latticeCoordinates_apply, vecMul_latticeRows, map_sub (windowLift n (2 * N)),
    windowLift_windowRemainder (hh.pow 2) (by rw [hh.natDegree_pow, hN]),
    windowLift_windowRemainder hf ha]
  refine windowRemainder_congr ((hh.mul hf).pow 2)
    (by rw [(hh.mul hf).natDegree_pow, hh.natDegree_mul hf, hN, ha])
    fun b => ⟨-((w b /ₘ h ^ 2) /ₘ f), ?_⟩
  have h1 := modByMonic_add_div (w b) (h ^ 2)
  have h2 := modByMonic_add_div (w b /ₘ h ^ 2) f
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination f * h1 + h ^ 2 * f * h2

variable {S S' : Matrix (Fin n) (Fin n) R} {e : Fin n → ℕ} {J : Fin d → Fin n × Fin (2 * N)}
  {B : Matrix (Fin n) (Fin n) R[X]} {M : Matrix (Fin d) (Fin n × Fin (2 * N)) R}

/-- **Relations of the rows are zero.** -/
theorem eq_zero_of_vecMul_sliceRows (hh : h.Monic) (hN : h.natDegree = N) (hf : f.Monic)
    (ha : f.natDegree = a) (hS : S * S' = 1) (he : ∀ b, e b ≤ 2 * N)
    (hJ : ∀ b (l : Fin (2 * N)), e b ≤ l → (b, l) ∈ Set.range J)
    (hJ' : ∀ i, e (J i).1 ≤ (J i).2)
    (hB : ∀ b c i, e b ≤ i → ((S'.map Polynomial.C * B * S.map Polynomial.C) b c).coeff i =
      if i = e b ∧ b = c then 1 else 0)
    (hD : M * weightColumns S' J = 1) {x : Fin n × Fin (2 * a) → R} {c : Fin d → R}
    (hx : x ᵥ* sliceRows hh hf N a B M (weightColumns S' J) +
      c ᵥ* sliceUpper hh f N a M (weightColumns S' J) = 0) :
    x = 0 ∧ c = 0 := by
  classical
  nontriviality R
  set D := weightColumns S' J
  set P := windowLift n (2 * a) x
  set L := windowLift n (2 * N) (c ᵥ* M)
  set w := (B *ᵥ fun b => P b /ₘ f) + f • L
  set y := windowRemainder (h ^ 2) n (2 * N) w -
    windowRemainder (h ^ 2) n (2 * N) w ᵥ* D ᵥ* M
  set κ := windowLift n (2 * N) y
  have hG : ((h * f) ^ 2).Monic := (hh.mul hf).pow 2
  have hGd : ((h * f) ^ 2).natDegree = 2 * (N + a) := by
    rw [(hh.mul hf).natDegree_pow, hh.natDegree_mul hf, hN, ha]
  have hv : windowRemainder ((h * f) ^ 2) n (2 * (N + a))
      (B *ᵥ P + (f ^ 2) • L - f • κ) = 0 := by
    refine Eq.trans ?_ hx
    rw [vecMul_sliceRows, vecMul_sliceUpper, add_assoc, ← Matrix.add_vecMul, ← map_add,
      latticeCoordinates_vecMul_latticeRows_eq hh hN hf ha, ← map_add]
    refine congrArg (windowRemainder _ n _) ?_
    have hP : B *ᵥ P = B *ᵥ windowLift n a (windowRemainder f n a P) +
        f • (B *ᵥ fun b => P b /ₘ f) := by
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add, windowLift_windowRemainder hf ha]
      exact congrArg (B *ᵥ ·) (funext fun b => (modByMonic_add_div (P b) f).symm)
    rw [hP, show f • w = f • (B *ᵥ fun b => P b /ₘ f) + f ^ 2 • L by
      rw [smul_add, smul_smul, pow_two]]
    abel
  -- degrees
  have hS' : S' * S = 1 := mul_eq_one_comm.1 hS
  have hSC : S.map Polynomial.C * S'.map Polynomial.C = 1 := by
    rw [← Matrix.map_mul, hS, Matrix.map_one _ (map_zero _) (map_one _)]
  have hSC' : S'.map Polynomial.C * S.map Polynomial.C = 1 := mul_eq_one_comm.1 hSC
  set B' := S'.map Polynomial.C * B * S.map Polynomial.C with hB'
  have hBS : B = S.map Polynomial.C * B' * S'.map Polynomial.C := by
    rw [hB', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hSC, Matrix.one_mul, Matrix.mul_assoc, hSC,
      Matrix.mul_one]
  have hB'deg : ∀ b c, (B' b c).natDegree ≤ e b := fun b c =>
    natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
      rw [hB b c i hi.le, if_neg fun h => absurd h.1 (ne_of_gt hi)]
  have hBdeg : ∀ b c, (B b c).natDegree ≤ 2 * N := fun b c => by
    rw [hBS, Matrix.mul_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun u _ => ?_
    rw [Matrix.map_apply]
    refine (natDegree_mul_C_le _ _).trans ?_
    rw [Matrix.mul_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun v _ => ?_
    rw [Matrix.map_apply]
    refine (natDegree_C_mul_le _ _).trans ?_
    exact (hB'deg v u).trans (he v)
  have hlift : ∀ (m : ℕ) (z : Fin n × Fin m → R) b i, m ≤ i →
      (windowLift n m z b).coeff i = 0 := fun m z b i hi =>
    coeff_eq_zero_of_degree_lt ((degree_windowLift_lt z b).trans_le (Nat.cast_le.2 hi))
  have hPdeg : ∀ b i, 2 * a ≤ i → (P b).coeff i = 0 := hlift _ x
  have hf2 : (f ^ 2).natDegree = 2 * a := by rw [hf.natDegree_pow, ha]
  have hvanish : ∀ {p q : R[X]} {u v i : ℕ}, p.natDegree ≤ u → (∀ l, v ≤ l → q.coeff l = 0) →
      u + v ≤ i → (p * q).coeff i = 0 := fun {p q u v i} hp hq hi => by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr
    rcases le_or_gt r.1 u with h1 | h1
    · rw [hq r.2 (by omega), mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt h1), zero_mul]
  have hvz : B *ᵥ P + f ^ 2 • L - f • κ = 0 := by
    funext b
    refine Polynomial.ext fun i => ?_
    rw [Pi.zero_apply, coeff_zero]
    rcases lt_or_ge i (2 * (N + a)) with hi | hi
    · have := congrFun hv (b, ⟨i, hi⟩)
      rw [windowRemainder_apply, (modByMonic_eq_self_iff hG).2] at this
      · exact this
      rw [degree_eq_natDegree hG.ne_zero, hGd, degree_lt_iff_coeff_zero]
      intro l hl
      rw [Pi.sub_apply, Pi.add_apply, coeff_sub, coeff_add, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, hvanish hf2.le (hlift _ _ b) (by omega),
        hvanish ha.le (hlift _ _ b) (by omega), Matrix.mulVec, dotProduct, finsetSum_coeff,
        Finset.sum_eq_zero fun u _ => hvanish (hBdeg b u) (hPdeg u) (by omega)]
      simp
    · rw [Pi.sub_apply, Pi.add_apply, coeff_sub, coeff_add, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, hvanish hf2.le (hlift _ _ b) (by omega),
        hvanish ha.le (hlift _ _ b) (by omega), Matrix.mulVec, dotProduct, finsetSum_coeff,
        Finset.sum_eq_zero fun u _ => hvanish (hBdeg b u) (hPdeg u) (by omega)]
      simp
  -- in the new coordinates
  set P' := S'.map Polynomial.C *ᵥ P
  set L' := S'.map Polynomial.C *ᵥ L
  set κ' := S'.map Polynomial.C *ᵥ κ
  have hv' : ∀ b, (B' *ᵥ P') b + f ^ 2 * L' b - f * κ' b = 0 := fun b => by
    have := congrFun (congrArg (S'.map Polynomial.C *ᵥ ·) hvz) b
    simp only [Matrix.mulVec_zero, Pi.zero_apply, Matrix.mulVec_sub, Matrix.mulVec_add,
      Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    rwa [hB', Matrix.mulVec_mulVec, Matrix.mul_assoc, hSC, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  have hcoord : ∀ (m : ℕ) (z : Fin n × Fin m → R) b i, m ≤ i →
      ((S'.map Polynomial.C *ᵥ windowLift n m z) b).coeff i = 0 := fun m z b i hi => by
    rw [Matrix.mulVec, dotProduct, finsetSum_coeff]
    exact Finset.sum_eq_zero fun u _ => by rw [Matrix.map_apply, coeff_C_mul, hlift m z u i hi,
      mul_zero]
  -- the projected part lies below the weights
  have hκ : ∀ b i, e b ≤ i → (κ' b).coeff i = 0 := fun b i hi => by
    rcases lt_or_ge i (2 * N) with hi2 | hi2
    · obtain ⟨r, hr⟩ := hJ b ⟨i, hi2⟩ hi
      have hy : y ᵥ* D = 0 := by
        rw [Matrix.sub_vecMul, Matrix.vecMul_vecMul _ M D, hD, Matrix.vecMul_one, sub_self]
      have := congrFun hy r
      rw [vecMul_weightColumns, hr, Pi.zero_apply] at this
      exact this
    · exact hcoord _ _ b i hi2
  have hsum : ∀ b i, ((B' *ᵥ P') b).coeff i = ∑ u, (B' b u * P' u).coeff i := fun b i => by
    rw [Matrix.mulVec, dotProduct, finsetSum_coeff]
  -- the image of zero
  have hL : ∀ b i, e b ≤ i → (L' b).coeff i = 0 := fun b => by
    by_contra hne
    push Not at hne
    obtain ⟨i, hi, hne⟩ := hne
    have hLne : L' b ≠ 0 := fun h => hne (by rw [h, coeff_zero])
    have hd : e b ≤ (L' b).natDegree := hi.trans (le_natDegree_of_ne_zero hne)
    have h0 := congrArg (fun p : R[X] => p.coeff (2 * a + (L' b).natDegree)) (hv' b)
    simp only [coeff_zero, coeff_sub, coeff_add] at h0
    rw [hsum, Finset.sum_eq_zero fun u _ => hvanish (hB'deg b u) (hcoord _ x u) (by omega),
      hvanish (q := κ' b) ha.le (hκ b) (by omega),
      coeff_mul_add_eq_of_natDegree_le hf2.le le_rfl,
      show (f ^ 2).coeff (2 * a) = 1 by rw [← hf2]; exact (hf.pow 2).coeff_natDegree] at h0
    exact hLne (leadingCoeff_eq_zero.1 (by simpa using h0))
  have hc : c = 0 := by
    have h1 : (c ᵥ* M) ᵥ* D = 0 := funext fun i => by
      rw [vecMul_weightColumns, Pi.zero_apply]
      exact hL _ _ (hJ' i)
    rwa [Matrix.vecMul_vecMul, hD, Matrix.vecMul_one] at h1
  have hL0 : L = 0 := by simp [L, hc]
  have hv'' : ∀ b, (B' *ᵥ P') b = f * κ' b := fun b => by
    have := hv' b
    rwa [show L' = 0 by simp [L', hL0], Pi.zero_apply, mul_zero, add_zero, sub_eq_zero] at this
  -- the image
  have hlead : ∀ m, (∀ b, (P' b).natDegree ≤ m) → ∀ b,
      ((B' *ᵥ P') b).coeff (e b + m) = (P' b).coeff m := fun m hm b => by
    rw [hsum, Finset.sum_eq_single b, coeff_mul_add_eq_of_natDegree_le (hB'deg b b) (hm b),
      hB b b _ le_rfl, if_pos ⟨rfl, rfl⟩, one_mul]
    · intro u _ hu
      rw [coeff_mul_add_eq_of_natDegree_le (hB'deg b u) (hm u), hB b u _ le_rfl,
        if_neg fun h => hu h.2.symm, zero_mul]
    · exact fun h => absurd (Finset.mem_univ b) h
  have hdown : ∀ m, (∀ b, (P' b).natDegree ≤ m) → (∀ b, (f * κ' b).coeff (e b + m) = 0) →
      ∀ b, (P' b).coeff m = 0 := fun m hm h0 b => by
    rw [← hlead m hm b, hv'', h0]
  have hP'a : ∀ b i, a ≤ i → (P' b).coeff i = 0 := by
    intro b i hi
    by_contra hne
    set m := Finset.univ.sup fun u => (P' u).natDegree
    have hm : ∀ u, (P' u).natDegree ≤ m := fun u =>
      Finset.le_sup (f := fun u => (P' u).natDegree) (Finset.mem_univ u)
    have hmi : a ≤ m := hi.trans ((le_natDegree_of_ne_zero hne).trans (hm b))
    obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨b, Finset.mem_univ b⟩
      fun u => (P' u).natDegree
    have h0 := hdown m hm (fun u => hvanish ha.le (hκ u) (by omega)) u
    have hu0 : P' u = 0 := leadingCoeff_eq_zero.1
      ((congrArg (P' u).coeff hu).symm.trans h0)
    have hm0 : m = 0 := by rw [show m = (P' u).natDegree from hu, hu0, natDegree_zero]
    exact hne (coeff_eq_zero_of_natDegree_lt (by
      by_contra hlt
      have := hm b
      obtain rfl : i = 0 := by omega
      exact hne (hdown 0 (fun v => by have := hm v; omega)
        (fun v => hvanish ha.le (hκ v) (by omega)) b)))
  have hP : P = S.map Polynomial.C *ᵥ P' := by
    rw [Matrix.mulVec_mulVec, hSC, Matrix.one_mulVec]
  have hQ : ∀ b, P b /ₘ f = 0 := fun b => (divByMonic_eq_zero_iff hf).2 <| by
    rw [degree_eq_natDegree hf.ne_zero, ha, degree_lt_iff_coeff_zero]
    intro i hi
    rw [hP, Matrix.mulVec, dotProduct, finsetSum_coeff]
    exact Finset.sum_eq_zero fun u _ => by rw [Matrix.map_apply, coeff_C_mul, hP'a u i hi, mul_zero]
  have hκ0 : κ' = 0 := by
    have hw : w = 0 := by
      simp [w, hL0, show (fun b => P b /ₘ f) = 0 from funext hQ]
    simp [κ', κ, y, hw]
  have hP0 : P' = 0 := by
    by_contra hne
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hne
    set m := Finset.univ.sup fun u => (P' u).natDegree
    have hm : ∀ u, (P' u).natDegree ≤ m := fun u =>
      Finset.le_sup (f := fun u => (P' u).natDegree) (Finset.mem_univ u)
    have hz : ∀ u, (P' u).coeff m = 0 := hdown m hm fun u => by simp [hκ0]
    obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨b, Finset.mem_univ b⟩
      fun u => (P' u).natDegree
    have hu0 : P' u = 0 := leadingCoeff_eq_zero.1 ((congrArg (P' u).coeff hu).symm.trans (hz u))
    have hm0 : m = 0 := by rw [show m = (P' u).natDegree from hu, hu0, natDegree_zero]
    refine hb (eq_C_of_natDegree_eq_zero (by have := hm b; omega) |>.trans ?_)
    rw [← hm0, hz b, map_zero]
    rfl
  refine ⟨?_, hc⟩
  funext p
  have := coeff_windowLift x p.1 p.2
  rw [show windowLift n (2 * a) x = P from rfl, hP, hP0, Matrix.mulVec_zero] at this
  exact this.symm.trans (coeff_zero _)

/-- **The rows have a right inverse.** -/
theorem exists_rightInverse_sliceRows (hh : h.Monic) (hN : h.natDegree = N) (hf : f.Monic)
    (ha : f.natDegree = a) (hS : S * S' = 1) (he : ∀ b, e b ≤ 2 * N)
    (hJ : ∀ b (l : Fin (2 * N)), e b ≤ l → (b, l) ∈ Set.range J)
    (hJ' : ∀ i, e (J i).1 ≤ (J i).2)
    (hB : ∀ b c i, e b ≤ i → ((S'.map Polynomial.C * B * S.map Polynomial.C) b c).coeff i =
      if i = e b ∧ b = c then 1 else 0)
    (hD : M * weightColumns S' J = 1) :
    ∃ E : Matrix (Fin n × Fin (2 * (N + a))) (Fin n × Fin (2 * a) ⊕ Fin d) R,
      Matrix.fromRows (sliceRows hh hf N a B M (weightColumns S' J))
        (sliceUpper hh f N a M (weightColumns S' J)) * E = 1 := by
  refine exists_rightInverse_of_forall_maximal _ fun m hm => ?_
  set φ := Ideal.Quotient.mk m
  have : Nontrivial (R ⧸ m) := Ideal.Quotient.nontrivial_iff.2 hm.ne_top
  rw [Matrix.fromRows_map, map_sliceRows φ hh hf, map_sliceUpper φ hh hf, map_weightColumns]
  refine (injective_iff_map_eq_zero
    (Matrix.fromRows _ _).vecMulLinear).2 fun z hz => ?_
  obtain ⟨x, c, rfl⟩ : ∃ x c, z = Sum.elim x c := ⟨_, _, (Sum.elim_comp_inl_inr z).symm⟩
  rw [Matrix.vecMulLinear_apply, Matrix.sumElim_vecMul_fromRows] at hz
  have hB' : ∀ b c i, e b ≤ i → (((S'.map φ).map Polynomial.C * B.map (Polynomial.map φ) *
      (S.map φ).map Polynomial.C) b c).coeff i = if i = e b ∧ b = c then 1 else 0 := by
    intro b c i hi
    have e1 : ∀ T : Matrix (Fin n) (Fin n) R, (T.map φ).map Polynomial.C =
        (T.map Polynomial.C).map (Polynomial.mapRingHom φ) := fun T => by
      ext u v : 1
      simp
    rw [e1, e1, ← Polynomial.coe_mapRingHom, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply,
      Polynomial.coe_mapRingHom, coeff_map, hB b c i hi, apply_ite φ, map_one, map_zero]
  obtain ⟨rfl, rfl⟩ := eq_zero_of_vecMul_sliceRows (S := S.map φ) (S' := S'.map φ) (J := J)
    (hh.map φ) (by rw [hh.natDegree_map, hN]) (hf.map φ) (by rw [hf.natDegree_map, ha])
    (by rw [← Matrix.map_mul, hS, Matrix.map_one _ (map_zero _) (map_one _)]) he hJ hJ' hB'
    (by rw [← map_weightColumns, ← Matrix.map_mul, hD,
      Matrix.map_one _ (map_zero _) (map_one _)]) hz
  exact Sum.elim_zero_zero

end LanglandsSatake

end
