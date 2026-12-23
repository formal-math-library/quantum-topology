/-
Modules over the Laurent polynomials extended along the substitution `T ↦ T ^ q`.
-/
import Canon.Lemmas.LaurentPolynomial.ExpandOrder
import Canon.Lemmas.LaurentPolynomial.OrderCharpoly
import Canon.Lemmas.RingTheory.ModuleOrderLaurent
import Canon.Algebra.LaurentBreadth
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Modules extended along `T ↦ T ^ q`

The Laurent polynomials are free with the basis `1, T, …, T ^ (q - 1)` over their image under
`T ↦ T ^ q`.  A semilinear map `F : M → N` over this substitution exhibits `N` as the extension of
`M` when every element of `N` is uniquely a sum `∑ T ^ j • F (m j)` over `j < q`.  Then the
presentations of `M` give those of `N`, so the orders of `N` are the substituted orders of `M`; in
particular a monic order of `N` comes from a monic order of `M`, with `q` times its breadth.

## Main results

* `LaurentPolynomial.bijective_residueSum_expandHom`: the basis.
* `Module.IsPresentationMatrix.map_expandHom_of_bijective_residueSum`
* `Module.IsOrderB.exists_isMonic_of_bijective_residueSum`
-/

open LaurentPolynomial

noncomputable section

namespace LaurentPolynomial

variable {q : ℕ} {M N : Type*} [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M] [AddCommGroup N]
  [_root_.Module ℤ[T;T⁻¹] N]

/-- The sum `∑ T ^ j • F (m j)` over the residues `j < q`. -/
def residueSum (F : M →ₛₗ[expandHom q] N) : (Fin q → M) →+ N where
  toFun m := ∑ j : Fin q, (T (j : ℤ) : ℤ[T;T⁻¹]) • F (m j)
  map_zero' := by simp
  map_add' m m' := by simp [smul_add, Finset.sum_add_distrib]

/-- The value of the sum. -/
theorem residueSum_apply (F : M →ₛₗ[expandHom q] N) (m : Fin q → M) :
    residueSum F m = ∑ j : Fin q, (T (j : ℤ) : ℤ[T;T⁻¹]) • F (m j) :=
  rfl

/-- The sum over the residues of a family that is zero outside one of them. -/
theorem residueSum_single (F : M →ₛₗ[expandHom q] N) (j : Fin q) (m : M) :
    residueSum F (Pi.single j m) = (T (j : ℤ) : ℤ[T;T⁻¹]) • F m := by
  rw [residueSum_apply, Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
    (by simp), Pi.single_eq_same]

/-- The substitution moves every exponent to a multiple of `q`. -/
theorem coeff_expandHom_of_not_dvd (q : ℤ) (f : ℤ[T;T⁻¹]) {n : ℤ} (hn : ¬ q ∣ n) :
    (expandHom q f).coeff n = 0 := by
  rw [expandHom, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain]
  exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨a, ha⟩ => hn ⟨a, ha.symm⟩

/-- **The basis `1, T, …, T ^ (q - 1)`.** -/
theorem bijective_residueSum_expandHom (hq : q ≠ 0) :
    Function.Bijective (residueSum (expandHom (q : ℤ)).toSemilinearMap) := by
  have hq' : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hq
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    funext i
    ext n
    have h := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff ((q : ℤ) * n + i)) ha
    simp only [residueSum_apply, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum,
      Finset.sum_apply] at h
    rw [Finset.sum_eq_single i] at h
    · have h1 : ((T (i : ℤ) : ℤ[T;T⁻¹]) * expandHom q (a i)).coeff ((q : ℤ) * n + i) = 0 := h
      rw [T, AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff ((q : ℤ) * n) fun m _ =>
        (show (i : ℤ) + m = (q : ℤ) * n + i ↔ m = (q : ℤ) * n by omega),
        coeff_expandHom_mul hq', one_mul] at h1
      exact h1
    · intro j _ hji
      show ((T (j : ℤ) : ℤ[T;T⁻¹]) * expandHom q (a j)).coeff ((q : ℤ) * n + i) = 0
      rw [T, AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff ((q : ℤ) * n + i - j) fun m _ =>
        (show (j : ℤ) + m = (q : ℤ) * n + i ↔ m = (q : ℤ) * n + i - j by omega),
        coeff_expandHom_of_not_dvd _ _ ?_, mul_zero]
      intro hd
      have h1 : (q : ℤ) ∣ (i : ℤ) - j := by
        have := Int.dvd_sub hd (dvd_mul_right (q : ℤ) n)
        simpa [sub_sub, add_comm, add_left_comm] using this
      have hi := i.2
      have hj := j.2
      have : (i : ℤ) - j = 0 := Int.eq_zero_of_abs_lt_dvd h1 (abs_lt.2 ⟨by omega, by omega⟩)
      exact hji (Fin.ext (by omega))
    · simp
  · intro f
    induction f using LaurentPolynomial.induction_on' with
    | add f g hf hg =>
      obtain ⟨a, rfl⟩ := hf
      obtain ⟨b, rfl⟩ := hg
      exact ⟨a + b, map_add _ _ _⟩
    | C_mul_T n c =>
      refine ⟨Pi.single (⟨(n % q).toNat, by
        have := Int.emod_lt_of_pos n (show (0 : ℤ) < q by omega)
        have := Int.emod_nonneg n hq'
        omega⟩ : Fin q) (C c * T (n / q)), ?_⟩
      rw [residueSum_single]
      show T _ * expandHom q (C c * T (n / q)) = _
      have hC : expandHom q (C c) = C c := by
        rw [eq_intCast (C : ℤ →+* ℤ[T;T⁻¹]), map_intCast]
      rw [map_mul, hC, expandHom_T, mul_left_comm, ← T_add]
      congr 2
      rw [Int.toNat_of_nonneg (Int.emod_nonneg n hq'), Int.emod_add_mul_ediv]

/-- The map of free modules that exhibits the extension. -/
theorem bijective_residueSum_pi (hq : q ≠ 0) (ι : Type*) :
    Function.Bijective fun w : Fin q → ι → ℤ[T;T⁻¹] =>
      ∑ j : Fin q, (T (j : ℤ) : ℤ[T;T⁻¹]) • (expandHom q ∘ w j) := by
  have key : ∀ (w : Fin q → ι → ℤ[T;T⁻¹]) (i : ι),
      (∑ j : Fin q, (T (j : ℤ) : ℤ[T;T⁻¹]) • (expandHom q ∘ w j)) i =
        residueSum (expandHom (q : ℤ)).toSemilinearMap fun j => w j i :=
    fun w i => by simp [Finset.sum_apply, residueSum_apply]
  refine ⟨fun w w' h => ?_, fun v => ?_⟩
  · funext j i
    exact congrFun ((bijective_residueSum_expandHom hq).1
      ((key w i).symm.trans ((congrFun h i).trans (key w' i)))) j
  · choose w hw using fun i => (bijective_residueSum_expandHom hq).2 (v i)
    exact ⟨fun j i => w i j, funext fun i => (key _ i).trans (hw i)⟩

end LaurentPolynomial

namespace Module

variable {q : ℕ} {M N : Type*} [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M] [AddCommGroup N]
  [_root_.Module ℤ[T;T⁻¹] N] {F : M →ₛₗ[LaurentPolynomial.expandHom q] N}

/-- **Presentations extend.** -/
theorem IsPresentationMatrix.map_expandHom_of_bijective_residueSum (hq : q ≠ 0)
    (hF : Function.Bijective (residueSum F)) {s r : ℕ} {P : Matrix (Fin s) (Fin r) ℤ[T;T⁻¹]}
    (hP : IsPresentationMatrix ℤ[T;T⁻¹] M P) :
    IsPresentationMatrix ℤ[T;T⁻¹] N (P.map (LaurentPolynomial.expandHom q)) := by
  obtain ⟨p, hp, hker⟩ := hP
  let p' : (Fin s → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] N :=
    Fintype.linearCombination ℤ[T;T⁻¹] fun i => F (p (Pi.single i 1))
  have hp' : ∀ w : Fin q → Fin s → ℤ[T;T⁻¹],
      p' (∑ j : Fin q, (T (j : ℤ) : ℤ[T;T⁻¹]) • (expandHom q ∘ w j)) = residueSum F fun j => p (w j) := by
    intro w
    rw [map_sum, residueSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    congr 1
    show p' (expandHom q ∘ w j) = F (p (w j))
    rw [Fintype.linearCombination_apply]
    conv_rhs => rw [pi_eq_sum_univ' (w j), map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, LinearMap.map_smulₛₗ]; rfl
  refine ⟨p', fun y => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := hF.2 y
    choose w hw using fun j => hp (m j)
    exact ⟨_, (hp' w).trans (congrArg _ (funext hw))⟩
  · refine le_antisymm (fun v hv => ?_) ?_
    · obtain ⟨w, rfl⟩ := (bijective_residueSum_pi hq (Fin s)).2 v
      have h0 : (fun j => p (w j)) = 0 := hF.1 (by
        rw [map_zero, ← hp' w]
        exact hv)
      choose z hz using fun j => (hker.le (congrFun h0 j) : w j ∈ LinearMap.range P.mulVecLin)
      refine ⟨∑ j : Fin q, (T (j : ℤ) : ℤ[T;T⁻¹]) • (expandHom q ∘ z j), ?_⟩
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, ← hz j]
      congr 1
      funext i
      exact (RingHom.map_mulVec (expandHom q) P (z j) i).symm
    · rintro _ ⟨u, rfl⟩
      obtain ⟨z, rfl⟩ := (bijective_residueSum_pi hq (Fin r)).2 u
      rw [LinearMap.mem_ker, map_sum]
      have : ∀ j : Fin q, (P.map (expandHom q)).mulVecLin ((T (j : ℤ) : ℤ[T;T⁻¹]) • (expandHom q ∘ z j)) =
          (T (j : ℤ) : ℤ[T;T⁻¹]) • (expandHom q ∘ P.mulVec (z j)) := by
        intro j
        rw [map_smul]
        congr 1
        funext i
        exact (RingHom.map_mulVec (expandHom q) P (z j) i).symm
      rw [Finset.sum_congr rfl fun j _ => this j, hp' fun j => P.mulVec (z j)]
      have h0 : (fun j => p (P.mulVec (z j))) = 0 :=
        funext fun j => LinearMap.mem_ker.1 (hker.ge ⟨z j, rfl⟩)
      rw [h0, map_zero]

/-- A module is finitely generated if its extension is. -/
theorem finite_of_bijective_residueSum (hq : q ≠ 0) (hF : Function.Bijective (residueSum F))
    [Module.Finite ℤ[T;T⁻¹] N] : Module.Finite ℤ[T;T⁻¹] M := by
  classical
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top (R := ℤ[T;T⁻¹]) (M := N))
  choose m hm using fun y : N => hF.2 y
  let G : Finset M := S.biUnion fun y => Finset.univ.image (m y)
  set L := Submodule.span ℤ[T;T⁻¹] (G : Set M)
  have hmem : ∀ y : N, ∀ j, m y j ∈ L := by
    intro y
    have hy : y ∈ Submodule.span ℤ[T;T⁻¹] (S : Set N) := hS ▸ Submodule.mem_top
    have hclosed : ∀ (a : ℤ[T;T⁻¹]) (w : Fin q → M), (∀ j, w j ∈ L) →
        ∃ w' : Fin q → M, (∀ j, w' j ∈ L) ∧ residueSum F w' = a • residueSum F w := by
      intro a w hw
      choose c hc using fun j : Fin q =>
        (bijective_residueSum_expandHom hq).2 (a * T (j : ℤ))
      refine ⟨fun i => ∑ j, c j i • w j, fun i => Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (hw j), ?_⟩
      rw [residueSum_apply, residueSum_apply, Finset.smul_sum]
      simp only [map_sum, LinearMap.map_smulₛₗ, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← Finset.sum_smul, ← hc j]
        rfl
    suffices h : ∃ w, (∀ j, w j ∈ L) ∧ residueSum F w = y by
      obtain ⟨w, hw, hwy⟩ := h
      rw [← hF.1 (hwy.trans (hm y).symm)]
      exact hw
    induction hy using Submodule.span_induction with
    | mem z hz => exact ⟨m z, fun j => Submodule.subset_span (Finset.mem_coe.2
        (Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)), hm z⟩
    | zero => exact ⟨0, fun j => L.zero_mem, map_zero _⟩
    | add u v _ _ hu hv =>
      obtain ⟨w, hw, rfl⟩ := hu
      obtain ⟨w', hw', rfl⟩ := hv
      exact ⟨w + w', fun j => L.add_mem (hw j) (hw' j), map_add _ _ _⟩
    | smul a u _ hu =>
      obtain ⟨w, hw, rfl⟩ := hu
      obtain ⟨w', hw', h⟩ := hclosed a w hw
      exact ⟨w', hw', h⟩
  refine ⟨⟨G, eq_top_iff.2 fun x _ => ?_⟩⟩
  have j₀ : Fin q := ⟨0, Nat.pos_of_ne_zero hq⟩
  have := hmem (residueSum F fun _ => x) j₀
  rwa [hF.1 (hm (residueSum F fun _ => x))] at this

/-- **A monic order of the extension comes from a monic order.** -/
theorem IsOrderB.exists_isMonic_of_bijective_residueSum (hq : q ≠ 0)
    (hF : Function.Bijective (residueSum F)) {d : ℤ[T;T⁻¹]}
    (hd : IsOrderB ℤ[T;T⁻¹] N d) (hmon : d.IsMonic) :
    ∃ d₀ : ℤ[T;T⁻¹], IsOrderB ℤ[T;T⁻¹] M d₀ ∧ d₀.IsMonic ∧
      d.breadth = d₀.breadth.map (q * ·) := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    obtain ⟨n, -, hu⟩ := hmon
    exact hu.ne_zero rfl
  have hN : Module.FinitePresentation ℤ[T;T⁻¹] N := by
    by_contra hcon
    exact hd0 (zero_dvd_iff.1 ((isOrder_zero_of_not_finitePresentation hcon).dvd_dvd hd).1)
  have : IsNoetherianRing ℤ[T;T⁻¹] := LaurentPolynomial.isNoetherianRing ℤ
  have := finite_of_bijective_residueSum hq hF
  obtain ⟨s, r, P, hP⟩ :=
    exists_isPresentationMatrix_iff.2 (Module.finitePresentation_of_finite ℤ[T;T⁻¹] M)
  have hP' := hP.map_expandHom_of_bijective_residueSum hq hF
  obtain ⟨d₁, hd₁⟩ := exists_isOrder_laurent_int M
  have hq' : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hq
  have hd10 : d₁ ≠ 0 := by
    rintro rfl
    refine hd0 ?_
    have h1 : DvdMinors ℤ[T;T⁻¹] N 0 := by
      rw [dvdMinors_iff_of_isPresentationMatrix _ hP']
      intro c
      have h2 := hd₁.1 s r P hP c
      rw [zero_dvd_iff] at h2
      have h3 : ((P.map (expandHom q)).submatrix id c).det = expandHom q (P.submatrix id c).det :=
        by rw [RingHom.map_det]; rfl
      rw [h3, h2, map_zero]
    exact zero_dvd_iff.1 (hd.2 0 h1)
  obtain ⟨u, hu⟩ := (hP.isOrder_map_expandHom hq' hd₁ hd10 hP').associated hd
  obtain ⟨k, hk⟩ := int_isUnit_iff.1 u.isUnit
  obtain ⟨a, b, hab, ha, hb, hrange, hbr⟩ := exists_extremes_breadth hd10
  -- the coefficients of `d`
  obtain ⟨ε, hε, hmul⟩ : ∃ ε : ℤ, IsUnit ε ∧ ∀ n : ℤ,
      d.coeff (n + k) = ε * (expandHom q d₁).coeff n := by
    rw [← hu]
    rcases hk with hk | hk
    · refine ⟨1, isUnit_one, fun n => ?_⟩
      rw [hk, mul_comm, T, AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff n fun x _ => by omega]
    · refine ⟨-1, isUnit_one.neg, fun n => ?_⟩
      rw [hk, mul_neg, mul_comm, T, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
        AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff n fun x _ => by omega]
      ring
  have hsupp : ∀ n, d.coeff n ≠ 0 → (q : ℤ) * a + k ≤ n ∧ n ≤ (q : ℤ) * b + k := by
    intro n hn
    rw [← sub_add_cancel n k, hmul] at hn
    obtain ⟨i, hi⟩ : (q : ℤ) ∣ n - k := by
      by_contra hcon
      exact hn (by rw [coeff_expandHom_of_not_dvd _ _ hcon, mul_zero])
    rw [hi, coeff_expandHom_mul hq'] at hn
    have h := hrange i fun h0 => hn (by rw [h0, mul_zero])
    have hpos : (0 : ℤ) ≤ q := Int.natCast_nonneg q
    exact ⟨by nlinarith, by nlinarith⟩
  have hca : d.coeff ((q : ℤ) * a + k) ≠ 0 := by
    rw [hmul, coeff_expandHom_mul hq']
    exact mul_ne_zero hε.ne_zero ha
  have hcb : d.coeff ((q : ℤ) * b + k) ≠ 0 := by
    rw [hmul, coeff_expandHom_mul hq']
    exact mul_ne_zero hε.ne_zero hb
  refine ⟨d₁, hd₁, ⟨b, ?_, ?_⟩, ?_⟩
  · refine le_antisymm (Finset.max_le fun n hn => ?_)
      (Finset.le_max (Finsupp.mem_support_iff.2 hb))
    exact WithBot.coe_le_coe.2 (hrange n (Finsupp.mem_support_iff.1 hn)).2
  · obtain ⟨n, hn, hun⟩ := hmon
    have hnb : n = (q : ℤ) * b + k := le_antisymm (hsupp n hun.ne_zero).2
      (WithBot.coe_le_coe.1 (hn ▸ Finset.le_max (Finsupp.mem_support_iff.2 hcb)))
    rw [hnb, hmul, coeff_expandHom_mul hq'] at hun
    exact isUnit_of_mul_isUnit_right hun
  · rw [breadth_eq_of_extremes hca hcb hsupp, hbr]
    have h1 : (q : ℤ) * b + k - ((q : ℤ) * a + k) = ((q * (b - a).toNat : ℕ) : ℤ) := by
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    rw [h1, Int.toNat_natCast]
    rfl

end Module
