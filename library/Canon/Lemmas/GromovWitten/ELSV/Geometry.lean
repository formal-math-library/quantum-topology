/-
The ELSV formula for the moduli spaces of stable curves.
-/
import Canon.Lemmas.GromovWitten.BranchMap.FormContinuity
import Canon.Lemmas.GromovWitten.BranchMap.PolarContinuity
import Canon.Lemmas.GromovWitten.CurveBundle.Degree
import Canon.Lemmas.GromovWitten.ELSV.EulerClasses
import Canon.Lemmas.GromovWitten.Hodge.Family
import Canon.Lemmas.GromovWitten.Hurwitz.Bridge.Count
import Canon.Lemmas.GromovWitten.Hurwitz.Count.Rotation
import Canon.Lemmas.GromovWitten.LocalDegree.BranchZero
import Canon.Lemmas.GromovWitten.Orbibundle.Extension

/-!
# The ELSV formula

A vector of the polar bundle over `M̄_{g,n}` prescribes the polar parts of a function at the marks.
Such a function exists where the pairing with the regular differentials vanishes, and the branch map
gives the centred power sums of its branch divisor.  The pairing and the branch map are a section of
the sum of the dual Hodge bundle and a trivial bundle, homogeneous and without zeros off the zero
section.  So the integral of the quotient of the two Euler classes is the number of functions with
given critical values, which is the number of factorisations of a permutation into transpositions.

## Main results

* `GromovWitten.integral_eq_ncard_factorisations`: the integral of the quotient.
* `GromovWitten.satisfiesElsv_hodgeClass`: the ELSV formula.
-/

open Set Filter Topology StableMappingClass.Moduli StableMappingClass.Recon
open Homfly.TorusKnot
open scoped Nat

noncomputable section

namespace GromovWitten

open StableNodalCurve (Moduli)
open FurtherTheory CurveBundle

variable {g n : ℕ} {μ k : Fin n → ℕ}

/-- The coordinates of the polar bundle can be numbered. -/
theorem nonempty_equiv_polarCoordinates (hμ : ∀ i, 0 < μ i) :
    Nonempty (Fin (∑ i, μ i) ≃ Σ i : Fin n, Unit ⊕ Fin (μ i - 1)) := by
  refine ⟨(Fintype.equivFinOfCardEq ?_).symm⟩
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hμ i
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- There are different numbers with the sum zero. -/
theorem exists_injective_sum_eq_zero (r : ℕ) :
    ∃ β : Fin (r + 1) → ℂ, Function.Injective β ∧ ∑ i, β i = 0 := by
  refine ⟨fun i => (i : ℂ) - r / 2, fun i j h => ?_, ?_⟩
  · exact Fin.ext (by exact_mod_cast sub_left_injective h)
  · have h1 := Finset.sum_range_id_mul_two (r + 1)
    rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range fun i => (i : ℂ), ← Nat.cast_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sub_eq_zero, ← mul_div_assoc, eq_div_iff two_ne_zero]
    exact_mod_cast h1

/-- **The quotient of the Euler classes counts factorisations.** -/
theorem integral_eq_ncard_factorisations {m r : ℕ} (hg : 2 < 2 * g + n) (hμ : ∀ i, 0 < μ i)
    (hm : 0 < m) (hk : ∀ i, k i * μ i = m) (hr : r + 3 = 2 * g + n + ∑ i, μ i)
    (hbig : 2 * g ≤ ∑ i, μ i) (eP : Fin (∑ i, μ i) ≃ Σ i : Fin n, Unit ⊕ Fin (μ i - 1))
    (hw : ∀ _i, 0 < _) (hW : ∀ _i, 0 < _) {a : ComplexCohomology (Moduli g n)}
    (ha : a * ((polarBundle g μ k).reindex eP).euler hw hg =
      (((hodgeBundle g n).dual.power m).sum (trivial g n fun l : Fin r => m * (l.1 + 2))).euler
        hW hg) :
    DeligneMumford.integral g n a = (factorisations μ (r + 1)).ncard := by
  have := t2Space g n
  have := compactSpace_moduli g n
  obtain ⟨z, hz⟩ := exists_isMarkCoordinates g n (∑ i, μ i)
  have hN : ∀ i, μ i ≤ ∑ i, μ i := fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  set V := (polarBundle g μ k).reindex eP with hV
  set V' := (hodgeBundle g n).dual.power m with hV'
  let f : ∀ C, V.fibre C → V'.fibre C := fun C v => polarForm hz C v
  have hf : ∀ (C C') (e) (he : IsNodalIso C C' e) (v), f C' (V.map e he v) = V'.map e he (f C v) :=
    fun _ _ _ he v => polarForm_map hz hN m he v
  have hfs : ∀ C t v, f C (V.dilate C t v) = V'.dilate C t (f C v) := fun C t v =>
    polarForm_dilate hz hk t v
  have hc : ∀ {C} (F : CoverDiscs C) (hN), ContinuousOn (fun q : (Fin F.paramDim → ℂ) × _ =>
      V'.frame F hN q.1 (f _ ((V.frame F hN q.1).symm q.2)))
        ((V.base F hN ∩ V'.base F hN) ×ˢ univ) := fun F hN' =>
    hz.continuousOn_polarForm (fun i => (hN i).trans (Nat.le_succ _)) m eP F hN'
  obtain ⟨β, hβ, hβ0⟩ := exists_injective_sum_eq_zero r
  -- the branch map, extended
  have hw1 : ∀ i : Fin g, 0 < m * 1 := fun _ => by omega
  have hS : IsClosed {x : V.Total | Total.map f hf x ∈ range V'.zeroSection} :=
    (V'.orbibundle hw1 hg).isClosed_range_zero.preimage (Total.continuous_map_of_frames hg hc)
  have hSs : ∀ x : V.Total, Total.map f hf x ∈ range V'.zeroSection → ∀ t : ℂ,
      Total.map f hf (t • x) ∈ range V'.zeroSection := fun x hx t => by
    obtain ⟨C, v, rfl⟩ := x.exists_mk
    refine (Total.mk_mem_range_zeroSection (V := V')).2 ?_
    rw [hfs, (Total.mk_mem_range_zeroSection (V := V')).1 hx, map_zero]
  obtain ⟨Φ, hΦ, hΦs⟩ := (V.orbibundle hw hg).exists_extension (k := r) hS
    (w' := fun l => m * (l.1 + 2)) (f := branchMap (μ := μ) (k := k) z r) hSs
    (fun l => Nat.mul_pos hm (Nat.succ_pos _))
    ((continuousOn_branchMap hg hz hN hμ r eP).mono fun x hx C v h => by
      subst h
      exact (Total.mk_mem_range_zeroSection (V := V')).1 hx)
    fun x hx t => funext fun l => branchMap_smul hz hN hμ hm hk t x l
  have h0 : ∀ x, Total.map f hf x ∈ range V'.zeroSection → Φ x = 0 → x ∈ range V.zeroSection := by
    intro x hx h0
    obtain ⟨C, v, rfl⟩ := x.exists_mk
    rw [hΦ hx] at h0
    exact Total.mk_mem_range_zeroSection.2 (eq_zero_of_branchMap hz hN hμ hr
      (Total.mk_mem_range_zeroSection.1 hx) h0)
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn => by
    subst hn
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hbig
    omega
  have hμ0 : ∑ i, μ i ≠ 0 := ((hμ ⟨0, hn⟩).trans_le (hN _)).ne'
  obtain ⟨Z, hZ, hZ1, hZc⟩ := exists_finset_solutions (m := m) (k := k) eP hz hN hμ hn hg hr hw hβ
    hβ0
  refine (integral_eq_sum_solutions hg hw hμ0 finSumFinEquiv.symm (by omega) hW hf hc hfs
    Φ.continuous hΦs h0 (b := fun l => ∑ j, β j ^ (l.1 + 2)) (Z := Z) (fun x => ?_) (fun x hx => ?_)
    ha).trans ?_
  · exact (and_congr_right fun hx => ⟨(hΦ hx).symm.trans, (hΦ hx).trans⟩).trans (hZ x).symm
  · exact isRegularZero_shift (r := r + 1) hg hz hμ hN (by omega) (by omega) eP finSumFinEquiv.symm
      hw _ Φ.continuous (fun C v h => hΦ ((Total.mk_mem_range_zeroSection (V := V')).2 h)) hβ
      (funext fun l => by simp [centredPowerSums, hβ0]) ((hZ x).1 hx).1
      ((hΦ ((hZ x).1 hx).1).trans ((hZ x).1 hx).2)
  · rw [← hZc, Finset.sum_congr rfl fun x hx => by rw [hZ1 x hx]]
    simp

/-- **The ELSV formula** for the Chern classes of the Hodge bundle. -/
theorem satisfiesElsv_hodgeClass : SatisfiesElsv DeligneMumford.data hodgeClass := by
  intro g n hg
  refine ⟨2 * g, fun w hw => ?_⟩
  have hg' : 2 < 2 * g + (n + 1) := by omega
  have hM := DeligneMumford.isDeligneMumford_data
  let μ : Fin (n + 1) → ℕ := fun i => w i
  have hμ : ∀ i, 0 < μ i := fun i => (w i).pos
  have hle : ∀ i, μ i ≤ ∑ i, μ i := fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  -- the weights
  let m := ∏ i, μ i
  let k : Fin (n + 1) → ℕ := fun i => ∏ j ∈ Finset.univ.erase i, μ j
  have hm : 0 < m := Finset.prod_pos fun i _ => hμ i
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hk : ∀ i, k i * μ i = m := fun i => Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have hk0 : ∀ i, 0 < k i := fun i => Nat.pos_of_mul_pos_right ((hk i).symm ▸ hm)
  obtain ⟨r, hr⟩ : ∃ r, r + 3 = 2 * g + (n + 1) + ∑ i, μ i :=
    ⟨2 * g + (n + 1) + ∑ i, μ i - 3, by omega⟩
  obtain ⟨eP⟩ := nonempty_equiv_polarCoordinates hμ
  have hwP : ∀ i : Σ i : Fin (n + 1), Unit ⊕ Fin (μ i - 1), 0 < Sum.elim (fun _ => k i.1 * 1)
      (fun j : Fin (μ i.1 - 1) => k i.1 * (μ i.1 - (j.1 + 1))) i.2 := by
    rintro ⟨i, _ | j⟩
    · simpa using hk0 i
    · exact Nat.mul_pos (hk0 i) (by have := j.2; simp only at this ⊢; omega)
  have hwF : ∀ i, 0 < Sum.elim (fun _ : Fin g => m * 1) (fun l : Fin r => m * (l.1 + 2)) i := by
    rintro (_ | l)
    · simpa using hm
    · exact Nat.mul_pos hm (Nat.succ_pos _)
  -- the quotient of the Euler classes
  obtain ⟨u, hu⟩ := isUnit_polarEuler hM hg' w hm'
  let a := branchEuler DeligneMumford.data hodgeClass g (n + 1) (r + 1) m * ↑u⁻¹
  have ha : a * polarEuler DeligneMumford.data g w m =
      branchEuler DeligneMumford.data hodgeClass g (n + 1) (r + 1) m := by
    rw [← hu, Units.inv_mul_cancel_right]
  have h1 := integral_eq_ncard_factorisations hg' hμ hm hk hr ((hw 0).trans (hle 0)) eP
    (fun i => hwP (eP i)) hwF (a := a.1) (((congrArg _ ((euler_reindex _ hg' hwP eP).trans
      (euler_polarBundle hg' w hk hwP))).trans (congrArg Subtype.val ha)).trans
        (euler_branchTarget hg' hm r hwF).symm)
  have h2 := integral_eq_of_mul_polarEuler_eq hM hg' isHodgeFamily_hodgeClass w hm' (r := r + 1)
    (by omega) ha
  have h4 : (2 * (g : ℤ) - 1 + n + (∑ i, (w i : ℕ) : ℕ)) = ((r + 1 : ℕ) : ℤ) := by
    have : ∑ i, μ i = ∑ i, (w i : ℕ) := rfl
    omega
  rw [h4, coeff_cumulant_factorizationSeries_eq_factorisations,
    div_eq_iff (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), mul_comm]
  exact h1.symm.trans h2

end GromovWitten
