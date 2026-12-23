import Canon.Lemmas.Skein.Threading
import Mathlib.Data.Fintype.Sort
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Cables of cables

Parallel copies of the parallel copies of a framed knot are parallel copies of the knot.  So
colouring a component of a framed link by the power `P ^ k` of a polynomial is the same as colouring
`k` parallel copies of it by `P`.

## Main results

* `Published2.CableOfCable.exists_equiv_increasing`: disjoint intervals listed in increasing order.
* `Published2.CableOfCable.mk_cable_cableBands`: the cable of a cable.
* `Published2.CableOfCable.threadFamily_cableBands`: colouring parallel copies.
-/

open Set Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace Published2.CableOfCable

open Skein

/-- Finitely many disjoint closed intervals can be listed in increasing order. -/
theorem exists_equiv_increasing {σ : Type*} [Fintype σ] {u v : σ → ℝ} (huv : ∀ s, u s ≤ v s)
    (hd : Pairwise fun s t => Disjoint (Icc (u s) (v s)) (Icc (u t) (v t))) :
    ∃ e : Fin (Fintype.card σ) ≃ σ, ∀ a b, a < b → v (e a) < u (e b) := by
  have hu : Function.Injective u := fun s t h => by
    by_contra hst
    exact Set.disjoint_left.1 (hd hst) (left_mem_Icc.2 (huv s))
      (by rw [h]; exact left_mem_Icc.2 (huv t))
  let : LinearOrder σ := LinearOrder.lift' u hu
  refine ⟨(monoEquivOfFin σ rfl).toEquiv, fun a b hab => ?_⟩
  have h1 : u (monoEquivOfFin σ rfl a) < u (monoEquivOfFin σ rfl b) :=
    (monoEquivOfFin σ rfl).lt_iff_lt.2 hab
  by_contra h
  exact Set.disjoint_left.1 (hd ((monoEquivOfFin σ rfl).injective.ne hab.ne))
    ⟨h1.le, not_lt.1 h⟩ (left_mem_Icc.2 (huv _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The component that a parallel copy runs along. -/
def component {n : ℕ} {k : Fin n → ℕ} (l : Fin (∑ i, k i)) : Fin n :=
  (finSigmaFinEquiv.symm l).1

/-- The height of the middle of a parallel copy in its band. -/
def centre {n : ℕ} {k : Fin n → ℕ} (l : Fin (∑ i, k i)) : ℝ :=
  stripCentre (k (component l)) (finSigmaFinEquiv.symm l).2

/-- The half width of a parallel copy in its band. -/
def width {n : ℕ} {k : Fin n → ℕ} (l : Fin (∑ i, k i)) : ℝ :=
  stripWidth (k (component l))

theorem width_pos {n : ℕ} {k : Fin n → ℕ} (l : Fin (∑ i, k i)) : 0 < width l :=
  stripWidth_pos ((Nat.zero_le _).trans_lt (finSigmaFinEquiv.symm l).2.2)

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The parallel copies of a band in coordinates. -/
theorem cableBands_apply {n : ℕ} (b : Fin n → ℝ × ℝ → M) (k : Fin n → ℕ) (l : Fin (∑ i, k i))
    (s t : ℝ) : cableBands b k l (s, t) = b (component l) (s, centre l + width l * t) := by
  simp only [cableBands, subBandFamily, subBand, widthAffine, component, centre, width]
  congr 2
  ring

/-- The lower end of a parallel copy of a parallel copy. -/
def lower {n : ℕ} {k : Fin n → ℕ} (m : Fin (∑ i, k i) → ℕ) (x : (l : Fin (∑ i, k i)) × Fin (m l)) :
    ℝ :=
  centre x.1 + width x.1 * (stripCentre (m x.1) x.2 - stripWidth (m x.1))

/-- The upper end of a parallel copy of a parallel copy. -/
def upper {n : ℕ} {k : Fin n → ℕ} (m : Fin (∑ i, k i) → ℕ) (x : (l : Fin (∑ i, k i)) × Fin (m l)) :
    ℝ :=
  centre x.1 + width x.1 * (stripCentre (m x.1) x.2 + stripWidth (m x.1))

theorem lower_lt_upper {n : ℕ} {k : Fin n → ℕ} (m : Fin (∑ i, k i) → ℕ)
    (x : (l : Fin (∑ i, k i)) × Fin (m l)) : lower m x < upper m x := by
  have h := stripWidth_pos ((Nat.zero_le _).trans_lt x.2.2)
  have := mul_pos (width_pos x.1) h
  simp only [lower, upper]
  nlinarith

/-- A parallel copy of a parallel copy lies inside the copy. -/
theorem subset_Icc {n : ℕ} {k : Fin n → ℕ} (m : Fin (∑ i, k i) → ℕ)
    (x : (l : Fin (∑ i, k i)) × Fin (m l)) :
    centre x.1 - width x.1 ≤ lower m x ∧ upper m x ≤ centre x.1 + width x.1 := by
  have h1 := neg_one_le_stripCentre_sub x.2.2
  have h2 := stripCentre_add_le_one x.2.2
  have h3 := width_pos x.1
  simp only [lower, upper]
  constructor <;> nlinarith

theorem neg_one_le {n : ℕ} {k : Fin n → ℕ} (m : Fin (∑ i, k i) → ℕ)
    (x : (l : Fin (∑ i, k i)) × Fin (m l)) : -1 ≤ centre x.1 - width x.1 :=
  neg_one_le_stripCentre_sub (finSigmaFinEquiv.symm x.1).2.2

theorem le_one {n : ℕ} {k : Fin n → ℕ} (m : Fin (∑ i, k i) → ℕ)
    (x : (l : Fin (∑ i, k i)) × Fin (m l)) : centre x.1 + width x.1 ≤ 1 :=
  stripCentre_add_le_one (finSigmaFinEquiv.symm x.1).2.2

theorem disjoint_Icc {n : ℕ} {k : Fin n → ℕ} (m : Fin (∑ i, k i) → ℕ)
    {x y : (l : Fin (∑ i, k i)) × Fin (m l)} (hc : component x.1 = component y.1) (h : x ≠ y) :
    Disjoint (Icc (lower m x) (upper m x)) (Icc (lower m y) (upper m y)) := by
  have key : ∀ x y : (l : Fin (∑ i, k i)) × Fin (m l), component x.1 = component y.1 → x.1 ≠ y.1 →
      (finSigmaFinEquiv.symm x.1).2.1 ≤ (finSigmaFinEquiv.symm y.1).2.1 →
      upper m x < lower m y := fun x y hc hxy hle => by
    have hlt : (finSigmaFinEquiv.symm x.1).2.1 < (finSigmaFinEquiv.symm y.1).2.1 := by
      refine hle.lt_of_ne fun he => hxy (finSigmaFinEquiv.symm.injective (Sigma.ext hc ?_))
      have hk : k (component x.1) = k (component y.1) := congrArg k hc
      exact (Fin.heq_ext_iff hk).2 he
    have h1 := stripCentre_add_lt_sub ((Nat.zero_le _).trans_lt (finSigmaFinEquiv.symm y.1).2.2) hlt
    have h2 : centre x.1 + width x.1 < centre y.1 - width y.1 := by
      simp only [centre, width, hc]
      exact h1
    exact (subset_Icc m x).2.trans_lt (h2.trans_le (subset_Icc m y).1)
  have hI : ∀ x y : (l : Fin (∑ i, k i)) × Fin (m l), upper m x < lower m y →
      Disjoint (Icc (lower m x) (upper m x)) (Icc (lower m y) (upper m y)) := fun x y hxy =>
    Set.disjoint_left.2 fun z hz hz' => absurd (hz'.1.trans hz.2) (not_le.2 hxy)
  obtain ⟨l, j⟩ := x
  obtain ⟨l', j'⟩ := y
  by_cases hl : l = l'
  · subst hl
    have hj : j ≠ j' := fun e => h (by rw [e])
    have hpos : 0 < m l := (Nat.zero_le _).trans_lt j.2
    have key' : ∀ a a' : Fin (m l), a < a' → upper m ⟨l, a⟩ < lower m ⟨l, a'⟩ := fun a a' haa => by
      have h1 := stripCentre_add_lt_sub hpos haa
      have h2 := width_pos l
      simp only [lower, upper]
      nlinarith
    rcases lt_or_gt_of_ne hj with hjj | hjj
    · exact hI _ _ (key' _ _ hjj)
    · exact (hI _ _ (key' _ _ hjj)).symm
  · rcases le_total (finSigmaFinEquiv.symm l).2.1 (finSigmaFinEquiv.symm l').2.1 with hle | hle
    · exact hI _ _ (key _ _ hc hl hle)
    · exact (hI _ _ (key _ _ hc.symm (Ne.symm hl) hle)).symm

/-- The number of parallel copies of a component in the cable of a cable. -/
def copies {n : ℕ} {k : Fin n → ℕ} (m : Fin (∑ i, k i) → ℕ) (i : Fin n) : ℕ :=
  ∑ l : {l : Fin (∑ i, k i) // component l = i}, m l

variable [IsManifold I ∞ M] [T2Space M]

/-- **Cables of cables.**  Parallel copies of the parallel copies of a framed link are isotopic to
parallel copies of the link. -/
theorem bandIsotopic_cable_cableBands {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (k : Fin n → ℕ) (m : Fin (∑ i, k i) → ℕ) :
    (cable I b (copies m)).BandIsotopic (cable I (cableBands b k) m) := by
  let ι (i : Fin n) (x : (l : {l : Fin (∑ i, k i) // component l = i}) × Fin (m l)) :
      (l : Fin (∑ i, k i)) × Fin (m l) := ⟨x.1, x.2⟩
  have hι : ∀ i, Function.Injective (ι i) := by
    rintro i ⟨⟨l, hl⟩, j⟩ ⟨⟨l', hl'⟩, j'⟩ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl : l = l' := h1
    obtain rfl : j = j' := eq_of_heq h2
    rfl
  have hcard : ∀ i, Fintype.card ((l : {l : Fin (∑ i, k i) // component l = i}) × Fin (m l)) =
      copies m i := fun i => by
    rw [Fintype.card_sigma]
    exact Finset.sum_congr rfl fun l _ => Fintype.card_fin _
  choose e he using fun i => exists_equiv_increasing (u := fun x => lower m (ι i x))
    (v := fun x => upper m (ι i x)) (fun x => (lower_lt_upper m _).le) fun x y hxy =>
      disjoint_Icc m (x.1.2.trans y.1.2.symm) ((hι i).ne hxy)
  refine FramedLink.cable_bandIsotopic hb (copies m)
    (fun i a => if h : a < copies m i then lower m (ι i (e i ⟨a, by rwa [hcard]⟩)) else 0)
    (fun i a => if h : a < copies m i then upper m (ι i (e i ⟨a, by rwa [hcard]⟩)) else 0)
    (fun i a ha => ?_) (fun i a ha => ?_) (fun i a ha => ?_) (fun i a ha a' haa => ?_) _ ?_
  · rw [dif_pos ha, dif_pos ha]
    exact lower_lt_upper m _
  · rw [dif_pos ha]
    exact (neg_one_le m _).trans (subset_Icc m _).1
  · rw [dif_pos ha]
    exact (subset_Icc m _).2.trans (le_one m _)
  · rw [dif_pos ha, dif_pos (haa.trans ha)]
    exact he i _ _ haa
  · rw [coe_cable_eq_bandSet_cableBands (hb.cableBands k), bandSet_cableBands_eq]
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_image, mem_prod, mem_univ, true_and, Prod.exists,
      Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨l, s, t, ⟨j, hj, ht⟩, rfl⟩
      have ha := ((e (component l)).symm ⟨⟨l, rfl⟩, ⟨j, hj⟩⟩).2
      refine ⟨component l, s, centre l + width l * t,
        ⟨((e (component l)).symm ⟨⟨l, rfl⟩, ⟨j, hj⟩⟩).1, by rwa [← hcard], ?_⟩,
        (cableBands_apply b k l s t).symm⟩
      rw [dif_pos (by rwa [← hcard]), dif_pos (by rwa [← hcard])]
      simp only [Fin.eta, Equiv.apply_symm_apply]
      obtain ⟨h1, h2⟩ := abs_le.1 ht
      have h3 := width_pos l
      simp only [ι, lower, upper]
      constructor <;> nlinarith
    · rintro ⟨i, s, t, ⟨a, ha, ht⟩, rfl⟩
      rw [dif_pos ha, dif_pos ha] at ht
      obtain ⟨⟨⟨l, hl⟩, j⟩, hy⟩ : ∃ y, y = e i ⟨a, by rwa [hcard]⟩ := ⟨_, rfl⟩
      rw [← hy] at ht
      simp only [ι, lower, upper] at ht
      have h3 := width_pos l
      have h4 : centre l + width l * ((t - centre l) / width l) = t := by
        rw [mul_div_cancel₀ _ h3.ne']
        ring
      refine ⟨l, s, (t - centre l) / width l, ⟨j, j.2, abs_le.2 ⟨?_, ?_⟩⟩, ?_⟩
      · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ h3]
        linarith [ht.1]
      · rw [sub_le_iff_le_add, div_le_iff₀ h3]
        linarith [ht.2]
      · rw [cableBands_apply, h4, hl]

variable {R : Type*} [CommRing R] (o : Manifold.Orientation I M) (A : Rˣ)

/-- The class of the cable of a cable. -/
theorem mk_cable_cableBands {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (k : Fin n → ℕ) (m : Fin (∑ i, k i) → ℕ) :
    SkeinModule.mk o R A (cable I (cableBands b k) m) =
      SkeinModule.mk o R A (cable I b (copies m)) :=
  (SkeinModule.mk_eq_of_isotopic o R A (FramedLink.BandIsotopic.isotopic
    (bandIsotopic_cable_cableBands hb k m))).symm

/-- **Colouring parallel copies.**  Colouring each of the `k i` parallel copies of the `i`-th
component of a framed link by the polynomial `P i` is colouring the component by the power
`P i ^ k i`. -/
theorem threadFamily_cableBands {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (k : Fin n → ℕ) (P : Fin n → R[X]) :
    threadFamily o A (fun l => P (component l)) (cableBands b k) =
      threadFamily o A (fun i => P i ^ k i) b := by
  set Φ : MvPolynomial (Fin n) R →ₗ[R] SkeinModule o R A :=
    (MvPolynomial.basisMonomials (Fin n) R).constr R fun K => SkeinModule.mk o R A (cable I b K)
  have hΦ : ∀ K : Fin n → ℕ, Φ (∏ i, MvPolynomial.X i ^ K i) = SkeinModule.mk o R A (cable I b K) :=
    fun K => by
      have h : ∏ i, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ K i =
          MvPolynomial.basisMonomials (Fin n) R (Finsupp.equivFunOnFinite.symm K) := by
        refine Eq.trans ?_ (MvPolynomial.monomial_eq (a := (1 : R))).symm
        rw [map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
        rfl
      rw [h, Module.Basis.constr_basis]
      rfl
  have h1 : threadFamily o A (fun i => P i ^ k i) b =
      Φ (∏ i, aeval (MvPolynomial.X i) (P i ^ k i)) := by
    rw [← threadSum_prod_pow, map_threadSum, thread_eq_threadSum]
    exact congrArg _ (funext fun K => (hΦ K).symm)
  have h2 : threadFamily o A (fun l => P (component l)) (cableBands b k) =
      Φ (∏ l : Fin (∑ i, k i), aeval (MvPolynomial.X (component l)) (P (component l))) := by
    rw [← threadSum_prod_pow (fun l : Fin (∑ i, k i) => P (component l)), map_threadSum,
      thread_eq_threadSum]
    refine congrArg _ (funext fun m => ?_)
    rw [mk_cable_cableBands o A hb, ← hΦ]
    refine congrArg Φ ?_
    rw [← Fintype.prod_fiberwise (component : Fin (∑ i, k i) → Fin n)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [copies, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun l _ => by rw [l.2]
  rw [h1, h2]
  refine congrArg Φ ?_
  rw [← finSigmaFinEquiv.prod_comp, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [component, Equiv.symm_apply_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    map_pow]

end Published2.CableOfCable

end
