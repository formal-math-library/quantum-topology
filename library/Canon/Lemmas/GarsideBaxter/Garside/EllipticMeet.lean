import Canon.Lemmas.GarsideBaxter.Artin.Elliptic
import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Splitting
import Canon.Lemmas.GarsideBaxter.Garside.ParabolicMeet
import Canon.Lemmas.GarsideBaxter.Garside.SimpleBasis
import Canon.Lemmas.GarsideBaxter.NonCrossing.ParabolicInterval

/-!
# Meets with an elliptic element

Let `c` be the product of an ordering of the indices of an irreducible affine Coxeter matrix and
`a` an element of `[1, c]` whose complement is not horizontal. A power of `c` carries `a` below
the product of all letters but one. There the simple system of any other element `b` cuts out the
greatest element below both that product and `b`, so that `a` and `b` have a meet.

* `GarsideBaxter.exists_greatest_belowParabolic`: the greatest part below a maximal parabolic.
* `GarsideBaxter.exists_meet_of_not_horizontal`: the meet.
* `GarsideBaxter.HorizontalSystem.exists_pre_meet`: the meet in the germ of the interval.
-/

namespace GarsideBaxter

open CoxeterSystem Module Submodule

section Order

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The product of a part of a reduced factorisation lies below the element and is reduced. -/
theorem IsReducedFactorization.filter {u : W} {L : List W} (h : IsReducedFactorization cs u L)
    (p : W → Bool) :
    IsReducedFactorization cs (L.filter p).prod (L.filter p) ∧
      (L.filter p).prod ∈ reflectionInterval cs u := by
  suffices key : ∀ ω : List W, (∀ t ∈ ω, cs.IsReflection t) → ∃ ts : List W,
      (∀ t ∈ ts, cs.IsReflection t) ∧ (ω.filter p).prod * ts.prod = ω.prod ∧
        (ω.filter p).length + ts.length = ω.length by
    obtain ⟨ts, hts, hprod, hlen⟩ := key L h.isReflection
    have hf : ∀ t ∈ L.filter p, cs.IsReflection t := fun t ht =>
      h.isReflection t (List.mem_filter.1 ht).1
    have h1 := reflectionLength_prod_le cs hf
    have h2 := reflectionLength_prod_le cs hts
    have h3 := reflectionLength_mul_le cs (L.filter p).prod ts.prod
    rw [hprod, h.prod_eq, ← h.length_eq] at h3
    refine ⟨⟨hf, rfl, by omega⟩, (mem_reflectionInterval cs).2 ?_⟩
    rw [← h.length_eq, show (L.filter p).prod⁻¹ * u = ts.prod by
      rw [← h.prod_eq, ← hprod, inv_mul_cancel_left]]
    omega
  intro ω hω
  induction ω with
  | nil => exact ⟨[], by simp, by simp, rfl⟩
  | cons t ω ih =>
    obtain ⟨ts, hts, hprod, hlen⟩ := ih fun s hs => hω s (List.mem_cons_of_mem t hs)
    cases hp : p t with
    | true =>
      exact ⟨ts, hts, by simp [hp, mul_assoc, hprod],
        by simp only [List.filter_cons, hp, if_true, List.length_cons]; omega⟩
    | false =>
      refine ⟨((ω.filter p).prod⁻¹ * t * (ω.filter p).prod) :: ts, ?_, ?_, ?_⟩
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨by simpa using (hω t List.mem_cons_self).conj (ω.filter p).prod⁻¹, hts⟩
      · simp [hp, mul_assoc, ← hprod]
      · simp only [List.filter_cons, hp, Bool.false_eq_true, if_false, List.length_cons]
        omega

/-- In the germ of an interval, left divisibility is lying below. -/
theorem pre_iff_mem_reflectionInterval (cs : CoxeterSystem M W) (w : W)
    (x y : (coxeterBalanced cs w).belowSet) :
    (coxeterBalanced cs w).toPreGerm.Pre x y ↔ (x : W) ∈ reflectionInterval cs (y : W) := by
  constructor
  · rintro ⟨z, hz, hlen⟩
    rw [mem_reflectionInterval, ← eq_inv_mul_of_mul_eq hz]
    exact hlen
  · intro h
    have hxy : (x : W) * ((x : W)⁻¹ * y) = y := mul_inv_cancel_left _ _
    exact ⟨⟨(x : W)⁻¹ * y, BalancedInterval.mem_belowSet_of_right (a := (x : W))
      (hxy.symm ▸ y.2) (hxy.symm ▸ (mem_reflectionInterval _).1 h)⟩, hxy,
      (mem_reflectionInterval _).1 h⟩

end Order

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}
variable (hM : M.IsIrreducibleAffine) (hl : l.Nodup) (hmem : ∀ b, b ∈ l)

include hM hl hmem in
/-- Every element of the interval has a greatest part below the product of all letters but
one. -/
theorem exists_greatest_belowParabolic (s : B) {b : M.Group}
    (hb : b ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)) :
    ∃ m ∈ belowParabolic M l {s}ᶜ, m ∈ reflectionInterval M.toCoxeterSystem b ∧
      ∀ e ∈ belowParabolic M l {s}ᶜ, e ∈ reflectionInterval M.toCoxeterSystem b →
        e ∈ reflectionInterval M.toCoxeterSystem m := by
  classical
  have hker := finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM
  have : Finite (M.restrict ({s}ᶜ : Set B)).Group :=
    finite_restrict_group hM ((Set.ne_univ_iff_exists_notMem _).2 ⟨s, by simp⟩)
  obtain ⟨L, hL, hcone⟩ := exists_simpleBasis hM hl hmem hb
  set p : M.Group → Bool := fun t => decide (positiveRoot M t s = 0) with hp
  obtain ⟨hLf, hmb⟩ := hL.filter p
  set m := (L.filter p).prod
  have hmc := mem_reflectionInterval_of_le ((mem_reflectionInterval _).1 hmb) hb
  have hMm := hLf.intervalSpace_eq hl hmem hker hmc
  have hsupp : intervalSpace M m ≤ LinearMap.ker (LinearMap.proj s : (B → ℝ) →ₗ[ℝ] ℝ) := by
    rw [hMm, span_le]
    rintro _ ⟨t, ht, rfl⟩
    simpa [p] using (List.mem_filter.1 ht).2
  refine ⟨m, mem_belowParabolic_of_supported _ hl hmem hker hmc fun x hx r hr => ?_, hmb,
    fun e he heb => ?_⟩
  · obtain rfl : r = s := by simpa using hr
    exact hsupp hx
  have hec := belowParabolic_subset hl hmem hker _ he
  obtain ⟨ξ, hξ, hξm⟩ := exists_mem_interior_dotProduct_eq_zero hM (S := intervalSpace M m)
    fun h => (nullVector_pos hM s).ne' (hsupp h)
  refine (mem_reflectionInterval _).2
    (le_of_intervalSpace_le hl hmem hker hmc hξ hξm hec ?_)
  obtain ⟨K, hK⟩ := exists_isReducedFactorization M.toCoxeterSystem e
  rw [hK.intervalSpace_eq hl hmem hker hec, span_le]
  rintro _ ⟨t, ht, rfl⟩
  have hte := hK.isReflectionBelow ht
  have hts : positiveRoot M t s = 0 := intervalSpace_parabolicCoxeter_le hl hmem hker _
    (intervalSpace_le he hte.positiveRoot_mem_intervalSpace) s (by simp)
  obtain ⟨d, hd, hsum⟩ := hcone t (hte.of_mem heb)
  rw [← hsum] at hts ⊢
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hts
  refine sum_mem fun i _ => ?_
  rcases mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hd i)
    ((positiveRoot_spec (hL.isReflection _ (L.get_mem i))).2.1 s)).1 hts i (Finset.mem_univ i))
    with h | h
  · simp [h]
  · refine smul_mem _ _ (hMm ▸ subset_span ⟨L.get i, List.mem_filter.2 ⟨L.get_mem i, ?_⟩, rfl⟩)
    simpa [p] using h

include hM hl hmem in
/-- **Meets.** An element of the interval whose complement is not horizontal has a meet with
every element of the interval. -/
theorem exists_meet_of_not_horizontal {a b : M.Group}
    (ha : a ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l))
    (hv : ¬IsHorizontalElement M l (a⁻¹ * M.toCoxeterSystem.wordProd l))
    (hb : b ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)) :
    ∃ d ∈ reflectionInterval M.toCoxeterSystem a, d ∈ reflectionInterval M.toCoxeterSystem b ∧
      ∀ e ∈ reflectionInterval M.toCoxeterSystem a,
        e ∈ reflectionInterval M.toCoxeterSystem b →
          e ∈ reflectionInterval M.toCoxeterSystem d := by
  set c := M.toCoxeterSystem.wordProd l
  have hker := finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM
  obtain ⟨k, s, hk⟩ := exists_conj_mem_belowParabolic hM hl hmem ha fun h =>
    hv ⟨complement_mem_reflectionInterval ha, h⟩
  have : Finite (M.restrict ({s}ᶜ : Set B)).Group :=
    finite_restrict_group hM ((Set.ne_univ_iff_exists_notMem _).2 ⟨s, by simp⟩)
  set g := c ^ k
  have hconj : ∀ x y : M.Group, g * x * g⁻¹ ∈ reflectionInterval M.toCoxeterSystem (g * y * g⁻¹) ↔
      x ∈ reflectionInterval M.toCoxeterSystem y := fun x y => by
    rw [mem_reflectionInterval, mem_reflectionInterval,
      show (g * x * g⁻¹)⁻¹ * (g * y * g⁻¹) = g * (x⁻¹ * y) * g⁻¹ by group, reflectionLength_conj,
      reflectionLength_conj, reflectionLength_conj]
  obtain ⟨m, hm, hmb, hmax⟩ := exists_greatest_belowParabolic hM hl hmem s
    (zpow_conj_mem_reflectionInterval hb k)
  obtain ⟨d, hda, hdm, hd⟩ := exists_meet_belowParabolic hl hmem hker _ hk hm
  have e : ∀ x : M.Group, g * (g⁻¹ * x * g) * g⁻¹ = x := fun x => by group
  refine ⟨g⁻¹ * d * g, (hconj _ a).1 (by rw [e]; exact hda), (hconj _ b).1 ?_,
    fun x hxa hxb => (hconj x _).1 ?_⟩
  · rw [e]
    exact mem_reflectionInterval_of_le ((mem_reflectionInterval _).1 hdm) hmb
  · rw [e]
    exact hd _ ((hconj x a).2 hxa) (hmax _
      (mem_reflectionInterval_of_le ((mem_reflectionInterval _).1 ((hconj x a).2 hxa)) hk)
      ((hconj x b).2 hxb))

namespace HorizontalSystem

variable {H : HorizontalSystem M l}

include hl hmem hM in
/-- In the germ of the interval an element that is no complement of a horizontal one has a meet
with every element. -/
theorem exists_pre_meet
    (a : (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).belowSet)
    (ha : (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.rc a ∉
      (H.splitting hl hmem hM).carrier)
    (b : (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).belowSet) :
    ∃ d, (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.Pre d a ∧
      (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.Pre d b ∧
      ∀ e, (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.Pre e a →
        (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.Pre e b →
        (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.Pre e d := by
  have hpre := pre_iff_mem_reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)
  obtain ⟨d, hda, hdb, hd⟩ := exists_meet_of_not_horizontal hM hl hmem a.2
    (fun h => ha (show IsHorizontalElement M l _ by rwa [coe_rc_coxeterBalanced])) b.2
  exact ⟨⟨d, mem_reflectionInterval_of_le ((mem_reflectionInterval _).1 hda) a.2⟩, (hpre _ a).2 hda,
    (hpre _ b).2 hdb,
    fun e hea heb => (hpre e _).2 (hd e ((hpre e a).1 hea) ((hpre e b).1 heb))⟩

end HorizontalSystem

end GarsideBaxter
