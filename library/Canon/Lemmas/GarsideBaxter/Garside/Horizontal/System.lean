import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Arc
import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Cross
import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Cycle
import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Generation

/-!
# The horizontal system of an affine Coxeter element

The simple horizontal roots form a horizontal system: they generate, their Euler form is that of
oriented cycles, and simples that contain no whole orbit have a common zero coordinate in some
rotation. For the last one, the sum of the simples is a multiple of `δ` plus a combination of
simples with a common zero; comparing Euler forms makes the difference of the coefficients
constant on orbits, hence nonpositive, so the multiple is zero.

* `GarsideBaxter.exists_coordAt_eq_zero`: the common zero coordinate.
* `GarsideBaxter.horizontalSystem`: the system.
-/

namespace GarsideBaxter

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}
  (hM : M.IsIrreducibleAffine) (hl : l.Nodup) (hmem : ∀ b, b ∈ l)

include hM hl hmem in
/-- A set of generators forming oriented cycles vanishes at a common coordinate of a rotation on
each of its subsets without a whole cycle. -/
theorem exists_coordAt_eq_zero {G : Finset (B → ℝ)} (hhor : ∀ g ∈ G, IsHorizontalRoot M l g)
    (hmap : ∀ g ∈ G, M.titsRepresentation (M.toCoxeterSystem.wordProd l) g ∈ G)
    (hgen : ∀ α, IsHorizontalRoot M l α →
      ∃ b : (B → ℝ) → ℝ, (∀ g, 0 ≤ b g) ∧ α = ∑ g ∈ G, b g • g)
    (htable : ∀ f ∈ G, ∀ g ∈ G, eulerForm M l f g = (if g = f then 1 else 0) -
      if g = M.titsRepresentation (M.toCoxeterSystem.wordProd l) f then 1 else 0)
    {S : Finset (B → ℝ)} (hS : S ⊆ G) (hleave : ∀ g ∈ S,
      ∃ k : ℕ, (M.titsRepresentation (M.toCoxeterSystem.wordProd l))^[k] g ∉ S) :
    ∃ (n : ℤ) (s : B), ∀ g ∈ S, coordAt M l n s g = 0 := by
  classical
  set c := M.toCoxeterSystem.wordProd l
  have hy : IsPeriodicPos M l (∑ g ∈ S, g) := by
    simpa using IsPeriodicPos.sum (S := S) (f := fun _ => (1 : ℝ)) (v := fun g => g)
      (fun _ _ => zero_le_one) fun g hg => (hhor g (hS hg)).isPeriodicPos hM hl hmem
  obtain ⟨m, n, s, T, f, hm, hval, hT, heq⟩ := hy.exists_eq_smul_add hM hl hmem
  choose! b hb using fun h (hh : h ∈ T) => hgen h (hT h hh).1
  -- the coefficients of `m δ` in the generators
  set d : (B → ℝ) → ℝ := fun g => (if g ∈ S then 1 else 0) - ∑ h ∈ T, f h * b h g with hd
  have hC : ∀ g, 0 ≤ ∑ h ∈ T, f h * b h g := fun g =>
    Finset.sum_nonneg fun h hh => mul_nonneg (hT h hh).2.1.le ((hb h hh).1 g)
  have hmd : m • nullVector M = ∑ g ∈ G, d g • g := by
    have h1 : ∑ g ∈ G, (if g ∈ S then (1 : ℝ) else 0) • g = ∑ g ∈ S, g := by
      simp [ite_smul, Finset.sum_ite_mem, Finset.inter_eq_right.2 hS]
    have h2 : ∑ h ∈ T, f h • h = ∑ g ∈ G, (∑ h ∈ T, f h * b h g) • g := by
      rw [Finset.sum_congr rfl fun h hh => congrArg (f h • ·) (hb h hh).2]
      simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    simp only [hd, sub_smul, Finset.sum_sub_distrib, h1, ← h2]
    rw [heq, add_sub_cancel_right]
  -- they are constant on orbits
  have hstep : ∀ e ∈ G, d e = d (M.titsRepresentation c e) := fun e he => by
    have h := congrArg (eulerForm M l e) hmd
    rw [map_smul, eulerForm_nullVector_right hmem, show eulerForm M l (nullVector M) e = 0 from
      (hhor e he).2.2, neg_zero, smul_zero, map_sum] at h
    rw [Finset.sum_congr rfl fun g hg => by rw [map_smul, htable e he g hg]] at h
    simp only [smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', if_pos he, if_pos (hmap e he)] at h
    linarith
  have hiter : ∀ e ∈ G, ∀ k : ℕ, (M.titsRepresentation c)^[k] e ∈ G ∧
      d e = d ((M.titsRepresentation c)^[k] e) := fun e he k => by
    induction k with
    | zero => exact ⟨he, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hmap _ ih.1, ih.2.trans (hstep _ ih.1)⟩
  have hdle : ∀ g ∈ G, d g ≤ 0 := fun g hg => by
    by_cases hgS : g ∈ S
    · obtain ⟨k, hk⟩ := hleave g hgS
      rw [(hiter g hg k).2]
      simpa [hd, hk] using hC _
    · simpa [hd, hgS] using hC g
  have hm0 : m = 0 := by
    refine le_antisymm ?_ hm
    have h : (m • nullVector M) s ≤ 0 := by
      rw [hmd, Finset.sum_apply]
      exact Finset.sum_nonpos fun g hg =>
        mul_nonpos_of_nonpos_of_nonneg (hdle g hg) ((hhor g hg).2.1 s)
    exact nonpos_of_mul_nonpos_left h (nullVector_pos hM s)
  refine ⟨n, s, ?_⟩
  rw [hm0, zero_mul, map_sum, Finset.sum_apply] at hval
  exact (Finset.sum_eq_zero_iff_of_nonneg fun g hg =>
    ((hhor g (hS hg)).apply_coxeter_pow hM hl hmem n).2.1 s).1 hval

/-- **The horizontal system** of the Coxeter element of an ordering: its simples are the simple
horizontal roots. -/
noncomputable def horizontalSystem : HorizontalSystem M l :=
  haveI spec := (exists_simples hM hl hmem).choose_spec
  haveI hhor := fun g hg => ((spec.1 g).1 hg).1
  haveI hmap : ∀ g ∈ (exists_simples hM hl hmem).choose,
      M.titsRepresentation (M.toCoxeterSystem.wordProd l) g ∈
        (exists_simples hM hl hmem).choose := fun g hg => (spec.1 _).2 (by
      simpa using ((spec.1 g).1 hg).apply_coxeter_pow hM hl hmem 1)
  haveI htable := eulerForm_eq_of_obtuse hM hl hmem hhor hmap
    (fun g hg h hh hne => ((spec.1 g).1 hg).cartanForm_nonpos ((spec.1 h).1 hh) hne)
    (fun e he f hf => ((spec.1 e).1 he).cartanForm_le_of_crossing hM hl hmem ((spec.1 f).1 hf))
  { simples := (exists_simples hM hl hmem).choose
    isRoot := fun g hg => (hhor g hg).1
    nonneg := fun g hg => (hhor g hg).2.1
    defect := fun g hg => (hhor g hg).2.2
    map_mem := hmap
    exists_combination := fun a ha ha0 had => spec.2 a ⟨ha, ha0, had⟩
    eulerForm_eq := htable
    exists_coordAt := fun _ hS hleave =>
      exists_coordAt_eq_zero hM hl hmem hhor hmap spec.2 htable hS hleave }

end GarsideBaxter
