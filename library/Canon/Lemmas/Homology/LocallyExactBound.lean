/-
Vanishing of the cohomology of a complex that is exact after localisation.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Fintype.BigOperators

/-!
# Complexes that are exact on a finite cover

Let `K` be a cochain complex of `A`-modules and `h` a family of `n` elements of `A` such that, in
each degree, the identity is `∑ i, h i • b i` for some endomorphisms `b i`, which need not commute
with the differential. If each class in degree at least `q₀` is killed by a power of each `h i`,
then the cohomology vanishes from degree `q₀ + n - 1` on.

The proof is a staircase in the Koszul bicomplex of the powers of `h`: a cocycle is lifted through
the weights `0, …, n`, enlarging the exponent each time, and is brought back by the contracting
homotopy that the endomorphisms `b i` give in each degree.
-/

open CategoryTheory Limits Finset

universe v u w

namespace CochainComplex.LocallyExact

variable {A : Type u} [CommRing A] {ι : Type w} [LinearOrder ι]

/-- The sign of `i` relative to the set `S`. -/
private def sign (i : ι) (S : Finset ι) : A := (-1) ^ (S.filter (· < i)).card

private lemma sign_mul_self (i : ι) (S : Finset ι) : sign (A := A) i S * sign i S = 1 := by
  rw [sign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

private lemma sign_insert (i l : ι) {S : Finset ι} (hl : l ∉ S) :
    sign (A := A) i (insert l S) = (if l < i then -1 else 1) * sign i S := by
  unfold sign
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (fun h' => hl (mem_filter.1 h').1), pow_succ']
  · rw [one_mul]

private lemma sign_erase (i l : ι) {S : Finset ι} (hl : l ∈ S) :
    sign (A := A) i (S.erase l) = (if l < i then -1 else 1) * sign i S := by
  have := sign_insert (A := A) i l (notMem_erase l S)
  rw [insert_erase hl] at this
  rw [this]
  split_ifs <;> ring

variable {M : Type v} [AddCommGroup M] [Module A M]

/-- The Koszul differential of the family `a` on functions of subsets. -/
private def diff (a : ι → A) (f : Finset ι → M) (S : Finset ι) : M :=
  ∑ i ∈ S, (sign i S * a i) • f (S.erase i)

/-- Rescaling a function of subsets by the products of `t`. -/
private def scale (t : ι → A) (f : Finset ι → M) (S : Finset ι) : M :=
  (∏ i ∈ S, t i) • f S

private lemma diff_add (a : ι → A) (f g : Finset ι → M) :
    diff a (f + g) = diff a f + diff a g := by
  funext S
  simp [diff, smul_add, sum_add_distrib]

private lemma diff_zero (a : ι → A) : diff a (0 : Finset ι → M) = 0 := by
  funext S
  simp [diff]

private lemma map_diff {M' : Type*} [AddCommGroup M'] [Module A M'] (φ : M →ₗ[A] M')
    (a : ι → A) (f : Finset ι → M) (S : Finset ι) :
    φ (diff a f S) = diff a (fun T => φ (f T)) S := by
  simp [diff]

omit [LinearOrder ι] in
private lemma scale_scale (s t : ι → A) (f : Finset ι → M) :
    scale s (scale t f) = scale (s * t) f := by
  funext S
  simp [scale, smul_smul, prod_mul_distrib]

private lemma diff_scale (a t : ι → A) (f : Finset ι → M) :
    diff (a * t) (scale t f) = scale t (diff a f) := by
  funext S
  rw [scale, diff, diff, smul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [scale, Pi.mul_apply, smul_smul, smul_smul, ← mul_prod_erase S t hi]
  congr 1
  ring

private lemma diff_diff (a : ι → A) (f : Finset ι → M) : diff a (diff a f) = 0 := by
  funext S
  simp only [diff, smul_sum, smul_smul, Pi.zero_apply]
  rw [sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i, l⟩ hp
    simp only [mem_sigma, mem_erase] at hp
    obtain ⟨hi, hli, hl⟩ := hp
    rw [erase_right_comm (a := l), ← add_smul, sign_erase l i hi, sign_erase i l hl]
    convert zero_smul A (f ((S.erase i).erase l)) using 2
    rcases lt_or_gt_of_ne hli with h | h <;> rw [if_pos h, if_neg h.le.not_gt] <;> ring
  · rintro ⟨i, l⟩ hp - h
    simp only [mem_sigma, mem_erase] at hp
    exact hp.2.1 (congrArg Sigma.fst h)
  · rintro ⟨i, l⟩ hp
    simp only [mem_sigma, mem_erase] at hp ⊢
    exact ⟨hp.2.2, hp.2.1.symm, hp.1⟩

variable [Fintype ι]

/-- A function killed by the Koszul differential is a differential, if the identity is a
combination of the family. -/
private lemma exists_diff_eq (a : ι → A) (b : ι → M →ₗ[A] M) (hb : ∑ i, a i • b i = LinearMap.id)
    (f : Finset ι → M) (hf : diff a f = 0) : ∃ g, diff a g = f := by
  refine ⟨fun S => ∑ l ∈ Sᶜ, sign (A := A) l S • b l (f (insert l S)), funext fun S => ?_⟩
  have h0 : (∑ l ∈ Sᶜ, sign (A := A) l S • b l (diff a f (insert l S))) = 0 := by
    simp [hf]
  rw [← add_zero (diff a _ S), ← h0]
  have hid : ∀ x : M, ∑ i, a i • b i x = x := fun x => by
    simpa using LinearMap.congr_fun hb x
  rw [← hid (f S), ← sum_add_sum_compl S (fun i => a i • b i (f S))]
  have hleft : diff a (fun S => ∑ l ∈ Sᶜ, sign (A := A) l S • b l (f (insert l S))) S =
      (∑ i ∈ S, a i • b i (f S)) + ∑ i ∈ S, ∑ l ∈ Sᶜ,
        (sign i S * a i * sign l (S.erase i)) • b l (f (insert l (S.erase i))) := by
    rw [diff, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [smul_sum, compl_erase, sum_insert (fun h => mem_compl.1 h hi), insert_erase hi,
      sign_erase i i hi, if_neg (lt_irrefl i), one_mul, smul_smul]
    congr 1
    · rw [show sign i S * a i * sign i S = sign (A := A) i S * sign i S * a i by ring,
        sign_mul_self, one_mul]
    · exact sum_congr rfl fun l _ => by rw [smul_smul]
  have hright : (∑ l ∈ Sᶜ, sign (A := A) l S • b l (diff a f (insert l S))) =
      (∑ l ∈ Sᶜ, a l • b l (f S)) + ∑ l ∈ Sᶜ, ∑ i ∈ S,
        (sign l S * (sign i (insert l S) * a i)) • b l (f ((insert l S).erase i)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun l hl => ?_
    rw [mem_compl] at hl
    rw [diff, map_sum, smul_sum, sum_insert hl, map_smul, smul_smul, erase_insert hl,
      sign_insert l l hl, if_neg (lt_irrefl l), one_mul, ← mul_assoc, sign_mul_self, one_mul]
    congr 1
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_smul]
  rw [hleft, hright, sum_comm (s := S), add_add_add_comm, ← sum_add_distrib]
  refine (congrArg _ (sum_eq_zero ?_)).trans (add_zero _)
  intro l hl
  rw [mem_compl] at hl
  rw [← sum_add_distrib]
  refine sum_eq_zero fun i hi => ?_
  have hil : i ≠ l := fun h => hl (h ▸ hi)
  rw [erase_insert_of_ne hil.symm, ← add_smul, sign_erase l i hi, sign_insert i l hl]
  convert zero_smul A (b l (f (insert l (S.erase i)))) using 2
  rcases lt_or_gt_of_ne hil with h | h <;> rw [if_pos h, if_neg h.le.not_gt] <;> ring

omit [LinearOrder ι] in
/-- The identity is a combination of the powers of a family if it is one of the family. -/
private lemma exists_pow_combination (h : ι → A) (b : ι → M →ₗ[A] M)
    (hb : ∑ i, h i • b i = LinearMap.id) (N : ℕ) :
    ∃ c : ι → M →ₗ[A] M, ∑ i, (h ^ N) i • c i = LinearMap.id := by
  let J : Ideal A := Ideal.span (Set.range h)
  have key : ∀ m : ℕ, LinearMap.id ∈ J ^ m • (⊤ : Submodule A (M →ₗ[A] M)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Submodule.mul_smul]
      rw [← hb]
      refine sum_mem fun i _ => Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) ?_
      have := Submodule.mem_map_of_mem (f := LinearMap.llcomp A M M M (b i)) ih
      rw [Submodule.map_smul''] at this
      exact Submodule.smul_mono le_rfl le_top this
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (I := J) (J := Ideal.span (Set.range (h ^ N)))
    (Ideal.span_le.2 <| by
      rintro _ ⟨i, rfl⟩
      exact ⟨N, Ideal.subset_span ⟨i, rfl⟩⟩)
    (Submodule.fg_span (Set.finite_range h))
  let Φ : (ι → M →ₗ[A] M) →ₗ[A] (M →ₗ[A] M) :=
    ∑ i, (h ^ N) i • LinearMap.proj i
  have hle : Ideal.span (Set.range (h ^ N)) • (⊤ : Submodule A (M →ₗ[A] M)) ≤
      LinearMap.range Φ := by
    refine Submodule.smul_le.2 fun r hr u _ => ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun A |>.1 hr
    refine ⟨fun i => c i • u, ?_⟩
    simp [Φ, sum_smul, smul_smul, mul_comm]
  obtain ⟨c, hc⟩ := hle (Submodule.smul_mono hm le_rfl (key m))
  exact ⟨c, by simpa [Φ] using hc⟩

end CochainComplex.LocallyExact

namespace CochainComplex

open LocallyExact

variable {A : Type u} [CommRing A] (K : CochainComplex (ModuleCat.{v} A) ℕ)

/-- An element of the annihilator of a cohomology class sends a representing cocycle to a
boundary. -/
private lemma smul_mem_range_of_smul_eq_zero {q : ℕ} (r : ℕ → A) {z : K.X q}
    (hz : (K.d q (q + 1)).hom z = 0) (hq : ∀ x : K.homology q, ∃ n, r n • x = 0) :
    ∃ n, r n • z ∈ LinearMap.range (K.d (q - 1) q).hom := by
  have hprev : (ComplexShape.up ℕ).prev q = q - 1 := by
    cases q <;> simp
  let S := K.sc' (q - 1) q (q + 1)
  let e : K.homology q ≅ S.moduleCatLeftHomologyData.H :=
    K.homologyIsoSc' (q - 1) q (q + 1) hprev (CochainComplex.next ℕ q) ≪≫ S.moduleCatHomologyIso
  let w : LinearMap.ker S.g.hom := ⟨z, hz⟩
  let c : S.moduleCatLeftHomologyData.H := Submodule.Quotient.mk w
  obtain ⟨n, hn⟩ := hq (e.inv.hom c)
  refine ⟨n, ?_⟩
  have h : r n • c = 0 := by
    have h1 : e.hom.hom (e.inv.hom c) = c := e.inv_hom_id_apply c
    rw [← h1, ← map_smul, hn, map_zero]
  have hmem : r n • w ∈ LinearMap.range S.moduleCatToCycles :=
    (Submodule.Quotient.mk_eq_zero _).1 h
  obtain ⟨y, hy⟩ := hmem
  exact ⟨y, congrArg Subtype.val hy⟩

variable {ι : Type w} [Fintype ι] (h : ι → A) {q₀ : ℕ}

/-- The staircase: a layer supported in high weight becomes closed after rescaling and adding a
boundary. -/
private lemma exists_diff_scale_add_eq_zero [LinearOrder ι]
    (hb : ∀ j, ∃ b : ι → (K.X j →ₗ[A] K.X j), ∑ i, h i • b i = LinearMap.id)
    (hq : ∀ i, ∀ j, q₀ ≤ j → ∀ x : K.homology j, ∃ n : ℕ, h i ^ n • x = 0) :
    ∀ (r q N : ℕ) (f : Finset ι → K.X q), q₀ + r ≤ q + 1 →
      (∀ S, S.card + r < Fintype.card ι → f S = 0) →
      (∀ S, (K.d q (q + 1)).hom (diff (h ^ N) f S) = 0) →
      ∃ (m : ℕ) (g : Finset ι → K.X (q - 1)),
        diff (h ^ (N + m)) (scale (h ^ m) f + fun S => (K.d (q - 1) q).hom (g S)) = 0 := by
  intro r
  induction r with
  | zero =>
    intro q N f _ hf _
    refine ⟨0, 0, funext fun S => sum_eq_zero fun i hi => ?_⟩
    have : f (S.erase i) = 0 :=
      hf _ (lt_of_lt_of_le (card_erase_lt_of_mem hi) (card_le_univ S))
    simp [scale, this]
  | succ r ih =>
    intro q N f hqr hf hd
    -- on each subset the obstruction becomes a boundary after rescaling
    have hS : ∀ S : Finset ι, ∃ (m : ℕ) (y : K.X (q - 1)),
        (K.d (q - 1) q).hom y = (∏ i ∈ S, h i ^ m) • diff (h ^ N) f S ∧
          (S.card + r < Fintype.card ι → y = 0) := by
      intro S
      by_cases hc : S.card + r < Fintype.card ι
      · refine ⟨0, 0, ?_, fun _ => rfl⟩
        rw [map_zero, diff, sum_eq_zero, smul_zero]
        intro i hi
        rw [hf, smul_zero]
        rw [card_erase_of_mem hi]
        have := card_pos.2 ⟨i, hi⟩
        omega
      · rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
        · exact ⟨0, 0, by simp [diff], fun _ => rfl⟩
        · obtain ⟨n, y, hy⟩ := smul_mem_range_of_smul_eq_zero K (fun n => h i ^ n) (hd S)
            (hq i q (by omega))
          refine ⟨n, (∏ l ∈ S.erase i, h l ^ n) • y, ?_, fun h' => absurd h' hc⟩
          rw [map_smul, hy, smul_smul, mul_comm, mul_prod_erase S (fun l => h l ^ n) hi]
    choose m y hy hy0 using hS
    let m₁ : ℕ := ∑ S, m S
    let f₁ : Finset ι → K.X (q - 1) := fun S => (∏ i ∈ S, h i ^ (m₁ - m S)) • y S
    have hf₁ : ∀ S, (K.d (q - 1) q).hom (f₁ S) = diff (h ^ (N + m₁)) (scale (h ^ m₁) f) S := by
      intro S
      rw [pow_add, diff_scale]
      simp only [f₁, scale, map_smul, hy, smul_smul, ← prod_mul_distrib, ← pow_add, Pi.pow_apply]
      rw [Nat.sub_add_cancel (single_le_sum (fun T _ => Nat.zero_le (m T)) (mem_univ S))]
    have hf₁0 : ∀ S, S.card + r < Fintype.card ι → f₁ S = 0 := fun S hS => by
      simp [f₁, hy0 S hS]
    rcases q with _ | p
    · refine ⟨m₁, 0, funext fun S => ?_⟩
      have h00 : (K.d (0 - 1) 0).hom (f₁ S) = 0 := by
        rw [K.shape (0 - 1) 0 (by simp)]
        rfl
      rw [hf₁] at h00
      simpa [diff_add, diff] using h00
    · -- now `f₁` lives in degree `p`
      have hd₁ : ∀ S, (K.d p (p + 1)).hom (diff (h ^ (N + m₁)) f₁ S) = 0 := fun S => by
        rw [map_diff]
        have : (fun T => (K.d p (p + 1)).hom (f₁ T)) = diff (h ^ (N + m₁)) (scale (h ^ m₁) f) :=
          funext hf₁
        rw [this, diff_diff]
        rfl
      obtain ⟨m₂, g₁, hg₁⟩ := ih p (N + m₁) f₁ (by omega) hf₁0 hd₁
      obtain ⟨b, hb'⟩ := hb p
      obtain ⟨c, hc⟩ := exists_pow_combination h b hb' (N + m₁ + m₂)
      obtain ⟨g₂, hg₂⟩ := exists_diff_eq _ c hc _ hg₁
      refine ⟨m₁ + m₂, -g₂, funext fun S => ?_⟩
      have key : (K.d p (p + 1)).hom (diff (h ^ (N + m₁ + m₂)) g₂ S) =
          diff (h ^ (N + m₁ + m₂)) (scale (h ^ (m₁ + m₂)) f) S := by
        have hdd : ∀ x, (K.d p (p + 1)).hom ((K.d (p - 1) p).hom x) = 0 := fun x => by
          rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, K.d_comp_d]
          rfl
        have he : (fun T => (K.d p (p + 1)).hom (f₁ T)) = diff (h ^ (N + m₁)) (scale (h ^ m₁) f) :=
          funext hf₁
        rw [hg₂, Pi.add_apply, map_add, hdd, add_zero, scale, map_smul]
        have hscale : diff (h ^ (N + m₁ + m₂)) (scale (h ^ (m₁ + m₂)) f) =
            scale (h ^ m₂) (diff (h ^ (N + m₁)) (scale (h ^ m₁) f)) := by
          rw [← diff_scale, scale_scale, ← pow_add, ← pow_add, add_comm m₂ m₁]
        rw [hscale, ← he]
        rfl
      rw [map_diff] at key
      rw [← add_assoc, diff_add, Pi.add_apply, Pi.zero_apply, ← key]
      simp [diff]

/-- If the identity of each term is a combination of a family `h` of `n` elements and every class
in degree at least `q₀` is killed by a power of each member, then there is no cohomology in
degrees `j` with `q₀ + n ≤ j + 1`. -/
theorem isZero_homology_of_locally_exact
    (hb : ∀ j, ∃ b : ι → (K.X j →ₗ[A] K.X j), ∑ i, h i • b i = LinearMap.id)
    (hq : ∀ i, ∀ j, q₀ ≤ j → ∀ x : K.homology j, ∃ n : ℕ, h i ^ n • x = 0)
    {j : ℕ} (hj : q₀ + Fintype.card ι ≤ j + 1) : IsZero (K.homology j) := by
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have hprev : (ComplexShape.up ℕ).prev j = j - 1 := by
    cases j <;> simp
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    K.exactAt_iff' (j - 1) j (j + 1) hprev (CochainComplex.next ℕ j),
    ShortComplex.moduleCat_exact_iff]
  intro (x : K.X j) (hx : (K.d j (j + 1)).hom x = 0)
  let f : Finset ι → K.X j := Function.update 0 ∅ x
  have hd : ∀ S, (K.d j (j + 1)).hom (diff (h ^ 0) f S) = 0 := fun S => by
    rw [map_diff]
    have : (fun T => (K.d j (j + 1)).hom (f T)) = 0 := funext fun T => by
      by_cases hT : T = ∅
      · simp [f, hT, hx]
      · simp [f, Function.update_of_ne hT]
    rw [this, diff_zero]
    rfl
  obtain ⟨m, g, hg⟩ := exists_diff_scale_add_eq_zero K h hb hq (Fintype.card ι) j 0 f hj
    (fun S hS => absurd hS (by omega)) hd
  obtain ⟨b, hb'⟩ := hb j
  obtain ⟨c, hc⟩ := exists_pow_combination h b hb' (0 + m)
  obtain ⟨u, hu⟩ := exists_diff_eq _ c hc _ hg
  refine ⟨-g ∅, ?_⟩
  have := congrFun hu ∅
  simp only [diff, sum_empty, Pi.add_apply, scale, prod_empty, one_smul, f, Function.update_self]
    at this
  change (K.d (j - 1) j).hom (-g ∅) = x
  rw [map_neg, neg_eq_iff_add_eq_zero, add_comm]
  exact this.symm

end CochainComplex
