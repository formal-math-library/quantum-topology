/-
The morphisms of degree one between neighbouring webs of a crossing that keep sizes form a line.
-/
import Canon.Lemmas.FoamCategories.ColouredKR.CrossingNonnull
import Canon.Lemmas.FoamCategories.Comparison.CrossingRowMaps
import Canon.Lemmas.FoamCategories.Comparison.MarkedWebRows

/-!
# The differential of a crossing is unique up to homotopy and scalars

A morphism of degree `1` of a step that does not lower sizes gives, at the empty sets, a map of
rings over the corners of the degree of the step that takes rows to rows.  These maps form a line
modulo the rows, and a morphism whose map lies in the rows is null-homotopic.

## Main results

* `FoamCat.isRowMap_of_isMorphism`: the map of rings of a morphism.
* `FoamCat.exists_sub_smul_isNullHomotopic`: **the line**.
* `FoamCat.exists_unit_sub_smul_isNullHomotopic`: two differentials differ by a unit.
-/

open MvPolynomial

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] [CharZero k] {a b N : ℕ} {t t' : CrossingState a b}

omit [CharZero k] in
/-- The differential lands in the rows at the empty set. -/
theorem differential_empty_mem {B : Type} {col : B → ℕ} (W : MarkedWeb B col) (N : ℕ)
    (y : W.Space k) :
    W.differential k N y ∅ ∈ Ideal.span (Set.range (W.rowRight k)) := by
  classical
  rw [MarkedWeb.differential, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.finsetSum_apply]
  refine Ideal.sum_mem _ fun S _ => ?_
  rw [Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul]
  refine Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun r _ => ?_)
  rw [Finsupp.single_apply]
  split_ifs with h h'
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨r, rfl⟩)
  · exact absurd ((symmDiff_eq_bot.1 h : S = {r}) ▸ Finset.mem_singleton_self r) h'
  · exact zero_mem _

omit [CharZero k] in
/-- A row times an element of the empty set is a differential up to elements of size two. -/
theorem differential_single_singleton {B : Type} {col : B → ℕ} (W : MarkedWeb B col) (N : ℕ)
    (i : Fin W.numRows) (q : MvPolynomial W.Var k) :
    Koszul.AtLeast 2
      (W.differential k N (Finsupp.single {i} q) - Finsupp.single ∅ (W.rowRight k i * q)) := by
  classical
  intro S hS
  rw [MarkedWeb.differential, Finsupp.linearCombination_single, Finsupp.sub_apply,
    Finsupp.smul_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · rw [symmDiff_self, Finset.bot_eq_empty, if_pos (Finset.mem_singleton_self i)]
    simp only [Finsupp.single_apply]
    split_ifs
    · simp [Finset.filter_singleton, mul_comm]
    · simp
  · intro r _ hr
    rw [Finsupp.single_apply, if_neg]
    rintro rfl
    have hd : Disjoint ({i} : Finset (Fin W.numRows)) {r} := by simpa using Ne.symm hr
    rw [hd.symmDiff_eq_sup, Finset.sup_eq_union, Finset.card_union_of_disjoint hd] at hS
    simp at hS
  · simp

omit [CharZero k] in
/-- The map of rings of a morphism that does not lower sizes. -/
theorem isRowMap_of_isMorphism {j : ℤ}
    {f : (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}
    (hf : MarkedWeb.IsMorphism N f j) (hf' : ∀ i x, Koszul.InCard i x → Koszul.AtLeast i (f x)) :
    IsRowMap t t' (j + (crossingWeb a b t).shift - (crossingWeb a b t').shift)
      (Finsupp.lapply ∅ ∘ₗ f ∘ₗ Finsupp.lsingle ∅) := by
  obtain ⟨hlin, hhom, hcomm⟩ := hf
  refine ⟨fun q p => ?_, fun p e hp => ?_, fun p hp => ?_⟩
  · change f (Finsupp.single ∅ _) ∅ = _ * f (Finsupp.single ∅ p) ∅
    rw [← smul_eq_mul, ← Finsupp.smul_single, hlin]
    rfl
  · have hmem : Finsupp.single ∅ p ∈
        (crossingWeb a b t).piece k N 0 (e + (crossingWeb a b t).shift) :=
      MarkedWeb.single_mem_piece (by simp) (by simpa [MarkedWeb.genDegree] using hp)
    have h := (hhom _ _ _ hmem ∅).2
    change IsWeightedHomogeneous MarkedWeb.varDegree (f (Finsupp.single ∅ p) ∅) _
    convert h using 1
    simp [MarkedWeb.genDegree]
    ring
  · change f (Finsupp.single ∅ p) ∅ ∈ _
    have key : ∀ g ∈ Ideal.span (Set.range ((crossingWeb a b t).rowRight k)), ∀ q,
        f (Finsupp.single ∅ (g * q)) ∅ ∈
          Ideal.span (Set.range ((crossingWeb a b t').rowRight k)) := fun g hg => by
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨i, rfl⟩ := hg
        intro q
        have h₀ : f ((crossingWeb a b t).differential k N (Finsupp.single {i} q) -
            Finsupp.single ∅ ((crossingWeb a b t).rowRight k i * q)) ∅ = 0 :=
          atLeast_map hf' (differential_single_singleton _ N i q) ∅ (by simp)
        rw [map_sub, Finsupp.sub_apply, sub_eq_zero] at h₀
        rw [← h₀]
        have e := LinearMap.congr_fun hcomm (Finsupp.single {i} q)
        simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at e
        rw [e]
        exact differential_empty_mem _ N _
      | zero => simp
      | add g g' _ _ hg hg' =>
        intro q
        rw [add_mul, Finsupp.single_add, map_add, Finsupp.add_apply]
        exact add_mem (hg q) (hg' q)
      | smul c g _ hg =>
        intro q
        rw [smul_eq_mul, mul_comm c g, mul_assoc]
        exact hg _
    simpa using key p hp 1

/-- A morphism that keeps sizes and has values in the rows is null-homotopic. -/
theorem isNullHomotopic_of_value_mem {j : ℤ}
    {φ : (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}
    (hφ : MarkedWeb.IsMorphism N φ j) (hφ' : ∀ i x, Koszul.InCard i x → Koszul.AtLeast i (φ x))
    (h0 : ∀ p, φ (Finsupp.single ∅ p) ∅ ∈
      Ideal.span (Set.range ((crossingWeb a b t').rowRight k))) :
    MarkedWeb.IsNullHomotopic N φ j :=
  MarkedWeb.isNullHomotopic_of_mem (isExact_crossingWeb t')
    (sum_rowLeft_mul_rowRight_crossingWeb N t) (sum_rowLeft_mul_rowRight_crossingWeb N t')
    hφ.1 hφ.2.1 hφ.2.2 hφ' fun x hx => by rw [hx.eq_single]; exact h0 _

omit [CharZero k] in
/-- Differences of multiples of morphisms are morphisms. -/
theorem MarkedWeb.IsMorphism.sub_smul {B : Type} {col : B → ℕ} {W W' : MarkedWeb B col} {j : ℤ}
    {f g : W.Space k →ₗ[k] W'.Space k} (hf : MarkedWeb.IsMorphism N f j)
    (hg : MarkedWeb.IsMorphism N g j) (c : k) : MarkedWeb.IsMorphism N (f - c • g) j := by
  refine ⟨fun q x => ?_, fun ε i x hx => ?_, ?_⟩
  · rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      hf.1, hg.1, smul_sub, smul_comm]
  · rw [LinearMap.sub_apply, LinearMap.smul_apply]
    exact sub_mem (hf.2.1 ε i x hx) (Submodule.smul_mem _ c (hg.2.1 ε i x hx))
  · rw [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.smul_comp, LinearMap.comp_smul, hf.2.2,
      hg.2.2]

/-- The values of one size-keeping morphism of a step are a multiple of those of another that is
not null-homotopic, modulo the rows. -/
theorem exists_sub_smul_value_mem {positive : Bool} (h : CrossingStep positive t t')
    {f g : (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}
    (hf : MarkedWeb.IsMorphism N f 1) (hf' : ∀ i x, Koszul.InCard i x → Koszul.AtLeast i (f x))
    (hg : MarkedWeb.IsMorphism N g 1) (hg' : ∀ i x, Koszul.InCard i x → Koszul.AtLeast i (g x))
    (hnull : ¬ MarkedWeb.IsNullHomotopic N g 1) :
    ∃ c : k, ∀ p, (f - c • g) (Finsupp.single ∅ p) ∅ ∈
      Ideal.span (Set.range ((crossingWeb a b t').rowRight k)) := by
  have hne : ∃ p, (Finsupp.lapply ∅ ∘ₗ g ∘ₗ Finsupp.lsingle ∅ :
      MvPolynomial (crossingWeb a b t).Var k →ₗ[k] MvPolynomial (crossingWeb a b t').Var k) p ∉
        Ideal.span (Set.range ((crossingWeb a b t').rowRight k)) := by
    by_contra hall
    push Not at hall
    exact hnull (isNullHomotopic_of_value_mem hg hg' hall)
  have hF := isRowMap_of_isMorphism hf hf'
  have hG := isRowMap_of_isMorphism hg hg'
  have ht : (t.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 t.1.isLt
  obtain ⟨c, hc⟩ : ∃ c : k, ∀ p,
      (Finsupp.lapply ∅ ∘ₗ f ∘ₗ Finsupp.lsingle ∅ - c •
        (Finsupp.lapply ∅ ∘ₗ g ∘ₗ Finsupp.lsingle ∅) :
          MvPolynomial (crossingWeb a b t).Var k →ₗ[k] MvPolynomial (crossingWeb a b t').Var k) p ∈
        Ideal.span (Set.range ((crossingWeb a b t').rowRight k)) := by
    cases positive
    · change (t.1 : ℕ) + 1 = t'.1 at h
      have hD : (1 : ℤ) + (crossingWeb a b t).shift - (crossingWeb a b t').shift =
          2 * ((b - t.1 : ℕ) : ℤ) := by
        rw [shift_crossingWeb, shift_crossingWeb, Nat.cast_sub ht, ← h]
        push_cast
        ring
      rw [hD] at hF hG
      exact hF.exists_sub_smul_of_up h hG hne
    · change (t'.1 : ℕ) + 1 = t.1 at h
      have hD : (1 : ℤ) + (crossingWeb a b t).shift - (crossingWeb a b t').shift =
          -2 * ((b - t.1 : ℕ) : ℤ) := by
        rw [shift_crossingWeb, shift_crossingWeb, Nat.cast_sub ht, ← h]
        push_cast
        ring
      rw [hD] at hF hG
      exact hF.exists_sub_smul_of_down h hG hne
  exact ⟨c, hc⟩

/-- **The morphisms of a step that do not lower sizes form a line**: each is a multiple, up to
homotopy, of one that is not null-homotopic. -/
theorem exists_sub_smul_isNullHomotopic {positive : Bool} (h : CrossingStep positive t t')
    {f g : (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}
    (hf : MarkedWeb.IsMorphism N f 1) (hf' : ∀ i x, Koszul.InCard i x → Koszul.AtLeast i (f x))
    (hg : MarkedWeb.IsMorphism N g 1) (hg' : ∀ i x, Koszul.InCard i x → Koszul.AtLeast i (g x))
    (hnull : ¬ MarkedWeb.IsNullHomotopic N g 1) :
    ∃ c : k, MarkedWeb.IsNullHomotopic N (f - c • g) 1 := by
  obtain ⟨c, hc⟩ := exists_sub_smul_value_mem h hf hf' hg hg' hnull
  exact ⟨c, isNullHomotopic_of_value_mem (hf.sub_smul hg c)
    (fun i x hx S hS => by simp [hf' i x hx S hS, hg' i x hx S hS]) hc⟩

/-- A morphism out of a contractible web is null-homotopic. -/
theorem isNullHomotopic_of_colour_gt
    {f : (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}
    (hf : MarkedWeb.IsMorphism N f 1) (hN : N < a + t.1 ∨ N < a + t'.1) :
    MarkedWeb.IsNullHomotopic N f 1 := by
  have hsize : ∀ u : CrossingState a b, N < (crossingWeb a b u).size (2 : Fin 4) ↔ N < a + u.1 := by
    intro u
    have h := (crossingWeb a b u).balanced (2 : Fin 4)
    simp [MarkedWeb.size, MarkedWeb.colour, crossingWeb] at h ⊢
    omega
  rcases hN with hN | hN
  · obtain ⟨h, hlin, hhom, e⟩ := (crossingWeb a b t).isNullHomotopic_id_of_size (K := k) N
      (2 : Fin 4) ((hsize t).2 hN)
    refine ⟨f ∘ₗ h, fun q x => by rw [LinearMap.comp_apply, hlin, hf.1, LinearMap.comp_apply],
      ?_, ?_⟩
    · have h₂ := hf.2.1.comp hhom
      rwa [add_zero, show (0 : ℤ) - ((N : ℤ) + 1) + 1 = 1 - ((N : ℤ) + 1) by ring] at h₂
    · conv_lhs => rw [← LinearMap.comp_id f, e]
      rw [LinearMap.comp_add, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hf.2.2,
        LinearMap.comp_assoc, LinearMap.comp_assoc]
  · obtain ⟨h, hlin, hhom, e⟩ := (crossingWeb a b t').isNullHomotopic_id_of_size (K := k) N
      (2 : Fin 4) ((hsize t').2 hN)
    refine ⟨h ∘ₗ f, fun q x => by rw [LinearMap.comp_apply, hf.1, hlin, LinearMap.comp_apply],
      ?_, ?_⟩
    · have h₂ := hhom.comp hf.2.1
      rwa [zero_add, show (1 : ℤ) + (0 - ((N : ℤ) + 1)) = 1 - ((N : ℤ) + 1) by ring] at h₂
    · conv_lhs => rw [← LinearMap.id_comp f, e]
      rw [LinearMap.add_comp, LinearMap.comp_assoc, ← hf.2.2]
      simp only [LinearMap.comp_assoc]

/-- **Two families at a step agree up to homotopy and a unit**, if neither is null-homotopic where
no colour exceeds `N`. -/
theorem exists_unit_sub_smul_isNullHomotopic {positive : Bool} (h : CrossingStep positive t t')
    {f g : (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}
    (hf : MarkedWeb.IsMorphism N f 1) (hf' : ∀ i x, Koszul.InCard i x → Koszul.AtLeast i (f x))
    (hg : MarkedWeb.IsMorphism N g 1) (hg' : ∀ i x, Koszul.InCard i x → Koszul.AtLeast i (g x))
    (hfN : a + t.1 ≤ N → a + t'.1 ≤ N → ¬ MarkedWeb.IsNullHomotopic N f 1)
    (hgN : a + t.1 ≤ N → a + t'.1 ≤ N → ¬ MarkedWeb.IsNullHomotopic N g 1) :
    ∃ c : kˣ, MarkedWeb.IsNullHomotopic N (f - (c : k) • g) 1 := by
  by_cases hN : a + t.1 ≤ N ∧ a + t'.1 ≤ N
  · obtain ⟨c, hc⟩ := exists_sub_smul_isNullHomotopic h hf hf' hg hg' (hgN hN.1 hN.2)
    refine ⟨Units.mk0 c fun e => hfN hN.1 hN.2 ?_, hc⟩
    have he : f - c • g = f := LinearMap.ext fun x => by simp [e]
    rwa [he] at hc
  · exact ⟨1, isNullHomotopic_of_colour_gt (hf.sub_smul hg ((1 : kˣ) : k)) (by omega)⟩

end FoamCat
