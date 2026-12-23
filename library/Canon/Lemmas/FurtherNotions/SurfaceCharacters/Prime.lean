/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CharacterVariety.SurfaceGroup.GenericVanishing
import Canon.Lemmas.FurtherNotions.SurfaceCharacters.Points

/-!
# The representations of the group of a quadratic word form an irreducible variety

Let `fs` be a list of commutators and squares which uses each of at least four generators exactly
once, and suppose that `[a, b]` is one of the factors.  The solutions of the quadratic word at which
the matrices at `a` and `b` do not commute form an irreducible set
(`FurtherNotions.SurfaceCharacters.eq_zero_or_eq_zero_of_mul`), and they are dense among all solutions:
the solutions without a regular factor have too small a dimension to contain a component
(`MvPolynomial.mem_span_range_of_forall_eval_eq_zero`), and those with another regular factor are
limits.  As the equations generate a radical ideal, this ideal is prime.

## Main results

* `FurtherNotions.SurfaceCharacters.mem_span_of_forall_not_commute`: density.
* `FurtherNotions.SurfaceCharacters.isPrime_span_quadraticEquations`: the ideal is prime.
-/

open Matrix CharacterVariety MvPolynomial

namespace FurtherNotions.SurfaceCharacters

variable {α : Type*} {fs : List (QuadraticFactor α)}

/-- The solutions of a quadratic word at which a given commutator does not commute. -/
theorem isHandleSolution_iff {L₁ L₂ : List (QuadraticFactor α)} {a b : α}
    {X : α → Matrix (Fin 2) (Fin 2) ℂ} :
    IsHandleSolution a b (L₁.flatMap letters) (L₂.flatMap letters) X ↔
      IsSolution (L₁ ++ .comm a b :: L₂) X ∧ X a * X b ≠ X b * X a := by
  have h1 : listMatrix X ((L₁ ++ .comm a b :: L₂).flatMap letters) =
      listMatrix X (L₁.flatMap letters) * (X a * X b * (X a).adjugate * (X b).adjugate) *
        listMatrix X (L₂.flatMap letters) := by
    rw [List.flatMap_append, List.flatMap_cons, listMatrix_append, listMatrix_append]
    simp [letters, listMatrix_cons, mul_assoc]
  exact ⟨fun h => ⟨⟨h.det, h1.trans h.rel⟩, h.ne⟩, fun h => ⟨h.1.det, h1.symm.trans h.1.rel, h.2⟩⟩

/-- The solutions of a quadratic word at which the matrix of a given square has non-zero trace. -/
theorem isSquareSolution_iff {L₁ L₂ : List (QuadraticFactor α)} {c : α}
    {X : α → Matrix (Fin 2) (Fin 2) ℂ} :
    IsSquareSolution c (L₁.flatMap letters) (L₂.flatMap letters) X ↔
      IsSolution (L₁ ++ .sq c :: L₂) X ∧ (X c).trace ≠ 0 := by
  have h1 : listMatrix X ((L₁ ++ .sq c :: L₂).flatMap letters) =
      listMatrix X (L₁.flatMap letters) * (X c * X c) * listMatrix X (L₂.flatMap letters) := by
    rw [List.flatMap_append, List.flatMap_cons, listMatrix_append, listMatrix_append]
    simp [letters, listMatrix_cons, mul_assoc]
  exact ⟨fun h => ⟨⟨h.det, h1.trans h.rel⟩, h.ne⟩, fun h => ⟨h.1.det, h1.symm.trans h.1.rel, h.2⟩⟩

/-- The letters of the other factors of a list in which no generator is used twice are not
generators of a given factor. -/
theorem fst_notMem_support {L₁ L₂ : List (QuadraticFactor α)} {f : QuadraticFactor α}
    (h : ((L₁ ++ f :: L₂).flatMap QuadraticFactor.support).Nodup) :
    (∀ p ∈ L₁.flatMap letters, p.1 ∉ f.support) ∧ ∀ p ∈ L₂.flatMap letters, p.1 ∉ f.support := by
  constructor <;> intro p hp <;> obtain ⟨g, hg, hpg⟩ := List.mem_flatMap.1 hp
  · exact QuadraticFactor.notMem_support_of_nodup h (Or.inl hg) (fst_mem_support hpg)
  · exact QuadraticFactor.notMem_support_of_nodup h (Or.inr hg) (fst_mem_support hpg)

variable [DecidableEq α]

/-- **A solution with two factors which are not trivial.**  A quadratic word with a commutator
`[a, b]` and another factor has a solution at which the matrices at `a` and `b` are those of the
explicit handle and the other factor is regular. -/
theorem exists_isSolution (h : (fs.flatMap QuadraticFactor.support).Nodup) {a b : α}
    (hab : .comm a b ∈ fs) {g : QuadraticFactor α} (hg : g ∈ fs) (hne : .comm a b ≠ g) :
    ∃ X, IsSolution fs X ∧ X a = handleA.1 ∧ X b = handleB.1 ∧ g.IsRegularAt (coordinates X) := by
  have hdisj := disjoint_support h hab hg hne
  have hself := (List.nodup_flatMap.1 h).1
  have hab' : a ≠ b := by
    have h1 := hself _ hab
    simp only [QuadraticFactor.support, List.nodup_cons, List.mem_singleton] at h1
    exact h1.1
  cases g with
  | comm a₁ b₁ =>
    have hab₁ : a₁ ≠ b₁ := by
      have h1 := hself _ hg
      simp only [QuadraticFactor.support, List.nodup_cons, List.mem_singleton] at h1
      exact h1.1
    simp only [QuadraticFactor.support, List.disjoint_cons_left, List.disjoint_nil_left, and_true,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hdisj
    obtain ⟨⟨haa, hab₂⟩, hba, hbb⟩ := hdisj
    let Y : α → SpecialLinearGroup (Fin 2) ℂ := fun c => if c = a then handleA else
      if c = b then handleB else if c = a₁ then handleB else if c = b₁ then handleA else 1
    have ha : Y a = handleA := by simp [Y]
    have hb : Y b = handleB := by simp [Y, hab'.symm]
    have ha₁ : Y a₁ = handleB := by simp [Y, Ne.symm haa, Ne.symm hba]
    have hb₁ : Y b₁ = handleA := by simp [Y, Ne.symm hab₂, Ne.symm hbb, hab₁.symm]
    refine ⟨_, isSolution_of_lift (lift_quadraticWord_eq_one h hab hg hne (Y := Y) ?_ ?_),
      congrArg Subtype.val ha, congrArg Subtype.val hb, ?_⟩
    · intro c hc hc'
      simp only [QuadraticFactor.support, List.mem_cons, List.not_mem_nil, or_false, not_or]
        at hc hc'
      simp [Y, hc.1, hc.2, hc'.1, hc'.2]
    · simp only [QuadraticFactor.word, map_mul, map_inv, FreeGroup.lift_apply_of, ha, hb, ha₁, hb₁]
      group
    · rw [QuadraticFactor.IsRegularAt, pointMatrix_coordinates, pointMatrix_coordinates, ha₁, hb₁]
      exact handleA_mul_handleB_ne.symm
  | sq c =>
    obtain ⟨C, hC, hCsq⟩ := exists_sq_eq_handle
    simp only [QuadraticFactor.support, List.disjoint_cons_left, List.disjoint_nil_left, and_true,
      List.mem_singleton] at hdisj
    obtain ⟨hac, hbc⟩ := hdisj
    let Y : α → SpecialLinearGroup (Fin 2) ℂ := fun e => if e = a then handleA else
      if e = b then handleB else if e = c then C else 1
    have ha : Y a = handleA := by simp [Y]
    have hb : Y b = handleB := by simp [Y, hab'.symm]
    have hc : Y c = C := by simp [Y, Ne.symm hac, Ne.symm hbc]
    refine ⟨_, isSolution_of_lift (lift_quadraticWord_eq_one h hab hg hne (Y := Y) ?_ ?_),
      congrArg Subtype.val ha, congrArg Subtype.val hb, ?_⟩
    · intro e he he'
      simp only [QuadraticFactor.support, List.mem_cons, List.not_mem_nil, or_false, not_or]
        at he he'
      simp [Y, he.1, he.2, he']
    · simp only [QuadraticFactor.word, map_mul, map_inv, FreeGroup.lift_apply_of, ha, hb, hc, hCsq]
    · rw [QuadraticFactor.IsRegularAt, pointMatrix_coordinates, hc]
      exact hC

variable [Fintype α]

/-- **The solutions at which a given commutator does not commute are dense.**  For a quadratic word
on at least four generators with the commutator `[a, b]`, a polynomial which vanishes at the
solutions whose matrices at `a` and `b` do not commute belongs to the ideal of the equations. -/
theorem mem_span_of_forall_not_commute (hfs : IsQuadraticSystem fs) (h4 : 4 ≤ Fintype.card α)
    {a b : α} (hab : .comm a b ∈ fs) {p : MvPolynomial (α × Fin 2 × Fin 2) ℂ}
    (hp : ∀ X, IsSolution fs X → X a * X b ≠ X b * X a → eval (coordinates X) p = 0) :
    p ∈ Ideal.span (Set.range (quadraticEquations ℂ fs)) := by
  obtain ⟨hs, hreg, hlen, hvan⟩ :=
    exists_isWeaklyRegular_forall_eval_eq_zero_of_isQuadraticSystem ℂ hfs
  have hrad : (Ideal.span (Set.range (quadraticEquations ℂ fs))).IsRadical := by
    rw [← span_presentedRelations_quadraticWord, Ideal.isRadical_iff_quotient_reduced]
    exact isReduced_quotient_presentedRelations_quadraticWord fs hfs h4
  refine MvPolynomial.mem_span_range_of_forall_eval_eq_zero (quadraticEquations ℂ fs) hrad hreg
    ?_ ?_
  · rw [hlen, Fintype.card_sum, Fintype.card_fin]
    omega
  rintro x hx ⟨h, hh, hne⟩
  obtain ⟨g, hg, hgx⟩ : ∃ g ∈ fs, g.IsRegularAt x := by
    by_contra hcon
    push Not at hcon
    exact hne (hvan x (det_pointMatrix_of_eval_quadraticEquations hx) hcon h hh)
  obtain ⟨X, rfl⟩ : ∃ X, coordinates X = x := ⟨_, coordinates_pointMatrix x⟩
  have hX : IsSolution fs X := isSolution_iff.2 hx
  by_cases hga : .comm a b = g
  · subst hga
    exact hp X hX (by simpa [QuadraticFactor.IsRegularAt] using hgx)
  obtain ⟨X₀, hX₀, hX₀a, hX₀b, hgX₀⟩ := exists_isSolution hfs.1 hab hg hga
  -- an entry of the commutator which does not vanish at this solution
  let κ : Fin 2 → Fin 2 → MvPolynomial (α × Fin 2 × Fin 2) ℂ := fun i j =>
    (generatorMatrix ℂ a * generatorMatrix ℂ b - generatorMatrix ℂ b * generatorMatrix ℂ a) i j
  have hκ : ∀ i j (Y : α → Matrix (Fin 2) (Fin 2) ℂ),
      eval (coordinates Y) (κ i j) = (Y a * Y b - Y b * Y a) i j := fun i j Y => by
    simp [κ, mul_apply, generatorMatrix, coordinates]
  obtain ⟨i, j, hij⟩ : ∃ i j, (X₀ a * X₀ b - X₀ b * X₀ a) i j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := sub_eq_zero.1 (Matrix.ext hcon)
    rw [hX₀a, hX₀b] at h1
    exact handleA_mul_handleB_ne h1
  have hprod : ∀ Y, IsSolution fs Y → eval (coordinates Y) (κ i j) * eval (coordinates Y) p = 0 :=
    fun Y hY => by
      by_cases hcomm : Y a * Y b = Y b * Y a
      · rw [hκ, hcomm, sub_self, Matrix.zero_apply, zero_mul]
      · rw [hp Y hY hcomm, mul_zero]
  obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem hg
  have hdisj := disjoint_support hfs.1 hab hg hga
  have hnot := fst_notMem_support (hL ▸ hfs.1)
  cases g with
  | comm a₁ b₁ =>
    have hab₁ : a₁ ≠ b₁ := by
      have h1 := (List.nodup_flatMap.1 hfs.1).1 _ hg
      simp only [QuadraticFactor.support, List.nodup_cons, List.mem_singleton] at h1
      exact h1.1
    simp only [QuadraticFactor.support, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.disjoint_cons_left, List.disjoint_nil_left, and_true] at hnot hdisj
    refine eval_eq_zero_of_isEven_mul hab₁ hnot.1 hnot.2 (κ := κ i j) (X₀ := X₀)
      (fun Y _ σ τ => ?_) (isHandleSolution_iff.2 ⟨hL ▸ hX₀, ?_⟩) (by rw [hκ]; exact hij)
      (fun Y hY => hprod Y (hL ▸ (isHandleSolution_iff.1 hY).1))
      (isHandleSolution_iff.2 ⟨hL ▸ hX, ?_⟩)
    · rw [hκ, hκ, scale_of_ne hdisj.1.1 hdisj.1.2, scale_of_ne hdisj.2.1 hdisj.2.2]
    · simpa [QuadraticFactor.IsRegularAt] using hgX₀
    · simpa [QuadraticFactor.IsRegularAt] using hgx
  | sq c =>
    simp only [QuadraticFactor.support, List.mem_singleton,
      List.disjoint_cons_left, List.disjoint_nil_left, and_true] at hnot hdisj
    refine eval_eq_zero_of_isSquareSolution (Ne.symm hdisj.1) hnot.1 hnot.2 (κ := κ i j) (X₀ := X₀)
      (fun Y M => ?_) (isSquareSolution_iff.2 ⟨hL ▸ hX₀, ?_⟩) (by rw [hκ]; exact hij)
      (fun Y hY => hprod Y (hL ▸ (isSquareSolution_iff.1 hY).1))
      (isSquareSolution_iff.2 ⟨hL ▸ hX, ?_⟩)
    · rw [hκ, hκ, Function.update_of_ne hdisj.1, Function.update_of_ne hdisj.2]
    · simpa [QuadraticFactor.IsRegularAt] using hgX₀
    · simpa [QuadraticFactor.IsRegularAt] using hgx

/-- **The representation variety of a quadratic word is irreducible.**  For a quadratic word on at
least four generators, one of whose factors is a commutator, the equations of the representations of
its group in `SL₂(ℂ)` generate a prime ideal. -/
theorem isPrime_span_quadraticEquations (hfs : IsQuadraticSystem fs) (h4 : 4 ≤ Fintype.card α)
    {a b : α} (hab : .comm a b ∈ fs) :
    (Ideal.span (Set.range (quadraticEquations ℂ fs))).IsPrime := by
  have hker : ∀ X, IsSolution fs X →
      Ideal.span (Set.range (quadraticEquations ℂ fs)) ≤ RingHom.ker (eval (coordinates X)) :=
    fun X hX => Ideal.span_le.2 (Set.range_subset_iff.2 fun i => isSolution_iff.1 hX i)
  -- another factor
  obtain ⟨g, hg, hne⟩ : ∃ g ∈ fs, .comm a b ≠ g := by
    obtain ⟨c, hc⟩ : ∃ c, c ∉ ({a, b} : Finset α) := by
      by_contra hcon
      push Not at hcon
      have h1 := Finset.card_le_card (fun c _ => hcon c : (Finset.univ : Finset α) ⊆ {a, b})
      have h2 := Finset.card_le_two (a := a) (b := b)
      rw [Finset.card_univ] at h1
      omega
    obtain ⟨g, hg, hcg⟩ := List.mem_flatMap.1 (hfs.2 c)
    exact ⟨g, hg, fun h => hc (by subst h; simpa [QuadraticFactor.support] using hcg)⟩
  obtain ⟨X₀, hX₀, hX₀a, hX₀b, -⟩ := exists_isSolution hfs.1 hab hg hne
  refine ⟨fun htop => ?_, fun {f f'} hff' => ?_⟩
  · have h1 := hker X₀ hX₀ (htop ▸ Submodule.mem_top : (1 : MvPolynomial (α × Fin 2 × Fin 2) ℂ) ∈ _)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  · obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem hab
    have hab' : a ≠ b := by
      have h1 := (List.nodup_flatMap.1 hfs.1).1 _ hab
      simp only [QuadraticFactor.support, List.nodup_cons, List.mem_singleton] at h1
      exact h1.1
    have hnot := fst_notMem_support (hL ▸ hfs.1)
    simp only [QuadraticFactor.support, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    have hX₀' : IsHandleSolution a b (L₁.flatMap letters) (L₂.flatMap letters) X₀ :=
      isHandleSolution_iff.2 ⟨hL ▸ hX₀, by rw [hX₀a, hX₀b]; exact handleA_mul_handleB_ne⟩
    refine (eq_zero_or_eq_zero_of_mul hab' hnot.1 hnot.2 hX₀' ?_ hX₀' ?_
      (f := f) (g := f') fun X hX => ?_).imp
      (fun h => mem_span_of_forall_not_commute hfs h4 hab fun X hX hcomm =>
        h X (isHandleSolution_iff.2 ⟨hL ▸ hX, hcomm⟩))
      fun h => mem_span_of_forall_not_commute hfs h4 hab fun X hX hcomm =>
        h X (isHandleSolution_iff.2 ⟨hL ▸ hX, hcomm⟩)
    · rw [hX₀a, trace_handleA]
      norm_num
    · rw [hX₀b, trace_handleB]
      norm_num
    · have h1 := hker X (hL ▸ (isHandleSolution_iff.1 hX).1) hff'
      rwa [RingHom.mem_ker, map_mul] at h1

end FurtherNotions.SurfaceCharacters
