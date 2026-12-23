/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Khovanov.LeeSpectralSequence
import Canon.Lemmas.Homology.PageHomology
import Canon.Lemmas.Khovanov.CubeDegree
import Canon.Lemmas.Khovanov.Rasmussen
import Canon.Lemmas.Lee.Canonical
import Canon.Lemmas.Lee.HomologicalGrading
import Canon.Lemmas.Homology.PiecesTotal

/-!
# The homology of a page of the Lee spectral sequence

Lee's differential keeps the quantum degree modulo `4`, so the pages of the filtration by single
steps with the indices `4k + 1, …, 4k + 4` agree, and the homology of the differential `d_k` of
`KhovanovB.leePage` is the page numbered `k + 1`.

## Main statements

* `FilteredComplex.nonempty_page_equiv_of_gap`: two pages agree when the components in between
  split off.
* `KhovanovB.leePageDifferential_comp`: `d_k ∘ d_k = 0`.
* `KhovanovB.nonempty_homology_leePageDifferential_equiv`: the homology of `d_k` is `E_{k+1}`.
* `KhovanovB.exists_forall_nonempty_leePage_equiv_grHomology`: the late
  pages are the graded pieces of the homology of Lee's complex.
-/

namespace LinearMap

variable {R X Y Z Y' Z' : Type*} [Ring R] [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y] [AddCommGroup Z] [Module R Z] [AddCommGroup Y'] [Module R Y'] [AddCommGroup Z']
  [Module R Z']

/-- Homology is unchanged by an isomorphism of the middle module that respects the incoming map
and the kernel of the outgoing one. -/
theorem nonempty_homology_congr {f : X →ₗ[R] Y} {g : Y →ₗ[R] Z} {f' : X →ₗ[R] Y'}
    {g' : Y' →ₗ[R] Z'} (τ : Y ≃ₗ[R] Y') (hf : ∀ x, f' x = τ (f x))
    (hg : ∀ y, g' (τ y) = 0 ↔ g y = 0) :
    Nonempty ((↥(ker g) ⧸ (range f).submoduleOf (ker g)) ≃ₗ[R]
      (↥(ker g') ⧸ (range f').submoduleOf (ker g'))) := by
  have h : (ker g).map (τ : Y →ₗ[R] Y') = ker g' := by
    ext y
    obtain ⟨x, rfl⟩ := τ.surjective y
    simp [hg]
  refine ⟨Submodule.Quotient.equiv _ _ (τ.ofSubmodules _ _ h) ?_⟩
  ext ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := τ.surjective y
  simp [Submodule.submoduleOf, hf]

end LinearMap

namespace FilteredComplex

universe u v

variable {R : Type u} [Ring R] {A B C : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C]

/-- Let `α`, `β`, `γ` commute with the two maps, let `β` be the identity modulo the next step on
the step `p`, and let `α` and `γ` carry the steps at the distances `s` into those at the distances
`r`, respectively the other way round. Then for `r ≤ s` the terms `E_r^p` and `E_s^p` agree. -/
theorem nonempty_page_equiv_of_gap (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C)
    (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C)
    (hd : dOut ∘ₗ dIn = 0) (hFA : Antitone FA) (hFC : Antitone FC) {r s p : ℤ}
    (hrs : r ≤ s) (α : A →ₗ[R] A) (β : B →ₗ[R] B) (γ : C →ₗ[R] C)
    (hαβ : dIn ∘ₗ α = β ∘ₗ dIn) (hβγ : dOut ∘ₗ β = γ ∘ₗ dOut)
    (hβ : ∀ x ∈ FB p, β x ∈ FB p ∧ x - β x ∈ FB (p + 1))
    (hα : ∀ a ∈ FA (p - s + 1), α a ∈ FA (p - r + 1))
    (hγ : ∀ z ∈ FC (p + r), γ z ∈ FC (p + s)) :
    Nonempty (page dIn dOut FA FB FC r p ≃ₗ[R] page dIn dOut FA FB FC s p) := by
  have hd' : ∀ a, dOut (dIn a) = 0 := fun a => LinearMap.congr_fun hd a
  have hα' : ∀ a, dIn (α a) = β (dIn a) := fun a => LinearMap.congr_fun hαβ a
  have hβ' : ∀ x, dOut (β x) = γ (dOut x) := fun x => LinearMap.congr_fun hβγ x
  have hle : cycles dOut FB FC s p ≤ cycles dOut FB FC r p := fun z hz =>
    mem_cycles.mpr ⟨(mem_cycles.mp hz).1, hFC (by omega) (mem_cycles.mp hz).2⟩
  let φ : ↥(cycles dOut FB FC s p) →ₗ[R] page dIn dOut FA FB FC r p :=
    (Submodule.mkQ _).comp (Submodule.inclusion hle)
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨hx1, hx2⟩ := mem_cycles.mp hx
    have hβx : β x ∈ cycles dOut FB FC s p := by
      refine mem_cycles.mpr ⟨(hβ x hx1).1, ?_⟩
      rw [hβ']
      exact hγ _ hx2
    refine ⟨⟨β x, hβx⟩, ?_⟩
    change (Submodule.Quotient.mk (Submodule.inclusion hle ⟨β x, hβx⟩) :
      page dIn dOut FA FB FC r p) = Submodule.Quotient.mk ⟨x, hx⟩
    rw [page_mk_eq_mk]
    change β x - x ∈ _
    rw [← neg_sub]
    refine neg_mem (Submodule.mem_sup_left (mem_cycles.mpr ⟨(hβ x hx1).2, ?_⟩))
    rw [map_sub, hβ', show p + 1 + (r - 1) = p + r by ring]
    exact sub_mem hx2 (hFC (by omega) (hγ _ hx2))
  have hker : LinearMap.ker φ =
      (boundaries dIn dOut FA FB FC s p).submoduleOf (cycles dOut FB FC s p) := by
    ext z
    obtain ⟨-, hz2⟩ := mem_cycles.mp z.2
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (Submodule.inclusion hle z) = 0 ↔
      (z : B) ∈ boundaries dIn dOut FA FB FC s p
    rw [page_mk_eq_zero]
    change (z : B) ∈ boundaries dIn dOut FA FB FC r p ↔ _
    constructor
    · intro h
      obtain ⟨u, a, hu, -, ha, hda, hsum⟩ := mem_boundaries.mp h
      refine mem_boundaries.mpr ⟨u, a, hu, ?_, hFA (by omega) ha, hda, hsum⟩
      rwa [show dOut u = dOut (z : B) by rw [hsum, map_add, hd', add_zero]]
    · intro h
      obtain ⟨u, a, hu, hdu, ha, hda, hsum⟩ := mem_boundaries.mp h
      refine mem_boundaries.mpr ⟨u + (dIn a - β (dIn a)), α a,
        add_mem hu (hβ _ hda).2, ?_, hα a ha, (by rw [hα']; exact (hβ _ hda).1), ?_⟩
      · rw [map_add, map_sub, hd', hβ', hd', map_zero, sub_zero, add_zero]
        exact hFC (by omega) hdu
      · rw [hα', hsum]
        abel
  exact ⟨((Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)).symm⟩

end FilteredComplex

namespace KhovanovB

open Diagram FilteredComplex

variable {D : PD}

/-- The quantum degree along a nonzero entry of Lee's differential stays or grows by `4`. -/
theorem qDegree_eq_or_add_four_of_leeIncidence_ne_zero {x y : EnhancedState D}
    (h : leeIncidence D x y ≠ 0) : y.qDegree = x.qDegree ∨ y.qDegree = x.qDegree + 4 := by
  have h' : leeIncidence D x y ≠ 0 := h
  unfold leeIncidence at h'
  rw [cubeIncidence_eq_of_isPlanar D.isPlanar] at h'
  have key := (CubeDegree.qDegree_of_cubeIncidence_ne_zero D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) D.circleOf_surjective (mergeOrSplit_of_isPlanar D.isPlanar)
    leeMulCoeff leeComulCoeff (by decide) (by decide) h').2
  rwa [← qDegree_eq_cube, ← qDegree_eq_cube] at key

/-- The part of a chain on the generators whose quantum degree is `c` modulo `4`. -/
def residuePart (D : PD) (c : ℤ) : (EnhancedState D → ℚ) →ₗ[ℚ] (EnhancedState D → ℚ) where
  toFun f x := if 4 ∣ x.qDegree - c then f x else 0
  map_add' f g := by funext x; by_cases h : 4 ∣ x.qDegree - c <;> simp [h]
  map_smul' r f := by funext x; by_cases h : 4 ∣ x.qDegree - c <;> simp [h]

theorem residuePart_apply (c : ℤ) (f : EnhancedState D → ℚ) (x : EnhancedState D) :
    residuePart D c f x = if 4 ∣ x.qDegree - c then f x else 0 :=
  rfl

/-- Lee's differential commutes with taking the part of one residue. -/
theorem leeDifferential_comp_residuePart (c : ℤ) :
    leeDifferential D ∘ₗ residuePart D c = residuePart D c ∘ₗ leeDifferential D := by
  refine LinearMap.ext fun f => funext fun y => ?_
  simp only [LinearMap.comp_apply, residuePart_apply, leeDifferential_apply]
  by_cases hy : 4 ∣ y.qDegree - c
  · rw [if_pos hy]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxy : leeIncidence D x y = 0
    · simp [hxy]
    · have := qDegree_eq_or_add_four_of_leeIncidence_ne_zero hxy
      rw [if_pos (by omega)]
  · rw [if_neg hy]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hxy : leeIncidence D x y = 0
    · simp [hxy]
    · have := qDegree_eq_or_add_four_of_leeIncidence_ne_zero hxy
      rw [if_neg (by omega), zero_mul]

theorem mem_qFiltrationDegree_iff (o : D.Orientation) (i p : ℤ) (f : EnhancedState D → ℚ) :
    f ∈ qFiltrationDegree D o i p ↔ ∀ x, f x ≠ 0 → x.homologicalDegree o = i ∧
      p ≤ x.qDegree + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
        - 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) := by
  have hh : f ∈ homologicalGrading ℚ D o i ↔ ∀ x, f x ≠ 0 → x.homologicalDegree o = i := by
    unfold homologicalGrading
    rw [ModuleComplex.span_basisFun_image_eq_supportedOn ℚ _ i, ModuleComplex.mem_supportedOn]
    exact forall_congr' fun x => not_imp_comm
  rw [qFiltrationDegree, Submodule.mem_inf, mem_qFiltration_iff, hh]
  exact ⟨fun h x hx => ⟨h.2 x hx, h.1 x hx⟩,
    fun h => ⟨fun x hx => (h x hx).2, fun x hx => (h x hx).1⟩⟩

theorem qFiltrationDegree_antitone (o : D.Orientation) (i : ℤ) :
    Antitone (qFiltrationDegree D o i) := by
  intro p p' h f hf
  rw [mem_qFiltrationDegree_iff] at hf ⊢
  exact fun x hx => ⟨(hf x hx).1, h.trans (hf x hx).2⟩

/-- The terms with the indices `4k + 1` and `4k + 4` of the filtration by single steps agree. -/
theorem nonempty_page_equiv_add_three (o : D.Orientation) (i₀ i₁ i₂ : ℤ) (k : ℕ) (p : ℤ) :
    Nonempty (page (leeDifferential D) (leeDifferential D) (qFiltrationDegree D o i₀)
        (qFiltrationDegree D o i₁) (qFiltrationDegree D o i₂) (4 * (k : ℤ) + 1) p ≃ₗ[ℚ]
      page (leeDifferential D) (leeDifferential D) (qFiltrationDegree D o i₀)
        (qFiltrationDegree D o i₁) (qFiltrationDegree D o i₂) (4 * ((k + 1 : ℕ) : ℤ)) p) := by
  set c := p - ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
    + 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) with hc
  refine nonempty_page_equiv_of_gap _ _ _ _ _ (leeDifferential_comp_leeDifferential D)
    (qFiltrationDegree_antitone o _) (qFiltrationDegree_antitone o _) (by push_cast; omega)
    (residuePart D c) (residuePart D c) (residuePart D c) (leeDifferential_comp_residuePart c)
    (leeDifferential_comp_residuePart c) (fun f hf => ?_) (fun f hf => ?_) fun f hf => ?_
  · rw [mem_qFiltrationDegree_iff] at hf ⊢
    rw [mem_qFiltrationDegree_iff]
    constructor <;> intro x hx
    · rw [residuePart_apply] at hx
      split_ifs at hx
      · exact hf x hx
      · exact absurd rfl hx
    · rw [Pi.sub_apply, residuePart_apply] at hx
      split_ifs at hx with h
      · simp at hx
      · obtain ⟨h1, h2⟩ := hf x (by simpa using hx)
        exact ⟨h1, by omega⟩
  all_goals
    rw [mem_qFiltrationDegree_iff] at hf ⊢
    intro x hx
    rw [residuePart_apply] at hx
    split_ifs at hx with h
    · obtain ⟨h1, h2⟩ := hf x hx
      exact ⟨h1, by push_cast at *; omega⟩
    · exact absurd rfl hx

/-- The class of a cycle goes to zero under the composite of two differentials of a page. -/
theorem leePageDifferential_comp (o : D.Orientation) (k : ℕ) (i j : ℤ) :
    leePageDifferential D o k (i + 1) (j + 4 * k) ∘ₗ leePageDifferential D o k i j = 0 := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
  show Submodule.Quotient.mk _ = 0
  rw [Submodule.Quotient.mk_eq_zero]
  show leeDifferential D (leeDifferential D z.1) ∈ boundaries _ _ _ _ _ _ _
  rw [← LinearMap.comp_apply, leeDifferential_comp_leeDifferential]
  exact Submodule.zero_mem _

/-- The homology of the differential `d_k` of the Lee spectral sequence at the bidegree
`(i + 1, j + 4k)` is the term `E_{k+1}` in that bidegree. -/
theorem nonempty_homology_leePageDifferential_equiv (o : D.Orientation) (k : ℕ) (i j : ℤ) :
    Nonempty ((↥(LinearMap.ker (leePageDifferential D o k (i + 1) (j + 4 * k))) ⧸
        (LinearMap.range (leePageDifferential D o k i j)).submoduleOf _) ≃ₗ[ℚ]
      leePage D o (k + 1) (i + 1) (j + 4 * k)) := by
  have hsucc : ∀ i p, qFiltrationDegree D o i (p + 1) ≤ qFiltrationDegree D o i p := fun i p =>
    qFiltrationDegree_antitone o i (by omega)
  obtain ⟨e⟩ := nonempty_homology_pageDifferential_equiv (leeDifferential D) (leeDifferential D)
    (leeDifferential D) (leeDifferential D) (qFiltrationDegree D o (i - 1))
    (qFiltrationDegree D o i) (qFiltrationDegree D o (i + 1)) (qFiltrationDegree D o (i + 1 + 1))
    (qFiltrationDegree D o (i + 1 + 1 + 1)) (leeDifferential_comp_leeDifferential D)
    (leeDifferential_comp_leeDifferential D) (leeDifferential_comp_leeDifferential D) (hsucc _)
    (hsucc _) (hsucc _) (4 * (k : ℤ)) j
  obtain ⟨e'⟩ := nonempty_page_equiv_add_three o i (i + 1) (i + 1 + 1) k (j + 4 * k)
  unfold leePage leePageDifferential
  have hb : ∀ r : ℤ,
      boundaries (leeDifferential D) (leeDifferential D) (qFiltrationDegree D o i)
        (qFiltrationDegree D o (i + 1)) (qFiltrationDegree D o (i + 1 + 1)) r (j + 4 * k) =
      boundaries (leeDifferential D) (leeDifferential D) (qFiltrationDegree D o (i + 1 - 1))
        (qFiltrationDegree D o (i + 1)) (qFiltrationDegree D o (i + 1 + 1)) r (j + 4 * k) :=
    fun r => by rw [add_sub_cancel_right]
  obtain ⟨e''⟩ := LinearMap.nonempty_homology_congr
    (f := pageDifferential (leeDifferential D) (leeDifferential D) (leeDifferential D)
      (qFiltrationDegree D o (i - 1)) (qFiltrationDegree D o i) (qFiltrationDegree D o (i + 1))
      (qFiltrationDegree D o (i + 1 + 1)) (leeDifferential_comp_leeDifferential D)
      (leeDifferential_comp_leeDifferential D) (4 * (k : ℤ)) j)
    (g := pageDifferential (leeDifferential D) (leeDifferential D) (leeDifferential D)
      (qFiltrationDegree D o i) (qFiltrationDegree D o (i + 1)) (qFiltrationDegree D o (i + 1 + 1))
      (qFiltrationDegree D o (i + 1 + 1 + 1)) (leeDifferential_comp_leeDifferential D)
      (leeDifferential_comp_leeDifferential D) (4 * (k : ℤ)) (j + 4 * k))
    (f' := leePageDifferential D o k i j) (g' := leePageDifferential D o k (i + 1) (j + 4 * k))
    (Submodule.quotEquivOfEq _ _ (congrArg (Submodule.submoduleOf · _) (hb _)))
    (fun x => by
      induction x using Submodule.Quotient.induction_on with
      | _ z => rfl)
    (fun y => by
      induction y using Submodule.Quotient.induction_on with
      | _ z =>
        show Submodule.Quotient.mk _ = 0 ↔ Submodule.Quotient.mk _ = 0
        rw [Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
        show leeDifferential D z.1 ∈ boundaries _ _ _ _ _ _ _ ↔
          leeDifferential D z.1 ∈ boundaries _ _ _ _ _ _ _
        rw [add_sub_cancel_right])
  exact ⟨e''.symm.trans ((e.trans e').trans
    (Submodule.quotEquivOfEq _ _ (congrArg (Submodule.submoduleOf · _) (hb _))))⟩

/-- From some page on, the terms `E_k^{i,j}` are the graded pieces of the homology of Lee's
complex in homological degree `i` for the quantum filtration. -/
theorem exists_forall_nonempty_leePage_equiv_grHomology (o : D.Orientation) (i : ℤ) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ j, Nonempty (leePage D o k i j ≃ₗ[ℚ]
      grHomology (leeDifferential D) (leeDifferential D) (qFiltrationDegree D o i) j) := by
  classical
  let Q : EnhancedState D → ℤ := fun x => x.qDegree
    + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
    - 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)
  obtain ⟨p₀, hp₀⟩ := (Set.finite_range Q).bddBelow
  obtain ⟨p₁, hp₁⟩ := (Set.finite_range Q).bddAbove
  have h₀ : ∀ i p, p ≤ p₀ → qFiltrationDegree D o i p = qFiltrationDegree D o i p₀ :=
    fun i p hp => le_antisymm (fun f hf => (mem_qFiltrationDegree_iff o i p₀ f).2 fun x hx =>
      ⟨((mem_qFiltrationDegree_iff o i p f).1 hf x hx).1, hp₀ ⟨x, rfl⟩⟩)
      (qFiltrationDegree_antitone o i hp)
  have h₁ : ∀ i, qFiltrationDegree D o i (p₁ + 1) = ⊥ := fun i => by
    refine (Submodule.eq_bot_iff _).2 fun f hf => funext fun x => by_contra fun hx => ?_
    have h1 := ((mem_qFiltrationDegree_iff o i (p₁ + 1) f).1 hf x hx).2
    have h2 := hp₁ ⟨x, rfl⟩
    simp only [Q] at h2
    omega
  have hrange : ∀ p, qFiltrationDegree D o i p ⊓ LinearMap.range (leeDifferential D) ≤
      (qFiltrationDegree D o (i - 1) p₀).map (leeDifferential D) := by
    rintro p _ ⟨hf, w, rfl⟩
    set h : ℤ := i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) with hh
    have hdeg : ∀ x : EnhancedState D, x.homologicalDegree o = i ↔ x.height = h := fun x => by
      rw [hh]
      unfold EnhancedState.homologicalDegree EnhancedState.height
      omega
    refine ⟨heightPart D (h - 1) w, (mem_qFiltrationDegree_iff o _ _ _).2 fun x hx => ?_, ?_⟩
    · rw [heightPart_apply] at hx
      split_ifs at hx with hx'
      · refine ⟨?_, hp₀ ⟨x, rfl⟩⟩
        unfold EnhancedState.homologicalDegree EnhancedState.height at *
        omega
      · exact absurd rfl hx
    · rw [leeDifferential_heightPart, sub_add_cancel]
      exact heightPart_eq_self fun x hx =>
        (hdeg x).1 ((mem_qFiltrationDegree_iff o i p _).1 hf x hx).1
  have hpres : ∀ i p, qFiltrationDegree D o i p ≤
      (qFiltrationDegree D o (i + 1) p).comap (leeDifferential D) := fun i p f hf => by
    rw [Submodule.mem_comap, mem_qFiltrationDegree_iff]
    intro y hy
    rw [leeDifferential_apply] at hy
    obtain ⟨x, -, hxy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    obtain ⟨h1, h2⟩ := (mem_qFiltrationDegree_iff o i p f).1 hf x (left_ne_zero_of_mul hxy)
    have hne : leeIncidence D x y ≠ 0 := by exact_mod_cast right_ne_zero_of_mul hxy
    have hh := EnhancedState.height_of_cubeIncidence_ne_zero hne
    have hq := qDegree_eq_or_add_four_of_leeIncidence_ne_zero hne
    unfold EnhancedState.homologicalDegree EnhancedState.height at *
    constructor <;> omega
  have hsucc : ∀ i p, qFiltrationDegree D o i (p + 1) ≤ qFiltrationDegree D o i p := fun i p =>
    qFiltrationDegree_antitone o i (by omega)
  obtain ⟨-, hconv⟩ := converges_of_bounded (leeDifferential D) (leeDifferential D)
    (qFiltrationDegree D o (i - 1)) (qFiltrationDegree D o i) (qFiltrationDegree D o (i + 1))
    (leeDifferential_comp_leeDifferential D) (hsucc _) (hsucc _) (hsucc _)
    (fun p => le_of_le_of_eq (hpres (i - 1) p) (by rw [sub_add_cancel])) (hpres i) (h₀ _) (h₁ _)
    hrange
  refine ⟨(p₁ + 1 - p₀).toNat, fun k hk j => ?_⟩
  obtain ⟨e⟩ := nonempty_page_equiv_pageInfty_of_le (leeDifferential D) (leeDifferential D)
    (qFiltrationDegree D o (i - 1)) (qFiltrationDegree D o i) (qFiltrationDegree D o (i + 1))
    (leeDifferential_comp_leeDifferential D)
    (qFiltrationDegree_antitone o _) (qFiltrationDegree_antitone o _)
    (qFiltrationDegree_antitone o _) (h₀ _) (h₀ _) (h₁ _) (h₁ _) (4 * (k : ℤ)) (by omega) j
  obtain ⟨e', -⟩ := hconv j
  exact ⟨e.trans e'⟩

end KhovanovB
