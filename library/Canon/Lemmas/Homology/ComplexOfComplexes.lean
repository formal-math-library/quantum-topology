/-
Vanishing of cohomology along a complex of acyclic complexes.
-/
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# Complexes of acyclic complexes

Let `E` be a complex of cochain complexes, each without cohomology in positive degree. If the
cohomology complexes of `E` in positive degree vanish beyond `r` and have no cohomology above
`N`, and the complex
`j ↦ H⁰(E j)` is exact above `c`, then the cycles of `E` have no cohomology above `N + max r c + 1`.
This replaces the spectral sequence of the bicomplex.
-/

open CategoryTheory Limits

universe v u

namespace CochainComplex

variable {V : Type u} [Category.{v} V] [Abelian V]

/-- Vanishing in a short exact sequence of cochain complexes, middle term. -/
theorem isZero_homology_middle {S : ShortComplex (CochainComplex V ℕ)} (hS : S.ShortExact) {i : ℕ}
    (h₁ : IsZero (S.X₁.homology i)) (h₃ : IsZero (S.X₃.homology i)) :
    IsZero (S.X₂.homology i) :=
  (hS.homology_exact₂ i).isZero_X₂ (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

/-- Vanishing in a short exact sequence of cochain complexes, first term. -/
theorem isZero_homology_left {S : ShortComplex (CochainComplex V ℕ)} (hS : S.ShortExact) {i : ℕ}
    (h₃ : IsZero (S.X₃.homology i)) (h₂ : IsZero (S.X₂.homology (i + 1))) :
    IsZero (S.X₁.homology (i + 1)) :=
  (hS.homology_exact₁ i (i + 1) rfl).isZero_X₂ (h₃.eq_of_src _ _) (h₂.eq_of_tgt _ _)

variable (E : CochainComplex (CochainComplex V ℕ) ℕ)

private lemma iCycles_toCycles (j : ℕ) : E.iCycles j ≫ E.toCycles j (j + 1) = 0 := by
  rw [← cancel_mono (E.iCycles (j + 1)), Category.assoc, HomologicalComplex.toCycles_i,
    HomologicalComplex.iCycles_d, zero_comp]

private lemma exact_iCycles_toCycles (j : ℕ) :
    (ShortComplex.mk (E.iCycles j) (E.toCycles j (j + 1)) (iCycles_toCycles E j)).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro A x hx
  dsimp at x hx ⊢
  have hd : x ≫ E.d j (j + 1) = 0 := by
    rw [← HomologicalComplex.toCycles_i, reassoc_of% hx, zero_comp]
  exact ⟨A, 𝟙 A, inferInstance, E.liftCycles x (j + 1) (CochainComplex.next ℕ j) hd, by simp⟩

private lemma shortExact_cycles (j : ℕ) :
    (ShortComplex.mk (E.iCycles j) (cokernel.π (E.iCycles j))
      (cokernel.condition _)).ShortExact :=
  { exact := ShortComplex.exact_cokernel _ }

private lemma shortExact_boundaries (j : ℕ) :
    ∃ (f : cokernel (E.iCycles j) ⟶ E.cycles (j + 1)) (w : f ≫ E.homologyπ (j + 1) = 0),
      cokernel.π (E.iCycles j) ≫ f = E.toCycles j (j + 1) ∧
        (ShortComplex.mk f (E.homologyπ (j + 1)) w).ShortExact := by
  let f : cokernel (E.iCycles j) ⟶ E.cycles (j + 1) :=
    cokernel.desc _ (E.toCycles j (j + 1)) (iCycles_toCycles E j)
  have w : f ≫ E.homologyπ (j + 1) = 0 := by
    rw [← cancel_epi (cokernel.π (E.iCycles j)), cokernel.π_desc_assoc,
      HomologicalComplex.toCycles_comp_homologyπ, comp_zero]
  have hmono : Mono f := (exact_iCycles_toCycles E j).mono_cokernelDesc
  refine ⟨f, w, cokernel.π_desc _ _ _, { exact := ?_ }⟩
  refine ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ' _ _ fun k hk => ?_)
  refine ⟨(E.homologyIsCokernel j (j + 1) (CochainComplex.prev_nat_succ j)).desc
    (CokernelCofork.ofπ k ?_),
    (E.homologyIsCokernel j (j + 1) (CochainComplex.prev_nat_succ j)).fac _
      WalkingParallelPair.one⟩
  rw [← cokernel.π_desc (E.iCycles j) (E.toCycles j (j + 1)) (iCycles_toCycles E j),
    Category.assoc, hk, comp_zero]

variable {E}

/-- The cycles of a complex of acyclic complexes have bounded cohomology when the cohomology
complexes do and the complex of zeroth cohomologies is eventually exact. -/
theorem isZero_homology_cycles {N r c : ℕ}
    (hacyc : ∀ j i, 1 ≤ i → IsZero ((E.X j).homology i))
    (hhom : ∀ j i, N < i → IsZero ((E.homology (j + 1)).homology i))
    (hzero : ∀ j, r ≤ j → IsZero (E.homology j))
    (hH₀ : ∀ j, c < j →
      IsZero ((((HomologicalComplex.homologyFunctor V (ComplexShape.up ℕ) 0).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj E).homology j))
    (j i : ℕ) (hi : N + max r c + 1 < i) : IsZero ((E.cycles j).homology i) := by
  let J := max r c
  -- beyond `max r c` the cycles are acyclic
  have hlarge : ∀ i j, J ≤ j → IsZero ((E.cycles j).homology (i + 1)) := by
    intro i
    induction i with
    | zero =>
      intro j hj
      obtain ⟨f, w, hf, hS⟩ := shortExact_boundaries E j
      have : IsIso f := by
        have := hS.mono_f
        have : Epi f := hS.exact.epi_f ((hzero (j + 1) (by omega)).eq_of_tgt _ _)
        exact isIso_of_mono_of_epi f
      refine ((shortExact_cycles E j).homology_exact₁ 0 1 rfl).isZero_X₂ ?_
        ((hacyc j 1 le_rfl).eq_of_tgt _ _)
      suffices Epi (HomologicalComplex.homologyMap (cokernel.π (E.iCycles j)) 0) from
        (cancel_epi (HomologicalComplex.homologyMap (cokernel.π (E.iCycles j)) 0)).1
          (((shortExact_cycles E j).comp_δ 0 1 rfl).trans comp_zero.symm)
      suffices Epi (HomologicalComplex.homologyMap (E.toCycles j (j + 1)) 0) by
        have h : HomologicalComplex.homologyMap (cokernel.π (E.iCycles j)) 0 =
            HomologicalComplex.homologyMap (E.toCycles j (j + 1)) 0 ≫
              HomologicalComplex.homologyMap (inv f) 0 := by
          rw [← HomologicalComplex.homologyMap_comp, ← hf, Category.assoc, IsIso.hom_inv_id,
            Category.comp_id]
        rw [h]
        have : IsIso (HomologicalComplex.homologyMap (inv f) 0) :=
          inferInstanceAs (IsIso ((HomologicalComplex.homologyFunctor V _ 0).map (inv f)))
        exact epi_comp _ _
      rw [epi_iff_surjective_up_to_refinements]
      intro A x
      have hex := ((((HomologicalComplex.homologyFunctor V (ComplexShape.up ℕ) 0).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj E).exactAt_iff' j (j + 1) (j + 2) (by simp) (by simp)).1
          ((HomologicalComplex.exactAt_iff_isZero_homology _ _).2 (hH₀ (j + 1) (by omega)))
      obtain ⟨A', π, hπ, y, hy⟩ := hex.exact_up_to_refinements
        (x ≫ HomologicalComplex.homologyMap (E.iCycles (j + 1)) 0) (by
          change (x ≫ _) ≫ HomologicalComplex.homologyMap (E.d (j + 1) (j + 2)) 0 = 0
          rw [Category.assoc, ← HomologicalComplex.homologyMap_comp, HomologicalComplex.iCycles_d,
            HomologicalComplex.homologyMap_zero, comp_zero])
      refine ⟨A', π, hπ, (y : A' ⟶ (E.X j).homology 0), ?_⟩
      have := HomologicalComplex.mono_homologyMap_of_mono_of_not_rel (E.iCycles (j + 1)) 0
        (fun i hi => by simp at hi)
      refine (cancel_mono (HomologicalComplex.homologyMap (E.iCycles (j + 1)) 0)).1
        ((Category.assoc _ _ _).trans (hy.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
      refine congrArg (y ≫ ·) (Eq.trans ?_ (HomologicalComplex.homologyMap_comp _ _ _))
      rw [HomologicalComplex.toCycles_i]
      rfl
    | succ i ih =>
      intro j hj
      obtain ⟨f, w, -, hS⟩ := shortExact_boundaries E j
      refine isZero_homology_left (shortExact_cycles E j) ?_ (hacyc j _ (by omega))
      refine isZero_homology_left hS ?_ (ih (j + 1) (by omega))
      exact (HomologicalComplex.homologyFunctor V _ i).map_isZero (hzero (j + 1) (by omega))
  -- below, each step costs one degree
  suffices ∀ m j, J ≤ j + m → ∀ i, N + m + 1 < i → IsZero ((E.cycles j).homology i) from
    this J j (by omega) i hi
  intro m
  induction m with
  | zero =>
    intro j hj i hi
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    exact hlarge i j (by omega)
  | succ m ih =>
    intro j hj i hi
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 + 1 := ⟨i - 2, by omega⟩
    obtain ⟨f, w, -, hS⟩ := shortExact_boundaries E j
    refine isZero_homology_left (shortExact_cycles E j) ?_ (hacyc j _ (by omega))
    exact isZero_homology_left hS (hhom j i (by omega))
      (ih (j + 1) (by omega) (i + 1) (by omega))

/-- A complex mapping to the zero cycles of a complex of acyclic complexes, with bounded
cohomology of kernel and cokernel, has bounded cohomology. -/
theorem isZero_homology_of_map_cycles {N r c : ℕ} {X : CochainComplex V ℕ} (ε : X ⟶ E.cycles 0)
    (hker : ∀ i, N < i → IsZero ((kernel ε).homology i))
    (hcoker : ∀ i, N < i → IsZero ((cokernel ε).homology i))
    (hacyc : ∀ j i, 1 ≤ i → IsZero ((E.X j).homology i))
    (hhom : ∀ j i, N < i → IsZero ((E.homology (j + 1)).homology i))
    (hzero : ∀ j, r ≤ j → IsZero (E.homology j))
    (hH₀ : ∀ j, c < j →
      IsZero ((((HomologicalComplex.homologyFunctor V (ComplexShape.up ℕ) 0).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj E).homology j))
    (i : ℕ) (hi : N + max r c + 1 < i) : IsZero (X.homology i) := by
  have h₁ : (ShortComplex.mk (kernel.ι ε) (cokernel.π (kernel.ι ε))
      (cokernel.condition _)).ShortExact := { exact := ShortComplex.exact_cokernel _ }
  let f : cokernel (kernel.ι ε) ⟶ E.cycles 0 := cokernel.desc _ ε (kernel.condition ε)
  have hf : Mono f := (ShortComplex.exact_kernel ε).mono_cokernelDesc
  have w : f ≫ cokernel.π ε = 0 := by
    rw [← cancel_epi (cokernel.π (kernel.ι ε)), cokernel.π_desc_assoc, cokernel.condition,
      comp_zero]
  have h₂ : (ShortComplex.mk f (cokernel.π ε) w).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ' _ _ fun k hk =>
        ⟨cokernel.desc ε k (by rw [← cokernel.π_desc (kernel.ι ε) ε (kernel.condition ε),
          Category.assoc, hk, comp_zero]), cokernel.π_desc _ _ _⟩) }
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  refine isZero_homology_middle h₁ (hker _ (by omega)) (isZero_homology_left h₂ ?_ ?_)
  · exact hcoker _ (by omega)
  · exact isZero_homology_cycles hacyc hhom hzero hH₀ 0 _ (by omega)

end CochainComplex
