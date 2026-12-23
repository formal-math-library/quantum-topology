import Canon.InfinityCat.ClassifyingDiagram
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.SSet.JoyalHorn.Dual

/-!
# The core of a quasicategory is a Kan complex

Inner horns of the core have fillers in the quasicategory, and so do outer horns by Joyal's
theorem, their edges being invertible.  A filler lies in the core: in dimension at least three all
its edges are those of the horn, and in dimension two the third edge is invertible as soon as the
other two are.

See more: Lurie, *Higher topos theory*, Proposition 1.2.5.3.

## Main results

* `InfinityCat.kanComplex_core_of_innerHorns`: the core of a quasicategory is a Kan complex.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite HomotopicalAlgebra modelCategoryQuillen

noncomputable section

namespace InfinityCat

namespace CoreKan

variable {X : SSet.{u}}

/-- An edge with an inverse is invertible. -/
theorem isInvertibleEdge_of_invStruct {x y : X _⦋0⦌} {e : Edge x y} (I : e.InvStruct) :
    IsInvertibleEdge e :=
  ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

variable [Quasicategory X]

/-- An edge is invertible exactly when its class in the homotopy category is an isomorphism. -/
theorem isInvertibleEdge_iff_isIso {x y : X _⦋0⦌} (e : Edge x y) :
    IsInvertibleEdge e ↔ IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) :=
  ⟨fun h => isIso_homMk_of_invStruct h.nonempty_invStruct.some,
    fun h => isInvertibleEdge_of_invStruct (nonempty_invStruct_of_isIso_homMk e h).some⟩

/-- Two invertible edges of a triangle make the third invertible. -/
theorem isInvertibleEdge_face (s : X _⦋2⦌) (i : Fin 3)
    (h : ∀ j, j ≠ i → IsInvertibleEdge (Edge.mk' (X.δ j s))) :
    IsInvertibleEdge (Edge.mk' (X.δ i s)) := by
  have h₁ : X.δ 1 (X.δ 1 s) = X.δ 1 (X.δ 2 s) :=
    (δ_comp_δ_apply (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl s).symm
  have h₂ : X.δ 0 (X.δ 2 s) = X.δ 1 (X.δ 0 s) :=
    δ_comp_δ_apply (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) s
  have h₃ : X.δ 0 (X.δ 1 s) = X.δ 0 (X.δ 0 s) :=
    δ_comp_δ_apply (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl s
  let f : Edge (X.δ 1 (X.δ 2 s)) (X.δ 0 (X.δ 2 s)) := Edge.mk' (X.δ 2 s)
  let g : Edge (X.δ 0 (X.δ 2 s)) (X.δ 0 (X.δ 0 s)) := Edge.mk (X.δ 0 s) h₂.symm rfl
  let k : Edge (X.δ 1 (X.δ 2 s)) (X.δ 0 (X.δ 0 s)) := Edge.mk (X.δ 1 s) h₁ h₃
  have hc := Truncated.HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (e₀₁ := f) (e₁₂ := g) (e₀₂ := k) s rfl rfl rfl).toTruncated
  have hf : (2 : Fin 3) ≠ i → IsIso (Truncated.HomotopyCategory.homMk f.toTruncated) := fun hne =>
    (isInvertibleEdge_iff_isIso f).1 (isInvertibleEdge_of_edge_eq rfl (h 2 hne))
  have hg : (0 : Fin 3) ≠ i → IsIso (Truncated.HomotopyCategory.homMk g.toTruncated) := fun hne =>
    (isInvertibleEdge_iff_isIso g).1
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' (X.δ 0 s)) (f' := g)
        (Edge.mk_edge (X.δ 0 s) h₂.symm rfl).symm (h 0 hne))
  have hk : (1 : Fin 3) ≠ i → IsIso (Truncated.HomotopyCategory.homMk k.toTruncated) := fun hne =>
    (isInvertibleEdge_iff_isIso k).1
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' (X.δ 1 s)) (f' := k)
        (Edge.mk_edge (X.δ 1 s) h₁ h₃).symm (h 1 hne))
  fin_cases i
  · have := hf (by decide)
    have := hk (by decide)
    rw [← hc] at this
    exact isInvertibleEdge_of_edge_eq (f := g) rfl
      ((isInvertibleEdge_iff_isIso g).2 (IsIso.of_isIso_comp_left
        (Truncated.HomotopyCategory.homMk f.toTruncated) _))
  · have := hf (by decide)
    have := hg (by decide)
    exact isInvertibleEdge_of_edge_eq (f := k) rfl
      ((isInvertibleEdge_iff_isIso k).2 (hc ▸ inferInstance))
  · have := hg (by decide)
    have := hk (by decide)
    rw [← hc] at this
    exact isInvertibleEdge_of_edge_eq (f := f) rfl
      ((isInvertibleEdge_iff_isIso f).2 (IsIso.of_isIso_comp_right _
        (Truncated.HomotopyCategory.homMk g.toTruncated)))

/-- The edge of a horn in the core is invertible. -/
theorem nonempty_invStruct_app {K : SSet.{u}} (t : K ⟶ (core X : SSet.{u})) (e : K _⦋1⦌) :
    Nonempty (Edge.mk' ((t ≫ (core X).ι).app _ e)).InvStruct := by
  have h := (t.app _ e).2 (𝟙 _)
  exact (isInvertibleEdge_of_edge_eq (f' := Edge.mk' ((t ≫ (core X).ι).app _ e))
    (Functor.map_id_apply X _ _) h).nonempty_invStruct

/-- A filler in the quasicategory of a horn in the core lies in the core. -/
theorem mem_core_of_horn {n : ℕ} {i : Fin (n + 3)}
    (t : (Λ[n + 2, i] : SSet.{u}) ⟶ (core X : SSet.{u})) (σ : Δ[n + 2] ⟶ X)
    (hσ : Λ[n + 2, i].ι ≫ σ = t ≫ (core X).ι) :
    SSet.yonedaEquiv σ ∈ (core X).obj (op ⦋n + 2⦌) := by
  have hface : ∀ j, j ≠ i → ∀ e' : ⦋1⦌ ⟶ ⦋n + 1⦌,
      IsInvertibleEdge (Edge.mk' (X.map (e' ≫ SimplexCategory.δ j).op (SSet.yonedaEquiv σ))) := by
    intro j hj e'
    refine isInvertibleEdge_of_edge_eq ?_ ((SSet.yonedaEquiv (horn.ι i j hj ≫ t)).2 e')
    change X.map e'.op ((core X).ι.app _ (SSet.yonedaEquiv (horn.ι i j hj ≫ t))) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, ← hσ, ← Category.assoc, horn.ι_ι, op_comp,
      Functor.map_comp_apply]
    exact congrArg (X.map e'.op) (SSet.yonedaEquiv_naturality (SimplexCategory.δ j) σ).symm
  intro e
  by_cases h : ∃ j, j ≠ i ∧ j ≠ e.toOrderHom 0 ∧ j ≠ e.toOrderHom 1
  · obtain ⟨j, hj, h0, h1⟩ := h
    obtain ⟨e', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' e j fun x => by
      fin_cases x <;> first | exact h0.symm | exact h1.symm
    exact hface j hj e'
  · push Not at h
    obtain rfl : n = 0 := by
      by_contra hn
      have : ∃ j : Fin (n + 3), j ∉ ({i, e.toOrderHom 0, e.toOrderHom 1} : Finset (Fin (n + 3))) :=
        Finset.exists_mem_notMem_of_card_lt_card (s := ({i, e.toOrderHom 0, e.toOrderHom 1} :
          Finset (Fin (n + 3)))) (t := Finset.univ) ((Finset.card_le_three).trans_lt (by
            simp only [Finset.card_univ, Fintype.card_fin]
            omega)) |>.imp fun _ h => h.2
      obtain ⟨j, hj⟩ := this
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact hj.2.2 (h j hj.1 hj.2.1)
    have he : e = SimplexCategory.δ i := by
      have key : ∀ (i a b : Fin 3), a ≤ b → (∀ j, j ≠ i → j ≠ a → j = b) →
          ∀ x : Fin 2, (![a, b] x : Fin 3) = i.succAbove x := by decide
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
      have k := key i (e.toOrderHom 0) (e.toOrderHom 1) (e.toOrderHom.monotone (Fin.zero_le 1)) h x
      fin_cases x <;> exact k
    subst he
    refine isInvertibleEdge_face (SSet.yonedaEquiv σ) i fun j hj => ?_
    have := hface j hj (𝟙 _)
    rwa [Category.id_comp] at this

/-- Every horn in the core of a quasicategory has a filler. -/
theorem exists_filler (n : ℕ) (i : Fin (n + 2))
    (t : (Λ[n + 1, i] : SSet.{u}) ⟶ (core X : SSet.{u})) :
    ∃ φ : Δ[n + 1] ⟶ (core X : SSet.{u}), Λ[n + 1, i].ι ≫ φ = t := by
  cases n with
  | zero =>
    have h : 1 - i ≠ i := by fin_cases i <;> decide
    refine ⟨const (yonedaEquiv (horn.ι i (1 - i) h ≫ t)), horn.hom_ext' fun j hj => ?_⟩
    obtain rfl : j = 1 - i := by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl hj
    rw [← Category.assoc, horn.ι_ι, comp_const]
    exact (yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)
  | succ k =>
    have key : ∃ σ : Δ[k + 2] ⟶ X, Λ[k + 2, i].ι ≫ σ = t ≫ (core X).ι := by
      by_cases h₀ : i = 0
      · subst h₀
        have : Quasicategory (⊤_ SSet.{u}) := by
          rw [quasicategory_iff_innerFibration, innerFibration_iff,
            Subsingleton.elim (terminal.from (⊤_ SSet.{u})) (𝟙 _)]
          exact innerFibrations.id_mem _
        have : InnerFibration (terminal.from X) :=
          (quasicategory_iff_innerFibration _).1 inferInstance
        obtain ⟨φ, hφ, -⟩ := JoyalHorn.exists_lift_horn_zero_of_isEquivalenceEdge
          (F := terminal.from X) (t ≫ (core X).ι) (terminal.from _) (terminal.hom_ext _ _)
          (horn.edge (k + 2) 0 0 1 (Fin.zero_le _) (by
            rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
            exact Finset.card_le_two.trans (by omega))) rfl rfl (nonempty_invStruct_app t _)
        exact ⟨φ, hφ⟩
      · by_cases hl : i = Fin.last (k + 2)
        · subst hl
          exact JoyalHorn.exists_filler_horn_last_of_isEquivalenceEdge (t ≫ (core X).ι)
            (horn.edge (k + 2) (Fin.last (k + 2)) (Fin.last (k + 1)).castSucc (Fin.last (k + 2))
              (Fin.le_last _) (by
                rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
                exact Finset.card_le_two.trans (by omega))) rfl rfl
            (nonempty_invStruct_app t _)
        · obtain ⟨φ, hφ⟩ := Quasicategory.hornFilling (Fin.pos_of_ne_zero h₀)
            (lt_of_le_of_ne (Fin.le_last i) hl) (t ≫ (core X).ι)
          exact ⟨φ, hφ.symm⟩
    obtain ⟨σ, hσ⟩ := key
    refine ⟨SSet.yonedaEquiv.symm ⟨_, mem_core_of_horn t σ hσ⟩,
      (cancel_mono (core X).ι).1 ?_⟩
    rw [Category.assoc, ← hσ]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    exact (congrArg ((core X).ι.app _) (Equiv.apply_symm_apply _ _)).symm.trans rfl |>.symm

end CoreKan

/-- The core of a quasicategory is a Kan complex. -/
theorem kanComplex_core_of_innerHorns (X : SSet.{u}) [Quasicategory X] :
    KanComplex (core X : SSet.{u}) := by
  refine (HomotopicalAlgebra.isFibrant_iff _).2 ⟨?_⟩
  rw [fibrations_eq]
  intro _ _ _ hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun {t _} _ => ?_⟩
  obtain ⟨φ, hφ⟩ := CoreKan.exists_filler n i t
  exact ⟨⟨{ l := φ, fac_left := hφ, fac_right := by subsingleton }⟩⟩

end InfinityCat
