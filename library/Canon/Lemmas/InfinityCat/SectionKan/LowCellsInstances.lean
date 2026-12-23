import Canon.InfinityCat.DeltaAlgebra
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.SectionKan.InertMaps
import Canon.Lemmas.InfinityCat.SectionKan.LowCells

/-!
# The cells of pointed finite sets and of the simplex category

The maps to one point that keep a single point are the cells under a pointed finite set for the
semi-inert maps, the elementary intervals those under an object of the opposite of the simplex
category for the cellular maps.  The Segal condition says that the functors associated to these
cells exhibit the fibre as a product (Lurie, *Higher algebra*, Sections 2.0 and 4.1.2).

## Main results

* `InfinityCat.FinPtd.isCellFamily_rho`, `InfinityCat.FinPtd.exists_isAssociatedFunctor_rho`
* `InfinityCat.Cuts.isCellFamily_cell`, `InfinityCat.Cuts.exists_isAssociatedFunctor_cell`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

open SectionKan

namespace FinPtd

/-- The maps to one point that keep a single point are the cells. -/
theorem isCellFamily_rho (b : FinPtd.{u}) :
    IsCellFamily semiInert (FinPtd.of 1) (FinPtd.of 0) b (rho b.card) where
  mem i := inertMaps_le_semiInert _ (inertMaps_rho b.card i)
  injective i j e := by
    have h := congrFun e i
    by_contra hne
    exact absurd (((if_pos rfl).symm.trans h).trans (if_neg hne)) (by simp)
  cell_or_null f hf := by
    by_cases h : ∃ i, f i ≠ none
    · obtain ⟨i, hi⟩ := h
      refine Or.inl ⟨i, funext fun l ↦ ?_⟩
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hi
      obtain rfl : p = 0 := Subsingleton.elim _ _
      change f l = if l = i then some (0 : Fin 1) else none
      split_ifs with hl
      · subst hl
        exact hp
      · by_contra hne
        obtain ⟨p', hp'⟩ := Option.ne_none_iff_exists'.1 hne
        obtain rfl : p' = 0 := Subsingleton.elim _ _
        exact hl (hf l i (hp'.trans hp.symm) hne)
    · push Not at h
      exact Or.inr ⟨fun _ ↦ none, fun i ↦ Fin.elim0 i, fun _ _ _ hne ↦ absurd rfl hne,
        fun i ↦ Fin.elim0 i, funext fun i ↦ (h i).symm⟩
  not_null i g h _ _ e := by
    have := congrFun e i
    rw [comp_apply] at this
    rcases hg : g i with _ | j
    · rw [hg] at this
      exact absurd (this.trans (if_pos rfl)) nofun
    · exact Fin.elim0 j
  cancel g g' _ _ _ _ _ := funext fun i ↦ by
    rcases g i with _ | j
    · rcases g' i with _ | j'
      · rfl
      · exact Fin.elim0 j'
    · exact Fin.elim0 j

variable {X : SSet.{u}}

/-- The Segal condition at a pointed finite set. -/
theorem exists_isAssociatedFunctor_rho {p : X ⟶ NFin.{u}} (hp : IsSymmetricMonoidal p)
    (b : FinPtd.{u}) :
    ∃ G : Fin b.card → ((fibre (S := nerve FinPtd.{u}) p (nerveEquiv.symm b) : SSet.{u}) ⟶
        fibre (S := nerve FinPtd.{u}) p (nerveEquiv.symm (FinPtd.of 1))),
      (∀ i, IsAssociatedFunctor (S := nerve FinPtd.{u}) p (nerve.edgeMk (rho b.card i)) (G i)) ∧
        IsEquivalence (Pi.lift G) :=
  hp.segal b.card

end FinPtd

namespace Cuts

/-- The elementary intervals are the cells. -/
theorem isCellFamily_cell (b : (DeltaN.{u} 1)ᵒᵖ) :
    IsCellFamily cellular (obj 1) (obj 0) b (cell b) where
  mem i := inertMaps_le_cellular _ (inertMaps_cell b i)
  injective i j e := by
    have h := congrArg (fun f ↦ app f 0) e
    simp only [app_homMk (Nat.zero_le _)] at h
    exact Fin.ext (by simpa using h)
  cell_or_null f hf := by
    have h₁ : app f 1 ≤ len b := app_le f 1
    have hc : app f 1 ≤ app f 0 + 1 := cellular_iff.1 hf 0
    rcases lt_or_eq_of_le (app_monotone f zero_le_one) with h | h
    · refine Or.inl ⟨⟨app f 0, by omega⟩, hom_ext fun i hi ↦ ?_⟩
      rw [app_homMk hi]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (show i ≤ 1 from hi) with rfl | rfl
      · rfl
      · change app f 1 = app f 0 + 1
        omega
    · refine Or.inr ⟨homMk (fun _ ↦ app f 0) monotone_const (app_le f 0),
        homMk (fun _ ↦ 0) monotone_const (Nat.zero_le _),
        cellular_iff.2 fun i ↦ ?_,
        cellular_iff.2 fun i ↦ (app_le _ (i + 1)).trans (Nat.zero_le _), hom_ext fun i hi ↦ ?_⟩
      · exact Nat.le_succ _
      · refine (app_comp _ _ i).trans (((congrArg (app _) (app_homMk hi)).trans
          (app_homMk (Nat.zero_le _))).trans ?_)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (show i ≤ 1 from hi) with rfl | rfl
        · rfl
        · exact h
  not_null i g h _ _ e := by
    have h₀ := congrArg (fun f ↦ app f 0) e
    have h₁ := congrArg (fun f ↦ app f 1) e
    simp only [app_comp, Nat.le_zero.1 (app_le h 0), Nat.le_zero.1 (app_le h 1)] at h₀ h₁
    rw [app_homMk (Nat.zero_le _)] at h₀
    rw [app_homMk (show (1 : ℕ) ≤ len (obj.{u} 1) from le_rfl)] at h₁
    omega
  cancel g g' h _ _ _ e := hom_ext fun i hi ↦ by
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    have := congrArg (fun f ↦ app f 0) e
    simp only [app_comp, Nat.le_zero.1 (app_le h 0)] at this
    exact this

variable {X : SSet.{u}}

/-- The Segal condition at an object of the opposite of the simplex category. -/
theorem exists_isAssociatedFunctor_cell {p : X ⟶ NDelta.{u} 1} (hp : IsDeltaMonoidal 1 p)
    (b : (DeltaN.{u} 1)ᵒᵖ) :
    ∃ G : Fin (len b) →
        ((fibre (S := nerve (DeltaN.{u} 1)ᵒᵖ) p (nerveEquiv.symm b) : SSet.{u}) ⟶
          fibre (S := nerve (DeltaN.{u} 1)ᵒᵖ) p (nerveEquiv.symm (obj 1))),
      (∀ i, IsAssociatedFunctor (S := nerve (DeltaN.{u} 1)ᵒᵖ) p (nerve.edgeMk (cell b i)) (G i)) ∧
        IsEquivalence (Pi.lift G) := by
  obtain ⟨F, hF, hE⟩ := hp.segal b.unop.shape
  let σ : Fin (len b) → DeltaN.Cell b.unop.shape := fun i ↦ Fin.cases i fun k ↦ k.elim0
  have hσ : ∀ c : DeltaN.Cell b.unop.shape, σ (c 0) = c := fun c ↦
    funext (Fin.cases rfl fun k ↦ k.elim0)
  refine ⟨fun i ↦ F (σ i), fun i ↦ cellHom_op b.unop.shape (σ i) ▸ hF (σ i), ?_⟩
  obtain ⟨hX, hP, -⟩ := id hE
  let e : (∏ᶜ fun _ : DeltaN.Cell b.unop.shape ↦
      (fibre p (NDelta.corolla 1) : SSet.{u})) ≅
      ∏ᶜ fun _ : Fin (len b) ↦ (fibre p (NDelta.corolla 1) : SSet.{u}) :=
    { hom := Pi.lift fun i ↦ Pi.π _ (σ i)
      inv := Pi.lift fun c ↦ Pi.π _ (c 0)
      hom_inv_id := Pi.hom_ext _ _ fun c ↦ by
        rw [Category.assoc, Pi.lift_π, Pi.lift_π, Category.id_comp, hσ c]
      inv_hom_id := Pi.hom_ext _ _ fun i ↦ by
        rw [Category.assoc, Pi.lift_π, Pi.lift_π, Category.id_comp]
        rfl }
  have hQ := quasicategory_of_iso e
  have he : Pi.lift F ≫ e.hom = Pi.lift fun i ↦ F (σ i) := Pi.hom_ext _ _ fun i ↦ by
    rw [Category.assoc, Pi.lift_π, Pi.lift_π, Pi.lift_π]
  exact (congrArg IsEquivalence he).mp
    (hE.comp (@isEquivalence_of_isIso_map _ _ e.hom e.isIso_hom hP hQ))

end Cuts

end InfinityCat
