import Canon.InfinityCat.LinearAdjunction
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.LinearPrecomposition

/-!
# Linear adjunctions on full parts

An adjunction of linear functors whose functors carry two full parts of the tensored
infinity-categories, closed under the ends of coCartesian edges, into each other restricts to an
adjunction of linear functors between these parts.

## Main results

* `FurtherTheorems.IntegralTransforms.exists_restricted_linearAdjunction`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace FurtherTheorems.IntegralTransforms

variable {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {M N : SSet.QCat.{u}} {r : M.obj ⟶ A}
  {s : N.obj ⟶ A} {P : Set (M.obj _⦋0⦌)} {Q : Set (N.obj _⦋0⦌)}

/-- The full part of a quasicategory on a set of objects, as a quasicategory. -/
abbrev fullPart (M : SSet.QCat.{u}) (P : Set (M.obj _⦋0⦌)) : SSet.QCat.{u} :=
  ⟨(InfinityCat.fullSubcomplex M.obj P : SSet.{u}),
    have := M.property
    quasicategory_fullSubcomplex P⟩

/-- A linear functor that carries one full part into another restricts to a linear functor. -/
theorem exists_restricted_linearFunctor (hr : IsCoCartesianFibration (r ≫ p))
    (hP : IsPushforwardClosed (r ≫ p) P) {F : M.obj ⟶ N.obj} (hF : IsLinearFunctor p r s F)
    (hPQ : ∀ x ∈ P, F.app _ x ∈ Q) :
    ∃ F' : (InfinityCat.fullSubcomplex M.obj P : SSet.{u}) ⟶
        (InfinityCat.fullSubcomplex N.obj Q : SSet.{u}),
      F' ≫ (InfinityCat.fullSubcomplex N.obj Q).ι = (InfinityCat.fullSubcomplex M.obj P).ι ≫ F ∧
        IsLinearFunctor p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r)
          ((InfinityCat.fullSubcomplex N.obj Q).ι ≫ s) F' := by
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  refine ⟨Subcomplex.lift _ (range_le_fullSubcomplex _ fun x =>
    hPQ _ ((vertex_mem_fullSubcomplex_iff _).1 x.2)), Subcomplex.lift_ι _ _, ?_, fun e he => ?_⟩
  · rw [← Category.assoc, Subcomplex.lift_ι, Category.assoc, hF.1]
  · rw [Category.assoc]
    refine isCoCartesianEdge_fullSubcomplex_ι_comp _ Q _ (hF.2 _ ?_)
    rw [Category.assoc] at he
    exact isCoCartesianEdge_of_fullSubfamily hr hP he

/-- A transformation whose ends carry one set of objects into another does so throughout. -/
theorem mem_of_ends {X Y : SSet.{u}} {P : Set (X _⦋0⦌)} {Q : Set (Y _⦋0⦌)} {H : X ⊗ Δ[1] ⟶ Y}
    {f g : X ⟶ Y} (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g) (hf : ∀ x ∈ P, f.app _ x ∈ Q)
    (hg : ∀ x ∈ P, g.app _ x ∈ Q) (x : X _⦋0⦌) (hx : x ∈ P) (t : (Δ[1] : SSet.{u}) _⦋0⦌) :
    H.app _ (x, t) ∈ Q := by
  subst h₀ h₁
  obtain ⟨b, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  match b with
  | 0 => exact hf x hx
  | 1 => exact hg x hx

/-- A family over a triangle whose first and last edges stay in a set of objects does so
throughout. -/
theorem mem_of_edges {X Y : SSet.{u}} {P : Set (X _⦋0⦌)} {Q : Set (Y _⦋0⦌)} {σ : X ⊗ Δ[2] ⟶ Y}
    (h₂ : ∀ x ∈ P, ∀ t, ((X ◁ stdSimplex.δ 2) ≫ σ).app _ (x, t) ∈ Q)
    (h₀ : ∀ x ∈ P, ∀ t, ((X ◁ stdSimplex.δ 0) ≫ σ).app _ (x, t) ∈ Q) (x : X _⦋0⦌) (hx : x ∈ P)
    (t : (Δ[2] : SSet.{u}) _⦋0⦌) : σ.app _ (x, t) ∈ Q := by
  obtain ⟨b, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  match b with
  | 0 =>
    exact Set.mem_of_eq_of_mem (congrArg (fun t => σ.app _ (x, t))
      (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl))
      (h₂ x hx (stdSimplex.obj₀Equiv.symm 0))
  | 1 =>
    exact Set.mem_of_eq_of_mem (congrArg (fun t => σ.app _ (x, t))
      (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl))
      (h₂ x hx (stdSimplex.obj₀Equiv.symm 1))
  | 2 =>
    exact Set.mem_of_eq_of_mem (congrArg (fun t => σ.app _ (x, t))
      (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl))
      (h₀ x hx (stdSimplex.obj₀Equiv.symm 1))

/-- A family of maps that carries one full part into another restricts to them. -/
theorem exists_restricted_family {X Y K : SSet.{u}} {P : Set (X _⦋0⦌)} {Q : Set (Y _⦋0⦌)}
    {σ : X ⊗ K ⟶ Y} (h : ∀ x ∈ P, ∀ t, σ.app _ (x, t) ∈ Q) :
    ∃ σ' : (InfinityCat.fullSubcomplex X P : SSet.{u}) ⊗ K ⟶
        (InfinityCat.fullSubcomplex Y Q : SSet.{u}),
      σ' ≫ (InfinityCat.fullSubcomplex Y Q).ι = (InfinityCat.fullSubcomplex X P).ι ▷ K ≫ σ :=
  ⟨Subcomplex.lift _ (range_le_fullSubcomplex _ fun x =>
    h _ ((vertex_mem_fullSubcomplex_iff _).1 x.1.2) x.2), Subcomplex.lift_ι _ _⟩

variable {F : M ⟶ N} {G : N ⟶ M} {adj : InfinityCat.Adjunction F G}

/-- **A linear adjunction restricts to full parts that its functors carry into each other.** -/
theorem exists_restricted_linearAdjunction (hr : IsCoCartesianFibration (r ≫ p))
    (hs : IsCoCartesianFibration (s ≫ p)) (hP : IsPushforwardClosed (r ≫ p) P)
    (hQ : IsPushforwardClosed (s ≫ p) Q) (hadj : IsLinearAdjunction p r s adj)
    (hF : ∀ x ∈ P, F.hom.app _ x ∈ Q) (hG : ∀ y ∈ Q, G.hom.app _ y ∈ P) :
    ∃ (F' : fullPart M P ⟶ fullPart N Q) (G' : fullPart N Q ⟶ fullPart M P)
      (adj' : InfinityCat.Adjunction F' G'),
      F'.hom ≫ (InfinityCat.fullSubcomplex N.obj Q).ι =
          (InfinityCat.fullSubcomplex M.obj P).ι ≫ F.hom ∧
        G'.hom ≫ (InfinityCat.fullSubcomplex M.obj P).ι =
          (InfinityCat.fullSubcomplex N.obj Q).ι ≫ G.hom ∧
        adj'.unit ≫ (InfinityCat.fullSubcomplex M.obj P).ι =
          (InfinityCat.fullSubcomplex M.obj P).ι ▷ Δ[1] ≫ adj.unit ∧
        adj'.counit ≫ (InfinityCat.fullSubcomplex N.obj Q).ι =
          (InfinityCat.fullSubcomplex N.obj Q).ι ▷ Δ[1] ≫ adj.counit ∧
        IsLinearAdjunction p ((InfinityCat.fullSubcomplex M.obj P).ι ≫ r)
          ((InfinityCat.fullSubcomplex N.obj Q).ι ≫ s) adj' := by
  obtain ⟨hFl, hGl, hη, hε, ⟨σ, hσr, hσ₂, hσ₀, hσ₁⟩, τ, hτr, hτ₂, hτ₀, hτ₁⟩ := hadj
  obtain ⟨F', hF', hFl'⟩ := exists_restricted_linearFunctor hr hP hFl hF
  obtain ⟨G', hG', hGl'⟩ := exists_restricted_linearFunctor hs hQ hGl hG
  have hu : ∀ x ∈ P, ∀ t, adj.unit.app _ (x, t) ∈ P :=
    mem_of_ends adj.ι₀_unit adj.ι₁_unit (fun x hx => hx) fun x hx => hG _ (hF x hx)
  have hc : ∀ y ∈ Q, ∀ t, adj.counit.app _ (y, t) ∈ Q :=
    mem_of_ends adj.ι₀_counit adj.ι₁_counit (fun y hy => hF _ (hG y hy)) fun y hy => hy
  obtain ⟨η, hη'⟩ := exists_restricted_family hu
  obtain ⟨ε, hε'⟩ := exists_restricted_family hc
  obtain ⟨σ', hσ'⟩ := exists_restricted_family (mem_of_edges (P := P) (Q := Q) (σ := σ)
    (fun x hx t => hσ₂ ▸ hF _ (hu x hx t)) fun x hx t => hσ₀ ▸ hc _ (hF x hx) t)
  obtain ⟨τ', hτ'⟩ := exists_restricted_family (mem_of_edges (P := Q) (Q := P) (σ := τ)
    (fun x hx t => hτ₂ ▸ hu _ (hG x hx) t) fun x hx t => hτ₀ ▸ hG _ (hc x hx t))
  let i := (InfinityCat.fullSubcomplex M.obj P).ι
  let j := (InfinityCat.fullSubcomplex N.obj Q).ι
  have l₂ : ((InfinityCat.fullSubcomplex M.obj P : SSet.{u}) ◁ stdSimplex.δ 2) ≫ σ' =
      η ≫ F' := by
    rw [← cancel_mono j, Category.assoc, Category.assoc, hσ', hF', reassoc_of% hη',
      ← hσ₂, whisker_exchange_assoc]
  have l₀ : ((InfinityCat.fullSubcomplex M.obj P : SSet.{u}) ◁ stdSimplex.δ 0) ≫ σ' =
      (F' ▷ Δ[1]) ≫ ε := by
    rw [← cancel_mono j, Category.assoc, Category.assoc, hσ', hε', ← comp_whiskerRight_assoc, hF',
      comp_whiskerRight_assoc, ← hσ₀, whisker_exchange_assoc]
  have l₁ : ((InfinityCat.fullSubcomplex M.obj P : SSet.{u}) ◁ stdSimplex.δ 1) ≫ σ' =
      fst _ Δ[1] ≫ F' := by
    rw [← cancel_mono j, Category.assoc, Category.assoc, hσ', hF', whisker_exchange_assoc, hσ₁,
      whiskerRight_fst_assoc]
  have r₂ : ((InfinityCat.fullSubcomplex N.obj Q : SSet.{u}) ◁ stdSimplex.δ 2) ≫ τ' =
      (G' ▷ Δ[1]) ≫ η := by
    rw [← cancel_mono i, Category.assoc, Category.assoc, hτ', hη', ← comp_whiskerRight_assoc, hG',
      comp_whiskerRight_assoc, ← hτ₂, whisker_exchange_assoc]
  have r₀ : ((InfinityCat.fullSubcomplex N.obj Q : SSet.{u}) ◁ stdSimplex.δ 0) ≫ τ' =
      ε ≫ G' := by
    rw [← cancel_mono i, Category.assoc, Category.assoc, hτ', hG', reassoc_of% hε',
      ← hτ₀, whisker_exchange_assoc]
  have r₁ : ((InfinityCat.fullSubcomplex N.obj Q : SSet.{u}) ◁ stdSimplex.δ 1) ≫ τ' =
      fst _ Δ[1] ≫ G' := by
    rw [← cancel_mono i, Category.assoc, Category.assoc, hτ', hG', whisker_exchange_assoc, hτ₁,
      whiskerRight_fst_assoc]
  refine ⟨ObjectProperty.homMk F', ObjectProperty.homMk G', {
    unit := η
    counit := ε
    ι₀_unit := ?_
    ι₁_unit := ?_
    ι₀_counit := ?_
    ι₁_counit := ?_
    left_triangle := ⟨σ', l₂, l₀, l₁⟩
    right_triangle := ⟨τ', r₂, r₀, r₁⟩ }, hF', hG', hη', hε', hFl', hGl', ?_, ?_,
      ⟨σ', ?_, l₂, l₀, l₁⟩, τ', ?_, r₂, r₀, r₁⟩
  · refine (cancel_mono i).1 ((Category.assoc _ _ _).trans ?_)
    rw [hη', ι₀_comp_assoc, adj.ι₀_unit]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine (cancel_mono i).1 ((Category.assoc _ _ _).trans ?_)
    rw [hη', ι₁_comp_assoc, adj.ι₁_unit]
    exact ((Category.assoc _ _ _).trans ((congrArg (F' ≫ ·) hG').trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G.hom) hF').trans
        (Category.assoc _ _ _))))).symm
  · refine (cancel_mono j).1 ((Category.assoc _ _ _).trans ?_)
    rw [hε', ι₀_comp_assoc, adj.ι₀_counit]
    exact ((Category.assoc _ _ _).trans ((congrArg (G' ≫ ·) hF').trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.hom) hG').trans
        (Category.assoc _ _ _))))).symm
  · refine (cancel_mono j).1 ((Category.assoc _ _ _).trans ?_)
    rw [hε', ι₁_comp_assoc, adj.ι₁_counit]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [reassoc_of% hη', hη, whiskerRight_fst_assoc]
  · rw [reassoc_of% hε', hε, whiskerRight_fst_assoc]
  · rw [reassoc_of% hσ', hσr, whiskerRight_fst_assoc]
  · rw [reassoc_of% hτ', hτr, whiskerRight_fst_assoc]

end FurtherTheorems.IntegralTransforms
