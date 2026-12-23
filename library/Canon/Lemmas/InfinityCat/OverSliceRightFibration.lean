import Canon.InfinityCat.Cofinal
import Canon.Lemmas.InfinityCat.CommaFinal
import Canon.Lemmas.InfinityCat.LocalObjects.HomotopyLifting
import Canon.Lemmas.InfinityCat.RightFibrationSpheres

/-!
# Homotopy lifting from the end `1` and right fibrations

A right horn is a retract of a rim of the cylinder on the simplex, so a map that lifts homotopies
from the end `1` is a right fibration (Lurie, *Higher topos theory*, Proposition 2.1.2.6).  In
particular the fat slices over objects and their base changes, such as the comma categories
`F / d`, are right fibrations.

## Main results

* `InfinityCat.LiftsHomotopiesFromOne.isRightFibration`: the criterion.
* `InfinityCat.overObjects.liftsHomotopiesFromOne_base`: the projection of `F / d`.
* `InfinityCat.overObjects.quasicategory`: `F / d` is a quasicategory if source and target are.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The retraction of `Δ[n + 1] ⊗ Δ[1]` onto `Δ[n + 1]` that is the identity at the end `0` and
sends the vertex `i` at the end `1` to `i + 1`. -/
def rightHornRetraction {n : ℕ} (i : Fin (n + 1)) :
    (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n + 1] where
  app d := ↾fun x => stdSimplex.objMk
    { toFun := fun j => if stdSimplex.asOrderHom x.2 j = 1 ∧
          stdSimplex.asOrderHom x.1 j = i.castSucc
        then i.succ else stdSimplex.asOrderHom x.1 j
      monotone' := fun a b hab => by
        have h₁ := Fin.le_def.1 ((stdSimplex.asOrderHom x.1).monotone hab)
        have h₂ := (stdSimplex.asOrderHom x.2).monotone hab
        simp only [Fin.le_def]
        split_ifs with ha hb hb
        · exact le_rfl
        · have hb₂ : stdSimplex.asOrderHom x.2 b = 1 :=
            le_antisymm (Fin.le_last _) (ha.1 ▸ h₂)
          have hne : stdSimplex.asOrderHom x.1 b ≠ i.castSucc := fun e => hb ⟨hb₂, e⟩
          rw [ha.2, Fin.val_castSucc] at h₁
          have hne' : (stdSimplex.asOrderHom x.1 b : ℕ) ≠ i := fun e => hne (Fin.ext e)
          simp only [Fin.val_succ]
          omega
        · rw [hb.2, Fin.val_castSucc] at h₁
          simp only [Fin.val_succ]
          omega
        · exact h₁ }
  naturality _ _ _ := rfl

variable {R C : SSet.{u}} {π : R ⟶ C}

/-- A map that lifts homotopies from the end `1` is a right fibration. -/
theorem LiftsHomotopiesFromOne.isRightFibration (hπ : LiftsHomotopiesFromOne π) :
    IsRightFibration π := by
  intro n k hk σ₀ τ hτ
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hk)
  let r := rightHornRetraction.{u} i
  let A : (Δ[n + 1] : SSet.{u}).Subcomplex := Λ[n + 1, i.succ]
  have hA : Subcomplex.range (A.ι ▷ Δ[1] ≫ r) ≤ A := by
    rintro d _ ⟨⟨⟨z, hz⟩, t⟩, rfl⟩
    rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem] at hz ⊢
    obtain ⟨j, hj⟩ := hz
    refine ⟨j, ?_⟩
    simp only [Set.mem_union, Set.mem_singleton_iff, not_or, Set.mem_range, not_exists] at hj ⊢
    refine ⟨fun a => ?_, hj.2⟩
    change (if _ ∧ _ then _ else _) ≠ j
    split_ifs
    exacts [fun e => hj.2 e.symm, hj.1 a]
  have hw : Subcomplex.range (ι₁ ≫ r) ≤ A := by
    rintro d _ ⟨z, rfl⟩
    rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
    refine ⟨i.castSucc, ?_⟩
    simp only [Set.mem_union, Set.mem_singleton_iff, not_or, Set.mem_range, not_exists]
    refine ⟨fun a => ?_, Fin.castSucc_lt_succ.ne⟩
    change (if (1 : Fin 2) = 1 ∧ stdSimplex.asOrderHom z a = i.castSucc then i.succ
      else stdSimplex.asOrderHom z a) ≠ i.castSucc
    split_ifs with hc
    exacts [Fin.castSucc_lt_succ.ne', fun e => hc ⟨rfl, e⟩]
  obtain ⟨L, hLA, -, hL⟩ := hπ A (r ≫ τ) (Subcomplex.lift _ hA ≫ σ₀) (Subcomplex.lift _ hw ≫ σ₀)
    (by rw [Category.assoc, hτ, Subcomplex.lift_ι_assoc, Category.assoc])
    (by rw [Category.assoc, hτ, Subcomplex.lift_ι_assoc, Category.assoc])
    (by
      rw [← Category.assoc, ← Category.assoc]
      congr 1)
  refine ⟨ι₀ ≫ L, ?_, ?_⟩
  · rw [← ι₀_comp_assoc, hLA, ← Category.assoc]
    refine (congrArg (· ≫ σ₀) ?_).trans (Category.id_comp σ₀)
    ext d ⟨z, hz⟩
    refine Subtype.ext (stdSimplex.ext _ _ fun a => ?_)
    change (if (0 : Fin 2) = 1 ∧ stdSimplex.asOrderHom z a = i.castSucc then i.succ
      else stdSimplex.asOrderHom z a) = stdSimplex.asOrderHom z a
    exact if_neg fun hc => absurd hc.1 (by decide)
  · rw [Category.assoc, hL, ← Category.assoc]
    refine (congrArg (· ≫ τ) ?_).trans (Category.id_comp τ)
    ext d z
    refine stdSimplex.ext _ _ fun a => ?_
    change (if (0 : Fin 2) = 1 ∧ stdSimplex.asOrderHom z a = i.castSucc then i.succ
      else stdSimplex.asOrderHom z a) = stdSimplex.asOrderHom z a
    exact if_neg fun hc => absurd hc.1 (by decide)

/-- A map that lifts homotopies from the end `1` to a quasicategory has a quasicategory as its
source. -/
theorem LiftsHomotopiesFromOne.quasicategory [Quasicategory C] (hπ : LiftsHomotopiesFromOne π) :
    Quasicategory R := by
  have := hπ.isRightFibration.innerFibration
  have := (quasicategory_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from C)
    stdSimplex.isTerminalObj₀).1 inferInstance
  exact (quasicategory_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from R)
    stdSimplex.isTerminalObj₀).2
    (by
      rw [← stdSimplex.isTerminalObj₀.hom_ext (π ≫ stdSimplex.isTerminalObj₀.from C)
        (stdSimplex.isTerminalObj₀.from R)]
      exact ⟨innerFibrations.comp_mem _ _ (mem_innerFibrations _) (mem_innerFibrations _)⟩)

namespace overObjects

variable {D : SSet.{u}} [Quasicategory D]

/-- The projection of `F / d` to the source lifts homotopies from the end `1`. -/
theorem liftsHomotopiesFromOne_base (F : C ⟶ D) (d : D _⦋0⦌) :
    LiftsHomotopiesFromOne (base F d) :=
  (LiftsHomotopiesFromOne.altSliceOver_forget d).of_isPullback
    (IsPullback.of_hasPullback F (altSliceOver.forget (SSet.yonedaEquiv.symm d))).flip

/-- The comma category `F / d` of quasicategories is a quasicategory. -/
instance quasicategory [Quasicategory C] (F : C ⟶ D) (d : D _⦋0⦌) :
    Quasicategory (InfinityCat.overObjects F d) :=
  (liftsHomotopiesFromOne_base F d).quasicategory

end overObjects

end InfinityCat
