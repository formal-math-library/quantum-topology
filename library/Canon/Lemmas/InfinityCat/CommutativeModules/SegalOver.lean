import Canon.Lemmas.InfinityCat.CommutativeModules.SegalFunctors
import Canon.Lemmas.InfinityCat.CommutativeModules.SparseFamily
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# Modules over one commutative algebra form a symmetric monoidal infinity-category

The functors of the fibres of modules over `A` along the projections `ρ^i` restrict a family on
the semi-inert maps out of `{*, 1, …, n}` to the sparse ones, and such restrictions lift against
boundaries, families being right Kan extended from there.  So together they are a trivial
fibration, which is the Segal condition (Lurie, *Higher algebra*, Proposition 3.3.3.18).

## Main results

* `InfinityCat.commutativeModulesOver.isEquivalence_pi_lift`
* `InfinityCat.commutativeModulesOver.isSymmetricMonoidal_proj`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.KanExtension

namespace InfinityCat.commutativeModulesOver

open SemiInertFrom commutativeModules

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} [IsSymmetricMonoidal q]
  {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌} {n : ℕ}
  {F : Fin n → (fibreAt q A n ⟶ fibreAt q A 1)}
  (hF : ∀ i h, SemiInertFrom.familyOf (F i ≫ fibreIncl q A 1) h =
    nerveMap (precompRho i) ▷ _ ≫
      SemiInertFrom.familyOf (fibreIncl q A n) (fibreIncl_toFinPointed q A n))

omit [IsSymmetricMonoidal q] in
/-- A map into a fibre lies over its pointed set. -/
theorem comp_fibreIncl_toFinPointed {K : SSet.{u}} {m : ℕ} (g : K ⟶ fibreAt q A m) :
    (g ≫ fibreIncl q A m) ≫ toFinPointed q = SSet.const (NFin.pt.{u} m) := by
  rw [Category.assoc, fibreIncl_toFinPointed, comp_const]

omit [IsSymmetricMonoidal q] in
/-- A map into a fibre lies over the algebra. -/
theorem comp_fibreIncl_toAlgebras {K : SSet.{u}} {m : ℕ} (g : K ⟶ fibreAt q A m) :
    (g ≫ fibreIncl q A m) ≫ toAlgebras q = SSet.const A := by
  rw [Category.assoc, fibreIncl_toAlgebras, comp_const]

include hF

omit [IsSymmetricMonoidal q] in
/-- The family of the image under one of the functors. -/
theorem familyOf_comp_functor {K : SSet.{u}} (g : K ⟶ fibreAt q A n) (i : Fin n)
    (h : (g ≫ F i ≫ fibreIncl q A 1) ≫ toFinPointed q = SSet.const (NFin.pt.{u} 1)) :
    SemiInertFrom.familyOf (g ≫ F i ≫ fibreIncl q A 1) h =
      nerveMap (precompRho i) ▷ K ≫ SemiInertFrom.familyOf (g ≫ fibreIncl q A n)
        (by rw [Category.assoc, fibreIncl_toFinPointed, comp_const]) := by
  rw [familyOf_precomp g (F i ≫ fibreIncl q A 1) (by
      rw [Category.assoc, fibreIncl_toFinPointed, comp_const]),
    familyOf_precomp g _ (fibreIncl_toFinPointed q A n), hF, ← Category.assoc, whisker_exchange,
    Category.assoc]

/-- **Restriction to the sparse maps lifts against boundaries.** -/
theorem hasLiftingProperty_pi_lift (k : ℕ) :
    HasLiftingProperty (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι (Pi.lift F) := by
  refine ⟨fun {u₀ v₀} sq ↦ ?_⟩
  let w : Fin n → ((Δ[k] : SSet.{u}) ⟶ commutativeModules q) := fun i ↦
    (v₀ ≫ Pi.π _ i) ≫ fibreIncl q A 1
  have hw : ∀ i, w i ≫ toFinPointed q = SSet.const (NFin.pt.{u} 1) :=
    fun i ↦ comp_fibreIncl_toFinPointed _
  have hwA : ∀ i, w i ≫ toAlgebras q = SSet.const A := fun i ↦ comp_fibreIncl_toAlgebras _
  have hu : (u₀ ≫ fibreIncl q A n) ≫ toFinPointed q = SSet.const (NFin.pt.{u} n) :=
    comp_fibreIncl_toFinPointed _
  have huA : (u₀ ≫ fibreIncl q A n) ≫ toAlgebras q = SSet.const A := comp_fibreIncl_toAlgebras _
  have hsq : ∀ i, (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ w i =
      u₀ ≫ F i ≫ fibreIncl q A 1 := fun i ↦ by
    calc _ = ((∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ v₀) ≫ Pi.π _ i ≫ fibreIncl q A 1 := by
          simp only [w, Category.assoc]
      _ = (u₀ ≫ Pi.lift F) ≫ Pi.π _ i ≫ fibreIncl q A 1 :=
          congrArg (· ≫ Pi.π _ i ≫ fibreIncl q A 1) sq.w.symm
      _ = _ := by rw [Category.assoc, Pi.lift_π_assoc]
  -- the given family on the sparse maps
  obtain ⟨B, hBq, hBnull, hBφ, hBinert⟩ := exists_sparseFamily A
    (fun i ↦ SemiInertFrom.familyOf (w i) (hw i)) (fun i ↦ SemiInertFrom.familyOf_comp _ _)
    (fun i d z x hz ↦ familyOf_null A _ _ (hwA i) z x hz)
    (fun i t ↦ (isModuleFamily_familyOf A _ _ (hwA i) t).1)
  let P := SemiInertFrom.familyOf (u₀ ≫ fibreIncl q A n) hu
  have hcompat : (chainsIn (Sparse n)).ι ▷ _ ≫ P =
      (chainsIn (Sparse n) : SSet.{u}) ◁ (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ B := by
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    obtain ⟨⟨z, hz⟩, s⟩ := x
    change P.app d (z, s) = B.app d (⟨z, hz⟩, s.1)
    by_cases hn : z ∈ (null n).obj d
    · rw [hBnull d ⟨z, hz⟩ s.1 hn]
      exact familyOf_null A _ _ huA z s hn
    · obtain ⟨i, z₁, rfl⟩ := exists_precomp_rho_eq ⟨z, hz⟩ hn
      rw [hBφ i d z₁ s.1 hz]
      have h₁ : (u₀ ≫ F i ≫ fibreIncl q A 1) ≫ toFinPointed q = SSet.const (NFin.pt.{u} 1) :=
        (congrArg (· ≫ toFinPointed q) (Category.assoc u₀ (F i) _).symm).trans
          (comp_fibreIncl_toFinPointed _)
      have e : nerve (SemiInertFrom.{u} 1) ◁ (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫
          SemiInertFrom.familyOf (w i) (hw i) = nerveMap (precompRho i) ▷ _ ≫ P := by
        rw [← familyOf_precomp, ← familyOf_comp_functor hF u₀ i h₁]
        simp only [hsq]
      exact (congrArg (fun ψ : nerve (SemiInertFrom.{u} 1) ⊗
        (∂Δ[k] : SSet.{u}) ⟶ C ↦ ψ.app d (z₁, s)) e).symm
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  obtain ⟨G, hGB, hGq, hGgood, hGP⟩ := exists_family_extension_of_mono
    (Good := {G | SemiInertOver.IsInertPreserving _ q G}) {g | IsSparseInert q g}
    (fun G hG _ b _ ↦ isColimitOver_outsideCone hG b)
    (fun g hg hgi ↦ by
      obtain ⟨G, hG, hGi⟩ := exists_isInertPreserving g hg hgi
      exact ⟨G, hG, hGi.1, hGi⟩)
    (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι B hBq hBinert P hcompat
      (SemiInertFrom.familyOf_comp _ _)
    fun t ↦ (isModuleFamily_familyOf A _ _ huA t).1
  have hGnull : ∀ d z x, z ∈ (null n).obj d →
      G.app d (z, x) = (algebraSection q A).app d ((SemiInertOver.target _).app d z) :=
    fun d z x hz ↦ by
      have hz' : z ∈ (chainsIn (Sparse n)).obj d := fun l j j' hj _ ↦ absurd (hz l j) hj
      exact (congrArg (fun ψ : (chainsIn (Sparse n) : SSet.{u}) ⊗ Δ[k] ⟶ C ↦
        ψ.app d (⟨z, hz'⟩, x)) hGB).trans (hBnull d ⟨z, hz'⟩ x hz)
  obtain ⟨φ, hφ, hφA, hφG⟩ := exists_of_family A G hGq hGnull hGgood
  obtain ⟨ψ, hψ⟩ := exists_fibreLift (A := A) φ hφ hφA
  refine ⟨⟨⟨ψ, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (fibreIncl q A n), Category.assoc, hψ]
    have h₀ : ((∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ φ) ≫ toFinPointed q =
        SSet.const (NFin.pt.{u} n) := by
      rw [Category.assoc, hφ, comp_const]
    refine hom_ext_family h₀ hu (by rw [huA, Category.assoc, hφA, comp_const]) ?_
    rw [familyOf_precomp _ φ hφ, hφG, hGP]
  · refine Pi.hom_ext _ _ fun i ↦ ?_
    rw [Category.assoc, Pi.lift_π, ← cancel_mono (fibreIncl q A 1), Category.assoc]
    change _ = w i
    have h₁ : (ψ ≫ F i ≫ fibreIncl q A 1) ≫ toFinPointed q = SSet.const (NFin.pt.{u} 1) :=
      (congrArg (· ≫ toFinPointed q) (Category.assoc ψ (F i) _).symm).trans
        (comp_fibreIncl_toFinPointed _)
    refine hom_ext_family h₁ (hw i) (((congrArg (· ≫ toAlgebras q)
      (Category.assoc ψ (F i) _).symm).trans (comp_fibreIncl_toAlgebras _)).trans (hwA i).symm) ?_
    rw [familyOf_comp_functor hF ψ i h₁]
    simp only [hψ, hφG]
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    obtain ⟨z₁, s⟩ := x
    have hz : (nerveMap (precompRho i)).app d z₁ ∈ (chainsIn (Sparse n)).obj d :=
      fun l ↦ isSparse_precompRho i _
    exact (congrArg (fun ψ : (chainsIn (Sparse n) : SSet.{u}) ⊗ Δ[k] ⟶ C ↦
      ψ.app d (⟨_, hz⟩, s)) hGB).trans (hBφ i d z₁ s hz)

omit hF

variable (q A) in
/-- **The fibres of modules over `A` satisfy the Segal condition.** -/
theorem isSymmetricMonoidal_proj (hp : IsCoCartesianFibration (commutativeModules.proj q)) :
    IsSymmetricMonoidal (commutativeModulesOver.proj q A) where
  isCoCartesianFibration := isCoCartesianFibration_proj q A hp
  segal n := by
    have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
    have := (isCoCartesianFibration_proj q A hp).1
    have : ∀ m, Quasicategory (fibreAt q A m : SSet.{u}) := fun m ↦ quasicategory_fibre _ _
    choose F hassoc hF using fun i ↦
      exists_isAssociatedFunctor_of_isInert (q := q) (A := A) (isInert_rho_point.{u} (n := n) i)
    exact ⟨F, hassoc, isEquivalence_of_trivialFibration _ (hasLiftingProperty_pi_lift hF)⟩

end InfinityCat.commutativeModulesOver
