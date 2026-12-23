import Canon.InfinityCat.CommutativeModule
import Canon.InfinityCat.DeltaMonoidal
import Canon.InfinityCat.LeftModuleObject
import Canon.Lemmas.InfinityCat.SelfTensored
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# The fibres of the action of a monoidal infinity-category on itself

An object of `LC^⊗` over `[n]` is determined up to a contractible choice by its family over
`[n + 1]`, the family with the marked entry last: the map of fibres given by the marked source is
a trivial fibration, hence an equivalence.  With the Segal equivalence this makes the fibre over
`[n]` the product of `n + 1` copies of the underlying infinity-category.

## Main results

* `FoundationalLemmas.SelfTensoredFibres.hasLiftingProperty_sourceFibre`
* `FoundationalLemmas.SelfTensoredFibres.isEquivalence_sourceFibre`
* `FoundationalLemmas.SelfTensoredFibres.exists_isEquivalence_members`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat

namespace FoundationalLemmas.SelfTensoredFibres

variable {C : SSet.{u}} (p : C ⟶ NDelta.{u} 1)

/-- The map from the fibre of `LC^⊗` over a vertex to the fibre of `C^⊗` over the vertex with
the marked vertex added, given by the marked source. -/
noncomputable abbrev sourceFibre (s : (NDelta.{u} 1) _⦋0⦌) :
    (fibre (selfTensored.toBase p) s : SSet.{u}) ⟶
      fibre p ((NDelta.addMarked.{u}).app _ s) :=
  fibreMapOver NDelta.addMarked (selfTensored.source p) selfTensored.source_comp s

/-- Adding the marked vertex to `[n]` gives `[n + 1]`. -/
theorem addMarked_pt (n : ℕ) :
    (NDelta.addMarked.{u}).app _ (NDelta.pt fun _ => ⦋n⦌) = NDelta.pt fun _ => ⦋n + 1⦌ :=
  ComposableArrows.ext₀ rfl

variable {p}

/-- The marked source gives trivial fibrations of the fibres. -/
theorem hasLiftingProperty_sourceFibre (hp : IsCoCartesianFibration p) (s : (NDelta.{u} 1) _⦋0⦌)
    (m : ℕ) : HasLiftingProperty (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι (sourceFibre p s) where
  sq_hasLift {t b} sq := by
    have hw : t ≫ (fibre (selfTensored.toBase p) s).ι ≫ selfTensored.source p =
        ∂Δ[m].ι ≫ b ≫ (fibre p _).ι := congrArg (· ≫ (fibre p _).ι) sq.w
    obtain ⟨σ, h₁, h₂, h₃⟩ := selfTensored.exists_extension hp ∂Δ[m].ι
      (t ≫ (fibre (selfTensored.toBase p) s).ι) (SSet.const s) (b ≫ (fibre p _).ι)
      (by rw [Category.assoc, fibre_ι_comp, comp_const, comp_const])
      (by rw [Category.assoc, fibre_ι_comp, comp_const, const_comp])
      (by rw [Category.assoc]; exact hw.symm)
    refine ⟨⟨⟨Subcomplex.lift σ (range_le_fibre _ _ σ h₂), ?_, ?_⟩⟩⟩
    · apply (cancel_mono (fibre (selfTensored.toBase p) s).ι).1
      exact h₁
    · apply (cancel_mono (fibre p _).ι).1
      exact h₃

/-- **The fibre of `LC^⊗` over `[n]` is equivalent to the fibre of `C^⊗` over `[n + 1]`**, by the
family with the marked entry. -/
theorem isEquivalence_sourceFibre (hp : IsCoCartesianFibration p) (s : (NDelta.{u} 1) _⦋0⦌) :
    IsEquivalence (sourceFibre p s) := by
  have := hp.1
  have := (selfTensored.isCoCartesianFibration_toBase hp).1
  exact isEquivalence_of_trivialFibration _ (hasLiftingProperty_sourceFibre hp s)

/-- **The fibre of `LC^⊗` over `[n]` is `A^{×n} × A`**, `A` the underlying infinity-category: its
marked source followed by the functors of the `n + 1` cells is an equivalence with the product. -/
theorem exists_isEquivalence_members [hp : IsDeltaMonoidal 1 p] (n : ℕ) :
    ∃ (G : (fibre (selfTensored.toBase p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶
        fibre p (NDelta.pt fun _ => ⦋n + 1⦌))
      (F : DeltaN.Cell (fun _ : Fin 1 => ⦋n + 1⦌) →
        ((fibre p (NDelta.pt fun _ => ⦋n + 1⦌) : SSet.{u}) ⟶ fibre p (NDelta.corolla 1))),
      G ≫ (fibre p _).ι = (fibre (selfTensored.toBase p) _).ι ≫ selfTensored.source p ∧
        (∀ c, IsAssociatedFunctor p (NDelta.cellEdge _ c) (F c)) ∧
          IsEquivalence (G ≫ Pi.lift F) := by
  obtain ⟨F, hF, hF'⟩ := hp.segal fun _ => ⦋n + 1⦌
  have key : ∀ (v : (NDelta.{u} 1) _⦋0⦌) (_ : v = NDelta.pt fun _ => ⦋n + 1⦌)
      (G : (fibre (selfTensored.toBase p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ fibre p v),
      IsEquivalence G →
        G ≫ (fibre p v).ι = (fibre (selfTensored.toBase p) _).ι ≫ selfTensored.source p →
          ∃ G' : (fibre (selfTensored.toBase p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶
              fibre p (NDelta.pt fun _ => ⦋n + 1⦌),
            G' ≫ (fibre p _).ι = (fibre (selfTensored.toBase p) _).ι ≫ selfTensored.source p ∧
              IsEquivalence G' := by
    rintro v rfl G hG hι
    exact ⟨G, hι, hG⟩
  obtain ⟨G, hι, hG⟩ := key _ (addMarked_pt n) (sourceFibre p _)
    (isEquivalence_sourceFibre hp.isCoCartesianFibration _) (Subcomplex.lift_ι _ _)
  exact ⟨G, F, hι, hF, hG.comp hF'⟩

end FoundationalLemmas.SelfTensoredFibres
