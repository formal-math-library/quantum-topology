/-
Cyclic lattices on classes and connected classes are trace invariants.
-/
import Canon.Lemmas.FloerLinks.ClassCyclic.Transfer
import Canon.Lemmas.FloerLinks.ClassCyclic.Classes
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamFamilies

/-!
# Trace invariance

Foams of characteristic zero that carry the colourings segment by segment both ways multiply to a
sign, so they pass generators and classes.

## Main definitions

* `FloerLinks.ClassCyclic.IsRegularWeb`: an integral splitting, cyclic lattices on classes and
  connected classes.

## Main results

* `FloerLinks.ClassCyclic.isTraceInvariant_isRegularWeb`.
-/

open GlFoam GlFoam.FoamBetween LinkPoly.FoamEvaluation MvPolynomial

noncomputable section

namespace FloerLinks.ClassCyclic

variable {N : ℕ} {Γ Γ' : PlaneWeb} {𝓡 : Fin N → Fin N → FunctionRing N}

/-- The web has an integral splitting, cyclic lattices over the rings `𝓡 a b` on its classes, and
these connect its colourings. -/
def IsRegularWeb (𝓡 : Fin N → Fin N → FunctionRing N) (Γ : PlaneWeb) : Prop :=
  HasIntegralSplitting N Γ ∧ IsClassCyclicOver 𝓡 Γ ∧ HasConnectedClasses N Γ

/-- The one nonzero entry of a foam that carries colourings, squared. -/
theorem colourMatrix_sq_of_carries {W : FoamBetween Γ Γ'}
    {φ : (Fin Γ.numEdges → Finset (Fin N)) → Fin Γ'.numEdges → Finset (Fin N)}
    (hW : CarriesColourings W φ) {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : IsFillable γ) :
    colourMatrix N W γ (φ γ) ^ 2 * webSquare γ = webSquare (φ γ) := by
  classical
  obtain ⟨c, rfl⟩ := hW.exists_bottom γ hγ.isColouring
  have hs : Finset.univ.filter (fun d : Colouring N W.toFoam =>
      W.bottomPigments d = W.bottomPigments c ∧ W.topPigments d = φ (W.bottomPigments c)) = {c} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨by simp [hW.top_eq],
      fun d hd => hW.eq_of_bottom d c (Finset.mem_filter.1 hd).2.1⟩
  have hn : W.numerator c = 1 := by
    simp [DecoratedFoam.numerator, hW.decoration_eq_one]
  have h1 : c.squareWeight = 1 := by
    unfold Colouring.squareWeight
    simp [hW.eulerChar_eq_zero]
  simp only [colourMatrix, hs, Finset.sum_singleton, hn, map_one, one_mul]
  rw [transferWeight_sq W c hγ, h1, one_mul, hW.top_eq]

variable {π : Fin Γ'.numEdges → Fin Γ.numEdges} {π' : Fin Γ.numEdges → Fin Γ'.numEdges}
  {W : FoamBetween Γ Γ'} {W' : FoamBetween Γ' Γ}

/-- Foams that carry colourings segment by segment both ways pass cyclic lattices. -/
theorem isClassCyclicOver_of_carries (h𝓡 : ∀ a b, a ≠ b → IsClassRing a b (𝓡 a b))
    (hW : CarriesColourings (N := N) W fun γ => γ ∘ π)
    (hW' : CarriesColourings (N := N) W' fun γ' => γ' ∘ π')
    (hinv : ∀ γ : Fin Γ.numEdges → Finset (Fin N), Γ.IsColouring γ → (γ ∘ π) ∘ π' = γ)
    (hinv' : ∀ γ' : Fin Γ'.numEdges → Finset (Fin N), Γ'.IsColouring γ' → (γ' ∘ π') ∘ π = γ')
    (hfill : HasIntegralSplitting N Γ) (hc : IsClassCyclicOver 𝓡 Γ) :
    IsClassCyclicOver 𝓡 Γ' := by
  classical
  intro a b hab γ₀ hγ₀
  have := h𝓡 a b hab
  let back : classOf (Γ := Γ') a b γ₀ → classOf (Γ := Γ) a b (γ₀ ∘ π') := fun γ =>
    ⟨γ.1 ∘ π', hW'.isColouring γ.2.1, fun e => γ.2.2 (π' e)⟩
  refine (hc a b hab _ (hW'.isColouring hγ₀)).transfer back (fun e => ?_)
    (carriesSpan_colourMatrix W) (carriesSpan_colourMatrix W')
    (fun γ δ hδ hne => hW.colourMatrix_eq_zero fun e => hne ?_)
    (fun γ γ' hγ' hne => hW'.colourMatrix_eq_zero fun e => hne ?_) (fun γ => ?_) fun γ => ?_
  · exact Algebra.subset_adjoin ⟨π' e, rfl⟩
  · show δ = γ.1 ∘ π'
    rw [e, hinv δ hδ.1]
  · have e' : γ.1 ∘ π' = γ' ∘ π' := e
    rw [← hinv' γ' hγ'.1, ← e', hinv' γ.1 γ.2.1]
  all_goals
    have hf : IsFillable (γ.1 ∘ π') := hfill.isFillable (hW'.isColouring γ.2.1)
    have hf' : IsFillable γ.1 := by
      have := hW.isFillable hW' hf (hinv _ (hW'.isColouring γ.2.1))
      simpa only [hinv' γ.1 γ.2.1] using this
    have h1 := colourMatrix_sq_of_carries hW hf
    have h2 := colourMatrix_sq_of_carries hW' hf'
    simp only [hinv' γ.1 γ.2.1] at h1
    have hsq : (colourMatrix N W (γ.1 ∘ π') γ.1 * colourMatrix N W' γ.1 (γ.1 ∘ π')) ^ 2 = 1 := by
      refine mul_right_cancel₀ (mul_ne_zero ((webSquare_ne_zero_iff _).2 hf)
        ((webSquare_ne_zero_iff _).2 hf')) ?_
      linear_combination (colourMatrix N W' γ.1 (γ.1 ∘ π') ^ 2 * webSquare γ.1) * h1 +
        webSquare γ.1 * h2
  · exact fun h0 => by
      rw [h0] at hsq
      simp at hsq
  · rcases sq_eq_one_iff.1 hsq with h | h
    · show (colourMatrix N W (γ.1 ∘ π') γ.1 * colourMatrix N W' γ.1 (γ.1 ∘ π'))⁻¹ ∈ _
      simp [h, one_mem]
    · show (colourMatrix N W (γ.1 ∘ π') γ.1 * colourMatrix N W' γ.1 (γ.1 ∘ π'))⁻¹ ∈ _
      simp [h, one_mem]

/-- Foams that carry colourings segment by segment both ways pass connected classes. -/
theorem hasConnectedClasses_of_carries (hW : CarriesColourings (N := N) W fun γ => γ ∘ π)
    (hW' : CarriesColourings (N := N) W' fun γ' => γ' ∘ π')
    (hinv' : ∀ γ' : Fin Γ'.numEdges → Finset (Fin N), Γ'.IsColouring γ' → (γ' ∘ π') ∘ π = γ')
    (hc : HasConnectedClasses N Γ) : HasConnectedClasses N Γ' := by
  intro γ γ' hγ hγ'
  rw [← hinv' γ hγ, ← hinv' γ' hγ']
  have key := hc _ _ (hW'.isColouring hγ) (hW'.isColouring hγ')
  generalize γ ∘ π' = η, γ' ∘ π' = η' at key ⊢
  induction key with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hd ih =>
    obtain ⟨hd, a, b, hab, hs⟩ := hd
    exact ih.tail ⟨hW.isColouring hd, a, b, hab, fun e => hs (π e)⟩

/-- Foams that carry colourings segment by segment both ways pass all three properties. -/
theorem isRegularWeb_of_carries (h𝓡 : ∀ a b, a ≠ b → IsClassRing a b (𝓡 a b))
    (hW : CarriesColourings (N := N) W fun γ => γ ∘ π)
    (hW' : CarriesColourings (N := N) W' fun γ' => γ' ∘ π')
    (hinv : ∀ γ : Fin Γ.numEdges → Finset (Fin N), Γ.IsColouring γ → (γ ∘ π) ∘ π' = γ)
    (hinv' : ∀ γ' : Fin Γ'.numEdges → Finset (Fin N), Γ'.IsColouring γ' → (γ' ∘ π') ∘ π = γ')
    (hdeg : ∀ γ : Fin Γ.numEdges → Finset (Fin N), Γ.IsColouring γ →
      Γ'.colouringDegree (γ ∘ π) = Γ.colouringDegree γ)
    (h : IsRegularWeb 𝓡 Γ) : IsRegularWeb 𝓡 Γ' :=
  ⟨(hW.hasIntegralSplitting_iff hW' hinv hinv' hdeg).1 h.1,
    isClassCyclicOver_of_carries h𝓡 hW hW' hinv hinv' h.1 h.2.1,
    hasConnectedClasses_of_carries hW hW' hinv' h.2.2⟩

/-- **The three properties are a trace invariant.** -/
theorem isTraceInvariant_isRegularWeb (h𝓡 : ∀ a b, a ≠ b → IsClassRing a b (𝓡 a b)) :
    PlaneWeb.IsTraceInvariant (IsRegularWeb 𝓡) := by
  refine ⟨fun {Δ Δ' parent} h => ?_, fun {Δ Δ'} σ f ε ht hh hth hne hcons hord => ?_⟩
  · have hdeg : ∀ γ, Δ'.IsColouring (N := N) γ →
        Δ.colouringDegree (h.pushforward γ) = Δ'.colouringDegree γ := fun γ hγ => by
      conv_rhs => rw [← h.pullback_pushforward hγ]
      exact (h.colouringDegree_pullback _).symm
    exact ⟨isRegularWeb_of_carries h𝓡 (π := parent)
        (π' := fun e => (h.exists_first e).choose) h.carriesColourings_down h.carriesColourings_up
        (fun γ _ => h.pushforward_pullback γ) (fun γ hγ => h.pullback_pushforward hγ)
        fun γ _ => h.colouringDegree_pullback γ,
      isRegularWeb_of_carries h𝓡 (π := fun e => (h.exists_first e).choose) (π' := parent)
        h.carriesColourings_up h.carriesColourings_down
        (fun γ hγ => h.pullback_pushforward hγ) (fun γ _ => h.pushforward_pullback γ) hdeg⟩
  · have h : IsLevelMove Δ Δ' σ f ε := ⟨ht, hh, hth, hne, hcons, hord⟩
    exact ⟨isRegularWeb_of_carries h𝓡 (π := σ.symm) (π' := σ.symm.symm) h.carriesColourings
        h.symm.carriesColourings (fun γ _ => by ext1 e; simp) (fun γ _ => by ext1 e; simp)
        fun γ hγ => h.colouringDegree_comp hγ,
      isRegularWeb_of_carries h𝓡 (π := σ.symm.symm) (π' := σ.symm) h.symm.carriesColourings
        h.carriesColourings (fun γ _ => by ext1 e; simp) (fun γ _ => by ext1 e; simp)
        fun γ hγ => h.symm.colouringDegree_comp hγ⟩

end FloerLinks.ClassCyclic
