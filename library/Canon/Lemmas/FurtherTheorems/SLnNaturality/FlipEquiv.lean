/-
The automorphism of a diagonal exchange.
-/
import Canon.Lemmas.FurtherTheorems.SLnNaturality.FlipHom
import Canon.Lemmas.FurtherTheorems.SLnNaturality.TorusPeriodic

/-!
# The automorphism of a diagonal exchange

The homomorphism of a diagonal exchange turns the square by a quarter, so its fourth power is the
identity and it extends to an automorphism of the skew field of fractions.

## Main results

* `FurtherTheorems.SLnNaturality.exists_flipEquiv`: the automorphism.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open Skein SLnTriangle Surface SLnSkein Matrix QuantumGroup

/-- Quantum determinants of matrices over a subalgebra. -/
theorem qdet_mem {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B] {q : Rˣ}
    {A : Subalgebra R B} {m : ℕ} {X : Fin m → Fin m → B} (h : ∀ r c, X r c ∈ A) : qdet q X ∈ A :=
  sum_mem fun _ _ => A.smul_mem (list_prod_mem fun _ hx => by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
    exact h _ _) _

/-- The frame generates the exponents of a square. -/
theorem closure_frame {n : ℕ} {F : Type*} [Finite F] {f₁ f₂ : F} (hn : 2 ≤ n) (hf : f₁ ≠ f₂)
    (k₁ k₂ : Fin 3) : AddSubgroup.closure (Set.range fun a : FrameIndex n f₁ f₂ =>
      (⟨frameExponent k₁ k₂ a, frameExponent_mem hf k₁ k₂ a⟩ : squareLattice n f₁ f₂ k₁ k₂)) =
        ⊤ := by
  obtain ⟨b, hb⟩ := exists_frameBasis hn hf k₁ k₂
  have h : ⇑b = fun a => ⟨frameExponent k₁ k₂ a, frameExponent_mem hf k₁ k₂ a⟩ :=
    funext fun a => Subtype.ext (hb a)
  rw [← h, ← Submodule.span_int_eq_addSubgroupClosure, b.span_eq]
  rfl

variable {n : ℕ} {R : Type*} [CommRing R] [IsDomain R] {F : Type*} [Fintype F] (w : Rˣ) {f₁ f₂ : F}
  (k₁ k₂ : Fin 3)

/-- **The automorphism of a diagonal exchange.** -/
theorem exists_flipEquiv (hn : 2 ≤ n) (hf : f₁ ≠ f₂) :
    ∃ ρ : QuantumTorus.FractionField R w (squareForm n f₁ f₂ k₁ k₂) ≃ₐ[R]
        QuantumTorus.FractionField R w (squareForm n f₁ f₂ k₁ k₂),
      (∀ a, ρ (QuantumTorus.toFractionField w _ (frameValue R w f₁ f₂ k₁ k₂ 0 a)) =
        QuantumTorus.toFractionField w _ (frameValue R w f₁ f₂ k₁ k₂ 1 a)) ∧
      (∀ {i j : Fin 4}, i ≠ j → ∀ s t, ρ (QuantumTorus.toFractionField w _
          (squareArc n R w f₁ f₂ k₁ k₂ i j s t)) =
        QuantumTorus.toFractionField w _ (squareArc n R w f₁ f₂ k₁ k₂ (i + 1) (j + 1) s t)) ∧
      ∀ x, ρ (ρ (ρ (ρ x))) = x := by
  obtain ⟨φ, hφ⟩ := exists_frameHom (R := R) w k₁ k₂ hn hf
  have harc := fun {i j : Fin 4} (hij : i ≠ j) => map_squareArc w k₁ k₂ hn hf hφ hij
  suffices h : AddSubgroup.closure {a | QuantumTorus.e w _ a ∈ periodic φ} = ⊤ by
    obtain ⟨ρ, hρ, h4⟩ := exists_algEquiv_of_periodic φ h
    exact ⟨ρ, fun a => (hρ _).trans (hφ a), fun hij s t => (hρ _).trans (harc hij s t), h4⟩
  have hmem : ∀ {i j : Fin 4}, i ≠ j → ∀ s t,
      squareArc n R w f₁ f₂ k₁ k₂ i j s t ∈ periodic φ := fun {i j} hij s t => by
    have hs : ∀ {i j : Fin 4}, i ≠ j → i + 1 ≠ j + 1 := fun h => by simpa using h
    have h4 : ∀ i : Fin 4, i + 1 + 1 + 1 + 1 = i := by decide
    refine ⟨_, _, _, harc hij s t, harc (hs hij) s t, harc (hs (hs hij)) s t, ?_⟩
    have := harc (hs (hs (hs hij))) s t
    rwa [h4, h4] at this
  have hflag : ∀ {i j : Fin 4}, i ≠ j → ∀ {a m : ℕ} (h : a + m ≤ n),
      flagMinor (qParam n (w ^ n))⁻¹ (squareArc n R w f₁ f₂ k₁ k₂ i j) h ∈ periodic φ :=
    fun hij _ _ _ => qdet_mem fun _ _ => hmem hij _ _
  have hframe : ∀ a, frameValue R w f₁ f₂ k₁ k₂ 0 a ∈ periodic φ := by
    rintro (⟨i, m, -, -, h⟩ | ⟨i, m, -, -, h⟩ | ⟨l, -, hl⟩ | ⟨f, b, h₁, h₂⟩)
    · exact hflag (show (0 : Fin 4) ≠ 1 by decide) h
    · exact hflag (show (2 : Fin 4) ≠ 3 by decide) h
    · exact hflag (show (3 : Fin 4) ≠ 0 by decide) (show n - l + l ≤ n by omega)
    · exact ⟨_, _, _, hφ (.other f b h₁ h₂), hφ (.other f b h₁ h₂), hφ (.other f b h₁ h₂),
        hφ (.other f b h₁ h₂)⟩
  refine top_unique (closure_frame hn hf k₁ k₂ ▸ AddSubgroup.closure_mono ?_)
  rintro _ ⟨a, rfl⟩
  have h := hframe a
  rwa [frameValue_zero w k₁ k₂ (by omega) hf] at h

end FurtherTheorems.SLnNaturality
