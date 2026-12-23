/-
The scalars of a stage carried along by an isotopy of the manifold.
-/
import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CarriedFan
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CarriedFraming
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.StageValue

/-!
# Scalars of carried stages

A stage keeps its scalars when it is carried along by the end of an isotopy of the manifold: the
isotopy carries the framing, which stays in its homotopy class.

## Main results

* `IsStageValue.carried`: the move of stages.
-/

open CategoryTheory MonoidalCategory Set Kuperberg Manifold FloerAnalysis.MOV
open scoped Manifold ContDiff

universe v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
  {H L : C} [HopfObj H] {P : TypedIntegrals H L}
  {X : Canon.ClosedOrientedManifold 3}
  {F : (p : X.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {A A' : Stage X} {z : End (𝟙_ C)}

/-- A stage carried along by an isotopy of the manifold has the same scalars. -/
theorem IsStageValue.carried {L : Set X.carrier} (h : IsStageValue P F A z)
    (hA : Stage.IsCarriedKeeping L A A') : IsStageValue P F A' z := by
  obtain ⟨Ψ, φ, hΨ, h0, -, ⟨-, hl, hu, hw⟩, hside, hmap⟩ := hA
  obtain ⟨F', f, α, β, χ, hF, hlow, hupp, hα, hβ, hpt, hz⟩ := h
  obtain ⟨G, hG⟩ := exists_frame_map_diffeomorph (Ψ 1) F'
  have himage : ∀ S : Set X.carrier, Ψ 1 '' S = {q | (Ψ 1).symm q ∈ S} := fun S => by
    ext q
    exact ⟨fun ⟨p, hp, e⟩ => by rw [← e]; simpa using hp,
      fun hq => ⟨(Ψ 1).symm q, hq, (Ψ 1).apply_symm_apply q⟩⟩
  have hrange : ∀ {n : ℕ} {S T : Type} (u : S → T) (γ : Fin n → Circle → S),
      (range fun i => range fun w => u (γ i w)) = image u '' range fun i => range (γ i) :=
    fun u γ => by
      rw [← range_comp]
      exact congrArg range (funext fun i => range_comp u (γ i))
  have hcirc : ∀ {n m : ℕ} {γ : Fin n → Circle → X.carrier} {c : Fin n → Circle → A.diagram.Surface}
      {c' : Fin m → Circle → A'.diagram.Surface},
      (range fun i => range (γ i)) = (range fun i => range (A.map ∘ c i)) →
      range (fun i => range (φ ∘ c i)) = range (range ∘ c') →
      (range fun i => range fun w => Ψ 1 (γ i w)) = range fun i => range (A'.map ∘ c' i) :=
    fun {n m γ c c'} hγ hc => by
      rw [hrange (Ψ 1), hγ]
      refine (hrange (Ψ 1) _).symm.trans (Eq.trans ?_ (hrange A'.map c').symm)
      refine Eq.trans ?_ ((hrange A'.map _).trans (congrArg _ hc))
      exact congrArg range (funext fun i => congrArg range (funext fun w =>
        (congrFun hmap (c i w)).symm))
  have hz' := hz.map_diffeomorph (Ψ 1)
    (Orientation.preserves_of_diffeomorph_family _ Ψ hΨ (Diffeomorph.ext h0) 1) hG
  have key : ∀ {n : ℕ}, A.diagram.d = n → ∃ α' β' : Fin n → Circle → X.carrier,
      (range fun i => range (α' i)) = (range fun i => range (A'.map ∘ A'.diagram.lower i)) ∧
      (range fun j => range (β' j)) = (range fun j => range (A'.map ∘ A'.diagram.upper j)) ∧
      IsLooseElement P (.ofOther X.orientation) G (fun q => f ((Ψ 1).symm q)) α' β'
        (fun v => Ψ 1 (χ v)) z := by
    rintro _ rfl
    exact ⟨_, _, hcirc hα hl, hcirc hβ hu, hz'⟩
  obtain ⟨α', β', hα', hβ', hz''⟩ := key (d_eq_of_equiv φ.toHomeomorph hw)
  refine ⟨G, _, α', β', _, hF.trans (framingHomotopic_of_family hΨ h0 hF.isFraming_right hG), ?_,
    ?_, hα', hβ', Stage.isAtPoint_of_carried hw hmap hpt, hz''⟩
  · rw [← hside]
    refine ((Ψ 1).toHomeomorph.image_closure A.side).symm.trans ?_
    rw [hlow]
    exact himage _
  · rw [← hside]
    refine (image_compl_eq (Ψ 1).bijective).symm.trans ?_
    rw [hupp]
    exact himage _

end FurtherProofs.KuperbergFramed
