/-
Loops given by a smooth map of the values of a function.
-/
import Canon.Geometry.Manifold.LoopGroup.BanachLie

/-!
# Loops from functions on the circle

A smooth map `q` from a vector space to a compact Lie group `G` takes the functions of class `H^s`
on the circle to loops in `G`, pointwise, and the loop depends smoothly on the function.  For the
exponential map these are the loops near the unit.

## Main results

* `FurtherTheory.LoopGroup.exists_pointwise`: the loop `q ∘ ξ` of a function `ξ`.
* `FurtherTheory.LoopGroup.contMDiff_iff_forall_real`: smooth maps into the loops are recognised by
  the composites with real functions.
-/

open SobolevCircle LieGroup
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LoopGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- A map into the loops is smooth exactly when its composites with all smooth real functions on
the group are. -/
theorem contMDiff_iff_forall_real {P N : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [TopologicalSpace N] [ChartedSpace P N] {φ : N → SobolevLoop E G s} :
    ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, LoopAlgebra E s) ∞ φ ↔
      ∀ (f : G → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f),
        ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, Vec ℝ s) ∞ fun p => (φ p).comp f hf := by
  refine SobolevLoop.contMDiff_iff_forall_comp.trans ⟨fun h f hf => ?_, fun h n f hf => ?_⟩
  · have hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin 1 → ℝ) ∞ fun g (_ : Fin 1) => f g :=
      contMDiff_pi_space.2 fun _ => hf
    exact ((Vec.map (s := s) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ)
      0)).contMDiff.comp (h 1 _ hF)).congr fun p =>
        Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => by simp
  · refine (ContMDiff.sum (t := Finset.univ) fun i _ =>
      (Vec.map (s := s) (ContinuousLinearMap.single ℝ (fun _ : Fin n => ℝ) i)).contMDiff.comp
        (h _ (contMDiff_pi_space.1 hf i))).congr fun p => ?_
    refine Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => ?_
    simp [Finset.univ_sum_single]

/-- **The loop of the values** of a function under a smooth map into the group, which depends
smoothly on the function. -/
theorem exists_pointwise {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {q : V → G} (hq : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ q) :
    ∃ D : Vec V s → SobolevLoop E G s,
      ContMDiff 𝓘(ℝ, Vec V s) 𝓘(ℝ, LoopAlgebra E s) ∞ D ∧
        ∀ ξ x, D ξ x = q (Vec.vals hs.out ξ x) := by
  have hmem : ∀ ξ : Vec V s, ∃ γ : SobolevLoop E G s, ∀ x, γ x = q (Vec.vals hs.out ξ x) :=
    fun ξ => ⟨⟨⟨fun x => q (Vec.vals hs.out ξ x), hq.continuous.comp (map_continuous _)⟩,
      fun f hf => by
        have h : (fun x : AddCircle (1 : ℝ) => ((f (q (Vec.vals hs.out ξ x)) : ℝ) : ℂ)) =
            fun x => ((Space.toFun hs.out (Space.comp (1 : ℝ) hs.out
              ((contMDiff_iff_contDiff.1 (hf.comp hq)).comp (Vec.coordEquiv V).symm.contDiff) ξ) x :
                ℝ) : ℂ) := funext fun x => by
          rw [Space.toFun_comp]
          rfl
        show energy s (fun x : AddCircle (1 : ℝ) => ((f (q (Vec.vals hs.out ξ x)) : ℝ) : ℂ)) ≠ ⊤
        rw [h, Space.energy_toFun]
        exact ENNReal.pow_ne_top enorm_ne_top⟩, fun _ => rfl⟩
  choose D hD using hmem
  refine ⟨D, SobolevLoop.contMDiff_iff_forall_comp.2 fun n f hf => ?_, hD⟩
  exact ((Vec.contDiff_compMap (T := (1 : ℝ)) hs.out
    (contMDiff_iff_contDiff.1 (hf.comp hq))).contMDiff).congr fun ξ =>
      Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => by simp [hD]

end FurtherTheory.LoopGroup
