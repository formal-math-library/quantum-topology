/-
A ball and standard generators for the framed Lagrangians of a Heegaard splitting.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.BallComplement
import Canon.Lemmas.FurtherTheory.LagrangianFloer.PuncturedGenerators
import Canon.Lemmas.FurtherTheory.LagrangianFloer.SplitBall
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TorusSum.SumGenerators

/-!
# The ball and the generators of a Heegaard splitting

For every base point on the surface of a Heegaard splitting and all standard generators of its group
there is a ball away from the base point, which the surface splits into two half balls, such that
the generators are a part of standard generators of the group of the connected sum with a torus
without a point.
-/

open Set Topology FundamentalGroup FarTopology.SkeinFloer

noncomputable section

namespace FurtherTheory.LagrangianFloer

universe u

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {U₀ U₁ : Set Y}

/-- **A ball and standard generators** for every base point and all standard generators of the group
of the surface. -/
theorem exists_ball_sumGenerators (h : Manifold3.IsHeegaardSplitting g U₀ U₁) (z : ↥(U₀ ∩ U₁))
    (φ : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃*
      FundamentalGroup ↥(U₀ ∩ U₁) z) :
    ∃ (b : ℂ × ℝ → Y) (hz : (z : Y) ≠ b 0) (e : FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) ≃*
        FundamentalGroup (TorusSum.part b (U₀ ∩ U₁) {1 / 2})
          (TorusSum.inclusion b _ _ ⟨z, z.2, hz⟩)),
      IsOpenEmbedding b ∧ (∀ x, (b x ∈ U₀ ↔ x.2 ≤ 0) ∧ (b x ∈ U₁ ↔ 0 ≤ x.2)) ∧
      (∀ s : Fin g ⊕ Fin g, ∃ c : FundamentalGroup ↥((U₀ ∩ U₁) \ {b 0}) ⟨z, z.2, hz⟩,
        inclusionMap sdiff_subset _ c = φ (.of s) ∧
        FundamentalGroup.map (TorusSum.inclusion b _ _) _ c =
          e (.of (s.map Fin.castSucc Fin.castSucc))) ∧
      RepresentsLoop (e (Surface.surfaceRelator (g + 1))) (TorusSum.meridian b (U₀ ∩ U₁)) := by
  obtain ⟨f, h₀, ψ, m, hf, hm, hψ, hrel⟩ := exists_puncturedGenerators h.isOfType_inter z φ
  obtain ⟨b, hb, hbf, hbU⟩ := exists_splitBall h hf
  have hV : ∀ x, b x ∈ U₀ ∩ U₁ ↔ x.2 = 0 := fun x => by
    rw [mem_inter_iff, (hbU x).1, (hbU x).2, le_antisymm_iff]
  have hb0 : b 0 = f 0 := hbf 0
  have := pathConnectedSpace_surface h hb hV
  let E : ({f 0}ᶜ : Set ↥(U₀ ∩ U₁)) ≃ₜ ↥((U₀ ∩ U₁) \ {b 0}) :=
    { toFun x := ⟨x.1.1, x.1.2, fun hx => x.2 (Subtype.ext (hx.trans hb0))⟩
      invFun y := ⟨⟨y.1, y.2.1⟩, fun hy => y.2.2 ((congrArg Subtype.val hy).trans hb0.symm)⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let E' : C(({f 0}ᶜ : Set ↥(U₀ ∩ U₁)), ↥((U₀ ∩ U₁) \ {b 0})) := E
  let y₀ := E ⟨z, h₀⟩
  let T := mulEquivOfHomeomorph E (rfl : E ⟨z, h₀⟩ = y₀)
  obtain ⟨e, he, hrel'⟩ := TorusSum.exists_sumGenerators hb hV (ψ.trans T) (m := E'.comp m)
    (fun u => (congrArg Subtype.val (hm u)).trans (hbf _).symm) (hrel.map_of_eq E' rfl)
  refine ⟨b, y₀.2.2, e, hb, hbU, fun s => ⟨T (ψ (.of s)), ?_, (he s).symm⟩, hrel'⟩
  rw [← hψ]
  refine (congrArg (inclusionMap sdiff_subset y₀) (mapOfEq_rfl_apply E' (ψ (.of s)))).trans ?_
  obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (ψ (.of s))
  rw [← hl]
  rfl

end FurtherTheory.LagrangianFloer

end
