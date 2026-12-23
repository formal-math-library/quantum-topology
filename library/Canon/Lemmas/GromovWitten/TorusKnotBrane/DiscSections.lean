/-
The deformations of an invariant disc as sections over the whole disc.
-/
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotBrane.Disc

/-!
# The deformations of a disc as global sections

The group `GromovWitten.TorusKnotBrane.discH0` is computed with the cover of the closed disc by its
interior and the punctured disc. Its elements are the restrictions of the sections over the whole
disc.

* `GromovWitten.TorusKnotBrane.discSections`: the continuous sections over the closed disc that are
  holomorphic in the interior and tangent to the brane on the boundary;
* `GromovWitten.TorusKnotBrane.exists_discSections_equiv_discH0`: they are the group `H⁰`.
-/

noncomputable section

open Metric Set

namespace GromovWitten.TorusKnotBrane

/-- The sections of `f^*TX` over the closed disc `|t| ≤ 1` that are continuous, holomorphic in the
interior, and tangent to the brane on the boundary, as functions on `ℂ` that vanish elsewhere. -/
def discSections (P Q : ℕ) (ε : ℝ) (μ : ℕ) : Submodule ℝ (ℂ → Fin 3 → ℂ) where
  carrier := {F | ContinuousOn F (closedBall 0 1) ∧ DifferentiableOn ℂ F (ball 0 1) ∧
    (∀ z : Circle, F z ∈ braneTangent P Q ε (discMap P Q μ z)) ∧
      ∀ t ∉ closedBall (0 : ℂ) 1, F t = 0}
  add_mem' := fun ⟨hF, hF', hb, h0⟩ ⟨hG, hG', hc, h1⟩ => ⟨hF.add hG, hF'.add hG',
    fun z => Submodule.add_mem _ (hb z) (hc z),
    fun t ht => by rw [Pi.add_apply, h0 t ht, h1 t ht, add_zero]⟩
  zero_mem' := ⟨continuousOn_const, differentiableOn_const 0, fun _ => Submodule.zero_mem _,
    fun _ _ => rfl⟩
  smul_mem' := fun a _ ⟨hF, hF', hb, h0⟩ => ⟨hF.const_smul a, hF'.const_smul a,
    fun z => Submodule.smul_mem _ a (hb z), fun t ht => by rw [Pi.smul_apply, h0 t ht, smul_zero]⟩

/-- **The group `H⁰` consists of the sections over the whole disc.** The sections over the closed
disc that are holomorphic in the interior and tangent to the brane on the boundary correspond to the
elements of `discH0`, by restriction to the overlap of its cover, and the circle acts on them by
turning the disc and the brane. -/
theorem exists_discSections_equiv_discH0 (P Q : ℕ) (ε : ℝ) (μ : ℕ) :
    ∃ L : discSections P Q ε μ ≃ₗ[ℝ] discH0 P Q ε μ,
      (∀ F, EqOn (L F).1.1 F.1 puncturedDisc) ∧
      ∀ (c : Circle) (F G : discSections P Q ε μ),
        (discH0 P Q ε μ).ρ c (L F) = L G ↔
          ∀ t, G.1 t = rotation P Q (c ^ μ) (F.1 ((c⁻¹ : Circle) * t)) := by
  have hsub : puncturedDisc ⊆ ball 0 1 := sdiff_subset
  have hcl : closedBall (0 : ℂ) 1 ⊆ closure puncturedDisc := by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact closure_minimal ((dense_compl_singleton 0).open_subset_closure_inter isOpen_ball)
      isClosed_closure
  let M : discSections P Q ε μ →ₗ[ℝ] discH0 P Q ε μ :=
    { toFun := fun F => ⟨⟨puncturedDisc.indicator F.1,
        (F.2.2.1.mono hsub).congr fun t ht => indicator_of_mem ht _,
        fun t ht => indicator_of_notMem ht _⟩,
        ⟨F.1, F.2.2.1, fun t ht => indicator_of_mem ht _⟩,
        ⟨F.1, F.2.1.mono sdiff_subset, fun t ht => indicator_of_mem ht _, F.2.2.2.1⟩⟩
      map_add' := fun F G => Subtype.ext (Subtype.ext (indicator_add _ _ _))
      map_smul' := fun a F => Subtype.ext (Subtype.ext (indicator_const_smul puncturedDisc a F.1)) }
  have hM : ∀ F, EqOn (M F).1.1 F.1 puncturedDisc := fun F t ht => indicator_of_mem ht _
  have hF : ∀ F G : discSections P Q ε μ, EqOn F.1 G.1 puncturedDisc → F = G := fun F G h => by
    have h1 := h.of_subset_closure F.2.1 G.2.1 (hsub.trans ball_subset_closedBall) hcl
    refine Subtype.ext (funext fun t => ?_)
    by_cases ht : t ∈ closedBall (0 : ℂ) 1
    · exact h1 ht
    · rw [F.2.2.2.2 t ht, G.2.2.2.2 t ht]
  have hbij : Function.Bijective M := by
    refine ⟨fun F G h => hF F G fun t ht => ?_, fun v => ?_⟩
    · rw [← hM F ht, h, hM G ht]
    · obtain ⟨F, hF, hs⟩ := v.2.1
      obtain ⟨G, hG, ht, hb⟩ := v.2.2
      classical
      let s : ℂ → Fin 3 → ℂ := fun t => if t ∈ ball (0 : ℂ) 1 then F t else
        if t ∈ closedBall (0 : ℂ) 1 then G t else 0
      have h1 : EqOn s F (ball 0 1) := fun t ht => if_pos ht
      have h2 : EqOn s G (closedBall 0 1 \ {0}) := fun t h => by
        by_cases hb : t ∈ ball (0 : ℂ) 1
        · rw [h1 hb, ← hs ⟨hb, h.2⟩, ht ⟨hb, h.2⟩]
        · exact (if_neg hb).trans (if_pos h.1)
      refine ⟨⟨s, fun t h => ?_, hF.congr h1, fun z => ?_, fun t h => ?_⟩, ?_⟩
      · by_cases hb : t ∈ ball (0 : ℂ) 1
        · exact ((hF.continuousOn.continuousAt (isOpen_ball.mem_nhds hb)).congr
            (h1.eventuallyEq_of_mem (isOpen_ball.mem_nhds hb)).symm).continuousWithinAt
        · have h0 : t ≠ 0 := fun h0 => hb (h0 ▸ mem_ball_self one_pos)
          exact ((hG t ⟨h, h0⟩).congr (fun _ h => h2 h) (h2 ⟨h, h0⟩)).mono_of_mem_nhdsWithin
            (Filter.inter_mem self_mem_nhdsWithin
              (mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds h0)))
      · rw [h2 ⟨by simp [Circle.norm_coe], z.coe_ne_zero⟩]
        exact hb z
      · exact (if_neg fun hb => h (ball_subset_closedBall hb)).trans (if_neg h)
      · refine Subtype.ext (Subtype.ext (funext fun t => ?_))
        by_cases h : t ∈ puncturedDisc
        · exact (indicator_of_mem h _).trans ((h1 (hsub h)).trans (hs h).symm)
        · exact (indicator_of_notMem h _).trans (v.1.2.2 t h).symm
  refine ⟨LinearEquiv.ofBijective M hbij, hM, fun c F G => ?_⟩
  let R : discSections P Q ε μ := ⟨fun t => rotation P Q (c ^ μ) (F.1 ((c⁻¹ : Circle) * t)),
    (differentiable_rotation P Q (c ^ μ)).continuous.comp_continuousOn
      (F.2.1.comp (continuous_id.const_mul _).continuousOn fun t ht => by
        simpa [Circle.norm_coe] using ht),
    (differentiable_rotation P Q (c ^ μ)).comp_differentiableOn
      (F.2.2.1.comp (differentiable_id.const_mul _).differentiableOn fun t ht => by
        simpa [Circle.norm_coe] using ht),
    fun z => by
      have h := rotation_mem_tangent (c ^ μ) (F.2.2.2.1 (c⁻¹ * z))
      rw [rotation_discMap, ← Circle.coe_mul, mul_inv_cancel_left] at h
      exact h,
    fun t ht => (congrArg _ (F.2.2.2.2 _ (by simpa [Circle.norm_coe] using ht))).trans
      (funext fun i => smul_zero _)⟩
  have hR : (discH0 P Q ε μ).ρ c (M F) = M R := by
    refine Subtype.ext (Subtype.ext (funext fun t => ?_))
    by_cases h : t ∈ puncturedDisc
    · exact (congrArg (rotation P Q (c ^ μ)) (indicator_of_mem
        ((mul_mem_puncturedDisc c⁻¹).2 h) F.1)).trans (indicator_of_mem h R.1).symm
    · exact ((discH0 P Q ε μ).ρ c (M F)).1.2.2 t h |>.trans (indicator_of_notMem h R.1).symm
  rw [show LinearEquiv.ofBijective M hbij F = M F from rfl, hR]
  exact ⟨fun h t => congrFun (congrArg Subtype.val (hbij.1 h)).symm t,
    fun h => congrArg M (Subtype.ext (funext h)).symm⟩

end GromovWitten.TorusKnotBrane
