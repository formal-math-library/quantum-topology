/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.Lemmas.KTheory.ProjectiveTwisting
import Canon.Lemmas.KTheory.TensorHilbert

/-!
# Isomorphisms over the multiplication of a discrete group

Let a discrete group act on a Hilbert space that is its own tensor square, as a representation up to
phases. Unitary operators for all pairs of elements, covariant up to phases, give an isomorphism
over the multiplication for the twisting of the group by this representation.

## Main results

* `FurtherNotions.MultiplicationIso.exists_of_covariant`: this isomorphism.
-/

open Set KTheory

noncomputable section

namespace FurtherNotions.MultiplicationIso

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

/-- **Isomorphisms over the multiplication from covariant operators.** -/
theorem exists_of_covariant (s : ProjectiveRep G H) {T : H →ₗ[ℂ] H →ₗ[ℂ] H}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (range fun q : H × H => T q.1 q.2)).topologicalClosure = ⊤)
    (hs : ∀ g v w, T ((s.1 g : H →L[ℂ] H) v) ((s.1 g : H →L[ℂ] H) w) = (s.1 g : H →L[ℂ] H) (T v w))
    (Ω : G → G → unitary (H →L[ℂ] H))
    (hΩ : ∀ g x y, ∃ θ, Ω (g * x * g⁻¹) (g * y * g⁻¹) * s.1 g = phase θ * (s.1 g * Ω x y)) :
    ∃ μ : MultiplicationIso
        (s.twisting (X := Conjugation G) s.continuous_conj_of_discreteTopology),
      μ.tensor = T ∧ ∀ x y, μ.frame (Conjugation.mk x, Frame.one) (Conjugation.mk y, Frame.one) =
        (Conjugation.mk (x * y), Frame.one.act (Ω x y)) := by
  obtain ⟨L, R, hL, hR⟩ := exists_tensorOperators hT hd
  obtain ⟨θ, hθT, hθp, hθs⟩ := exists_tensorUnitary hT hd
  have hext : ∀ {A B : H →L[ℂ] H}, (∀ x y, A (T x y) = B (T x y)) → A = B := fun h =>
    ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 hd)
      (forall_mem_range.2 fun q => h q.1 q.2)
  have hθs' (g : G) : θ (s.1 g, s.1 g) = s.1 g := Subtype.ext (hext fun v w => by rw [hθT, hs])
  choose c hc using fun ψ : Frame H => Frame.exists_act_eq Frame.one ψ
  let F : s.Frames (Conjugation G) → s.Frames (Conjugation G) → s.Frames (Conjugation G) :=
    fun p q => (Conjugation.mk (p.1.out * q.1.out),
      Frame.one.act (Ω p.1.out q.1.out * θ (c p.2, c q.2)))
  -- the product does not depend on the operators that give the frames
  have hF (x y : Conjugation G) (u v : unitary (H →L[ℂ] H)) :
      F (x, Frame.one.act u) (y, Frame.one.act v) = (Conjugation.mk (x.out * y.out),
        Frame.one.act (Ω x.out y.out * θ (u, v))) := by
    obtain ⟨a, ha⟩ := Frame.exists_phase_of_act_eq (hc (Frame.one.act u))
    obtain ⟨b, hb⟩ := Frame.exists_phase_of_act_eq (hc (Frame.one.act v))
    refine Prod.ext rfl ?_
    change Frame.one.act (Ω x.out y.out * θ (c _, c _)) = _
    rw [ha, hb, hθp, mul_phase_mul, Frame.act_phase_mul]
  have hFθ (p q : s.Frames (Conjugation G)) (u v : unitary (H →L[ℂ] H)) :
      F (p.1, p.2.act u) (q.1, q.2.act v) = ((F p q).1, (F p q).2.act (θ (u, v))) := by
    have h := hF p.1 q.1 (c p.2 * u) (c q.2 * v)
    rw [← Frame.act_mul, ← Frame.act_mul, hc, hc, ← Prod.mk_mul_mk, map_mul, ← mul_assoc,
      ← Frame.act_mul] at h
    exact h
  refine ⟨{
    tensor := T
    inner_tensor := hT
    dense_tensor := hd
    left := L
    left_tensor := hL
    right := R
    right_tensor := hR
    frame := F
    continuous_frame := ?_
    proj_frame := fun p q => rfl
    frame_smul := fun g p q => ?_
    frame_act_left := fun p q u => ⟨θ (u, 1), hext fun v w => by rw [hθT, hL]; rfl, ?_⟩
    frame_act_right := fun p q v => ⟨θ (1, v), hext fun v w => by rw [hθT, hR]; rfl, ?_⟩ },
    rfl, fun x y => ?_⟩
  · refine continuous_iff_continuousAt.2 fun z₀ => ?_
    have : DiscreteTopology (Conjugation G) := inferInstanceAs (DiscreteTopology G)
    -- near a point the elements of the group do not change
    let V : Set (s.Frames (Conjugation G) × s.Frames (Conjugation G)) :=
      (fun z => (z.1.1, z.2.1)) ⁻¹' {(z₀.1.1, z₀.2.1)}
    have hV : IsOpen V := (isOpen_discrete _).preimage
      ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
    obtain ⟨O₁, hO₁, hz₁, hO₁V, u, hu, hu'⟩ := Frame.exists_lift_near (x₀ := z₀) hV
      (continuous_snd.comp continuous_fst).continuousOn rfl
    obtain ⟨O₂, hO₂, hz₂, -, v, hv, hv'⟩ := Frame.exists_lift_near (x₀ := z₀) hV
      (continuous_snd.comp continuous_snd).continuousOn rfl
    refine (ContinuousOn.congr (f := fun z => ((Conjugation.mk (z₀.1.1.out * z₀.2.1.out),
      Frame.one.act (Ω z₀.1.1.out z₀.2.1.out * θ (u z, v z))) : s.Frames (Conjugation G)))
      (continuousOn_const.prodMk (Frame.continuousOn_act_of_strong
        ((isStrongOn_const _ _).mul (hθs u v (O₁ ∩ O₂) (hu.mono inter_subset_left)
          (hv.mono inter_subset_right))) continuousOn_const)) fun z hz => ?_).continuousAt
      ((hO₁.inter hO₂).mem_nhds ⟨hz₁, hz₂⟩)
    have h := hF z.1.1 z.2.1 (u z) (v z)
    rw [hu' z hz.1, hv' z hz.2] at h
    have hz' : (z.1.1, z.2.1) = (z₀.1.1, z₀.2.1) := hO₁V hz.1
    rw [Prod.mk.injEq] at hz'
    rw [hz'.1, hz'.2] at h
    have h' : F z.1 z.2 = F (z₀.1.1, z.1.2) (z₀.2.1, z.2.2) :=
      congrArg₂ F (Prod.ext hz'.1 rfl) (Prod.ext hz'.2 rfl)
    exact h'.trans h
  · obtain ⟨e, he⟩ := hΩ g p.1.out q.1.out
    have hg (ψ : Frame H) : ψ.conj (s.1 g) = Frame.one.act (s.1 g * c ψ) := by
      conv_lhs => rw [← hc ψ]
      exact (congrArg (·.act (c ψ)) (Frame.one_conj (s.1 g))).trans (Frame.act_mul _ _ _)
    have h := hF (g • p.1) (g • q.1) (s.1 g * c p.2) (s.1 g * c q.2)
    rw [← hg, ← hg, ← Prod.mk_mul_mk, map_mul, hθs', ← mul_assoc] at h
    refine h.trans (Prod.ext (Conjugation.mulMap.2 g (p.1, q.1)) ?_)
    change Frame.one.act (Ω (g * p.1.out * g⁻¹) (g * q.1.out * g⁻¹) * s.1 g * _) =
      (Frame.one.act _).conj (s.1 g)
    rw [he, mul_assoc, Frame.act_phase_mul, mul_assoc, ← Frame.act_mul, ← Frame.one_conj]
    rfl
  · have h := hFθ p q u 1
    rwa [Frame.act_one] at h
  · have h := hFθ p q 1 v
    rwa [Frame.act_one] at h
  · have h := hF (Conjugation.mk x) (Conjugation.mk y) 1 1
    rw [Frame.act_one, Prod.mk_one_one, map_one, mul_one] at h
    exact h

end FurtherNotions.MultiplicationIso
