/-
Framings of the linear problem of a disc by values at points.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Spaces

/-!
# Framings by values

The equations that frame a linear problem are sums of linear functions of values at points of the
punctured half plane.  They frame it when the problem with these equations has solutions for all
admitted data, and none but zero for the data zero.

## Main results

* `KnotContact.exists_finsupp_eq`: the admitted forms as finite sums.
* `KnotContact.DiscProblem.isFramedBy_iff_forall`: framings as existence and uniqueness.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- The admitted forms are sums of linear functions of values. -/
theorem exists_finsupp_eq {k : ℕ} {x : Fin k → ℝ} {q : (ℂ → Vec) → ℝ} (hq : q ∈ discForms x) :
    ∃ f : ℂ →₀ (Vec →L[ℝ] ℝ), (∀ z ∈ f.support, z ∈ puncturedHalf x) ∧
      q = fun ξ => f.sum fun z ℓ => ℓ (ξ z) := by
  classical
  induction hq using Submodule.span_induction with
  | mem q h =>
    obtain ⟨z, hz, ℓ, rfl⟩ := h
    refine ⟨.single z ℓ, fun y hy => ?_, funext fun ξ => ?_⟩
    · rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hy)]
    · rw [Finsupp.sum_single_index]
      rfl
  | zero => exact ⟨0, fun z hz => by simp at hz, funext fun ξ => by simp⟩
  | add q q' _ _ h h' =>
    obtain ⟨f, hf, rfl⟩ := h
    obtain ⟨f', hf', rfl⟩ := h'
    refine ⟨f + f', fun z hz => ?_, funext fun ξ => ?_⟩
    · rcases Finset.mem_union.1 (Finsupp.support_add hz) with hz | hz
      exacts [hf z hz, hf' z hz]
    · rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl]
      rfl
  | smul c q _ h =>
    obtain ⟨f, hf, rfl⟩ := h
    refine ⟨c • f, fun z hz => hf z (Finsupp.support_smul hz), funext fun ξ => ?_⟩
    rw [Finsupp.sum_smul_index' fun _ => rfl, Pi.smul_apply, Finsupp.smul_sum]
    rfl

/-- Sums of linear functions of values are admitted forms. -/
theorem sum_mem_discForms {k : ℕ} {x : Fin k → ℝ} {f : ℂ →₀ (Vec →L[ℝ] ℝ)}
    (hf : ∀ z ∈ f.support, z ∈ puncturedHalf x) :
    (fun ξ : ℂ → Vec => f.sum fun z ℓ => ℓ (ξ z)) ∈ discForms x := by
  have h : (fun ξ : ℂ → Vec => f.sum fun z ℓ => ℓ (ξ z)) =
      ∑ z ∈ f.support, fun ξ : ℂ → Vec => f z (ξ z) := by
    ext ξ
    simp [Finsupp.sum]
  rw [h]
  exact Submodule.sum_mem _ fun z hz => Submodule.subset_span ⟨z, hf z hz, f z, rfl⟩

namespace DiscProblem

variable {P : DiscProblem}

/-- **Framings** as existence and uniqueness of solutions. -/
theorem isFramedBy_iff_forall (himg : ∀ j, P.image j ∈ discTargets P.puncture) {n : ℕ}
    {f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)}
    (hf : ∀ i, ∀ z ∈ (f i).support, z ∈ puncturedHalf P.puncture) :
    P.IsFramedBy (fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z)) ↔
      (∀ g ∈ discTargets P.puncture, ∀ y : Fin n → ℝ, ∃ v ∈ P.sections, ∃ p : Fin P.unknowns → ℝ,
        P.operator v + ∑ j, p j • P.image j = g ∧ ∀ i, ((f i).sum fun z ℓ => ℓ (v z)) = y i) ∧
      ∀ v ∈ P.sections, ∀ p : Fin P.unknowns → ℝ, P.operator v + ∑ j, p j • P.image j = 0 →
        (∀ i, ((f i).sum fun z ℓ => ℓ (v z)) = 0) → v = 0 ∧ p = 0 := by
  let q (ξ : ℂ → Vec) (i : Fin n) : ℝ := (f i).sum fun z ℓ => ℓ (ξ z)
  have hq0 : q 0 = 0 := funext fun i => by simp [q]
  have hqa (u v : ℂ → Vec) : q (u + v) = q u + q v := funext fun i => by simp [q, Finsupp.sum_add]
  have hqm (c : ℝ) (u : ℂ → Vec) : q (c • u) = c • q u := funext fun i => by
    simp [q, Finsupp.sum, Finset.mul_sum]
  have hqs (u v : ℂ → Vec) : q (u - v) = q u - q v := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ v, hqa, hqm, neg_one_smul, ← sub_eq_add_neg]
  have hext (x : (ℂ → Vec) × (Fin P.unknowns → ℝ)) :
      SingularInstanton.Border.extend P.operator P.image q 0 x =
        (P.operator x.1 + ∑ j, x.2 j • P.image j, q x.1) :=
    Prod.ext rfl (by simp [SingularInstanton.Border.extend])
  constructor
  · rintro ⟨-, -, -, -, h⟩
    refine ⟨fun g hg y => ?_, fun v hv p hp hf0 => ?_⟩
    · obtain ⟨x, ⟨hx, he⟩, -⟩ := h g hg y
      have h1 := (hext x).symm.trans he
      exact ⟨x.1, hx, x.2, congrArg Prod.fst h1, congrFun (congrArg Prod.snd h1)⟩
    · have h1 := (h 0 (discTargetSpace P.puncture).zero_mem 0).unique (y₁ := (v, p)) (y₂ := 0)
        ⟨hv, (hext _).trans (Prod.ext hp (funext hf0))⟩
        ⟨(discSectionSpace P.puncture P.frame P.radial).zero_mem, (hext _).trans
          (Prod.ext (by simp [operator, dbarOperator_zero]) hq0)⟩
      exact Prod.mk.inj h1
  · rintro ⟨he, hu⟩
    refine ⟨himg, fun i => sum_mem_discForms (hf i), fun u _ v _ => hqa u v, fun c u _ => hqm c u,
      fun g hg y => ?_⟩
    obtain ⟨v, hv, p, hp, hy⟩ := he g hg y
    refine ⟨(v, p), ⟨hv, (hext _).trans (Prod.ext hp (funext hy))⟩, fun x hx => ?_⟩
    have h1 := (hext x).symm.trans hx.2
    have h2 := hu (x.1 - v) ((discSectionSpace P.puncture P.frame P.radial).sub_mem hx.1 hv)
      (x.2 - p) (by
        have h3 : P.operator x.1 + ∑ j, x.2 j • P.image j = g := congrArg Prod.fst h1
        rw [operator, dbarOperator_sub hx.1.2.1 hv.2.1]
        simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
        rw [sub_add_sub_comm]
        exact sub_eq_zero.2 (h3.trans hp.symm)) fun i => by
      have h4 := congrFun (hqs x.1 v) i
      rw [show q x.1 = y from congrArg Prod.snd h1, show q v = y from funext hy, sub_self] at h4
      exact h4
    exact Prod.ext (sub_eq_zero.1 h2.1) (sub_eq_zero.1 h2.2)

end DiscProblem

end KnotContact

end
