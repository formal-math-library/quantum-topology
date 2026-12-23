/-
Lemmas only: the bijection of the small translate counts moves each crossing along a short shift.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.TranslateStep
import Canon.Lemmas.FloerApplications.Signs.Finger.BirthAngles
import Mathlib.GroupTheory.OrderOfElement

/-!
# The translate of the counts is a short shift

The rigid triangles of a small translate go from each generator to one image.  The bijection that
moves every crossing into a given neighbourhood has triangle domains without cycles, and a
permutation along edges without cycles is trivial, so these images are the moved generators.

## Main results

* `FarFloer.Based.Isotopy.eventually_translateShiftCounts`: the counts of a translate along a shift.
-/

open Set Function Filter Topology HeegaardFloer Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Based.Isotopy


open FloerAnalysis FloerAnalysis.Isotopy

/-- A permutation that moves only along the edges of a relation without cycles is trivial. -/
theorem eq_one_of_acyclic {α : Type*} [Finite α] {r : α → α → Prop}
    (hr : ∀ x, ¬ Relation.TransGen r x x) (σ : Equiv.Perm α)
    (hσ : ∀ x, σ x ≠ x → r x (σ x)) : σ = 1 := by
  refine Equiv.ext fun x => by_contra fun hx => hr x ?_
  have hstep : ∀ k : ℕ, Relation.TransGen r x ((σ ^ (k + 1)) x) := by
    intro k
    induction k with
    | zero => simpa using Relation.TransGen.single (hσ x hx)
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine ih.tail (hσ _ fun h => hx ?_)
      rw [← Equiv.Perm.mul_apply, ← pow_succ', pow_succ, Equiv.Perm.mul_apply] at h
      exact (σ ^ (k + 1)).injective h
  simpa [Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one] using hstep (orderOf σ - 1)

variable {D : BasedDiagram} {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- **The counts along a short shift.**  For all small waves the crossings move into given
neighbourhoods along their circles, and for paths near the complex structure every generic set
holds a family with one rigid triangle from each generator to the generator moved so. -/
theorem eventually_translateShiftCounts {r φ η₀ : ℝ} (hη₀ : 0 < η₀)
    (h : ∀ η ∈ Ioo 0 η₀, IsBandModel D ((∅ : Finset D.Surface) : Set D.Surface) Q G
      ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))])
    {U : D.Surface → Set D.Surface}
    (hU : ∀ p ∈ circleSet D.lower ∩ circleSet (bandCurve G 0), U p ∈ 𝓝 p) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : η ∈ Ioo 0 η₀,
      ∀ Δ : MultiAnalyticData (bandQuadruple (h η hη)),
      ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
        ∃ (T : D.Surface → D.Surface)
          (e : (bandQuadruple (h η hη)).Generator 0 1 ≃ (bandQuadruple (h η hη)).Generator 0 3),
          (∀ p ∈ circleSet D.lower ∩ circleSet (bandCurve G 0), T p ∈ U p) ∧
          (∀ x v, Signs.IsTranslateBy D.lower T x.1 v → v = (e x).1) ∧
          (∀ x, Signs.IsTranslateBy D.lower T x.1 (e x).1) ∧
          HS.HasTranslateTriangles ((bandQuadruple (h η hη)).curve 0)
            ((bandQuadruple (h η hη)).curve 1) ((bandQuadruple (h η hη)).curve 3) (range D.w)
            ((∅ : Finset D.Surface) : Set D.Surface) (bandTop (h η hη) 0 2).1 e ∧
          ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
            (Δ.pairData 1 3 (by decide)).IsPath J₂ → (Δ.pairData 0 3 (by decide)).IsPath J₃ →
            ∀ P, HoldsForGenericTriangleFamily (range ∘ (bandQuadruple (h η hη)).curve 0)
                (range ∘ (bandQuadruple (h η hη)).curve 1)
                (range ∘ (bandQuadruple (h η hη)).curve 3)
                Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
              ∃ K, P K ∧ ∀ x, (rigidTriangles (range ∘ (bandQuadruple (h η hη)).curve 0)
                (range ∘ (bandQuadruple (h η hη)).curve 1)
                (range ∘ (bandQuadruple (h η hη)).curve 3) D.w K
                x.1 (bandTop (h η hη) 0 2).1 (e x).1).ncard = 1 := by
  have hm := h (η₀ / 2) ⟨half_pos hη₀, half_lt_self hη₀⟩
  filter_upwards [eventually_hasTranslateTriangles (z := ((∅ : Finset D.Surface) : Set D.Surface))
      (Finset.finite_toSet _) hη₀ h subset_rfl (fun p hp => absurd hp (Finset.notMem_empty p))
      (isAdmissibleDiagram_core hm rfl (isAdmissible_bandQuadruple hm))
      (φ₁ := fun i => topAngle G 0 (Real.cos φ, -Real.sin φ) i - π) (fun i => by
        rw [sub_right_comm, Real.sin_sub_pi, sin_topAngle_sub, neg_zero]) hU,
    eventually_translateCounts hη₀ (fun p hp => absurd hp (Finset.notMem_empty p)) h]
    with η hshift hcounts hη
  obtain ⟨-, T, e₁, -, hTU, he, hH⟩ := hshift
  set M := h η hη
  set N := bandQuadruple M
  set e : N.Generator 0 1 ≃ N.Generator 0 3 := e₁
  intro Δ
  have htop : (bandTop M 0 2).1 =
      SymmetricProductSpace.mk fun k => G k (topAngle G 0 (Real.cos φ, -Real.sin φ) k - π + π, 0)
      := by
    refine congrArg SymmetricProductSpace.mk (funext fun k => ?_)
    show topPoint G 0 (η * Real.cos φ, -(η * Real.sin φ)) k = _
    rw [topPoint, topAngle_scale hη.1, sub_add_cancel]
    simp [wave]
  have he' : ∀ x : N.Generator 0 1, Signs.IsTranslateBy D.lower T x.1 (e x).1 := by
    intro x
    obtain ⟨⟨p, hp, hpx⟩, -⟩ := x.2
    exact ⟨p, hp, hpx, (he x p hp hpx).symm⟩
  have htr : HS.HasTranslateTriangles (N.curve 0) (N.curve 1) (N.curve 3) (range D.w)
      ((∅ : Finset D.Surface) : Set D.Surface) (bandTop M 0 2).1 e := by
    rw [htop]
    exact hH
  obtain ⟨O, hO, e₂, -, hcount⟩ := hcounts hη Δ
  refine ⟨O, hO, T, e, fun p hp => (hTU p hp).1,
    fun x v ⟨p, hp, hpx, hv⟩ => hv.symm.trans (he x p hp hpx).symm, he', htr,
    fun J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃ P hP => ?_⟩
  obtain ⟨K, ⟨hK, S, hS⟩, hone⟩ := hcount J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃
    (fun K => P K ∧ ∃ S, IsTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1)
      (range ∘ N.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ S K) fun S hS => by
    obtain ⟨hne, W, hW, hd, hWP⟩ := hP S hS
    exact ⟨hne, W, hW, hd, fun K hK => ⟨hWP K hK, S, K.2⟩⟩
  have : Finite (N.Generator 0 1) := (N.pair 0 1 (by decide)).finite_generator
  have hperm : e₂.trans e.symm = 1 := eq_one_of_acyclic htr.acyclic _ fun x hx => by
    obtain ⟨u, ψ, hψ, -, hu⟩ : (rigidTriangles (range ∘ N.curve 0) (range ∘ N.curve 1)
        (range ∘ N.curve 3) D.w K x.1 (bandTop M 0 2).1 (e₂ x).1).Nonempty :=
      nonempty_of_ncard_ne_zero (by rw [hone x]; exact one_ne_zero)
    obtain ⟨f, hf, hfw, hnn, -⟩ := HS.exists_nonneg_domain_of_mem_moduli Δ (i := 0) (j := 1)
      (l := 3) hS hψ hu
    refine ⟨Ne.symm hx, f, ?_, hfw, hnn⟩
    rw [Equiv.trans_apply, Equiv.apply_symm_apply]
    exact hf
  refine ⟨K, hK, fun x => ?_⟩
  have := hone x
  have hx : e.symm (e₂ x) = x := DFunLike.congr_fun hperm x
  rwa [show e₂ x = e x by rw [← hx, Equiv.apply_symm_apply, hx]] at this

end FarFloer.Based.Isotopy

end
