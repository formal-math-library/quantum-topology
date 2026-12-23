/-
Dual classes of embedded circles and the skew symmetry of their degrees.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerAnalysis.ISO.IsotopyCurves
import Canon.Lemmas.FloerAnalysis.ISO.Subdivision
import Canon.Lemmas.KnotFloer.GenusDetection.DualMaps
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.IntersectionSymmetry

/-!
# Dual classes of embedded circles

An embedded circle `γ` of a compact Riemann surface has a class of maps to the circle whose
degree along every embedded circle crossing it transversally is the intersection number of `γ`
with that circle.  As every embedded circle has homotopic translates transverse to given ones,
these degrees form a skew symmetric pairing of all embedded circles: the intersection pairing of
their homology classes, read without homology.

## Main results

* `FloerTheory.AbsoluteGrading.exists_translate_transverse`: homotopic transverse translates.
* `FloerTheory.AbsoluteGrading.exists_isDualClass`: dual classes exist.
* `FloerTheory.AbsoluteGrading.IsDualClass.degree_eq_neg`: the skew symmetry, without transversality.
* `FloerTheory.AbsoluteGrading.IsDualClass.degree_self`: a circle has degree zero on its dual class.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A smoothly embedded circle as a continuous map. -/
abbrev circleMap {γ : Circle → S} (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) :
    C(Circle, S) :=
  ⟨γ, hγ.isEmbedding.continuous⟩

/-- The class `u` of maps to the circle is dual to the circle `γ`: along every embedded circle
crossing `γ` transversally its degree is the intersection number of `γ` with that circle. -/
def IsDualClass (γ : Circle → S) (u : Bruschlinsky.H1 S) : Prop :=
  ∀ δ (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ),
    (∀ s t, γ s = δ t → crossingSign γ δ s t ≠ 0) →
      Bruschlinsky.degree (circleMap hδ) u = algebraicIntersection γ δ

/-- **Transverse translates.**  An embedded circle is homotopic to one crossing finitely many
given embedded circles transversally. -/
theorem exists_translate_transverse [CompactSpace S] {N : ℕ} {g : Fin N → Circle → S}
    (hg : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (g j)) {δ : Circle → S}
    (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ) :
    ∃ δ' : Circle → S, ∃ hδ' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ',
      (circleMap hδ).Homotopic (circleMap hδ') ∧
        ∀ j s t, g j s = δ' t → crossingSign (g j) δ' s t ≠ 0 := by
  obtain ⟨c, hc, hper, h0, hsys, htr⟩ := Isotopy.exists_transverse_translate
    (K := (∅ : Set S)) isClosed_empty (n := Unit) (α := fun j => g j ∘ Circle.exp)
    (fun j => ((hg j).comp_circleExp (by simp)).1)
    (Isotopy.isCircleSystem_comp_exp (c := fun _ : Unit => δ) (fun _ => hδ)
      Subsingleton.pairwise fun _ => disjoint_empty _)
  have h1 := hsys 1 ⟨zero_le_one, le_rfl⟩
  have hper' : ∀ t, Periodic (fun θ => c () (t, θ)) (2 * π) := fun t θ => hper () t θ
  have hδ' := h1.isSmoothEmbedding_circleDescent ()
  refine ⟨_, hδ', ?_, fun j s t h => ?_⟩
  · have hq : IsOpenQuotientMap Circle.exp :=
      ⟨Circle.exp_surjective, Circle.exp.continuous,
        Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩
    refine ⟨⟨⟨fun p => Manifold.circleDescent (fun θ => c () ((p.1 : ℝ), θ)) p.2, ?_⟩,
      fun z => ?_, fun z => rfl⟩⟩
    · refine ((IsOpenQuotientMap.id (X := unitInterval)).prodMap hq).isQuotientMap.continuous_iff.2 ?_
      refine ((hc ()).continuous.comp (f := fun p : unitInterval × ℝ => ((p.1 : ℝ), p.2))
        (by fun_prop)).congr fun p => ?_
      exact (Manifold.circleDescent_exp (hper' _) p.2).symm
    · obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      show Manifold.circleDescent (fun θ => c () ((0 : ℝ), θ)) (Circle.exp θ) = δ (Circle.exp θ)
      rw [Manifold.circleDescent_exp (hper' 0)]
      exact h0 () θ
  · obtain ⟨σ, rfl⟩ := Circle.exp_surjective s
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
    have e1 : Manifold.circleDescent (g j ∘ Circle.exp) = g j :=
      Manifold.circleDescent_comp_exp (g j)
    have hα : Isotopy.IsCircleSystem ∅ fun _ : Unit => g j ∘ Circle.exp :=
      Isotopy.isCircleSystem_comp_exp (fun _ => hg j) Subsingleton.pairwise fun _ => disjoint_empty _
    have htr' : Isotopy.IsTransverse (fun _ : Unit => g j ∘ Circle.exp)
        (fun (i : Unit) θ => c i (1, θ)) := fun _ i σ θ h => htr j i σ θ h
    have key := htr'.velocity_circleDescent hα h1 () () (Circle.exp σ) (Circle.exp θ) (by
      rw [e1]; exact h)
    simp only [e1] at key
    intro h'
    rcases lt_or_gt_of_ne key with h | h
    · rw [crossingSign, sign_neg h] at h'; simp at h'
    · rw [crossingSign, sign_pos h] at h'; simp at h'

/-- **Dual classes exist.** -/
theorem exists_isDualClass [CompactSpace S] {γ : Circle → S}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) :
    ∃ u, IsDualClass γ u ∧ Bruschlinsky.degree (circleMap hγ) u = 0 := by
  obtain ⟨u, -, hself, -, hdeg⟩ := GenusDetection.exists_dualMaps (c := fun _ : Fin 1 => γ)
    (fun _ => hγ) Subsingleton.pairwise
  refine ⟨Bruschlinsky.cls (u 0), fun δ hδ htr => ?_, hself 0 0⟩
  rw [Bruschlinsky.degree_cls]
  have hfγ := Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => γ) (fun _ => hγ)
    Subsingleton.pairwise
  have hfδ := Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => δ) (fun _ => hδ)
    Subsingleton.pairwise
  have hfin : {p : Circle × Circle | γ p.1 = δ p.2}.Finite :=
    finite_crossings hfγ hfδ (fun _ _ s t e h0 => htr s t e (by simp [crossingSign, h0])) 0 0
  let P : Finset Circle := (hfin.image Prod.snd).toFinset
  have hP : ∀ v, v ∈ P ↔ δ v ∈ range γ := fun v => by
    simp only [P, Set.Finite.mem_toFinset, mem_image, mem_range]
    exact ⟨fun ⟨p, hp, e⟩ => ⟨p.1, e ▸ hp⟩, fun ⟨s, hs⟩ => ⟨(s, v), hs, rfl⟩⟩
  let σ : Circle → Circle := fun v => Function.invFun γ (δ v)
  have hσ : ∀ v ∈ P, γ (σ v) = δ v := fun v hv => Function.invFun_eq ((hP v).1 hv)
  have hne : ∀ v ∈ P, (conj (velocity γ (σ v)) * velocity δ v).im ≠ 0 := fun v hv h0 =>
    htr _ _ (hσ v hv) (by simp [crossingSign, h0])
  rw [hdeg 0 (circleMap hδ) (((hδ.comp_circleExp (by simp)).1).of_le (by simp)) P σ
    (fun v => (hP v).symm) (fun v hv => ⟨hσ v hv, hne v hv⟩), algebraicIntersection,
    finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_nbij' (fun v => (σ v, v)) Prod.snd (fun v hv => by simp [hσ v hv])
    (fun p hp => (hP _).2 ⟨p.1, by simpa using hp⟩) (fun v _ => rfl) (fun p hp => ?_)
    fun v hv => ?_
  · have hp' : γ p.1 = δ p.2 := by simpa using hp
    refine Prod.ext (hγ.isEmbedding.injective ?_) rfl
    exact (hσ p.2 ((hP _).2 ⟨p.1, hp'⟩)).trans hp'.symm
  · rw [ClassMaslov.lineSign_eq]
    rcases lt_or_gt_of_ne (hne v hv) with h | h
    · simp only [circleMap, ContinuousMap.coe_mk, if_neg (not_lt.2 h.le), crossingSign, sign_neg h]
      rfl
    · simp only [circleMap, ContinuousMap.coe_mk, if_pos h, crossingSign, sign_pos h]
      rfl

/-- **Skew symmetry.**  Two embedded circles, transverse or not, have opposite degrees on the dual
classes of one another. -/
theorem IsDualClass.degree_eq_neg [CompactSpace S] {γ δ : Circle → S} {u v : Bruschlinsky.H1 S}
    (hu : IsDualClass γ u) (hv : IsDualClass δ v)
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ) :
    Bruschlinsky.degree (circleMap hδ) u = -Bruschlinsky.degree (circleMap hγ) v := by
  obtain ⟨δ', hδ', hhδ, htδ⟩ := exists_translate_transverse (g := fun _ : Fin 1 => γ)
    (fun _ => hγ) hδ
  obtain ⟨γ', hγ', hhγ, htγ⟩ := exists_translate_transverse (g := ![δ, δ'])
    (Fin.forall_fin_two.2 ⟨hδ, hδ'⟩) hγ
  obtain ⟨v', hv', -⟩ := exists_isDualClass hδ'
  obtain ⟨u', hu', -⟩ := exists_isDualClass hγ'
  have hswap : ∀ {α β : Circle → S}, (∀ s t, α s = β t → crossingSign α β s t ≠ 0) →
      ∀ s t, β s = α t → crossingSign β α s t ≠ 0 := fun h s t e h0 => h t s e.symm (by
    rw [Reflection.crossingSign_swap, h0, neg_zero])
  have t₁ : ∀ s t, δ s = γ' t → crossingSign δ γ' s t ≠ 0 := htγ 0
  have t₂ : ∀ s t, δ' s = γ' t → crossingSign δ' γ' s t ≠ 0 := htγ 1
  -- the circle `γ` against the translate of `δ`
  rw [Bruschlinsky.degree_eq_of_homotopic hhδ u, hu δ' hδ' (htδ 0),
    ← neg_eq_iff_eq_neg, ← algebraicIntersection_swap, ← hv' γ hγ (hswap (htδ 0)),
    Bruschlinsky.degree_eq_of_homotopic hhγ v', hv' γ' hγ' t₂, algebraicIntersection_swap,
    ← hu' δ' hδ' (hswap t₂), ← Bruschlinsky.degree_eq_of_homotopic hhδ u', hu' δ hδ (hswap t₁),
    ← algebraicIntersection_swap, ← hv γ' hγ' t₁, Bruschlinsky.degree_eq_of_homotopic hhγ v]

/-- An embedded circle has degree zero on each of its dual classes. -/
theorem IsDualClass.degree_self [CompactSpace S] {γ : Circle → S} {u : Bruschlinsky.H1 S}
    (hu : IsDualClass γ u) (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) :
    Bruschlinsky.degree (circleMap hγ) u = 0 := by
  have h := hu.degree_eq_neg hu hγ hγ
  omega

end FloerTheory.AbsoluteGrading
