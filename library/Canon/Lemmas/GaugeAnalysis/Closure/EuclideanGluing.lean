/-
Two manifolds without boundary glued along open subsets, charted over Euclidean space.
-/
import Canon.Lemmas.Manifold.EuclideanModel
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.OverVectorSpace

/-!
# Gluing along open subsets, over Euclidean space

Two manifolds without boundary of dimension `n`, over any models, glued by a map that is an
injective local diffeomorphism on an open subset, form a manifold over `ℝⁿ` if the ends of the
open subset are separated.  Orientations that the map carries to one another give an orientation
of the glued manifold.

## Main results

* `GaugeAnalysis.Closure.exists_euclideanCopy`: one manifold without boundary, over `ℝⁿ`.
* `GaugeAnalysis.Closure.exists_euclideanGluing`: the glued manifold.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.Closure

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}

/-- A manifold without boundary of dimension `n` is diffeomorphic to one over `ℝⁿ`. -/
theorem exists_euclideanCopy (hn : Module.finrank ℝ E = n) (A : Type) [TopologicalSpace A]
    [ChartedSpace H A] [IsManifold I ∞ A] [BoundarylessManifold I A] :
    ∃ (A' : Type) (_ : TopologicalSpace A') (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) A')
      (_ : IsManifold (𝓡 n) ∞ A'), Nonempty (A ≃ₘ⟮I, 𝓡 n⟯ A') := by
  obtain ⟨A', i₁, i₂, i₃, ⟨e⟩⟩ := Manifold.exists_diffeomorph_euclideanSpace 𝓘(ℝ, E) hn ∞
    (Manifold.OverVectorSpace I A)
  exact ⟨A', i₁, i₂, i₃, ⟨(Manifold.OverVectorSpace.diffeomorph I A ∞).trans e⟩⟩

/-- **Two manifolds glued along open subsets.**  The points `x` of `U` are identified with their
images `σ x`; both manifolds become open subsets of the glued one, which is oriented if they are
and `σ` preserves orientation. -/
theorem exists_euclideanGluing (hE : Module.finrank ℝ E = n) (hE' : Module.finrank ℝ E' = n)
    {A : Type} [TopologicalSpace A] [T2Space A] [ChartedSpace H A] [IsManifold I ∞ A]
    [BoundarylessManifold I A]
    {B : Type} [TopologicalSpace B] [T2Space B] [Nonempty B] [ChartedSpace H' B]
    [IsManifold J ∞ B] [BoundarylessManifold J B]
    (U : TopologicalSpace.Opens B) (σ : U → A) (hinj : Injective σ)
    (hσ : IsLocalDiffeomorph J I ∞ σ)
    (hsep : ∀ a b, a ∉ range σ → b ∉ U → ∃ (P : Set A) (Q : Set B), IsOpen P ∧ IsOpen Q ∧ a ∈ P ∧
      b ∈ Q ∧ ∀ x : U, (x : B) ∈ Q → σ x ∉ P) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) W)
      (_ : IsManifold (𝓡 n) ∞ W) (_ : T2Space W) (ja : A → W) (jb : B → W),
      IsOpenEmbedding ja ∧ IsOpenEmbedding jb ∧
      IsLocalDiffeomorph I (𝓡 n) ∞ ja ∧ IsLocalDiffeomorph J (𝓡 n) ∞ jb ∧
      range ja ∪ range jb = univ ∧ (∀ a b, ja a = jb b ↔ ∃ h : b ∈ U, σ ⟨b, h⟩ = a) ∧
      ∀ (oA : Manifold.Orientation I A) (oB : Manifold.Orientation J B),
        (oB.restrictOpens U).Preserves oA σ →
          ∃ oW : Manifold.Orientation (𝓡 n) W, oA.Preserves oW ja ∧ oB.Preserves oW jb := by
  obtain ⟨A', _, _, _, ⟨eA⟩⟩ := exists_euclideanCopy (I := I) hE A
  obtain ⟨B', _, _, _, ⟨eB⟩⟩ := exists_euclideanCopy (I := J) hE' B
  have : Nonempty B' := ⟨eB (Classical.arbitrary B)⟩
  have : T2Space A' := eA.toHomeomorph.t2Space
  have : T2Space B' := eB.toHomeomorph.t2Space
  rcases isEmpty_or_nonempty A with hA | hA
  · refine ⟨B', inferInstance, inferInstance, inferInstance, inferInstance, isEmptyElim, eB,
      ?_, eB.toHomeomorph.isOpenEmbedding, isEmptyElim, eB.isLocalDiffeomorph, ?_, isEmptyElim, ?_⟩
    · exact IsOpenEmbedding.of_isEmpty _
    · exact eq_univ_of_forall fun y => Or.inr ⟨eB.symm y, eB.apply_symm_apply y⟩
    · intro oA oB _
      obtain ⟨oW, hoW, -⟩ := Manifold.Orientation.existsUnique_preserves (I := 𝓡 n) oB
        (eB.symm.contMDiff.of_le (by simp)) fun y =>
          (eB.symm.isLocalDiffeomorph y).bijective_mfderiv (by simp)
      exact ⟨oW, isEmptyElim,
        Manifold.Orientation.Preserves.diffeomorph_symm (f := eB.symm) hoW⟩
  have : Nonempty A' := ⟨eA (Classical.arbitrary A)⟩
  let τ : A → B := extend σ Subtype.val fun _ => Classical.arbitrary B
  have hτσ : ∀ x : U, τ (σ x) = x := fun x => hinj.extend_apply _ _ x
  let τ' : A' → B' := fun a => eB (τ (eA.symm a))
  let V' : TopologicalSpace.Opens A' :=
    ⟨eA.symm ⁻¹' range σ, hσ.isOpen_range.preimage eA.symm.continuous⟩
  have hinj' : InjOn τ' V' := by
    intro x hx y hy h
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    refine eA.symm.injective (hu.symm.trans (Eq.trans (congrArg σ (Subtype.ext ?_)) hv))
    exact ((hτσ u).symm.trans (congrArg τ hu)).trans
      ((eB.injective h).trans (((congrArg τ hv).symm).trans (hτσ v)))
  have hτ' : ∀ x ∈ V', IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ τ' x := by
    rintro x ⟨u, hu⟩
    refine (eA.symm.isLocalDiffeomorph x).comp _ _ (g := eB ∘ τ) ?_
    rw [← hu]
    refine IsLocalDiffeomorphAt.comp _ _ ?_ (eB.isLocalDiffeomorph _)
    exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hσ u)
      (Manifold.isLocalDiffeomorph_subtype_val U u) (Eventually.of_forall hτσ)
  obtain ⟨D, hDU, hDV, hDσ, hD⟩ :=
    Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt V' τ' hinj' hτ'
  have key : ∀ a b, (eA a ∈ D.U ∧ D.σ (eA a) = eB b) ↔ ∃ h : b ∈ U, σ ⟨b, h⟩ = a := by
    intro a b
    rw [hDU, hDσ]
    show eA.symm (eA a) ∈ range σ ∧ eB (τ (eA.symm (eA a))) = eB b ↔ _
    rw [eA.symm_apply_apply]
    constructor
    · rintro ⟨⟨u, rfl⟩, h⟩
      obtain rfl : (u : B) = b := (hτσ u).symm.trans (eB.injective h)
      exact ⟨u.2, rfl⟩
    · rintro ⟨hb, rfl⟩
      exact ⟨mem_range_self _, congrArg eB (hτσ ⟨b, hb⟩)⟩
  have hT : T2Space D.Space := D.t2Space fun a b ha hb => by
    have ha' : eA.symm a ∉ range σ := fun h => ha (hDU.symm ▸ h)
    have hb' : eB.symm b ∉ U := fun h => hb (by
      rw [← SetLike.mem_coe, hDV]
      refine ⟨eA (σ ⟨_, h⟩), show eA.symm _ ∈ range σ by rw [eA.symm_apply_apply]; simp, ?_⟩
      show eB (τ (eA.symm (eA _))) = b
      rw [eA.symm_apply_apply, hτσ, eB.apply_symm_apply])
    obtain ⟨P, Q, hP, hQ, haP, hbQ, hPQ⟩ := hsep (eA.symm a) (eB.symm b) ha' hb'
    refine ⟨eA.symm ⁻¹' P, eB.symm ⁻¹' Q, hP.preimage eA.symm.continuous,
      hQ.preimage eB.symm.continuous, haP, hbQ, fun x hx hxU => ?_⟩
    have hxV : x ∈ V' := hDU ▸ hxU
    obtain ⟨u, hu⟩ := hxV
    show eB.symm (D.σ x) ∉ Q
    intro hq
    refine hPQ u ?_ (hu ▸ hx)
    rw [hDσ] at hq
    show (u : B) ∈ Q
    simpa [τ', ← hu, hτσ] using hq
  refine ⟨D.Space, inferInstance, inferInstance, D.isManifold hD, hT, D.inl ∘ eA, D.inr ∘ eB,
    D.isOpenEmbedding_inl.comp eA.toHomeomorph.isOpenEmbedding,
    D.isOpenEmbedding_inr.comp eB.toHomeomorph.isOpenEmbedding,
    fun a => (eA.isLocalDiffeomorph a).comp (𝓡 n) _
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD _),
    fun b => (eB.isLocalDiffeomorph b).comp (𝓡 n) _
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD _), ?_, fun a b => ?_, ?_⟩
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨x | y, rfl⟩ := D.surjective_proj p
    · exact Or.inl ⟨eA.symm x, congrArg D.inl (eA.apply_symm_apply x)⟩
    · exact Or.inr ⟨eB.symm y, congrArg D.inr (eB.apply_symm_apply y)⟩
  · exact D.inl_eq_inr_iff.trans (key a b)
  · intro oA oB hor
    obtain ⟨oA', hA', -⟩ := Manifold.Orientation.existsUnique_preserves (I := 𝓡 n) oA
      (eA.symm.contMDiff.of_le (by simp)) fun y =>
        (eA.symm.isLocalDiffeomorph y).bijective_mfderiv (by simp)
    obtain ⟨oB', hB', -⟩ := Manifold.Orientation.existsUnique_preserves (I := 𝓡 n) oB
      (eB.symm.contMDiff.of_le (by simp)) fun y =>
        (eB.symm.isLocalDiffeomorph y).bijective_mfderiv (by simp)
    have hA : oA.Preserves oA' eA :=
      Manifold.Orientation.Preserves.diffeomorph_symm (f := eA.symm) hA'
    have hB : oB.Preserves oB' eB :=
      Manifold.Orientation.Preserves.diffeomorph_symm (f := eB.symm) hB'
    have hτo : ∀ x ∈ D.U, oA'.PreservesAt oB' D.σ x := by
      intro x hx
      have hxV : x ∈ V' := hDU ▸ hx
      obtain ⟨u, hu⟩ := hxV
      rw [hDσ]
      obtain rfl : eA (σ u) = x := by rw [hu, eA.apply_symm_apply]
      have hd1 : MDifferentiableAt J (𝓡 n) (eA ∘ σ) u :=
        (eA.contMDiff.comp hσ.contMDiff).mdifferentiableAt (by simp)
      refine Manifold.Orientation.PreservesAt.of_comp_right (j := eA ∘ σ) (w := u)
        ((hA _).comp (hor u) (eA.mdifferentiable (by simp) _)
          (hσ.contMDiff.mdifferentiableAt (by simp))) ?_
        ((hτ' _ (show eA.symm (eA (σ u)) ∈ range σ by simp)).contMDiffAt.mdifferentiableAt
          (by simp)) hd1
      refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
        ((hB _).comp (oB.restrictOpens_preserves U u) (eB.mdifferentiable (by simp) _)
          ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))) ?_
      exact Eventually.of_forall fun z => by
        show eB z = eB (τ (eA.symm (eA (σ z))))
        rw [eA.symm_apply_apply, hτσ]
    have := D.isManifold hD
    obtain ⟨oW, hl, hr⟩ := D.exists_orientation
      (⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩)
      oA' oB' hτo
    refine ⟨oW, fun a => ?_, fun b => ?_⟩
    · exact (hl _).comp (hA a) ((Manifold.OpenGluing.contMDiff_inl hD).mdifferentiableAt (by simp))
        (eA.mdifferentiable (by simp) _)
    · exact (hr _).comp (hB b) ((Manifold.OpenGluing.contMDiff_inr hD).mdifferentiableAt (by simp))
        (eB.mdifferentiable (by simp) _)

end GaugeAnalysis.Closure
