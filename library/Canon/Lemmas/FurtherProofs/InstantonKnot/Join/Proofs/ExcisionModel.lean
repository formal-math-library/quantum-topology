/-
The crossing of slices which belongs to an excision exists.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.CommonLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Model
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ProductLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.SurfaceCircle
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.OrientedFrame

/-!
# Excisions of slices as crossings

The two manifolds of an excision have dual lines which are constant along the collars and agree
there.  They give a dual line of the curve in the new manifold, and one over the product of the
surface with the circle.

## Main results

* `FurtherProofs.InstantonKnot.Join.IsCrossing.isLineOf`: dual lines on the new manifold.
* `FurtherProofs.InstantonKnot.Excision.exists_isModel`: every excision gives a crossing.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function Topology
open FurtherProofs.InstantonKnot.Join (IsCrossing copy far)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Lines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y]

/-- Local diffeomorphisms respect the points at which the derivative of a function is onto. -/
theorem surjective_mfderiv_comp_iff {φ : X → Y} {f : Y → ℂ} {x : X}
    (hφ : IsLocalDiffeomorphAt I J ∞ φ x) (hf : MDifferentiableAt J 𝓘(ℝ, ℂ) f (φ x)) :
    Surjective (mfderiv I 𝓘(ℝ, ℂ) (f ∘ φ) x) ↔ Surjective (mfderiv J 𝓘(ℝ, ℂ) f (φ x)) := by
  rw [mfderiv_comp x hf (hφ.mdifferentiableAt (by simp))]
  exact (hφ.mfderivToContinuousLinearEquiv (by simp)).surjective.of_comp_iff
    (mfderiv J 𝓘(ℝ, ℂ) f (φ x))

/-- Dual lines on a disjoint union. -/
theorem IsLineOf.sumElim {X' : Type*} [TopologicalSpace X'] [ChartedSpace H X'] {w : Set X}
    {w' : Set X'} {L : X → Matrix (Fin 2) (Fin 2) ℂ} {L' : X' → Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsLineOf I w L) (h' : IsLineOf I w' L') :
    IsLineOf I (Sum.inl '' w ∪ Sum.inr '' w') (Sum.elim L L') where
  contMDiff a b := by
    convert (h.contMDiff a b).sumElim (h'.contMDiff a b) using 1
    ext (x | x) <;> rfl
  exists_projectsOnto := Sum.rec h.exists_projectsOnto h'.exists_projectsOnto
  eq_zero_iff := by
    rintro (x | x)
    · simpa using h.eq_zero_iff x
    · simpa using h'.eq_zero_iff x
  surjective_mfderiv := by
    rintro (x | x) hx
    · rw [← Manifold.mfderiv_comp_inl]
      exact h.surjective_mfderiv x (by simpa using hx)
    · rw [← Manifold.mfderiv_comp_inr]
      exact h'.surjective_mfderiv x (by simpa using hx)

end Lines

/-- **Dual lines on the new manifold** of a crossing are those on the old one which are constant
along the collars. -/
theorem Join.IsCrossing.isLineOf {S Y Y' : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
    {o' : Manifold.Orientation (𝓡 3) Y'} {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}
    (h : IsCrossing oS o o' u v Ψ) {w : Set Y} {L : Y → Matrix (Fin 2) (Fin 2) ℂ}
    (hL : IsLineOf (𝓡 3) w L) {p : S → Matrix (Fin 2) (Fin 2) ℂ} {c : ℝ} (hc : 0 < c)
    (hp : ∀ s x, |x| ≤ c → L (u (.inl s, x)) = p s ∧ L (u (.inr s, x)) = p s) :
    IsLineOf (𝓡 3) (Ψ '' w) fun y => L (Ψ.symm y) := by
  have key (a b : Fin 2) := h.contMDiff_comp_symm (hL.contMDiff a b) hc (p := fun s => p s a b)
    fun s x hx => ⟨congrFun₂ (hp s x hx).1 a b, congrFun₂ (hp s x hx).2 a b⟩
  refine ⟨⟨fun a b => (key a b).1, fun y => hL.exists_projectsOnto _⟩, fun y => ?_, ?_⟩
  · rw [hL.eq_zero_iff, Ψ.image_eq_preimage_symm, mem_preimage]
  rintro _ ⟨y, hy, rfl⟩
  by_cases hy' : y ∈ range fun p => u (p, 0)
  · have h1 (e : S → S ⊕ S) (he : ∀ s x, |x| ≤ c → L (u (e s, x)) = p s)
        (he' : ∀ s x, |x| ≤ c → L (Ψ.symm (v (e s, x))) 0 1 = p s 0 1)
        (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : S × ℝ => u (e p.1, p.2))
        (hv : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : S × ℝ => v (e p.1, p.2))
        (s : S) (hs : u (e s, 0) ∈ w) :
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y => L (Ψ.symm y) 0 1) (v (e s, 0))) := by
      have h2 : (fun p : S × ℝ => L (Ψ.symm (v (e p.1, p.2))) 0 1) =ᶠ[𝓝 (s, 0)]
          fun p => L (u (e p.1, p.2)) 0 1 := by
        filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.eventually_lt_const
          (show |((s, 0) : S × ℝ).2| < c by simpa using hc)] with q hq
        exact (he' _ _ (le_of_lt hq)).trans (congrFun₂ (he _ _ (le_of_lt hq)).symm 0 1)
      refine (surjective_mfderiv_comp_iff (hv (s, 0))
        ((key 0 1).1.mdifferentiableAt (by simp))).1 ?_
      exact Eq.subst (motive := fun L => Surjective (L : _ → _)) (congrArg _ h2.mfderiv_eq.symm)
        ((surjective_mfderiv_comp_iff (hu (s, 0)) ((hL.contMDiff 0 1).mdifferentiableAt
          (by simp))).2 (hL.surjective_mfderiv _ hs))
    obtain ⟨q, rfl⟩ := hy'
    rw [h.isReglued.apply_of_nonpos q 0 le_rfl]
    rcases q with s | s
    · exact h1 .inl (fun s x hx => (hp s x hx).1) (fun s x hx => ((key 0 1).2 s x hx).1)
        h.source_inl h.target_inl s hy
    · exact h1 .inr (fun s x hx => (hp s x hx).2) (fun s x hx => ((key 0 1).2 s x hx).2)
        h.source_inr h.target_inr s hy
  · have h1 := h.isLocalDiffeomorphAt_symm ((h.isReglued.apply_mem_iff y).not.2 hy')
    refine (surjective_mfderiv_comp_iff h1 ((hL.contMDiff 0 1).mdifferentiableAt (by simp))).2 ?_
    rw [Ψ.symm_apply_apply]
    exact hL.surjective_mfderiv y hy

namespace Excision

/-- **Every excision gives a crossing of slices.** -/
theorem exists_isModel {A P B : FloerSlice} (E : Excision A.marked P.marked B.marked)
    (L : OperatorLaws) : ∃ C e, E.IsModel C e := by
  have := E.connectedSpace
  have := E.isClosedEmbedding_left.compactSpace
  have := E.isClosedEmbedding_left.isEmbedding.t2Space
  obtain ⟨oS, hO⟩ := E.exists_isCrossing
  obtain ⟨P₁, P₂, p, h1, h2, hp⟩ := E.exists_isLineOf far
  obtain ⟨F, hF, -⟩ := E.exists_preimage_eq_prod
  have hi : Injective fun s : E.S => E.left (s, 0) := E.isClosedEmbedding_left.injective
  have hF' : (fun s => E.left (s, 0)) '' F = A.marked.curve ∩ {y | E.dualLeft y = 1} := by
    have hw (s : E.S) : E.left (s, 0) ∈ A.marked.curve ↔ s ∈ F := by
      rw [← mem_preimage, hF]
      exact and_iff_left trivial
    ext y
    refine ⟨fun ⟨s, hs, hy⟩ => hy ▸ ⟨(hw s).2 hs, (E.isDual_left.eq_one_iff _).2 ⟨s, rfl⟩⟩,
      fun ⟨hy, h⟩ => ?_⟩
    obtain ⟨s, rfl⟩ := (E.isDual_left.eq_one_iff y).1 h
    exact ⟨s, (hw s).1 hy, rfl⟩
  have hodd := E.isOddSurface_left.odd_ncard
  rw [← hF', ncard_image_of_injective _ hi] at hodd
  have hS : Surface.IsOfType E.S E.genus 0 0 :=
    Surface.IsOfType.of_homeomorph E.isOddSurface_left.isOfType
      (E.isClosedEmbedding_left.isEmbedding.toHomeomorph.trans
        (.setCongr (ext fun y => (E.isDual_left.eq_one_iff y).symm))).symm
  obtain ⟨K, q, hq, hK, hKc, hKg, -⟩ :=
    exists_isProductOf oS hS (finite_of_ncard_ne_zero hodd.pos.ne') hodd
  obtain ⟨b, ⟨d⟩⟩ := L.exists_data K
  obtain ⟨ε, hε⟩ := L.exists_isParity d
  obtain ⟨e, he⟩ := Join.exists_homeomorph_prod_circle hq
  obtain ⟨Q, hQ, hQq⟩ := h1.exists_product E.isCrossGluing.isLocalDiffeomorph_left hF hq
  rw [← hKc] at hQ
  have hQe : Q = fun y => p (e y).1 := funext fun y => by
    obtain ⟨⟨s, t⟩, rfl⟩ := hq.surjective y
    rw [hQq, he]
    exact (hp s 0 (abs_zero.trans_le (Real.exp_pos _).le)).1
  have hB := hO.isLineOf (h1.sumElim h2) (Real.exp_pos _) hp
  rw [← E.curve_eq] at hB
  have h4 : univ ×ˢ Ico (0 : ℝ) 1 = {a : E.S × ℝ | a.2 ∈ Ico (0 : ℝ) (0 + 1)} := by
    ext a
    simp
  let C : SliceCrossing (Sum.elim (fun _ : Unit => A) fun _ : Unit => P) fun _ : Unit => B :=
    { Surface := E.S
      Source := A.Space ⊕ P.Space
      Target := B.Space
      surfaceOrientation := oS
      sourceOrientation := A.marked.orientation.sum P.marked.orientation
      targetOrientation := B.marked.orientation
      collar := _
      collar' := _
      glue := E.glue
      isCrossing := hO
      slice := Sum.rec (fun _ => Sum.inl) fun _ => Sum.inr
      slice' := fun _ => id
      isDivision :=
        { isLocalDiffeomorph := Sum.rec (fun _ x => isLocalDiffeomorphAt_inl x) fun _ x =>
            isLocalDiffeomorphAt_inr x
          preserves := Sum.rec (fun _ => Manifold.Orientation.preserves_inl _ _) fun _ =>
            Manifold.Orientation.preserves_inr _ _
          bijective := by
            refine ⟨?_, ?_⟩
            · rintro ⟨_ | _, x⟩ ⟨_ | _, y⟩ h
              · exact congrArg _ (Sum.inl_injective h)
              · exact (Sum.inl_ne_inr h).elim
              · exact (Sum.inr_ne_inl h).elim
              · exact congrArg _ (Sum.inr_injective h)
            · rintro (x | x)
              · exact ⟨⟨.inl (), x⟩, rfl⟩
              · exact ⟨⟨.inr (), x⟩, rfl⟩ }
      isDivision' := ⟨fun _ => (Diffeomorph.refl (𝓡 3) B.Space ∞).isLocalDiffeomorph,
        fun _ => B.marked.orientation.preservesAt_id, fun p q h => Sigma.ext rfl (heq_of_eq h),
        fun y => ⟨⟨(), y⟩, rfl⟩⟩
      line := Sum.elim P₁ P₂
      surfaceLine := p
      isLineField := (h1.sumElim h2).toIsLineField
      line_collar := Bool.rec (fun s x hx => (hp s x hx).2) fun s x hx => (hp s x hx).1
      isOfLine := Sum.rec (fun _ => A.isOfLine h1) fun _ => P.isOfLine h2
      isOfLine' := fun _ => B.isOfLine hB
      product := .ofData d hε (SurgeryFrame.nonempty_orientedFrame _)
      productMap := q
      isMappingTorusMap := hq
      productEquiv := e
      productEquiv_apply := he
      isOfLine_product := hQe ▸ (FloerSlice.ofData d hε _).isOfLine hQ }
  refine ⟨C, .refl E.S, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => rfl, fun _ => rfl, K.surface, ⟨hKg.toIsCircleMap, hK⟩, hKg, q,
    hq.isLocalDiffeomorph, hq.apply_apply_add_one, ⟨mapsTo_univ _ _, h4 ▸
      hq.isPresentation.injOn_Ico 0, h4 ▸ (hq.isPresentation.image_Ico 0).ge⟩, hK⟩⟩

end Excision

end FurtherProofs.InstantonKnot
