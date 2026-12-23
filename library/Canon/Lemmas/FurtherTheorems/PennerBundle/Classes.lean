/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.PtolemyRepresentation.MappingClass
import Canon.Lemmas.FurtherTheorems.PennerBundle.Ends
import Canon.Lemmas.FurtherTheorems.PennerBundle.Rescale
import Canon.Teichmuller.PositiveDiffeomorphism

/-!
# Lambda lengths of the arcs of an ideal triangulation up to isotopy

Isotopic arcs have the same ends, so the positive functions of the punctures act on the lambda
lengths of the classes of the edges.  The change of lambda lengths between two triangulations is a
real-analytic diffeomorphism, and a flip gives a Ptolemy move.

## Main results

* `FurtherTheorems.PennerBundle.eq_or_swap_of_mk_eq`: the ends of an arc up to isotopy.
* `FurtherTheorems.PennerBundle.lambdaCoord_rescale`: the fibre action on the classes of the edges.
* `FurtherTheorems.PennerBundle.exists_changeMap`: the change of lambda lengths.
* `FurtherTheorems.PennerBundle.isPtolemyMove_iff`: the graph of a flip.
* `FurtherTheorems.PennerBundle.mapWeights_lambdaPoint`: homeomorphisms carry lambda lengths along.
-/

open Topology Filter Set Teichmuller Surface
open Teichmuller.DecoratedSpace (HasLambdaCoordinates HasPtolemyRelation lambdaCoord lambdaPoint
  lambdaValue coe_lambdaCoord)
open FurtherTheory.PtolemyRepresentation (mapWeights)

namespace FurtherTheorems.PennerBundle

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
  {σ τ : Set (IsotopyClass S)}

/-- **The ends of an arc up to isotopy**: isotopic arcs run between the same two punctures. -/
theorem eq_or_swap_of_mk_eq (hS : IsPuncturedSurface ι g n) {a b : C(ℝ, S)} (ha : IsEmbedding a)
    (hb : IsEmbedding b) (h : IsotopyClass.mk (range a) = IsotopyClass.mk (range b))
    {q₀ q₁ p₀ p₁ : Puncture ι} (hq₀ : Tendsto (fun t => ι (a t)) atBot (𝓝 q₀.1))
    (hq₁ : Tendsto (fun t => ι (a t)) atTop (𝓝 q₁.1))
    (hp₀ : Tendsto (fun t => ι (b t)) atBot (𝓝 p₀.1))
    (hp₁ : Tendsto (fun t => ι (b t)) atTop (𝓝 p₁.1)) :
    p₀ = q₀ ∧ p₁ = q₁ ∨ p₀ = q₁ ∧ p₁ = q₀ := by
  have : T2Space Sbar := hS.1.t2Space
  obtain ⟨k, hk, hka⟩ := IsotopyClass.isotopicArcs_of_mk_eq h
  have hlim : ∀ {l : Filter ℝ} {q : Puncture ι}, Tendsto (fun t => ι (a t)) l (𝓝 q.1) →
      Tendsto (fun t => ι (k (a t))) l (𝓝 q.1) := fun {l q} hq => by
    have := DecoratedSpace.tendsto_punctureMap hS k q
    rw [DecoratedSpace.punctureMap_eq_self hS hk] at this
    exact this.comp (tendsto_comap_iff.2 hq)
  have hr : range b = range (⟨k ∘ a, k.continuous.comp a.continuous⟩ : C(ℝ, S)) := by
    rw [← hka]
    exact (range_comp k a).symm
  simp only [Subtype.ext_iff]
  exact DecoratedSpace.eq_or_swap_of_ends (k.isEmbedding.comp ha) hb hr (hlim hq₀) (hlim hq₁)
    hp₀ hp₁

/-- **The fibre action on the classes of the edges**: the class of an arc with ends `q₀` and `q₁`
has its lambda length multiplied by `f q₀ * f q₁`. -/
theorem lambdaCoord_rescale (hS : IsPuncturedSurface ι g n)
    (hτ : IsotopyClass.IsIdealTriangulation τ) (f : Puncture ι → {r : ℝ // 0 < r})
    (x : DecoratedSpace ι) {a : C(ℝ, S)} (ha : IsEmbedding a) {q₀ q₁ : Puncture ι}
    (h₀ : Tendsto (fun t => ι (a t)) atBot (𝓝 q₀.1))
    (h₁ : Tendsto (fun t => ι (a t)) atTop (𝓝 q₁.1)) (hc : IsotopyClass.mk (range a) ∈ τ) :
    lambdaCoord τ (rescale f x) ⟨_, hc⟩ = f q₀ * f q₁ * lambdaCoord τ x ⟨_, hc⟩ := by
  obtain ⟨F, E, T, rfl⟩ := hτ
  obtain ⟨e, he⟩ := id hc
  obtain ⟨k, hk, hka⟩ := IsotopyClass.isotopicArcs_of_mk_eq he
  have hδ := (((exists_homeomorph_lambdaLength hS T).2.1 x e).1).map_image hS k
  rw [hka, DecoratedSpace.map_eq_of_isotopicB hS hk, DecoratedSpace.map_refl hS] at hδ
  refine Subtype.ext ?_
  rw [coe_lambdaCoord hS, Positive.val_mul, coe_lambdaCoord hS]
  exact lambdaLength_rescale hS f ha h₀ h₁ hδ

/-- A triangulation labelled by the classes of its edges. -/
theorem isIdealTriangulation_of_edgeSet {F : Type} [Finite τ] (T : IdealTriangulation S F τ)
    (hT : ∀ c : τ, IsotopyClass.mk (T.edgeSet c) = c) : IsotopyClass.IsIdealTriangulation τ := by
  obtain ⟨N, ⟨ε⟩⟩ := Finite.exists_equiv_fin τ
  refine ⟨F, Fin N, T.reindexBoth (Equiv.refl F) ε.symm, ?_⟩
  simp only [IdealTriangulation.reindexBoth_edgeSet, hT]
  exact (Subtype.range_coe.symm.trans (ε.symm.surjective.range_comp Subtype.val).symm :)

/-- Lambda lengths are coordinates. -/
theorem hasLambdaCoordinates (hS : IsPuncturedSurface ι g n) : HasLambdaCoordinates ι :=
  fun F E T => by
    obtain ⟨hfin, -, -, Φ, hΦ⟩ := exists_homeomorph_lambdaLength hS T
    refine ⟨hfin, ?_⟩
    convert Φ.bijective using 1
    exact funext fun h => funext fun e => Subtype.ext (hΦ h e).symm

/-- Lambda lengths obey Ptolemy's relation. -/
theorem hasPtolemyRelation (hS : IsPuncturedSurface ι g n) : HasPtolemyRelation ι :=
  fun _ _ _ T T' _ _ _ _ hne hex h =>
    DecoratedSpace.ptolemy_of_isDiagonalExchange hS T T' hne hex h

/-- **The change of lambda lengths** between two triangulations is an analytic diffeomorphism. -/
theorem exists_changeMap (hS : IsPuncturedSurface ι g n)
    (hσ : IsotopyClass.IsIdealTriangulation σ) (hτ : IsotopyClass.IsIdealTriangulation τ) :
    ∃ P : (σ → {r : ℝ // 0 < r}) → τ → {r : ℝ // 0 < r},
      IsPositiveAnalyticDiffeomorphism P ∧
      ∀ x : DecoratedSpace ι, P (lambdaCoord σ x) = lambdaCoord τ x := by
  have hcoord := hasLambdaCoordinates hS
  have hfin : ∀ {υ : Set (IsotopyClass S)}, IsotopyClass.IsIdealTriangulation υ → Finite υ := by
    rintro _ ⟨F, E, T, rfl⟩
    have := (hcoord F E T).1
    exact finite_range _
  have := hfin hσ
  have := hfin hτ
  let := Fintype.ofFinite σ
  let := Fintype.ofFinite τ
  let e := Equiv.ofBijective _ (DecoratedSpace.lambdaCoord_bijective hS hcoord hσ)
  let e' := Equiv.ofBijective _ (DecoratedSpace.lambdaCoord_bijective hS hcoord hτ)
  refine ⟨e.symm.trans e', ⟨inferInstance, inferInstance, e'.symm.trans e, fun x => by simp,
    fun x => by simp, ?_, ?_⟩, fun x => congrArg e' (e.symm_apply_apply x)⟩
  · obtain ⟨G, hG, h⟩ :=
      DecoratedSpace.exists_analytic_change hS hcoord (hasPtolemyRelation hS) hσ hτ
    refine ⟨G, hG, fun f => ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective f
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact h x
  · obtain ⟨G, hG, h⟩ :=
      DecoratedSpace.exists_analytic_change hS hcoord (hasPtolemyRelation hS) hτ hσ
    refine ⟨G, hG, fun f => ?_⟩
    obtain ⟨x, rfl⟩ := e'.surjective f
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact h x

/-- **The graph of a flip**: if some numbers on `σ` and `τ` differ by a Ptolemy move, then just the
lambda lengths of the decorated points do. -/
theorem isPtolemyMove_iff (hS : IsPuncturedSurface ι g n)
    (h : ∃ x y, IsotopyClass.IsPtolemyMove ⟨σ, x⟩ ⟨τ, y⟩) (x : DecoratedSpace ι)
    (y : τ → {r : ℝ // 0 < r}) :
    IsotopyClass.IsPtolemyMove (lambdaPoint σ x) ⟨τ, y⟩ ↔ y = lambdaCoord τ x := by
  classical
  have hptol := hasPtolemyRelation hS
  refine ⟨fun h => DecoratedSpace.lambdaPoint_of_isPtolemyMove hS hptol h rfl, ?_⟩
  rintro rfl
  obtain ⟨_, _, F, E, T, T', f₁, f₂, k₁, k₂, _, _, hne, hex, hσ, hτ, -⟩ := h
  obtain ⟨hp, hsame⟩ := hptol F E T T' f₁ f₂ k₁ k₂ hne hex x
  refine ⟨F, E, T, T', f₁, f₂, k₁, k₂, fun e => lambdaValue x (T.edgeSet e),
    fun e => lambdaValue x (T'.edgeSet e), hne, hex, hσ, hτ,
    fun e => (dif_pos (hσ ▸ ⟨e, rfl⟩)).trans (coe_lambdaCoord hS σ x (A := T.edgeSet e) _),
    fun e => (dif_pos (hτ ▸ ⟨e, rfl⟩)).trans (coe_lambdaCoord hS τ x (A := T'.edgeSet e) _),
    hsame, ?_⟩
  rw [eq_div_iff (DecoratedSpace.lambdaValue_pos _ _).ne']
  linear_combination hp

/-- **Homeomorphisms carry lambda lengths along.** -/
theorem mapWeights_lambdaPoint (hS : IsPuncturedSurface ι g n) (m : S ≃ₜ S)
    (x : DecoratedSpace ι) :
    mapWeights m (lambdaPoint τ x) =
      lambdaPoint (mapWeights m (lambdaPoint τ x)).1 (DecoratedSpace.map m x) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun ⟨c, hc⟩ => ?_))
  obtain ⟨A, rfl⟩ := Quot.exists_rep c
  refine Subtype.ext ?_
  have h := DecoratedSpace.signedLength_map_image hS m x (m.symm '' A)
  rw [show m '' (m.symm '' A) = A from m.toEquiv.image_symm_image A] at h
  exact (coe_lambdaCoord hS τ x (A := m.symm '' A) hc).trans
    ((congrArg (fun δ => √2 * Real.exp (δ / 2)) h.symm).trans
      (coe_lambdaCoord hS _ (DecoratedSpace.map m x) (A := A) hc).symm)

end FurtherTheorems.PennerBundle
