/-
Open books with Legendrian dual loops, and their images.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition.ContactIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.LoopIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.MovedStrips
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.ReachedLoops
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.PagePreserving

/-!
# Open books with Legendrian dual loops

A diffeomorphism that fixes the common point of the loops carries an open book with Legendrian dual
loops to another one.  If a book reaches the moved loops, and the diffeomorphism is isotopic to the
identity, it reaches the loops.

## Main definitions

* `FurtherProofs.ContactClass.IsLegendrianBook`: an open book with Legendrian dual loops.

## Main results

* `FurtherProofs.ContactClass.IsLegendrianBook.mapDiffeo`: its image.
* `FurtherProofs.ContactClass.ReachesLoops.of_isotopy`: the loops are moved back.
-/

open Set Function ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : M} {n d d' : ℕ}
  {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {π π' : M → ℂ} {δ : ℝ} {F : Fin d → ℝ × ℝ → M}
  {g : Fin d → ℝ → M} {g' : Fin d' → ℝ → M} {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The loops `g` at `w` are dual to the strips `F` of an open book.  They are Legendrian for a form
that is adapted to the book and has the contact structure of `α`.  At `w` this structure is tangent
to the page of the loops. -/
structure IsLegendrianBook (o : Manifold.Orientation (𝓡 3) M) (T : Knot.Tube L) (π : M → ℂ) (δ : ℝ)
    (F : Fin d → ℝ × ℝ → M) (w : M) (g : Fin d → ℝ → M)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : Prop where
  /-- The open book has strips. -/
  isStripBook : IsStripBook o T π δ F
  /-- The loops are dual to them. -/
  isDualLoops : IsDualLoops π L F w g
  /-- The form. -/
  exists_isAdapted : ∃ β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, IsContactForm o β ∧
    IsSupportingOpenBook.IsAdapted o L π β ∧
    (∀ x, ∃ r : ℝ, 0 < r ∧ ∀ v : TangentSpace (𝓡 3) x, β x ![v] = r * α x ![v]) ∧
    (∀ i, IsLegendrianCurve β (g i)) ∧ ∀ v, dC π w v = 0 → β w ![v] = 0

variable [T2Space M]

/-- The image of an open book with Legendrian dual loops. -/
theorem IsLegendrianBook.mapDiffeo (h : IsLegendrianBook o T π δ F w g α) (hd : 0 < d)
    (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (hΦ : o.Preserves o Φ) (hΦ' : o.Preserves o Φ.symm) (hw : Φ w = w)
    (hα : ∀ x, ∃ r : ℝ, 0 < r ∧ ∀ v : TangentSpace (𝓡 3) x,
      α (Φ.symm x) ![mfderiv (𝓡 3) (𝓡 3) Φ.symm x v] = r * α' x ![v]) :
    IsLegendrianBook o (T.mapDiffeo Φ) (π ∘ Φ.symm) δ (fun i => Φ ∘ F i) w (fun i => Φ ∘ g i)
      α' := by
  obtain ⟨β, hβ, hβ', hβα, hgβ, hβw⟩ := h.exists_isAdapted
  have hg := h.isDualLoops.mapDiffeo Φ
  rw [hw] at hg
  have hval : ∀ x (v : TangentSpace (𝓡 3) x), Manifold.pullback (𝓡 3) (𝓡 3) Φ.symm β x ![v] =
      β (Φ.symm x) ![mfderiv (𝓡 3) (𝓡 3) Φ.symm x v] := fun x v =>
    (Manifold.pullback_apply Φ.symm β x ![v]).trans
      (congrArg (β (Φ.symm x)) (funext fun i => by fin_cases i; rfl))
  refine ⟨h.isStripBook.mapDiffeo Φ hΦ, hg, Manifold.pullback (𝓡 3) (𝓡 3) Φ.symm β,
    isContactForm_pullback hβ Φ.symm.contMDiff hΦ', ?_, fun x => ?_, fun i => ?_, fun v hv => ?_⟩
  · refine isAdapted_pullback h.isStripBook.isOpenBook Φ.symm.contMDiff hΦ' (fun i t => ?_)
      (fun x hx => ⟨?_, rfl⟩) hβ.1 hβ'
    · exact Φ.symm_apply_apply (L i t)
    · exact fun hc => hx ((mem_iUnion_range_mapDiffeo (L := L) Φ x).2 hc)
  · obtain ⟨r, hr, h1⟩ := hβα (Φ.symm x)
    obtain ⟨s, hs, h2⟩ := hα x
    refine ⟨r * s, mul_pos hr hs, fun v => ?_⟩
    rw [hval, h1, h2, mul_assoc]
  · refine (hgβ i).comp fun x => ⟨1, one_pos, fun v => ?_⟩
    have key : ∀ f : M → M, f = id → β (f x) ![mfderiv (𝓡 3) (𝓡 3) f x v] = β x ![v] := by
      rintro _ rfl
      rw [mfderiv_id]
      rfl
    rw [hval, one_mul, ← key (Φ.symm ∘ Φ) (funext Φ.symm_apply_apply), mfderiv_comp_apply x
      (Φ.symm.contMDiff.mdifferentiable (by simp) _) (Φ.contMDiff.mdifferentiable (by simp) x)]
    rfl
  · have hw' : Φ.symm w = w := Φ.injective ((Φ.apply_symm_apply w).trans hw.symm)
    have key : ∀ y, y = w → ∀ u : TangentSpace (𝓡 3) y, dC π y u = 0 → β y ![u] = 0 := by
      rintro _ rfl u
      exact hβw u
    have hwL : Φ.symm w ∉ ⋃ i, range (L i) := by
      rw [hw', ← h.isDualLoops.apply_zero ⟨0, hd⟩]
      exact (h.isDualLoops.mem_page _ _).2
    rw [hval]
    exact key _ hw' _ ((mfderiv_comp_apply w ((h.isStripBook.isOpenBook.1 _ hwL).1.mdifferentiableAt
      (by simp)) (Φ.symm.contMDiff.mdifferentiable (by simp) w) v).symm.trans hv)

/-- The inverse of an isotopy of a closed manifold. -/
theorem isotopy_symm [CompactSpace M] {χ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hχ : Manifold.IsCompactlySupportedIsotopy (𝓡 3) χ) :
    Manifold.IsCompactlySupportedIsotopy (𝓡 3) fun t => (χ t).symm :=
  ⟨fun _ => Manifold.contMDiffAt_symm_family hχ.1 BoundarylessManifold.isInteriorPoint,
    Diffeomorph.ext fun x => (χ 0).injective (((χ 0).apply_symm_apply x).trans
      (congrArg (fun Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M => Φ x) hχ.2.1).symm), univ, isCompact_univ,
    fun _ _ h => absurd (mem_univ _) h⟩

/-- The second book may be moved by an isotopy that fixes the point. -/
theorem ReachesLoops.of_isotopy [CompactSpace M] {χ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hχ : Manifold.IsCompactlySupportedIsotopy (𝓡 3) χ) (hχw : ∀ t, χ t w = w)
    (h : ReachesLoops o T π δ F w (π' ∘ χ 1) fun l => (χ 1).symm ∘ g' l) :
    ReachesLoops o T π δ F w π' g' := by
  obtain ⟨ε, ψ, i, hε, hψ, hψw, h⟩ := h
  refine ⟨ε, fun t => (χ t).symm.trans (ψ t), i, hε, isotopy_trans (isotopy_symm hχ) hψ,
    fun t => ?_, h⟩
  have h1 : (χ t).symm w = w := (χ t).injective (((χ t).apply_symm_apply w).trans (hχw t).symm)
  exact (congrArg (ψ t) h1).trans (hψw t)

end FurtherProofs.ContactClass
