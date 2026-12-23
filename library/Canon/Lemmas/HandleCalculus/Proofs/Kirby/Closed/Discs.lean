/-
The dotted circles of a dotted presentation are an unlink.
-/
import Canon.Bridge.Proofs.Kirby.DotUnlink
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.SpatialDiagram
import Canon.Lemmas.Kirby.FlatDisc
import Canon.Lemmas.Knot.TrivialLink
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Presentation.DotCore

/-!
# Discs of the dotted circles of a presentation

The dotted components of a dotted presentation are carried inside their solid tori onto round
circles `{w = c}`, which are isotopic to the standard unlink; so they bound disjoint discs.

## Main results

* `HandleCalculus.exists_discs_of_isDottedPresentation`: the spanning discs.
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff

namespace HandleCalculus

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ}

/-- The standard unlink bounds disjoint flat discs. -/
theorem exists_discs_unlink (n : ℕ) :
    ∃ Δ, IsSpanningDiscFamily (Knot.unlink n).toSphere univ Δ := by
  refine ⟨fun i => Knot.stereoInv ∘ Kirby.flatDisc (3 * ((i : ℕ) : ℝ)),
    fun i _ => ⟨Knot.contMDiff_stereoInv.comp (Kirby.contMDiff_flatDisc _),
      (Knot.stereoInv_injective.comp (Kirby.flatDisc_injective _)).injOn, fun z _ => ?_,
      fun t => ?_⟩, fun i _ j _ hij => ?_⟩
  · rw [mfderiv_comp z (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
      ((Kirby.contMDiff_flatDisc _).mdifferentiableAt (by simp))]
    exact (Knot.mfderiv_stereoInv_injective _).comp (Kirby.mfderiv_flatDisc_injective _ z)
  · simp only [comp_apply, Kirby.flatDisc_exp, Knot.Link.toSphere_apply, Knot.unlink_apply_eq,
      Knot.unlinkCurve_eq_xyCircle]
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) (Knot.stereoInv_injective h)
    simp [Kirby.flatDisc_apply] at h0
    have hz' := abs_le.1 ((Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz))
    have hw' := abs_le.1 ((Complex.abs_re_le_norm w).trans (mem_closedBall_zero_iff.1 hw))
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hlt
      linarith
    · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hlt
      linarith

/-- **The dotted components of a presentation are an unlink.** -/
theorem exists_discs_of_isDottedPresentation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I 1 W] {o : Manifold.Orientation I W}
    {L : Knot.IntFramedLink (𝓡 3) S3 n} {d : Set (Fin n)}
    (h : Kirby.IsDottedPresentation L d W o) : ∃ Δ, IsSpanningDiscFamily L.toLink d Δ := by
  classical
  obtain ⟨-, T, c, ε, -, -, hcfg, -, hdot, -⟩ := h
  obtain ⟨b, L', hiso, hround, -⟩ := exists_isotopicB_dotCircles T hcfg (fun i hi => (hdot i hi).2)
    c fun i _ => by simpa using hcfg.2.1.le
  let f : Fin (Fintype.card d) ↪ Fin n :=
    (Fintype.equivFin d).symm.toEmbedding.trans (Embedding.subtype _)
  have hfd : ∀ j, f j ∈ d := fun j => ((Fintype.equivFin d).symm j).2
  have hf : f '' univ = d := by
    rw [image_univ]
    refine (range_subset_iff.2 hfd).antisymm fun i hi => ⟨Fintype.equivFin d ⟨i, hi⟩, ?_⟩
    simp [f]
  have hc : ∀ j, ‖(c ∘ f) j‖ < 1 := fun j => by
    have := hcfg.2.2.1 _ ⟨f j, hfd j, rfl⟩
    have := hcfg.2.1
    simp only [comp_apply]
    linarith
  have hU : (((Knot.unlink (Fintype.card d)).toSphere.sublink
      (Equiv.refl _).toEmbedding).reorient fun _ => false).IsotopicB (L'.sublink f) :=
    (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun i t => rfl)).trans
      (Kirby.isotopicB_toSphere_of_dotCircles hc (fun j t => hround _ (hfd j) t) fun i t => by
        rw [Knot.unlink_apply_eq, Knot.unlinkCurve_eq_xyCircle]).symm
  have hL' : ∃ Δ, IsSpanningDiscFamily L' d Δ := hf ▸
    exists_discs_of_sublink_eq
      (exists_discs_of_isotopicB (exists_discs_unlink _) (Equiv.refl _) _ hU) f rfl
  refine exists_discs_of_isotopicB hL' (Equiv.refl _) b ((hiso.symm.reorient b).trans
    (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun i t => ?_)))
  simp

end HandleCalculus

end
