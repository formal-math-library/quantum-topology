import Canon.Lemmas.Links2.Proofs.Clasper.Resolution
import Canon.Lemmas.Links2.Proofs.StringLink.Surface
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Straighten
import Canon.Published3.ProperLink.Isotopy

/-!
# Smooth families of string links

A smooth one-parameter family of string links in a thickened surface is given in the proofs by maps
of the time and of the parameter on the real line, of which only the values over `[0, 1]` count.
The restrictions to `[0, 1]` are the official isotopies `Published3.ProperLink.IsIsotopy` of string
links.

## Main results

* `Published2.Links.StringLink.isLinkFamily_iff`
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.StringLink

open Clasper

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ} {x : Fin n → S} [IsManifold I ∞ S]
  [T2Space S]

omit [IsManifold I ∞ S] [T2Space S] in
/-- A map is smooth over the interval `[0, 1]` exactly when its restriction is smooth on this
manifold. -/
theorem contMDiffOn_cylinder_iff {f : ℝ × ℝ → S × unitInterval} :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (Canon.surfaceCylinderModel I) ∞ f (univ ×ˢ Icc 0 1) ↔
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞
        fun p : ℝ × unitInterval => f (p.1, p.2) := by
  constructor
  · intro h
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) ∞
        fun p : ℝ × unitInterval => (p.1, (p.2 : ℝ)) :=
      contMDiff_fst.prodMk_space (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
    exact (changeModel (I := I)).symm.contMDiff.comp
      (h.comp_contMDiff h1 fun p => ⟨mem_univ _, p.2.2⟩)
  · intro h
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) ∞
        (fun q : ℝ × ℝ => (q.1, projIcc (0 : ℝ) 1 zero_le_one q.2)) (univ ×ˢ Icc 0 1) :=
      contDiff_fst.contMDiff.contMDiffOn.prodMk
        (contMDiffOn_projIcc.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
    refine ((changeModel (I := I)).contMDiff.comp_contMDiffOn (h.comp_contMDiffOn h1)).congr
      fun q hq => ?_
    show f q = f (q.1, projIcc (0 : ℝ) 1 zero_le_one q.2)
    rw [projIcc_of_mem _ hq.2]

/-- **Smooth families of string links agree.**  Maps of the time and the parameter are a smooth
family of string links over interior points in the sense of the proofs exactly when on the interval
`[0, 1]` they are the arcs of an official smooth family of string links. -/
theorem isLinkFamily_iff (hx : ∀ i, I.IsInteriorPoint (x i))
    (Ψ : Fin n → ℝ × ℝ → S × unitInterval) :
    Canon.SurfaceStringLink.IsLinkFamily I x Ψ ↔
      ∃ γ : ℝ → StringLink I x, Published3.ProperLink.IsIsotopy γ ∧
        ∀ u i (t : Icc (0 : ℝ) 1), Ψ i (u, t) = (γ u).arc i t := by
  constructor
  · intro hΨ
    choose γ hγ using fun u => (existsUnique_arc_eq hx
      ⟨⟨fun i => i.elim0, fun i t => Ψ i (u, t), hΨ.link u⟩, fun i => hΨ.start i u,
        fun i => hΨ.finish i u⟩).exists
    refine ⟨γ, ⟨fun i => ?_, fun j => j.elim0⟩, fun u i t => (hγ u i t).symm⟩
    simp only [hγ]
    exact contMDiffOn_cylinder_iff.1 (hΨ.smooth i)
  · rintro ⟨γ, hγ, h⟩
    refine ⟨fun i => ?_, fun u => ?_, fun i u => ?_, fun i u => ?_⟩
    · refine contMDiffOn_cylinder_iff.2 ?_
      simp only [h]
      exact hγ.1 i
    · exact SingularProperLink.Agree.isProperLinkFamily
        (L := (γ u).mapDiffeomorph changeModel fun _ => rfl) ⟨fun j => j.elim0, fun i t => h u i t⟩
    · exact (h u i 0).trans ((γ u).arc_zero i)
    · exact (h u i 1).trans ((γ u).arc_one i)

end Published2.Links.StringLink
