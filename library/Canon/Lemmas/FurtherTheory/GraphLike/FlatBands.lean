/-
Flat bands at one height turned upright.
-/
import Canon.Lemmas.Skein.FlatBand
import Canon.Lemmas.Skein.StackIsotopy
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Flat bands turned upright

In a thickened surface `F × ℝ` a band family which lies at one height lies over a band family of
`F`, so the framed link it sweeps out is isotopic to the vertical bands over its cores.

## Main results

* `FurtherTheory.exists_isotopic_upright`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace FurtherTheory

open Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- A band family at one height lies over a band family of the surface. -/
theorem isBandFamily_fst {n : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) b) {h : ℝ}
    (hflat : ∀ i s t, |t| ≤ 1 → (b i (s, t)).2 = h) :
    IsBandFamily (𝓡 2) fun i p => (b i p).1 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hb
  refine ⟨fun i => contMDiff_fst.comp (h1 i), fun i s t => by simp only [h2],
    fun i s t ht => ?_, fun i j s t s' t' ht ht' he => h4 i j s t s' t' ht ht'
      (Prod.ext he ((hflat i s t ht).trans (hflat j s' t' ht').symm)),
    fun i s t _ => BoundarylessManifold.isInteriorPoint⟩
  have hb1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p => (b i p).1) (s, t) :=
    ((contMDiff_fst.comp (h1 i)) (s, t)).mdifferentiableAt (by simp)
  have hb2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun p => (b i p).2) (s, t) :=
    ((contMDiff_snd.comp (h1 i)) (s, t)).mdifferentiableAt (by simp)
  -- the height of a flat band has no differential
  have hzero : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun p => (b i p).2) (s, t) = 0 := by
    rw [mfderiv_eq_fderiv]
    have hS : UniqueDiffWithinAt ℝ (univ ×ˢ Icc (-1 : ℝ) 1) (s, t) :=
      uniqueDiffWithinAt_univ.prod (uniqueDiffOn_Icc (by norm_num) _ (abs_le.1 ht))
    rw [← (mdifferentiableAt_iff_differentiableAt.1 hb2).fderivWithin hS,
      fderivWithin_congr (f₁ := fun p : ℝ × ℝ => (b i p).2) (f := fun _ : ℝ × ℝ => h)
        (s := univ ×ˢ Icc (-1 : ℝ) 1) (x := (s, t))
        (fun p hp => hflat i p.1 p.2 (abs_le.2 hp.2)) (hflat i s t ht),
      fderivWithin_const_apply]
    rfl
  have hdec : mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (b i) (s, t) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p => (b i p).1) (s, t)).prod
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun p => (b i p).2) (s, t)) := mfderiv_prodMk hb1 hb2
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  refine (injective_iff_map_eq_zero _).1 (h3 i s t ht) _ ?_
  rw [hdec, hzero]
  exact Prod.ext hv rfl

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- **Flat bands turned upright.**  A framed link made of bands at one height is isotopic to the
vertical bands of height one over their cores. -/
theorem exists_isotopic_upright (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)) {n : ℕ}
    {b : Fin n → ℝ × ℝ → F × ℝ} (hb : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) b)
    (hL : (L : Set (F × ℝ)) = bandSet b) {h : ℝ}
    (hflat : ∀ i s t, |t| ≤ 1 → (b i (s, t)).2 = h) :
    ∃ V : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (V : Set (F × ℝ)) = {x | ∃ i s, (b i (s, 0)).1 = x} ×ˢ Icc (-1) 1 ∧ L.IsotopicB V := by
  have hτ := isBandFamily_fst hb hflat
  have hset : bandSet b = bandSet (fun i p => (b i p).1) ×ˢ {h} := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨i, s, t, ht, he⟩
      exact ⟨⟨i, s, t, ht, (congrArg Prod.fst he : _)⟩,
        (congrArg Prod.snd he).symm.trans (hflat i s t ht)⟩
    · rintro ⟨⟨i, s, t, ht, he⟩, hy⟩
      exact ⟨i, s, t, ht, Prod.ext he ((hflat i s t ht).trans hy.symm)⟩
  let L₀ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ) :=
    ⟨bandSet (fun i p => (b i p).1) ×ˢ {0}, n, _, isBandFamily_tilt hτ 0,
      (bandSet_tilt_zero _).symm⟩
  let V : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ) :=
    ⟨(⋃ i, range fun s : ℝ => (b i (s, 0)).1) ×ˢ Icc (-1) 1, n, _,
      isBandFamily_tilt hτ (Real.pi / 2), (bandSet_tilt_pi_div_two fun i p => (b i p).1).symm⟩
  refine ⟨V, ?_, Relation.EqvGen.trans _ L₀ _ ?_ ?_⟩
  · show (⋃ i, range fun s : ℝ => (b i (s, 0)).1) ×ˢ _ = _
    congr 1
    ext x
    simp
  · refine (FramedLink.bandIsotopic_heightChange (L := L) contDiff_id Height.deriv_id_pos
      (contDiff_id.sub contDiff_const : ContDiff ℝ ∞ fun y : ℝ => y - h) (fun y => ?_) (by simp)
      ?_).isotopic
    · rw [deriv_sub_const]
      exact Height.deriv_id_pos y
    · show bandSet _ ×ˢ _ = _
      rw [hL, hset]
      ext ⟨x, y⟩
      simp [eq_comm, and_comm]
  · exact (FramedLink.bandIsotopic_flat_vertical (L := L₀) (L' := V) hτ rfl rfl).isotopic

end FurtherTheory

end
