/-
The framing of a loop on the collar turned round.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.SlabTube
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.EllipseRing

/-!
# The framing of a loop on the collar turned round

The ring of a slab is framed by the axis, which the tube carries across the collar. Turning the
framing by an angle does not change the ribbon graph up to a loose move, and the tube carries a
turned framing into the plane of the height and the offset of the collar.

## Main results

* `LatticeConjectures.Skein.isLooseMove_tilt`: turning the framing is a loose move.
* `LatticeConjectures.Skein.ThickGraph.slabTube_ringStrand`: the tube along a ring.
* `LatticeConjectures.Skein.ThickGraph.fderiv_slabTube_ringFraming`: the framing in the time,
  height and offset of the collar.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function Filter RibbonGraphB
  RibbonGraphB.Exists
open scoped ContDiff Manifold Topology

universe v u u₁

noncomputable section

namespace LatticeConjectures.Skein

section Rings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- **Turning the framing of a ring is a loose move.** -/
theorem isLooseMove_tilt {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)}
    (hψ : IsSpaceChart o ψ N) {U : Set M} (X : C) (d : Bool) {r : ℝ} (hr : 0 < r) {w : ℝ}
    (hring : ∀ q, planarNorm q = r → q.2.2 = w → q ∈ N ∧ ψ q ∈ U) (a a' : ℝ)
    {T T' : InManifold C o}
    (hT : T.figure = Figure.image I ψ (shapeFigure (framedRing X d r w a)))
    (hT' : T'.figure = Figure.image I ψ (shapeFigure (framedRing X d r w a'))) :
    IsLooseMove U T T' := by
  have hloose := isLoose_framedRing X d hr w 0
  have hν : ContDiff ℝ ∞ fun z : ℝ × ℝ => ringFraming (a + z.1 * (a' - a)) z.2 :=
    contDiff_ringFraming.comp (f := fun z : ℝ × ℝ => (a + z.1 * (a' - a), z.2))
      ((contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd)
  refine (isLooseMove_ring hψ (X := X) (d := d) (F := fun z => ringStrand r w z.2)
    (contDiff_ringStrand.comp (f := fun z : ℝ × ℝ => (r, w, z.2))
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd))) hν
    (fun _ => (hloose.annular_periodic (0 : Fin 1) rfl).1)
    (fun t => ((isLoose_framedRing X d hr w (a + t * (a' - a))).annular_periodic
      (0 : Fin 1) rfl).2)
    (fun t _ s _ => linearIndependent_ringFraming hr.ne' w _ s)
    (fun t _ s hs s' hs' he => ((hloose.strand_injective (0 : Fin 1) (0 : Fin 1) s hs s' hs'
      he).2).imp_right And.right)
    (K := {q | planarNorm q = r ∧ q.2.2 = w}) (fun t _ s hs => ?_)
    (fun q hq => (hring q hq.1 hq.2).1) ?_ ?_).mono ?_
  · rw [← shapePoints_framedRing X d hr w 0]
    exact strand_mem_shapePoints (S := framedRing X d r w 0) (0 : Fin 1) hs
  · simp only [zero_mul, add_zero]
    exact hT
  · simp only [one_mul, add_sub_cancel]
    exact hT'
  · exact image_subset_iff.2 fun q hq => (hring q hq.1 hq.2).2

end Rings

namespace ThickGraph

variable {D : Type u₁} [Finite D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} {G : ThickGraph Γ} {L : PlaquetteCurves Γ P}

/-- The tube along a ring. -/
theorem slabTube_ringStrand (p : P) {ρ : ℝ} (hρ : 0 < ρ) (w s : ℝ) :
    G.slabTube L p (ringStrand ρ w s) =
      G.collarTube L p (loopPeriod L p * s, 3 / 4 - ρ / 8, 2 * w / 3) := by
  rw [ringStrand, slabTube_polar p hρ,
    show loopPeriod L p / (2 * Real.pi) * (2 * Real.pi * s) = loopPeriod L p * s by field_simp]

/-- The framing of a ring at an angle, in the time, height and offset of the collar. -/
theorem fderiv_slabTube_ringFraming (p : P) {ρ w : ℝ} (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 3)
    (hw : w ∈ Ioo (-(3 / 2) : ℝ) (3 / 2)) (a s : ℝ) :
    fderiv ℝ (G.slabTube L p) (ringStrand ρ w s) (ringFraming a s) =
      fderiv ℝ (G.collarTube L p) (loopPeriod L p * s, 3 / 4 - ρ / 8, 2 * w / 3)
        (0, -(Real.sin a) / 8, 2 * Real.cos a / 3) := by
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  have hnorm : planarNorm (ringStrand ρ w s) = ρ := planarNorm_ringStrand hρ0.le w s
  have hq : ringStrand ρ w s ∈ slabWide := ⟨by rw [hnorm]; exact hρ.2, hw⟩
  have h₁ := ((isPositiveAt_slabTube (G := G) (L := L) p hq
    (by rw [hnorm]; exact hρ.1)).1.differentiableAt (by simp)).hasFDerivAt
  have hmem : (loopPeriod L p * s, 3 / 4 - ρ / 8, 2 * w / 3) ∈ collarDom :=
    ⟨trivial, ⟨by dsimp only; linarith [hρ.2], by dsimp only; linarith⟩,
      by dsimp only; linarith [hw.1], by dsimp only; linarith [hw.2]⟩
  have h₂ := ((isPositiveAt_collarTube (G := G) (L := L) p hmem).1.differentiableAt
    (by simp)).hasFDerivAt
  have c₁ : HasDerivAt (fun u => ringStrand (ρ + u * Real.sin a) (w + u * Real.cos a) s)
      (ringFraming a s) 0 := by
    simp only [ringStrand, ringFraming]
    refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_)
    · simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (Real.sin a)).const_add ρ).mul_const
        (Real.cos (2 * Real.pi * s))
    · simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (Real.sin a)).const_add ρ).mul_const
        (Real.sin (2 * Real.pi * s))
    · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Real.cos a)).const_add w
  have c₂ : HasDerivAt (fun u : ℝ => (loopPeriod L p * s, 3 / 4 - (ρ + u * Real.sin a) / 8,
      2 * (w + u * Real.cos a) / 3)) (0, -(Real.sin a) / 8, 2 * Real.cos a / 3) 0 := by
    refine HasDerivAt.prodMk (hasDerivAt_const ..) (HasDerivAt.prodMk ?_ ?_)
    · exact (((((hasDerivAt_id (0 : ℝ)).mul_const (Real.sin a)).const_add ρ).div_const
        8).const_sub (3 / 4)).congr_deriv (by ring)
    · exact (((((hasDerivAt_id (0 : ℝ)).mul_const (Real.cos a)).const_add w).const_mul
        2).div_const 3).congr_deriv (by ring)
  have d₁ := HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) h₁ c₁ (by simp)
  have d₂ := HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) h₂ c₂ (by simp)
  refine (d₁.congr_of_eventuallyEq ?_).unique d₂
  filter_upwards [((continuous_const.add (continuous_id.mul continuous_const)).continuousAt
    (x := (0 : ℝ))).eventually_mem (isOpen_Ioi.mem_nhds
      (show ρ + id (0 : ℝ) * Real.sin a ∈ Ioi 0 by simpa using hρ0))] with u hu
  exact (slabTube_ringStrand p hu _ s).symm

end ThickGraph

end LatticeConjectures.Skein
