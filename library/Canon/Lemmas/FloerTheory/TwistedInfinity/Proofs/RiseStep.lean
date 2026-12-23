/-
A winding has a small shift that takes one index out and is invertible on the risen face.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.Steps
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.PartBounds
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.RiseMatrix

/-!
# Taking one index out

Each winding by many turns has a small shift that takes one index out, to a winding as flat as
wanted, such that the twisted triangle map is invertible on the risen face (Ozsváth and Szabó,
*Holomorphic disks and three-manifold invariants: properties and applications*, Section 10).

## Main results

* `FloerTheory.TwistedInfinity.exists_hasRiseMatrix`
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer FloerAnalysis
open FloerTheory.TorsionNonvanishing FloerTheory.TorsionNonvanishing.WindFrame
open FloerTheory.AbsoluteGrading (IsTorsionAt)

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k : ℕ}

/-- **Each winding has a shift that takes one index out** and is invertible on the risen face; the
winding with one index less may have any property that holds for windings. -/
theorem exists_hasRiseMatrix (F : WindFrame X d k) (hd : 0 < d) {A : Finset (Fin k)} {j : Fin k}
    (hj : j ∈ A) {P : ∀ (N : ℕ) (h : Fin d → ℝ → ℝ), F.IsWinding (-(N : ℤ)) h → Prop}
    (hP : HoldsForWindings F P) :
    HoldsForWindings F fun N h hw => ∃ (η ψ : ℝ) (hs : F.IsThetaShift A j (-(N : ℤ)) h η ψ)
      (hw' : F.IsWinding (-(N : ℤ)) (F.shiftHeights j h η ψ)), P N _ hw' ∧ 0 < η ∧
        (∀ q r, |h q r| + 2 * |η| < 1) ∧ HasRiseMatrix hd hw hs hw' := by
  obtain ⟨B, C, Nb, hbound⟩ := exists_partBounds F hd A j hj
  obtain ⟨Np, hP⟩ := hP
  obtain ⟨Nm, hmember⟩ := F.exists_mem_part_of_steps hd (F.exists_steps hd) (A.erase j) A
  obtain ⟨Nl, hlifts⟩ := F.exists_risenLifts hd
  refine ⟨Np + Nb + Nm + Nl + (B + 8), fun N hN => ?_⟩
  obtain ⟨δp, hδp, hp⟩ := hP N (by omega)
  obtain ⟨δb, hδb, hbound⟩ := hbound N (by omega)
  obtain ⟨δw, hδw, hwind⟩ := F.exists_isWinding (-(N : ℤ))
  obtain ⟨δm, hδm, hm⟩ := hmember N (by omega)
  obtain ⟨δl, hδl, hlifts⟩ := hlifts N (by omega)
  obtain ⟨δn, hneg, hδn⟩ := ((F.eventually_deriv_windAngle_neg
    (show -(N : ℤ) < 0 by omega)).and self_mem_nhdsWithin).exists
  obtain ⟨δ, hle, hδ⟩ := ((eventually_all.2 fun i : Fin 7 => (Ioc_mem_nhdsGT
    (show (0 : ℝ) < ![δp, δb, δw, δm, δl, δn, 1 / 2] i by
      fin_cases i <;> [exact hδp; exact hδb; exact hδw; exact hδm; exact hδl; exact hδn;
        exact one_half_pos]) :
      ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc 0 (![δp, δb, δw, δm, δl, δn, 1 / 2] i))).and
    self_mem_nhdsWithin).exists
  refine ⟨δ / 2, half_pos hδ, fun h hf hw => ?_⟩
  have hf' : IsFlatTranslate δ h := hf.mono (half_le_self (le_of_lt hδ))
  obtain ⟨hB, hC, hpart⟩ := hbound h (hf'.mono (hle 1).2) hw
  obtain ⟨ψ, hψ⟩ := hw.isSmallTranslate.exists_phase A
  have hwind' : ∀ g, IsFlatTranslate δ g → F.IsWinding (-(N : ℤ)) g := fun g hg =>
    hwind g (hg.mono (hle 2).2)
  have hshift := eventually_isThetaShift (δ := δ) (δ' := δ / 2) hwind' (half_lt_self hδ) hf hj hψ
  have hl' := hlifts h (hf'.mono (hle 4).2) hw A j hj ψ hψ
  obtain ⟨η₀, ⟨-, hflat₀⟩, hη₀⟩ := (hshift.and hl').exists
  have hnear := eventually_hasRiseMatrix hw hd hj hψ (l := (N : ℤ) - 1) (B := B) (C := C) hB
    (by omega) hC (by omega)
    (fun t ht => hneg h (fun q => (hf' q).1) (fun q => (hf' q).2.1)
      (fun q r => ((hf' q).2.2 r).1.trans (hle 5).2) (fun q r => ((hf' q).2.2 r).2.trans (hle 5).2)
      j t ht) hpart (hη₀ (hwind' _ hflat₀))
  obtain ⟨η, ⟨⟨⟨hs, hflat⟩, hηb⟩, hlη⟩, hη⟩ := (((hshift.and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num))).and hl').and hnear).exists
  have hw' : F.IsWinding (-(N : ℤ)) (F.shiftHeights j h η ψ) := hwind' _ hflat
  have hb : ∀ q r, |h q r| + 2 * |η| < 1 := fun q r => by
    have : |h q r| ≤ 1 / 2 := ((hf' q).2.2 r).1.trans (hle 6).2
    rw [abs_of_pos hηb.1]
    linarith [hηb.2]
  refine ⟨η, ψ, hs, hw', hp _ (hflat.mono (hle 0).2) hw', hηb.1, hb,
    hη hs hηb.1 hb hw' (hlη hw') fun x hx => ?_⟩
  obtain ⟨f, hf₀⟩ := hw.exists_liftMap hw' hd hj (by omega) (hlη hw')
  obtain ⟨y, hy, hfy⟩ := hm _ (hflat.mono (hle 3).2) hw' h hw f
    (fun y hy => ⟨(hf₀ y hy).1, (hf₀ y hy).2.2⟩) x hx
  exact ⟨f y, hfy, (hf₀ y hy).2.1⟩

end FloerTheory.TwistedInfinity

end
