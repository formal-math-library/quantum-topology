/-
The differential of the wound family and the cores of a winding frame.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopCycles
import Canon.Lemmas.FloerAnalysis.SURG.WindingTheta
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.SubordinateTable
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Bump
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Proofs.SubordinatePosition

/-!
# The differential of the wound family and the cores

The wound longitude crosses the meridian once, and each other circle of the wound family is a wave
about its core.  So the regions without a basepoint in the band of the meridian are lenses in pairs,
and the differential vanishes for generic paths.  In particular the distinguished point is a cycle.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.exists_isOnceCrossed_bump`: the normal form.
* `FloerAnalysis.Surgery.WindingFrame.holdsForGenericPath_wound_core`: the differential.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer Manifold3 FurtherProofs.ContactClass
open FloerAnalysis.Isotopy (IsBandFamily)

noncomputable section

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) {n : ℕ} {w : S}
  {hw : w ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core}

/-- The wound family and the cores are in the normal form of a pair in subordinate position, with
the points of the distinguished point as upper corners. -/
theorem exists_isOnceCrossed_bump (hwb : w ∈ F.band F.μ '' {p | |p.2| < 1}) :
    ∃ (m : ℕ) (em : Fin m → Fin d) (G : Fin m → ℝ × ℝ → S),
      IsOnceCrossed ((F.bumpTriple n hw).pair 1 2 (by decide)) 1 F.μ em G ∧
        ∀ k, F.wound (bumpShift n) (em k) (Circle.exp (F.thetaAngle (em k))) = G k (0, 0) := by
  have hf := isShift_bumpShift n
  obtain ⟨m, em, G, hem, hemr, hG, hpos, hlow, hup, htheta⟩ := F.exists_lensBands 0 0
  have hne : ∀ i, em i ≠ F.μ := fun i =>
    (show em i ∈ ({F.μ}ᶜ : Set (Fin d)) from hemr ▸ mem_range_self i)
  have h1 : ∀ i j, j ≠ i → Disjoint (range (F.wound (bumpShift n) i)) (range (F.core j)) :=
    fun i j hij => disjoint_left.2 fun _ ⟨u, hu⟩ ⟨v, hv⟩ =>
      hij (wound_core_cases hf (hu.trans hv.symm)).1.symm
  have h2 : (range (F.wound (bumpShift n) F.μ) ∩ range (F.core F.μ)).ncard = 1 := by
    rw [inter_comm, F.range_core_inter_wound_self hf, ncard_singleton]
  have h3 : ∀ i, (∃ k, em k = i) ↔ i ≠ F.μ := fun i => by
    rw [← mem_compl_singleton_iff, ← hemr]
    rfl
  have h4 : range (fun _ : Fin 1 => w) ∪
      (range (F.wound (bumpShift n) F.μ) ∪ range (F.core F.μ)) ⊆
        F.band F.μ '' {p | |p.2| < 1} ∪ range F.long := by
    rintro _ (⟨-, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact Or.inl hwb
    · rcases F.wound_cases hf F.μ u with ⟨h, -⟩ | ⟨-, θ, hθ, -, hs⟩ | ⟨-, -, hs⟩
      · exact absurd rfl h
      · exact Or.inl ⟨_, hθ, hs.symm⟩
      · exact Or.inr ⟨u, hs.symm⟩
    · obtain ⟨r, -, hr⟩ := F.exists_core_eq F.μ u
      exact Or.inl ⟨(r, 0), by simp, hr.symm⟩
  have h5 : ∀ k s, F.wound (bumpShift n) (em k) (Circle.exp s) =
      F.winding 0 0 (em k) (Circle.exp s) := fun k s =>
    (F.wound_exp _ (hne k) s).trans (F.winding_exp 0 0 (hne k) s).symm
  have h6 : ∀ k, range (F.wound (bumpShift n) (em k)) = range fun u => G k (u, 0) := fun k => by
    rw [← hlow k, ← Circle.exp_surjective.range_comp, ← Circle.exp_surjective.range_comp]
    exact congrArg range (funext (h5 k))
  exact ⟨m, em, G, ⟨h1, h2, hem, h3, ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp h =>
    hG.notMem i p hp (h4 h)⟩, hpos, h6, hup⟩, fun k => (h5 k _).trans (htheta k)⟩

/-- **The differential of the wound family and the cores vanishes** for generic paths, if the
basepoint is in the band of the meridian. -/
theorem holdsForGenericPath_wound_core (hwb : w ∈ F.band F.μ '' {p | |p.2| < 1})
    (A : AnalyticData ((F.bumpTriple n hw).pair 1 2 (by decide))) :
    A.HoldsForGenericPath fun J =>
      ((F.bumpTriple n hw).pair 1 2 (by decide)).hatDifferential J = 0 := by
  obtain ⟨m, em, G, hG, -⟩ := F.exists_isOnceCrossed_bump (hw := hw) hwb
  obtain ⟨T, -, hq, hq', hd, -⟩ := hG.exists_lensTable rfl
  exact Isotopy.LensTable.holdsForGenericPath_eq_zero _ (fun h => hd ⟨(⟨0, h⟩ : Fin m)⟩) T hq hq' A

end FloerAnalysis.Surgery.WindingFrame

end
