/-
Cables lie away from the core of a component.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CableSetting
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.DrawnReadings
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.OldSpots
import Canon.Lemmas.FoamCategories.Lasagna.RoundDisc

/-!
# The distance of a cable from a core

The parallels of a component do not meet its core, and other components meet it near crossings
only.  So the crossings of a cable and the points of its parallels at the levels lie away from a
neighbourhood of the core.

## Main results

* `FoamCat.IsParallelPicture.crossingPoint_ne`: the crossings do not lie on the core.
* `FoamCat.CableSetting.exists_clear`: the neighbourhood.
-/

open Diagram Diagram.Layered Metric Set
open Canon (roundDisc)
open FoamCat.KirbyColour KhRTwo
open scoped Manifold Topology

noncomputable section

namespace FoamCat

/-- **No crossing of parallels lies on a core** that is none of them. -/
theorem IsParallelPicture.crossingPoint_ne {r : ℕ} {D : PlaneDiagram r} {δ ε : ℝ}
    {Z : Canon.DrawnDiagram} {z : Fin r → ℝ → ℝ} {m : Fin r → ℕ} {lev : Fin r → ℕ → ℝ}
    (h : IsParallelPicture Z D z ε δ m lev fun _ _ => ∅) {i : Fin r} (hi : ∀ n < m i, lev i n ≠ 0)
    (c : Fin Z.diagram.numCrossings) (φ : ℝ) :
    Z.drawing.crossingPoint c ≠ planePoint (ribbonPoint D z i 0 φ) := by
  intro hc
  set P : Bool → EuclideanSpace ℝ (Fin 3) := fun b =>
    Z.link.curve (Z.drawing.strand (c, b)).1 (Z.drawing.strand (c, b)).2
  have hP : ∀ b, P b ∈ Z.link.image := fun b => mem_iUnion.2 ⟨_, _, rfl⟩
  have hPc : ∀ b, planePoint (P b) = planePoint (ribbonPoint D z i 0 φ) := fun b =>
    (shadow_strand Z.drawing (c, b)).trans hc
  have hne : P true ≠ P false := fun e =>
    (Z.drawing.higher c).ne' (congrArg (fun P : EuclideanSpace ℝ (Fin 3) => P 2) e)
  have h₀ : |(0 : ℝ)| ≤ ε := by simpa using h.grid.ε_pos.le
  by_cases hφ : ∀ j a b, D.IsCrossingParam i j a b → δ ≤ |φ - a|
  · have hs := h.isSingle h₀ hφ
    exact hne ((hs _ (hP true) (hPc true)).trans (hs _ (hP false) (hPc false)).symm)
  · push Not at hφ
    obtain ⟨j, a, b, hab, ha⟩ := hφ
    have hcore : ∀ t, P t ≠ ribbonPoint D z i 0 φ := fun t e => by
      obtain ⟨k, n, hn, s, θ, hθ, rfl | ⟨-, -, hG⟩⟩ := h.exists_level _ (hP t)
      · obtain ⟨hs, rfl, -⟩ := h.eq_of_ribbonPoint_eq (h.abs_le k n hn) h₀ (hθ.trans e)
        exact hi n hn hs
      · exact hG.1.elim
    obtain ⟨-, n, hn, θ, hθ, e, h₁⟩ :=
      h.exists_parallel_eq hab h₀ ha.le (hP true) (hPc true) (hcore true)
    obtain ⟨-, n', hn', θ', hθ', e', h₂⟩ :=
      h.exists_parallel_eq hab h₀ ha.le (hP false) (hPc false) (hcore false)
    have hl := (h.grid.eq_of_parallel_eq hab.symm hab.symm (h.abs_le j n hn) (h.abs_le j n' hn') hθ
      hθ' (h₁.symm.trans h₂)).2 ⟨rfl, 0, by simp⟩
    have hu := (h.grid.existsUnique _ _ _ _ hab 0 _ h₀ (h.abs_le j n hn)).unique (y₁ := (φ, θ))
      (y₂ := (φ, θ')) ⟨ha, hθ, h₁⟩ ⟨ha, hθ', hl ▸ h₂⟩
    exact hne (by rw [e, e', hl, (Prod.mk.inj hu).2])

namespace CableSetting

variable {r : ℕ} {T : FramedTangle r [] []} (S : CableSetting T) {m : Fin r → ℕ}

/-- **Away from a core** there is a part of the plane with a neighbourhood of each crossing of the
cable and with the points of the parallels at the levels. -/
theorem exists_clear {y : Parallel m → ℝ} (hy : ArePlaces y) {i : Fin r}
    (h : ∀ l : Fin (m i), y ⟨i, l⟩ ≠ 0) : ∃ ρ > 0, ∃ Ω : Set (ℝ × ℝ),
      (∀ θ, Disjoint (roundDisc (planeProj (S.link i θ)) ρ) Ω) ∧
      (∀ c, Ω ∈ 𝓝 ((mirrorDrawn (S.cable hy)).drawing.crossingPoint c)) ∧
      ∀ (j s : ℕ) (l : Fin r) (up : Bool) (b : Fin (m l)),
        (levelWord [] T.layers j)[s]? = some (some l, up) →
          planePoint (S.tube l (S.strands.place (j, s), (y ⟨l, b⟩ : ℂ))) ∈ Ω := by
  have hpic := isParallelPicture_placedCable S.isProjectionOf S.isFamilyGrid S.isRibbon S.width_le
    hy (X := S.cable hy) rfl
  have hlev : ∀ n < m i, -(S.width * Real.arctan (placeAt y i n)) ≠ 0 := fun n hn => by
    rw [placeAt_of_lt hn]
    exact neg_ne_zero.2 (mul_ne_zero S.isRibbon.1.ne' (Real.arctan_eq_zero_iff.not.2 (h ⟨n, hn⟩)))
  have hcore : ∀ θ, planeProj (S.link i θ) =
      planePoint (ribbonPoint S.diagram (fun i t => S.link i t 2) i 0 θ) := fun θ => by
    simp [planePoint, ribbonPoint, S.isProjectionOf.1, planeProj, vertProj]
  set C := range fun θ => planeProj (S.link i θ)
  have hC : IsCompact C := Function.Periodic.compact_of_continuous (c := 2 * Real.pi)
    (fun θ => congrArg planeProj (S.link.periodic i θ)) Real.two_pi_pos.ne' (by
      have := (S.link.contDiff i).continuous
      unfold planeProj
      fun_prop)
  set Q := range (mirrorDrawn (S.cable hy)).drawing.crossingPoint ∪ {p | ∃ (j s : ℕ) (l : Fin r)
    (up : Bool) (b : Fin (m l)), (levelWord [] T.layers j)[s]? = some (some l, up) ∧
      planePoint (S.tube l (S.strands.place (j, s), (y ⟨l, b⟩ : ℂ))) = p}
  have hQ : Q.Finite := by
    refine (finite_range _).union (Finite.subset (s := ⋃ j ∈ Iic T.layers.length,
      ⋃ s ∈ Iio (levelWord [] T.layers j).length, range fun b : Parallel m =>
        planePoint (S.tube b.1 (S.strands.place (j, s), (y b : ℂ)))) ?_ ?_)
    · exact (finite_Iic _).biUnion fun j _ => (finite_Iio _).biUnion fun s _ => finite_range _
    · rintro _ ⟨j, s, l, up, b, hs, rfl⟩
      exact mem_biUnion (le_length_of_getElem?_levelWord hs)
        (mem_biUnion (List.getElem?_eq_some_iff.1 hs).1 ⟨⟨l, b⟩, rfl⟩)
  have hdisj : Disjoint Q C := by
    rw [disjoint_left]
    rintro _ (⟨c, rfl⟩ | ⟨j, s, l, up, b, hs, rfl⟩) ⟨θ, hθ⟩
    · exact hpic.crossingPoint_ne hlev c θ (hθ.symm.trans (hcore θ))
    · have e := planePoint_ribbonPoint_eq S.isProjectionOf S.isRibbon l (placeAt y l b)
        (S.strands.place (j, s))
      rw [placeAt_of_lt b.2] at e
      have hb := hpic.abs_le l b b.2
      rw [placeAt_of_lt b.2] at hb
      rcases S.isFamilyGrid.complete _ _ _ _ _ _ hb (by simpa using S.isFamilyGrid.ε_pos.le)
        (planePoint_ribbonPoint_eq_iff.1 (e.trans (hθ.symm.trans (hcore θ)))) with
        ⟨h₁, rfl, -⟩ | ⟨a, a', ha, h₁, -⟩
      · exact hlev b b.2 (by rwa [placeAt_of_lt b.2])
      · exact (S.strands.le_abs_sub S.isFamilyGrid.δ_pos.le hs ha).not_gt h₁
  obtain ⟨ρ, hρ, hd⟩ := hdisj.exists_cthickenings hQ.isCompact hC.isClosed
  have hΩ : ∀ q ∈ Q, q ∈ (cthickening ρ C)ᶜ := fun q hq =>
    disjoint_left.1 hd (self_subset_cthickening _ hq)
  refine ⟨ρ, hρ, (cthickening ρ C)ᶜ, fun θ => ?_, fun c => ?_, fun j s l up b hs =>
    hΩ _ (.inr ⟨j, s, l, up, b, hs, rfl⟩)⟩
  · refine disjoint_compl_right_iff_subset.2 (Subset.trans (fun p hp => ?_)
      (closedBall_subset_cthickening (mem_range_self θ) ρ))
    have hp : (p.1 - _) ^ 2 + (p.2 - _) ^ 2 ≤ ρ ^ 2 := hp
    exact max_le (abs_le_of_sq_le_sq (by nlinarith) hρ.le) (abs_le_of_sq_le_sq (by nlinarith) hρ.le)
  · exact isClosed_cthickening.isOpen_compl.mem_nhds (hΩ _ (.inl ⟨c, rfl⟩))

end CableSetting

end FoamCat

end
