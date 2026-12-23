/-
Drawn links that consist of parallels.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CommonPlaces
import Canon.Lemmas.FoamCategories.Kirby.Windows.Turns

/-!
# Drawn cables consist of parallels

Every crossing of a drawn cable, with a turn or without, is one of two parallels, and every free
circle is a parallel.

## Main results

* `FoamCat.IsParallelPicture.consistsOf`, `FoamCat.IsTurnedPicture.consistsOf`.
-/

open Diagram Diagram.Layered Filter KhRTwo Set
open scoped Manifold Topology

noncomputable section

namespace FoamCat

/-- Each component passes a place other than a given marked point. -/
theorem TangleMarking.exists_place_ne {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
    (M : TangleMarking T) (i₀ i : Fin r) :
    ∃ (j s : ℕ) (up : Bool), (levelWord u T.layers j)[s]? = some (some i, up) ∧
      (j, s) ≠ M.point i₀ := by
  have h := M.one_lt_length_path i
  obtain ⟨σ, hσ, hi, ht, -⟩ := M.exists_pathSegment i h
  have hs := strand_of_end T.isPath hσ (Or.inl ht)
  rw [hi] at hs
  refine ⟨_, _, _, hs, fun e => ?_⟩
  rw [← M.pathPoint_zero] at e
  exact absurd (M.pathPoint_inj i h (by have := M.one_lt_length_path i₀; omega) e).2 one_ne_zero

variable {r : ℕ} {T : FramedTangle r [] []} {D : PlaneDiagram r} {δ : ℝ}
  {S : StrandParameters T D δ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r}
  {Z : Canon.DrawnDiagram} {ε ε₀ : ℝ} {m : Fin r → ℕ} {y : Fin r → ℕ → ℝ}

/-- The point of a free circle over a point of the plane where the link does not cross. -/
theorem exists_curve_freeCircle_eq {k : Fin Z.diagram.numFreeCircles}
    {P : EuclideanSpace ℝ (Fin 3)} (hs : IsSingle Z P) (h : IsOver Z (.inr k) (planePoint P)) :
    ∃ u, Z.link.curve (Z.drawing.freeCircle k).1 u = P := by
  obtain ⟨⟨i, u⟩, hl, hu, -⟩ := h.exists_liesOn
  obtain rfl : i = (Z.drawing.freeCircle k).1 :=
    Canon.LinkDiagram.Drawing.LiesOn.fst_eq_pointComponent hl
  exact ⟨u, hs _ (mem_iUnion.2 ⟨_, u, rfl⟩) hu⟩

section Picture

variable {z : Fin r → ℝ → ℝ} {lev : Fin r → ℕ → ℝ}

/-- **A free circle of a picture of parallels** is one of the parallels. -/
theorem IsParallelPicture.exists_isOver_freeCircle
    (h : IsParallelPicture Z D z ε δ m lev fun _ _ => ∅) (k : Fin Z.diagram.numFreeCircles) :
    ∃ i, ∃ n < m i, ∀ θ, IsOver Z (.inr k) (planePoint (ribbonPoint D z i (lev i n) θ)) := by
  obtain ⟨i, n, hn, s, θ, hP, rfl | ⟨-, -, hθ⟩⟩ := h.exists_level
    (Z.link.curve (Z.drawing.freeCircle k).1 0) (mem_iUnion.2 ⟨_, 0, rfl⟩)
  · exact ⟨i, n, hn, fun θ' => isOver_freeCircle (isPreconnected_range
      (contDiff_ribbonPoint (h.contDiff i) (lev i n)).continuous) (by
        rintro _ ⟨u, rfl⟩
        exact h.mem i n hn u (notMem_empty u)) ⟨θ, hP⟩ ⟨_, rfl⟩⟩
  · exact hθ.1.elim

/-- **A free circle of a picture with a turn** passes a parallel outside the turn. -/
theorem IsTurnedPicture.exists_isOver_freeCircle {i₀ : Fin r} {g : ℕ} {P₁ : ℕ × ℕ}
    (h : IsTurnedPicture Z D z ε δ m lev i₀ g (S.place P₁)) {up : Bool}
    (hup : (levelWord [] T.layers P₁.1)[P₁.2]? = some (some i₀, up))
    (k : Fin Z.diagram.numFreeCircles) : ∃ i, ∃ n < m i, ∀ θ ∉ turnGap i₀ g (S.place P₁) δ i g,
      IsOver Z (.inr k) (planePoint (ribbonPoint D z i (lev i n) θ)) := by
  rcases h.isOver_freeCircle k with ⟨i, n, hn, h₁⟩ | ⟨b, n, hn, h₁⟩
  · exact ⟨i, n, hn, fun θ _ => h₁ θ⟩
  · refine ⟨i₀, n, hn, fun θ hθ => ?_⟩
    have e : (if b then S.place P₁ else S.place P₁ - δ / 2) = turnPlace S P₁ (!b) P₁ := by
      cases b <;> simp [turnPlace]
    obtain ⟨u, hu⟩ := exists_curve_freeCircle_eq (h.isSingle (h.abs_le i₀ n hn) fun _ _ _ hab => by
      rw [e]
      exact h.le_abs_turnPlace_sub hup (!b) hab) h₁
    set θ₁ := S.place P₁
    have hδ := h.δ_lt
    have h₂ := toIocMod_mem_Ioc Real.two_pi_pos (θ₁ - δ / 2) θ
    have h₃ : toIocMod Real.two_pi_pos (θ₁ - δ / 2) θ =
        θ + (-toIocDiv Real.two_pi_pos (θ₁ - δ / 2) θ : ℤ) * (2 * Real.pi) := by
      rw [toIocMod, zsmul_eq_mul]
      push_cast
      ring
    have h₄ : θ₁ ≤ toIocMod Real.two_pi_pos (θ₁ - δ / 2) θ := by
      by_contra hlt
      have h₅ : toIocMod Real.two_pi_pos (θ₁ - δ / 2) θ ∈ Ioo (θ₁ - δ / 2) θ₁ :=
        ⟨h₂.1, not_le.1 hlt⟩
      exact hθ ⟨rfl, .inl rfl, _, h₃ ▸ h₅⟩
    refine FoamCat.isOver_freeCircle (u := u)
      (S := ribbonPoint D z i₀ (lev i₀ n) '' Icc θ₁ (θ₁ - δ / 2 + 2 * Real.pi))
      (isPreconnected_Icc.image _ (contDiff_ribbonPoint (h.contDiff i₀) _).continuous.continuousOn)
      ?_ (hu ▸ ?_) ⟨_, ⟨h₄, h₂.2⟩, h.ribbonPoint_eq_of_sameParam _ ⟨rfl, _, by
        rw [h₃, add_sub_cancel_left]⟩⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact h.mem i₀ n hn u (notMem_turnGap hu)
    · cases b
      · exact ⟨θ₁ - δ / 2 + 2 * Real.pi, ⟨by linarith, le_rfl⟩,
          h.ribbonPoint_eq_of_sameParam _ ⟨rfl, 1, by simp⟩⟩
      · exact ⟨θ₁, ⟨le_rfl, by linarith⟩, rfl⟩

end Picture

section Tube

variable {P : ℕ × ℕ} (hD : D.IsProjectionOf L) {τ : Knot.Tube L.mirror} (hτ : τ.IsRibbon ε)
  (hP : ∀ i, ∃ (j s : ℕ) (up : Bool), (levelWord [] T.layers j)[s]? = some (some i, up) ∧
    (j, s) ≠ P)
include hD hτ hP

/-- **A drawn cable consists of its parallels.** -/
theorem IsParallelPicture.consistsOf (h : IsParallelPicture Z D (fun i t => L i t 2) ε₀ δ m
    (fun i a => -(ε * Real.arctan (y i a))) fun _ _ => ∅) : ConsistsOf S τ P m y Z where
  crossing := h.exists_isTubeCrossing hD hτ
  circle k := by
    obtain ⟨i, n, hn, h₁⟩ := h.exists_isOver_freeCircle k
    obtain ⟨j, s, up, hs, hne⟩ := hP i
    exact ⟨i, n, j, s, up, hn, hs, hne, planePoint_ribbonPoint_eq hD hτ i (y i n) _ ▸ h₁ _⟩

/-- **A drawn cable with a turn consists of its parallels**, away from the turn. -/
theorem IsTurnedPicture.consistsOf {i₀ : Fin r} {g : ℕ} (h : IsTurnedPicture Z D
      (fun i t => L i t 2) ε₀ δ m (fun i a => -(ε * Real.arctan (y i a))) i₀ g (S.place P))
    (hM : ∀ j a b, D.IsCrossingParam i₀ j a b → ∃ a', IsExit S i₀ a' P) {up : Bool}
    (hup : (levelWord [] T.layers P.1)[P.2]? = some (some i₀, up)) : ConsistsOf S τ P m y Z where
  crossing := h.exists_isTubeCrossing hD hτ
  circle k := by
    obtain ⟨i, n, hn, h₁⟩ := h.exists_isOver_freeCircle hup k
    obtain ⟨j, s, b, hs, hne⟩ := hP i
    have h₂ := h.turnPlace_notMem_turnGap hM hup hs true g
    rw [turnPlace, if_neg fun h => hne h.1] at h₂
    exact ⟨i, n, j, s, b, hn, hs, hne, planePoint_ribbonPoint_eq hD hτ i (y i n) _ ▸ h₁ _ h₂⟩

end Tube

end FoamCat

end
