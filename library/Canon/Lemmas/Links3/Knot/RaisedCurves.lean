/-
Moving links over given families of plane curves.
-/
import Canon.Lemmas.Links3.Knot.Limacon
import Canon.Lemmas.Links3.Knot.MovingCircles

/-!
# Moving links over families of plane curves

A family of closed plane curves becomes a moving link when its points get heights that keep them
apart. In this way moving limaçons and moving circles are the projections of moving links.

## Main results

* `Knot.Link.exists_family_over`: the moving link.
* `Knot.Link.exists_family_over_limacon`, `Knot.Link.exists_family_over_circlesAt`: the examples.
-/

open scoped Manifold ContDiff

namespace Knot.Link

variable {n : ℕ} {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {z : Fin n → ℝ → ℝ}

/-- A smooth family of closed plane curves whose points get heights that keep them apart is the
vertical projection of a moving link. -/
theorem exists_family_over (hc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 i p.2)
    (hper : ∀ u i, Function.Periodic (c u i) (2 * Real.pi)) (hz : ∀ i, ContDiff ℝ ∞ (z i))
    (hzper : ∀ i, Function.Periodic (z i) (2 * Real.pi))
    (himm : ∀ u i t, deriv (c u i) t = 0 → deriv (z i) t ≠ 0)
    (hinj : ∀ u i j s t, c u i s = c u j t → z i s = z j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) ∧
        ∀ u i t, Diagram.vertProj (G u i t) = c u i t := by
  set γ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun u i t => !₂[c u i t 0, c u i t 1, z i t]
    with hγdef
  have hγ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 i p.2 := by
    intro i
    rw [contDiff_euclidean]
    intro k
    have h := contDiff_euclidean.1 (hc i)
    fin_cases k
    exacts [h 0, h 1, (hz i).comp contDiff_snd]
  have hproj : ∀ u i t, Diagram.vertProj (γ u i t) = c u i t := fun u i t => by
    ext k
    fin_cases k <;> rfl
  have hγu : ∀ u i, ContDiff ℝ ∞ (γ u i) := fun u i =>
    (hγ i).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun u => Link.ofContDiff (γ u) (hγu u) (fun i t => ?_) (fun i t h => ?_)
    fun i j s t h => ?_, hγ, hproj⟩
  · simp only [γ, hper u i t, hzper i t]
  · have hd : HasDerivAt (γ u i) 0 t := h ▸ ((hγu u i).differentiable (by simp) t).hasDerivAt
    rw [hasDerivAt_euclidean_iff] at hd
    refine himm u i t (HasDerivAt.deriv (hasDerivAt_euclidean_iff.2 fun k => ?_)) (hd 2).deriv
    fin_cases k
    exacts [hd 0, hd 1]
  · exact hinj u i j s t (by rw [← hproj, ← hproj, h])
      (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h)

/-- Limaçons whose parameter moves among the positive numbers are the projections of a moving knot.
-/
theorem exists_family_over_limacon {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hpos : ∀ u, 0 < g u) :
    ∃ G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) ∧
        ∀ u i t, Diagram.vertProj (G u i t) = Published3.Limacon.limacon (g u) t := by
  refine exists_family_over (z := fun _ => Real.sin)
    (fun _ => Published3.Limacon.contDiff_limacon.comp
      ((hg.comp contDiff_fst).prodMk contDiff_snd))
    (fun u _ => Published3.Limacon.periodic_limacon (g u)) (fun _ => Real.contDiff_sin)
    (fun _ => Real.sin_periodic) (fun u _ t h => ?_)
    fun u i j s t h hz => ⟨Subsingleton.elim i j, ?_⟩
  · rw [Real.deriv_sin, ((Published3.Limacon.deriv_limacon_eq_zero_iff (hpos u)).1 h).2]
    norm_num
  · rcases (Published3.Limacon.limacon_eq_iff (hpos u)).1 h with h | ⟨h1, h2⟩
    · exact h
    · exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (h1.trans h2.symm) hz

/-- Unit circles with moving centres are the projections of a moving link. -/
theorem exists_family_over_circlesAt {P : ℝ → Fin n → ℝ × ℝ}
    (hP : ∀ i, ContDiff ℝ ∞ fun u => P u i) :
    ∃ G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) ∧
        ∀ u i t, Diagram.vertProj (G u i t) = Published3.MovingCircles.circlesAt (P u) i t := by
  refine exists_family_over (z := fun i _ => (i : ℕ)) (fun i => ?_)
    (fun u i => Diagram.PlaneCurve.periodic_circleAt _ _) (fun _ => contDiff_const)
    (fun _ _ => rfl) (fun u i t h => absurd h (Diagram.PlaneCurve.deriv_circleAt_ne_zero _ _ t))
    fun u i j s t h hz => ?_
  · rw [contDiff_euclidean]
    intro k
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => P p.1 i := (hP i).comp contDiff_fst
    fin_cases k
    exacts [(contDiff_fst.comp h1).add (Real.contDiff_cos.comp contDiff_snd),
      (contDiff_snd.comp h1).add (Real.contDiff_sin.comp contDiff_snd)]
  · obtain rfl : i = j := Fin.ext (Nat.cast_injective hz)
    exact ⟨rfl, Diagram.PlaneCurve.circleAt_injective h⟩

end Knot.Link
