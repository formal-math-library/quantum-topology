/-
Loops of links moved along by motions of space.
-/
import Canon.Lemmas.FloerLinks.Ball.TrackInverse
import Canon.Lemmas.Lasagna.DiffeoIsotopy.SpaceMotion

/-!
# Moved loops

A loop moved by the end of a motion of space from the identity is the conjugate of the loop by the
isotopy along the motion, so it is forgotten exactly when the loop is.

## Main definitions and results

* `FloerLinks.SphereLoops.movedLoop`: the moved loop.
* `FloerLinks.SphereLoops.map_eq_id_of_movedLoop`: a loop is forgotten if the moved one is.
-/

open scoped Manifold ContDiff
open Knot Set CategoryTheory

noncomputable section

namespace FloerLinks.SphereLoops

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L : Link (𝓡 3) E₃ n}

/-- The loop moved by the end of the motion. -/
def movedLoop (G : Lasagna.SpaceMotion ℝ) (f : Link.Isotopy L L) :
    Link.Isotopy (G.move L 1) (G.move L 1) where
  toFun t := G.move (f.toFun t) 1
  contMDiff' i := (G.contDiff_apply 1).contMDiff.comp (f.contMDiff' i)
  start' :=
    let ⟨ε, hε, h⟩ := f.start'
    ⟨ε, hε, fun t ht => by rw [h t ht]⟩
  finish' :=
    let ⟨ε, hε, h⟩ := f.finish'
    ⟨ε, hε, fun t ht => by rw [h t ht]⟩
  isReparametrization' :=
    let ⟨σ, θ, h⟩ := f.isReparametrization'
    ⟨σ, θ, fun i => ⟨(h i).1, (h i).2.1, (h i).2.2.1, fun t =>
      congrArg (G.toFun 1) ((h i).2.2.2 t)⟩⟩

@[simp] theorem movedLoop_apply (G : Lasagna.SpaceMotion ℝ) (f : Link.Isotopy L L) (t : ℝ)
    (i : Fin n) (s : ℝ) : (movedLoop G f).toFun t i s = G.toFun 1 (f.toFun t i s) := rfl

variable {C : Type*} [Category C] (Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C)

/-- **A loop is forgotten if it is forgotten after a motion of space from the identity.** -/
theorem map_eq_id_of_movedLoop (G : Lasagna.SpaceMotion ℝ) (h₀ : ∀ x, G.toFun 0 x = x)
    (f : Link.Isotopy L L) (h : Ψ.map (movedLoop G f) = 𝟙 _) : Ψ.map f = 𝟙 _ := by
  obtain ⟨ε, θ, hε, hε2, hθ, hθ0, hθ1, hθf⟩ := Ball.exists_stopped f
  obtain ⟨σ, φ, hend⟩ := f.isReparametrization'
  have hf0 : f.toFun 0 = L :=
    let ⟨δ, hδ, hs⟩ := f.start'
    hs 0 hδ
  have hQ := (G.reparam Prod.fst contDiff_fst).isLinkFamily_move_family
    (Link.IsLinkFamily.comp f.contMDiff' (φ := Prod.snd (α := ℝ) (β := ℝ)) contDiff_snd)
  have hG := G.isLinkFamily_move L
  let m : Link.Isotopy L (G.move L 1) := Link.Isotopy.alongTo hG (G.move_eq_self L h₀) rfl
  have hm : ∀ t, m.toFun t = G.move L (Link.Isotopy.profile t) := fun t => by
    simp [m, Link.Isotopy.alongTo_apply]
  have hp : ∀ {t : ℝ}, t ≤ 1 / 3 → Link.Isotopy.profile t = 0 := Link.Isotopy.profile_of_le
  have hp' : ∀ {t : ℝ}, 2 / 3 ≤ t → Link.Isotopy.profile t = 1 := Link.Isotopy.profile_of_ge
  have hsquare : (f.trans m).IsIsotopic (m.trans (movedLoop G f)) := by
    refine Link.Isotopy.isIsotopic_of_paths hQ (a := ((0 : ℝ), (0 : ℝ))) (b := ((1 : ℝ), (1 : ℝ)))
      (η := min (ε / 6) (1 / 6)) (by positivity)
      (w := fun t => (Link.Isotopy.profile (2 * t - 1), θ (2 * t)))
      (w' := fun t => (Link.Isotopy.profile (2 * t), θ (2 * t - 1)))
      ((Link.Isotopy.contDiff_profile.comp ((contDiff_const.mul contDiff_id).sub
        contDiff_const)).prodMk (hθ.comp (contDiff_const.mul contDiff_id)))
      ((Link.Isotopy.contDiff_profile.comp (contDiff_const.mul contDiff_id)).prodMk
        (hθ.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
      (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) (fun t => ?_)
      fun t => ?_
    · have := ht.trans (min_le_left _ _)
      have := ht.trans (min_le_right _ _)
      exact Prod.ext (hp (by linarith)) (hθ0 _ (by linarith))
    · have := ht.trans (min_le_left _ _)
      have := ht.trans (min_le_right _ _)
      exact Prod.ext (hp (by linarith)) (hθ0 _ (by linarith))
    · have := min_le_left (ε / 6) (1 / 6)
      have := min_le_right (ε / 6) (1 / 6)
      exact Prod.ext (hp' (by linarith)) (hθ1 _ (by linarith))
    · have := min_le_left (ε / 6) (1 / 6)
      have := min_le_right (ε / 6) (1 / 6)
      exact Prod.ext (hp' (by linarith)) (hθ1 _ (by linarith))
    · refine Link.ext fun i s => ?_
      show _ = G.toFun (Link.Isotopy.profile (2 * t - 1)) (f.toFun (θ (2 * t)) i s)
      by_cases ht : t ≤ 1 / 2
      · rw [Link.Isotopy.trans_apply_of_le _ _ ht, hp (by linarith), h₀, hθf]
      · rw [Link.Isotopy.trans_apply_of_gt _ _ (not_le.1 ht) i s ((hend i).2.2.2 s),
          hθ1 _ (by linarith [not_le.1 ht]), (hend i).2.2.2 s, hm]
        rfl
    · refine Link.ext fun i s => ?_
      show _ = G.toFun (Link.Isotopy.profile (2 * t)) (f.toFun (θ (2 * t - 1)) i s)
      by_cases ht : t ≤ 1 / 2
      · rw [Link.Isotopy.trans_apply_of_le _ _ ht, hm, hθ0 _ (by linarith), hf0]
        rfl
      · rw [Link.Isotopy.trans_apply_of_gt _ _ (not_le.1 ht) i s (j := i) (u := s) (by
            rw [hm, hp' (by norm_num)]),
          movedLoop_apply, hθf, hp' (by linarith [not_le.1 ht])]
  have e : Ψ.map f ≫ Ψ.map m = Ψ.map m := by
    rw [← Ψ.map_trans, Ψ.map_eq hsquare, Ψ.map_trans, h, Category.comp_id]
  rw [← Category.comp_id (Ψ.map f),
    ← Ψ.segTo_self hG (G.move_eq_self L h₀),
    ← Ψ.segTo_comp hG (G.move_eq_self L h₀) rfl (G.move_eq_self L h₀) (b := 1),
    Ψ.segTo_eq_map hG (G.move_eq_self L h₀) rfl, ← Category.assoc, e]

end FloerLinks.SphereLoops

end
