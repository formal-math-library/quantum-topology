/-
Maps of link cobordisms forget full turns about the vertical axis.
-/
import Canon.Lemmas.FloerLinks.Ball.ChartLoop.Functor
import Canon.Lemmas.FloerLinks.Core.PictureAlgebra
import Canon.Lemmas.FloerLinks.Picture.Existence
import Canon.Lemmas.FoamCategories.Lasagna.TurnEvent
import Canon.Lemmas.Lasagna.DiffeoIsotopy.TurnLoops

/-!
# The functor on isotopies forgets full turns

A full turn of a drawn link is a planar event with the identity as its map.  Turns of two links
joined by a smooth family differ by the invertible value of that family, and every link is joined
to a drawn one, so every full turn has the identity as its value.

## Main results

* `FloerLinks.Ball.segTo_turn_eq_id_of_family`: turns along a family of links.
* `FloerLinks.Ball.forgetsTurns_linkFunctor`: full turns are forgotten.
-/

open FoamCat Knot CategoryTheory Lasagna
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerLinks.Ball

variable {n : ℕ} {N : ℕ} {k : Type} [CommRing k]

/-- If a turn of the last link of a family is forgotten, so is that of the first one. -/
theorem segTo_turn_eq_id_of_family {C : Type*} [Category C]
    (Ψ : Link.IsotopyFunctor (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n C)
    {Q : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hQ : Link.IsLinkFamily Q)
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h0 : Q 0 = L) (h1 : Q 1 = L') (m : ℤ)
    (hL₀ : turnMotion.move L 0 = L) (hL'₀ : turnMotion.move L' 0 = L')
    (h : Ψ.segTo (turnMotion.isLinkFamily_move L') 0 (2 * π * m) hL'₀
      (turnMotion_move_int L' m) = 𝟙 _) :
    Ψ.segTo (turnMotion.isLinkFamily_move L) 0 (2 * π * m) hL₀
      (turnMotion_move_int L m) = 𝟙 _ := by
  let R : ℝ × ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n :=
    fun p => turnMotion.move (Q p.2) p.1
  have hR : Link.IsLinkFamily R := fun i =>
    ContMDiff.comp (g := fun x : ℝ × EuclideanSpace ℝ (Fin 3) => turnMotion.toFun x.1 x.2)
      (f := fun y : (ℝ × ℝ) × ℝ => (y.1.1, Q y.1.2 i y.2)) turnMotion.contDiff'.contMDiff
      ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk_space
        ((hQ i).comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)))
  have hR₀ : ∀ s, R (0, s) = Q s := fun s =>
    SpaceMotion.move_eq_self _ _ fun x => by
      simpa [turnMotion, SpaceMotion.linear] using axisTurn_of_int 0 x
  have hRm : ∀ s, R (2 * π * m, s) = Q s := fun s => turnMotion_move_int _ m
  have a : R (0, 0) = L := (hR₀ 0).trans h0
  have b : R (2 * π * m, 0) = L := (hRm 0).trans h0
  have c : R (0, 1) = L' := (hR₀ 1).trans h1
  have d : R (2 * π * m, 1) = L' := (hRm 1).trans h1
  have ebot : Ψ.segTo hR (0, 0) (2 * π * m, 0) a b =
      Ψ.segTo (turnMotion.isLinkFamily_move L) 0 (2 * π * m) hL₀ (turnMotion_move_int L m) :=
    Ψ.segTo_congr hR _ (fun s => by simp [R, h0]) _ _ _ _
  have etop : Ψ.segTo hR (0, 1) (2 * π * m, 1) c d = 𝟙 _ :=
    (Ψ.segTo_congr hR _ (fun s => by simp [R, h1]) _ _ _ _).trans h
  have el : Ψ.segTo hR (0, 0) (0, 1) a c = Ψ.segTo hQ 0 1 h0 h1 :=
    Ψ.segTo_congr hR hQ (fun s => by simpa using hR₀ s) _ _ _ _
  have er : Ψ.segTo hR (2 * π * m, 0) (2 * π * m, 1) b d = Ψ.segTo hQ 0 1 h0 h1 :=
    Ψ.segTo_congr hR hQ (fun s => by simpa using hRm s) _ _ _ _
  have e := (Ψ.segTo_comp hR a b d).trans (Ψ.segTo_comp hR a c d).symm
  rw [ebot, etop, el, er, Category.comp_id] at e
  have e' := congrArg (fun f => f ≫ Ψ.segTo hQ 1 0 h1 h0) e
  simpa [Category.assoc, Ψ.segTo_comp hQ h0 h1 h0, Ψ.segTo_self hQ h0] using e'

/-- On a drawn link a full turn has the identity as its value. -/
theorem segTo_turn_drawn (hM : HasOneMovieMap N k) (hL : HasLinkMaps N k) (X : DrawnLink) (m : ℤ)
    (h0 : turnMotion.move X.link 0 = X.link) :
    (linkFunctor hL X.numComponents).segTo (turnMotion.isLinkFamily_move X.link) 0 (2 * π * m)
      h0 (turnMotion_move_int X.link m) = 𝟙 _ := by
  rw [Link.IsotopyFunctor.segTo_eq_map]
  set f := Link.Isotopy.alongTo (turnMotion.isLinkFamily_move X.link) h0
    (turnMotion_move_int X.link m) with hf
  let S := f.track (Equiv.refl _) fun _ _ => rfl
  have hS : S.IsTrackOf f := f.isTrackOf_track _ _
  let P : LinkPicture X.link := ⟨X, LinkCobordism.cylinder X.link, X.link, X.link,
    Link.Isotopy.refl X.link, GlTwo.isTrackOf_cylinder X.link⟩
  have hmov : IsMovieMap N k X X S LinearMap.id := by
    refine isMovieMap_fullTurn N k X S (a := fun t => Link.Isotopy.profile t * (2 * π * m))
      (Link.Isotopy.contDiff_profile.mul contDiff_const)
      (by simp [Link.Isotopy.profile_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]) (m := m)
      (by simp [Link.Isotopy.profile_of_ge (by norm_num : (2 / 3 : ℝ) ≤ 1)]) fun t _ x => ?_
    have hv : ∀ θ y, verticalTurn θ y = axisTurn θ y := fun θ y => by
      ext i
      fin_cases i <;>
        simp [verticalTurn_apply, axisTurn, blockMap_apply, turnColumn, turnColumn', axisVec]
      ring
    rw [hS.2 t x]
    simp only [Link.mem_carrier, Set.mem_image, hf, Link.Isotopy.alongTo_apply,
      SpaceMotion.move_apply, zero_add, sub_zero, smul_eq_mul]
    constructor
    · rintro ⟨j, s, rfl⟩
      exact ⟨_, ⟨j, s, rfl⟩, hv _ _⟩
    · rintro ⟨_, ⟨j, s, rfl⟩, rfl⟩
      exact ⟨j, s, (hv _ _).symm⟩
  have hiso : (P.track.stack S).IsotopicB (S.stack P.track) :=
    isotopicB_trans (LinkCobordism.isotopic_cylinder_stack S).symm
      (LinkCobordism.isotopic_stack_cylinder S)
  refine ModuleCat.hom_ext (LinearMap.ext fun x => eval_injective hM P ?_)
  exact (isKhRMap_linkFunctor_map hL f hS x P P S LinearMap.id hmov hiso).symm

/-- **The functor on isotopies forgets full turns.** -/
theorem forgetsTurns_linkFunctor (hM : HasOneMovieMap N k) (hL : HasLinkMaps N k) (n : ℕ) :
    ForgetsTurns (linkFunctor hL n) := by
  intro M m h₀ h₁
  obtain ⟨L', hiso, himm, htrans, htriple⟩ :=
    Knot.RegularProjection.exists_isotopic_vertProj_regular M
  obtain ⟨D, h, hD, hA, hdraw⟩ := Picture.exists_drawnLink_of_isProjectionOf
    (Diagram.PlaneDiagram.isProjectionOf_ofLink L' himm htrans htriple)
  obtain ⟨Φ, hΦ, ε, hε, h0, h1⟩ := hiso.exists_isIsotopyPath
  exact segTo_turn_eq_id_of_family _
    (fun i => Knot.Link.contMDiff_prod_iff_contDiff.2 (hΦ i)) (h0 0 hε) (h1 1 (by linarith)) m
    h₀
    (SpaceMotion.move_eq_self _ _ fun x => by
      simpa [turnMotion, SpaceMotion.linear] using axisTurn_of_int 0 x)
    (segTo_turn_drawn hM hL ⟨D, hD, hA, n, L', h, hdraw⟩ m _)

end FloerLinks.Ball

end
