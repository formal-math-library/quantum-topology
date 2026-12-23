/-
Holed discs bounded by parallels of a knot bound the Khovanov homology of a cable from below.
-/
import Canon.Lemmas.Diagram.CableNegative
import Canon.Lemmas.Kirby.ExoticTrace.CableLink.Parallels
import Canon.Lemmas.Kirby.ExoticTrace.LeeBound.Movies
import Canon.Lemmas.Kirby.ExoticTrace.LeeBound.Reversal
import Canon.Lemmas.Kirby.ExoticTrace.LeeBound.Surface
import Mathlib.Analysis.Complex.Basic

/-!
# The lower bound from holed discs bounded by parallels

Let a knot of the 3-sphere have a tube such that any `r` of `2r + 1` parallels, reversed, bound
with the others a properly embedded holed disc in the 4-ball.  Reflect the ball.  Reversing the
orientation of the disc gives the same for `r + 1` reversed parallels, so every diagram of the
cable of the mirror image with `r` or `r + 1` reversed copies is the end of a connected movie of
Euler characteristic `-2r` from a crossingless circle.  All these orientations have equally many
negative crossings, so the rational Khovanov homology of the cable in homological degree `0` and
quantum degrees at least `-1 - 2r` has dimension at least `2 * C(2r+1, r)`.

## Main results

* `Kirby.ExoticTrace.exists_planeMovie_of_reflected_ball`: reflected and reversed holed discs.
* `Kirby.ExoticTrace.exists_orientation_le_sum_finrank_homology_cable`: the lower bound.
-/

open Set Metric Diagram Diagram.PD Module
open scoped ContDiff Manifold

noncomputable section

namespace Kirby.ExoticTrace

/-- **The movie of a reflected or reversed holed disc.**  A linear isometry carries a properly
embedded holed disc of the ball to one bounded by the image curves; run through the complex
conjugation it is bounded by all of them reversed. -/
theorem exists_planeMovie_of_reflected_ball {m : ℕ} {c : Fin m → ℂ} {r : Fin m → ℝ}
    (hd : IsRoundHoledDisc c r) {U : Set ℂ} (hU : IsOpen U) (hsub : roundHoledDisc c r ⊆ U)
    {D : ℂ → EuclideanSpace ℝ (Fin 4)} (hD : ContDiffOn ℝ ∞ D U)
    (hinj : InjOn D (roundHoledDisc c r))
    (himm : ∀ z ∈ roundHoledDisc c r, Function.Injective (fderiv ℝ D z))
    (hlt : ∀ z ∈ ball (0 : ℂ) 1 \ ⋃ j, closedBall (c j) (r j), ‖D z‖ < 1)
    (hout₀ : ∀ z ∈ sphere (0 : ℂ) 1, 0 < fderiv ℝ (fun w => ‖D w‖ ^ 2) z z)
    (hout : ∀ j, ∀ z ∈ sphere (c j) (r j),
      fderiv ℝ (fun w => ‖D w‖ ^ 2) z (z - c j) < 0)
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (b : Bool)
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    (hK : ∀ l t, A (D (holeCircle c r l t)) =
      (K l (Knot.Link.flip b t) : EuclideanSpace ℝ (Fin 4)))
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)} (π : Equiv.Perm (Fin (m + 1)))
    (hKL : (K.reindex π).IsotopicB L.toSphere) {Δ : PlaneDiagram (m + 1)}
    (hΔ : Δ.IsDiagramOf L) :
    ∃ (M : PlaneMovie) (D₀ : PlaneDiagram 1)
      (D₁ : PlaneDiagram (m + 1)) (σ : Equiv.Perm (Fin (m + 1))),
      D₀.crossings = ∅ ∧ M.level 0 = ⟨1, D₀⟩ ∧ M.level (Fin.last M.length) = ⟨m + 1, D₁⟩ ∧
      D₁.NumberedEquivalentWithin Set.univ (Δ.reindex σ) ∧ M.IsConnected ∧
      M.euler = -(m : ℤ) := by
  let g : ℂ ≃ₗᵢ[ℝ] ℂ := bif b then Complex.conjLIE else LinearIsometryEquiv.refl ℝ ℂ
  let c' : Fin m → ℂ := fun j => g.symm (c j)
  have hmem : ∀ {z : ℂ} {j : Fin m} {s : ℝ}, z ∈ closedBall (c' j) s ↔
      g z ∈ closedBall (c j) s := fun {z j s} => by
    rw [mem_closedBall, mem_closedBall, ← g.dist_map z (c' j), g.apply_symm_apply]
  have hball : ∀ {z : ℂ} {j : Fin m} {s : ℝ}, z ∈ ball (c' j) s ↔ g z ∈ ball (c j) s :=
    fun {z j s} => by rw [mem_ball, mem_ball, ← g.dist_map z (c' j), g.apply_symm_apply]
  have hdisc : ∀ {z : ℂ}, z ∈ roundHoledDisc c' r → g z ∈ roundHoledDisc c r := fun {z} hz => by
    refine ⟨?_, fun h => hz.2 ?_⟩
    · rw [mem_closedBall_zero_iff, g.norm_map]
      exact mem_closedBall_zero_iff.1 hz.1
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨j, hball.2 hj⟩
  have hd' : IsRoundHoledDisc c' r := by
    refine ⟨hd.pos, fun j z hz => ?_, fun i j hij => disjoint_left.2 fun z hi hj =>
      disjoint_left.1 (hd.disjoint hij) (hmem.1 hi) (hmem.1 hj)⟩
    rw [mem_ball_zero_iff, ← g.norm_map]
    exact mem_ball_zero_iff.1 (hd.subset j (hmem.1 hz))
  have hcirc : ∀ l t, g (holeCircle c' r l t) = holeCircle c r l (Knot.Link.flip b t) := by
    intro l t
    have hgc : ∀ j, g (c' j) = c j := fun j => g.apply_symm_apply _
    cases b <;> refine Fin.cases ?_ (fun j => ?_) l
    · simp [holeCircle, g, Knot.Link.flip]
    · simp [holeCircle, g, c', Knot.Link.flip]
      rfl
    · simp [holeCircle, g, Knot.Link.flip, ← Complex.exp_conj]
    · simp [holeCircle, g, c', Knot.Link.flip, ← Complex.exp_conj]
  have hfd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℂ → F) (z v : ℂ),
      fderiv ℝ (fun w => f (g w)) z v = fderiv ℝ f (g z) (g v) := fun f z v => by
    have h := g.toContinuousLinearEquiv.comp_right_fderiv (f := f) (x := z)
    exact congrArg (fun φ : ℂ →L[ℝ] _ => φ v) h
  have hsq : (fun w => ‖A (D (g w))‖ ^ 2) = fun w => (fun u => ‖D u‖ ^ 2) (g w) := by
    funext w
    rw [A.norm_map]
  refine exists_planeMovie_of_ball hd' (hU.preimage g.continuous)
    (D := fun z => A (D (g z))) (fun z hz => hsub (hdisc hz))
    (A.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hD.comp g.toContinuousLinearEquiv.contDiff.contDiffOn fun z hz => hz))
    (fun z hz w hw h => g.injective (hinj (hdisc hz) (hdisc hw) (A.injective h)))
    (fun z hz => ?_) (fun z hz => ?_) (fun l t => ?_) (fun z hz => ?_) (fun j z hz => ?_)
    π hKL hΔ
  · intro v w h
    have hdiff : DifferentiableAt ℝ D (g z) :=
      (hD.contDiffAt (hU.mem_nhds (hsub (hdisc hz)))).differentiableAt (by simp)
    have hv : ∀ u, fderiv ℝ (fun y => A (D (g y))) z u = A (fderiv ℝ D (g z) (g u)) := fun u => by
      rw [hfd (fun y => A (D y)) z u]
      exact congrArg (fun φ : ℂ →L[ℝ] _ => φ (g u))
        (A.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp _
          hdiff.hasFDerivAt).fderiv
    rw [hv, hv] at h
    exact g.injective (himm _ (hdisc hz) (A.injective h))
  · rw [A.norm_map]
    refine hlt _ ⟨?_, fun h => hz.2 ?_⟩
    · rw [mem_ball_zero_iff, g.norm_map]
      exact mem_ball_zero_iff.1 hz.1
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨j, hmem.2 hj⟩
  · show A (D (g (holeCircle c' r l t))) = _
    rw [hcirc, hK, Knot.Link.flip_flip]
  · rw [hsq, hfd (fun u => ‖D u‖ ^ 2)]
    exact hout₀ _ (by rw [mem_sphere_zero_iff_norm, g.norm_map]; exact mem_sphere_zero_iff_norm.1 hz)
  · rw [hsq, hfd (fun u => ‖D u‖ ^ 2), map_sub, g.apply_symm_apply]
    refine hout j _ ?_
    rw [mem_sphere, ← g.apply_symm_apply (c j), g.dist_map]
    exact mem_sphere.1 hz

/-- **The lower bound.**  Let `T` be a tube of a knot `K` whose parallel links `K` as many times
as minus the writhe of a diagram `P` of the mirror image of `K`.  If for any distinct points of
the disc any `r` of the `2r + 1` parallels through them other than the first, reversed, bound
with the others a properly embedded holed disc in the ball, then the cable of `P` with `2r + 1`
copies has an orientation with the negative crossings of `r` reversed copies and with at least
`2 * C(2r+1, r)` dimensions of rational Khovanov homology in homological degree `0` and quantum
degrees at least `-1 - 2r`. -/
theorem exists_orientation_le_sum_finrank_homology_cable
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    {P : PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K.sphereMirror)
    (hw : P.writhe o = -(T.corePair 0).sphereLinkingNumber 0 1) {r : ℕ}
    (hsurf : ∀ q : Fin (2 * r + 1) → ℂ, Function.Injective q →
      ∀ R : Finset (Fin (2 * r + 1)), R.card = r → 0 ∉ R →
        ∃ (c : Fin (2 * r) → ℂ) (rad : Fin (2 * r) → ℝ) (U : Set ℂ)
          (D : ℂ → EuclideanSpace ℝ (Fin 4)),
          IsRoundHoledDisc c rad ∧ IsOpen U ∧ roundHoledDisc c rad ⊆ U ∧ ContDiffOn ℝ ∞ D U ∧
          InjOn D (roundHoledDisc c rad) ∧
          (∀ z ∈ roundHoledDisc c rad, Function.Injective (fderiv ℝ D z)) ∧
          (∀ z ∈ ball (0 : ℂ) 1 \ ⋃ j, closedBall (c j) (rad j), ‖D z‖ < 1) ∧
          (∀ l t, D (holeCircle c rad l t) =
            (T 0 (if l ∈ R then -t else t, q l) : EuclideanSpace ℝ (Fin 4))) ∧
          (∀ z ∈ sphere (0 : ℂ) 1, 0 < fderiv ℝ (fun w => ‖D w‖ ^ 2) z z) ∧
          ∀ j, ∀ z ∈ sphere (c j) (rad j),
            fderiv ℝ (fun w => ‖D w‖ ^ 2) z (z - c j) < 0) :
    ∃ oδ : (P.cable fun _ => 2 * r + 1).Orientation,
      ((Finset.univ.filter fun c => (P.cable fun _ => 2 * r + 1).sign oδ c = -1).card : ℤ) =
          (2 * r + 1) ^ 2 * (Finset.univ.filter fun c => P.sign o c = -1).card +
            2 * P.writhe o * r * (r + 1) ∧
      ∀ M : ℤ, (∀ x : KhovanovB.EnhancedState (P.cable fun _ => 2 * r + 1), x.qDegree
          + ((Finset.univ.filter fun c => (P.cable fun _ => 2 * r + 1).sign oδ c = 1).card : ℤ)
          - 2 * ((Finset.univ.filter fun c =>
              (P.cable fun _ => 2 * r + 1).sign oδ c = -1).card : ℤ) ≤ M) →
        2 * Nat.choose (2 * r + 1) r ≤ ∑ j ∈ Finset.Icc (-1 - 2 * (r : ℤ)) M,
          finrank ℚ (KhovanovB.homology ℚ (P.cable fun _ => 2 * r + 1) oδ 0 j) := by
  classical
  obtain ⟨q, oE, D, comp, par, N, hq, hlk, hoE, hm, hL⟩ :=
    exists_cable_of_parallels T hP hw (2 * r + 1)
  obtain ⟨L₀, hL₀⟩ := T.exists_constLink q hq
  have hmir : ∀ (ξ : Fin (2 * r + 1) → Bool) (l : Fin (2 * r + 1)) (t : ℝ),
      ((L₀.reorient ξ).sphereMirror l t : EuclideanSpace ℝ (Fin 4)) =
        Knot.sphereMirrorMap (T 0 (bif ξ l then -t else t, q l)) := fun ξ l t => by
    show Knot.sphereMirrorMap (L₀ l (Knot.Link.flip (ξ l) t) : EuclideanSpace ℝ (Fin 4)) = _
    rw [hL₀]
    rfl
  have hlkN : ∀ i j, i ≠ j → N.linkingNumber i j = P.writhe o := fun i j hij =>
    (hlk i j hij).trans hw.symm
  have hDN : D.IsDiagramOf N := by
    have h := (hL (fun _ => false) _ (hmir fun _ => false)).2
    rwa [Knot.Link.reorient_false, PlaneDiagram.reorient_false] at h
  let δ : Fin (2 * r + 1) → Bool := fun i => decide ((i : ℕ) < r)
  have hδ : (Finset.univ.filter fun i => δ i).card = r := by
    have h : (Finset.univ.filter fun i => δ i) = Finset.univ.filter fun i : Fin (2 * r + 1) =>
        (i : ℕ) < r := Finset.filter_congr fun i _ => by simp [δ]
    rw [h, Fin.card_filter_val_lt]
    omega
  obtain ⟨oδ, hoδ⟩ := hm.exists_orientation_reorient δ
  refine ⟨oδ, ?_, fun M hM => ?_⟩
  · rw [hm.card_negative_reorient_of_linkingNumber hDN (δ := fun _ => false)
      (l := P.writhe o) (fun i j hij => by rw [hlkN i j hij, if_pos rfl]) hoδ,
      P.card_negative_cable_const o _ oE hoE]
    simp only [Bool.false_bne, hδ, Bool.false_eq_true, Finset.filter_false, Finset.card_empty]
    push_cast
    ring
  · have hl : ∀ i j, i ≠ j → (N.reorient δ).linkingNumber i j =
        if δ i = δ j then P.writhe o else -P.writhe o := by
      intro i j hij
      rw [Knot.Link.linkingNumber_reorient, hlkN i j hij]
      cases δ i <;> cases δ j <;> simp
    have key := KhovanovB.card_le_sum_finrank_homology_of_planeMovies (Nat.succ_ne_zero (2 * r))
      (hm.reorient δ hoδ) (middleReversals r δ) (E := -((2 * r : ℕ) : ℤ)) (M := M)
      (fun ε hε o' ho' => (hm.reorient δ hoδ).card_negative_of_mem_middleReversals
        (hDN.reorient δ) hδ hl hε o' ho') (fun ε hε => ?_) hM
    · rw [card_middleReversals] at key
      convert key using 3
      push_cast
      ring
    · -- reverse the disc when `r + 1` parallels are reversed
      let ξ : Fin (2 * r + 1) → Bool := fun i => xor (ε i) (δ i)
      obtain ⟨b, hb⟩ : ∃ b, (Finset.univ.filter fun i => ξ i != b).card = r := by
        have e : (Finset.univ.filter fun i => δ i != ε i) =
            Finset.univ.filter fun i => ξ i != false := Finset.filter_congr fun i _ => by
          cases hd : δ i <;> cases he : ε i <;> simp [ξ, hd, he]
        rcases (Finset.mem_filter.1 hε).2 with h | h
        · exact ⟨false, by rw [← e]; exact h⟩
        · refine ⟨true, ?_⟩
          have hc : (Finset.univ.filter fun i => ξ i != true) =
              (Finset.univ.filter fun i => ξ i != false)ᶜ := by
            ext i
            cases hx : ξ i <;> simp [hx]
          rw [hc, Finset.card_compl, ← e, h, Fintype.card_fin]
          omega
      obtain ⟨i₀, -, hi₀⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.2
        (fun h => by rw [h, Finset.card_univ, Fintype.card_fin] at hb; omega :
          (Finset.univ.filter fun i => ξ i != b) ≠ Finset.univ))
      let π : Equiv.Perm (Fin (2 * r + 1)) := Equiv.swap 0 i₀
      obtain ⟨c, rad, U, E, hd, hU, hsub, hE, hinj, himm, hlt, hbd, hout₀, hout⟩ :=
        hsurf (q ∘ π) (hq.comp π.injective) (Finset.univ.filter fun l => ξ (π l) != b)
          ((Finset.card_equiv π (by simp)).trans hb)
          (fun h => hi₀ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            simpa [π] using (Finset.mem_filter.1 h).2⟩))
      obtain ⟨hiso, hdia⟩ := hL ξ _ (hmir ξ)
      have hππ : ((L₀.reorient ξ).sphereMirror.reindex π).reindex π =
          (L₀.reorient ξ).sphereMirror := by
        rw [Knot.Link.reindex_reindex, Equiv.swap_mul_self, Knot.Link.reindex_one]
      have hξ : (D.reorient δ).reorient ε = D.reorient ξ := D.reorient_reorient_xor ε δ
      rw [hξ]
      refine exists_planeMovie_of_reflected_ball hd hU hsub hE hinj himm hlt hout₀ hout
        Knot.sphereMirrorMap b (fun l t => ?_) π (hππ ▸ hiso) hdia
      show _ = ((L₀.reorient ξ).sphereMirror (π l) (Knot.Link.flip b t) :
        EuclideanSpace ℝ (Fin 4))
      rw [hmir, hbd]
      cases b <;> cases hx : ξ (π l) <;> simp [hx, Knot.Link.flip]

end Kirby.ExoticTrace
