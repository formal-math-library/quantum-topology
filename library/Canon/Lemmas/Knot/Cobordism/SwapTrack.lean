/-
Two circles that change places: a track that is isotopic to the cylinder only if one end may move.
-/
import Canon.Lemmas.Knot.Cobordism.AmbientTrack
import Canon.Lemmas.Knot.Cobordism.Relabel
import Canon.Knot.Standard

/-!
# The track of two circles that change places

The half turn about the vertical line through `(1/2, 0, 0)` exchanges the two components of the
trivial link `L` with two components, so the moved link `L'` has the points and the velocities of
`L`.  Both the cylinder over `L` and the track of the half turn are link cobordisms from `L` to
`L'`.  The diffeomorphisms of space-time that turn each level carry the first onto the second with
its orientation, and they can be made to fix all levels below `0`, or all above `1`.  No isotopy
fixes both: the cylinder joins each circle at height `0` to the same circle at height `1`, and
the track joins it to the other one.

## Main results

* `Knot.SwapTrack.exists_not_isotopicB`: the two cobordisms are not isotopic relative to both
  ends, and an isotopy fixing either end alone carries one onto the other.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

namespace AmbientMotion

variable {n n₀ n₁ : ℕ} (ψ : AmbientMotion)
  {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- The level diffeomorphism of a motion carries positive pieces of the cylinder over a link to
positive pieces of every cobordism whose levels are the moved link with its velocities. -/
theorem isPositiveChart_levelDiffeo
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (T : LinkCobordism K K')
    (hc : ∀ x t, (x, t) ∈ T.carrier ↔ x ∈ (ψ.moveLink L (β t)).carrier)
    (hf : ∀ p, T.coframe p = collarCoframe ((ψ.moveLink L (β p.2)).velocityAt p.1))
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    (hφ : IsPositiveChart {p | p.1 ∈ L.carrier} (fun p => collarCoframe (L.velocityAt p.1)) V φ) :
    IsPositiveChart T.carrier T.coframe V (ψ.levelDiffeo hβ 1 ∘ φ) := by
  have him : (ψ.levelDiffeo hβ 1).toHomeomorph '' {p | p.1 ∈ L.carrier} = T.carrier :=
    (ψ.image_levelDiffeo L hβ).trans (Set.ext fun p => (hc p.1 p.2).symm)
  have hd : ∀ p, DifferentiableAt ℝ (ψ.levelDiffeo hβ 1) p := fun p =>
    (ψ.levelDiffeo hβ 1).contDiff.differentiable (by simp) p
  have key := hφ.comp_homeomorph (ψ.levelDiffeo hβ 1).toHomeomorph
    (ψ.levelDiffeo hβ 1).contDiff (c' := T.coframe) (fun q hq => by
      obtain ⟨i, s, hs⟩ := Set.mem_iUnion.1 (hφ.mapsTo hq)
      set t := (φ q).2 with ht
      have hqr : φ q = (L i s, t) := Prod.ext hs.symm rfl
      have hcyl : IsPositiveChart (LinkCobordism.cylinder L).carrier
          (LinkCobordism.cylinder L).coframe
          (Set.Ioo (s - Real.pi) (s + Real.pi) ×ˢ Set.univ)
          (fun r : ℝ × ℝ => (L i r.1, r.2)) :=
        isPositiveChart_cylinderMap L _ i isOpen_univ s le_rfl fun τ _ s' => by
          show 0 < wedge (collarCoframe (L.velocityAt (L i s'))) _ _
          rw [L.velocityAt_apply]
          exact wedge_collarCoframe_pos (L.deriv_ne_zero i s')
      have hr : (s, t) ∈ Set.Ioo (s - Real.pi) (s + Real.pi) ×ˢ (Set.univ : Set ℝ) :=
        ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, Set.mem_univ _⟩
      obtain ⟨m, hm⟩ := hcyl.exists_wedge_eq_mul (hφ.differentiableAt hq)
        (Filter.eventually_of_mem (hφ.isOpen.mem_nhds hq) hφ.mapsTo) hr hqr
      have hm0 : 0 < m := by
        have e1 := hφ.wedge_pos hq
        have e2 := hcyl.wedge_pos hr
        rw [hm, hqr] at e1
        exact pos_of_mul_pos_left e1 e2.le
      let A : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ :=
        fderiv ℝ (ψ.levelDiffeo hβ 1) (φ q)
      let ab := T.coframe (ψ.levelDiffeo hβ 1 (φ q))
      show 0 < wedge (ab.1.comp A, ab.2.comp A) (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1))
      rw [hm]
      refine mul_pos hm0 ?_
      have htr := (isPositiveChart_traceMap (fun t => ψ.moveLink L (β t))
        (ψ.contDiff_moveLink L hβ) i s).wedge_pos hr
      have hcomp : (fun r : ℝ × ℝ => ((fun t => ψ.moveLink L (β t)) r.2 i r.1, r.2)) =
          (ψ.levelDiffeo hβ 1) ∘ fun r : ℝ × ℝ => (L i r.1, r.2) :=
        funext fun r => by
          show _ = (ψ.toFun (1 * β r.2) (L i r.1), r.2)
          rw [one_mul]
          rfl
      rw [hcomp, fderiv_comp _ (hd _) (hcyl.differentiableAt hr)] at htr
      show 0 < wedge ab (A (fderiv ℝ _ (s, t) (1, 0))) (A (fderiv ℝ _ (s, t) (0, 1)))
      have hab : ab = collarCoframe ((ψ.moveLink L (β t)).velocityAt
          (ψ.moveLink L (β t) i s)) := by
        show T.coframe _ = _
        rw [hf, hqr, ψ.levelDiffeo_apply, one_mul]
        rfl
      have hA : A = fderiv ℝ (ψ.levelDiffeo hβ 1) (L i s, t) := by
        show fderiv ℝ _ (φ q) = _
        rw [hqr]
      rw [hab, hA]
      exact htr)
  rw [him] at key
  exact key

end AmbientMotion

namespace SwapTrack

variable {n : ℕ}

/-- Two links whose components agree up to a renumbering and a translation of the parameters
have the same points and the same velocities at them. -/
theorem carrier_eq_and_velocityAt_eq
    {A B : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (σ : Equiv.Perm (Fin n)) (c : ℝ) (h : ∀ i t, A i t = B (σ i) (t + c)) :
    A.carrier = B.carrier ∧ ∀ x, A.velocityAt x = B.velocityAt x := by
  have hB : ∀ i t, B i t = A (σ.symm i) (t - c) := fun i t => by
    rw [h, σ.apply_symm_apply, sub_add_cancel]
  have hmem : ∀ x, (∃ i s, A i s = x) ↔ ∃ i s, B i s = x := fun x =>
    ⟨fun ⟨i, s, e⟩ => ⟨σ i, s + c, (h i s).symm.trans e⟩,
      fun ⟨i, s, e⟩ => ⟨σ.symm i, s - c, (hB i s).symm.trans e⟩⟩
  refine ⟨Set.ext fun x => ?_, fun x => ?_⟩
  · simp only [Link.carrier, Set.mem_iUnion, Set.mem_range]
    exact hmem x
  · by_cases hx : ∃ i s, A i s = x
    · obtain ⟨i, s, rfl⟩ := hx
      rw [A.velocityAt_apply, h, B.velocityAt_apply]
      rw [show (A i : ℝ → EuclideanSpace ℝ (Fin 3)) = fun t => B (σ i) (t + c) from funext (h i),
        deriv_comp_add_const]
    · rw [Link.velocityAt, Link.velocityAt, dif_neg hx,
        dif_neg fun hx' => hx ((hmem x).2 hx')]

/-- The rotation of space by the angle `π a` about the vertical line through `(1/2, 0, 0)`. -/
def turn (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 / 2 + Real.cos (Real.pi * a) * (x 0 - 1 / 2) - Real.sin (Real.pi * a) * x 1,
    Real.sin (Real.pi * a) * (x 0 - 1 / 2) + Real.cos (Real.pi * a) * x 1, x 2]

/-- Rotations about one line compose by adding the angles. -/
theorem turn_turn (a b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    turn a (turn b x) = turn (a + b) x := by
  ext j
  fin_cases j <;> simp [turn, mul_add, Real.cos_add, Real.sin_add] <;> ring

/-- The rotation by the angle `0` is the identity. -/
theorem turn_zero (x : EuclideanSpace ℝ (Fin 3)) : turn 0 x = x := by
  ext j
  fin_cases j <;> simp [turn]

/-- Rotations by angles that differ by a full turn are equal. -/
theorem turn_add_two (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : turn (a + 2) x = turn a x := by
  have h : Real.pi * (a + 2) = Real.pi * a + 2 * Real.pi := by ring
  simp [turn, h]

/-- The rotation is smooth in the angle and the point. -/
theorem contDiff_turn :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => turn p.1 p.2 := by
  rw [contDiff_euclidean]
  intro j
  have hc : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Real.cos (Real.pi * p.1) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)
  have hs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Real.sin (Real.pi * p.1) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)
  have hx : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 i :=
    fun i => contDiff_euclidean.1 contDiff_snd i
  fin_cases j
  · show ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      1 / 2 + Real.cos (Real.pi * p.1) * (p.2 0 - 1 / 2) - Real.sin (Real.pi * p.1) * p.2 1
    exact (contDiff_const.add (hc.mul ((hx 0).sub contDiff_const))).sub (hs.mul (hx 1))
  · show ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      Real.sin (Real.pi * p.1) * (p.2 0 - 1 / 2) + Real.cos (Real.pi * p.1) * p.2 1
    exact (hs.mul ((hx 0).sub contDiff_const)).add (hc.mul (hx 1))
  · exact hx 2

/-- The motion by the rotations about the vertical line through `(1/2, 0, 0)`. -/
def motion : AmbientMotion where
  toFun := turn
  invFun a := turn (-a)
  contDiff_toFun := contDiff_turn
  contDiff_invFun := ContDiff.comp (g := fun p : ℝ × EuclideanSpace ℝ (Fin 3) => turn p.1 p.2)
    (f := fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (-p.1, p.2)) contDiff_turn
    (contDiff_fst.neg.prodMk contDiff_snd)
  left_inv a x := by rw [turn_turn, neg_add_cancel, turn_zero]
  right_inv a x := by rw [turn_turn, add_neg_cancel, turn_zero]
  map_zero := turn_zero

/-- The half turn carries each of two neighbouring circles to the other one, their parameters
being translated by `π`. -/
theorem turn_one_trivialLink (i : Fin 2) (t : ℝ) :
    turn 1 (trivialLink 2 i t) = trivialLink 2 (Equiv.swap 0 1 i) (t + Real.pi) := by
  show turn 1 (latticeCircle i t) = latticeCircle (Equiv.swap 0 1 i : Fin 2) (t + Real.pi)
  ext j
  fin_cases i <;> fin_cases j <;> simp [turn, latticeCircle] <;> ring

/-- Turning the moved link by one half turn less gives the same points and velocities. -/
theorem carrier_eq_and_velocityAt_eq_sub_one (b : ℝ) :
    (motion.moveLink (trivialLink 2) (b - 1)).carrier =
        (motion.moveLink (trivialLink 2) b).carrier ∧
      ∀ x, (motion.moveLink (trivialLink 2) (b - 1)).velocityAt x =
        (motion.moveLink (trivialLink 2) b).velocityAt x := by
  refine carrier_eq_and_velocityAt_eq (Equiv.swap 0 1) Real.pi fun i t => ?_
  show turn (b - 1) (trivialLink 2 i t) =
    turn b (trivialLink 2 (Equiv.swap 0 1 i) (t + Real.pi))
  rw [← turn_one_trivialLink, turn_turn, show b + 1 = b - 1 + 2 by ring, turn_add_two]

/-- The two circles after the half turn. -/
def swapped : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  motion.moveLink (trivialLink 2) 1

/-- The circles after the half turn have the points and velocities of the circles before it. -/
theorem carrier_eq_and_velocityAt_eq_swapped :
    (trivialLink 2).carrier = swapped.carrier ∧
      ∀ x, (trivialLink 2).velocityAt x = swapped.velocityAt x := by
  have h := carrier_eq_and_velocityAt_eq_sub_one 1
  rwa [sub_self, motion.moveLink_zero] at h

/-- The cylinder over the two circles, as a cobordism to the circles after the half turn. -/
def straight : LinkCobordism (trivialLink 2) swapped :=
  LinkCobordism.cylinderTo (trivialLink 2) swapped carrier_eq_and_velocityAt_eq_swapped.1
    carrier_eq_and_velocityAt_eq_swapped.2

/-- The track of the half turn. -/
def turned : LinkCobordism (trivialLink 2) swapped :=
  motion.track fun _ _ => rfl

/-- No isotopy that fixes both ends carries the cylinder onto the track: it would move the line
over a point of one circle to a path in the track, whose pull back to height `0` passes from that
circle to the other one. -/
theorem not_isotopicB : ¬ straight.IsotopicB turned := by
  rintro ⟨Ψ, -, -, hfix, him, -⟩
  set a := trivialLink 2 0 0 with ha
  have ha0 : a 0 = 1 / 4 := by
    show latticeCircle (0 : Fin 2) 0 0 = 1 / 4
    simp [latticeCircle]
  set g : ℝ → ℝ := fun s =>
    turn (-LinkCobordism.trackProfile (Ψ 1 (a, s)).2) (Ψ 1 (a, s)).1 0 with hg
  have hne : ∀ s, g s ≠ 1 / 2 := by
    intro s hs
    have hmem : Ψ 1 (a, s) ∈ turned.carrier := by
      rw [← him]
      exact ⟨(a, s), Set.mem_iUnion.2 ⟨0, 0, rfl⟩, rfl⟩
    have hmem' := (motion.mem_carrier_moveLink (trivialLink 2) _ _).1 hmem
    obtain ⟨i, t, ht⟩ := Set.mem_iUnion.1 hmem'
    have h : latticeCircle i t 0 = 1 / 2 :=
      (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) ht).trans hs
    rw [latticeCircle_apply_zero] at h
    have hc := Real.abs_cos_le_one t
    rw [abs_le] at hc
    rcases i with ⟨_ | _ | k, hk⟩ <;> push_cast at h <;> (try omega) <;> linarith
  have hcont : Continuous g := by
    have h1 : Continuous fun s : ℝ => Ψ 1 (a, s) :=
      (Ψ 1).continuous.comp (continuous_const.prodMk continuous_id)
    have h2 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) => turn p.1 p.2 0 :=
      (contDiff_euclidean.1 contDiff_turn 0).continuous
    exact Continuous.comp (g := fun p : ℝ × EuclideanSpace ℝ (Fin 3) => turn p.1 p.2 0)
      (f := fun s => (-LinkCobordism.trackProfile (Ψ 1 (a, s)).2, (Ψ 1 (a, s)).1)) h2
      (((LinkCobordism.contDiff_trackProfile.continuous.comp h1.snd).neg).prodMk h1.fst)
  have h0 : g 0 = 1 / 4 := by
    simp only [hg, hfix 1 (a, (0 : ℝ)) (Or.inl le_rfl)]
    rw [LinkCobordism.trackProfile_of_le (by norm_num), neg_zero, turn_zero, ha0]
  have h1 : g 1 = 3 / 4 := by
    simp only [hg, hfix 1 (a, (1 : ℝ)) (Or.inr le_rfl)]
    rw [LinkCobordism.trackProfile_of_ge (by norm_num)]
    simp [turn, ha0]
    norm_num
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
    (show (1 / 2 : ℝ) ∈ Set.Icc (g 0) (g 1) by rw [h0, h1]; constructor <;> norm_num)
  exact hne s hs

/-- The diffeomorphisms that turn each level, by angles that vanish below the height `0` in one
family and above the height `1` in the other, carry the cylinder onto the track with its
orientation; no isotopy fixing both ends does. -/
theorem exists_not_isotopicB :
    ∃ (L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2)
      (S S' : LinkCobordism L L')
      (ψ χ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ)),
      (ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => χ p.1 p.2)) ∧
      (∀ p, ψ 0 p = p ∧ χ 0 p = p) ∧
      (∀ u p, (p.2 ≤ 0 → ψ u p = p) ∧ (1 ≤ p.2 → χ u p = p)) ∧
      (ψ 1 '' S.carrier = S'.carrier ∧ χ 1 '' S.carrier = S'.carrier) ∧
      (∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
        IsPositiveChart S'.carrier S'.coframe V (ψ 1 ∘ φ) ∧
          IsPositiveChart S'.carrier S'.coframe V (χ 1 ∘ φ)) ∧
      ¬ S.IsotopicB S' := by
  have hθ := LinkCobordism.contDiff_trackProfile
  have hθ' : ContDiff ℝ ∞ fun t => LinkCobordism.trackProfile t - 1 := hθ.sub contDiff_const
  have hsm : ∀ {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β),
      ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) =>
        motion.levelDiffeo hβ p.1 p.2 := fun hβ =>
    (motion.contDiff_toFun.comp
      ((contDiff_fst.mul (hβ.comp (contDiff_snd.comp contDiff_snd))).prodMk
        (contDiff_fst.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd)
  have hS : ∀ {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β),
      motion.levelDiffeo hβ 1 '' straight.carrier =
        {p | p.1 ∈ (motion.moveLink (trivialLink 2) (β p.2)).carrier} :=
    fun hβ => motion.image_levelDiffeo _ hβ
  refine ⟨trivialLink 2, swapped, straight, turned, motion.levelDiffeo hθ,
    motion.levelDiffeo hθ', ⟨hsm hθ, hsm hθ'⟩, fun p => ?_, fun u p => ?_,
    ⟨hS hθ, (hS hθ').trans ?_⟩, fun V φ hφ => ⟨?_, ?_⟩, not_isotopicB⟩
  · constructor <;> rw [motion.levelDiffeo_apply, zero_mul, motion.map_zero]
  · constructor
    · intro hp
      rw [motion.levelDiffeo_apply, LinkCobordism.trackProfile_of_le (by linarith), mul_zero,
        motion.map_zero]
    · intro hp
      rw [motion.levelDiffeo_apply, LinkCobordism.trackProfile_of_ge (by linarith), sub_self,
        mul_zero, motion.map_zero]
  · exact Set.ext fun p => Set.ext_iff.1 (carrier_eq_and_velocityAt_eq_sub_one _).1 p.1
  · exact motion.isPositiveChart_levelDiffeo (trivialLink 2) hθ turned (fun _ _ => Iff.rfl)
      (fun _ => rfl) hφ
  · exact motion.isPositiveChart_levelDiffeo (trivialLink 2) hθ' turned
      (fun x t => (Set.ext_iff.1 (carrier_eq_and_velocityAt_eq_sub_one _).1 x).symm)
      (fun p => (congrArg collarCoframe
        ((carrier_eq_and_velocityAt_eq_sub_one _).2 p.1)).symm) hφ

end SwapTrack

end Knot
