/-
Loops pushed off discs and loops that avoid the bad points of the discs.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Match.DefectCochain
import Mathlib.Topology.Homotopy.Basic

/-!
# Loops through a squashed surface

Let the bad points of each disc of a surface lie within a distance `ρ` of a point `x` of it.  A
loop that avoids them and the path of the centre from `x` to `q` is then, pushed off the discs from
`q`, homotopic to itself among the good points.  So the image of every loop homotopic to such a
line off the centres is homotopic to the line.

## Main results

* `FloerTheory.NegativeDefinite.exists_squashMap`: the squashing map to the good points.
* `FloerTheory.NegativeDefinite.homotopic_squashMap`: the homotopy.
* `FloerTheory.NegativeDefinite.loopValue_eq_of_homotopic`: a closed cochain on homotopic loops.
-/

open Set Function Metric AlgebraicTopology FloerAnalysis PoleDegree
open scoped Topology Real

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- **A closed cochain on homotopic loops.** -/
theorem loopValue_eq_of_homotopic {Z : Type} [TopologicalSpace Z] {φ : singularCochain Z ℚ 1}
    (hφ : singularCoboundary ℚ Z ℚ 1 φ = 0) {f g : C(Circle, Z)} (h : f.Homotopic g) :
    loopValue φ f = loopValue φ g := by
  obtain ⟨H⟩ := h
  have hG := loopValue_eq_of_homotopy hφ H.toContinuousMap
  rwa [show H.toContinuousMap.comp (SpinC.annulusRim 0) = f from
      ContinuousMap.ext fun z => H.map_zero_left z,
    show H.toContinuousMap.comp (SpinC.annulusRim 1) = g from
      ContinuousMap.ext fun z => H.map_one_left z] at hG

/-- **A function without zeros turns alike along homotopic loops.** -/
theorem winds_iff_of_homotopic {Z : Type*} [TopologicalSpace Z] {f g : C(Circle, Z)}
    (h : f.Homotopic g) {ν : Z → ℂ} (hν : Continuous ν) (h0 : ∀ p, ν p ≠ 0) {m : ℤ} :
    Winds (fun θ => ν (f (Circle.exp θ))) m ↔ Winds (fun θ => ν (g (Circle.exp θ))) m := by
  suffices key : ∀ {f g : C(Circle, Z)}, f.Homotopic g →
      Winds (fun θ => ν (f (Circle.exp θ))) m → Winds (fun θ => ν (g (Circle.exp θ))) m from
    ⟨key h, key h.symm⟩
  rintro f g ⟨H⟩ hw
  have h1 := SpinClass.winds_of_homotopy
    (G := fun τ θ => ν (H (projIcc (0 : ℝ) 1 zero_le_one τ, Circle.exp θ)))
    ((hν.comp (H.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
      (Circle.exp.continuous.comp continuous_snd)))).continuousOn)
    (fun _ _ _ => h0 _) (fun τ _ θ => by simp only [Circle.periodic_exp θ]) (n := m)
    (by simpa using hw)
  simpa using h1

variable {X : Type} [TopologicalSpace X] [T2Space X] {κ : Type} [Finite κ]
  {e : κ → OpenPartialHomeomorph X ℂ} (he : ∀ k, closedBall (0 : ℂ) 1 ⊆ (e k).target)
  (hd : Pairwise fun j k => Disjoint (closedDisc e j) (closedDisc e k))
include he hd

/-- **The squashing map to the good points.**  When the centres and the bad points off the open
discs are left out and the circles are good, squashing maps to the good points. -/
theorem exists_squashMap {q : κ → ℂ} (hq : ∀ k, ‖q k‖ < 1) {E B : Set X}
    (hqE : ∀ k, (e k).symm (q k) ∈ E) (hBE : ∀ p ∈ B, (∀ k, p ∉ openDisc e k) → p ∈ E)
    (hBs : ∀ k u, ‖u‖ = 1 → (e k).symm u ∉ B) :
    ∃ sq : C(↥Eᶜ, ↥Bᶜ), ∀ p, (sq p : X) = squash e q p := by
  have hne : ∀ (p : ↥Eᶜ) k, (p : X) ≠ (e k).symm (q k) := fun p k h => p.2 (h ▸ hqE k)
  have hgood : ∀ p : ↥Eᶜ, squash e q p ∈ Bᶜ := fun p hB => by
    by_cases hin : ∃ k, (p : X) ∈ closedDisc e k
    · obtain ⟨k, hk⟩ := hin
      rw [squash_of_mem hd hk] at hB
      obtain ⟨u, hu, hpu⟩ := hk
      refine hBs k _ (norm_rayExit (hq k) fun h => hne p k ?_) hB
      rw [← h, ← hpu, (e k).right_inv (he k hu)]
    · rw [squash, discMap_of_forall_notMem fun k hk => hin ⟨k, hk⟩] at hB
      exact p.2 (hBE _ hB fun k hk => hin ⟨k, image_mono ball_subset_closedBall hk⟩)
  exact ⟨⟨fun p => ⟨_, hgood p⟩, Continuous.subtype_mk
    ((continuousOn_squash he hd (A := Unit) (c := fun _ => q) continuous_const
      fun _ => hq).comp_continuous (f := fun p : ↥Eᶜ => ((), (p : X))) (by fun_prop) hne) _⟩,
    fun p => rfl⟩

/-- **The homotopy.**  A loop `f` homotopic off the left out points to a line which avoids the bad
points and the path of the centres from `x` to `q` is, squashed, homotopic to the line among the
good points, when the bad points of the discs lie within `ρ` of `x` and the line does not. -/
theorem homotopic_squashMap {E B : Set X} {sq : C(↥Eᶜ, ↥Bᶜ)} {x q : κ → ℂ}
    (hsq : ∀ p, (sq p : X) = squash e q p) (c : C(unitInterval, κ → ℂ)) (hc : ∀ τ k, ‖c τ k‖ < 1)
    (hc0 : c 0 = x) (hc1 : c 1 = q) {ρ : κ → ℝ} (hxρ : ∀ k, ‖x k‖ + ρ k ≤ 1)
    (hB : ∀ k u, ‖u‖ ≤ 1 → (e k).symm u ∈ B → ‖u - x k‖ < ρ k) {f ℓ : C(Circle, ↥Eᶜ)}
    (hf : f.Homotopic ℓ) {ℓ₀ : C(Circle, ↥Bᶜ)} (hℓ₀ : ∀ z, (ℓ₀ z : X) = ℓ z)
    (hℓc : ∀ z τ k, (ℓ z : X) ≠ (e k).symm (c τ k))
    (hℓx : ∀ z k u, ‖u‖ ≤ 1 → (ℓ z : X) = (e k).symm u → ρ k ≤ ‖u - x k‖) :
    (sq.comp f).Homotopic ℓ₀ := by
  have hℓB : ∀ z, (ℓ z : X) ∉ B := fun z => hℓ₀ z ▸ (ℓ₀ z).2
  have hnorm : ∀ k u, ‖u‖ = 1 → ρ k ≤ ‖u - x k‖ := fun k u hu => by
    have := norm_sub_norm_le u (x k)
    linarith [hxρ k]
  have hℓq : ∀ (τ : unitInterval) z k, (ℓ z : X) ≠ (e k).symm (c τ k) := fun τ z k => hℓc z τ k
  -- moving the centres
  have hmove : ∀ q' : unitInterval × Circle, squash e (c q'.1) (ℓ q'.2) ∈ Bᶜ := fun ⟨τ, z⟩ h => by
    by_cases hin : ∃ k, (ℓ z : X) ∈ closedDisc e k
    · obtain ⟨k, hk⟩ := hin
      rw [squash_of_mem hd hk] at h
      obtain ⟨u, hu, hpu⟩ := hk
      have h1 := norm_rayExit (hc τ k) (u := e k (ℓ z)) fun e' => hℓq τ z k (by
        rw [← e', ← hpu, (e k).right_inv (he k hu)])
      exact (hnorm k _ h1).not_gt (hB k _ h1.le h)
    · rw [squash, discMap_of_forall_notMem fun k hk => hin ⟨k, hk⟩] at h
      exact hℓB z h
  let G₁ : C(unitInterval × Circle, ↥Bᶜ) := ⟨fun q' => ⟨_, hmove q'⟩, Continuous.subtype_mk
    ((continuousOn_squash he hd c.continuous hc).comp_continuous
      (f := fun q' : unitInterval × Circle => (q'.1, (ℓ q'.2 : X)))
      (continuous_fst.prodMk (continuous_subtype_val.comp (ℓ.continuous.comp continuous_snd)))
      fun q' k => hℓq q'.1 q'.2 k) _⟩
  -- pushing from `x`
  have hx : ∀ k, ‖x k‖ < 1 := fun k => hc0 ▸ hc 0 k
  have hpush : ∀ q' : unitInterval × Circle, slide e x q'.1 (ℓ q'.2) ∈ Bᶜ := fun ⟨τ, z⟩ h => by
    by_cases hin : ∃ k, (ℓ z : X) ∈ closedDisc e k
    · obtain ⟨k, u, hu, hpu⟩ := hin
      have hne : u ≠ x k := fun e' => hℓq 0 z k (by rw [← hpu, hc0, e'])
      obtain ⟨v, hv, hve, hvx⟩ := slide_mem_disc he hd (hx k) (mem_closedBall_zero_iff.1 hu) hne τ.2
      rw [← hpu, hve] at h
      exact ((hℓx z k u (mem_closedBall_zero_iff.1 hu) hpu.symm).trans hvx).not_gt (hB k v hv h)
    · rw [slide, discMap_of_forall_notMem fun k hk => hin ⟨k, hk⟩] at h
      exact hℓB z h
  let G₂ : C(unitInterval × Circle, ↥Bᶜ) := ⟨fun q' => ⟨_, hpush q'⟩, Continuous.subtype_mk
    ((continuousOn_slide he hd hx).comp_continuous
      (f := fun q' : unitInterval × Circle => (q'.1, (ℓ q'.2 : X)))
      (continuous_fst.prodMk (continuous_subtype_val.comp (ℓ.continuous.comp continuous_snd)))
      fun q' k => by simpa [hc0] using hℓq 0 q'.2 k) _⟩
  let mid : C(Circle, ↥Bᶜ) := G₂.comp (SpinC.annulusRim 1)
  have h₁ : mid.Homotopic (sq.comp ℓ) := ⟨{
    toContinuousMap := G₁
    map_zero_left := fun z => Subtype.ext (by
      show squash e (c 0) (ℓ z) = slide e x ((1 : unitInterval) : ℝ) (ℓ z)
      rw [hc0, Icc.coe_one, slide_one])
    map_one_left := fun z => Subtype.ext (by
      show squash e (c 1) (ℓ z) = (sq (ℓ z) : X)
      rw [hc1, hsq]) }⟩
  have h₂ : ℓ₀.Homotopic mid := ⟨{
    toContinuousMap := G₂
    map_zero_left := fun z => Subtype.ext (by
      show slide e x ((0 : unitInterval) : ℝ) (ℓ z) = (ℓ₀ z : X)
      rw [Icc.coe_zero, slide_zero e he, hℓ₀])
    map_one_left := fun z => rfl }⟩
  exact ((ContinuousMap.Homotopic.refl sq).comp hf).trans (h₂.trans h₁).symm

end FloerTheory.NegativeDefinite

end
