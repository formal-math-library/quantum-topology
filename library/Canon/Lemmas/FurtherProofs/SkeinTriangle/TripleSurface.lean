/-
The surface of three changes in one ball, with arbitrary times.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.EquationPull
import Canon.Lemmas.Manifold.EquationSystem.Exists
import Canon.Lemmas.Manifold.EquationSystem.Pull
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.FurtherProofs.SingularCube.Changes

/-!
# The surface of three changes in one ball

A ball in a three-manifold shows the picture of a crossing, which is changed three times until it
shows the first picture again.  The changes happen one after the other at given times.  They give a
surface in the line times the manifold, which does not move off the ball and outside these times.

## Main result

* `FurtherProofs.SkeinTriangle.exists_tripleSurface`: local equations of this surface.
-/

open scoped Manifold ContDiff
open Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SkeinTriangle

open SingularCube Orbifold

variable {Q : SaddleEquations} {τ : Fin 3 → ℝ}

/-- The times of the change `i`, with the times of rest before and after it. -/
private def times (τ : Fin 3 → ℝ) (i : Fin 3) : Set ℝ :=
  {t | ∀ l, (i < l → τ l + 1 < t) ∧ (l < i → t < τ l)}

/-- The equation of the change `i`. -/
private def change (Q : SaddleEquations) (τ : Fin 3 → ℝ) (i : Fin 3)
    (x : ℝ × EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Q.moving (i : ℕ) (x.1 - τ i, x.2)

/-- A change has the equation of a picture where this holds after a translation. -/
private theorem isConformalAt_change {i : Fin 3} {j : ZMod 3} {x : ℝ × EuclideanSpace ℝ (Fin 3)}
    (h : IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (Q.moving (i : ℕ)) (Q.still j ∘ Prod.snd)
      (x.1 - τ i, x.2)) :
    IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (change Q τ i) (Q.still j ∘ Prod.snd) x :=
  h.comp (φ := fun x : ℝ × EuclideanSpace ℝ (Fin 3) => (x.1 - τ i, x.2))
    (ContDiff.contMDiff (by fun_prop))

/-- Between two changes both have the equation of a picture. -/
private theorem isConformalAt_change_of_lt {i l : Fin 3} (hil : i < l) {t : ℝ} (hi : t ∈ times τ i)
    (hl : t ∈ times τ l) (q : EuclideanSpace ℝ (Fin 3)) :
    IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (change Q τ i) (change Q τ l) (t, q) := by
  have h1 (i l : Fin 3) : i < l → ((i : ℕ) : ZMod 3) = (l : ℕ) - 1 ∨ i < 1 ∧ 1 < l := by
    revert i l
    decide
  obtain h1 | ⟨h1, h1'⟩ := h1 i l hil
  · have h2 := Q.isConformalAt_late (l : ℕ) (x := (t - τ l, q)) (.inl (by linarith [(hi l).1 hil]))
    exact (isConformalAt_change (Q.isConformalAt_early _ (.inl (by
      simpa using ((hl i).2 hil).le)))).trans (isConformalAt_change (h1 ▸ h2)).symm
  · linarith [(hi 1).1 h1, (hl 1).2 h1']

private theorem isConformalAt_change_still {i : Fin 3} {t : ℝ} (hi : t ∈ times τ i)
    {q : EuclideanSpace ℝ (Fin 3)} (h : t ∈ Ioo (τ 2) (τ 0 + 1) → 1 ≤ ‖q‖) :
    IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (change Q τ i) (Q.still 2 ∘ Prod.snd)
      (t, q) := by
  by_cases hq : 1 ≤ ‖q‖
  · have h1 := Q.isConformalAt_early (i : ℕ) (x := (t - τ i, q)) (.inr hq)
    have h2 := (Q.isConformalAt_still (i : ℕ) 2 hq).comp (x := (t, q)) contDiff_snd.contMDiff
    exact (isConformalAt_change h1).trans h2
  · rcases le_or_gt t (τ 2) with h1 | h1
    · obtain rfl : i = 2 := by
        by_contra h2
        linarith [(hi 2).1 (by omega)]
      exact isConformalAt_change (Q.isConformalAt_early _ (.inl (by simpa using h1)))
    · have h2 := not_lt.1 fun h2 => hq (h ⟨h1, h2⟩)
      obtain rfl : i = 0 := by
        by_contra h3
        linarith [(hi 0).2 (by omega)]
      have h4 := Q.isConformalAt_late (0 : ℕ) (x := (t - τ 0, q)) (.inl (by simp only; linarith))
      exact isConformalAt_change h4

private theorem isOpen_times (i : Fin 3) : IsOpen (times τ i) := by
  simp only [times, ofPred_forall, ofPred_and]
  exact isOpen_iInter_of_finite fun l =>
    (isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const continuous_id).inter
      (isOpen_iInter_of_finite fun _ => isOpen_lt continuous_id continuous_const)

private theorem isEquation_change (i : Fin 3) :
    IsEquation 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) {x | change Q τ i x = 0} (change Q τ i) := by
  let φ (x : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ × EuclideanSpace ℝ (Fin 3) := (x.1 - τ i, x.2)
  have hφ : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞ φ :=
    ContDiff.contMDiff (by fun_prop)
  have h := Q.isEquation_moving (i : ℕ)
  refine ⟨h.contMDiff.comp hφ, fun _ => .rfl, fun x hx => ?_⟩
  refine ((h.isEquationSystem fun _ : Unit => isOpen_univ).comp_of_surjective hφ
    fun x v => ⟨v, ?_⟩).surjective (i := ()) trivial ((h.eq_zero_iff _).1 hx)
  rw [mfderiv_eq_fderiv, ((hasFDerivAt_fst.sub_const _).prodMk hasFDerivAt_snd).fderiv]
  rfl

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
  {B : EuclideanSpace ℝ (Fin 3) → Y} {L : Set Y} {e : Y → ℂ}

/-- **The surface of three changes** in the line times `Y`, with local equations.  In the ball `B`
the picture `2` changes to the pictures `1`, `0` and `2`. -/
theorem exists_tripleSurface (hB : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ B) (hBi : Injective B)
    (he : IsEquation (𝓡 3) L e) (heB : ∀ q, IsConformalAt (𝓡 3) (e ∘ B) (Q.still 2) q)
    (h₁ : τ 2 + 1 < τ 1) (h₀ : τ 1 + 1 < τ 0) :
    ∃ D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y),
      (∀ (t : ℝ) (y : Y) (k : D.Index), (t ∈ Ioo (τ 2) (τ 0 + 1) → y ∉ B '' ball 0 1) →
        (t, y) ∈ D.source k →
          IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (D.equation k) (e ∘ Prod.snd) (t, y)) ∧
      ∀ (i : Fin 3) (t : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (k : D.Index),
        (∀ l, (i < l → τ l + 1 < t) ∧ (l < i → t < τ l)) → (t, B q) ∈ D.source k →
          IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (fun x => D.equation k (x.1, B x.2))
            (fun x => Q.moving (i : ℕ) (x.1 - τ i, x.2)) (t, q) := by
  let G (x : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ × Y := (x.1, B x.2)
  have hG : IsLocalDiffeomorph 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ G := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact fun x => ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph x.1).prodMap (hB x.2)
  have hGi : Injective G := fun x y h =>
    Prod.ext (Prod.ext_iff.1 h).1 (hBi (Prod.ext_iff.1 h).2)
  let H : ℝ × Y → ℝ × EuclideanSpace ℝ (Fin 3) := invFunOn G univ
  have hH (x) : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞ H
      (G x) := isLocalDiffeomorphAt_invFunOn isOpen_univ hGi.injOn (mem_univ x) (hG x)
  have hHG (x) : H (G x) = x := hGi.injOn.leftInvOn_invFunOn (mem_univ x)
  let U (k : Option (Fin 3)) : Set (ℝ × Y) :=
    k.elim {p | p.1 ∈ Icc (τ 2) (τ 0 + 1) → p.2 ∉ B '' closedBall 0 1} fun i =>
      G '' {x | x.1 ∈ times τ i}
  let f (k : Option (Fin 3)) : ℝ × Y → ℂ := k.elim (e ∘ Prod.snd) fun i => change Q τ i ∘ H
  have hf (i : Fin 3) : f (some i) ∘ G = change Q τ i :=
    funext fun x => congrArg (change Q τ i) (hHG x)
  have hU : ∀ k, IsOpen (U k) := by
    rintro (_ | i)
    · have h := ((isClosed_Icc (a := τ 2) (b := τ 0 + 1)).prod
        ((isCompact_closedBall 0 1).image hB.contMDiff.continuous).isClosed).isOpen_compl
      exact (congrArg IsOpen (ext fun p => not_and)).mp h
    · exact hG.isOpenMap _ ((isOpen_times i).preimage continuous_fst)
  -- the equations in the ball
  have h1 {i : Fin 3} {x} (hx : x.1 ∈ times τ i) (h : x.1 ∈ Ioo (τ 2) (τ 0 + 1) → 1 ≤ ‖x.2‖) :
      IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (f (some i)) (e ∘ Prod.snd) (G x) := by
    refine .of_comp ?_ (hG x)
    rw [hf]
    exact (isConformalAt_change_still hx h).trans
      ((heB x.2).comp (x := x) contDiff_snd.contMDiff).symm
  have h2 {i l : Fin 3} {x} (hi : x.1 ∈ times τ i) (hl : x.1 ∈ times τ l) :
      IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (f (some i)) (f (some l)) (G x) := by
    refine .of_comp ?_ (hG x)
    rw [hf, hf]
    obtain h | rfl | h := lt_trichotomy i l
    · exact isConformalAt_change_of_lt h hi hl x.2
    · exact .refl _ _
    · exact (isConformalAt_change_of_lt h hl hi x.2).symm
  have h3 {i : Fin 3} {p} (hp : p ∈ U none) (hi : p ∈ U (some i)) :
      IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (f (some i)) (f none) p := by
    obtain ⟨x, hx, rfl⟩ := hi
    refine h1 hx fun h => le_of_not_gt fun h4 => hp (Ioo_subset_Icc_self h) ⟨x.2, ?_, rfl⟩
    exact mem_closedBall_zero_iff.2 h4.le
  have hc : ∀ k l p, p ∈ U k → p ∈ U l → IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (f k) (f l) p := by
    rintro (_ | i) (_ | l) p hp hp'
    · exact .refl _ _
    · exact (h3 hp hp').symm
    · exact h3 hp' hp
    · obtain ⟨x, hx, rfl⟩ := hp
      obtain ⟨x', hx', h⟩ := hp'
      exact h2 hx (hGi h ▸ hx')
  refine ⟨{ zeros := {p | ∃ k, p ∈ U k ∧ f k p = 0}
            Index := Option (Fin 3)
            source := U
            equation := f
            isEquationSystem := ⟨hU, ?_, fun {k p} hp => ⟨fun h => ⟨k, hp, h⟩, fun ⟨l, hl, h⟩ =>
              (hc k l p hp hl).eq_zero_iff.2 h⟩, ?_, fun {k l p} => hc k l p⟩
            exists_mem_source := ?_ }, ?_, ?_⟩
  · rintro (_ | i) p hp
    · exact (he.contMDiff.comp contMDiff_snd).contMDiffAt.contMDiffWithinAt
    · obtain ⟨x, -, rfl⟩ := hp
      exact ((isEquation_change i).contMDiff.contMDiffAt.comp (G x)
        (hH x).contMDiffAt).contMDiffWithinAt
  · rintro (_ | i) p hp ⟨l, hl, h0⟩
    · have h4 := (hc none l p hp hl).eq_zero_iff.2 h0
      exact ((he.isEquationSystem fun _ : Unit => isOpen_univ).comp_of_surjective
        (φ := (Prod.snd : ℝ × Y → Y)) contMDiff_snd fun p => by
          rw [mfderiv_snd]
          exact Prod.snd_surjective).surjective (i := ()) trivial ((he.eq_zero_iff _).1 h4)
    · have h4 := (hc (some i) l p hp hl).eq_zero_iff.2 h0
      obtain ⟨x, -, rfl⟩ := hp
      have h5 := mfderiv_comp (G x) ((isEquation_change (Q := Q) (τ := τ)
        i).contMDiff.mdifferentiableAt (by simp)) ((hH x).contMDiffAt.mdifferentiableAt (by simp))
      refine (congrArg (Surjective ∘ DFunLike.coe) h5).mpr ?_
      exact ((isEquation_change i).surjective _ h4).comp
        ((hH x).mfderivToContinuousLinearEquiv (by simp)).surjective
  · rintro ⟨t, y⟩
    by_cases h : t ∈ Icc (τ 2) (τ 0 + 1) ∧ y ∈ B '' closedBall 0 1
    · obtain ⟨-, q, -, rfl⟩ := h
      have h4 : ∃ i, t ∈ times τ i := by
        rcases lt_or_ge t (τ 1) with h5 | h5
        · exact ⟨2, fun l => by fin_cases l <;> simp <;> linarith⟩
        · rcases lt_or_ge t (τ 0) with h6 | h6
          · exact ⟨1, fun l => by fin_cases l <;> simp <;> linarith⟩
          · exact ⟨0, fun l => by fin_cases l <;> simp <;> linarith⟩
      obtain ⟨i, hi⟩ := h4
      exact ⟨some i, (t, q), hi, rfl⟩
    · exact ⟨none, fun h4 h5 => h ⟨h4, h5⟩⟩
  · rintro t y (_ | i) h hp
    · exact .refl _ _
    · obtain ⟨x, hx, h4⟩ := hp
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h4
      exact h1 hx fun h5 => le_of_not_gt fun h6 => h h5 ⟨x.2, mem_ball_zero_iff.2 h6, rfl⟩
  · intro i t q k hi hk
    have h4 := (hc k (some i) (G (t, q)) hk ⟨(t, q), hi, rfl⟩).comp (x := (t, q)) hG.contMDiff
    rw [hf] at h4
    exact h4

end FurtherProofs.SkeinTriangle
