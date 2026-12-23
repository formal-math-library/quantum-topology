/-
The framed cycle of flattened tetrahedra over a hyperbolic manifold.
-/
import Canon.Lemmas.ExtendedBloch.Decorated.PotentialSimplex
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.EdgePoints
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.RefinedValue
import Canon.Lemmas.FurtherNotions.FilledCusps.Removal

/-!
# Framed cycles of flattenings

Flattenings of the shapes of an idealization may have a log-parameter that is not zero along a
closed path in the link of a vertex, if the point at infinity of the vertex is not a parabolic fixed
point and the path does not lift to a closed path. Then the potentials of the flattenings depend on
the lifts of the tetrahedra under the group, and they give a cycle of framed simplices.

## Main results

* `FurtherNotions.FilledCusps.exists_liftedPotentials`.
* `FurtherNotions.FilledCusps.exists_framed_cycle`.
-/

noncomputable section

open Finsupp Hyperbolic Hyperbolic.CompleteStructure DecoratedSimplex StrongFlattening
  FlattenedBloch
open scoped MatrixGroups

namespace FurtherNotions.FilledCusps

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {K : OrderedGluing}
  {f : K.Space → CuspCompactification S.Γ} {eps : Fin K.numTet → ℤ}
  {F : Fin K.numTet → Flattening}

/-- The elements of the group that glue the faces of an idealization can be chosen inverse to one
another. -/
theorem exists_glue_inv (hΓ : S.IsOriented) (D : IdealizationData S.Γ K f) :
    letI := infinityAction hΓ
    ∃ γ : Fin K.numTet × Fin 4 → S.Γ, (∀ φ, γ (K.partner φ) = (γ φ)⁻¹) ∧
      (∀ φ j, γ φ • D.point φ.1 (φ.2.succAbove j) =
        D.point (K.partner φ).1 ((K.partner φ).2.succAbove j)) ∧
      ∀ φ i j, i < j →
        γ φ • D.lift φ.1 (stdSimplex.edgeMiddle (φ.2.succAbove i) (φ.2.succAbove j)) =
          D.lift (K.partner φ).1 (stdSimplex.edgeMiddle ((K.partner φ).2.succAbove i)
            ((K.partner φ).2.succAbove j)) := by
  let _ := infinityAction hΓ
  choose γ h₁ h₂ using D.exists_glue_edgeMiddle hΓ
  refine ⟨γ, fun φ => eq_inv_of_mul_eq_one_left ?_, h₁, h₂⟩
  have h := h₂ (K.partner φ) 0 1 (by decide)
  rw [← h₂ φ 0 1 (by decide), K.partner_partner, smul_smul] at h
  exact Subtype.ext (S.free _ (γ (K.partner φ) * γ φ).2 _ h)

/-- **Potentials of a flattening at filled cusps.** If the log-parameter is zero along the closed
paths at the parabolic fixed points and along those that lift to closed paths, there are potentials
for the lifts of the tetrahedra under the group, which do not depend on the lift at parabolic fixed
points. -/
theorem exists_liftedPotentials (hΓ : S.IsOriented) {D : IdealizationData S.Γ K f}
    (he : K.IsOrientation eps)
    (hlink : ∀ (m : ℕ) (γ : Fin (m + 1) → Fin K.numTet × Fin 4 × Fin 4) (a : Fin (m + 1) → Fin 4),
      K.IsLinkCurve γ a → (IsParabolicFixedPoint S.Γ (D.point (γ 0).1 (a 0)) ∨
        ∃ g : Fin (m + 1) → SL(2, ℂ), (∀ k, moebius (g k) ∈ S.Γ) ∧ ∀ k j,
          moebiusAtInfinity (g k) (D.point (γ k).1 ((γ k).2.2.succAbove j)) =
            moebiusAtInfinity (g (k + 1)) (D.point (γ (k + 1)).1 ((γ (k + 1)).2.1.succAbove j))) →
      ∑ k, OrderedGluing.cornerSign (eps (γ k).1) (a k) (γ k).2.1 (γ k).2.2 • eps (γ k).1 •
        (F (γ k).1).edgeParam (a k) (OrderedGluing.fourth (a k) (γ k).2.1 (γ k).2.2) = 0)
    {γ : Fin K.numTet × Fin 4 → S.Γ} (hγ : ∀ φ, γ (K.partner φ) = (γ φ)⁻¹) :
    letI := infinityAction hΓ
    (∀ φ j, γ φ • D.point φ.1 (φ.2.succAbove j) =
      D.point (K.partner φ).1 ((K.partner φ).2.succAbove j)) →
    ∃ c : S.Γ → Fin K.numTet → Fin 4 → ℂ,
      (∀ g t a, IsParabolicFixedPoint S.Γ (D.point t a) → c g t a = c 1 t a) ∧
      ∀ g φ k, sideLog (F φ.1) (φ.2.succAbove k) φ.2 + c g φ.1 (φ.2.succAbove k) =
        sideLog (F (K.partner φ).1) ((K.partner φ).2.succAbove k) (K.partner φ).2 +
          c (g * (γ φ)⁻¹) (K.partner φ).1 ((K.partner φ).2.succAbove k) := by
  classical
  let _ := infinityAction hΓ
  intro hpt
  have hpar : ∀ (g : S.Γ) p, IsParabolicFixedPoint S.Γ p → IsParabolicFixedPoint S.Γ (g • p) :=
    fun g p => CuspidalHalfSpace.isParabolicFixedPoint_moebiusAtInfinity (moebius_lift_mem hΓ g)
  obtain ⟨c, hc⟩ := exists_invariant_potential
    (σ := fun x : S.Γ × (Fin K.numTet × Fin 4) × Fin 3 =>
      (x.1 * (γ x.2.1)⁻¹, (K.partner x.2.1, x.2.2)))
    (ctx := fun x =>
      (if IsParabolicFixedPoint S.Γ (D.point x.2.1.1 (x.2.1.2.succAbove x.2.2)) then 1 else x.1,
        (x.2.1.1, x.2.1.2.succAbove x.2.2)))
    (Q := fun x => sideLog (F x.2.1.1) (x.2.1.2.succAbove x.2.2) x.2.1.2)
    (fun x hx => K.partner_ne x.2.1 (congrArg (fun y => y.2.1) hx))
    (fun x => by simp only [hγ, K.partner_partner, inv_inv, inv_mul_cancel_right]) fun m x hx => by
      have ht : ∀ k, (x k).1.2.1.1 = (x k).2.2.1.1 := fun k => congrArg (fun y => y.2.1) (hx k).1
      have ha : ∀ k, (x k).1.2.1.2.succAbove (x k).1.2.2 = (x k).2.2.1.2.succAbove (x k).2.2.2 :=
        fun k => congrArg (fun y => y.2.2) (hx k).1
      have h := isLinkCurve_of_sides (F := F) he (x := fun k => (x k).1.2) (y := fun k => (x k).2.2)
        ht ha fun k => congrArg Prod.snd (hx k).2.2
      refine h.2.trans (hlink m _ _ h.1 (or_iff_not_imp_left.2 fun h0 => ?_))
      have hn : ∀ k, ¬ IsParabolicFixedPoint S.Γ
          (D.point (x k).1.2.1.1 ((x k).1.2.1.2.succAbove (x k).1.2.2)) := fun k => by
        induction k using Fin.induction with
        | zero => exact h0
        | succ k ih =>
          rw [← Fin.coeSucc_eq_succ, ← (hx k.castSucc).2.2]
          rw [ht, ha] at ih
          refine fun h => ih ?_
          rw [← inv_smul_smul (γ (x k.castSucc).2.2.1) (D.point _ _), hpt]
          exact hpar _ _ h
      refine ⟨fun k => (lift hΓ).toFun (x k).1.1, fun k => moebius_lift_mem hΓ _, fun k j => ?_⟩
      show (x k).1.1 • D.point (x k).1.2.1.1 ((x k).2.2.1.2.succAbove j) =
        (x (k + 1)).1.1 • D.point (x (k + 1)).1.2.1.1 ((x (k + 1)).1.2.1.2.succAbove j)
      have h1 : (x k).1.1 = (x k).2.1 := by
        have h := congrArg Prod.fst (hx k).1
        dsimp only at h
        rwa [← ht k, ← ha k, if_neg (hn k), if_neg (hn k)] at h
      rw [← (hx k).2.2, h1, ht k]
      dsimp only
      rw [← hpt, smul_smul, inv_mul_cancel_right]
  refine ⟨fun g t a => c (if IsParabolicFixedPoint S.Γ (D.point t a) then 1 else g, (t, a)),
    fun g t a h => ?_, fun g φ k => hc (g, (φ, k))⟩
  simp only [if_pos h]

/-- The signed sum of glued framed simplices has boundary zero in the coinvariants. -/
theorem mapDomain_framedBoundary_eq_zero (hΓ : S.IsOriented) (he : K.IsOrientation eps)
    {Δ : Fin K.numTet → FramedSimplex S.Γ 4} {γ : Fin K.numTet × Fin 4 → S.Γ} :
    letI := framedAction hΓ 3
    (∀ φ, γ φ • (Δ φ.1).face φ.2 = (Δ (K.partner φ).1).face (K.partner φ).2) →
    mapDomain (Quotient.mk'' : FramedSimplex S.Γ 3 →
        MulAction.orbitRel.Quotient S.Γ (FramedSimplex S.Γ 3))
      (linearCombination ℤ (framedBoundary 3) (∑ t, single (Δ t) (eps t))) = 0 := by
  let _ := framedAction hΓ 3
  intro h
  have e : mapDomain (Quotient.mk'' : FramedSimplex S.Γ 3 →
        MulAction.orbitRel.Quotient S.Γ (FramedSimplex S.Γ 3))
      (linearCombination ℤ (framedBoundary 3) (∑ t, single (Δ t) (eps t))) =
      ∑ φ : Fin K.numTet × Fin 4, single (Quotient.mk'' ((Δ φ.1).face φ.2))
        (eps φ.1 * (-1) ^ (φ.2 : ℕ)) := by
    simp only [map_sum, linearCombination_single, framedBoundary, Finset.smul_sum, smul_single,
      mapDomain_finsetSum, mapDomain_single, smul_eq_mul, mul_one, Fintype.sum_prod_type]
  rw [e]
  refine Finset.sum_involution (fun φ _ => K.partner φ) (fun φ _ => ?_)
    (fun φ _ _ => K.partner_ne φ) (fun _ _ => Finset.mem_univ _) fun φ _ => K.partner_partner φ
  rw [he.2 φ, ← h φ, show (Quotient.mk'' (γ φ • (Δ φ.1).face φ.2) :
    MulAction.orbitRel.Quotient S.Γ (FramedSimplex S.Γ 3)) = Quotient.mk'' ((Δ φ.1).face φ.2) from
      Quotient.sound' (MulAction.orbitRel_apply.2 ⟨γ φ, rfl⟩), ← single_add, add_neg_cancel,
    single_zero]

/-- **The framed cycle of a flattening at filled cusps.** Flattenings of the shapes of an
idealization with parity zero along all closed normal paths, and with log-parameter zero along the
closed paths at the parabolic fixed points and along those that lift to closed paths, are those of a
framed cycle. -/
theorem exists_framed_cycle (hΓ : S.IsOriented) {D : IdealizationData S.Γ K f}
    (he : K.IsOrientation eps) (hF : ∀ t, (F t).z = D.shape t)
    (hparity : ∀ (m : ℕ) (γ : Fin (m + 1) → Fin K.numTet × Fin 4 × Fin 4), K.IsNormalPath γ →
      (∀ k, (γ k).2.1 ≠ (γ k).2.2) → ∑ k, (F (γ k).1).edgeParity (γ k).2.1 (γ k).2.2 = 0)
    (hlink : ∀ (m : ℕ) (γ : Fin (m + 1) → Fin K.numTet × Fin 4 × Fin 4) (a : Fin (m + 1) → Fin 4),
      K.IsLinkCurve γ a → (IsParabolicFixedPoint S.Γ (D.point (γ 0).1 (a 0)) ∨
        ∃ g : Fin (m + 1) → SL(2, ℂ), (∀ k, moebius (g k) ∈ S.Γ) ∧ ∀ k j,
          moebiusAtInfinity (g k) (D.point (γ k).1 ((γ k).2.2.succAbove j)) =
            moebiusAtInfinity (g (k + 1)) (D.point (γ (k + 1)).1 ((γ (k + 1)).2.1.succAbove j))) →
      ∑ k, OrderedGluing.cornerSign (eps (γ k).1) (a k) (γ k).2.1 (γ k).2.2 • eps (γ k).1 •
        (F (γ k).1).edgeParam (a k) (OrderedGluing.fourth (a k) (γ k).2.1 (γ k).2.2) = 0) :
    letI := framedAction hΓ 3
    ∃ c : FramedSimplex S.Γ 4 →₀ ℤ,
      mapDomain (Quotient.mk'' : FramedSimplex S.Γ 3 →
          MulAction.orbitRel.Quotient S.Γ (FramedSimplex S.Γ 3))
        (linearCombination ℤ (framedBoundary 3) c) = 0 ∧
      ∀ {A : Type} [AddCommGroup A] (Φ : ℂ → ℤ → ℤ → A),
        evalChain Φ (c.mapDomain FramedSimplex.toSimplex) =
          ∑ t, eps t • Φ (F t).z.1 (F t).p (F t).q := by
  let _ := framedAction hΓ 3
  obtain ⟨γ, hγ, hpt, hmid⟩ := exists_glue_inv hΓ D
  obtain ⟨c, hc, hc'⟩ := exists_liftedPotentials hΓ he hlink hγ hpt
  obtain ⟨s, hs, hs'⟩ := exists_tetrahedron_signs he hparity
  let V : Fin K.numTet → Fin 4 → SignedVec := fun t a =>
    .mk (PreBloch.coord (D.point t a)) (coord_ne_zero _)
  have hV : ∀ t a, (V t a).point = D.point t a := fun t a =>
    (SignedVec.point_mk _ _).trans (pointOf_coord _)
  have hne : ∀ t a b, a ≠ b → areaSq (V t a) (V t b) ≠ 0 := fun t a b h =>
    SignedVec.areaSq_ne_zero (by rw [hV, hV]; exact (D.distinct t).ne h)
  choose σ hσV hσ using fun t => exists_hasPotentials (F := F t) (hne t)
    (by rw [hF]; exact IsCuspCoordinates.ratio_vertexVectors D hV hne t) (c 1 t) (hs t)
  have hσp : ∀ t a, ((σ t).vertex a).point = D.point t a := fun t a => by
    obtain ⟨r, hr⟩ := hσV t a
    rw [hr, point_scale, hV]
  let Δ : Fin K.numTet → FramedSimplex S.Γ 4 := fun t =>
    { toSimplex := σ t
      label := fun a g => -(c g t a - c 1 t a) / 2
      label_one := fun a => by simp
      label_eq_zero := fun a h => funext fun g => by
        rw [hσp] at h
        simp [hc g t a h]
      mark := fun a b =>
        if a = b then none else some (D.lift t (stdSimplex.edgeMiddle (min a b) (max a b)))
      mark_self := fun a => if_pos rfl
      mark_ne_none := fun a b h => by simp [h] }
  refine ⟨∑ t, single (Δ t) (eps t), mapDomain_framedBoundary_eq_zero (γ := γ) hΓ he fun φ => ?_,
    fun Φ => ?_⟩
  · refine FramedSimplex.ext' ?_ (funext fun k => funext fun g => ?_)
      (funext fun k => funext fun k' => ?_)
    · refine ((hσ φ.1).face_eq_scale (hσ (K.partner φ).1) ((lift hΓ).toFun (γ φ)) (fun k => ?_)
        (fun k => ?_) (hs' φ)).symm
      · rw [← moebiusAtInfinity_point, hσp, hσp]
        exact hpt φ k
      · have h := hc' (γ φ) φ k
        rw [mul_inv_cancel] at h
        show _ = _ + 2 * (-(c (γ φ) φ.1 (φ.2.succAbove k) - c 1 φ.1 (φ.2.succAbove k)) / 2)
        linear_combination h
    · show -(c (g * γ φ) φ.1 (φ.2.succAbove k) - c 1 φ.1 (φ.2.succAbove k)) / 2 -
          -(c (γ φ) φ.1 (φ.2.succAbove k) - c 1 φ.1 (φ.2.succAbove k)) / 2 =
        -(c g (K.partner φ).1 ((K.partner φ).2.succAbove k) -
          c 1 (K.partner φ).1 ((K.partner φ).2.succAbove k)) / 2
      have h := hc' (γ φ) φ k
      have h' := hc' (g * γ φ) φ k
      rw [mul_inv_cancel] at h
      rw [mul_inv_cancel_right] at h'
      linear_combination (h - h') / 2
    · show γ φ • (if φ.2.succAbove k = φ.2.succAbove k' then none else some _) =
        if (K.partner φ).2.succAbove k = (K.partner φ).2.succAbove k' then none else some _
      rcases eq_or_ne k k' with rfl | h
      · rw [if_pos rfl, if_pos rfl]
        rfl
      · have hi := fun i : Fin 4 => (Fin.succAbove_right_injective (p := i)).ne h
        rw [if_neg (hi _), if_neg (hi _)]
        have hm (i : Fin 4) : Monotone i.succAboveEmb := (Fin.strictMono_succAbove i).monotone
        rw [← (hm _).map_min, ← (hm _).map_max, ← (hm _).map_min, ← (hm _).map_max]
        exact congrArg some (hmid φ _ _ (min_lt_max.2 h))
  · simp only [mapDomain_finsetSum, mapDomain_single, map_sum, evalChain_single]
    exact Finset.sum_congr rfl fun t _ => by
      rw [(hσ t).shape, (hσ t).flatP, (hσ t).flatQ]

end FurtherNotions.FilledCusps

end
