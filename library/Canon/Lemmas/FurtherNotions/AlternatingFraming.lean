/-
The framing number of a cable with alternating orientations.
-/
import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.Lemmas.Lasagna.GlTwo.Framing.Cable

/-!
# The framing number of an alternating cable

Of the parallels of a component of an alternating cable each second one runs against it, so all but
the last of an odd number cancel in pairs: the framing number is the value of the quadratic form of
the linking matrix at the parities of the numbers of parallels.

## Main results

* `FurtherNotions.KirbyColour.framingNumber_framedCable`: the framing number.
-/

open scoped Manifold ContDiff Topology Matrix
open Metric Set Function Filter FoamCat.KirbyColour Lasagna.GlTwo
open Lasagna (copyRadius sphereVec)

noncomputable section

namespace FurtherNotions.KirbyColour

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L)
  {m : Fin n → ℕ}

/-- The powers of `-1`. -/
theorem neg_one_pow_bodd {R : Type*} [Ring R] (j : ℕ) :
    (-1 : R) ^ j = if j.bodd then -1 else 1 := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ih, Nat.bodd_succ]; cases j.bodd <;> simp

/-- The direction of a parallel as an integer. -/
def parallelInt (a : Parallel m) : ℤ := (-1) ^ (a.2 : ℕ)

/-- The sum of the directions of the parallels, weighted by their components. -/
theorem sum_parallelInt_mul (f : Fin n → ℤ) :
    ∑ a : Parallel m, parallelInt a * f a.1 = ∑ i, ((m i % 2 : ℕ) : ℤ) * f i := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (Finset.sum_mul _ (fun j : Fin (m i) => (-1 : ℤ) ^ (j : ℕ)) (f i)).symm.trans ?_
  congr 1
  refine (Fin.sum_univ_eq_sum_range (fun j => (-1 : ℤ) ^ j) (m i)).trans ?_
  rw [neg_one_geom_sum]
  rcases Nat.even_or_odd (m i) with h | h
  · rw [if_pos h, Nat.even_iff.1 h]; rfl
  · rw [if_neg (Nat.not_even_iff_odd.2 h), Nat.odd_iff.1 h]; rfl

/-- The alternating cable with its fields. -/
def alternatingLoops (m : Fin n → ℕ) : FramedLoops (framedCable T m) where
  n := Fintype.card (Parallel m)
  link := (alternatingCable T m).toSphere
  field i t := T.toSphere.parallelField (copyRadius ((Fintype.equivFin (Parallel m)).symm i).2)
    Complex.I ((Fintype.equivFin (Parallel m)).symm i).1
    (parallelSign ((Fintype.equivFin (Parallel m)).symm i).2 * t)
  contMDiff_field _ := (T.toSphere.contMDiff_parallelField _ _ _).comp
    (contMDiff_iff_contDiff.2 (contDiff_const.mul contDiff_id))
  periodic_field i t := by
    have h := T.toSphere.periodic_parallelField
      (copyRadius ((Fintype.equivFin (Parallel m)).symm i).2) Complex.I
      ((Fintype.equivFin (Parallel m)).symm i).1
    rcases neg_one_pow_eq_or ℝ (((Fintype.equivFin (Parallel m)).symm i).2 : ℕ) with hd | hd <;>
      simp only [parallelSign, hd]
    · rw [one_mul, one_mul]; exact h t
    · rw [neg_one_mul, neg_one_mul, neg_add, ← sub_eq_add_neg]; exact h.sub_eq _
  proj_field _ _ := rfl
  field_ne _ t c := T.toSphere.parallelField_ne Complex.I_ne_zero _ _ _ t c
  tangents_eq := rfl
  framing_eq := rfl

/-- The parallels moved in the disc along the vector `I`. -/
def parallelPush (a : Parallel m) (e t : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  T.toSphere a.1 (parallelSign a.2 * t, copyRadius a.2 + e * Complex.I)

/-- The parallels moved along `I` are pushes of the cable. -/
theorem isPush_parallelPush : (alternatingLoops T m).IsPush fun i =>
    parallelPush T ((Fintype.equivFin (Parallel m)).symm i) where
  contMDiff i := by
    refine (T.toSphere.contMDiff _).comp (f := fun p : ℝ × ℝ =>
      (parallelSign ((Fintype.equivFin (Parallel m)).symm i).2 * p.2,
        (copyRadius ((Fintype.equivFin (Parallel m)).symm i).2 : ℂ) + (p.1 : ℂ) * Complex.I)) ?_
    exact ContMDiff.prodMk (contMDiff_iff_contDiff.2 (contDiff_const.mul contDiff_snd))
      (contMDiff_iff_contDiff.2 (contDiff_const.add
        ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)))
  periodic i e t := by
    have h : Periodic (fun u : ℝ => T.toSphere ((Fintype.equivFin (Parallel m)).symm i).1
        (u, (copyRadius ((Fintype.equivFin (Parallel m)).symm i).2 : ℂ) + e * Complex.I))
        (2 * Real.pi) := fun u => T.toSphere.periodic _ u _
    rcases neg_one_pow_eq_or ℝ (((Fintype.equivFin (Parallel m)).symm i).2 : ℕ) with hd | hd <;>
      simp only [parallelPush, parallelSign, hd]
    · rw [one_mul, one_mul]; exact h t
    · rw [neg_one_mul, neg_one_mul, neg_add, ← sub_eq_add_neg]; exact h.sub_eq _
  start i t := by
    show T.toSphere _ (_, (copyRadius ((Fintype.equivFin (Parallel m)).symm i).2 : ℂ) +
      ((0 : ℝ) : ℂ) * Complex.I) = _
    rw [Complex.ofReal_zero, zero_mul, add_zero]
    rfl
  velocity i t := by
    refine ⟨1, one_pos, 0, ?_⟩
    rw [one_smul, zero_smul, add_zero]
    set a := (Fintype.equivFin (Parallel m)).symm i
    set c : ℝ → ℝ × ℂ := fun e => (parallelSign a.2 * t, (copyRadius a.2 : ℂ) + (e : ℂ) * Complex.I)
      with hc
    set γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun e => T.toSphere a.1 (c e) with hγdef
    have h1 : HasDerivAt (fun e : ℝ => (copyRadius a.2 : ℂ) + (e : ℂ) * Complex.I) Complex.I 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_add
        (copyRadius a.2 : ℂ)
    have hcd : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) c 0
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I)) :=
      (hasMFDerivAt_const _ _).prodMk (hasMFDerivAt_iff_hasFDerivAt.2 h1.hasFDerivAt)
    have hγ := HasMFDerivAt.comp (0 : ℝ)
      (((T.toSphere.contMDiff a.1).mdifferentiable (by simp)) (c 0)).hasMFDerivAt hcd
    have hvec : (alternatingLoops T m).field i t =
        ⟨γ 0, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ)⟩ := by
      have h0 : c 0 = (parallelSign a.2 * t, (copyRadius a.2 : ℂ)) := by simp [hc]
      have hv : ((0 : ℝ →L[ℝ] ℝ).prod
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I)) (1 : ℝ) =
            ((0 : ℝ), Complex.I) := by simp
      rw [one_smul, show γ = T.toSphere a.1 ∘ c from rfl, hγ.mfderiv]
      show T.toSphere.parallelField (copyRadius a.2) Complex.I a.1 (parallelSign a.2 * t) =
        ⟨T.toSphere a.1 (c 0),
          mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T.toSphere a.1) (c 0) (((0 : ℝ →L[ℝ] ℝ).prod
            (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I)) (1 : ℝ))⟩
      erw [hv]
      rw [h0]
      rfl
    refine Eq.trans ?_ (congrArg sphereVec hvec.symm)
    refine (one_smul ℝ _).symm.trans ?_
    exact (mfderiv_coe_apply_mfderiv hγ.mdifferentiableAt 1).symm

/-- **The framing number of an alternating cable** is the quadratic form of the linking matrix, with
the framings of the tube on its diagonal, at the parities of the numbers of parallels. -/
theorem framingNumber_framedCable {f : Fin n → ℤ}
    (hf : ∀ i, (T.corePair i).linkingNumber 0 1 = f i) (m : Fin n → ℕ) :
    framingNumber (framedCable T m) = (fun i => ((m i % 2 : ℕ) : ℤ)) ⬝ᵥ
      (L.toSphere.linkingMatrix f *ᵥ fun i => ((m i % 2 : ℕ) : ℤ)) := by
  have hf' : ∀ i, (T.toSphere.corePair i).sphereLinkingNumber 0 1 = f i := fun i => by
    rw [← hf i, ← Knot.Link.sphereLinkingNumber_toSphere]
    exact congrArg (fun M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 =>
      M.sphereLinkingNumber 0 1) (Knot.Link.ext fun j s => rfl)
  obtain ⟨e, he, -, hsum⟩ := ((eventually_nhdsWithin_iff.2 (Eventually.of_forall fun _ => id) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Ioi (0 : ℝ)).and
      (eventually_linkingSum_eq_framingNumber (alternatingLoops T m)
        (isPush_parallelPush T))).exists
  rw [← hsum]
  have key : ∀ a c : Parallel m, curvesLinking (fun t => T.toSphere a.1
      (parallelSign a.2 * t, (copyRadius a.2 : ℂ))) (parallelPush T c e) =
      parallelInt a * (parallelInt c * L.toSphere.linkingMatrix f a.1 c.1) := by
    intro a c
    have hne : (copyRadius a.2 : ℂ) ≠ copyRadius c.2 + e * Complex.I := fun h => by
      simpa [(mem_Ioi.1 he).ne'] using (congrArg Complex.im h).symm
    let C := T.toSphere.curvePair a.1 c.1 (copyRadius a.2) (copyRadius c.2 + e * Complex.I)
      (Or.inr hne)
    have hC : C.sphereLinkingNumber 0 1 = L.toSphere.linkingMatrix f a.1 c.1 := by
      obtain ⟨i, x⟩ := a
      obtain ⟨j, y⟩ := c
      by_cases hac : i = j
      · subst hac
        exact (T.toSphere.sphereLinkingNumber_curvePair_self i hne).trans
          ((hf' i).trans (Knot.Link.linkingMatrix_apply_self _ _ _).symm)
      · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hac]
        exact T.toSphere.sphereLinkingNumber_curvePair_of_ne hac _ _
    let ε : Fin 2 → Bool := ![(a.2 : ℕ).bodd, (c.2 : ℕ).bodd]
    have ha : (fun t => T.toSphere a.1 (parallelSign a.2 * t, (copyRadius a.2 : ℂ))) =
        C.reorient ε 0 := by
      funext t
      cases h : (a.2 : ℕ).bodd <;>
        simp [C, ε, parallelSign, neg_one_pow_bodd, h, Knot.Link.reorient_apply, Knot.Link.flip]
    have hb : parallelPush T c e = C.reorient ε 1 := by
      funext t
      cases h : (c.2 : ℕ).bodd <;>
        simp [parallelPush, C, ε, parallelSign, neg_one_pow_bodd, h, Knot.Link.reorient_apply,
          Knot.Link.flip]
    rw [ha, hb, curvesLinking_link _ (by decide), Knot.Link.sphereLinkingNumber_reorient, hC,
      ← mul_assoc]
    congr 1
    cases h : (a.2 : ℕ).bodd <;> cases h' : (c.2 : ℕ).bodd <;>
      simp [ε, parallelInt, neg_one_pow_bodd, h, h']
  show ∑ i, ∑ j, curvesLinking ((alternatingCable T m).toSphere i)
    (parallelPush T ((Fintype.equivFin (Parallel m)).symm j) e) = _
  have key' : ∀ i j, curvesLinking ((alternatingCable T m).toSphere i)
      (parallelPush T ((Fintype.equivFin (Parallel m)).symm j) e) =
      parallelInt ((Fintype.equivFin (Parallel m)).symm i) *
        (parallelInt ((Fintype.equivFin (Parallel m)).symm j) * L.toSphere.linkingMatrix f
          ((Fintype.equivFin (Parallel m)).symm i).1 ((Fintype.equivFin (Parallel m)).symm j).1) :=
    fun i j => key _ _
  simp only [key']
  rw [(Fintype.equivFin (Parallel m)).symm.sum_comp fun a : Parallel m =>
    ∑ j, parallelInt a * (parallelInt ((Fintype.equivFin (Parallel m)).symm j) *
      L.toSphere.linkingMatrix f a.1 ((Fintype.equivFin (Parallel m)).symm j).1)]
  simp only [← Finset.mul_sum]
  have : ∀ a : Parallel m, ∑ j, parallelInt ((Fintype.equivFin (Parallel m)).symm j) *
      L.toSphere.linkingMatrix f a.1 ((Fintype.equivFin (Parallel m)).symm j).1 =
        ∑ l, ((m l % 2 : ℕ) : ℤ) * L.toSphere.linkingMatrix f a.1 l := fun a => by
    rw [(Fintype.equivFin (Parallel m)).symm.sum_comp fun c : Parallel m =>
      parallelInt c * L.toSphere.linkingMatrix f a.1 c.1]
    exact sum_parallelInt_mul _
  simp only [this]
  rw [sum_parallelInt_mul fun i => ∑ l, ((m l % 2 : ℕ) : ℤ) * L.toSphere.linkingMatrix f i l]
  simp only [dotProduct, Matrix.mulVec, mul_comm (L.toSphere.linkingMatrix f _ _)]

end FurtherNotions.KirbyColour

end
