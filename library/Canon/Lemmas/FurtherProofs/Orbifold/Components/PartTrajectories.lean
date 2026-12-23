/-
The signs of trajectories which move over one part of a slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.LimitParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WithForms
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Numbers
import Canon.Lemmas.FurtherProofs.Orbifold.Components.PartGlueing
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Trajectory
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.VelocitySigns

/-!
# Signs of trajectories over one part of a slice

A slice is divided into parts, and a trajectory is constant off one part.  Then its sign is that of
the trajectory over this part, up to signs of the limits and the sign of the parts which stand
behind.  So the complex of the whole slice is the tensor product of those of the parts.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.NormalSigns.HasParts.ArePartSigns.signs_eq`: **the signs of
  both trajectories**.
-/

open Function MeasureTheory Module Set
open FurtherProofs.InstantonKnot (ImaginaryForm corner pathForm withForms)
open scoped Quaternion

noncomputable section

namespace FurtherProofs.Orbifold

open SliceDatum (Label)

private theorem neg_one_pow_val (x : ZMod 2) : (-1 : ℤ) ^ x.val = degreeSign x := by
  revert x
  decide

/-- Another equation which does not vanish on the solutions. -/
private theorem isInvertible_withForms {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {S : X × (Fin 0 → ℝ) →L[ℝ] Y × (Fin 1 → ℝ)} (hS : S.IsInvertible) {v : X}
    (hv : (S (v, 0)).1 = 0) (h0 : (S (v, 0)).2 0 ≠ 0) {ℓ : X →L[ℝ] Fin 1 → ℝ} (hℓ : ℓ v 0 ≠ 0) :
    (withForms (corner S) ℓ).IsInvertible := by
  refine InstantonKnot.isInvertible_withForms (L := fun _ : Unit => corner S) (ℓ := fun _ => ℓ)
    (R := S) continuous_const (fun _ => InstantonKnot.isFredholm_corner hS) hS (z₀ := ()) rfl
    (fun _ x hx hx' => ?_) ()
  have h1 : S (x, 0) = S (((S (x, 0)).2 0 / (S (v, 0)).2 0) • (v, 0)) := by
    rw [map_smul]
    refine Prod.ext (Eq.trans hx (by rw [Prod.smul_fst, hv, smul_zero])) (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    exact (div_mul_cancel₀ _ h0).symm
  have h2 : x = ((S (x, 0)).2 0 / (S (v, 0)).2 0) • v := congrArg Prod.fst (hS.injective h1)
  have h3 : (S (x, 0)).2 0 / (S (v, 0)).2 0 * ℓ v 0 = 0 :=
    (congrFun ((map_smul ℓ _ v).symm.trans ((congrArg ℓ h2.symm).trans hx')) 0 :)
  rw [h2, (mul_eq_zero.1 h3).resolve_right hℓ, zero_smul]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J}

namespace SliceDatum.NormalSigns.HasParts

variable {π : Type*} [Fintype π] {P : π → SliceDatum J}
  {j : ∀ a, OpenPartialHomeomorph (P a).Slice N.Slice} {D : N.NormalSigns}
  {DP : ∀ a, (P a).NormalSigns}

/-- The linearised equation along a path which moves over one part. -/
private theorem corner_apply_eq (h : D.HasParts DP j) {A : {B // N.term.IsCritical B}}
    {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : N.bundle.IsConnectionPath a)
    (hA : N.bundle.cylinder.theory.IsField (pathForm a)) {i : π}
    (hi : ∀ k ≠ i, ∀ t, a t ∘ j k = A.1 ∘ j k)
    {S : N.bundle.cylinder.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin 1 → ℝ)}
    {S' : (P i).bundle.cylinder.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 (P i).frame.cylinder.volume × (Fin 1 → ℝ)}
    (hS : corner S = N.operator (pathForm a))
    (hS' : corner S' = (P i).operator (pathForm fun t => a t ∘ j i))
    (u : N.bundle.cylinder.imaginaryForms.jets) (v : Fin 0 → ℝ) :
    corner S u = N.line (.const ℝ (Label.term (v := D.unitForm) (.inl A))) u +
      h.extendLp i ((S' (h.restrictJets i u, v)).1 - (P i).line (.const ℝ (Label.term
        (v := (DP i).unitForm) (.inl (h.restrict i A)))) (h.restrictJets i u)) := by
  obtain rfl : v = 0 := Subsingleton.elim v 0
  rw [hS, h.operator_eq_add ha hA hi, ← hS']
  rfl

/-- **The sign of a trajectory which moves over one part only.** -/
theorem ArePartSigns.signs_eq [DecidableEq π] {h : D.HasParts DP j} {r : π → ℕ}
    {e : N.CriticalClass → ℤˣ} (he : h.ArePartSigns r e) (hE : finrank ℝ E = 3) (hr : Injective r)
    (hN : N.term.IsRegular) (hP : ∀ a, (P a).term.IsRegular)
    {A B : {B // N.term.IsCritical B}} {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : N.term.IsTrajectory A.1 B.1 a) {i : π} (hi : ∀ k ≠ i, ∀ t, a t ∘ j k = A.1 ∘ j k) {K S}
    (hS : N.IsVelocityOperator a K S) {K' S'}
    (hS' : (P i).IsVelocityOperator (fun t => a t ∘ j i) K' S') :
    D.signs (.inl B) (.inl A) S = e ⟦A⟧ * e ⟦B⟧ *
      (degreeSign (∑ k with r i < r k, (DP k).degree (.inl (h.restrict k A))) *
        (DP i).signs (.inl (h.restrict i B)) (.inl (h.restrict i A)) S') := by
  have ha' := ha.isFlowLine.isConnectionPath
  have hA := isField_pathForm hE ha
  have h0 : h.restrictJets i K = K' := Subtype.ext (MetricBundle.IsJet.eq
    (h.isJet_restrictJets i hS.isJet) hS'.isJet)
  let ℓ : N.bundle.cylinder.imaginaryForms.jets →L[ℝ] Fin 1 → ℝ :=
    .snd ℝ _ _ ∘L S' ∘L .inl ℝ _ _ ∘L h.restrictJets i
  have h1 : 0 < ℓ K 0 := by
    change 0 < (S' (h.restrictJets i K, 0)).2 0
    rw [h0]
    exact hS'.pos
  have iR := isInvertible_withForms hS.isInvertible hS.apply_eq_zero hS.pos.ne' h1.ne'
  have hb (k) (hk : k ≠ i) : h.restrict k B = h.restrict k A := Subtype.ext (funext fun y =>
    tendsto_nhds_unique (ha.tendsto_atTop (j k y))
      (tendsto_const_nhds.congr fun t => (congrFun (hi k hk t) y).symm))
  have ha₁ : (P i).term.IsTrajectory (h.restrict i A).1 (h.restrict i B).1 fun t => a t ∘ j i :=
    h.isTrajectory_comp ha i
  rw [← hS.signs_eq hE ha D hN iR rfl h1]
  have h2 : corner (withForms (corner S) ℓ) ∈ _ :=
    SliceDatum.lines_neg.subset (hS.corner_mem_lines hE ha D)
  have h2' := SliceDatum.lines_neg.subset (hS'.corner_mem_lines hE ha₁ (DP i))
  refine (he.signs_eq_of_corner hN hP hb h2 h2' iR hS'.isInvertible (fun u v => ?_)
    (fun u v => ?_) hr).trans ?_
  · exact h.corner_apply_eq ha' hA hi hS.corner_eq hS'.corner_eq u v
  · obtain rfl : v = 0 := Subsingleton.elim v 0
    rfl
  · have h3 := (DP i).areNormalSigns.hasParity _ _ h2' hS'.isInvertible
    rw [← h3, zero_add, Nat.cast_one, one_mul, neg_one_pow_val, mul_assoc]

end SliceDatum.NormalSigns.HasParts

end FurtherProofs.Orbifold
