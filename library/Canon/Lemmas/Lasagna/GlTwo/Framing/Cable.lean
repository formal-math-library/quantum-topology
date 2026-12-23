/-
The framing number of a cable.
-/
import Canon.Lasagna.Cable
import Canon.Lemmas.Kirby.PushOffLinking
import Canon.Lemmas.Lasagna.GlTwo.Framing.Number
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The framing number of a cable

Two strands of a cable, the second one pushed along the framing, link like the two components of
the link beside which they run, or like the component and its parallel, with the product of their
directions as sign.  So the framing number of the cable is the value at `k⁺ - k⁻` of the quadratic
form of the linking matrix whose diagonal is given by the parallels of the tube.

## Main results

* `Lasagna.GlTwo.curvesLinking_link`: linking numbers of components as linking numbers of curves.
* `Lasagna.GlTwo.framingNumber_cable`: the framing number of a cable.
-/

open scoped Manifold ContDiff Topology Matrix
open Metric Set Function Filter

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {n : ℕ}

/-- The linking number of two components of a link of the sphere is that of the two curves. -/
theorem curvesLinking_link (L : Knot.Link (𝓡 3) S3 n) {i j : Fin n} (h : i ≠ j) :
    curvesLinking (L i) (L j) = L.sphereLinkingNumber i j := by
  obtain ⟨k, hk⟩ := L.exists_isotopic_toSphere
  rw [Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hk]
  obtain ⟨F, hF, h0, h1⟩ := Knot.Link.isotopic_iff.1 hk
  have hc : ∀ a, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ => F p.1 a p.2 := fun a => by
    have := hF a
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
  have hfam := curvesLinking_eq_of_family (A := fun u => F u i) (B := fun u => F u j) (hc i) (hc j)
    (fun u => (F u).periodic i) (fun u => (F u).periodic j)
    (fun u s t e => h ((F u).injective e).1) 0 1
  rw [show F 0 i = L i by rw [h0], show F 0 j = L j by rw [h0],
    show F 1 i = k.toSphere i by rw [h1], show F 1 j = k.toSphere j by rw [h1]] at hfam
  rw [hfam, curvesLinking_eq_stereoProj ⟨k.toSphere.contMDiff i, k.toSphere.periodic i⟩
    ⟨k.toSphere.contMDiff j, k.toSphere.periodic j⟩
    (fun s t e => h (k.toSphere.injective e).1) (fun s => Knot.stereoInv_ne_spherePole _)
    fun t => Knot.stereoInv_ne_spherePole _]
  simp [Knot.stereoProj_stereoInv, Knot.Link.linkingNumber, h]

variable {L : Knot.Link (𝓡 3) S3 n} {k : (Fin n → ℕ) × (Fin n → ℕ)}

/-- The direction of a strand as an integer. -/
def strandSign (a : Strand k) : ℤ := Sum.elim (fun _ => 1) (fun _ => -1) a.2

/-- The sum of the directions of the strands, weighted by their components. -/
theorem sum_strandSign_mul (f : Fin n → ℤ) :
    ∑ a : Strand k, strandSign a * f a.1 = ∑ i, ((k.1 i : ℤ) - k.2 i) * f i := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sum_type]
  simp [strandSign]
  ring

/-- The cable with its fields. -/
def cableLoops (T : Knot.Tube L) (k : (Fin n → ℕ) × (Fin n → ℕ)) : FramedLoops (cable T k) where
  n := Fintype.card (Strand k)
  link := cableLink T k
  field j t := T.parallelField ((Fintype.equivFin (Strand k)).symm j).point Complex.I
    ((Fintype.equivFin (Strand k)).symm j).1
    (((Fintype.equivFin (Strand k)).symm j).direction * t)
  contMDiff_field j := (T.contMDiff_parallelField _ _ _).comp
    (contMDiff_iff_contDiff.2 (contDiff_const.mul contDiff_id))
  periodic_field j t := by
    have h := T.periodic_parallelField ((Fintype.equivFin (Strand k)).symm j).point Complex.I
      ((Fintype.equivFin (Strand k)).symm j).1
    rcases ((Fintype.equivFin (Strand k)).symm j).direction_eq with hd | hd <;> simp only [hd]
    · rw [one_mul, one_mul]; exact h t
    · rw [neg_one_mul, neg_one_mul, neg_add, ← sub_eq_add_neg]; exact h.sub_eq _
  proj_field _ _ := rfl
  field_ne j t c := T.parallelField_ne Complex.I_ne_zero _ _ _ t c
  tangents_eq := by
    ext v
    constructor
    · rintro ⟨a, t, c, hc, rfl⟩
      obtain ⟨j, rfl⟩ := (Fintype.equivFin (Strand k)).symm.surjective a
      exact ⟨j, t, c, hc, rfl⟩
    · rintro ⟨j, t, c, hc, rfl⟩
      exact ⟨_, t, c, hc, rfl⟩
  framing_eq := by
    ext v
    constructor
    · rintro ⟨a, t, rfl⟩
      obtain ⟨j, rfl⟩ := (Fintype.equivFin (Strand k)).symm.surjective a
      refine ⟨j, ((Fintype.equivFin (Strand k)).symm j).direction * t, ?_⟩
      rcases ((Fintype.equivFin (Strand k)).symm j).direction_eq with hd | hd <;> simp [hd]
    · rintro ⟨j, t, rfl⟩
      exact ⟨_, _, rfl⟩

/-- The strands moved in the disc along the vector `I`. -/
def strandPush (T : Knot.Tube L) (a : Strand k) (e t : ℝ) : S3 :=
  T a.1 (a.direction * t, a.point + e * Complex.I)

/-- The strands moved along `I` are pushes of the cable. -/
theorem isPush_strandPush (T : Knot.Tube L) :
    (cableLoops T k).IsPush fun j => strandPush T ((Fintype.equivFin (Strand k)).symm j) where
  contMDiff j := by
    refine (T.contMDiff _).comp (f := fun p : ℝ × ℝ =>
      (((Fintype.equivFin (Strand k)).symm j).direction * p.2,
        ((Fintype.equivFin (Strand k)).symm j).point + (p.1 : ℂ) * Complex.I)) ?_
    exact ContMDiff.prodMk (contMDiff_iff_contDiff.2 (contDiff_const.mul contDiff_snd))
      (contMDiff_iff_contDiff.2 (contDiff_const.add
        ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)))
  periodic j e t := by
    have h : Periodic (fun u : ℝ => T ((Fintype.equivFin (Strand k)).symm j).1
        (u, ((Fintype.equivFin (Strand k)).symm j).point + e * Complex.I)) (2 * Real.pi) :=
      fun u => T.periodic _ u _
    rcases ((Fintype.equivFin (Strand k)).symm j).direction_eq with hd | hd <;>
      simp only [strandPush, hd]
    · rw [one_mul, one_mul]; exact h t
    · rw [neg_one_mul, neg_one_mul, neg_add, ← sub_eq_add_neg]; exact h.sub_eq _
  start j t := by
    show strandPush T ((Fintype.equivFin (Strand k)).symm j) 0 t = strandCurve T _ t
    simp [strandPush, strandCurve]
  velocity j t := by
    refine ⟨1, one_pos, 0, ?_⟩
    rw [one_smul, zero_smul, add_zero]
    set a := (Fintype.equivFin (Strand k)).symm j
    set c : ℝ → ℝ × ℂ := fun e => (a.direction * t, a.point + (e : ℂ) * Complex.I) with hc
    set γ : ℝ → S3 := fun e => T a.1 (c e) with hγdef
    have h1 : HasDerivAt (fun e : ℝ => a.point + (e : ℂ) * Complex.I) Complex.I 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_add
        a.point
    have hcd : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) c 0
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I)) :=
      (hasMFDerivAt_const _ _).prodMk (hasMFDerivAt_iff_hasFDerivAt.2 h1.hasFDerivAt)
    have hγ := HasMFDerivAt.comp (0 : ℝ)
      (((T.contMDiff a.1).mdifferentiable (by simp)) (c 0)).hasMFDerivAt hcd
    have hvec : (cableLoops T k).field j t =
        ⟨γ 0, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ)⟩ := by
      have h0 : c 0 = (a.direction * t, a.point) := by simp [hc]
      have hv : ((0 : ℝ →L[ℝ] ℝ).prod
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I)) (1 : ℝ) =
            ((0 : ℝ), Complex.I) := by simp
      rw [one_smul, show γ = T a.1 ∘ c from rfl, hγ.mfderiv]
      show T.parallelField a.point Complex.I a.1 (a.direction * t) = ⟨T a.1 (c 0),
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T a.1) (c 0) (((0 : ℝ →L[ℝ] ℝ).prod
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I)) (1 : ℝ))⟩
      erw [hv]
      rw [h0]
      rfl
    refine Eq.trans ?_ (congrArg sphereVec hvec.symm)
    refine (one_smul ℝ _).symm.trans ?_
    exact (mfderiv_coe_apply_mfderiv hγ.mdifferentiableAt 1).symm

/-- **The framing number of a cable** is the quadratic form of the linking matrix, with the
parallels of the tube on its diagonal, at the differences of the multiplicities. -/
theorem framingNumber_cable (T : Knot.Tube L) {f : Fin n → ℤ}
    (hf : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = f i)
    (k : (Fin n → ℕ) × (Fin n → ℕ)) :
    framingNumber (cable T k) = (fun i => (k.1 i : ℤ) - k.2 i) ⬝ᵥ
      (L.linkingMatrix f *ᵥ fun i => (k.1 i : ℤ) - k.2 i) := by
  obtain ⟨e, he, -, hsum⟩ := ((eventually_nhdsWithin_iff.2 (Eventually.of_forall fun _ => id) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Ioi (0 : ℝ)).and
      (eventually_linkingSum_eq_framingNumber (cableLoops T k) (isPush_strandPush T))).exists
  rw [← hsum]
  have key : ∀ a c : Strand k, curvesLinking (strandCurve T a) (strandPush T c e) =
      strandSign a * (strandSign c * L.linkingMatrix f a.1 c.1) := by
    intro a c
    have hne : a.point ≠ c.point + e * Complex.I := fun h => by
      have him : ∀ b : Strand k, b.point.im = 0 := fun b => by
        obtain ⟨i, x | x⟩ := b <;> simp [Strand.point]
      simpa [him, (mem_Ioi.1 he).ne'] using (congrArg Complex.im h).symm
    let C := T.curvePair a.1 c.1 a.point (c.point + e * Complex.I) (Or.inr hne)
    have hC : C.sphereLinkingNumber 0 1 = L.linkingMatrix f a.1 c.1 := by
      by_cases hac : a.1 = c.1
      · have := T.sphereLinkingNumber_curvePair_self a.1 hne
        rw [hf] at this
        simp only [C]
        rw [← hac, Knot.Link.linkingMatrix_apply_self]
        exact this
      · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hac]
        exact T.sphereLinkingNumber_curvePair_of_ne hac _ _
    let ε : Fin 2 → Bool := ![a.2.isRight, c.2.isRight]
    have ha : strandCurve T a = C.reorient ε 0 := by
      funext t
      obtain ⟨i, x | x⟩ := a <;>
        simp [strandCurve, C, ε, Strand.direction, Knot.Link.reorient_apply, Knot.Link.flip]
    have hb : strandPush T c e = C.reorient ε 1 := by
      funext t
      obtain ⟨i, x | x⟩ := c <;>
        simp [strandPush, C, ε, Strand.direction, Knot.Link.reorient_apply, Knot.Link.flip]
    rw [ha, hb, curvesLinking_link _ (by decide), Knot.Link.sphereLinkingNumber_reorient, hC,
      ← mul_assoc]
    obtain ⟨i, x | x⟩ := a <;> obtain ⟨l, y | y⟩ := c <;> simp [ε, strandSign]
  show ∑ i, ∑ j, curvesLinking (strandCurve T ((Fintype.equivFin (Strand k)).symm i))
    (strandPush T ((Fintype.equivFin (Strand k)).symm j) e) = _
  simp only [key]
  rw [(Fintype.equivFin (Strand k)).symm.sum_comp fun a : Strand k =>
    ∑ j, strandSign a * (strandSign ((Fintype.equivFin (Strand k)).symm j) *
      L.linkingMatrix f a.1 ((Fintype.equivFin (Strand k)).symm j).1)]
  simp only [← Finset.mul_sum]
  have : ∀ a : Strand k, ∑ j, strandSign ((Fintype.equivFin (Strand k)).symm j) *
      L.linkingMatrix f a.1 ((Fintype.equivFin (Strand k)).symm j).1 =
        ∑ l, ((k.1 l : ℤ) - k.2 l) * L.linkingMatrix f a.1 l := fun a => by
    rw [(Fintype.equivFin (Strand k)).symm.sum_comp fun c : Strand k =>
      strandSign c * L.linkingMatrix f a.1 c.1]
    exact sum_strandSign_mul _
  simp only [this]
  rw [sum_strandSign_mul fun i => ∑ l, ((k.1 l : ℤ) - k.2 l) * L.linkingMatrix f i l]
  simp only [dotProduct, Matrix.mulVec, mul_comm (L.linkingMatrix f _ _)]

end Lasagna.GlTwo

end
