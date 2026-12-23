/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Links3.Hyperbolic.FigureEightHolonomy
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.StripGauge

/-!
# The holonomy of the figure-eight knot complement in two positions

The proof of the asymptotics of the surgeries on the figure-eight knot places the two tetrahedra of
the complement so that the holonomy is Riley's representation.  The published holonomy has the
vertices `0`, `1` and `∞` instead.  An affine map carries one position to the other.

## Main definitions

* `Published3.Links.FigureEight.generators`: the three face pairings, as elements of the group of
  the knot.
* `Published3.Links.FigureEight.facePairings`: the three face pairings, as elements of the group of
  the proof.

## Main results

* `Published3.Links.FigureEight.exists_stripHolonomy_eq_conj`: the holonomy of the proof at a
  parameter of the strip is conjugate to the published holonomy of the two shapes.
* `Published3.Links.FigureEight.exists_complementGroup_eq_map`: the group of the proof is conjugate
  to the published figure-eight group.
-/

noncomputable section

open Hyperbolic Matrix
open Published2.FigureEightGroup (a b)
open Canon.UpperHalfSpace3.FigureEight (groupPairing closure_groupPairing Parameters)
open Canon.UpperHalfSpace3.FigureEight.Surgery (strip shape)
open WRT.FigureEightAsymptotics (complementGroup stripHolonomy)
open scoped MatrixGroups

namespace Published3.Links.FigureEight

/-- The three face pairings as elements of the group of the knot. -/
def generators : Fin 3 → Published2.FigureEightGroup :=
  ![a * b⁻¹ * a⁻¹ * b, a, b]

/-- Every element of the group of the knot is a word in the three face pairings. -/
theorem lift_generators_surjective : Function.Surjective (FreeGroup.lift generators) := by
  intro x
  obtain ⟨y, rfl⟩ := PresentedGroup.mk_surjective _ x
  have h : (FreeGroup.lift generators).comp (FreeGroup.lift ![.of 1, .of 2]) =
      PresentedGroup.mk {Published2.FigureEightGroup.relator} := by
    ext i
    fin_cases i <;> simp [generators] <;> rfl
  exact ⟨_, DFunLike.congr_fun h y⟩

/-- The published holonomy of the three face pairings is given by matrices of `SL(2, ℂ)`. -/
theorem exists_matrices_generators {z w : ℂ} (h : z * w * (z - 1) * (w - 1) = 1) :
    ∃ (μ ν : ℂ) (A : Fin 3 → SL(2, ℂ)), μ * ν = 1 ∧ μ ^ 2 = w * (1 - z) ∧
      (A 0).1 = !![w, z ^ 2 * (1 - w); w, z * (1 - w)] ∧
      (A 1).1 = !![μ, z * ν; 0, ν] ∧ (A 2).1 = !![μ + ν, -ν; μ, 0] ∧
      ∀ i, figureEightHolonomy z w h (generators i) = moebius (A i) := by
  obtain ⟨μ, ν, A, B, hμν, hμ, hν, hA, hB, hC, ha, hb⟩ := exists_matrices h
  refine ⟨μ, ν, ![A * B⁻¹ * A⁻¹ * B, A, B], hμν, hμ, hC, hA, hB, fun i => ?_⟩
  fin_cases i
  · change figureEightHolonomy z w h (a * b⁻¹ * a⁻¹ * b) = moebius (A * B⁻¹ * A⁻¹ * B)
    simp only [map_mul, map_inv, ha, hb]
  exacts [ha, hb]

/-- An affine matrix `g` conjugates the matrices of the pairings in the position of the proof, with
the eigenvalue `m` and Riley's parameter `u`, to those in the published position. -/
theorem mul_affine {m u s : ℂ} (hm : m ≠ 0) (hu : u ≠ 0) (hs₀ : s ≠ 0)
    (hr : u ^ 2 - (3 - m ^ 2 - m⁻¹ ^ 2) * u + (3 - m ^ 2 - m⁻¹ ^ 2) = 0)
    (hs : s ^ 2 = m * (2 - m ^ 2 - u) / u) :
    let z := 2 - m⁻¹ ^ 2 - u
    let w := 2 - m ^ 2 - u
    let g : Matrix (Fin 2) (Fin 2) ℂ := !![s⁻¹, -(m ^ 2 * ((m - m⁻¹) / u) + m) * s⁻¹; 0, s]
    !![w, z ^ 2 * (1 - w); w, z * (1 - w)] * g = g * !![1, -m; u * m⁻¹, 1 - u] ∧
      !![m⁻¹, z * m; 0, m] * g = g * !![m⁻¹, -1; 0, m] ∧
      !![m⁻¹ + m, -m; m⁻¹, 0] * g =
        g * !![m⁻¹ + m * u, -m ^ 2; u * m⁻¹ ^ 2 - u * (1 - u), m * (1 - u)] := by
  intro z w g
  field_simp at hr hs
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [g, z, w] <;>
    field_simp <;> grind

/-- The entries of the three pairings of a Riley pair. -/
theorem coe_pairing {P : Parameters} (hP : P.IsRiley) :
    (P.pairing 3).1 = !![1, -P.eigen; P.root * P.eigen⁻¹, 1 - P.root] ∧
      (P.pairing 1).1 = !![P.eigen⁻¹, -1; 0, P.eigen] ∧
      (P.pairing 0).1 = !![P.eigen⁻¹ + P.eigen * P.root, -P.eigen ^ 2;
        P.root * P.eigen⁻¹ ^ 2 - P.root * (1 - P.root), P.eigen * (1 - P.root)] := by
  have hm := hP.eigen_ne_zero
  have h3 : (P.pairing 3).1 = !![1, -P.eigen; P.root * P.eigen⁻¹, 1 - P.root] := by
    change P.secondMeridianMatrix.1 * P.meridianMatrix.1.adjugate = _
    rw [hP.coe_meridianMatrix, hP.coe_secondMeridianMatrix, adjugate_fin_two_of]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hm]
    ring
  refine ⟨h3, ?_, ?_⟩
  · change P.meridianMatrix.1.adjugate = _
    rw [hP.coe_meridianMatrix, adjugate_fin_two_of]
    simp
  · change (P.pairing 3).1 * P.secondMeridianMatrix.1.adjugate = _
    rw [h3, hP.coe_secondMeridianMatrix, adjugate_fin_two_of]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The pairings of the proof that correspond to the generators of the published holonomy. -/
def face : Fin 3 → Fin 4 :=
  ![3, 1, 0]

/-- Conjugation by an affine map carries the pairings of a Riley pair to the published ones. -/
theorem exists_conj_pairing {P : Parameters} (hP : P.IsRiley) {z w : ℂ} (hz : z = P.firstShape)
    (hw : w = P.secondShape) (h : z * w * (z - 1) * (w - 1) = 1) :
    ∃ g : SL(2, ℂ), ∀ i, moebius (P.pairing (face i)) =
      (moebius g)⁻¹ * figureEightHolonomy z w h (generators i) * moebius g := by
  have hm := hP.eigen_ne_zero
  have hu := hP.root_ne_zero
  have hr := hP.root_sq
  have hw₀ : w ≠ 0 := fun e => by simp [e] at h
  have hw₁ : 1 - w ≠ 0 := fun e => one_ne_zero (α := ℂ) (by
    linear_combination -h - z * w * (z - 1) * e)
  rw [Parameters.coefficient] at hr
  rw [Parameters.firstShape, ← hw, eq_div_iff hw₁] at hz
  rw [Parameters.secondShape] at hw
  obtain ⟨μ, ν, A, hμν, hμ, hb, hc, hd, hA⟩ := exists_matrices_generators h
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (P.eigen * w / P.root) two_pos
  have hs₀ : s ≠ 0 := fun e => div_ne_zero (mul_ne_zero hm hw₀) hu (by rw [← hs, e]; simp)
  have hz' : z = 2 - P.eigen⁻¹ ^ 2 - P.root := by
    refine mul_right_cancel₀ hw₁ (hz.trans ?_)
    rw [hw]
    field_simp at hr ⊢
    linear_combination hr
  obtain ⟨k₃, k₁, k₀⟩ := mul_affine hm hu hs₀ hr (hw ▸ hs)
  obtain ⟨h₃, h₁, h₀⟩ := coe_pairing hP
  rw [← hw, ← hz', ← h₃, ← hb] at k₃
  rw [← hz', ← h₁] at k₁
  rw [← h₀] at k₀
  let g : SL(2, ℂ) := ⟨_, show (!![s⁻¹, -(P.eigen ^ 2 * ((P.eigen - P.eigen⁻¹) / P.root) +
    P.eigen) * s⁻¹; 0, s]).det = 1 by simp [hs₀]⟩
  have hsign : μ = P.eigen⁻¹ ∨ μ = -P.eigen⁻¹ := sq_eq_sq_iff_eq_or_eq_neg.1 (by
    rw [hμ, inv_pow, ← hz]
    exact eq_inv_of_mul_eq_one_left (by linear_combination h))
  have hν := eq_inv_of_mul_eq_one_right hμν
  have key : ∀ i, A i * g = g * P.pairing (face i) ∨ A i * g = -(g * P.pairing (face i)) := by
    intro i
    fin_cases i
    · exact Or.inl (Subtype.ext k₃)
    · rcases hsign with e | e
      · refine Or.inl (Subtype.ext (Eq.trans ?_ k₁))
        change (A 1).1 * _ = _
        rw [hc, hν, e, inv_inv]
      · refine Or.inr (Subtype.ext (Eq.trans ?_ (congrArg Neg.neg k₁)))
        change (A 1).1 * _ = _
        rw [hc, hν, e, inv_neg, inv_inv, ← neg_mul]
        exact congrArg (· * g.1) (by simp)
    · rcases hsign with e | e
      · refine Or.inl (Subtype.ext (Eq.trans ?_ k₀))
        change (A 2).1 * _ = _
        rw [hd, hν, e, inv_inv]
      · refine Or.inr (Subtype.ext (Eq.trans ?_ (congrArg Neg.neg k₀)))
        change (A 2).1 * _ = _
        rw [hd, hν, e, inv_neg, inv_inv, ← neg_mul]
        exact congrArg (· * g.1) (by simp [add_comm])
  refine ⟨g, fun i => ?_⟩
  rw [mul_assoc, eq_inv_mul_iff_mul_eq, hA, ← map_mul, ← map_mul]
  rcases key i with e | e
  · rw [e]
  · rw [e]
    exact IsometryEquiv.ext fun p => (UpperHalfSpace.sl_neg_smul _ p).symm

/-- The face pairings of the two regular tetrahedra, in the order of the generators of the published
holonomy. -/
def facePairings : FreeGroup (Fin 3) →* complementGroup :=
  FreeGroup.lift fun i => ⟨isometryGroupEquiv.symm (groupPairing (face i)).1, by
    rw [complementGroup, Subgroup.mem_comap]
    exact (isometryGroupEquiv.apply_symm_apply _).symm ▸ (groupPairing (face i)).2⟩

/-- The holonomy of a parameter on the face pairings. -/
theorem stripHolonomy_facePairings_of {v : ℂ} (hv : v ∈ strip) (i : Fin 3) :
    stripHolonomy v (facePairings (.of i)) =
      moebius ((Parameters.ofStrip v).pairing (face i)) := by
  have hP := (Parameters.isPositive_ofStrip hv).toIsRiley
  refine isometryGroupEquiv.injective ?_
  rw [isometryGroupEquiv_moebius]
  refine Eq.trans ?_ (Parameters.holonomy_groupPairing hP (face i))
  refine (isometryGroupEquiv.apply_symm_apply _).trans (congrArg _ (Subtype.ext ?_))
  rw [facePairings, FreeGroup.lift_apply_of]
  exact isometryGroupEquiv.apply_symm_apply _

/-- The group of the proof is generated by the three face pairings. -/
theorem facePairings_surjective : Function.Surjective facePairings := by
  let ψ : complementGroup →* Canon.UpperHalfSpace3.FigureEight.figureEightGroup :=
    MonoidHom.subgroupComap isometryGroupEquiv.toMonoidHom _
  have hψ : Function.Injective ψ := fun a b e =>
    Subtype.ext (isometryGroupEquiv.injective (congrArg Subtype.val e))
  have e : ψ.comp facePairings = FreeGroup.lift (groupPairing ∘ face) :=
    FreeGroup.ext_hom _ _ fun i => Subtype.ext (by
      rw [MonoidHom.comp_apply, facePairings, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      exact isometryGroupEquiv.apply_symm_apply _)
  have hs : Function.Surjective (ψ ∘ facePairings) := by
    rw [← MonoidHom.coe_comp, e, ← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure,
      eq_top_iff, ← closure_groupPairing, Subgroup.closure_le]
    rintro _ ⟨f, rfl⟩
    fin_cases f
    · exact Subgroup.subset_closure ⟨2, rfl⟩
    · exact Subgroup.subset_closure ⟨1, rfl⟩
    · have h : groupPairing 2 = 1 := (congrArg _ (Subtype.ext rfl)).trans (map_one _)
      exact h ▸ one_mem _
    · exact Subgroup.subset_closure ⟨0, rfl⟩
  exact hs.of_comp_left hψ

/-- The shapes of the two tetrahedra at a parameter fit around the edges. -/
theorem shape_gluing (v : ℂ) :
    shape (-v) * shape v * (shape (-v) - 1) * (shape v - 1) = 1 := by
  have h : Complex.exp (-v) * Complex.exp v = 1 := by rw [← Complex.exp_add]; simp
  have h₁ := Canon.UpperHalfSpace3.FigureEight.Surgery.shape_mul_sub_one v
  have h₂ := Canon.UpperHalfSpace3.FigureEight.Surgery.shape_mul_sub_one (-v)
  linear_combination shape v * (shape v - 1) * h₂ - Complex.exp (-v) * h₁ + h

/-- The holonomy of the proof at a parameter of the strip is conjugate to the published holonomy of
the two shapes. -/
theorem exists_stripHolonomy_eq_conj {v : ℂ} (hv : v ∈ strip) :
    ∃ g : SL(2, ℂ), ∀ x, stripHolonomy v (facePairings x) =
      (moebius g)⁻¹ * figureEightHolonomy (shape (-v)) (shape v) (shape_gluing v)
        (FreeGroup.lift generators x) * moebius g := by
  have hP := (Parameters.isPositive_ofStrip hv).toIsRiley
  have hw := Parameters.secondShape_ofStrip v
  have hw₁ : 1 - shape v ≠ 0 := fun e => one_ne_zero (α := ℂ) (by
    linear_combination -shape_gluing v - shape (-v) * shape v * (shape (-v) - 1) * e)
  have hz : shape (-v) = (Parameters.ofStrip v).firstShape := by
    obtain ⟨e₁, e₂⟩ := Parameters.eigen_ofStrip_sq hv
    rw [Parameters.firstShape, hw, e₁, e₂, mul_div_cancel_right₀ _ hw₁]
  obtain ⟨g, hg⟩ := exists_conj_pairing hP hz hw.symm (shape_gluing v)
  refine ⟨g, fun x => ?_⟩
  have key : (stripHolonomy v).comp facePairings = (MulAut.conj (moebius g)⁻¹).toMonoidHom.comp
      ((figureEightHolonomy (shape (-v)) (shape v) (shape_gluing v)).comp
        (FreeGroup.lift generators)) :=
    FreeGroup.ext_hom _ _ fun i => by
      refine (stripHolonomy_facePairings_of hv i).trans ((hg i).trans ?_)
      simp
  simpa using DFunLike.congr_fun key x

/-- The group of the proof is conjugate to the figure-eight group. -/
theorem exists_complementGroup_eq_map :
    ∃ g : SL(2, ℂ), complementGroup =
      figureEightGroup.map (MulAut.conj (moebius g)).toMonoidHom := by
  have h₀ := Canon.UpperHalfSpace3.FigureEight.Surgery.zero_mem_strip
  obtain ⟨g, hg⟩ := exists_stripHolonomy_eq_conj h₀
  have hs : shape 0 = regularShape := by
    rw [← Parameters.secondShape_ofStrip, Parameters.ofStrip_zero]
    apply Complex.ext <;> simp [Parameters.secondShape, Parameters.regular, regularShape,
      Canon.EisensteinInt.omegaComplex]
    norm_num
  have hy (y : complementGroup) : stripHolonomy 0 y = y := by
    change isometryGroupEquiv.symm ((Parameters.ofStrip 0).holonomy _) = _
    rw [Parameters.ofStrip_zero, Parameters.holonomy_regular]
    exact isometryGroupEquiv.symm_apply_apply _
  have key (x : FreeGroup (Fin 3)) : (facePairings x).1 =
      MulAut.conj (moebius g⁻¹)
        (figureEightHolonomy _ _ (shape_gluing 0) (FreeGroup.lift generators x)) := by
    rw [← hy, hg]
    simp
  refine ⟨g⁻¹, ?_⟩
  rw [← range_figureEightHolonomy (by rw [neg_zero, hs]) hs (shape_gluing 0)]
  refine le_antisymm (fun y h => ?_) ?_
  · obtain ⟨x, hx⟩ := facePairings_surjective ⟨y, h⟩
    exact ⟨_, ⟨_, rfl⟩, (key x).symm.trans (congrArg Subtype.val hx)⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    obtain ⟨x, rfl⟩ := lift_generators_surjective x
    exact (key x) ▸ (facePairings x).2

end Published3.Links.FigureEight
