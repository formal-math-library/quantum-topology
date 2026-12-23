/-
The adjoint torsion of the fundamental shadow link of one block.
-/
import Canon.Lemmas.KnotResurgence.IdealDeveloping.SplittingMap
import Canon.Lemmas.KnotResurgence.OctahedralExampleCusps
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.DevelopedData
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.GaussianHolonomy
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.TorsionOfTriangulation
import Canon.Lemmas.ThreeDIndex.BasicEdges

/-!
# The torsion of one block cut into eight tetrahedra

The translation of a normal loop is found by carrying one side of a truncation triangle along it.
The three loops of the one-block example translate by non-zero multiples of their first sides, so
with its holonomy the exterior has an adjoint torsion along them, not zero and unique up to sign.

## Main results

* `TuraevViro.GluedTetrahedra.Decoration.sideLen_step`: a side carried to the next step.
* `FundamentalShadowLink.OneBlock.cuspPairing_cuspCurve_ne_zero`: the translations.
* `FundamentalShadowLink.OneBlock.exists_adjointTorsion`: the torsion.
-/

noncomputable section

open Finset Equiv UpperHalfSpace
open scoped Classical

namespace TuraevViro.GluedTetrahedra.Decoration

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (D : T.Decoration)
  {z : T.Tet → ℂ}

/-- The parameter of the corner cut off by a step, to the power of its orientation. -/
def stepParameter (z : T.Tet → ℂ) (x : T.Tet × Perm (Fin 4)) : ℂ :=
  edgeParameters (z x.1) (leadingEdge x.2).parameterIndex ^ (Perm.sign x.2 : ℤ)

/-- The side by which a step leaves its triangle, from the corner that it cuts off. -/
def exitSide (x : T.Tet × Perm (Fin 4)) : ℂ :=
  D.sideLen x.1 (x.2 0) (x.2 1) (x.2 2)

/-- The entering side is the leaving one times the parameter of the corner. -/
theorem sideLen_enter (hz : ∀ t, z t = -(D.pairProd t 1 / D.pairProd t 2))
    (x : T.Tet × Perm (Fin 4)) :
    D.sideLen x.1 (x.2 0) (x.2 1) (x.2 3) = stepParameter z x * D.exitSide x := by
  have h : edgeParameters (z x.1) (leadingEdge x.2).parameterIndex ≠ 0 := by
    rw [D.edgeParameters_eq hz]
    exact neg_ne_zero.2 (div_ne_zero (D.pairProd_ne_zero _ _) (D.pairProd_ne_zero _ _))
  rw [exitSide, D.sideLen_shape hz x.1 x.2, stepParameter, ← mul_assoc, ← zpow_add₀ h,
    add_neg_cancel, zpow_zero, one_mul]

/-- The side across which a step moves. -/
theorem sideLen_middle (hz : ∀ t, z t = -(D.pairProd t 1 / D.pairProd t 2))
    (x : T.Tet × Perm (Fin 4)) :
    D.sideLen x.1 (x.2 0) (x.2 2) (x.2 3) = (stepParameter z x - 1) * D.exitSide x := by
  have h := D.sideLen_add x.1 (x.2.injective.ne (show (0 : Fin 4) ≠ 1 by decide))
    (x.2.injective.ne (show (0 : Fin 4) ≠ 2 by decide))
    (x.2.injective.ne (show (0 : Fin 4) ≠ 3 by decide))
  rw [D.sideLen_enter hz] at h
  simp only [exitSide] at h ⊢
  linear_combination h

/-- **A side carried to the next step**: it is met from the same corner or from the other one. -/
theorem sideLen_step (hz : ∀ t, z t = -(D.pairProd t 1 / D.pairProd t 2)) (L : T.CuspLoop)
    (i : Fin (L.n + 1)) :
    (T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 1) = (L.step (i + 1)).2 1 →
      stepParameter z (L.step (i + 1)) * D.exitSide (L.step (i + 1)) = D.exitSide (L.step i)) ∧
    (T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 1) = (L.step (i + 1)).2 3 →
      T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 2) = (L.step (i + 1)).2 1 →
      stepParameter z (L.step (i + 1)) * D.exitSide (L.step (i + 1)) = -D.exitSide (L.step i)) := by
  have hg := D.sideLen_glue (L.step i).1
    (show (L.step i).2 0 ≠ (L.step i).2 3 from (L.step i).2.injective.ne (by decide))
    (show (L.step i).2 1 ≠ (L.step i).2 3 from (L.step i).2.injective.ne (by decide))
    (show (L.step i).2 2 ≠ (L.step i).2 3 from (L.step i).2.injective.ne (by decide))
  rw [← L.vertex_step_succ i,
    ← show (L.step (i + 1)).1 = (T.neighbourSide (L.step i).1 ((L.step i).2 3)).1 from
      congrArg Prod.fst (L.tet_step_succ i)] at hg
  have hap : T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 3) =
      (L.step (i + 1)).2 2 := by
    rw [show (L.step (i + 1)).2 2 = (T.neighbourSide (L.step i).1 ((L.step i).2 3)).2 from
      congrArg Prod.snd (L.tet_step_succ i)]
    exact T.gluingPerm_apply_self _ _
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_⟩
  · have h2 : T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 2) =
        (L.step (i + 1)).2 3 := by
      obtain ⟨y, hy⟩ := (L.step (i + 1)).2.surjective
        (T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 2))
      rw [← hy]
      congr 1
      fin_cases y
      · exact absurd ((T.gluingPerm _ _).injective (hy.symm.trans (L.vertex_step_succ i)))
          ((L.step i).2.injective.ne (by decide))
      · exact absurd ((T.gluingPerm _ _).injective (hy.symm.trans h1.symm))
          ((L.step i).2.injective.ne (by decide))
      · exact absurd ((T.gluingPerm _ _).injective (hy.symm.trans hap.symm))
          ((L.step i).2.injective.ne (by decide))
      · rfl
    rw [h1, h2] at hg
    rw [← D.sideLen_enter hz]
    exact hg
  · rw [h1, h2] at hg
    rw [← D.sideLen_enter hz, D.sideLen_swap, hg]
    rfl

end TuraevViro.GluedTetrahedra.Decoration

namespace FundamentalShadowLink.OneBlock

open TuraevViro GluedTetrahedra

/-- The shapes of the example. -/
abbrev shape : triangulation.Tet → ℂ := fun _ => (1 + Complex.I) / 2

theorem gluingPerm_apply (t : Bool × Fin 4) (b x : Fin 4) :
    triangulation.gluingPerm t b x = Equiv.swap 1 2 x := by
  simp only [GluedTetrahedra.gluingPerm]
  split_ifs <;> simp

theorem edgeParameters_shape :
    edgeParameters ((1 + Complex.I) / 2) 0 = (1 + Complex.I) / 2 ∧
      edgeParameters ((1 + Complex.I) / 2) 1 = 1 + Complex.I ∧
      edgeParameters ((1 + Complex.I) / 2) 2 = Complex.I := by
  simp [edgeParameters, Complex.ext_iff, Complex.normSq, Complex.div_re, Complex.div_im]
  norm_num

/-- Six sides carried along a loop with these parameters do not add up to zero. -/
theorem first_sum_ne_zero (A : Fin 6 → ℂ) (h5 : A 5 ≠ 0) (p : Fin 6 → ℂ)
    (hp : ∀ i, p i = edgeParameters ((1 + Complex.I) / 2)
      ((![(2, 1), (1, -1), (1, 1), (2, -1), (0, 1), (0, -1)] : Fin 6 → Fin 3 × ℤ) i).1 ^
        ((![(2, 1), (1, -1), (1, 1), (2, -1), (0, 1), (0, -1)] : Fin 6 → Fin 3 × ℤ) i).2)
    (h : ∀ i : Fin 6, i ≠ 5 → p (i + 1) * A (i + 1) = -A i)
    (hsum : ∑ i, (p i - 1) * A i = 0) : False := by
  obtain ⟨e0, e1, e2⟩ := edgeParameters_shape
  have a4 : A 4 = -(p 5 * A 5) := neg_eq_iff_eq_neg.1 (h 4 (by decide)).symm
  have a3 : A 3 = -(p 4 * A 4) := neg_eq_iff_eq_neg.1 (h 3 (by decide)).symm
  have a2 : A 2 = -(p 3 * A 3) := neg_eq_iff_eq_neg.1 (h 2 (by decide)).symm
  have a1 : A 1 = -(p 2 * A 2) := neg_eq_iff_eq_neg.1 (h 1 (by decide)).symm
  have a0 : A 0 = -(p 1 * A 1) := neg_eq_iff_eq_neg.1 (h 0 (by decide)).symm
  rw [Fin.sum_univ_six, a0, a1, a2, a3, a4] at hsum
  refine h5 ((mul_eq_zero.1 (show (-4 - 4 * Complex.I) * A 5 = 0 from ?_)).resolve_left ?_)
  · rw [← hsum]
    simp [hp, e0, e1, e2, zpow_neg, Complex.ext_iff, Complex.normSq, Complex.div_re,
      Complex.div_im]
    constructor <;> ring
  · simp [Complex.ext_iff]

/-- Nor do six sides with these parameters add up to zero. -/
theorem last_sum_ne_zero (A : Fin 6 → ℂ) (h5 : A 5 ≠ 0) (p : Fin 6 → ℂ)
    (hp : ∀ i, p i = edgeParameters ((1 + Complex.I) / 2)
      ((![(1, 1), (2, -1), (0, 1), (0, -1), (2, 1), (1, -1)] : Fin 6 → Fin 3 × ℤ) i).1 ^
        ((![(1, 1), (2, -1), (0, 1), (0, -1), (2, 1), (1, -1)] : Fin 6 → Fin 3 × ℤ) i).2)
    (h : ∀ i : Fin 6, i ≠ 5 → p (i + 1) * A (i + 1) = -A i)
    (hsum : ∑ i, (p i - 1) * A i = 0) : False := by
  obtain ⟨e0, e1, e2⟩ := edgeParameters_shape
  have a4 : A 4 = -(p 5 * A 5) := neg_eq_iff_eq_neg.1 (h 4 (by decide)).symm
  have a3 : A 3 = -(p 4 * A 4) := neg_eq_iff_eq_neg.1 (h 3 (by decide)).symm
  have a2 : A 2 = -(p 3 * A 3) := neg_eq_iff_eq_neg.1 (h 2 (by decide)).symm
  have a1 : A 1 = -(p 2 * A 2) := neg_eq_iff_eq_neg.1 (h 1 (by decide)).symm
  have a0 : A 0 = -(p 1 * A 1) := neg_eq_iff_eq_neg.1 (h 0 (by decide)).symm
  rw [Fin.sum_univ_six, a0, a1, a2, a3, a4] at hsum
  refine h5 ((mul_eq_zero.1 (show (-(4 * Complex.I)) * A 5 = 0 from ?_)).resolve_left ?_)
  · rw [← hsum]
    simp [hp, e0, e1, e2, zpow_neg, Complex.ext_iff, Complex.normSq, Complex.div_re,
      Complex.div_im]
    constructor <;> ring
  · simp [Complex.ext_iff]

/-- Four sides carried along the loop on the equator do not add up to zero. -/
theorem middle_sum_ne_zero (A : Fin 4 → ℂ) (h3 : A 3 ≠ 0) (p : Fin 4 → ℂ)
    (hp : ∀ i, p i = edgeParameters ((1 + Complex.I) / 2)
      ((![(1, -1), (1, 1), (0, 1), (0, -1)] : Fin 4 → Fin 3 × ℤ) i).1 ^
        ((![(1, -1), (1, 1), (0, 1), (0, -1)] : Fin 4 → Fin 3 × ℤ) i).2)
    (h₀ : p 1 * A 1 = -A 0) (h₁ : p 2 * A 2 = A 1) (h₂ : p 3 * A 3 = -A 2)
    (hsum : ∑ i, (p i - 1) * A i = 0) : False := by
  obtain ⟨e0, e1, e2⟩ := edgeParameters_shape
  rw [Fin.sum_univ_four, neg_eq_iff_eq_neg.1 h₀.symm, ← h₁, neg_eq_iff_eq_neg.1 h₂.symm] at hsum
  refine h3 ((mul_eq_zero.1 (show (-(4 * Complex.I)) * A 3 = 0 from ?_)).resolve_left ?_)
  · rw [← hsum]
    simp [hp, e0, e1, zpow_neg, Complex.ext_iff, Complex.normSq, Complex.div_re, Complex.div_im]
    constructor <;> ring
  · simp [Complex.ext_iff]

/-- The loops translate by non-zero multiples of their first sides. -/
theorem cuspPairing_cuspCurve_ne_zero (D : triangulation.Decoration)
    (hz : ∀ t, shape t = -(D.pairProd t 1 / D.pairProd t 2)) (k : Fin 3) :
    triangulation.cuspPairing D.sideVec (triangulation.complexFlux (loopFlux (cuspCurve k))) ≠
      0 := by
  have hne : ∀ x : triangulation.Tet × Perm (Fin 4), D.exitSide x ≠ 0 := fun x =>
    div_ne_zero (D.w_ne _ (x.2.injective.ne (by decide)))
      (mul_ne_zero (D.w_ne _ (x.2.injective.ne (by decide)))
        (D.w_ne _ (x.2.injective.ne (by decide))))
  rw [D.cuspPairing_sideVec_loopFlux]
  simp only [D.sideLen_middle hz]
  refine div_ne_zero (fun hsum => ?_) two_ne_zero
  have hval : ∀ (L : triangulation.CuspLoop) (tab : Fin (L.n + 1) → Fin 3 × ℤ),
      (∀ i, ((leadingEdge (L.step i).2).parameterIndex, (Perm.sign (L.step i).2 : ℤ)) = tab i) →
        ∀ i, Decoration.stepParameter shape (L.step i) =
          edgeParameters ((1 + Complex.I) / 2) (tab i).1 ^ (tab i).2 := fun L tab h i => by
    rw [← h i]
    rfl
  fin_cases k
  · change ∑ i : Fin 6, (Decoration.stepParameter shape (firstCurve.step i) - 1) *
      D.exitSide (firstCurve.step i) = 0 at hsum
    exact first_sum_ne_zero (fun i => D.exitSide (firstCurve.step i)) (hne _) _
      (hval firstCurve ![(2, 1), (1, -1), (1, 1), (2, -1), (0, 1), (0, -1)] (by decide +kernel))
      (fun i hi => (D.sideLen_step hz firstCurve i).2 (by rw [gluingPerm_apply]; revert i; decide)
        (by rw [gluingPerm_apply]; revert i; decide)) hsum
  · change ∑ i : Fin 4, (Decoration.stepParameter shape (middleCurve.step i) - 1) *
      D.exitSide (middleCurve.step i) = 0 at hsum
    exact middle_sum_ne_zero (fun i => D.exitSide (middleCurve.step i)) (hne _) _
      (hval middleCurve ![(1, -1), (1, 1), (0, 1), (0, -1)] (by decide +kernel))
      ((D.sideLen_step hz middleCurve 0).2 (by rw [gluingPerm_apply]; decide)
        (by rw [gluingPerm_apply]; decide))
      ((D.sideLen_step hz middleCurve 1).1 (by rw [gluingPerm_apply]; decide))
      ((D.sideLen_step hz middleCurve 2).2 (by rw [gluingPerm_apply]; decide)
        (by rw [gluingPerm_apply]; decide)) hsum
  · change ∑ i : Fin 6, (Decoration.stepParameter shape (lastCurve.step i) - 1) *
      D.exitSide (lastCurve.step i) = 0 at hsum
    exact last_sum_ne_zero (fun i => D.exitSide (lastCurve.step i)) (hne _) _
      (hval lastCurve ![(1, 1), (2, -1), (0, 1), (0, -1), (2, 1), (1, -1)] (by decide +kernel))
      (fun i hi => (D.sideLen_step hz lastCurve i).2 (by rw [gluingPerm_apply]; revert i; decide)
        (by rw [gluingPerm_apply]; revert i; decide)) hsum

/-- **The exterior of the one-block link has an adjoint torsion** along curves represented by the
three loops: with the holonomy of its complete structure it is not zero and unique up to sign. -/
theorem exists_adjointTorsion (hD : link₁.IsOctahedralSplitting triangulation shape) {x₀}
    {ρ : FundamentalGroup _ x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hdev : triangulation.HasDevelopingHolonomy shape ρ) (μ : Fin 3 → C(Circle, _))
    (hμ : ∀ k, (cuspCurve k).Represents (μ k))
    (hμT : ∀ k θ, μ k θ ∈ triangulation.cuspTorus (cuspEquiv.symm k)) :
    ∃ τ : ℂ, τ ≠ 0 ∧
      TriangulationB.IsAdjointTorsion ρ (fun k => triangulation.cuspTorus (cuspEquiv.symm k)) μ τ ∧
      ∀ τ', TriangulationB.IsAdjointTorsion ρ
          (fun k => triangulation.cuspTorus (cuspEquiv.symm k)) μ τ' → τ' = τ ∨ τ' = -τ := by
  have hT := isTorusCusped
  obtain ⟨F, S, G, -, hG⟩ := FundamentalShadowLink.exists_isDevelopment_of_isOctahedralSplitting hD
  obtain ⟨γ, D, htrans, hinv, hz⟩ :=
    GluedTetrahedra.exists_decoration (hG.isCompleteShape hT.1) hdev
  have hA := D.adTrans_eq_coeffHom γ ρ htrans hinv
  obtain ⟨G', Γ, hΓ, hG'⟩ := hD.exists_gaussianHolonomy hdev
    GluedTetrahedra.closure_range_crossingLoop
    (GluedTetrahedra.eqvGen_face γ)
  obtain ⟨B, hB⟩ := hT.exists_isBasicEdges fun _ => 1
  obtain ⟨r', hr'⟩ : ∃ r' : Fin 3 ↪ triangulation.Edge, Finset.univ.map r' = Bᶜ := by
    have h3 : Bᶜ.card = 3 := by
      have h1 := hB.1
      have h2 := hT.card_edge_eq_card_tet
      have h4 := Fintype.card_congr cuspEquiv
      rw [Fintype.card_fin] at h4
      rw [card_compl]
      omega
    refine ⟨(Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans h3)).symm.toEmbedding.trans
      (Function.Embedding.subtype _), ?_⟩
    ext x
    simp only [mem_map, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ =>
        hi ▸ ((Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans h3)).symm i).2,
      fun hx => ⟨Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans h3) ⟨x, hx⟩, by simp⟩⟩
  have e := Fintype.equivOfCardEq hT.card_edge_eq_card_tet.symm
  let r : Fin 3 ↪ triangulation.Tet := r'.trans e.symm.toEmbedding
  have hc : ∀ k, triangulation.cuspAt ((cuspCurve k).step 0).1 (((cuspCurve k).step 0).2 0) =
      cuspEquiv.symm k :=
          fun k => cuspEquiv.injective (by rw [cuspEquiv_cuspCurve, apply_symm_apply])
  have hinc := GluedTetrahedra.sqDet_cuspIncidence (reflTransGen_cuspAdjacent γ) (cuspEquiv.symm 0)
      e r
    cuspEquiv.symm (Q := fun _ => 1) (by
      convert hB using 1
      ext x
      have hx := congrArg (x ∈ ·) hr'
      simp only [mem_map, mem_univ, true_and, mem_compl, eq_iff_iff] at hx
      simp only [mem_map_equiv, mem_sdiff, mem_univ, true_and]
      rw [← not_iff_not, ← hx]
      simp [r])
  have htr := cuspPairing_cuspCurve_ne_zero D hz
  have hdet := D.det_scaledMatrix_ne_zero hT.1 hz (fun _ => by simp) e r cuspCurve cuspEquiv.symm
    hc htr (by rw [hinc]; norm_num)
  obtain ⟨τ, hτ⟩ := D.exists_isAdjointTorsion hT S γ ρ hA cuspEquiv.symm μ cuspCurve hμ htr e r hc
    hinc hdet hμT
  refine ⟨τ, fun h0 => ?_, hτ, fun τ' hτ' =>
    D.isAdjointTorsion_eq_or_neg hT S γ ρ hA cuspEquiv.symm μ cuspCurve hμ htr hΓ hG' e r hc hinc
      hdet hτ hτ'⟩
  have hsq := D.sq_eq_of_isAdjointTorsion hT S γ ρ hA cuspEquiv.symm μ cuspCurve hμ htr hΓ hG' e r
    hc hinc hdet hτ
  rw [h0, zero_pow two_ne_zero] at hsq
  exact pow_ne_zero 2 (div_ne_zero hdet (mul_ne_zero two_ne_zero
    (Finset.prod_ne_zero_iff.2 fun x _ => D.edgeAreaSq_ne_zero x))) hsq.symm

end FundamentalShadowLink.OneBlock

end
