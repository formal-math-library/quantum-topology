/-
The orientation along the scaling of a piece is the orientation of the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Sign
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TriangleSign
import Canon.Lemmas.FloerApplications.Taubes.ConstantTransport
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.PathSign
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.PieceScaling

/-!
# The orientation along the scaling of a piece

An orientation of the normal forms orients the framed strip of a piece along its scaling.  At the
end this is the orientation of the triangle read in the gauge: the two scalings of the piece span
a square of Fredholm operators, at the parameter zero a segment of potentials and at the parameter
one a single operator.

## Main results

* `FloerTheory.RectangleSigns.exists_isPathSign_piece`: the orientation along the scaling.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter SingularInstanton
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation
open FarFloer.Signs hiding scaledFamily
open FarFloer.ContactIndependence (triangleStrip cornerPoint frameStructure IsOverTriangle
  triangleSections triangleTargets triangleForms triangleOperator)
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- At height zero the terms of the square are those of the scaled framed strip. -/
theorem pieceSquare_zero (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (τ : ℝ) :
    pieceSquare r K G (τ, 0) =
      scaledTerm ({0} : Finset ℝ) (pieceFamily r K G) (pieceTerm r K G) τ :=
  funext fun p => by
    simp only [pieceSquare, Pi.add_apply, Pi.smul_apply]
    module

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {Tα Tβ Tγ : Set X} {x y v : X} {r : StripRep d X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v} {F : FramedTriple (d := d) Tα Tβ Tγ} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  (hK : IsSettledTriangleFamily Tα Tβ Tγ K) (hr : IsOverTriangle r K ψ)
  (hG : IsTriangleGauge F (scaledTriangleRep r K 0) x y v k G)
include hK hr hG

/-- **At the parameter zero** the terms of the two scalings are potentials with the angles of the
crossings. -/
theorem isTrianglePotential_piece :
    IsTrianglePotential (F.ab.angle x) (F.bc.angle y) (shiftEnd k (F.ac.angle v))
        (pieceSquare r K G (0, 0)) ∧
      IsTrianglePotential (F.ab.angle x) (F.bc.angle y) (shiftEnd k (F.ac.angle v))
        (pieceTerm (scaledTriangleRep r K 0) (FarFloer.Signs.scaledFamily 0 K) G) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hr₀ := hK.isOverTriangle_scaled hr h0
  have hS := hG.isTrianglePotential hr₀ (isComplexFamily_scaledFamily_zero K)
  refine ⟨?_, hS.congr fun p hp =>
    (IsTamedTriangleFamily.gaugePotential_eq_triangleGaugedTerm hp).symm⟩
  have hstart := (isFramedStrip_piece hK hr hG).start
  have hsq : ∀ σ ∈ ({1, 0} : Set ℝ), ∀ p ∈ triangleStrip, ∀ u,
      pieceFamily r K G (σ, p) (pieceFamily r K G (σ, p) u) = -u := fun σ hσ p hp => by
    refine (isFramedStrip_piece hK hr hG).sq σ ?_ p ((Set.ext_iff.1 puncturedStrip_zero p).2 hp)
    rcases hσ with rfl | rfl
    exacts [right_mem_Icc.2 zero_le_one, h0]
  have hKs : ∀ σ ∈ ({1, 0} : Set ℝ),
      ContDiffOn ℝ ∞ (fun p => pieceFamily r K G (σ, p)) triangleStrip := by
    rintro σ (rfl | rfl)
    · exact (hK.contDiffOn_gaugedLead hr hG).congr fun p hp => pieceFamily_one hK hr hG hp
    · exact contDiffOn_const.congr fun p _ => hstart p
  rw [pieceSquare_zero]
  refine ⟨contDiffOn_scaledTerm_zero hKs (contDiffOn_pieceTerm hK hr hG),
    (endLimit_scaledTerm (hK.endLimit_triangleGaugedTerm hr hG (endLimit_of_convergesAtEnd (R := 0)
      (hS.contDiffOn.mono (endRegion_subset_triangleStrip (-1))) contDiffOn_const
        hS.left))).convergesAtEnd, ?_,
    (endLimit_scaledTerm (hK.endLimit_triangleGaugedTerm hr hG (endLimit_of_convergesAtEnd (R := 0)
      (hS.contDiffOn.mono (endRegion_subset_triangleStrip 1)) contDiffOn_const
        hS.right))).convergesAtEnd⟩
  obtain ⟨-, a₁, h₁⟩ := exists_endLimit_pieceLead hK hr hG
  have hmem : ∀ {q : ℝ × ℝ}, q ∈ strip → (1 : ℝ) ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 →
      cornerPoint q ∈ triangleStrip := fun {q} hq hT => by
    simp at hT
    exact (cornerPoint_mem hq (by linarith)).1
  have hlim := endLimit_cornerField_scaledTerm (B := pieceTerm r K G) hsq
    (h₁.congr (T₀ := 1) fun q hq hT => pieceFamily_one hK hr hG (hmem hq hT))
    ((EndLimit.const (Gauge.mulI d) (-1)).congr (T₀ := 1) fun q _ _ => hstart (cornerPoint q))
    ((hK.endLimit_cornerField_gauged hr hG).congr (T₀ := 1) fun q hq hT => by
      simp only [cornerField, pieceFamily_one hK hr hG (hmem hq hT)])
  refine (hlim.congr (T₀ := 1) fun q _ _ => ?_).convergesAtEnd
  simp only [cornerField, cornerPotential, hstart]

/-- **The gauge carries the scaled operators** to the operators at height one of the square. -/
theorem intertwines_piece (hF : F.ExtendsLocally) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (hG.change (hK.isOverTriangle_scaled hr (left_mem_Icc.2 zero_le_one))
      (isComplexFamily_scaledFamily_zero K)).Intertwines (triangleScalingOperator r K τ)
      (triangleFieldOperator (fun p => pieceFamily r K G (τ, p))
        (pieceSquare r K G (τ, 1))) := by
  have hKτ := hK.scaled hτ
  have hrτ := hK.isOverTriangle_scaled hr hτ
  have hop : triangleScalingOperator r K τ = triangleFieldOperator
      (frameStructure (scaledTriangleRep r K τ) (FarFloer.Signs.scaledFamily τ K))
      (scaledTriangleRep r K τ).potential := rfl
  refine ⟨hop ▸ isLinearMap_triangleFieldOperator _ _, fun u hu => ?_, fun ξ hξ => ?_⟩
  · rw [hop]
    exact triangleFieldOperator_mem_targets (hKτ.isTriangleField hrτ hF) ⟨u, hu⟩
  funext p
  show _ = Ring.inverse (G p) (triangleScalingOperator r K τ (fieldMul G ξ) p)
  by_cases hp : p ∈ triangleStrip
  · have hu : UniqueDiffWithinAt ℝ strip p :=
      ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) p hp.1
    have hd := fderivWithin_clm_apply hu
      ((differentiableWithinAt_inter (isOpen_compl_singleton.mem_nhds hp.2)).1
        ((hG.contDiffOn p hp).differentiableWithinAt (by simp)))
      (differentiableWithinAt_strip hξ.1.2.1 hp)
    have hinv : ∀ w, Ring.inverse (G p) (G p w) = w := fun w =>
      DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hG.isUnit hp)) w
    rw [hop]
    simp only [triangleFieldOperator, if_pos hp, show fieldMul G ξ = fun q => G q (ξ q) from rfl,
      hd, pieceFamily_eq_scaled hK hr hG hτ hp, pieceSquare, Pi.add_apply, Pi.smul_apply,
      pieceTerm, triangleGaugedLead, triangleGaugedTerm, mul_apply_eq_comp, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_add, map_smul, hinv,
      sub_self, zero_smul, one_smul, zero_add, smul_add]
    abel
  · simp [triangleFieldOperator, triangleScalingOperator, triangleOperator, hp]

variable {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →
  (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- **The orientation along the scaling of a piece.** It is that of the potential at the parameter
zero, and at the parameter one the orientation of the triangle read in the gauge. -/
theorem exists_isPathSign_piece (hF : F.ExtendsLocally) (hsgn : IsTriangleModelSigns sgn) :
    ∃ o, IsPathSign (triangleSectionSubmodule d) (triangleTargetSubmodule d) (triangleForms d)
        (fun τ => triangleFieldOperator (fun p => pieceFamily r K G (τ, p))
          (pieceSquare r K G (τ, 0))) o ∧
      (∀ f, IsTriangleFraming f (pieceSquare r K G (0, 0)) → o 0 f =
        sgn (F.ab.angle x) (F.bc.angle y) (shiftEnd k (F.ac.angle v))
          (pieceSquare r K G (0, 0)) f) ∧
      ∀ b : StripBorder d, b.IsFraming (triangleOperator r K) (triangleSections d)
          (triangleTargets d) (triangleForms d) →
        (changeBorder G (fun p => Ring.inverse (G p)) b).IsFraming
            (triangleFieldOperator (fun p => pieceFamily r K G (1, p))
              (pieceSquare r K G (1, 0)))
            (triangleSections d) (triangleTargets d) (triangleForms d) ∧
          o 1 (changeBorder G (fun p => Ring.inverse (G p)) b) =
            triangleOrientationSign sgn F x y v K r b := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hr₀ := hK.isOverTriangle_scaled hr m0
  have hK₀ := isComplexFamily_scaledFamily_zero K
  set C := hG.change hr₀ hK₀
  set D : ℝ × ℝ → (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ := fun z =>
    triangleFieldOperator (fun p => pieceFamily r K G (z.1, p)) (pieceSquare r K G z)
  have hR : ∀ z : ℝ × ℝ, z.1 ∈ Icc (0 : ℝ) 1 →
      (triangleSpaces d).Realises (D z) (pieceMap r K G z) ∧ IsFredholm (pieceMap r K G z) :=
    fun z hz => ⟨realises_pieceMap hK hr hG hz, isFredholm_pieceMap hK hr hG hz⟩
  have hsq : IsTriangleFredholmFamily D (Icc 0 1 ×ˢ Icc 0 1) :=
    ⟨pieceMap r K G, (continuousOn_pieceMap hK hr hG hF).mono
      (prod_mono Subset.rfl (subset_univ _)), fun z hz => hR z hz.1⟩
  obtain ⟨ha, hb, hc⟩ := isGeneric_corners (F := F) hr k
  have hs := hsgn _ _ _ ha hb hc
  obtain ⟨hPa, hPb⟩ := isTrianglePotential_piece hK hr hG
  -- at the parameter zero the operators are normal forms
  set S : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun t p =>
    (1 - t) • pieceSquare r K G (0, 0) p + t •
      pieceTerm (scaledTriangleRep r K 0) (FarFloer.Signs.scaledFamily 0 K) G p
  have hD0 : ∀ t : ℝ, D (0, t) = triangleModelOperator (S t) := fun t => by
    have e : pieceSquare r K G (0, t) = S t := funext fun p => by
      simp only [pieceSquare, S, Pi.add_apply, Pi.smul_apply]
      module
    rw [← triangleFieldOperator_mulI, ← e]
    simp only [D, (isFramedStrip_piece hK hr hG).start]
  have hS0 : S 0 = pieceSquare r K G (0, 0) := funext fun p => by simp only [S]; module
  have hS1 : S 1 = pieceTerm (scaledTriangleRep r K 0) (FarFloer.Signs.scaledFamily 0 K) G :=
    funext fun p => by simp only [S]; module
  have hSP : ∀ t ∈ Icc (0 : ℝ) 1,
      IsTrianglePotential (F.ab.angle x) (F.bc.angle y) (shiftEnd k (F.ac.angle v)) (S t) :=
    fun t ht => convex_isTrianglePotential _ _ _ hPa hPb (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel 1 t)
  -- at the parameter one there is a single operator
  have hD1 : ∀ t : ℝ, D (1, t) = D (1, 0) := fun t => by
    funext ξ p
    by_cases hp : p ∈ triangleStrip
    · simp only [D, triangleFieldOperator, if_pos hp, pieceSquare_one hK hr hG _ hp]
    · simp [D, triangleFieldOperator, hp]
  have hside : IsTriangleFredholmFamily (fun τ => D (τ, 0)) (Icc 0 1) :=
    hsq.comp (γ := fun τ => (τ, (0 : ℝ))) (continuousOn_id.prodMk continuousOn_const)
      fun τ hτ => ⟨hτ, m0⟩
  have hL : IsTriangleFredholmFamily (triangleScalingOperator r K) (Icc 0 1) :=
    ⟨_, continuousOn_scaledPieceMap hK hr hG hF, fun τ hτ =>
      ⟨realises_scaledPieceMap hK hr hG hF hτ, isFredholm_scaledPieceMap hK hr hG hF hτ⟩⟩
  have hint : ∀ τ ∈ Icc (0 : ℝ) 1, C.Intertwines (triangleScalingOperator r K τ) (D (τ, 1)) :=
    fun τ hτ => intertwines_piece hK hr hG hF hτ
  obtain ⟨o, ho, ho₀⟩ := exists_isPathSign (R := triangleSpaces d) (D := fun τ => D (τ, 0))
    (L := fun τ => pieceMap r K G (τ, 0)) (fun τ hτ => (hR (τ, 0) hτ).1)
    (fun τ hτ => (hR (τ, 0) hτ).2) (continuousOn_pieceMap_zero hK hr hG)
    (o₀ := sgn (F.ab.angle x) (F.bc.angle y) (shiftEnd k (F.ac.angle v))
      (pieceSquare r K G (0, 0)))
    (fun f hf => hs.eq_one_or _ f hPa (by
      change f.IsFraming (D (0, 0)) _ _ _ at hf
      rw [hD0, hS0] at hf
      exact hf))
    fun f g hf hg => by
      change f.IsFraming (D (0, 0)) _ _ _ at hf
      change g.IsFraming (D (0, 0)) _ _ _ at hg
      rw [hD0, hS0] at hf hg
      show _ = _ * relSign (D (0, 0)) _ _ _ f g
      rw [hD0, hS0]
      exact hs.mul_relSign _ f g hPa hf hg
  refine ⟨o, ho, fun f hf => ho₀ f ?_, fun b hbf => ?_⟩
  · show f.IsFraming (D (0, 0)) _ _ _
    rw [hD0, hS0]
    exact hf
  have hb1 : b.IsFraming (triangleScalingOperator r K 1) (triangleSections d) (triangleTargets d)
      (triangleForms d) := by
    rw [show triangleScalingOperator r K 1 = triangleOperator r K from
      hK.triangleOperator_scaled_one hr]
    exact hbf
  have hb' : (b.transport C.out C.back).IsFraming (D (1, 1)) (triangleSections d)
      (triangleTargets d) (triangleForms d) := C.isFraming (hint 1 m1) hb1
  have hb'' : (b.transport C.out C.back).IsFraming (D (1, 0)) (triangleSections d)
      (triangleTargets d) (triangleForms d) := hD1 1 ▸ hb'
  refine ⟨hb'', ?_⟩
  show o 1 (b.transport C.out C.back) = _
  obtain ⟨f, hf⟩ := hL.exists_framing m0
  obtain ⟨σ, hσ⟩ := hL.exists_transportSign f b
  have hf' : (f.transport C.out C.back).IsFraming (D (0, 1)) (triangleSections d)
      (triangleTargets d) (triangleForms d) := C.isFraming (hint 0 m0) hf
  have hσ' := C.transportSign (D := triangleScalingOperator r K) (D' := fun τ => D (τ, 1)) hint
    hf hb1 hσ
  obtain ⟨g, hg⟩ := hside.exists_framing m0
  obtain ⟨σ₁, h₁⟩ := (hsq.comp (γ := fun t => ((0 : ℝ), t))
    (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨m0, ht⟩).exists_transportSign g
      (f.transport C.out C.back)
  obtain ⟨σ₂, h₂⟩ := hside.exists_transportSign g (b.transport C.out C.back)
  have hlin : IsLinearMap ℝ fun u : triangleSectionSubmodule d => D (1, 0) u :=
    hside.isLinearMap m1
  have h₃ : TransportSign (fun t => D (1, t)) (triangleSections d) (triangleTargets d)
      (triangleForms d) (b.transport C.out C.back) (b.transport C.out C.back) 1 := by
    refine transportSign_congr (fun t _ u _ => by rw [hD1 t]) ?_
    rw [← relSign_self (U0 := triangleSections d) (T0 := triangleTargets d) hb''
      (triangleSectionSubmodule d).zero_mem (triangleTargetSubmodule d).zero_mem hlin.map_zero]
    exact FarFloer.Taubes.transportSign_const (U0 := triangleSectionSubmodule d)
      (T0 := triangleTargetSubmodule d) hlin hb''
  have key := hsq.transportSign_square hg hb'' hf' hb' h₁ hσ' h₂ h₃
  rw [mul_one] at key
  have hend := ho.transport 0 m0 1 m1 g (b.transport C.out C.back) σ₂ hg hb''
    (transportSign_congr (fun t _ u _ => by simp) h₂)
  have hg0 : IsTriangleFraming g (S 0) := by
    have h : g.IsFraming (D (0, 0)) (triangleSections d) (triangleTargets d) (triangleForms d) :=
      hg
    rwa [hD0] at h
  have hf1 : IsTriangleFraming (f.transport C.out C.back) (S 1) := by
    have h := hf'
    rwa [hD0] at h
  have hseg := hs.transport S g (f.transport C.out C.back) σ₁ hSP
    (isTriangleSupContinuous_segment continuousOn_id hPa hPb) hg0 hf1
    (transportSign_congr (fun t _ u _ => by rw [hD0 t]) h₁)
  have hG' := hG.isTriangleFraming hr₀ hK₀ hf
  have e := triangleOrientationSign_eq hr₀ hL hsgn hG hf hσ
  rw [triangleGaugeSign] at e
  have hcongr : sgn (F.ab.angle x) (F.bc.angle y) (shiftEnd k (F.ac.angle v)) (S 1)
      (f.transport C.out C.back) = sgn (F.ab.angle x) (F.bc.angle y) (shiftEnd k (F.ac.angle v))
        (gaugePotential (scaledTriangleRep r K 0) G)
        (changeBorder G (fun p => Ring.inverse (G p)) f) := by
    rw [hS1]
    exact hs.congr ha hb hc (hG.isTrianglePotential hr₀ hK₀)
      (fun p hp => (IsTamedTriangleFamily.gaugePotential_eq_triangleGaugedTerm hp).symm) hG'
  rw [hS0] at hseg hg0
  rw [hend, ho₀ g hg, e, ← hcongr, hseg, ← key]
  ring

end FloerTheory.RectangleSigns

end
