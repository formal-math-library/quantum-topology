/-
The shapes of the complete structure with other quad types.
-/
import Canon.KnotResurgence.GeometricShape
import Canon.Lemmas.FurtherTheory.KnotResurgence.QuadType.RealDilogarithm
import Canon.Lemmas.FurtherTheory.KnotResurgence.QuadType.Renumber
import Canon.Lemmas.KnotResurgence.LabelledGluing
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Dilogarithm.Rogers

/-!
# Geometric shapes with other quad types

When the quad types are turned, a shape becomes another parameter of the same ideal tetrahedron.
The volumes, the cusp tori and the holonomy of the developing map stay, so the turned shapes of the
complete hyperbolic structure are again its shapes.

## Main results

* `FurtherTheory.QuadType.blochWigner_edgeParameters`: the three parameters have one volume.
* `FurtherTheory.QuadType.hasDevelopingHolonomy_turn`: the holonomy is the same.
* `FurtherTheory.QuadType.isGeometricShape_turn`: geometric shapes stay geometric.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra UpperHalfSpace Hyperbolic
open TuraevViro.GluedTetrahedra.FigureEightQuads (shift shift_spec)
open scoped MatrixGroups OnePoint

namespace FurtherTheory.QuadType

/-- The Bloch–Wigner function takes one value at `z` and `1 - 1/z`. -/
theorem blochWigner_one_sub_inv {z : ℂ} (h0 : z ≠ 0) :
    Complex.blochWigner (1 - z⁻¹) = Complex.blochWigner z := by
  by_cases him : z.im = 0
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = z := ⟨z.re, Complex.ext rfl him.symm⟩
    rw [blochWigner_ofReal, ← blochWigner_ofReal (1 - x⁻¹)]
    push_cast
    rfl
  · have hz : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (.inr him)
    have hz' : 1 - z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 (.inr (by simpa using him))
    have h1 := VolumeConjecture.Expansion.dilog_one_sub_inv hz
    have h2 := RogersSheets.principal_add_principal_one_sub hz hz'
    have e : 1 - z⁻¹ = -(1 - z) / z := by field_simp; ring
    have h3 : Real.log ‖1 - z⁻¹‖ = Real.log ‖1 - z‖ - Real.log ‖z‖ := by
      rw [e, norm_div, norm_neg, Real.log_div]
      · exact norm_ne_zero_iff.2 (Complex.slitPlane_ne_zero hz')
      · exact norm_ne_zero_iff.2 h0
    have h4 : (z⁻¹).arg = -z.arg := by
      rw [Complex.arg_inv, if_neg (Complex.slitPlane_arg_ne_pi hz)]
    have h5 : Complex.dilog (1 - z⁻¹) = Complex.dilog z + Complex.log z * Complex.log (1 - z) -
        Complex.log z ^ 2 / 2 - (Real.pi : ℂ) ^ 2 / 6 := by
      simp only [RogersSheets.principal, sub_sub_cancel] at h2
      linear_combination h1 - h2
    have h6 := congrArg Complex.im h5
    rw [show (Real.pi : ℂ) ^ 2 / 6 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) by push_cast; rfl, sq] at h6
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.log_re, Complex.log_im,
      Complex.div_ofNat_im, Complex.ofReal_im] at h6
    rw [Complex.blochWigner, Complex.blochWigner, sub_sub_cancel, h3, h4, h6]
    ring

/-- So it takes one value at the three parameters of a tetrahedron. -/
theorem blochWigner_edgeParameters {z : ℂ} (h : z ≠ 0 ∧ z ≠ 1) (k : Fin 3) :
    Complex.blochWigner (edgeParameters z k) = Complex.blochWigner z := by
  have h2 {w : ℂ} (hw : w ≠ 0 ∧ w ≠ 1) :
      Complex.blochWigner (edgeParameters w 2) = Complex.blochWigner w := by
    simpa [edgeParameters] using blochWigner_one_sub_inv hw.1
  fin_cases k
  · rfl
  · exact (congrArg _ (edgeParameters_turn h 2 2).symm).trans
      ((h2 (edgeParameters_ne h 2)).trans (h2 h))
  · exact h2 h


/-- Every complex affine map is a Möbius transformation at infinity. -/
theorem exists_moebius_affine {a : ℂ} (ha : a ≠ 0) (c : ℂ) : ∃ g : SL(2, ℂ),
    moebiusAtInfinity g ∞ = ∞ ∧
      ∀ w : ℂ, moebiusAtInfinity g (w : OnePoint ℂ) = ((a * w + c : ℂ) : OnePoint ℂ) := by
  classical
  obtain ⟨g, k, hk, hg⟩ := exists_moebiusAtInfinity_eq_gl a c 0 1 (by simpa using ha)
  have h (i j : Fin 2) := congrFun (congrFun hg i) j
  have h00 : g 0 0 = k * a := h 0 0
  have h01 : g 0 1 = k * c := h 0 1
  have h10 : g 1 0 = 0 := (h 1 0).trans (mul_zero k)
  have h11 : g 1 1 = k := (h 1 1).trans (mul_one k)
  refine ⟨g, by simp [moebiusAtInfinity, OnePoint.smul_infty_eq_ite, h10], fun w => ?_⟩
  simp only [moebiusAtInfinity, OnePoint.smul_some_eq_ite]
  simp [h00, h01, h10, h11, hk]
  field_simp

/-- The Möbius transformation between the standard positions of a tetrahedron with two of its
shapes. -/
theorem exists_moebius_turn {z : ℂ} (h : z ≠ 0 ∧ z ≠ 1) (k : Fin 3) :
    ∃ g : SL(2, ℂ), ∀ b, moebiusAtInfinity g (idealVertices (edgeParameters z k) (shift k b)) =
      idealVertices z b := by
  have h0 := h.1
  have h1 : 1 - z ≠ 0 := sub_ne_zero.2 h.2.symm
  fin_cases k
  · exact ⟨1, fun b => by simp [moebiusAtInfinity, edgeParameters]⟩
  · obtain ⟨g, hi, hg⟩ := exists_moebius_affine (neg_ne_zero.2 h1) 1
    refine ⟨g, fun b => ?_⟩
    fin_cases b
    · exact hi
    · refine (hg _).trans (congrArg _ ?_)
      show -(1 - z) * (1 / (1 - z)) + 1 = 0
      rw [neg_mul, mul_one_div_cancel h1, neg_add_cancel]
    · refine (hg _).trans (congrArg _ ?_)
      simp
    · refine (hg _).trans (congrArg _ ?_)
      simp
  · obtain ⟨g, hi, hg⟩ := exists_moebius_affine (neg_ne_zero.2 h0) z
    refine ⟨g, fun b => ?_⟩
    fin_cases b
    · exact hi
    · refine (hg _).trans (congrArg _ ?_)
      simp
    · refine (hg _).trans (congrArg _ ?_)
      simp [edgeParameters, mul_sub, h0]
    · refine (hg _).trans (congrArg _ ?_)
      simp

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {σ : T.Tet → Perm (Fin 4)}

/-- The cusp tori are the same after a renumbering. -/
theorem iUnion_cuspTorus_relabel :
    ⋃ h, (T.relabel 1 σ).cuspTorus h = ⋃ h, T.cuspTorus h := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨-, t, q, a, hi, rfl, ha, rfl⟩
    let p : truncatedTetrahedron (T.ideal t) := ((T.relabelPoints 1 σ).symm ⟨t, q⟩).2
    refine ⟨_, t, p, (σ t).symm a, hi, rfl, ?_, (homeo_relabel fun a => rfl).symm⟩
    exact (congrArg q.1 ((σ t).apply_symm_apply a)).trans ha
  · rintro ⟨-, t, p, a, hi, rfl, ha, rfl⟩
    let q : truncatedTetrahedron ((T.relabel 1 σ).ideal t) := (T.relabelPoints 1 σ ⟨t, p⟩).2
    have hq (a : Fin 4) : q.1 (σ t a) = p.1 a := congrArg p.1 ((σ t).symm_apply_apply a)
    refine ⟨_, t, q, σ t a, ?_, rfl, (hq a).trans ha, homeo_relabel hq⟩
    exact (congrArg (T.ideal t) ((σ t).symm_apply_apply a)).mpr hi

/-- The segments from the centres of the tetrahedra are the same. -/
theorem towardsSideMap_relabel (t : T.Tet) (a : Fin 4) (s : unitInterval) :
    (T.relabel 1 σ).towardsSideMap t (σ t a) s = T.towardsSideMap t a s :=
  homeo_relabel fun b => by simp [towardsSide]

/-- The centres of the tetrahedra are the same. -/
theorem centre_relabel (t : T.Tet) : (T.relabel 1 σ).centre t = T.centre t :=
  ((T.relabel 1 σ).towardsSideMap_zero t (σ t 0)).symm.trans (towardsSideMap_relabel t 0 0)

/-- The paths through the faces are the same. -/
theorem crossingPath_relabel (f : T.Face) (s : unitInterval) :
    (T.relabel 1 σ).crossingPath f s = T.crossingPath f s := by
  simp only [crossingPath, Path.trans_apply]
  split_ifs
  · exact towardsSideMap_relabel _ _ _
  · exact towardsSideMap_relabel _ _ _

/-- Classes of paths to equal points. -/
theorem exists_transport {X ι : Type*} [TopologicalSpace X] {x : X} {c c' : ι → X} (h : c' = c)
    (γ : ∀ i, Path.Homotopic.Quotient x (c i)) : ∃ γ' : ∀ i, Path.Homotopic.Quotient x (c' i),
      ∀ i j (p : Path (c i) (c j)) (p' : Path (c' i) (c' j)), (∀ s, p' s = p s) →
        ((γ' i).trans (.mk p')).trans (γ' j).symm = ((γ i).trans (.mk p)).trans (γ j).symm := by
  subst h
  exact ⟨γ, fun i j p p' h => by rw [show p' = p from Path.ext (funext h)]⟩

/-- The loops through the faces are the same for some lifts. -/
theorem exists_crossingLoop_relabel {x₀ : M} (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) :
    ∃ γ' : ∀ t, Path.Homotopic.Quotient x₀ ((T.relabel 1 σ).centre t),
      ∀ f, (T.relabel 1 σ).crossingLoop γ' f = T.crossingLoop γ f := by
  obtain ⟨γ', h⟩ := exists_transport (funext (centre_relabel (T := T) (σ := σ))) γ
  exact ⟨γ', fun f => congrArg FundamentalGroup.fromPath
    (h _ _ (T.crossingPath f) ((T.relabel 1 σ).crossingPath f) (crossingPath_relabel (T := T) f))⟩

variable {k : T.Tet → Fin 3}

/-- The developing map of the turned shapes has the same holonomy. -/
theorem hasDevelopingHolonomy_turn {z : T.Tet → ℂ} {x₀ : M}
    {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : T.HasDevelopingHolonomy z ρ) :
    (T.relabel 1 fun t => shift (k t)).HasDevelopingHolonomy (fun t => edgeParameters (z t) (k t))
      ρ := by
  obtain ⟨hz, γ, g, hf⟩ := h
  obtain ⟨γ', hγ'⟩ := exists_crossingLoop_relabel (σ := fun t => shift (k t)) γ
  choose m hm using fun t => exists_moebius_turn (hz t) (k t)
  refine ⟨fun t => edgeParameters_ne (hz t) _, γ', fun t => g t * m t, fun f => ?_⟩
  obtain ⟨A, hA, hv⟩ := hf f
  refine ⟨A, hA.trans (congrArg ρ (hγ' f).symm), fun b' hb => ?_⟩
  obtain ⟨b, rfl⟩ := (shift (k (T.side (f, false)).1)).surjective b'
  have h1 := hv b fun e => hb (congrArg _ e)
  rw [← hm, ← hm, ← moebiusAtInfinity_mul, ← moebiusAtInfinity_mul, mul_assoc] at h1
  refine h1.trans (congrArg (fun c => moebiusAtInfinity _ (idealVertices _ c)) ?_)
  exact (T.relabelPerm_apply (fun t => shift (k t)) f b).symm

/-- **Geometric shapes stay geometric with other quad types.** -/
theorem isGeometricShape_turn {z : T.Tet → ℂ} (h : T.IsGeometricShape z) :
    (T.relabel 1 fun t => shift (k t)).IsGeometricShape fun t => edgeParameters (z t) (k t) := by
  obtain ⟨hc, hv, S, x₀, ρ, hS, hρ, hd⟩ := h
  have key (U : Set M) (hU : U = ⋃ h, T.cuspTorus h) :
      ∃ (S : CompleteStructure ↥Uᶜ) (x₀ : ↥Uᶜ)
        (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
        S.volume < ⊤ ∧
          S.IsHolonomy (ρ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀)) ∧
          (T.relabel 1 fun t => shift (k t)).HasDevelopingHolonomy
            (fun t => edgeParameters (z t) (k t)) ρ := by
    subst hU
    exact ⟨S, x₀, ρ, hS, hρ, hasDevelopingHolonomy_turn hd⟩
  exact ⟨isCompleteShape_turn hc, hv.trans_eq (sum_congr rfl fun t _ =>
    (blochWigner_edgeParameters (hc.2.1 t) _).symm), key _ iUnion_cuspTorus_relabel⟩

end FurtherTheory.QuadType

end
