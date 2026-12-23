/-
Parametrizations of a surface in the slab moved by a diffeomorphism.
-/
import Canon.Knot.SurfaceInFourSpace
import Canon.Lemmas.Knot.Cobordism.CylinderChart
import Canon.Lemmas.Knot.Cobordism.EdgeFrame
import Canon.Lemmas.Knot.SphereTangents
import Canon.Lemmas.Tangle.CarrierJets
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Surfaces in the slab moved by diffeomorphisms

A diffeomorphism of `ℝ³ × ℝ` that maps the slab `ℝ³ × [0, 1]` onto itself maps its boundary, the
two levels `0` and `1`, onto itself.  So it carries the half-plane parametrizations of a surface
in the slab to those of the image surface.  Along an end the edge of such a parametrization is
tangent to the link at this end.

## Main results

* `Published3.SurfaceImage.height_eq_iff`: the boundary of the slab is preserved.
* `Published3.SurfaceImage.isHalfPlaneChart_image`: parametrizations are carried to
  parametrizations.
* `Published3.SurfaceImage.exists_smul_of_edge`: the edge of a parametrization runs along the link
  at the end.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.SurfaceImage

open Knot

/-- Space times time. -/
private abbrev X4 : Type := EuclideanSpace ℝ (Fin 3) × ℝ

/-- The boundary of the slab `0 ≤ t ≤ 1` consists of the two levels `0` and `1`. -/
theorem frontier_slab : frontier {p : X4 | 0 ≤ p.2 ∧ p.2 ≤ 1} = {p | p.2 = 0 ∨ p.2 = 1} := by
  have h1 : {p : X4 | 0 ≤ p.2 ∧ p.2 ≤ 1} = Prod.snd ⁻¹' Icc (0 : ℝ) 1 := rfl
  have h2 : IsOpenMap (Prod.snd : X4 → ℝ) := isOpenMap_snd
  rw [h1, ← h2.preimage_frontier_eq_frontier_preimage continuous_snd, frontier_Icc zero_le_one]
  rfl

/-- A homeomorphism that maps the slab onto itself maps the two levels `0` and `1`, taken
together, onto themselves. -/
theorem height_eq_iff (ψ : X4 ≃ₜ X4)
    (hψ : ∀ p, 0 ≤ (ψ p).2 ∧ (ψ p).2 ≤ 1 ↔ 0 ≤ p.2 ∧ p.2 ≤ 1) (p : X4) :
    (ψ p).2 = 0 ∨ (ψ p).2 = 1 ↔ p.2 = 0 ∨ p.2 = 1 := by
  have h : ψ ⁻¹' {p : X4 | 0 ≤ p.2 ∧ p.2 ≤ 1} = {p | 0 ≤ p.2 ∧ p.2 ≤ 1} := ext hψ
  have h2 := ψ.preimage_frontier {p : X4 | 0 ≤ p.2 ∧ p.2 ≤ 1}
  rw [h, frontier_slab] at h2
  exact Set.ext_iff.1 h2 p

section Diffeomorph

variable (ψ : X4 ≃ₘ[ℝ] X4)

/-- A diffeomorphism of space times time that preserves the levels `0` and `1`, taken together,
carries the half-plane parametrizations of a surface to those of its image, with the forms
carried along. -/
theorem isHalfPlaneChart_image (hψ : ∀ p, (ψ p).2 = 0 ∨ (ψ p).2 = 1 ↔ p.2 = 0 ∨ p.2 = 1)
    {S : Set X4} {c : X4 → (X4 →L[ℝ] ℝ) × (X4 →L[ℝ] ℝ)} {U : Set (ℝ × ℝ)} {φ : ℝ × ℝ → X4}
    (h : IsHalfPlaneChart S c U φ) :
    IsHalfPlaneChart (ψ '' S) (fun p => ((c (ψ.symm p)).1.comp (fderiv ℝ ψ.symm p),
      (c (ψ.symm p)).2.comp (fderiv ℝ ψ.symm p))) U (ψ ∘ φ) := by
  refine ⟨h.1, ψ.contMDiff.contDiff.comp_contDiffOn h.2.1, ψ.injective.comp_injOn h.2.2.1,
    fun U' hU' hU'o => ?_, fun q hq h0 => ⟨?_, (hψ (φ q)).trans (h.2.2.2.2 q hq h0).2⟩⟩
  · obtain ⟨W, hW, hWe⟩ := h.2.2.2.1 U' hU' hU'o
    exact ⟨ψ '' W, ψ.toHomeomorph.isOpenMap W hW,
      by rw [image_comp, hWe]; exact image_inter ψ.injective⟩
  · have hd := fderiv_comp q (ψ.contMDiff.contDiff.differentiable (by simp) (φ q))
      ((h.2.1.contDiffAt (h.1.mem_nhds hq)).differentiableAt (by simp))
    have hw := (h.2.2.2.2 q hq h0).1
    simp only [wedge] at hw
    simpa only [wedge, hd, ContinuousLinearMap.comp_apply, Function.comp_apply,
      ψ.symm_apply_apply, BallCurve.fderiv_symm_fderiv] using hw

/-- Every half-plane parametrization of the image of a surface comes from one of the surface. -/
theorem isHalfPlaneChart_of_image (hψ : ∀ p, (ψ p).2 = 0 ∨ (ψ p).2 = 1 ↔ p.2 = 0 ∨ p.2 = 1)
    {S : Set X4} {c : X4 → (X4 →L[ℝ] ℝ) × (X4 →L[ℝ] ℝ)} {U : Set (ℝ × ℝ)} {φ : ℝ × ℝ → X4}
    (h : IsHalfPlaneChart (ψ '' S) (fun p => ((c (ψ.symm p)).1.comp (fderiv ℝ ψ.symm p),
      (c (ψ.symm p)).2.comp (fderiv ℝ ψ.symm p))) U φ) :
    IsHalfPlaneChart S c U (ψ.symm ∘ φ) := by
  have hψ' : ∀ p, (ψ.symm p).2 = 0 ∨ (ψ.symm p).2 = 1 ↔ p.2 = 0 ∨ p.2 = 1 := fun p => by
    rw [← hψ, ψ.apply_symm_apply]
  have h1 := isHalfPlaneChart_image ψ.symm hψ' h
  have e1 : ψ.symm '' (ψ '' S) = S := by
    rw [← image_comp, show (ψ.symm ∘ ψ : X4 → X4) = id from funext ψ.symm_apply_apply, image_id]
  have e2 : ∀ p v, fderiv ℝ ψ.symm (ψ.symm.symm p) (fderiv ℝ ψ.symm.symm p v) = v :=
    BallCurve.fderiv_symm_fderiv ψ
  refine ⟨h1.1, h1.2.1, h1.2.2.1, e1 ▸ h1.2.2.2.1, fun q hq h0 => ⟨?_, (h1.2.2.2.2 q hq h0).2⟩⟩
  have hw := (h1.2.2.2.2 q hq h0).1
  have e3 : ∀ p, ψ.symm (ψ.symm.symm p) = p := ψ.symm_apply_apply
  simpa only [wedge, ContinuousLinearMap.comp_apply, e2, e3] using hw

end Diffeomorph

/-- Along an end of a surface, where the surface has only points of the link `L`, the edge of a
half-plane parametrization runs along `L`: its derivative is a multiple of the velocity of `L`. -/
theorem exists_smul_of_edge {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {a : ℝ} {S : Set X4}
    {c : X4 → (X4 →L[ℝ] ℝ) × (X4 →L[ℝ] ℝ)} {U : Set (ℝ × ℝ)} {φ : ℝ × ℝ → X4}
    (h : IsHalfPlaneChart S c U φ) (hS : ∀ x, (x, a) ∈ S → x ∈ L.carrier) {q : ℝ × ℝ} (hq : q ∈ U)
    (h0 : q.2 = 0) {i : Fin n} {s : ℝ} (hφ : φ q = (L i s, a)) :
    ∃ l : ℝ, fderiv ℝ φ q (1, 0) = (l • deriv (L i) s, 0) := by
  have hd : DifferentiableAt ℝ φ q :=
    (h.2.1.contDiffAt (h.1.mem_nhds hq)).differentiableAt (by simp)
  have hhor := EdgeFrame.horizontal h.1 hq h0 hd fun r hr hr0 => (h.2.2.2.2 r hr hr0.ge).2.2 hr0
  have hl : HasDerivAt (fun u : ℝ => (u, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 (0 : ℝ))
  have hqe : (q.1, (0 : ℝ)) = q := Prod.ext rfl h0.symm
  have hφd : HasFDerivAt φ (fderiv ℝ φ q) (q.1, (0 : ℝ)) := hqe.symm ▸ hd.hasFDerivAt
  have hφl : HasDerivAt (fun u : ℝ => φ (u, 0)) (fderiv ℝ φ q (1, 0)) q.1 :=
    hφd.comp_hasDerivAt q.1 hl
  have hβ : HasDerivAt (fun u : ℝ => (φ (u, 0)).1) (fderiv ℝ φ q (1, 0)).1 q.1 :=
    (hasFDerivAt_fst.comp_hasDerivAt q.1 hφl).congr_deriv rfl
  have hβ2 : ContinuousAt (fun u : ℝ => (φ (u, 0)).2) q.1 := continuous_snd.continuousAt.comp
    hφl.continuousAt
  have hU' : ∀ᶠ u in 𝓝 q.1, (u, (0 : ℝ)) ∈ U :=
    hl.continuousAt.preimage_mem_nhds (h.1.mem_nhds (hqe.symm ▸ hq))
  have ha : a = 0 ∨ a = 1 := by simpa [hφ] using (h.2.2.2.2 q hq h0.ge).2.2 h0
  have hnear : ∀ᶠ u in 𝓝 q.1, |(φ (u, 0)).2 - a| < 1 := by
    refine (hβ2.sub continuousAt_const).abs.eventually_lt continuousAt_const ?_
    simp [hqe, hφ]
  have hmem : ∀ᶠ u in 𝓝 q.1, (φ (u, 0)).1 ∈ L.carrier := by
    filter_upwards [hU', hnear] with u hu hu'
    obtain ⟨W, -, hW⟩ := h.2.2.2.1 U subset_rfl h.1
    have h1 : φ (u, 0) ∈ S := (hW.subset ⟨(u, 0), ⟨hu, le_refl (0 : ℝ)⟩, rfl⟩).1
    have h2 : (φ (u, 0)).2 = a := by
      rcases (h.2.2.2.2 (u, 0) hu le_rfl).2.2 rfl with e | e <;> rcases ha with rfl | rfl <;>
        simp_all
    exact hS _ (h2 ▸ h1)
  have hloc : ∀ ε > 0, ∀ᶠ u in 𝓝[univ] q.1, ∃ r, |r - s| < ε ∧ (φ (u, 0)).1 = L i r := by
    intro ε hε
    rw [nhdsWithin_univ]
    obtain ⟨W, hW, hWe⟩ := L.exists_isOpen_image_cylinderMap i s (min_le_right ε Real.pi)
      (isOpen_Ioo.prod isOpen_univ) subset_rfl
    have hin : (L i s, (0 : ℝ)) ∈ W := (hWe.subset ⟨(s, 0), ⟨by
      have := lt_min hε Real.pi_pos
      constructor <;> linarith, mem_univ _⟩, rfl⟩).2
    have hc : ContinuousAt (fun u : ℝ => ((φ (u, 0)).1, (0 : ℝ))) q.1 :=
      hβ.continuousAt.prodMk continuousAt_const
    have hWn : ∀ᶠ u in 𝓝 q.1, ((φ (u, 0)).1, (0 : ℝ)) ∈ W :=
      hc.preimage_mem_nhds (hW.mem_nhds (by simpa [hqe, hφ] using hin))
    filter_upwards [hmem, hWn] with u hu huW
    obtain ⟨r, ⟨hr, -⟩, e⟩ := hWe.symm.subset
      (show ((φ (u, 0)).1, (0 : ℝ)) ∈ {p : X4 | p.1 ∈ L.carrier} ∩ W from ⟨hu, huW⟩)
    refine ⟨r.1, ?_, (congrArg Prod.fst e).symm⟩
    have := min_le_left ε Real.pi
    rw [abs_lt]
    constructor <;> linarith [hr.1, hr.2]
  obtain ⟨l, hl⟩ := TangleB.exists_eq_smul_of_hasDerivWithinAt
    ((L.contDiff i).contDiffAt.hasStrictDerivAt (by simp)) (L.deriv_ne_zero i s)
    hβ.hasDerivWithinAt uniqueDiffWithinAt_univ (by simp [hqe, hφ]) hloc
  exact ⟨l, Prod.ext hl hhor⟩

/-- Along an end the edge of a parametrization of the image surface runs along the image of the
link: its derivative is the same multiple of the image of the velocity as before the
diffeomorphism. -/
theorem exists_smul_of_edge_image {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {a : ℝ}
    (ψ : X4 ≃ₘ[ℝ] X4)
    (hψ : ∀ p, (ψ p).2 = 0 ∨ (ψ p).2 = 1 ↔ p.2 = 0 ∨ p.2 = 1)
    {S : Set X4} {c : X4 → (X4 →L[ℝ] ℝ) × (X4 →L[ℝ] ℝ)} {U : Set (ℝ × ℝ)} {φ : ℝ × ℝ → X4}
    (h : IsHalfPlaneChart (ψ '' S) (fun p => ((c (ψ.symm p)).1.comp (fderiv ℝ ψ.symm p),
      (c (ψ.symm p)).2.comp (fderiv ℝ ψ.symm p))) U φ)
    (hS : ∀ x, (x, a) ∈ S → x ∈ L.carrier) {q : ℝ × ℝ} (hq : q ∈ U) (h0 : q.2 = 0) {i : Fin n}
    {s : ℝ} (hφ : φ q = ψ (L i s, a)) :
    ∃ l : ℝ, fderiv ℝ (ψ.symm ∘ φ) q (1, 0) = (l • deriv (L i) s, 0) ∧
      fderiv ℝ φ q (1, 0) = l • fderiv ℝ ψ (L i s, a) (deriv (L i) s, 0) := by
  have h1 := isHalfPlaneChart_of_image ψ hψ h
  have hφ' : (ψ.symm ∘ φ) q = (L i s, a) := by
    rw [Function.comp_apply, hφ, ψ.symm_apply_apply]
  obtain ⟨l, hl⟩ := exists_smul_of_edge L h1 hS hq h0 hφ'
  refine ⟨l, hl, ?_⟩
  have hd := fderiv_comp q (ψ.contMDiff.contDiff.differentiable (by simp) ((ψ.symm ∘ φ) q))
    ((h1.2.1.contDiffAt (h1.1.mem_nhds hq)).differentiableAt (by simp))
  rw [← Function.comp_assoc, show (ψ ∘ ψ.symm : X4 → X4) = id from funext ψ.apply_symm_apply,
    Function.id_comp, hφ'] at hd
  rw [hd, ContinuousLinearMap.comp_apply, hl, ← map_smul, Prod.smul_mk, smul_zero]

/-- At an end the direction of the boundary of the image surface has the same sign with respect to
the image link as the direction of the boundary of the surface has with respect to the link. -/
theorem exists_edge_of_edge_image {n n' : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n') {a : ℝ}
    (ψ : X4 ≃ₘ[ℝ] X4)
    (hψ : ∀ p, (ψ p).2 = 0 ∨ (ψ p).2 = 1 ↔ p.2 = 0 ∨ p.2 = 1)
    (hL : ψ '' (L.carrier ×ˢ {a}) = L'.carrier ×ˢ {a})
    (hd : ∀ i s j t, ψ (L i s, a) = (L' j t, a) →
      0 < inner ℝ (fderiv ℝ ψ (L i s, a) (deriv (L i) s, 0)).1 (deriv (L' j) t))
    {S : Set X4} {c : X4 → (X4 →L[ℝ] ℝ) × (X4 →L[ℝ] ℝ)} {U : Set (ℝ × ℝ)} {φ : ℝ × ℝ → X4}
    (h : IsHalfPlaneChart (ψ '' S) (fun p => ((c (ψ.symm p)).1.comp (fderiv ℝ ψ.symm p),
      (c (ψ.symm p)).2.comp (fderiv ℝ ψ.symm p))) U φ)
    (hS : ∀ x, (x, a) ∈ S → x ∈ L.carrier) {q : ℝ × ℝ} (hq : q ∈ U) (h0 : q.2 = 0) {i : Fin n'}
    {s : ℝ} (hφ : φ q = (L' i s, a)) :
    ∃ j t, (ψ.symm ∘ φ) q = (L j t, a) ∧ ∃ r : ℝ, 0 < r ∧
      inner ℝ (fderiv ℝ φ q (1, 0)).1 (deriv (L' i) s) =
        r * inner ℝ (fderiv ℝ (ψ.symm ∘ φ) q (1, 0)).1 (deriv (L j) t) := by
  obtain ⟨⟨x, b⟩, ⟨hx, hb⟩, hxe⟩ := hL.symm.subset
    (show (L' i s, a) ∈ L'.carrier ×ˢ {a} from ⟨mem_iUnion.2 ⟨i, s, rfl⟩, rfl⟩)
  obtain rfl : b = a := hb
  obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨l, hl1, hl2⟩ := exists_smul_of_edge_image L ψ hψ h hS hq h0 (hφ.trans hxe.symm)
  have hv : 0 < inner ℝ (deriv (L j) t) (deriv (L j) t) :=
    real_inner_self_pos.2 (L.deriv_ne_zero j t)
  refine ⟨j, t, by rw [Function.comp_apply, hφ, ← hxe, ψ.symm_apply_apply], _,
    div_pos (hd j t i s hxe) hv, ?_⟩
  rw [hl1, hl2, Prod.smul_fst, real_inner_smul_left, real_inner_smul_left]
  field_simp

/-- If a surface meets the two levels `a` and `b` in the sets `C` and `D`, then its image under a
bijection that preserves the union of the two levels and maps `C` and `D` to the sets `C'` and `D'`
of the same levels meets the level `a` in `C'`. -/
theorem mem_image_level_iff {E : Type*} {ψ : E × ℝ → E × ℝ} {S : Set (E × ℝ)} {a b : ℝ}
    (hab : a ≠ b)
    (hψ : ∀ p, (ψ p).2 = a ∨ (ψ p).2 = b ↔ p.2 = a ∨ p.2 = b) {C D C' D' : Set E}
    (hC : ∀ x, (x, a) ∈ S ↔ x ∈ C) (hD : ∀ x, (x, b) ∈ S ↔ x ∈ D)
    (hC' : ψ '' (C ×ˢ {a}) = C' ×ˢ {a}) (hD' : ψ '' (D ×ˢ {b}) = D' ×ˢ {b}) (x : E) :
    (x, a) ∈ ψ '' S ↔ x ∈ C' := by
  constructor
  · rintro ⟨⟨y, t⟩, hy, he⟩
    rcases (hψ (y, t)).1 (Or.inl (by rw [he])) with ht | ht
    · obtain rfl : t = a := ht
      exact (hC'.subset ⟨(y, t), ⟨(hC y).1 hy, rfl⟩, he⟩).1
    · obtain rfl : t = b := ht
      exact absurd (hD'.subset ⟨(y, t), ⟨(hD y).1 hy, rfl⟩, he⟩).2 hab
  · intro hx
    obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, he⟩ := hC'.symm.subset (show (x, a) ∈ C' ×ˢ {a} from ⟨hx, rfl⟩)
    obtain rfl : t = a := ht
    exact ⟨_, (hC y).2 hy, he⟩

end Published3.SurfaceImage
