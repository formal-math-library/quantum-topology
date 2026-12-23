/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.HalfSolvable.BandLinking
import Canon.Lemmas.Knot.HalfSolvable.Slice.Band
import Canon.Lemmas.Knot.HalfSolvable.Slice.SeamRim
import Canon.Lemmas.Knot.SeifertUnimodular
import Canon.Lemmas.Knot.Signature.Curves
import Canon.Lemmas.Knot.SurfaceAtlas
import Canon.Lemmas.Knot.TubeOpenEmbedding
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.StandardCut
import Canon.Lemmas.TopManifold.Boundary

/-!
# The band about a Seifert surface

A Seifert surface of a knot is the cut standard surface of its genus.  A band about it in the
exterior of a zero framed tube pushes a basis of curves of the surface off each other, with the
entries of a Seifert matrix as linking numbers.

## Main results

* `FurtherTheory.Rho.exists_cutHomeomorph`: the surface in standard form.
* `FurtherTheory.Rho.exists_seifertBand`: the band.
-/

open Set Function Metric Topology
open Knot Surface
open Knot.SliceBoundary (arcPoint)
open scoped Manifold ContDiff Matrix

noncomputable section

namespace FurtherTheory.Rho

variable {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **A Seifert surface is the cut standard surface**, and the knot its level circle. -/
theorem exists_cutHomeomorph (hor : IsSeifertMatrix.IsOrientedSurface k F ν) {g : ℕ}
    (hg : IsOfType F g 1 0) :
    ∃ e : StandardCut.carrier g ≃ₜ F, ∀ x : StandardCut.carrier g,
      (e x : EuclideanSpace ℝ (Fin 3)) ∈ k.carrier ↔
        (x : EuclideanSpace ℝ (Fin 3)) 0 = StandardCut.level g := by
  obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType (StandardCut.isOfType_carrier g) hg
  obtain ⟨cs, -, -, -, hbd⟩ := exists_chartedSpace_of_isSurfaceAt hor.2.1 hor.2.2.1
  refine ⟨e, fun x => ?_⟩
  rw [← HalfSolvable.mem_boundary_cutCarrier, ← TopManifold.preimage_boundary e]
  let _ := cs
  rw [TopManifold.boundary_eq_modelBoundary, hbd]
  rfl

/-- The boundary circle of the cut surface in the parameter of the knot. -/
theorem exists_rimParameter (hkF : k.carrier ⊆ F) {g : ℕ} (e : StandardCut.carrier g ≃ₜ F)
    (he : ∀ x : StandardCut.carrier g, (e x : EuclideanSpace ℝ (Fin 3)) ∈ k.carrier ↔
      (x : EuclideanSpace ℝ (Fin 3)) 0 = StandardCut.level g) :
    ∃ r : TopManifold.boundary 2 (StandardCut.carrier g) ≃ₜ Circle,
      ∀ z, (e z.1 : EuclideanSpace ℝ (Fin 3)) = k 0 (Complex.arg (r z : ℂ)) := by
  obtain ⟨T⟩ := Tube.nonempty k
  have hk : Continuous fun z : Circle => k 0 (Complex.arg (z : ℂ)) := by
    simpa only [Function.comp_def, id_eq, T.core] using T.isOpenEmbedding_apply_arg.continuous.comp
      (continuous_id.prodMk (continuous_const (y := (0 : ℂ))))
  have hmem : ∀ t, k 0 t ∈ k.carrier := fun t => mem_iUnion.2 ⟨0, mem_range_self t⟩
  let f : Circle → TopManifold.boundary 2 (StandardCut.carrier g) := fun z =>
    ⟨e.symm ⟨_, hkF (hmem (Complex.arg (z : ℂ)))⟩, HalfSolvable.mem_boundary_cutCarrier.2
      ((he _).1 (by rw [e.apply_symm_apply]; exact hmem _))⟩
  have hf : Continuous f := (e.symm.continuous.comp (hk.subtype_mk _)).subtype_mk _
  have hfe : ∀ z, (e (f z).1 : EuclideanSpace ℝ (Fin 3)) = k 0 (Complex.arg (z : ℂ)) := fun z =>
    congrArg Subtype.val (e.apply_symm_apply _)
  have hbij : Function.Bijective f := by
    refine ⟨fun z w h => ?_, fun x => ?_⟩
    · obtain ⟨-, j, hj⟩ := k.injective
        (show k 0 (Complex.arg (z : ℂ)) = k 0 (Complex.arg (w : ℂ)) by
        rw [← hfe, ← hfe, h])
      rw [← Circle.exp_arg z, ← Circle.exp_arg w]
      exact Circle.exp_eq_exp.2 ⟨j, by linarith⟩
    · obtain ⟨i, t, ht⟩ := mem_iUnion.1 ((he x.1).2 (HalfSolvable.mem_boundary_cutCarrier.1 x.2))
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
      refine ⟨Circle.exp t, Subtype.ext (e.injective (Subtype.ext ?_))⟩
      rw [hfe, ← ht, hj]
      exact (k.periodic 0).int_mul j t
  let r := hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)
  exact ⟨r.symm, fun z => by rw [← hfe, show f (r.symm z) = z from r.apply_symm_apply z]⟩

/-- **The band about a Seifert surface.**  In the coordinates of the cut surface it ends on a zero
framed tube in the arc; it pushes a basis of curves `α i` of the surface to curves with the entries
of a Seifert matrix `S` as linking numbers, which is congruent to any given one. -/
theorem exists_seifertBand (hor : IsSeifertMatrix.IsOrientedSurface k F ν) {r : ℕ}
    {S₀ : Matrix (Fin r) (Fin r) ℤ} (hS₀ : IsSeifertMatrix.OnSurface F ν S₀) :
    ∃ (g : ℕ) (T : Tube k.toSphere) (β : C(StandardCut.carrier g × ℝ, T.exterior))
      (ρ : TopManifold.boundary 2 (StandardCut.carrier g) ≃ₜ Circle)
      (α : Fin r → C(Circle, StandardCut.carrier g))
      (γ : Fin r → ℝ → C(Circle, EuclideanSpace ℝ (Fin 3))) (S P : Matrix (Fin r) (Fin r) ℤ),
      r = 2 * g ∧ T.IsZeroFramed ∧ IsOpenEmbedding β ∧
      (∀ z s, β (z.1, s) = T.framingTorus (ρ z, arcPoint s)) ∧
      (∀ q, β q ∈ range T.framingTorus → q.1 ∈ TopManifold.boundary 2 (StandardCut.carrier g)) ∧
      (∀ i w, (α i w : EuclideanSpace ℝ (Fin 3)) 0 < StandardCut.level g) ∧
      (∀ i s w, stereoInv (γ i s w) = (β (α i w, s)).1) ∧
      (∀ i s, ContDiff ℝ 1 fun t => γ i s (Circle.exp t)) ∧
      (∀ i j s s', s < s' → curveLinkingNumber (fun t => γ i s (Circle.exp t))
        (fun t => γ j s' (Circle.exp t)) = S i j) ∧
      (∀ i j s s', s' < s → curveLinkingNumber (fun t => γ i s (Circle.exp t))
        (fun t => γ j s' (Circle.exp t)) = S j i) ∧
      (S - Sᵀ).det = 1 ∧ IsUnit P.det ∧ S = Pᵀ * S₀ * P := by
  obtain ⟨x₀, a, gen, bas, S, hsm, haK, hrep, hbas, hS, ⟨P, hP, hSP⟩, -⟩ :=
    IsSeifertMatrix.exists_curves_off_knot hor hS₀
  obtain ⟨⟨g, hg⟩, hint, hedge, hν, hunit, ho⟩ := id hor
  have := hg.compactSpace
  obtain ⟨rfl, hdet⟩ := det_seifertMatrix_sub_transpose k.isClosed_carrier
    (isCompact_iff_compactSpace.2 hg.compactSpace) hint hedge hν hunit
    (fun γ w h1 h2 => (ho γ w h1 h2).1) hg
    (fun p => ⟨fun hpl hp => (hedge p hp).not_isPlanarAt hp hpl,
      fun hp => (hint p ⟨p.2, hp⟩).isPlanarAt⟩) a hsm bas (fun i => ⟨gen i, hrep i, hbas i⟩) S hS
  obtain ⟨e, he⟩ := exists_cutHomeomorph hor hg
  have hkF : ∀ t, k 0 t ∈ F := hor.apply_mem 0
  obtain ⟨ρ, hρ⟩ := exists_rimParameter (fun p hp => IsSurfaceWithEdgeAt.mem (hedge p hp) hp) e he
  -- the band, pushing the curves
  set Q : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ i, range fun w => (a i w : EuclideanSpace ℝ (Fin 3))
  have hQ : IsCompact Q := isCompact_iUnion fun i => isCompact_range (by fun_prop)
  have hQk : Disjoint Q k.carrier := disjoint_left.2 fun x hx => by
    obtain ⟨i, w, rfl⟩ := mem_iUnion.1 hx
    exact haK i w
  obtain ⟨T, δ, β, hT, hδ, -, hβ, -, hpole, hrim, htor, hQβ⟩ :=
    hor.exists_band_toSphere hQ hQk one_pos
  -- the band in space
  let st : EuclideanSpace ℝ (Fin 3) ≃ₜ range (stereoInv : EuclideanSpace ℝ (Fin 3) → sphere
      (0 : EuclideanSpace ℝ (Fin 4)) 1) := isEmbedding_stereoInv.toHomeomorph
  let f : C(F × ℝ, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun q => st.symm ⟨(β q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), hpole q⟩,
      st.symm.continuous.comp ((continuous_subtype_val.comp β.continuous).subtype_mk _)⟩
  have hf : ∀ q, stereoInv (f q) = (β q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun q =>
    congrArg Subtype.val (st.apply_symm_apply ⟨(β q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      hpole q⟩)
  let D : HalfSolvable.CurveBand k F ν a :=
    { tube := T
      band := f
      shift := fun h => δ * (h / (1 + |h|))
      injective := fun q q' h => hβ.injective (Subtype.ext (by rw [← hf, ← hf, h]))
      knot_mem := hkF
      rim := fun x t hx => stereoInv_injective (by
        rw [hf, hrim x t 0 hx, Real.arctan_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
        rfl)
      notMem_openTube := fun q hq => by
        obtain ⟨l, z, hz, he⟩ := mem_iUnion.1 hq
        have h1 : stereoInv (f q) ∈ T.toSphere.openTube :=
          mem_iUnion.2 ⟨l, z, hz, congrArg stereoInv he⟩
        rw [hf] at h1
        exact (β q).2 h1
      torus := fun q hq => htor q.1 q.2 (by
        obtain ⟨z, hz, he⟩ := hq
        rw [← hf]
        exact ⟨z, hz, congrArg stereoInv he⟩)
      curves_notMem := haK
      continuous_shift := continuous_const.mul (continuous_id.div (by fun_prop) fun h => by
        positivity)
      shift_zero := by simp
      shift_pos := fun h hh => by positivity
      contDiff_curves := hsm
      contDiff_normal := hν
      band_curve := fun i w h =>
        stereoInv_injective ((hf _).trans (hQβ _ h (mem_iUnion.2 ⟨i, w, rfl⟩))) }
  have heo : IsOpenEmbedding fun q : StandardCut.carrier g × ℝ => (e q.1, q.2) :=
    (e.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
  refine ⟨g, T.toSphere, β.comp ⟨_, heo.continuous⟩, ρ,
    fun i => ⟨fun w => e.symm (a i w), e.symm.continuous.comp (a i).continuous⟩, D.pushed, S, P,
    rfl, hT, hβ.comp heo, fun z s => Subtype.ext ?_, fun q hq => ?_, fun i w => ?_,
    fun i s w => ?_, D.contDiff_curve, fun i j s s' => D.linking_of_lt hS i j,
    fun i j s s' => D.linking_of_gt hS i j, hdet, hP, hSP⟩
  · have h2 := T.toSphere.framingTorus_exp (Complex.arg (ρ z : ℂ)) (arcPoint s)
    rw [Circle.exp_arg] at h2
    rw [h2]
    exact (hrim (e z.1) _ s (hρ z)).trans (by rw [arcPoint, Circle.coe_exp])
  · exact HalfSolvable.mem_boundary_cutCarrier.2
      ((he _).1 (htor (e q.1) q.2 (by rwa [Tube.range_framingTorus] at hq)))
  · refine lt_of_le_of_ne (e.symm (a i w)).2.2 fun h => haK i w ?_
    have := (he (e.symm (a i w))).2 h
    rwa [e.apply_symm_apply] at this
  · refine (hf _).trans ?_
    show (β (a i w, s)).1 = (β (e (e.symm (a i w)), s)).1
    rw [e.apply_symm_apply]

end FurtherTheory.Rho
