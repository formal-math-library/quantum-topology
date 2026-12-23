/-
A link cobordism of knots of Euclidean 3-space as a knot cobordism in the 3-sphere.
-/
import Canon.Knot.Sphere
import Canon.Knot.SphereCobordism
import Canon.Knot.Stereographic
import Canon.Lemmas.Knot.Cobordism.GenusOne
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Lemmas.Knot.Stereographic

/-!
# Link cobordisms in the sphere

The inverse stereographic projection carries a link cobordism of knots of `ℝ³` to a knot
cobordism in the sphere with a homeomorphic surface.  As the pair (velocity, upward vector) is
positive for the former and the pair (upward vector, velocity) for the latter, the two forms of
the orientation are exchanged.

## Main results

* `Knot.LinkCobordism.exists_sphereCobordism`: the knot cobordism of a link cobordism.
* `Knot.SphereCobordism.exists_hasGenus_one`: a cobordism of genus one from the unknot to itself.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace Knot

/-- A link cobordism of knots of `ℝ³` gives a knot cobordism in the sphere, on the image of its
carrier, with a homeomorphic surface. -/
theorem LinkCobordism.exists_sphereCobordism
    {L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (S : LinkCobordism L₀ L₁) :
    ∃ S' : SphereCobordism L₀.toSphere L₁.toSphere, S'.carrier =
        (fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
          ((stereoInv p.1 : EuclideanSpace ℝ (Fin 4)), p.2)) '' S.carrier ∧
      Nonempty (S.surface ≃ₜ S'.surface) := by
  set ι : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) := fun x => stereoInv x with hι
  set Ψ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 4) × ℝ :=
    fun p => (ι p.1, p.2) with hΨ
  set P : EuclideanSpace ℝ (Fin 4) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ :=
    fun p => (stereoProj p.1, p.2) with hP
  have hPΨ : ∀ p, P (Ψ p) = p := fun p => Prod.ext (stereoProj_stereoInv p.1) rfl
  have hΨi : Function.Injective Ψ := Function.LeftInverse.injective hPΨ
  have hΨs : ContDiff ℝ ∞ Ψ := (contDiff_coe_stereoInv.comp contDiff_fst).prodMk contDiff_snd
  have hPd : ∀ p : EuclideanSpace ℝ (Fin 3) × ℝ, DifferentiableAt ℝ P (Ψ p) := fun p =>
    ((DifferentiableAt.comp (g := stereoProj) (f := Prod.fst) (Ψ p)
      (differentiableAt_stereoProj (stereoInv_apply_three_ne_one p.1))
      differentiableAt_fst)).prodMk differentiableAt_snd
  have hchain : ∀ p v, fderiv ℝ P (Ψ p) (fderiv ℝ Ψ p v) = v := by
    intro p v
    have h1 := (hPd p).hasFDerivAt.comp p (hΨs.differentiable (by simp) p).hasFDerivAt
    have h2 : HasFDerivAt (P ∘ Ψ) (ContinuousLinearMap.id ℝ _) p := by
      rw [show P ∘ Ψ = id from funext hPΨ]
      exact hasFDerivAt_id p
    exact DFunLike.congr_fun (h1.unique h2) v
  -- the forms pulled back by the projection, in the opposite order
  let c : EuclideanSpace ℝ (Fin 4) × ℝ →
      ((EuclideanSpace ℝ (Fin 4) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 4) × ℝ) →L[ℝ] ℝ) :=
    fun y => ((S.coframe (P y)).2.comp (fderiv ℝ P y), (S.coframe (P y)).1.comp (fderiv ℝ P y))
  have hc : ∀ p u w, wedge (c (Ψ p)) (fderiv ℝ Ψ p u) (fderiv ℝ Ψ p w) =
      wedge (S.coframe p) w u := by
    intro p u w
    simp only [c, wedge, ContinuousLinearMap.comp_apply, hchain, hPΨ]
    ring
  have hend : ∀ (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ),
      (∀ x, (x, t) ∈ S.carrier ↔ x ∈ L.carrier) →
      (∀ i s, S.coframe (L i s, t) = collarCoframe (deriv (L i) s)) →
      (∀ y, (y, t) ∈ Ψ '' S.carrier ↔ y ∈ Subtype.val '' L.toSphere.carrier) ∧
        ∀ s, 0 < wedge (c ((L.toSphere 0 s : EuclideanSpace ℝ (Fin 4)), t)) (0, 1)
          (deriv (fun r => (L.toSphere 0 r : EuclideanSpace ℝ (Fin 4))) s, 0) := by
    intro L t hcar hco
    refine ⟨fun y => ?_, fun s => ?_⟩
    · constructor
      · rintro ⟨⟨x, t'⟩, hx, he⟩
        obtain ⟨rfl, rfl⟩ : ι x = y ∧ t' = t := Prod.mk.inj he
        obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((hcar x).1 hx)
        exact ⟨L.toSphere i s, mem_iUnion.2 ⟨i, s, rfl⟩, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hz
        exact ⟨(L i s, t), (hcar _).2 (mem_iUnion.2 ⟨i, s, rfl⟩), rfl⟩
    · have h1 := (contDiff_coe_stereoInv.differentiable (by simp) (L 0 s)).hasFDerivAt
        |>.comp_hasDerivAt
        s ((L.contDiff 0).differentiable (by simp) s).hasDerivAt
      rw [show deriv (fun r => (L.toSphere 0 r : EuclideanSpace ℝ (Fin 4))) s = _ from h1.deriv]
      have hΨd : ∀ v τ, fderiv ℝ Ψ (L 0 s, t) (v, τ) = (fderiv ℝ ι (L 0 s) v, τ) := by
        intro v τ
        have h3 : HasFDerivAt ι (fderiv ℝ ι (L 0 s)) (L 0 s) :=
          (contDiff_coe_stereoInv.differentiable (by simp) (L 0 s)).hasFDerivAt
        have h2 : HasFDerivAt Ψ (((fderiv ℝ ι (L 0 s)).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).prod
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) (L 0 s, t) :=
          (h3.comp ((L 0 s, t) : EuclideanSpace ℝ (Fin 3) × ℝ) (f := Prod.fst)
            hasFDerivAt_fst).prodMk hasFDerivAt_snd
        rw [show fderiv ℝ Ψ (L 0 s, t) = _ from h2.fderiv]
        rfl
      show 0 < wedge (c (Ψ (L 0 s, t))) (0, 1) (fderiv ℝ ι (L 0 s) (deriv (L 0) s), 0)
      have e := hc (L 0 s, t) (0, 1) (deriv (L 0) s, 0)
      rw [hΨd, hΨd, map_zero] at e
      rw [e, hco 0 s]
      exact wedge_collarCoframe_pos (L.deriv_ne_zero 0 s)
  obtain ⟨ε₀, hε₀, hb⟩ := S.bottom'
  obtain ⟨ε₁, hε₁, ht⟩ := S.top'
  refine ⟨{
    carrier := Ψ '' S.carrier
    coframe := c
    norm_eq_one' := ?_
    exists_chart' := ?_
    isCompact' := ?_
    bottom' := ⟨ε₀, hε₀, fun t ht' => hend L₀ t (hb t ht').1 (hb t ht').2⟩
    top' := ⟨ε₁, hε₁, fun t ht' => hend L₁ t (ht t ht').1 (ht t ht').2⟩ }, rfl, ⟨?_⟩⟩
  · rintro _ ⟨p, -, rfl⟩
    exact mem_sphere_zero_iff_norm.1 (stereoInv p.1).2
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨V, φ, hφ, q, hq, rfl⟩ := S.exists_chart' p hp
    refine ⟨Prod.swap ⁻¹' V, (Ψ ∘ φ) ∘ Prod.swap,
      isPositiveChart_comp_swap hφ.isOpen (hΨs.comp_contDiffOn hφ.contDiffOn)
        (hΨi.comp_injOn hφ.injOn) (fun V' hV' hV'o => ?_) (fun r hr => ?_),
      q.swap, by simpa using hq, by simp⟩
    · obtain ⟨U, hU, hUeq⟩ := hφ.exists_isOpen_image hV' hV'o
      have hO : IsOpen {y : EuclideanSpace ℝ (Fin 4) × ℝ | y.1 3 ≠ 1} :=
        isOpen_ne.preimage ((PiLp.continuous_apply 2 _ (3 : Fin 4)).comp continuous_fst)
      have hPc : ContinuousOn P {y : EuclideanSpace ℝ (Fin 4) × ℝ | y.1 3 ≠ 1} := fun y hy =>
        ((DifferentiableAt.comp (g := stereoProj) (f := Prod.fst) y
          (differentiableAt_stereoProj hy) differentiableAt_fst).prodMk
          differentiableAt_snd).continuousAt.continuousWithinAt
      refine ⟨_, hPc.isOpen_inter_preimage hO hU, ?_⟩
      rw [image_comp, hUeq]
      ext y
      constructor
      · rintro ⟨x, ⟨hxS, hxU⟩, rfl⟩
        refine ⟨⟨x, hxS, rfl⟩, stereoInv_apply_three_ne_one x.1, ?_⟩
        show P (Ψ x) ∈ U
        rw [hPΨ]
        exact hxU
      · rintro ⟨⟨x, hxS, rfl⟩, -, hxU⟩
        have hxU' : P (Ψ x) ∈ U := hxU
        rw [hPΨ] at hxU'
        exact ⟨x, ⟨hxS, hxU'⟩, rfl⟩
    · rw [fderiv_comp r (hΨs.differentiable (by simp) _) (hφ.differentiableAt hr)]
      simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
      rw [hc]
      exact hφ.wedge_pos hr
  · have he : Ψ '' S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} =
        Ψ '' (S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, hy⟩
    rw [he]
    exact S.isCompact'.image hΨs.continuous
  · refine
      { toFun := fun p => ⟨Ψ p.1, ⟨p.1, p.2.1, rfl⟩, p.2.2⟩
        invFun := fun y => ⟨P y.1, ?_⟩
        left_inv := fun p => Subtype.ext (hPΨ p.1)
        right_inv := fun y => ?_
        continuous_toFun := (hΨs.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := ?_ }
    · obtain ⟨⟨x, hx, he⟩, hy⟩ := y.2
      rw [← he] at hy ⊢
      rw [hPΨ]
      exact ⟨hx, hy⟩
    · obtain ⟨⟨x, hx, he⟩, hy⟩ := y.2
      refine Subtype.ext ?_
      show Ψ (P y.1) = y.1
      rw [← he, hPΨ]
    · refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun y => ?_) _
      obtain ⟨⟨x, -, he⟩, -⟩ := y.2
      refine ContinuousAt.comp (g := P) ?_ continuousAt_subtype_val
      rw [← he]
      exact (hPd x).continuousAt

/-- **A cobordism of positive genus.**  The round unknot of the sphere has a cobordism of genus
one to itself. -/
theorem SphereCobordism.exists_hasGenus_one :
    ∃ S : SphereCobordism unknot.toSphere unknot.toSphere, S.HasGenus 1 := by
  obtain ⟨S, hS⟩ := LinkCobordism.exists_genus_one
  obtain ⟨S', -, ⟨e⟩⟩ := S.exists_sphereCobordism
  exact ⟨S', hS.of_homeomorph e⟩

end Knot
