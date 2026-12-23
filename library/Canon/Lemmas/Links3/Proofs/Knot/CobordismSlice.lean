import Canon.Bridge.Proofs.Knot.Cobordism
import Canon.Other.Proofs.Knot.Cobordism.Elementary
import Canon.Published3.LinkCobordism.Slice

/-!
# Slices of link cobordisms and the pieces of a movie that are isotopies

An official cobordism `S`, cut to the slab `ℝ³ × [0, 1]`, is a surface `S.toSlab` of the kind that
`Canon.LinkCobordism` describes. At each time between `0` and `1` the two notions of a slice agree,
and so do the two notions of a family of slices that is an isotopy.

## Main results

* `Published3.Links.isSliceAt_iff`
* `Published3.Links.nonempty_sweep_iff`
-/

noncomputable section

open scoped Manifold ContDiff
open Set Knot

namespace Published3.Links

variable {n₀ n₁ n m : ℕ}
  {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- The linear map of the plane that sends the two unit vectors to `u` and `v`. -/
def planeMap (u v : ℝ × ℝ) (h : u.1 * v.2 - u.2 * v.1 ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun r => (r.1 * u.1 + r.2 * v.1, r.1 * u.2 + r.2 * v.2)
      map_add' := fun r r' => by ext <;> simp <;> ring
      map_smul' := fun c r => by ext <;> simp <;> ring
      invFun := fun r => ((r.1 * v.2 - r.2 * v.1) / (u.1 * v.2 - u.2 * v.1),
        (u.1 * r.2 - u.2 * r.1) / (u.1 * v.2 - u.2 * v.1))
      left_inv := fun r => Prod.ext ((div_eq_iff h).2 (by ring)) ((div_eq_iff h).2 (by ring))
      right_inv := fun r => by
        ext <;> dsimp only <;> rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div] <;>
          exact (div_eq_iff h).2 (by ring) }

/-- The linear map of the plane on the first unit vector. -/
theorem planeMap_one_zero (u v : ℝ × ℝ) (h : u.1 * v.2 - u.2 * v.1 ≠ 0) :
    planeMap u v h (1, 0) = u :=
  Prod.ext (by simp [planeMap]) (by simp [planeMap])

/-- The linear map of the plane on the second unit vector. -/
theorem planeMap_zero_one (u v : ℝ × ℝ) (h : u.1 * v.2 - u.2 * v.1 ≠ 0) :
    planeMap u v h (0, 1) = v :=
  Prod.ext (by simp [planeMap]) (by simp [planeMap])

/-- The derivative after a linear change of the parameters. -/
theorem fderiv_comp_planeMap {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {u v : ℝ × ℝ}
    (h : u.1 * v.2 - u.2 * v.1 ≠ 0) {q : ℝ × ℝ} (hφ : DifferentiableAt ℝ φ (planeMap u v h q))
    (w : ℝ × ℝ) : fderiv ℝ (φ ∘ planeMap u v h) q w =
      fderiv ℝ φ (planeMap u v h q) (planeMap u v h w) := by
  rw [fderiv_comp q hφ (planeMap u v h).differentiableAt, (planeMap u v h).fderiv]
  rfl

/-- A positive parametrization stays one after a linear change of its parameters with positive
determinant. -/
theorem isPositiveChart_comp_planeMap {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {c : EuclideanSpace ℝ (Fin 3) × ℝ → ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) ×
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)} {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (hφ : IsPositiveChart S c V φ) {u v : ℝ × ℝ}
    (h : 0 < u.1 * v.2 - u.2 * v.1) :
    IsPositiveChart S c (planeMap u v h.ne' ⁻¹' V) (φ ∘ planeMap u v h.ne') := by
  set A := planeMap u v h.ne' with hA
  refine ⟨hφ.isOpen.preimage A.continuous, hφ.contDiffOn.comp A.contDiff.contDiffOn fun q hq => hq,
    hφ.injOn.comp A.injective.injOn fun q hq => hq, fun V' hV' hV'o => ?_, fun q hq => ?_⟩
  · rw [image_comp]
    exact hφ.exists_isOpen_image (image_subset_iff.2 hV') (A.toHomeomorph.isOpenMap V' hV'o)
  · rw [fderiv_comp_planeMap h.ne' (hφ.differentiableAt hq),
      fderiv_comp_planeMap h.ne' (hφ.differentiableAt hq), planeMap_one_zero, planeMap_zero_one,
      Knot.LinkCobordism.wedge_fderiv]
    exact mul_pos h (hφ.wedge_pos hq)

/-- **Slices.** At a time between `0` and `1` the slice of an official cobordism is a given oriented
link exactly when that of the surface in the slab is. -/
theorem isSliceAt_iff (S : Knot.LinkCobordism L₀ L₁) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (M : Canon.Link) (e : Fin n ≃ Fin M.numComponents) :
    LinkCobordism.IsSliceAt S t (Link.ofPeriodOne M e) ↔ S.toSlab.IsSliceAt t M := by
  have hset : {x | (x, t) ∈ S.toSlab.carrier} = {x | (x, t) ∈ S.carrier} :=
    Set.ext fun x => and_iff_left ht
  have hcar : (Link.ofPeriodOne M e).carrier = M.image := by
    have hp : Function.Surjective fun t : ℝ => (2 * Real.pi)⁻¹ * t := fun y =>
      ⟨2 * Real.pi * y, inv_mul_cancel_left₀ (by positivity) y⟩
    exact (iUnion_congr fun i => hp.range_comp (M.curve (e i))).trans
      (e.surjective.iUnion_comp fun i => range (M.curve i))
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hderiv : ∀ i s, deriv (Link.ofPeriodOne M e i) s =
      (2 * Real.pi)⁻¹ • deriv (M.curve (e i)) ((2 * Real.pi)⁻¹ * s) := fun i s =>
    Link.deriv_curve_comp_const_mul (M.curve (e i)) _ s
  refine and_congr ?_ ⟨fun h i s => ?_, fun h i s => ?_⟩
  · rw [hset, hcar.symm, Set.ext_iff]
    rfl
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨V, φ, hφ, q, hq, hqp, hx, hy⟩ := h i (2 * Real.pi * s)
    rw [hderiv, inv_mul_cancel_left₀ hπ] at hx
    rw [Link.ofPeriodOne_apply, inv_mul_cancel_left₀ hπ] at hqp
    have hp : φ q ∈ S.surface := ⟨hφ.mapsTo hq, by rw [hqp]; exact ht⟩
    refine ⟨_, hy, ?_⟩
    rw [← hqp]
    refine (S.isPositiveFrame_toSlab_iff hφ hq hp).2 ⟨(0, 1), (2 * Real.pi, 0), rfl, ?_, ?_⟩
    · rw [show ((2 * Real.pi, 0) : ℝ × ℝ) = (2 * Real.pi) • (1, 0) by simp, map_smul, hx]
      rw [Prod.smul_mk, smul_inv_smul₀ hπ, smul_zero]
    · simp [Real.pi_pos]
  · obtain ⟨w, hw, hfr⟩ := h (e i) ((2 * Real.pi)⁻¹ * s)
    obtain ⟨V, φ, hφ, q, hq, hqp⟩ := S.exists_chart' _ hfr.1.1
    have hp : φ q ∈ S.surface := hqp ▸ hfr.1
    rw [← hqp] at hfr
    obtain ⟨z, y, rfl, hy, hzy⟩ := (S.isPositiveFrame_toSlab_iff hφ hq hp).1 hfr
    have hdet : 0 < ((2 * Real.pi)⁻¹ • y).1 * z.2 - ((2 * Real.pi)⁻¹ • y).2 * z.1 := by
      have : 0 < (2 * Real.pi)⁻¹ * (y.1 * z.2 - y.2 * z.1) :=
        mul_pos (by positivity) (by linarith)
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linarith
    set A := planeMap _ z hdet.ne' with hA
    have hAq : A (A.symm q) = q := A.apply_symm_apply q
    have hd : DifferentiableAt ℝ φ (A (A.symm q)) := hAq.symm ▸ hφ.differentiableAt hq
    refine ⟨_, _, isPositiveChart_comp_planeMap hφ hdet, A.symm q, ?_, ?_, ?_, ?_⟩
    · change A (A.symm q) ∈ V
      rwa [hAq]
    · change φ (A (A.symm q)) = _
      rw [hAq, hqp]
      rfl
    · rw [fderiv_comp_planeMap hdet.ne' hd, hAq, planeMap_one_zero, map_smul, ← hy, hderiv]
      simp
    · rwa [fderiv_comp_planeMap hdet.ne' hd, hAq, planeMap_zero_one]

/-- A link is the slice of an official cobordism at a time exactly when, with parameters of period
`1`, it is that of the surface in the slab. -/
theorem isSliceAt_toPeriodOne_iff {S : Knot.LinkCobordism L₀ L₁} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} :
    S.toSlab.IsSliceAt t L.toPeriodOne ↔ LinkCobordism.IsSliceAt S t L := by
  rw [← isSliceAt_iff S ht _ (Equiv.refl _), L.ofPeriodOne_toPeriodOne]
  rfl

/-- **Isotopies in a movie.** Between two times the slices of the surface in the slab sweep out a
family that leads from the link `M` to the link `M'` exactly when the slices of the official
cobordism form an isotopy that begins with `M` and ends with `M'`, up to the numbering and the
parameters of the components of `M'`. -/
theorem nonempty_sweep_iff (S : Knot.LinkCobordism L₀ L₁) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (M M' : Canon.Link) : Nonempty (S.toSlab.Sweep a b M M') ↔
      ∃ Φ, LinkCobordism.IsIsotopyPiece S a b Φ ∧ Φ a = Link.ofPeriodOne M (Equiv.refl _) ∧
        ∃ σ : Fin M.numComponents ≃ Fin M'.numComponents, ∀ i, ∃ h : Canon.CircleReparam,
          ∀ s, M'.curve (σ i) (h.toFun s) = Φ b i (2 * Real.pi * s) := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hI : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
  have hscale : ∀ c : ℝ, ContinuousOn (fun p : ℝ × ℝ => (p.1, c * p.2)) (Icc a b ×ˢ univ) :=
    fun c => by fun_prop
  have hmaps : ∀ c : ℝ, MapsTo (fun p : ℝ × ℝ => (p.1, c * p.2)) (Icc a b ×ˢ univ)
      (Icc a b ×ˢ univ) := fun c p hp => ⟨hp.1, mem_univ _⟩
  constructor
  · rintro ⟨γ⟩
    refine ⟨fun τ => Link.ofPeriodOne (γ.link τ) (γ.component τ), ⟨γ.le, fun i => ?_, fun τ hτ =>
      (isSliceAt_iff S (hI hτ) _ _).2 (γ.isSliceAt τ hτ)⟩, Link.ext fun i s => γ.start_eq i _,
      γ.final, fun i => ?_⟩
    · refine ((γ.continuousOn i).comp (hscale (2 * Real.pi)⁻¹) (hmaps _)).prodMk
        ((((γ.continuousOn_deriv i).comp (hscale (2 * Real.pi)⁻¹) (hmaps _)).const_smul
          (2 * Real.pi)⁻¹).congr fun p _ => ?_)
      exact Link.deriv_curve_comp_const_mul ((γ.link p.1).curve (γ.component p.1 i)) _ p.2
    · obtain ⟨h, hh⟩ := γ.final_eq i
      refine ⟨h, fun s => (hh s).trans ?_⟩
      rw [Link.ofPeriodOne_apply, inv_mul_cancel_left₀ hπ]
  · rintro ⟨Φ, ⟨hab, hc, hs⟩, h0, σ, hσ⟩
    refine ⟨⟨hab, fun τ => (Φ τ).toPeriodOne, fun τ => Equiv.refl _, σ, fun i s => ?_, hσ,
      fun i => ?_, fun i => ?_, fun τ hτ => ?_⟩⟩
    · change Φ a i (2 * Real.pi * s) = _
      rw [h0, Link.ofPeriodOne_apply, inv_mul_cancel_left₀ hπ]
      rfl
    · exact (hc i).fst.comp (hscale (2 * Real.pi)) (hmaps _)
    · exact (((hc i).snd.comp (hscale (2 * Real.pi)) (hmaps _)).const_smul (2 * Real.pi)).congr
        fun p _ => Link.deriv_curve_comp_const_mul (Φ p.1 i) _ p.2
    · exact (isSliceAt_iff S (hI hτ) _ (Equiv.refl _)).1
        ((Φ τ).ofPeriodOne_toPeriodOne.symm ▸ hs τ hτ)

end Published3.Links
