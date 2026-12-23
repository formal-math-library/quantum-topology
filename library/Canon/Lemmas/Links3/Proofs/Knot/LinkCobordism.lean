import Canon.Bridge.Proofs.ClarkMorrisonWalker.LinkCategory
import Canon.Bridge.Proofs.Knot.Movie.Exist.Image
import Canon.Bridge.Proofs.Knot.Movie.Exist.SameFrames

/-!
# Link cobordisms: surfaces in the slab and surfaces with cylinders beyond it

Some proofs take a link cobordism to be an oriented surface in the slab `ℝ³ × [0, 1]`, ask of it
that it be a cylinder on its links near both ends, and compare two of them by isotopies fixed near
the ends. The official link cobordisms are prolonged by cylinders beyond the slab, and their
isotopies are fixed outside the open slab. Cutting an official cobordism to the slab
(`Knot.LinkCobordism.toSlab`) gives every surface of the first kind, and two official cobordisms
are isotopic exactly when their parts in the slab are isotopic by an isotopy fixed near the ends.

## Main results

* `Published3.Links.LinkCobordism.exists_toSlab_eq`
* `Published3.Links.LinkCobordism.isIsotopicRelCollars_toSlab_iff`
* `Published3.Links.LinkCobordism.isIsotopicRelCollars_iff`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open Canon (SpaceTime tangentSpan)

namespace Published3.Links.LinkCobordism

section Param

variable {M₀ M₁ : Canon.Link} (T : Canon.LinkCobordism M₀ M₁)

/-- Inside the slab each point of an oriented surface lies in a parametrized piece of it, and the
parametrization is positive for every pair of forms that is positive on the positive frames taken
in the other order. -/
theorem exists_isPositiveChart {p : SpaceTime} (hp : p ∈ T.carrier) (hint : p.2 ∈ Ioo (0 : ℝ) 1)
    {c : SpaceTime → (SpaceTime →L[ℝ] ℝ) × (SpaceTime →L[ℝ] ℝ)}
    (hc : ∀ p u v, T.IsPositiveFrame p v u → 0 < Knot.wedge (c p) u v) :
    ∃ V φ, Knot.IsPositiveChart T.carrier c V φ ∧ p ∈ φ '' V ∧
      ∀ q ∈ V, (φ q).2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨Φ, hpΦ, hs, hs', hslab, hmem⟩ := T.exists_chart p hp
  obtain ⟨-, hz2, hz3⟩ := (hmem p hpΦ).1 hp
  have hO : IsOpen (Φ.target ∩ Φ.symm ⁻¹' {x : SpaceTime | x.2 ∈ Ioo (0 : ℝ) 1}) :=
    Φ.isOpen_inter_preimage_symm (isOpen_Ioo.preimage continuous_snd)
  let j' : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)
  let j : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun q => Φ p + j' q
  have hj : ContDiff ℝ ∞ j := contDiff_const.add j'.contDiff
  have hjd : ∀ q, HasFDerivAt j j' q := fun q => j'.hasFDerivAt.const_add (Φ p)
  have hj0 : j 0 = Φ p := by simp [j]
  have hjc : ∀ q, j q 0 = Φ p 0 + q.1 ∧ j q 1 = Φ p 1 + q.2 ∧ j q 2 = 0 ∧ j q 3 = 0 := fun q => by
    simp [j, j', hz2, hz3]
  have hj'inj : Function.Injective j' := fun a b h => by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
    simp [j'] at h0 h1
    exact Prod.ext h0 h1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hO.preimage hj.continuous) 0 (by
    rw [mem_preimage, hj0]
    exact ⟨Φ.map_source hpΦ, by rw [mem_preimage, Φ.left_inv hpΦ]; exact hint⟩)
  set V : Set (ℝ × ℝ) := Metric.ball 0 r with hV
  set φ : ℝ × ℝ → SpaceTime := fun q => Φ.symm (j q) with hφ
  have hVo : IsOpen V := Metric.isOpen_ball
  have h0V : (0 : ℝ × ℝ) ∈ V := Metric.mem_ball_self hr
  have hφ0 : φ 0 = p := by simp only [hφ, hj0, Φ.left_inv hpΦ]
  have hslabV : ∀ q ∈ V, (φ q).2 ∈ Ioo (0 : ℝ) 1 := fun q hq => (hball hq).2
  have hsrc : ∀ q ∈ V, φ q ∈ Φ.source := fun q hq => Φ.map_target (hball hq).1
  have hΦφ : ∀ q ∈ V, Φ (φ q) = j q := fun q hq => Φ.right_inv (hball hq).1
  have hcar : ∀ q ∈ V, φ q ∈ T.carrier := fun q hq => by
    rw [hmem _ (hsrc q hq), ← hslab _ (hsrc q hq), hΦφ q hq]
    exact ⟨Ioo_subset_Icc_self (hslabV q hq), (hjc q).2.2.1, (hjc q).2.2.2⟩
  have hφs : ContDiffOn ℝ ∞ φ V := hs'.comp hj.contDiffOn fun q hq => (hball hq).1
  have hφd : ∀ q ∈ V, HasFDerivAt φ (fderiv ℝ φ q) q := fun q hq =>
    ((hφs.differentiableOn (by simp)).differentiableAt (hVo.mem_nhds hq)).hasFDerivAt
  have hinj : InjOn φ V := fun a ha b hb h => by
    have h' : j a = j b := by rw [← hΦφ a ha, ← hΦφ b hb, h]
    exact hj'inj (add_left_cancel h')
  have hdinj : ∀ q ∈ V, Function.Injective (fderiv ℝ φ q) := fun q hq => by
    have hΦd : HasFDerivAt Φ (fderiv ℝ Φ (φ q)) (φ q) := ((hs.differentiableOn (by simp)
      ).differentiableAt (Φ.open_source.mem_nhds (hsrc q hq))).hasFDerivAt
    have h1 : (fderiv ℝ Φ (φ q)).comp (fderiv ℝ φ q) = j' :=
      ((hΦd.comp q (hφd q hq)).congr_of_eventuallyEq (eventually_of_mem (hVo.mem_nhds hq)
        fun x hx => (hΦφ x hx).symm)).unique (hjd q)
    intro a b h
    exact hj'inj (by rw [← h1]; exact congrArg (fderiv ℝ Φ (φ q)) h)
  have hspan : ∀ q ∈ V, ∀ v, fderiv ℝ φ q v ∈ tangentSpan T.carrier (φ q) := fun q hq v => by
    have hγ : HasDerivAt (fun t : ℝ => φ (q + t • v)) (fderiv ℝ φ q v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
      exact (hφd q hq).comp_hasDerivAt_of_eq 0 h1 (by simp)
    have h2 := Canon.mem_tangentSpan_of_eventually (S := T.carrier) hγ (by
      have hcont : ContinuousAt (fun t : ℝ => q + t • v) 0 := by fun_prop
      filter_upwards [hcont.eventually (hVo.mem_nhds (by simpa using hq))] with t ht
      exact hcar _ ht)
    simpa [tangentSpan] using h2
  have hli : ∀ q ∈ V, LinearIndependent ℝ ![fderiv ℝ φ q (1, 0), fderiv ℝ φ q (0, 1)] := by
    intro q hq
    rw [LinearIndependent.pair_iff]
    intro a b hab
    rw [← map_smul, ← map_smul, ← map_add] at hab
    have := hdinj q hq (hab.trans (map_zero _).symm)
    simpa using this
  have himg : ∀ V' ⊆ V, IsOpen V' → ∃ U : Set SpaceTime, IsOpen U ∧ φ '' V' = T.carrier ∩ U := by
    intro V' hV' hV'o
    let π : EuclideanSpace ℝ (Fin 4) → ℝ × ℝ := fun y => (y 0 - Φ p 0, y 1 - Φ p 1)
    have hπ : Continuous π := by fun_prop
    have hπj : ∀ q, π (j q) = q := fun q => by simp [π, (hjc q).1, (hjc q).2.1]
    refine ⟨Φ.source ∩ Φ ⁻¹' (π ⁻¹' V'), Φ.isOpen_inter_preimage (hV'o.preimage hπ), ?_⟩
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨hcar q (hV' hq), hsrc q (hV' hq), ?_⟩
      rw [mem_preimage, mem_preimage, hΦφ q (hV' hq), hπj]
      exact hq
    · rintro ⟨hx, hxs, hxV⟩
      obtain ⟨-, h2, h3⟩ := (hmem x hxs).1 hx
      refine ⟨π (Φ x), hxV, ?_⟩
      have e : j (π (Φ x)) = Φ x := by
        ext i
        fin_cases i
        · simp [(hjc _).1, π]
        · simp [(hjc _).2.1, π]
        · simp [(hjc _).2.2.1, h2]
        · simp [(hjc _).2.2.2, h3]
      simp only [hφ, e, Φ.left_inv hxs]
  have hfd : ContinuousOn (fderiv ℝ φ) V := hφs.continuousOn_fderiv_of_isOpen hVo (by simp)
  have hpath : ∀ q ∈ V, (T.IsPositiveFrame (φ 0) (fderiv ℝ φ 0 (1, 0)) (fderiv ℝ φ 0 (0, 1)) ↔
      T.IsPositiveFrame (φ q) (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1))) := fun q hq => by
    have hseg : MapsTo (fun t : ℝ => t • q) (Icc 0 1) V := fun t ht => by
      rw [hV, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have := mem_ball_zero_iff.1 hq
      exact (mul_le_of_le_one_left (norm_nonneg q) ht.2).trans_lt this
    have hsc : ContinuousOn (fun t : ℝ => t • q) (Icc 0 1) := by fun_prop
    have := T.isPositiveFrame_iff_of_path (γ := fun t => φ (t • q))
      (U := fun t => fderiv ℝ φ (t • q) (1, 0)) (V := fun t => fderiv ℝ φ (t • q) (0, 1))
      zero_le_one (hφs.continuousOn.comp hsc hseg)
      ((hfd.comp hsc hseg).clm_apply continuousOn_const)
      ((hfd.comp hsc hseg).clm_apply continuousOn_const)
      fun t ht => ⟨hcar _ (hseg ht), hspan _ (hseg ht) _, hspan _ (hseg ht) _, hli _ (hseg ht)⟩
    simpa using this
  by_cases hpos : T.IsPositiveFrame (φ 0) (fderiv ℝ φ 0 (1, 0)) (fderiv ℝ φ 0 (0, 1))
  · refine ⟨Prod.swap ⁻¹' V, φ ∘ Prod.swap, Knot.isPositiveChart_comp_swap hVo hφs hinj himg
      fun q hq => hc _ _ _ ((hpath q hq).1 hpos), ⟨0, h0V, hφ0⟩, fun q hq => hslabV _ hq⟩
  · refine ⟨V, φ, ⟨hVo, hφs, hinj, himg, fun q hq => hc _ _ _ ?_⟩, ⟨0, h0V, hφ0⟩, hslabV⟩
    exact (Canon.LinkCobordism.isPositiveFrame_or_swap T (hcar q hq) (hspan q hq _) (hspan q hq _)
      (hli q hq)).resolve_left fun h => hpos ((hpath q hq).2 h)

/-- At each point of an oriented surface there is a pair of forms that is positive on the positive
frames taken in the other order. -/
theorem exists_coframe : ∃ k : SpaceTime → (SpaceTime →L[ℝ] ℝ) × (SpaceTime →L[ℝ] ℝ),
    ∀ p u v, T.IsPositiveFrame p v u → 0 < Knot.wedge (k p) u v := by
  obtain ⟨form, -, halt, -, hiff⟩ := T.exists_form
  have hskew : ∀ p ∈ T.carrier, ∀ u v, form p u v = -form p v u := fun p hp u v => by
    have h := halt p hp (u + v)
    simp only [map_add, add_apply, halt p hp u, halt p hp v] at h
    linarith
  suffices key : ∀ p, ∃ ab : (SpaceTime →L[ℝ] ℝ) × (SpaceTime →L[ℝ] ℝ),
      ∀ u v, T.IsPositiveFrame p v u → 0 < Knot.wedge ab u v from
    ⟨fun p => (key p).choose, fun p => (key p).choose_spec⟩
  intro p
  by_cases h : ∃ e f, T.IsPositiveFrame p e f
  swap
  · exact ⟨0, fun u v huv => (h ⟨v, u, huv⟩).elim⟩
  obtain ⟨e, f, hef⟩ := h
  obtain ⟨hp, -, -, hω⟩ := (hiff p e f).1 hef
  refine ⟨(form p e, (form p).flip f), fun u v huv => ?_⟩
  obtain ⟨-, hv, hu, hpos⟩ := (hiff p v u).1 huv
  rw [← T.span_pair_eq_tangentSpan hef, Submodule.mem_span_pair] at hu hv
  obtain ⟨a, b, rfl⟩ := hu
  obtain ⟨c, d, rfl⟩ := hv
  have hfe := hskew p hp f e
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, halt p hp e, halt p hp f,
    hfe] at hpos
  simp only [Knot.wedge, ContinuousLinearMap.flip_apply, map_add, map_smul, smul_eq_mul,
    halt p hp e, halt p hp f]
  nlinarith [mul_pos hpos hω]

end Param

variable {n n₀ n₁ : ℕ}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- The velocity of a link of period one is `2π` times the velocity of the link of period `2π`. -/
theorem velocityAt_toPeriodOne {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ L.carrier) :
    L.toPeriodOne.velocityAt x = (2 * Real.pi) • L.velocityAt x := by
  rw [← L.image_toPeriodOne] at hx
  obtain ⟨i, s, rfl⟩ : ∃ (i : Fin n) (s : ℝ), L.toPeriodOne.curve i s = x :=
    L.toPeriodOne.exists_eq_curve hx
  refine (L.toPeriodOne.velocityAt_curve i s).trans ?_
  rw [Knot.Link.toPeriodOne_curve, L.velocityAt_apply]
  exact Knot.Link.deriv_curve_comp_const_mul (L i) _ s

/-- Where an oriented surface is the product of a link with time, the pair of forms of the collar
is positive on its positive frames taken in the other order. -/
theorem wedge_collarCoframe_pos {M₀ M₁ : Canon.Link} {T : Canon.LinkCobordism M₀ M₁} {p : SpaceTime}
    (h : T.IsProductAt L.toPeriodOne p.2) {u v : SpaceTime} (huv : T.IsPositiveFrame p v u) :
    0 < Knot.wedge (Knot.collarCoframe (L.velocityAt p.1)) u v := by
  obtain ⟨hx, -, -, hpos⟩ := (h.pos_iff p.1 v u).1 huv
  rw [L.image_toPeriodOne] at hx
  rw [Canon.LinkCobordism.Product.form_apply, velocityAt_toPeriodOne hx, inner_smul_left,
    inner_smul_left] at hpos
  have hp : 0 < 2 * Real.pi := by positivity
  have : 0 < (2 * Real.pi) * Knot.wedge (Knot.collarCoframe (L.velocityAt p.1)) u v := by
    simp [Knot.wedge, Knot.collarCoframe] at hpos ⊢
    linarith
  exact (pos_iff_pos_of_mul_pos this).1 hp

/-- Every cobordism in the slab that is a cylinder on its links near both ends is the part in the
slab of an official link cobordism. -/
theorem exists_toSlab_eq (T : Canon.LinkCobordism L₀.toPeriodOne L₁.toPeriodOne)
    (h : T.IsCollared) : ∃ S : Knot.LinkCobordism L₀ L₁, S.toSlab = T := by
  classical
  obtain ⟨η, hη, hη', h₀, h₁⟩ := h.exists_isProductAt
  obtain ⟨k, hk⟩ := exists_coframe T
  let C : Set SpaceTime := {p | if p.2 < η then p.1 ∈ L₀.carrier
    else if 1 - η < p.2 then p.1 ∈ L₁.carrier else p ∈ T.carrier}
  let c : SpaceTime → (SpaceTime →L[ℝ] ℝ) × (SpaceTime →L[ℝ] ℝ) := fun p =>
    if p.2 < η then Knot.collarCoframe (L₀.velocityAt p.1)
    else if 1 - η < p.2 then Knot.collarCoframe (L₁.velocityAt p.1) else k p
  have hC : ∀ p : SpaceTime, p.2 ∈ Icc (0 : ℝ) 1 → (p ∈ C ↔ p ∈ T.carrier) := fun p hp => by
    simp only [C, mem_ofPred_eq]
    split_ifs with h2 h3
    · rw [← L₀.image_toPeriodOne]
      exact ((h₀ p.2 ⟨hp.1, h2.le⟩).mem_iff p.1).symm
    · rw [← L₁.image_toPeriodOne]
      exact ((h₁ p.2 ⟨h3.le, hp.2⟩).mem_iff p.1).symm
    · rfl
  have hc : ∀ p u v, T.IsPositiveFrame p v u → 0 < Knot.wedge (c p) u v := fun p u v huv => by
    have hp := T.mem_slab p (Canon.LinkCobordism.mem_carrier_of_isPositiveFrame T huv)
    simp only [c]
    split_ifs with h2 h3
    · exact wedge_collarCoframe_pos (h₀ p.2 ⟨hp.1, h2.le⟩) huv
    · exact wedge_collarCoframe_pos (h₁ p.2 ⟨h3.le, hp.2⟩) huv
    · exact hk p u v huv
  have hbot : Knot.IsCollarOn C c (Iio η) L₀ := fun t (ht : t < η) =>
    ⟨fun x => by simp [C, ht], fun i s => by simp [c, ht, L₀.velocityAt_apply]⟩
  have htop : Knot.IsCollarOn C c (Ioi (1 - η)) L₁ := fun t (ht : 1 - η < t) => by
    have ht' : ¬ t < η := by linarith
    exact ⟨fun x => by simp [C, ht, ht'], fun i s => by simp [c, ht, ht', L₁.velocityAt_apply]⟩
  let S : Knot.LinkCobordism L₀ L₁ :=
    { carrier := C
      coframe := c
      exists_chart' := fun p hp => by
        by_cases h2 : p.2 < η
        · exact hbot.exists_chart isOpen_Iio hp h2
        by_cases h3 : 1 - η < p.2
        · exact htop.exists_chart isOpen_Ioi hp h3
        have hint : p.2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        obtain ⟨V, φ, hφ, hpV, hV⟩ := exists_isPositiveChart T
          ((hC p (Ioo_subset_Icc_self hint)).1 hp) hint hc
        refine ⟨V, φ, hφ.of_inter_eq (U₀ := {p | p.2 ∈ Ioo (0 : ℝ) 1})
          (isOpen_Ioo.preimage continuous_snd) ?_ hV fun _ _ => rfl, hpV⟩
        ext q
        exact and_congr_left fun hq => (hC q (Ioo_subset_Icc_self hq)).symm
      isCompact' := by
        convert T.isCompact using 1
        ext p
        exact ⟨fun hp => (hC p hp.2).1 hp.1,
          fun hp => ⟨(hC p (T.mem_slab p hp)).2 hp, T.mem_slab p hp⟩⟩
      bottom' := ⟨η, hη, hbot⟩
      top' := ⟨η, hη, htop⟩ }
  have hS : S.surface = T.carrier := by
    ext p
    exact ⟨fun hp => (hC p hp.2).1 hp.1,
      fun hp => ⟨(hC p (T.mem_slab p hp)).2 hp, T.mem_slab p hp⟩⟩
  refine ⟨S, (Canon.LinkCobordism.eq_of_isPositiveFrame_imp hS.symm fun p u v huv => ?_).symm⟩
  obtain ⟨hu, hv⟩ := Canon.LinkCobordism.mem_tangentSpan_of_isPositiveFrame T huv
  refine ⟨hS ▸ Canon.LinkCobordism.mem_carrier_of_isPositiveFrame T huv, ?_, ?_, hc p v u huv⟩
  · rwa [hS]
  · rwa [hS]

/-- Two official link cobordisms are isotopic relative to the boundary exactly when their parts in
the slab are isotopic by an isotopy fixed near both ends. -/
theorem isIsotopicRelCollars_toSlab_iff (S S' : Knot.LinkCobordism L₀ L₁) :
    S.toSlab.IsIsotopicRelCollars S'.toSlab ↔ S.IsotopicB S' := by
  constructor
  · intro h
    obtain ⟨S'', h₁, h₂⟩ := S.exists_isotopicB_toSlab_eq h
    have h₃ : Knot.LinkCobordism.SameFrames S'' S' := fun p u v => by rw [h₂]
    exact h₁.comp h₃.isotopicB
  · intro h
    exact (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab h).isIsotopicRelCollars
      S.isCollared_toSlab S'.isCollared_toSlab

/-- **Isotopy of link cobordisms.** Two cobordisms in the slab that are cylinders on their links
near both ends are isotopic by an isotopy fixed near the ends exactly when they are the parts in
the slab of two isotopic official link cobordisms. -/
theorem isIsotopicRelCollars_iff {T T' : Canon.LinkCobordism L₀.toPeriodOne L₁.toPeriodOne}
    (hT : T.IsCollared) (hT' : T'.IsCollared) :
    T.IsIsotopicRelCollars T' ↔
      ∃ S S' : Knot.LinkCobordism L₀ L₁, S.toSlab = T ∧ S'.toSlab = T' ∧ S.IsotopicB S' := by
  constructor
  · intro h
    obtain ⟨S, rfl⟩ := exists_toSlab_eq T hT
    obtain ⟨S', rfl⟩ := exists_toSlab_eq T' hT'
    exact ⟨S, S', rfl, rfl, (isIsotopicRelCollars_toSlab_iff S S').1 h⟩
  · rintro ⟨S, S', rfl, rfl, h⟩
    exact (isIsotopicRelCollars_toSlab_iff S S').2 h

end Published3.Links.LinkCobordism
