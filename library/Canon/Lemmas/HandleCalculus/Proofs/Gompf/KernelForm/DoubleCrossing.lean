/-
The intersection number of the cycles of the two curves of a handle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.CrossingCurves
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.DoubleParity
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.HandleKernel
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.MoveOff

/-!
# The cycles of the two curves of a handle

After the surgery along the first curve of a handle of a surface its cycle is twice another one.  So
its intersection number with the cycle of the second curve is even.  If the half of it vanished in a
field of characteristic two, then the half of the cycle would move off a torus about the second
curve, so that the first one would bound off this torus.  But a wall shows that it does not.

## Main results

* `HandleCalculus.Gompf.exists_relClass_eq_of_torus`: classes that move off a torus.
* `HandleCalculus.Gompf.exists_twistedForm_eq_two_mul`: the intersection number is two times a unit
  modulo two.
-/

open Set Function Filter Topology Metric Canon Canon.EdgeTwist Finsupp
open HandleCalculus.Wall
open Published2.Links.LocalCoefficients (mapCoeffs_pushTwisted)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace HandleCalculus.Gompf

variable {M M' : ClosedFour}

/-- **Classes that do not meet a torus** about a curve of a surface are represented off every closed
part of the tube of the curve. -/
theorem exists_relClass_eq_of_torus {U : Set M.carrier} (hU : IsOpen U) {k : Type} [Field k]
    {κ η : EdgeTwist U k} (h : η = κ.inv) {i : C(OffSurface, U)} (hi : IsOpenEmbedding i)
    {A : Set M.carrier} (hA : IsClosed A) (hAi : A ⊆ Subtype.val '' range i)
    (h₁ : η.val (trackSimplex (i.comp modelTurn) 1) = 1)
    (h₂ : η.val (((i.comp modelTurn).curry 0).comp circleEdge) = 1) {x : η.Homology univ 2}
    (hx : ∃ hz, x = relClass _ _ _ 2 ⟨η.prism (i.comp modelTurn) 1 (single circleEdge 1), hz⟩)
    {v : κ.Homology univ 2} {c : TwistedChains U k 2} (hv : ∃ hc, v = relClass _ _ _ 2 ⟨c, hc⟩)
    (h₀ : twistedForm hU h v x = 0) :
    ∃ z ∈ twistedWithin k (Subtype.val ⁻¹' Aᶜ) 2, ∃ w, c - z = κ.boundary 2 w := by
  subst h
  obtain ⟨hc, rfl⟩ := hv
  have ha := ((capEquiv κ hU).apply_symm_apply
    (relInclusion (fun _ => le_rfl) (fun _ => bot_le) 2 (relClass _ _ _ 2 ⟨c, hc⟩))).symm
  obtain ⟨z, hzA, hz⟩ := κ.exists_capHomology_eq_of_supportedEval_eq_zero hU
    (boundary_fundamentalChain_mem M k) (show 1 + 1 + 2 = 3 + 1 from rfl) _ hi hA hAi fun y => by
      rw [← twistedForm_cap hU ha]
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1
        (range_pushHomology_le_span κ.inv i h₁ h₂ hx ⟨y, rfl⟩)
      rw [← hb, map_smul, h₀, smul_zero]
  refine ⟨z.1, hzA, ?_⟩
  have h3 : relClass κ.boundary (twistedWithin k univ)
      (twistedWithin k (Subtype.val ⁻¹' (∅ : Set M.carrier))) 2
        ⟨c, hc.1, Submodule.comap_mono bot_le hc.2⟩ = relClass _ _ _ 2 z := ha.trans hz.symm
  rw [← sub_eq_zero, ← map_sub, relClass_eq_zero] at h3
  obtain ⟨w, -, hw⟩ := h3
  exact ⟨w, sub_eq_zero.1 ((Submodule.mem_bot k).1 (twistedWithin_empty.le hw))⟩

section Carried

variable {Y P : Type} [TopologicalSpace Y] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {R : Type} [CommRing R] {f : C(M.carrier, Y)} {W : Set Y} {θ : EdgeTwist W R}
  {T : CircleModel → M.carrier} {F : SphereModel → M'.carrier} {h : M.carrier → M'.carrier}

/-- The part of the given manifold over `W` is an open part of that of the surgered one. -/
theorem CarriedSystem.isOpenEmbedding_incl (S : CarriedSystem f θ F h) (e : IsExchange M M' T F h)
    (hW : IsOpen W) (hc : ∀ z, f z ∈ W → z ∉ circleCore T) : IsOpenEmbedding S.incl := by
  refine .of_comp _ (hW.preimage S.map.continuous).isOpenEmbedding_subtypeVal
    (.of_continuous_injective_isOpenMap (continuous_subtype_val.comp S.incl.continuous)
      (fun z z' hz => Subtype.ext (e.injOn (hc z z.2) (hc z' z'.2) (by
        rw [← S.coe_incl, ← S.coe_incl]
        exact hz))) (IsOpenMap.of_nhds_le fun u => ?_))
  rw [show Subtype.val ∘ S.incl = h ∘ Subtype.val from funext S.coe_incl, ← Filter.map_map,
    (hW.preimage f.continuous).isOpenEmbedding_subtypeVal.map_nhds_eq,
    IsLocalDiffeomorphAt.map_nhds_eq' (e.isLocalDiffeomorphAt u (hc u u.2))]
  exact le_rfl

/-- If the half of the cycle of a curve moves off a compact set that does not meet the parallels of
the curve, then the curve bounds off this set. -/
theorem CarriedSystem.exists_boundary_eq_compl (S : CarriedSystem f θ F h)
    (e : IsExchange M M' T F h) (hW : IsOpen W) (hc : ∀ z, f z ∈ W → z ∉ circleCore T)
    {k : Type} [CommRing k] {κ : EdgeTwist (S.map ⁻¹' W) k} {A : Set M.carrier}
    (hA : IsClosed (h '' A)) (hAW : A ⊆ f ⁻¹' W)
    (hTA : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s, T (δ • turnVector 1, s) ∉ A)
    {y : TwistedChains (f ⁻¹' W) k 2} {b : TwistedChains UnitDisc k 2}
    {u : TwistedChains (S.map ⁻¹' W) k 2}
    (hu : u ∈ twistedWithin k (Subtype.val ⁻¹' (h '' A)ᶜ) 2) {w}
    (hw : pushTwisted k S.incl 2 y - pushTwisted k (S.disc.comp circleSlice) 2 b - u =
      κ.boundary 2 w) :
    ∃ y' ∈ twistedWithin k (Subtype.val ⁻¹' Aᶜ) 2,
      (κ.comap S.incl).boundary 1 y' = (κ.comap S.incl).boundary 1 y := by
  have hi := S.isOpenEmbedding_incl e hW hc
  have hAc : ∀ z ∈ A, z ∉ circleCore T := fun z hz => hc z (hAW hz)
  have hD : MapsTo (S.disc.comp circleSlice) univ (Subtype.val ⁻¹' (h '' A)ᶜ) := by
    rintro w - ⟨z, hz, hzw⟩
    replace hzw : h z = F (equator 1, w) := hzw.trans (S.coe_disc _)
    by_cases hw0 : (w : EuclideanSpace ℝ (Fin 2)) = 0
    · exact e.apply_notMem (hAc z hz) (hzw ▸ e.sphereTube.mem_core_iff.2 hw0)
    have hn := norm_pos_iff.2 hw0
    obtain ⟨s, hs⟩ := exists_circleVector_eq (v := ‖(w : EuclideanSpace ℝ (Fin 2))‖⁻¹ • w.1)
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    have h1 := norm_turnVector 1
    have ha : ‖(w : EuclideanSpace ℝ (Fin 2))‖ • turnVector 1 ≠ 0 :=
      smul_ne_zero hn.ne' (norm_ne_zero_iff.1 (h1 ▸ one_ne_zero))
    refine hTA _ hn (mem_closedBall_zero_iff.1 w.2) s ?_
    rwa [← e.injOn (hAc z hz) (mt e.circleTube.mem_core_iff.1 ha)]
    rw [hzw, e.map_tube _ ha, hs, norm_smul, norm_norm, h1, mul_one, smul_inv_smul₀ hn.ne']
    refine congrArg (fun p => F (p, w.1)) (Subtype.ext ?_)
    rw [Schoenflies.coe_sphereRetraction ha, norm_smul, norm_norm, h1, mul_one,
      inv_smul_smul₀ hn.ne']
    rfl
  obtain ⟨x, hx, hxy⟩ := κ.exists_boundary_eq_of_sub (A := Subtype.val ⁻¹' (sphereCore F)ᶜ)
    (U := Subtype.val ⁻¹' (h '' A)ᶜ) (a := pushTwisted k S.incl 2 y)
    (b := pushTwisted k (S.disc.comp circleSlice) 2 b + u)
    (e.sphereTube.isClosed_core.isOpen_compl.preimage continuous_subtype_val)
    (hA.isOpen_compl.preimage continuous_subtype_val)
    (eq_univ_of_forall fun x => or_iff_not_imp_right.2 fun hx hxF => by
      obtain ⟨z, hz, hzx⟩ := not_not.1 hx
      exact e.apply_notMem (hAc z hz) (hzx ▸ hxF))
    (pushTwisted_mem_within _ (show MapsTo S.incl univ (Subtype.val ⁻¹' (sphereCore F)ᶜ) from
      fun z _ hz => e.apply_notMem (hc z z.2) (S.coe_incl z ▸ hz))
        (twistedWithin_univ (R := k).ge trivial))
    (add_mem (pushTwisted_mem_within _ hD (twistedWithin_univ (R := k).ge trivial)) hu)
    ((sub_add_eq_sub_sub _ _ _).trans hw)
  obtain ⟨y', rfl⟩ := exists_pushTwisted_eq_of_range
    (hi.isEmbedding.comp (IsEmbedding.subtypeVal (p := (· ∈ Subtype.val ⁻¹' Aᶜ)))) (f :=
      S.incl.comp (subtypeInclusion (Subtype.val ⁻¹' Aᶜ))) (twistedWithin_mono (fun x hx => by
      obtain ⟨z, rfl⟩ := S.mem_range_incl x hx.1
      exact ⟨⟨z, fun hz => hx.2 ⟨z, hz, (S.coe_incl z).symm⟩⟩, rfl⟩) hx)
  refine ⟨pushTwisted k (subtypeInclusion _) 2 y', pushTwisted_mem_within _
    (show MapsTo _ univ _ from fun z _ => z.2) (twistedWithin_univ (R := k).ge trivial),
    pushTwisted_injective hi.injective ?_⟩
  rw [boundary_pushTwisted, boundary_pushTwisted, ← pushTwisted_comp]
  exact hxy

/-- The cycle of a curve in a larger space. -/
theorem _root_.Canon.EdgeTwist.IsDouble.push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {θ : EdgeTwist Y R} {η : EdgeTwist X R} {f : C(X, Y)} {K : C(I × Circle, X)} {r : R}
    {y : TwistedChains X R 2} {x : η.Homology univ 2} (hx : IsDouble η K r y x)
    (h : θ.comap f = η) :
    IsDouble θ (f.comp K) r (pushTwisted R f 2 y) (pushAlong h 2 x) := by
  subst h
  obtain ⟨hy, hx, rfl⟩ := hx
  have h1 : pushTwisted R f 2 ((2 : R) • y + (θ.comap f).prism K 1 (r • single circleEdge 1)) =
      (2 : R) • pushTwisted R f 2 y + θ.prism (f.comp K) 1 (r • single circleEdge 1) := by
    rw [map_add, map_smul, pushTwisted_prism]
  obtain ⟨h2, h3⟩ := pushAlong_relClass (θ := θ) (f := f) rfl ⟨_, hx⟩
  refine ⟨?_, h1 ▸ h2, h3.trans (congrArg (relClass _ _ _ 2) (Subtype.ext h1))⟩
  rw [← boundary_pushTwisted, hy, map_smul, ← pushTwisted_comp]
  rfl

/-- The torus about a curve has no holonomy modulo two. -/
theorem IsCurveTube.val_eq_one {φ : C(P × ℂ, Y)} (hT : IsCurveTube f φ T)
    (hφ : ∀ p, φ p ∈ W ↔ p.2 ≠ 0) (hθ : ∀ γ : SingularSimplex W 1,
      (∀ t, (γ t : Y) = φ (0, Circle.exp (2 * Real.pi * t 1))) → θ.val γ = -1)
    {k : Type} [CommRing k] {χ : R →+* k} (h2 : χ 2 = 0) :
    ((θ.comap (f.restrictPreimage W)).mapRing χ).val
        (trackSimplex ((hT.offSurface hφ).comp modelTurn) 1) = 1 ∧
      ((θ.comap (f.restrictPreimage W)).mapRing χ).val
        ((((hT.offSurface hφ).comp modelTurn).curry 0).comp circleEdge) = 1 := by
  obtain ⟨M', F, h, e⟩ := hT.isCircleTube.exists_surgery
  obtain ⟨S, -, -⟩ := exists_carriedSystem e hT hφ hθ
  have h1 : χ (-1) = 1 := by
    rw [map_neg, map_one, neg_eq_iff_add_eq_zero, ← map_one χ, ← map_add, one_add_one_eq_two, h2]
  exact ⟨(congrArg (Units.map (χ : R →* k)) ((S.isTurn_curve e fun _ => rfl).val_track 1)).trans
      (Units.ext h1), (congrArg (Units.map (χ : R →* k))
      (θ.val_comp_circleEdge_of_nullhomotopic (hT.nullhomotopic φ.continuous hφ
        (γ := ((hT.offSurface hφ).comp modelTurn).curry 0)
        ((turnPart_turnVector (Circle.exp (2 * Real.pi * (0 : I)))).trans_ne
          (Circle.coe_ne_zero _)) fun _ => rfl))).trans (map_one _)⟩

/-- **Curves that do not cross modulo two.**  If the intersection number of the half of the cycle of
a curve with the cycle of another one vanishes in a field of characteristic two, then the first
curve bounds there off every compact part of the tube of the second one that does not meet its
parallels. -/
theorem CarriedSystem.exists_boundary_eq_of_twistedForm_eq_zero (S : CarriedSystem f θ F h)
    (e : IsExchange M M' T F h) (hW : IsOpen W) (hc : ∀ z, f z ∈ W → z ∉ circleCore T)
    {φ : C(P × ℂ, Y)} (hφ : ∀ p, φ p ∈ W ↔ p.2 ≠ 0) (hθ : ∀ γ : SingularSimplex W 1,
      (∀ t, (γ t : Y) = φ (0, Circle.exp (2 * Real.pi * t 1))) → θ.val γ = -1)
    {T' : CircleModel → M.carrier} (hT' : IsCurveTube f φ T') {k : Type} [Field k] {χ : R →+* k}
    (h2 : χ 2 = 0) {K : C(I × Circle, f ⁻¹' W)} {m m' : R} {y y' : TwistedChains (f ⁻¹' W) R 2}
    (hy : (θ.comap (f.restrictPreimage W)).boundary 1 y =
      m • pushTwisted R (K.curry 0) 1 (single circleEdge 1)) (hm : χ m = 1)
    {v : S.twist.Homology univ 2} (hv : IsHalf S m y v)
    {x' : (θ.inv.comap (f.restrictPreimage W)).Homology univ 2}
    (hx' : IsDouble (θ.inv.comap (f.restrictPreimage W)) ((hT'.offSurface hφ).comp modelTurn)
      m' y' x') (hm' : χ m' = 1)
    (hi : S.twist.inv.comap S.incl = θ.inv.comap (f.restrictPreimage W))
    (h0 : χ (twistedForm (hW.preimage S.map.continuous) rfl v (pushAlong hi 2 x')) = 0)
    {A : Set M.carrier} (hA : IsCompact A) (hAT : A ⊆ Subtype.val '' range (hT'.offSurface hφ))
    (hTA : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s, T (δ • turnVector 1, s) ∉ A) :
    ∃ a ∈ twistedWithin k (Subtype.val ⁻¹' Aᶜ) 2,
      ((θ.comap (f.restrictPreimage W)).mapRing χ).boundary 1 a =
        pushTwisted k (K.curry 0) 1 (single circleEdge 1) := by
  have hU := hW.preimage S.map.continuous
  have hAW : A ⊆ f ⁻¹' W := hAT.trans (Subtype.coe_image_subset _ _)
  have hAc : IsClosed (h '' A) := (hA.image_of_continuousOn fun z hz =>
    (e.isLocalDiffeomorphAt z (hc z (hAW hz))).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  obtain ⟨b, -, hb, rfl⟩ := hv
  have h4 : (S.twist.mapRing χ).comap S.incl = (θ.comap (f.restrictPreimage W)).mapRing χ :=
    congrArg (EdgeTwist.mapRing · χ) S.comap_incl
  have h5 := hT'.val_eq_one hφ hθ h2
  rw [← h4] at h5 ⊢
  have ho : IsOpenEmbedding (hT'.offSurface hφ) :=
    .of_comp _ (hW.preimage f.continuous).isOpenEmbedding_subtypeVal
      ((hT'.isCircleTube.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
        hT'.isCircleTube.injective).comp (isOpen_ne_fun (continuous_turnPart.comp continuous_fst)
          continuous_const).isOpenEmbedding_subtypeVal)
  obtain ⟨u, hu, w, hw⟩ := exists_relClass_eq_of_torus hU (κ := S.twist.mapRing χ)
    (η := S.twist.inv.mapRing χ) rfl ((S.isOpenEmbedding_incl e hW hc).comp ho) (A := h '' A)
    (i := S.incl.comp (hT'.offSurface hφ)) hAc (by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨_, ⟨p, rfl⟩, rfl⟩ := hAT hz
      exact ⟨_, ⟨p, rfl⟩, S.coe_incl _⟩) (inv_eq_one.2 h5.1) (inv_eq_one.2 h5.2)
    ((hx'.push hi).mapRingHomology_eq h2 hm') ⟨_, rfl⟩
    ((twistedForm_mapRing hU rfl χ rfl _ _).trans h0)
  change mapCoeffs χ 2 (pushTwisted R S.incl 2 y -
    pushTwisted R S.disc 2 (pushTwisted R circleSlice 2 b)) - u = _ at hw
  rw [map_sub, mapCoeffs_pushTwisted, mapCoeffs_pushTwisted, mapCoeffs_pushTwisted,
    ← pushTwisted_comp] at hw
  obtain ⟨a, ha, hay⟩ := S.exists_boundary_eq_compl e hW hc hAc hAW hTA hu hw
  refine ⟨a, ha, hay.trans ?_⟩
  rw [h4, ← boundary_mapCoeffs, hy, map_smulₛₗ, hm, one_smul, mapCoeffs_pushTwisted,
    mapCoeffs_single, map_one]

/-- **The cycles of the two curves of a handle** of a surface have an intersection number that is
two times a unit modulo two. -/
theorem exists_twistedForm_eq_two_mul {e : HandleModel → M.carrier} (he : ∀ p ∈ wedge,
      IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡∂ 4) ∞ e (p, 0))
    (hi : InjOn (fun p => e (p, 0)) wedge) {φ : C(P × ℂ, Y)} (hW : IsOpen W)
    (hφ : ∀ p, φ p ∈ W ↔ p.2 ≠ 0) (hθ : ∀ γ : SingularSimplex W 1,
      (∀ t, (γ t : Y) = φ (0, Circle.exp (2 * Real.pi * t 1))) → θ.val γ = -1) {A : Type}
    [CommRing A] {ψ : R →+* A} (hψ : ψ 2 = 0) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      IsCurveTube f φ (thinCircle r (firstTube e)) →
      IsCurveTube f φ (thinCircle r (secondTube e)) → ∀ x x',
        IsTurnClass ψ (θ.comap (f.restrictPreimage W)) (thinCircle r (firstTube e)) x →
        IsTurnClass ψ (θ.inv.comap (f.restrictPreimage W)) (thinCircle r (secondTube e)) x' →
          ∃ n, twistedForm (hW.preimage f.continuous) rfl x x' = 2 * n ∧ IsUnit (ψ n) := by
  filter_upwards [exists_wall he hi, boundary_ne_smul_parallel he hi] with r h1 h2 hT hT' x x'
    ⟨K, m, y, hK, hm, hx⟩ ⟨K', m', y', hK', hm', hx'⟩
  obtain rfl : K' = (hT'.offSurface hφ).comp modelTurn :=
    ContinuousMap.ext fun q => Subtype.ext (hK' q)
  obtain ⟨M', F, h, E⟩ := hT.isCircleTube.exists_surgery
  obtain ⟨S, -, -⟩ := exists_carriedSystem E hT hφ hθ
  have hc : ∀ z, f z ∈ W → z ∉ circleCore _ := fun z hz => hT.notMem_core hφ hz
  obtain ⟨v, hv, hxv⟩ := S.exists_isHalf E hK S.comap_incl S.isTurn hx
  have hi' : S.twist.inv.comap S.incl = θ.inv.comap (f.restrictPreimage W) :=
    congrArg EdgeTwist.inv S.comap_incl
  refine ⟨twistedForm (hW.preimage S.map.continuous) rfl v (pushAlong hi' 2 x'), ?_,
    by_contra fun hn => ?_⟩
  · refine (S.twistedForm_pushAlong E hW hc S.comap_incl hi' rfl rfl x x').symm.trans ?_
    rw [hxv, map_smul, LinearMap.smul_apply, smul_eq_mul]
  obtain ⟨J, hJ, hnJ⟩ := exists_max_ideal_of_mem_nonunits hn
  let _ := Ideal.Quotient.field J
  let χ : R →+* A ⧸ J := (Ideal.Quotient.mk J).comp ψ
  have hχ : ∀ a, ψ a = 1 → χ a = 1 := fun a ha =>
    (congrArg (Ideal.Quotient.mk J) ha).trans (map_one _)
  have hχ2 : χ 2 = 0 := (congrArg (Ideal.Quotient.mk J) hψ).trans (map_zero _)
  have h3 := hT'.val_eq_one hφ hθ hχ2
  have hA : IsCompact (crossTorus r e) :=
    isCompact_range (hT'.isCircleTube.isLocalDiffeomorph.contMDiff.continuous.comp (by
      have := continuous_turnVector
      fun_prop))
  have hAT : crossTorus r e ⊆ Subtype.val '' range (hT'.offSurface hφ) := by
    rintro _ ⟨p, rfl⟩
    exact ⟨_, ⟨⟨(_, p.2), (turnPart_smul _ _).trans_ne (smul_ne_zero two_ne_zero
      ((turnPart_turnVector p.1).trans_ne (Circle.coe_ne_zero _)))⟩, rfl⟩, rfl⟩
  obtain ⟨a, ha, hab⟩ := S.exists_boundary_eq_of_twistedForm_eq_zero E hW hc hφ hθ hT' hχ2
    hx.boundary_eq (hχ m hm) hv hx' (hχ m' hm') hi' (Ideal.Quotient.eq_zero_iff_mem.2 hnJ) hA hAT
    fun δ hδ hδ' s => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective s
      obtain ⟨_, _, -, -, -, -, h1⟩ := h1
      obtain ⟨_, _, -, -, -, -, h1⟩ := h1 δ hδ hδ'
      exact (h1 t).1
  refine h2 (A ⧸ J) _ _ _ (K.curry 0) 1 1 a (hT'.map_mem_iff hφ) hK' h3.1 h3.2 one_pos le_rfl
    (fun s => (hK (0, s)).trans ?_) one_ne_zero ha (hab.trans (one_smul _ _).symm)
  simp

end Carried

end HandleCalculus.Gompf
