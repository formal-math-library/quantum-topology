import Canon.Bordism.Ends
import Canon.Bordism.Morse
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Analysis.SaddleSublevel
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Covering.SublevelPotential
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteGauge.SimplyConnectedTransport
import Canon.Lemmas.SingularCohomology.One

/-!
# Bordisms without handles of index zero and one over the incoming end

Let an adapted Morse function on a bordism have all indices at least two.  Then a potential of a
path transport on the incoming end extends uniquely to the bordism.  So two points of the incoming
end joined in the bordism are joined in it, every point of the bordism is joined to it, and the
first cohomology of the bordism restricts injectively to it.

## Main results

* `FurtherProofs.DInvariant.BordismB.AdaptedMorseFunction.exists_isPotentialOn_univ`
* `FurtherProofs.DInvariant.BordismB.AdaptedMorseFunction.exists_joined_inEnd`,
  `FurtherProofs.DInvariant.BordismB.AdaptedMorseFunction.joined_of_joined_inEnd`
* `FurtherProofs.DInvariant.BordismB.AdaptedMorseFunction.subsingleton_singularCohomologyB_one`
-/

open scoped Manifold ContDiff Topology

open Set Filter Manifold AlgebraicTopology SingularSimplex SingularCochain

noncomputable section

namespace FurtherProofs.DInvariant.BordismB.AdaptedMorseFunction

open _root_.BordismB

open FurtherProofs.DInvariant

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}

/-- The part of an open collar with parameter less than `ε` over an open set is open. -/
private theorem isOpen_collar_image {L : ClosedOrientedManifold m}
    {c : EuclideanHalfSpace 1 × L.carrier → W.carrier} (hc : Topology.IsOpenEmbedding c) (ε : ℝ)
    {P : Set L.carrier} (hP : IsOpen P) :
    IsOpen (c '' ({t | halfLineCoord t < ε} ×ˢ P)) :=
  hc.isOpenMap _ ((isOpen_lt continuous_halfLineCoord continuous_const).prod hP)

/-- In a collar small neighbourhoods of a point of the end contain a product. -/
private theorem exists_collar_product {L : ClosedOrientedManifold m}
    {c : EuclideanHalfSpace 1 × L.carrier → W.carrier} (hc : Continuous c)
    (y : L.carrier) {U : Set W.carrier} (hU : U ∈ 𝓝 (c (halfLineMk 0, y))) :
    ∃ (ε : ℝ) (P : Set L.carrier), 0 < ε ∧ IsOpen P ∧ y ∈ P ∧ IsPathConnected P ∧
      c '' ({t | halfLineCoord t < ε} ×ˢ P) ⊆ U := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin m)) L.carrier
  have hpre : ∀ᶠ q in 𝓝 ((0 : ℝ), y), c (halfLineMk q.1, q.2) ∈ U :=
    ((hc.comp ((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd)).continuousAt
      (x := ((0 : ℝ), y))).eventually hU
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hpre
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 hA
  obtain ⟨P, hPo, hyP, hPB, hPc⟩ := PathTransport.exists_isOpen_isPathConnected hB
  refine ⟨ε, P, hε, hPo, hyP, hPc, ?_⟩
  rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
  have h := hAB (mk_mem_prod (hεA (show halfLineCoord t ∈ Metric.ball (0 : ℝ) ε from by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (halfLineCoord_nonneg t)]
    exact ht)) (hPB (show z ∈ P from hz)))
  change c (halfLineMk (halfLineCoord t), z) ∈ U at h
  rwa [show halfLineMk (halfLineCoord t) = t from halfLineMk_coord t] at h

/-- Near a point of the incoming end the points of that end form small path-connected sets. -/
theorem exists_isPathConnected_inter_zero (F : AdaptedMorseFunction W) {x : W.carrier}
    (hx : F.toFun x = 0) {U : Set W.carrier} (hU : U ∈ 𝓝 x) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsPathConnected (V ∩ F.toFun ⁻¹' {0}) := by
  obtain ⟨y, rfl⟩ : x ∈ range W.inEnd := by
    rw [show range W.inEnd = W.inCollar '' {p | p.1.1 0 = 0} from W.image_inCollar_zero.symm,
      ← F.preimage_zero]
    exact hx
  obtain ⟨ε, P, hε, hPo, hyP, hPc, hsub⟩ := exists_collar_product W.continuous_inCollar y hU
  refine ⟨_, isOpen_collar_image W.isOpenEmbedding_inCollar ε hPo,
    ⟨(halfLineMk 0, y), ⟨by simpa using hε, hyP⟩, rfl⟩, hsub, ?_⟩
  convert hPc.image W.inEnd.continuous using 1
  rw [F.preimage_zero]
  ext w
  constructor
  · rintro ⟨⟨⟨t, z⟩, ⟨-, hz⟩, rfl⟩, ⟨q, hq, he⟩⟩
    obtain rfl := W.injective_inCollar he
    obtain rfl : t = halfLineMk 0 := (halfLine_coord_eq_zero_iff t).1 hq
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨(halfLineMk 0, z), ⟨by simpa using hε, hz⟩, rfl⟩,
      ⟨(halfLineMk 0, z), (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩⟩

variable (F : AdaptedMorseFunction W)
  (hind : ∀ x, IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x →
    2 ≤ morseIndexB (𝓡∂ (m + 1)) F.toFun x)

include hind in
/-- Away from the incoming end the points of smaller value form, near every point, small
path-connected sets. -/
theorem exists_isPathConnected_sublevel {x : W.carrier} (hx : 0 < F.toFun x)
    {U : Set W.carrier} (hU : U ∈ 𝓝 x) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsPathConnected (V ∩ {y | F.toFun y < F.toFun x}) := by
  by_cases h1 : F.toFun x = 1
  · -- the outgoing end
    rw [h1]
    obtain ⟨y, rfl⟩ : x ∈ range W.outEnd := by
      rw [show range W.outEnd = W.outCollar '' {p | p.1.1 0 = 0} from W.image_outCollar_zero.symm,
        ← F.preimage_one]
      exact h1
    obtain ⟨ε, P, hε, hPo, hyP, hPc, hsub⟩ := exists_collar_product W.continuous_outCollar y hU
    refine ⟨_, isOpen_collar_image W.isOpenEmbedding_outCollar ε hPo,
      ⟨(halfLineMk 0, y), ⟨by simpa using hε, hyP⟩, rfl⟩, hsub, ?_⟩
    have hc : IsPathConnected ((fun q : ℝ × N.carrier => W.outCollar (halfLineMk q.1, q.2)) ''
        (Ioo 0 ε ×ˢ P)) :=
      (((convex_Ioo _ _).isPathConnected (nonempty_Ioo.2 hε)).prod hPc).image
        (W.continuous_outCollar.comp
          ((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd))
    convert hc using 1
    ext w
    constructor
    · rintro ⟨⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩, hlt⟩
      refine ⟨(halfLineCoord t, z), ⟨⟨(halfLineCoord_nonneg t).lt_of_ne fun he =>
        (show F.toFun _ < 1 from hlt).ne ?_, ht⟩,
        hz⟩, congrArg (fun s => W.outCollar (s, z)) (halfLineMk_coord t)⟩
      have h : W.outCollar (t, z) ∈ F.toFun ⁻¹' {1} := by
        rw [F.preimage_one]
        exact ⟨(t, z), he.symm, rfl⟩
      exact h
    · rintro ⟨⟨s, z⟩, ⟨⟨hs0, hsε⟩, hz⟩, rfl⟩
      have hs : halfLineCoord (halfLineMk s) = s := halfLineCoord_mk_of_nonneg hs0.le
      refine ⟨⟨(halfLineMk s, z), ⟨by show halfLineCoord _ < ε; rwa [hs], hz⟩, rfl⟩,
        (F.mem_Icc _).2.lt_of_ne fun he => hs0.ne' ?_⟩
      obtain ⟨q, hq, hqe⟩ := F.preimage_one.subset (show _ ∈ F.toFun ⁻¹' {1} from he)
      obtain rfl := W.injective_outCollar hqe
      exact hs.symm.trans hq
  -- an interior point
  have hint : (𝓡∂ (m + 1)).IsInteriorPoint x := by
    refine ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hb => ?_
    have hb' : x ∈ (𝓡∂ (m + 1)).boundary W.carrier := hb
    rw [W.boundary_eq, ← F.preimage_zero, ← F.preimage_one] at hb'
    exact hb'.elim (fun h => hx.ne' h) h1
  set e := interiorChartAt (𝓡∂ (m + 1)) x
  have hxe : x ∈ e.source := mem_interiorChartAt_source_self hint
  set g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := F.toFun ∘ (extChartAt (𝓡∂ (m + 1)) x).symm
  set p := extChartAt (𝓡∂ (m + 1)) x x
  have hgp : g p = F.toFun x :=
    congrArg F.toFun ((extChartAt (𝓡∂ (m + 1)) x).left_inv (mem_extChartAt_source x))
  have hg : ContDiffAt ℝ 2 g p :=
    (contDiffAt_comp_extChartAt_symm (F.contMDiff_toFun x) hint).of_le (by norm_cast)
  have hfd : fderivWithin ℝ g (range (𝓡∂ (m + 1))) p = fderiv ℝ g p :=
    fderivWithin_of_mem_nhds (range_mem_nhds_of_isInteriorPoint hint)
  have hN : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 p := by
    refine inter_mem (e.open_target.mem_nhds (e.map_source hxe))
      ((e.continuousAt_symm (e.map_source hxe)).preimage_mem_nhds ?_)
    show U ∈ 𝓝 (e.symm (e x))
    rwa [e.left_inv hxe]
  obtain ⟨V, hVo, hpV, hVsub, hVc⟩ : ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ e.target ∩ e.symm ⁻¹' U ∧
      IsPathConnected (V ∩ {z | g z < g p}) := by
    by_cases hcrit : IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x
    · obtain ⟨-, -, hnd⟩ := F.nondegenerate x hcrit
      have hH : chartHessianB (𝓡∂ (m + 1)) F.toFun x = fderiv ℝ (fderiv ℝ g) p :=
        chartHessian_eq_of_eventuallyEq hg EventuallyEq.rfl
      rw [hH] at hnd
      refine exists_isPathConnected_sublevel_of_saddle hg
        (hfd ▸ (isCriticalPoint_iff_fderivWithin.1 hcrit).2.2)
        ((injective_iff_map_eq_zero _).2 fun u hu => by_contra fun hne =>
          (hnd u hne).elim fun v hv => hv (DFunLike.congr_fun hu v)) ?_ hN
      have h2 := hind x hcrit
      rw [morseIndex_eq_sSup_of_isInteriorPoint F.toFun hint, hH] at h2
      obtain ⟨n, ⟨-, Vn, rfl, hV⟩, hn⟩ : ∃ n ∈ {n : ℕ | n ≤ Module.finrank ℝ
          (EuclideanSpace ℝ (Fin (m + 1))) ∧ ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))),
          Module.finrank ℝ V = n ∧ ∀ v ∈ V, v ≠ 0 → fderiv ℝ (fderiv ℝ g) p v v < 0},
          2 ≤ n :=
        ⟨_, Nat.sSup_mem (⟨0, Nat.zero_le _, ⊥, finrank_bot ℝ _, fun v hv hne =>
          (hne (Submodule.mem_bot ℝ |>.1 hv)).elim⟩) ⟨_, fun k hk => hk.1⟩, h2⟩
      exact ⟨Vn, hn, hV⟩
    · refine exists_isPathConnected_sublevel_of_regular (hg.of_le one_le_two) (fun h0 => hcrit
        (isCriticalPoint_iff_fderivWithin.2 ⟨F.contMDiff_toFun.continuous.continuousAt,
          (hg.differentiableAt two_ne_zero).differentiableWithinAt, hfd.trans h0⟩)) hN
  refine ⟨e.symm '' V, e.symm.isOpen_image_of_subset_source hVo fun z hz => (hVsub hz).1,
    ⟨p, hpV, e.left_inv hxe⟩, image_subset_iff.2 fun z hz => (hVsub hz).2, ?_⟩
  convert hVc.image' (e.continuousOn_symm.mono fun z hz => (hVsub hz.1).1) using 1
  ext w
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hlt⟩
    exact ⟨z, ⟨hz, hlt.trans_eq hgp.symm⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hlt⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, (show g z < g p from hlt).trans_eq hgp⟩

include hind in
/-- **Potentials extend uniquely from the incoming end.** -/
theorem exists_isPotentialOn_univ {G : Type*} [Group G] (τ : PathTransport W.carrier G)
    (ψ : M.carrier → G)
    (hψ : ∀ (a b : M.carrier) (γ : Path a b),
      τ.toFun (γ.map W.inEnd.continuous) = (ψ a)⁻¹ * ψ b) :
    ∃ u : W.carrier → G, (∀ y, u (W.inEnd y) = ψ y) ∧ τ.IsPotentialOn univ u := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (m + 1)) W.carrier
  have he : Topology.IsClosedEmbedding W.inEnd := W.isClosedEmbedding_inCollar_zero
  have hA : F.toFun ⁻¹' {0} = range W.inEnd :=
    F.preimage_zero.trans W.image_inCollar_zero
  obtain ⟨u, hu, hpot⟩ := PathTransport.exists_isPotentialOn_univ_of_sublevel
    (fun x => PathTransport.exists_isPotentialOn_of_semilocallySimplyConnected
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ (m + 1)) W.carrier) τ x)
    F.contMDiff_toFun.continuous (fun x => (F.mem_Icc x).1)
    (fun x hx U hU => F.exists_isPathConnected_sublevel hind hx hU)
    (fun x hx U hU => F.exists_isPathConnected_inter_zero hx hU)
    (ψ := Function.extend W.inEnd ψ 1) fun y _ => ⟨univ, univ_mem, fun a b γ hγ => by
      have hγ' : ∀ t, γ t ∈ range W.inEnd := fun t => hA ▸ (hγ t).2
      choose q hq using hγ'
      have hqc : Continuous q :=
        he.isEmbedding.continuous_iff.2 (by simpa [Function.comp_def, hq] using γ.continuous)
      obtain ⟨a', rfl⟩ : ∃ a', W.inEnd a' = a := ⟨q 0, (hq 0).trans γ.source⟩
      obtain ⟨b', rfl⟩ : ∃ b', W.inEnd b' = b := ⟨q 1, (hq 1).trans γ.target⟩
      let δ : Path a' b' :=
        { toFun := q
          continuous_toFun := hqc
          source' := he.injective ((hq 0).trans γ.source)
          target' := he.injective ((hq 1).trans γ.target) }
      rw [he.injective.extend_apply, he.injective.extend_apply, ← hψ a' b' δ]
      exact congrArg τ.toFun (Path.ext (funext fun t => (hq t).symm))⟩
  exact ⟨u, fun y => (hu (hA.symm ▸ mem_range_self y)).trans (he.injective.extend_apply _ _ _),
    hpot⟩

include hind in
/-- Potentials on the bordism which agree on the incoming end are equal. -/
theorem isPotentialOn_univ_unique {G : Type*} [Group G] {τ : PathTransport W.carrier G}
    {u u' : W.carrier → G} (hu : τ.IsPotentialOn univ u) (hu' : τ.IsPotentialOn univ u')
    (h : ∀ y, u (W.inEnd y) = u' (W.inEnd y)) : u = u' := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (m + 1)) W.carrier
  funext x
  refine PathTransport.eqOn_of_sublevel F.contMDiff_toFun.continuous (fun y => (F.mem_Icc y).1)
    (fun y hy U hU => F.exists_isPathConnected_sublevel hind hy hU)
    (t := 1) (fun y _ => ⟨univ, univ_mem, hu⟩) (fun y _ => ⟨univ, univ_mem, hu'⟩)
    (fun y hy => ?_) (F.mem_Icc x).2
  rw [F.preimage_zero, W.image_inCollar_zero] at hy
  obtain ⟨z, rfl⟩ := hy
  exact h z

include hind in
/-- **Every point is joined to the incoming end.** -/
theorem exists_joined_inEnd (x : W.carrier) : ∃ y, Joined (W.inEnd y) x := by
  classical
  by_contra! hno
  let u : W.carrier → Multiplicative ℤ := fun z =>
    if Joined x z then Multiplicative.ofAdd 1 else 1
  have hu : (PathTransport.trivial W.carrier (Multiplicative ℤ)).IsPotentialOn univ u :=
    fun a b γ _ => by
      have : Joined x a ↔ Joined x b := ⟨fun h => h.trans ⟨γ⟩, fun h => h.trans ⟨γ.symm⟩⟩
      by_cases hb : Joined x b <;> simp [u, this, hb]
  have h := congrFun (F.isPotentialOn_univ_unique hind hu
    (u' := 1) (fun a b γ _ => by simp) fun y => if_neg fun h => hno y h.symm) x
  simp [u, Joined.refl] at h

include hind in
/-- **Points of the incoming end joined in the bordism are joined in it.** -/
theorem joined_of_joined_inEnd {y y' : M.carrier} (h : Joined (W.inEnd y) (W.inEnd y')) :
    Joined y y' := by
  classical
  by_contra hno
  obtain ⟨u, hu, hpot⟩ := F.exists_isPotentialOn_univ hind
    (PathTransport.trivial W.carrier (Multiplicative ℤ))
    (fun z => if Joined y z then Multiplicative.ofAdd 1 else 1) fun a b γ => by
      have : Joined y a ↔ Joined y b := ⟨fun h => h.trans ⟨γ⟩, fun h => h.trans ⟨γ.symm⟩⟩
      by_cases hb : Joined y b <;> simp [this, hb]
  have h' := hpot h.somePath fun _ => mem_univ _
  rw [PathTransport.trivial_toFun, hu, hu, if_pos (Joined.refl y), if_neg hno] at h'
  simp at h'

include hind in
/-- **The first cohomology restricts injectively to the incoming end.** -/
theorem subsingleton_singularCohomologyB_one {R : Type} [CommRing R] {A : Type} [AddCommGroup A]
    [Module R A] [Subsingleton (singularCohomologyB R M.carrier A 1)] :
    Subsingleton (singularCohomologyB R W.carrier A 1) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  have hφ : (φ : singularCochain W.carrier A 1) ∈ oneCocycles W.carrier A :=
    (mem_oneCocyclesSubmodule R).1 ((singularCocycles_one_eq R W.carrier A).le φ.2)
  let τ : PathTransport W.carrier (Multiplicative A) :=
    { toFun := fun γ => Multiplicative.ofAdd ((φ : singularCochain W.carrier A 1) (ofPath γ))
      map_trans := fun γ γ' => congrArg Multiplicative.ofAdd (map_ofPath_trans hφ γ γ')
      map_homotopic := fun h => congrArg Multiplicative.ofAdd (map_ofPath_eq_of_homotopic hφ h) }
  have h0 : singularCohomologyB.map R A 1 W.inEnd (Submodule.Quotient.mk φ) = 0 :=
    Subsingleton.elim _ _
  obtain ⟨ψ, hψ⟩ := (singularCoboundaries_one_eq R M.carrier A).le
    (singularCohomologyB.mk_eq_zero_iff.1 h0)
  obtain ⟨u, -, hpot⟩ := F.exists_isPotentialOn_univ hind τ
    (fun y => Multiplicative.ofAdd (ψ (vertexAt y))) fun a b γ => by
      have e := hψ (ofPath γ)
      rw [δ_zero_ofPath, δ_one_ofPath] at e
      change singularCochainMap R A 1 W.inEnd φ (ofPath γ) = _ at e
      rw [singularCochainMap_apply, toSSet_map_ofPath] at e
      show Multiplicative.ofAdd _ = _
      rw [e, ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub]
  refine singularCohomologyB.mk_eq_zero_iff.2 ((singularCoboundaries_one_eq R W.carrier A).ge
    ⟨fun v => Multiplicative.toAdd (u (TopCat.toSSetObj₀Equiv (X := TopCat.of W.carrier) v)),
      fun e => ?_⟩)
  obtain ⟨a, b, γ, rfl⟩ : ∃ a b, ∃ γ : Path a b, ofPath γ = e :=
    ⟨_, _, edgePath e, ofPath_edgePath e⟩
  have h := congrArg Multiplicative.toAdd (hpot γ fun _ => mem_univ _)
  rw [δ_zero_ofPath, δ_one_ofPath]
  have hv : ∀ c : W.carrier, TopCat.toSSetObj₀Equiv (X := TopCat.of W.carrier) (vertexAt c) = c :=
    fun c => vertexAt_injective (vertexAt_toSSetObj₀Equiv _)
  simpa [τ, hv, neg_add_eq_sub] using h

end FurtherProofs.DInvariant.BordismB.AdaptedMorseFunction
