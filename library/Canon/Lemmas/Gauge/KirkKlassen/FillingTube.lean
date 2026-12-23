/-
The tube of the new knot in a Dehn filling of a knot exterior.
-/
import Canon.GukovManolescu.KnotSurgery
import Canon.Knot.PeripheralPair
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.TubeChange
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Lemmas.Manifold3.OrientedSurgeryLink

/-!
# The filling torus of a surgery on a knot as a tube

Let `ψ` exhibit `(M, oM)` as the surgery `S³_{-p/q}(K)` and let `T` be a zero-framed tube of `K`
that preserves orientation, with meridian `m` and reversed parallel `l`.  The filling solid torus
is an orientation-preserving tube `T'` of a knot in `M`.  The group of its exterior maps to that
of the exterior of `T`, compatibly with the maps to the group of `M` up to one path, so that its
meridian goes to `m ^ p * l ^ q` and its reversed parallel to `m ^ r * l ^ s` for some integers
with `p * s - q * r = 1`.

## Main result

* `Gauge.exists_fillingTube`.
-/

open scoped Manifold ContDiff

open Set FundamentalGroup

noncomputable section

namespace Gauge

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The rearrangement of the words in the peripheral subgroup. -/
theorem filling_word {G : Type*} [Group G] {m L : G} (hc : Commute m L) (p q r s k : ℤ) :
    m ^ (p + q * k) * (L⁻¹ * m ^ k) ^ (-q) = m ^ p * L ^ q ∧
      m ^ r * (L⁻¹ * m ^ k) ^ (-s) = m ^ (r - s * k) * L ^ s := by
  have h : ∀ a b : ℤ, m ^ a * (L⁻¹ * m ^ k) ^ (-b) = m ^ (a - b * k) * L ^ b := fun a b => by
    rw [((hc.symm.inv_left).zpow_right k).mul_zpow, inv_zpow', neg_neg, ← zpow_mul, ← mul_assoc,
      (hc.zpow_zpow a b).eq, mul_assoc, ← zpow_add, (hc.zpow_zpow _ b).symm.eq,
      show a + k * -b = a - b * k by ring]
  refine ⟨?_, h r s⟩
  rw [h, add_sub_cancel_right]

set_option maxHeartbeats 400000 in
/-- **The filling torus as a tube.**  The new solid torus of the surgery `S³_{-p/q}(K)` is an
orientation-preserving tube of a knot in the result; a homomorphism from the group of its exterior
to that of the exterior of a zero-framed tube `T` of `K` commutes with the maps to the group of the
result, up to one path, and sends meridian and reversed parallel to `m ^ p * l ^ q` and
`m ^ r * l ^ s`, where `p * s - q * r = 1`. -/
theorem exists_fillingTube (T : Knot.Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hT₀ : T.IsZeroFramed)
    (x₀ : T.exterior)
    (m l : Path x₀ x₀)
    (hm : ∀ u : unitInterval, (m u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (0, Complex.exp (2 * Real.pi * (u : ℝ) * Complex.I)))
    (hl : ∀ u : unitInterval, (l u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (-(2 * Real.pi * (u : ℝ)), 1))
    (p q : ℤ) {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (oM : Manifold.Orientation (𝓡 3) M) (ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (hψ : GukovManolescu.IsKnotSurgery K p (-q) oM ψ)
    (j : C(T.exterior, M)) (hj : ∀ x, j x = ψ x) :
    ∃ (K' : Knot.Link (𝓡 3) M 1) (T' : Knot.Tube K') (x' : T'.exterior) (m' l' : Path x' x')
      (γ : Path (x' : M) (j x₀))
      (Θ : FundamentalGroup T'.exterior x' →* FundamentalGroup T.exterior x₀) (r s : ℤ),
      T'.PreservesOrientation oM ∧ (x' : M) = T' 0 (0, 1) ∧
      (∀ u : unitInterval, (m' u : M) = T' 0 (0, Complex.exp (2 * Real.pi * (u : ℝ) * Complex.I))) ∧
      (∀ u : unitInterval, (l' u : M) = T' 0 (-(2 * Real.pi * (u : ℝ)), 1)) ∧
      p * s - q * r = 1 ∧
      Θ (fromPath (Path.Homotopic.Quotient.mk m')) =
        fromPath (Path.Homotopic.Quotient.mk m) ^ p * fromPath (Path.Homotopic.Quotient.mk l) ^ q ∧
      Θ (fromPath (Path.Homotopic.Quotient.mk l')) =
        fromPath (Path.Homotopic.Quotient.mk m) ^ r * fromPath (Path.Homotopic.Quotient.mk l) ^ s ∧
      ∀ a, fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(T'.exterior, M)) x' a) =
        FundamentalGroup.map j x₀ (Θ a) := by
  obtain ⟨U, -, hU, h, r₀, s₀, hemb, -, -, hhs, hho, hcov, hdet, hglue, hinj', -⟩ := hψ
  set k := (U.corePair 0).sphereLinkingNumber 0 1 with hk
  let e : K.complement → M := fun y => ψ y
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x) :=
    fun i x => Manifold.Orientation.PreservesAt.bijective_mfderiv (hho i x)
  have hhc : ∀ i, Continuous (h i) := fun i => (hhs i).continuous
  obtain ⟨K', T', hT'⟩ :=
    Manifold3.SurgeryData.exists_tube (e := e) hemb.isEmbedding hhs hbh hdet hglue
  -- The complement of the new core is the image of the complement of the knot.
  have hrange : range e = (K'.complement : Set M) := by
    refine Set.Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨y, rfl⟩
      rw [SetLike.mem_coe, K'.mem_complement]
      intro i t hit
      exact Manifold3.SurgeryData.core_notMem_range hemb.isEmbedding.isInducing hhc hglue i t
        ⟨y, hit.symm.trans ((T'.core i t).symm.trans (hT' i _))⟩
    · rcases (hcov.symm ▸ mem_univ z : z ∈ range e ∪ ⋃ i, range (h i)) with hz' | hz'
      · exact hz'
      obtain ⟨i, ⟨t, w⟩, rfl⟩ := mem_iUnion.1 hz'
      refine Manifold3.SurgeryData.apply_mem_range hglue i t fun hw => ?_
      rw [SetLike.mem_coe, K'.mem_complement] at hz
      exact hz i t (by rw [hw, ← T'.core i t, hT'])
  let eh : K.complement ≃ₜ K'.complement :=
    hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  let ec : C(K.complement, K'.complement) := (eh : C(K.complement, K'.complement))
  have hec : ∀ y, (ec y : M) = e y := fun y => rfl
  -- The value on the loops of the boundary torus of `U`.
  have hval : ∀ (y : K.complement) (t θ : ℝ),
      (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = U 0 ((-q : ℤ) * θ + (s₀ 0 : ℝ) * t,
        Complex.exp (((((p - -q * k : ℤ) : ℝ) * θ + (r₀ 0 : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = T' 0 (t, Complex.exp ((θ : ℂ) * Complex.I)) := fun y t θ hy => by
    refine (hglue 0 y t 0 θ (by rw [hy]; simp)).trans ?_
    simp [hT']
  set y₀ := U.basePoint 0
  have hy₀ : e y₀ = T' 0 (0, 1) := by
    rw [hval y₀ 0 0 (by simp [y₀, Knot.Tube.basePoint])]
    simp
  have hx'mem : (ec y₀ : M) ∈ T'.exterior := by
    rw [Knot.Tube.exterior, mem_compl_iff, hec, hy₀, T'.apply_mem_openTube_iff]
    simp
  let x' : T'.exterior := ⟨(ec y₀ : M), hx'mem⟩
  have hbd : ∀ (t : ℝ) (w : ℂ), ‖w‖ = 1 → T' 0 (t, w) ∈ T'.exterior := fun t w hw => by
    rw [Knot.Tube.exterior, mem_compl_iff, T'.apply_mem_openTube_iff, hw]
    exact lt_irrefl 1
  have hexp : ∀ u : unitInterval, ‖Complex.exp (2 * Real.pi * (u : ℝ) * Complex.I)‖ = 1 :=
    fun u => by simp [Complex.norm_exp]
  let m' : Path x' x' :=
    { toFun := fun u => ⟨_, hbd 0 _ (hexp u)⟩
      continuous_toFun := ((T'.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext (by simp [x', hec, hy₀])
      target' := Subtype.ext (by simp [x', hec, hy₀, Complex.exp_two_pi_mul_I]) }
  have hperT' : T' 0 (-(2 * Real.pi * (1 : ℝ)), 1) = T' 0 (0, 1) := by
    have := T'.periodic 0 (-(2 * Real.pi)) 1
    rw [neg_add_cancel] at this
    rw [mul_one, this]
  let l' : Path x' x' :=
    { toFun := fun u => ⟨_, hbd (-(2 * Real.pi * (u : ℝ))) 1 norm_one⟩
      continuous_toFun := ((T'.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext (by simp [x', hec, hy₀])
      target' := Subtype.ext (by simpa [x', hec, hy₀] using hperT') }
  -- One path of the knot complement compares the two tubes of the knot.
  have hmapinv : ∀ (L : Path x₀ x₀),
      fromPath (Path.Homotopic.Quotient.mk (L.map T.exteriorInclusion.continuous).symm) =
        (FundamentalGroup.map T.exteriorInclusion x₀
          (fromPath (Path.Homotopic.Quotient.mk L)))⁻¹ := fun L => rfl
  obtain ⟨γ, hγm, hγl⟩ := T.exists_path_meridian_parallel_sphere U hT hU 0
    (T.isZeroFramed_iff_forall_hasFraming_zero.1 hT₀ 0)
    ((U.hasFraming_iff_corePair hU 0 k).2 hk.symm)
    (m.map T.exteriorInclusion.continuous) (l.map T.exteriorInclusion.continuous).symm
    (U.torusLoop 0 1 0) (U.torusLoop 0 0 1) hm
    (fun u => by
      show (l (unitInterval.symm u) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
      rw [hl, unitInterval.coe_symm_eq, ← T.periodic 0 (-(2 * Real.pi * (1 - (u : ℝ)))) 1]
      congr 2
      ring)
    (fun u => by simp [Knot.Tube.torusLoop]) (fun u => by simp [Knot.Tube.torusLoop])
  rw [sub_zero, hmapinv] at hγl
  set μ := FundamentalGroup.map T.exteriorInclusion x₀ (fromPath (Path.Homotopic.Quotient.mk m))
  set L := FundamentalGroup.map T.exteriorInclusion x₀ (fromPath (Path.Homotopic.Quotient.mk l))
  have hγl' : fundamentalGroupMulEquivOfPath γ
      (fromPath (Path.Homotopic.Quotient.mk (U.torusLoop 0 0 1))) = L⁻¹ * μ ^ k := hγl
  have hγm' : fundamentalGroupMulEquivOfPath γ
      (fromPath (Path.Homotopic.Quotient.mk (U.torusLoop 0 1 0))) = μ := hγm
  have hcomm : Commute μ L := by
    have h1 := (U.torus_commute 0 (U.torusLoop 0) (fun _ _ _ => rfl) 1 0 0 1).map
      (fundamentalGroupMulEquivOfPath γ)
    rw [hγm', hγl'] at h1
    have h2 := h1.mul_right ((Commute.refl μ).zpow_right k).inv_right
    rw [mul_inv_cancel_right] at h2
    exact Commute.inv_right_iff.1 h2
  let γE := fundamentalGroupMulEquivOfPath γ
  have hslope : ∀ a b : ℤ, γE (fromPath (Path.Homotopic.Quotient.mk (U.torusLoop 0 a b))) =
      μ ^ a * (L⁻¹ * μ ^ k) ^ b := fun a b => by
    rw [U.torus_eq_zpow_mul_zpow 0 (U.torusLoop 0) (fun _ _ _ => rfl) a b, map_mul, map_zpow,
      map_zpow]
    show fundamentalGroupMulEquivOfPath γ _ ^ a * _ = _
    rw [hγm', hγl']
  let E : FundamentalGroup K.complement y₀ ≃* FundamentalGroup K'.complement (ec y₀) :=
    MulEquiv.ofBijective (FundamentalGroup.map ec y₀)
      (FundamentalGroup.map_homeomorph_bijective eh y₀)
  let J : FundamentalGroup T.exterior x₀ ≃*
      FundamentalGroup K.complement (T.exteriorInclusion x₀) :=
    MulEquiv.ofBijective (FundamentalGroup.map T.exteriorInclusion x₀)
      (FundamentalGroup.map_bijective_of_homotopyEquiv T.exteriorHomotopyEquiv x₀)
  let Θ : FundamentalGroup T'.exterior x' →* FundamentalGroup T.exterior x₀ :=
    ((J.symm.toMonoidHom.comp γE.toMonoidHom).comp E.symm.toMonoidHom).comp
      (FundamentalGroup.map T'.exteriorInclusion x')
  have hΘ : ∀ (P : Path x' x') (a b : ℤ),
      (∀ u, e (U.torusLoop 0 a b u) = (P u : M)) →
      FundamentalGroup.map T.exteriorInclusion x₀ (Θ (fromPath (Path.Homotopic.Quotient.mk P))) =
        μ ^ a * (L⁻¹ * μ ^ k) ^ b := fun P a b hP => by
    show J (J.symm _) = _
    rw [J.apply_symm_apply]
    show γE (E.symm _) = _
    rw [← hslope]
    congr 1
    rw [MulEquiv.symm_apply_eq]
    refine congrArg (fun Q : Path (ec y₀) (ec y₀) => fromPath (Path.Homotopic.Quotient.mk Q))
      (Path.ext (funext fun u => Subtype.ext ?_))
    exact (hP u).symm
  have hJinj : Function.Injective (FundamentalGroup.map T.exteriorInclusion x₀) := J.injective
  refine ⟨K', T', x', m', l', (γ.map (f := e) hemb.continuous).cast (by rw [← hec]) (hj x₀),
    Θ, -r₀ 0 - s₀ 0 * k, s₀ 0, fun i => (show h i = T' i from (funext (hT' i)).symm) ▸ hho i, hy₀, fun u => rfl, fun u => rfl, ?_, ?_, ?_,
    fun a => ?_⟩
  · have := hdet 0
    linear_combination this
  · refine hJinj ?_
    rw [hΘ m' (p - -q * k) (-q) fun u => ?_, map_mul, map_zpow, map_zpow,
      show p - -q * k = p + q * k by ring, (filling_word hcomm p q 0 0 k).1]
    refine (hval _ 0 (2 * Real.pi * (u : ℝ)) ?_).trans ?_
    · simp [Knot.Tube.torusLoop]
    · show _ = T' 0 (0, _)
      push_cast
      rfl
  · refine hJinj ?_
    rw [hΘ l' (-r₀ 0) (-s₀ 0) fun u => ?_, map_mul, map_zpow, map_zpow,
      (filling_word hcomm 0 0 (-r₀ 0) (s₀ 0) k).2]
    refine (hval _ (-(2 * Real.pi * (u : ℝ))) 0 ?_).trans ?_
    · simp only [Knot.Tube.torusLoop, Path.coe_mk_mk]
      congr 2
      · push_cast
        ring
      · push_cast
        ring_nf
    · show _ = T' 0 (-(2 * Real.pi * (u : ℝ)), 1)
      simp
  · -- Compatibility with the maps to the group of `M`.
    let eM : C(K.complement, M) := ⟨e, hemb.continuous⟩
    obtain rfl : j = eM.comp T.exteriorInclusion := ContinuousMap.ext hj
    rw [FundamentalGroup.map_comp_apply]
    show fundamentalGroupMulEquivOfPath (γ.map eM.continuous) _ =
      FundamentalGroup.map eM _ (J (J.symm (γE (E.symm _))))
    rw [J.apply_symm_apply, map_fundamentalGroupMulEquivOfPath]
    congr 1
    obtain ⟨z, hz⟩ := E.surjective (FundamentalGroup.map T'.exteriorInclusion x' a)
    refine Eq.trans ?_ (congrArg (FundamentalGroup.map eM y₀) (E.eq_symm_apply.2 hz))
    have h1 := congrArg
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(K'.complement, M)) (ec y₀))
      hz
    refine ((FundamentalGroup.map_comp_apply _ T'.exteriorInclusion x' a).trans h1.symm).trans ?_
    exact (FundamentalGroup.map_comp_apply _ ec y₀ z).symm

end Gauge
