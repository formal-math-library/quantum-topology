/-
The stable maps of genus zero near the fixed maps with one graph.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.AtBasic
import Canon.Lemmas.GromovWitten.VirtualClass.BranchPushforward
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.Atlas
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.DifferentPoints
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.FibreCount
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.ThomUnique

/-!
# The stable maps near the fixed maps with one graph

In genus zero the space of stable maps to the sphere is a compact orbifold, and the branch points
are coordinates near a map with different finite branch points.  The fixed maps over a fixed branch
divisor are the disjoint union of the fixed maps with one graph.  A class that lives at one of these
parts, and is near it the class of the branch divisor, counts the maps near this part with given
different branch points.  So its integral is not negative.  The sum of these integrals is the value
of the virtual class.

## Main results

* `GromovWitten.FixedMaps.exists_nonneg_integral_eq`.
-/

open AlgebraicTopology Filter Function GromovWitten.TorusKnotBrane OpenCochains Set
open StableMappingClass StableMappingClass.Moduli StableMappingClass.Recon Topology
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

open FormSpace in
/-- **The Thom class in the chart** is the class of the origin. -/
theorem FormSpace.map_atBasic_sub_originCochain_mem {m : ℕ} {j : Fin (m + 1 + 1)}
    {θ : relativeCocycles ℂ (HomotopyQuotient Unit (FormSpace (m + 1))) ℂ (offPoint j)
      (2 * (m + 1))} (hθ : Submodule.Quotient.mk θ = thomClass j)
    {f : C(Fin (m + 1) → ℂ, FormSpace (m + 1))} (hf : ∀ v, f v = chart j v) :
    singularCochainMap ℂ ℂ (2 * (m + 1)) f
      (singularCochainMap ℂ ℂ (2 * (m + 1)) (atBasic (FormSpace (m + 1))) θ.1) -
        originCochain (m + 1) ∈ relativeCoboundaries ℂ (Fin (m + 1) → ℂ) ℂ {0}ᶜ (2 * (m + 1)) := by
  let s : C(Fin (m + 1) → ℂ, FormPair (m + 1)) :=
    ⟨fun v => (chartForm j v, fun _ => NonzeroSeq.basic),
      (chartForm j).continuous.prodMk continuous_const⟩
  let F := (atBasic (FormSpace (m + 1))).comp f
  have hF (v : Fin (m + 1) → ℂ) : F v = toHomotopyQuotient (mk (s v).1, (s v).2) :=
    congrArg (fun x => toHomotopyQuotient (x, fun _ => NonzeroSeq.basic)) (hf v)
  have hF0 : MapsTo F ({0}ᶜ : Set (Fin (m + 1) → ℂ)) (offPoint j) := fun v hv =>
    hF v ▸ (toHomotopyQuotient_mem_offPoint j).2 ((chart_eq_point_iff j).not.2 hv)
  have hid : MapsTo (ContinuousMap.id (Fin (m + 1) → ℂ)) {0}ᶜ {0}ᶜ := fun _ h => h
  have h1 := (map_thomClass j (chartForm_succAbove j) hF hF0 hid).trans
    (LinearMap.congr_fun (relativeCohomology.map_id ..) _)
  rw [← hθ, relativeCohomology.map_mk] at h1
  rw [← LinearMap.comp_apply, ← singularCochainMap_comp]
  exact (relativeCohomology.mk_eq_mk_iff _ _).1 (h1.trans (Quotient.out_eq _).symm)

namespace FixedMaps

open FormSpace (finitePoints ofPoints)

/-- **The branch points are coordinates** in the charts of the space of the branch divisors. -/
theorem exists_branchForm_eq_chart {d r : ℕ} {hd : 0 < d} (hr : r + 2 = 2 * 0 + 2 * d)
    {chart : StableMap.Moduli 0 0 d → OrbifoldChart r (StableMap.Moduli 0 0 d)}
    (hchart : StableMap.Moduli.HasBranchCoordinates chart) {j : Fin (r + 1)} {b : Fin r → ℂ}
    (hb : Injective b) (hj : ofPoints (finitePoints b) ∈ range (FormSpace.chart j))
    {x : StableMap.Moduli 0 0 d} (hx : StableMap.Moduli.branchForm hd hr x =
      ofPoints (finitePoints b)) :
    ∃ O ∈ 𝓝 (0 : Fin r → ℂ), ∃ ψ : (Fin r → ℂ) → Fin r → ℂ, DifferentiableOn ℂ ψ O ∧ InjOn ψ O ∧
      ∀ v ∈ O, StableMap.Moduli.branchForm hd hr ((chart x).toFun v) =
        FormSpace.chart j (ψ v) := by
  obtain ⟨N, hN, y, hy, hyi, hy0, hyb⟩ :=
    hchart x b hb (congrArg Subtype.val (FormSpace.injective_ofPoints hx))
  obtain ⟨O, hO, R, hR, hRi, hRc⟩ := FormSpace.exists_chart_eq_ofPoints hb hj
  refine ⟨N ∩ y ⁻¹' O, inter_mem hN ((hy.differentiableAt hN).continuousAt (hy0.symm ▸ hO)), R ∘ y,
    hR.comp (hy.mono inter_subset_left) fun v hv => hv.2,
    hRi.comp (hyi.mono inter_subset_left) fun v hv => hv.2, fun v hv => ?_⟩
  exact (congrArg ofPoints (Subtype.ext (hyb v hv.1))).trans (hRc (y v) hv.2).symm

/-- **The maps near the fixed maps with one graph** count with a number that is not negative: the
integral of a class that lives at these maps and is near them the class of the branch divisor.  The
virtual class is the sum of these numbers. -/
theorem exists_nonneg_integral_eq {d r : ℕ} [CompactSpace (StableMap.SmallModuli 0 0 d)]
    [T2Space (StableMap.SmallModuli 0 0 d)] (hd : 0 < d) (hr : r + 2 = 2 * 0 + 2 * d) (hr0 : r ≠ 0)
    {chart : StableMap.Moduli 0 0 d → OrbifoldChart r (StableMap.Moduli 0 0 d)}
    (hM : IsOrbifoldAtlas StableMap.Moduli.cardAut chart)
    (hchart : StableMap.Moduli.HasBranchCoordinates chart) {j : Fin (r + 1)}
    {s : Finset (NumberedGraph 0 0 0 d)}
    (hs : (s : Set (NumberedGraph 0 0 0 d)).PairwiseDisjoint fun Γ => range (graphMap hd Γ.graph))
    (hU : ⋃ Γ ∈ s, range (graphMap hd Γ.graph) = branchMap hd hr ⁻¹' {.point j})
    {θ : singularCocyclesB ℂ (HomotopyQuotient Unit (FormSpace r)) ℂ (2 * r)}
    (hθ : θ.1 ∈ relativeCochains ℂ _ ℂ (FormSpace.offPoint j) (2 * r))
    (hθj : ComplexCohomology.of (2 * r) (Submodule.Quotient.mk θ) = pointClass j)
    {y : NumberedGraph 0 0 0 d → singularCocyclesB ℂ
      (HomotopyQuotient Unit (StableMap.SmallModuli 0 0 d)) ℂ (2 * r)}
    (hy : ∀ Γ ∈ s, (y Γ).1 ∈ relativeCochains ℂ _ ℂ
        (toHomotopyQuotient '' {p | p.1 ∉ range (graphMap hd Γ.graph)}) (2 * r))
    (hyθ : ∑ Γ ∈ s, y Γ = singularCocycleMap ℂ ℂ (2 * r) (homotopyQuotientMap id (branchMap hd hr)
      (branchMap_smul hd hr)) θ) :
    ∃ n : NumberedGraph 0 0 0 d → ℝ, (∀ Γ ∈ s, 0 ≤ n Γ ∧
      (hM.mapHomeomorph (StableMap.toSmallModuli 0 0 d)).integral (ComplexCohomology.pullback
        (atBasic _) (ComplexCohomology.of (2 * r) (Submodule.Quotient.mk (y Γ)))) = n Γ) ∧
      ∀ c, IsVirtualClass hd c → c (ComplexCohomology.pullback (homotopyQuotientMap id
        (branchMap hd hr) (branchMap_smul hd hr)) (pointClass j)) =
          LaurentPolynomial.C (∑ Γ ∈ s, (n Γ : ℂ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hr0
  let e := StableMap.toSmallModuli 0 0 d
  let f : C(Fin (m + 1) → ℂ, FormSpace (m + 1)) := FormSpace.chart j
  have hf : IsOpenEmbedding f := FormSpace.isOpenEmbedding_chart j
  have hf0 : f 0 = .point j := (FormSpace.chart_eq_point_iff j).2 rfl
  have hΘ := FormSpace.map_atBasic_sub_originCochain_mem (θ := ⟨θ.1, hθ, θ.2⟩) (f := f)
    (FormSpace.eq_thomClass_of_forget j hθj) fun v => rfl
  let Y (Γ : NumberedGraph 0 0 0 d) :=
    singularCocycleMap ℂ ℂ (2 * (m + 1)) (atBasic (StableMap.SmallModuli 0 0 d)) (y Γ)
  have key := eventually_exists_integral_eq (hM.mapHomeomorph e) hr0 hf hΘ (b := branchMap hd hr)
    (F := fun Γ => range (graphMap hd Γ.graph))
    (fun Γ _ => (isCompact_range (graphMap hd Γ.graph).continuous).isClosed) hs (hf0.symm ▸ hU)
    (y := Y) (fun Γ hΓ => ?_) ?_
  · have h0 : ∃ᶠ q in 𝓝 (0 : Fin (m + 1) → ℂ), ∃ b, Injective b ∧
        f q = ofPoints (finitePoints b) := by
      have h := FormSpace.frequently_ofPoints j
      rwa [← hf0, ← hf.map_nhds_eq, frequently_map] at h
    obtain ⟨q, ⟨b, hb, hq⟩, hkey⟩ := (h0.and_eventually key).exists
    obtain ⟨h1, h2⟩ := hkey fun x hx => by
      obtain ⟨O, hO, ψ, h1, h2, h3⟩ := exists_branchForm_eq_chart hr hchart hb ⟨q, hq⟩ (hx.trans hq)
      exact ⟨O, hO, ψ, h1, h2, fun v hv => (branchMap_toSmallModuli hd hr _).trans (h3 v hv)⟩
    choose! n hn using h1
    refine ⟨n, fun Γ hΓ => ⟨(hn Γ hΓ).1, ?_⟩, fun c hc => ?_⟩
    · exact (congrArg _ (singularCohomologyRingMap_of _ _ _ _)).trans (hn Γ hΓ).2
    · rw [hc.apply_pointClass_eq_finsum j (B := (finitePoints b).1)
        (Finset.univ.nodup.map (OnePoint.coe_injective.comp hb)) (finitePoints b).2,
        ← Finset.sum_congr rfl fun Γ hΓ => (hn Γ hΓ).2, h2]
      refine congrArg LaurentPolynomial.C (finsum_mem_eq_of_bijOn e (e.toEquiv.bijOn fun x => ?_)
        fun x _ => ?_)
      · refine (congrArg (· = f q) (branchMap_toSmallModuli hd hr x)).to_iff.trans ?_
        rw [hq]
        exact FormSpace.injective_ofPoints.eq_iff.trans Subtype.ext_iff
      · exact congrArg (fun x => (StableMap.Moduli.cardAut x : ℂ)⁻¹) (e.symm_apply_apply x).symm
  · exact ((mem_relativeCochains_iff_isVanishingOn.1 (hy Γ hΓ)).singularCochainMap ℂ
      (atBasic _)).mono fun x hx => ⟨(x, _), hx, rfl⟩
  · have h1 := congrArg (fun z => singularCochainMap ℂ ℂ (2 * (m + 1)) (atBasic _) z.1) hyθ
    refine Eq.trans ?_ (h1.trans (singularCochainMap_comm (g := homotopyQuotientMap id
      (branchMap hd hr) (branchMap_smul hd hr)) (g' := atBasic _) (f' := branchMap hd hr)
        (ContinuousMap.ext fun x => rfl) θ.1))
    exact (map_sum (singularCochainMap ℂ ℂ (2 * (m + 1)) (atBasic _) ∘ₗ Submodule.subtype _) y
      s).symm

end FixedMaps

end GromovWitten
