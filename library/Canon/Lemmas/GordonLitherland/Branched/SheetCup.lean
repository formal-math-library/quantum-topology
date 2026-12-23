/-
The cup product of a sheet cocycle and a relative cocycle of a branched double cover.
-/
import Canon.Lemmas.GordonLitherland.Branched.CupNormalisation
import Canon.Lemmas.GordonLitherland.Branched.DiscClass
import Canon.Lemmas.GordonLitherland.Branched.SheetCocycle
import Canon.Lemmas.Manifold.LocalCyclePushOn
import Canon.Lemmas.Manifold.SmallFundamentalCycle
import Canon.Lemmas.SingularCohomology.Chains

/-!
# The cup product with a sheet cocycle

On a fundamental cycle of small simplices the product of the sheet cocycle of a knot `z` and a
cocycle which vanishes near the boundary only sees the simplices in the sheet.  Their image in
`ℝ⁴` represents the orientation along the cone over `z`, so by the normalisation of the cup
product the value is that of the cocycle on the disc over `z` in the sheet.

## Main results

* `Knot.GordonLitherland.BranchFrame.IsSheetCocycle.linearCombination_cup_eq`.
* `Knot.GordonLitherland.BranchFrame.exists_cocycle_of_sheet`: a cocycle with the linking numbers
  on the cone classes and the disc as dual.
-/

open scoped Manifold ContDiff Topology
open Set Metric AlgebraicTopology SingularSimplex CategoryTheory Opposite Simplicial

noncomputable section

namespace Knot.GordonLitherland

/-- The radial retraction of `ℝ⁴` onto the closed unit ball. -/
def ballRetraction : C(E4, E4) :=
  ⟨fun y => (max 1 ‖y‖)⁻¹ • y, ((continuous_const.max continuous_norm).inv₀ fun _ =>
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').smul continuous_id⟩

/-- The retraction has norm the minimum of the norm and `1`. -/
theorem norm_ballRetraction (y : E4) : ‖ballRetraction y‖ = min 1 ‖y‖ := by
  show ‖(max 1 ‖y‖)⁻¹ • y‖ = _
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))]
  rcases le_total ‖y‖ 1 with h | h
  · rw [max_eq_left h, min_eq_right h, inv_one, one_mul]
  · rw [max_eq_right h, min_eq_left h, inv_mul_cancel₀ (one_pos.trans_le h).ne']

/-- The retraction fixes the ball. -/
theorem ballRetraction_eq {y : E4} (hy : y ∈ closedBall (0 : E4) 1) : ballRetraction y = y := by
  show (max 1 ‖y‖)⁻¹ • y = y
  rw [max_eq_left (mem_closedBall_zero_iff.1 hy), inv_one, one_smul]

namespace BranchFrame

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) 1 M] {o : Manifold.Orientation (𝓡∂ 4) M} {F C : Set E3} {f : E3 → ℝ}
  {π : M → E4} {D : BranchFrame F C f π}

/-- A chain that differs from a fundamental cycle by a boundary and a chain in `∂M` is a
fundamental cycle, as soon as its boundary lies in `∂M`. -/
private theorem isFundamentalCycle_of_boundary_eq_sub_sub {n : ℕ} {μ μ' : singularChain M n}
    (hμ : Manifold.IsFundamentalCycle o μ)
    (hμ' : singularChainBoundary M n μ' ∈ singularChainsIn M ((𝓡∂ 4).boundary M) (n - 1))
    {v : singularChain M n} (hv : v ∈ singularChainsIn M ((𝓡∂ 4).boundary M) n)
    {w : singularChain M (n + 1)} (hw : singularChainBoundary M (n + 1) w = μ - μ' - v) :
    Manifold.IsFundamentalCycle o μ' := by
  obtain ⟨hn, -, hloc⟩ := hμ
  refine ⟨hn, hμ', fun x hx => ?_⟩
  obtain ⟨a, b, t₀, τ, w₀, u, c, hb, hsign, ht₀, hsum, hτ, hu, hw₀⟩ := hloc x hx
  have hsub : (𝓡∂ 4).boundary M ⊆ ({x}ᶜ : Set M) := Set.subset_compl_singleton_iff.2 fun h =>
    ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx h
  have hv' := singularChainsIn_mono hsub n hv
  have key : singularChainBoundary M (n + 1) (w₀ - w) = μ' - Finsupp.single τ c - (u - v) := by
    rw [map_sub, hw₀, hw]
    generalize Finsupp.single τ c = e
    show μ - e - u - (μ - μ' - v) = _
    abel
  exact ⟨a, b, t₀, τ, w₀ - w, u - v, c, hb, hsign, ht₀, hsum, hτ, Submodule.sub_mem _ hu hv',
    key⟩

open scoped Classical in
/-- **The cup product with a sheet cocycle.**  For a knot `z` off the surface its value with a
cocycle `α` which vanishes near the boundary, on a fundamental cycle, is the value of `α` on the
disc over `z` in the sheet. -/
theorem IsSheetCocycle.linearCombination_cup_eq
    (hπ : Manifold.IsBranchedDoubleCoverOfBall o π (branchSet F f)) {i : Fin 2}
    {K : Link (𝓡 3) E3 1} (hKF : ∀ t, K 0 t ∉ F) {e : singularCochain E4 ℤ 1}
    (he : IsVanishingOn (singularCoboundary ℤ E4 ℤ 1 e) (loopCone (K 0))ᶜ)
    (he1 : ∀ x : C(ℝ, E3), ContDiff ℝ 1 x → Function.Periodic x (2 * Real.pi) →
      (∀ u t, K 0 u ≠ x t) → ∀ ρ : ℝ, 0 < ρ →
        Finsupp.linearCombination ℤ e (loopChain ρ x) = curveLinkingNumber (K 0) x)
    {φ : singularCochain M ℤ 2} (hφ : D.IsSheetCocycle i (K 0) e φ) {r : ℝ} (hr : r < 1)
    {α : singularCochain M ℤ 2} (hα : α ∈ relativeCocycles ℤ M ℤ (π ⁻¹' {y | r < ‖y‖}) 2)
    {μ : singularChain M 4} (hμ : Manifold.IsFundamentalCycle o μ)
    {c : singularChain (coneDomain F f) 2} (hc : IsDisc F f ⟨K 0, (K.contDiff 0).continuous⟩ c) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 φ α) μ =
      Finsupp.linearCombination ℤ α (singularChainPush 2 (D.sheetMap i) c) := by
  obtain ⟨hT2, hcomp, hsmooth, -, hbd, -, hpres, -⟩ := hπ
  set z : ℝ → E3 := K 0
  have hzc : Continuous z := (K.contDiff 0).continuous
  have hzp : Function.Periodic z (2 * Real.pi) := K.periodic 0
  -- the radius may be taken positive
  set r' := max r (1 / 2) with hr'
  have hr0 : 0 < r' := lt_of_lt_of_le one_half_pos (le_max_right _ _)
  have hr1 : r' < 1 := max_lt hr (by norm_num)
  set V : Set M := π ⁻¹' {y | r' < ‖y‖} with hV
  have hαV : IsVanishingOn α V := fun σ hσ =>
    mem_relativeCochains_iff_forall.1 hα.1 σ fun t =>
      (lt_of_le_of_lt (le_max_left r (1 / 2)) (hσ t) : r < ‖π (toMap σ t)‖)
  have hαd : singularCoboundary ℤ M ℤ 2 α = 0 := hα.2
  have hbV : (𝓡∂ 4).boundary M ⊆ V := fun q hq => by
    rw [← hbd, mem_preimage, mem_sphere_zero_iff_norm] at hq
    exact show r' < ‖π q‖ by rw [hq]; exact hr1
  set θ := cochainCup (LinearMap.mul ℤ ℤ) 2 2 φ α with hθ
  have hθV : IsVanishingOn θ V := by
    rw [hθ, cochainCup_eq_cochainCupAux]
    exact hαV.cochainCupAux_right _ _ _ _
  have hθd : θ ∈ relativeCocycles ℤ M ℤ V (2 + 2) :=
    ⟨mem_relativeCochains_iff_forall.2 hθV, cochainCup_mem_singularCocycles (LinearMap.mul ℤ ℤ)
      (LinearMap.mem_ker.2 hφ.coboundary_eq_zero) (LinearMap.mem_ker.2 hαd)⟩
  -- a fundamental cycle of small simplices
  set N := D.sheetCone i z
  obtain ⟨μ', hμ'b, hsmall, v, hv, w, hw⟩ :=
    exists_small_boundary_eq_sub_sub (D.biUnion_interior_sheet_eq_univ i hzc hzp hKF)
      (S := (𝓡∂ 4).boundary M) (n := 3) (μ := μ) hμ.2.1
  have hfc := isFundamentalCycle_of_boundary_eq_sub_sub (μ' := μ') hμ hμ'b hv hw
  rw [linearCombination_eq_of_mem_relativeCocycles hθd (singularChainsIn_mono hbV _ hv) hw]
  -- only the simplices in the sheet count
  set μS := μ'.filter fun σ => ∀ t, toMap σ t ∈ D.sheetSet i with hμS
  set μN := μ'.filter fun σ => ¬∀ t, toMap σ t ∈ D.sheetSet i with hμN
  have hsplit : μS + μN = μ' := Finsupp.filter_add_filter_not _ _
  have hS : μS ∈ singularChainsIn M (D.sheetSet i) 4 := (mem_singularChainsIn_iff _).2 fun σ hσ =>
    by
      rw [hμS, Finsupp.support_filter, Finset.mem_filter] at hσ
      exact hσ.2
  have hN : μN ∈ singularChainsIn M Nᶜ 4 := (mem_singularChainsIn_iff _).2 fun σ hσ => by
    rw [hμN, Finsupp.support_filter, Finset.mem_filter] at hσ
    obtain ⟨h, hnot⟩ := hσ
    obtain ⟨V', hV', hσV'⟩ := hsmall σ h
    rcases hV' with rfl | rfl
    · exact absurd hσV' hnot
    · exact hσV'
  have hθN : IsVanishingOn θ Nᶜ := by
    rw [hθ, cochainCup_eq_cochainCupAux]
    exact IsVanishingOn.cochainCupAux_left (φ := φ) _ _ _ _ fun σ hσ => hφ.apply_eq_zero σ hσ
  rw [← hsplit, map_add, show Finsupp.linearCombination ℤ θ μN = 0 by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_eq_zero fun σ hσ => by
      rw [hθN σ ((mem_singularChainsIn_iff _).1 hN σ hσ), smul_zero], add_zero]
  -- the cochain of `ℝ⁴` made from `α` and the sheet
  set T : Set E4 := ballRetraction ⁻¹' (cutSet F f)ᶜ with hTdef
  have hT : IsOpen T := (D.depth.isCompact_cutSet D.isCompact).isClosed.isOpen_compl.preimage
    ballRetraction.continuous
  have hgT : ∀ y ∈ T, ballRetraction y ∈ coneDomain F f := fun y hy => Or.inl
    ⟨mem_closedBall_zero_iff.2 ((norm_ballRetraction y).trans_le (min_le_left _ _)), hy⟩
  have hcutT : cutBall F f ⊆ T := fun y hy => by
    rw [hTdef, mem_preimage, ballRetraction_eq hy.1]
    exact hy.2
  let g : C(T, coneDomain F f) := ⟨fun y => ⟨ballRetraction y, hgT _ y.2⟩,
    (ballRetraction.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have := D.contractibleSpace_coneDomain
  set β := singularCochainMap ℤ ℤ 2 (D.sheetMap i) α with hβ
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, singularCoboundary ℤ (coneDomain F f) ℤ 1 u₀ = β := by
    have hsub := subsingleton_singularCohomology_of_contractibleSpace ℤ (coneDomain F f) ℤ
      (n := 2) (by norm_num)
    refine mem_singularCoboundaries_succ_iff.1
      ((singularCohomologyB.mk_eq_zero_iff (φ := ⟨β, mem_singularCocycles_iff.2 ?_⟩)).1
        (Subsingleton.elim _ _))
    rw [hβ, ← singularCochainMap_singularCoboundary, hαd, map_zero]
  let u : singularCochain E4 ℤ 1 := fun σ => if h : ∀ t, toMap σ t ∈ T then
    u₀ (ofMap (g.comp ⟨fun t => ⟨toMap σ t, h t⟩, (toMap σ).continuous.subtype_mk h⟩)) else 0
  have hug : ∀ σ : (TopCat.toSSet.obj (TopCat.of T)) _⦋1⦌,
      u (singularSimplexMap 1 ((ContinuousMap.id E4).restrict T) σ) =
        u₀ (singularSimplexMap 1 g σ) := fun σ => by
    simp only [u]
    rw [dif_pos fun t => by rw [toMap_singularSimplexMap]; exact (toMap σ t).2]
    refine congrArg u₀ (ext_toMap fun t => ?_)
    rw [toMap_singularSimplexMap 1 g σ, toMap_ofMap, ContinuousMap.comp_apply,
      ContinuousMap.comp_apply]
    refine congrArg g (Subtype.ext ?_)
    show toMap (singularSimplexMap 1 _ σ) t = (toMap σ t : E4)
    rw [toMap_singularSimplexMap]
    rfl
  have hdu : ∀ τ : (TopCat.toSSet.obj (TopCat.of T)) _⦋2⦌,
      singularCoboundary ℤ E4 ℤ 1 u (singularSimplexMap 2 ((ContinuousMap.id E4).restrict T) τ) =
        α (singularSimplexMap 2 ((D.sheetMap i).comp g) τ) := fun τ => by
    have h : singularCochainMap ℤ ℤ 1 ((ContinuousMap.id E4).restrict T) u =
        singularCochainMap ℤ ℤ 1 g u₀ := funext hug
    have h' := congrFun (congrArg (singularCoboundary ℤ T ℤ 1) h) τ
    rw [← singularCochainMap_singularCoboundary, ← singularCochainMap_singularCoboundary,
      hu₀] at h'
    exact h'.trans (congrArg α (ext_toMap fun t => by
      rw [toMap_toSSet_map, toMap_toSSet_map, toMap_singularSimplexMap]
      rfl))
  have hu : IsVanishingOn (singularCoboundary ℤ E4 ℤ 1 u)
      (T ∩ (closedBall (0 : E4) r')ᶜ) := fun τ hτ => by
    set τ' : (TopCat.toSSet.obj (TopCat.of T)) _⦋2⦌ :=
      ofMap ⟨fun t => ⟨toMap τ t, (hτ t).1⟩, (toMap τ).continuous.subtype_mk _⟩
    have hττ' : singularSimplexMap 2 ((ContinuousMap.id E4).restrict T) τ' = τ :=
      ext_toMap fun t => by rw [toMap_singularSimplexMap, toMap_ofMap]; rfl
    rw [← hττ', hdu]
    refine hαV _ fun t => ?_
    rw [toMap_singularSimplexMap, toMap_ofMap]
    show r' < ‖π (D.s i (ballRetraction (toMap τ t)))‖
    rw [D.sheets.proj i _ (hgT _ (hτ t).1), norm_ballRetraction]
    have h := (hτ t).2
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at h
    exact lt_min hr1 h
  -- the projection of the part in the sheet
  set P := singularChainPush 4 D.projMap μS with hP
  have hPT : P ∈ singularChainsIn E4 T 4 :=
    singularChainPush_mem_singularChainsIn 4 D.projMap (fun q hq => hcutT hq.1) hS
  have hPd : singularChainBoundary E4 4 P ∈ singularChainsIn E4 (T \ loopCone z) 3 ⊔
      singularChainsIn E4 (T ∩ (closedBall (0 : E4) r')ᶜ) 3 := by
    rw [hP, singularChainBoundary_singularChainPush]
    set d : singularChain M 3 := singularChainBoundary M 4 μS with hd
    rw [← Finsupp.sum_single d, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun σ hσ => ?_
    have hσS := (mem_singularChainsIn_iff d).1
      (singularChainBoundary_mem_singularChainsIn (n := 4) hS) σ hσ
    have hor : (∀ t, toMap σ t ∈ (𝓡∂ 4).boundary M) ∨ ∀ t, toMap σ t ∈ Nᶜ := by
      have hd' : d = singularChainBoundary M 4 μ' - singularChainBoundary M 4 μN := by
        rw [hd, ← hsplit, map_add, add_sub_cancel_right]
      rw [hd'] at hσ
      rcases Finset.mem_union.1 (Finsupp.support_sub hσ) with h | h
      · exact Or.inl ((mem_singularChainsIn_iff _).1 hμ'b σ h)
      · exact Or.inr ((mem_singularChainsIn_iff _).1
          (singularChainBoundary_mem_singularChainsIn (n := 4) hN) σ h)
    rw [singularChainPush_single]
    rcases hor with h | h
    · refine Submodule.mem_sup_right (single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) _)
      rw [toMap_singularSimplexMap]
      refine ⟨hcutT (hσS t).1, ?_⟩
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      exact hbV (h t)
    · refine Submodule.mem_sup_left (single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) _)
      rw [toMap_singularSimplexMap]
      exact ⟨hcutT (hσS t).1, D.notMem_loopCone (hσS t) (h t)⟩
  have hKT : loopCone z ∩ closedBall (0 : E4) 1 ⊆ T := fun y hy =>
    hcutT (D.loopCone_inter_closedBall_subset hKF hy)
  -- the local degree
  have hloc : ∀ p ∈ loopCone z, ‖p‖ ≤ r' →
      Manifold.IsLocalCycleAt (Manifold.Orientation.euclidean 4) P p := fun p hp hpr => by
    have hpK : p ∈ loopCone z ∩ closedBall (0 : E4) 1 :=
      ⟨hp, mem_closedBall_zero_iff.2 (hpr.trans hr1.le)⟩
    have hpU := D.loopCone_inter_closedBall_subset hKF hpK
    set q := D.s i p with hq
    have hqp : π q = p := D.sheets.proj i p (Or.inl hpU)
    have hqN : q ∈ N := ⟨p, hpK, rfl⟩
    have hqi : (𝓡∂ 4).IsInteriorPoint q := by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      intro h
      have : q ∈ π ⁻¹' sphere (0 : E4) 1 := by rw [hbd]; exact h
      rw [mem_preimage, hqp, mem_sphere_zero_iff_norm] at this
      linarith
    have hlS : Manifold.IsLocalCycleAt o μS q := by
      refine Manifold.IsLocalCycleAt.of_homologousRel
        ((Manifold.isFundamentalCycle_iff.1 hfc).2.2 q hqi)
        ⟨0, -μN, Submodule.neg_mem _ (singularChainsIn_mono
          (S := Nᶜ) (T := ({q} : Set M)ᶜ)
          (fun x hx (hxq : x = q) => hx (hxq.symm ▸ hqN)) _ hN), ?_⟩
      rw [map_zero, ← hsplit]
      abel
    have hfin : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
    have := Manifold.IsLocalCycleAt.push_of_mem (I' := 𝓡 4)
      (o' := Manifold.Orientation.euclidean 4) hfin D.projMap hqi
      BoundarylessManifold.isInteriorPoint (hsmooth.mdifferentiableAt (by simp))
      (hpres q (by rw [hqp]; exact D.depth.notMem_branchSet hpU)) (D.isOpen_sheetSet i)
      (D.sheetCone_subset hKF hqN)
      (fun y hy (h : π y = π q) => by rw [hy.2, h, hqp]) hS hlS
    rw [show (D.projMap q : E4) = p from hqp] at this
    exact this
  have hmain := linearCombination_cup_eq_loopChain he he1 hT hKT hr0 hr1 hu hPT hPd hloc
  rw [hP, linearCombination_singularChainPush] at hmain
  -- the integrands agree on the sheet
  have hint : Finsupp.linearCombination ℤ θ μS = Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul ℤ ℤ) 2 2 (singularCoboundary ℤ E4 ℤ 1 e)
        (singularCoboundary ℤ E4 ℤ 1 u) ∘ singularSimplexMap 4 D.projMap) μS := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hσS := (mem_singularChainsIn_iff _).1 hS σ hσ
    congr 1
    rw [Function.comp_apply, show singularSimplexMap 4 D.projMap σ =
      (TopCat.toSSet.map (TopCat.ofHom D.projMap)).app (op ⦋4⦌) σ from rfl]
    change θ σ = singularCochainMap ℤ ℤ (2 + 2) D.projMap
      (cochainCup (LinearMap.mul ℤ ℤ) 2 2 (singularCoboundary ℤ E4 ℤ 1 e)
        (singularCoboundary ℤ E4 ℤ 1 u)) σ
    rw [singularCochainMap_cochainCup, hθ, cochainCup_eq_cochainCupAux, cochainCupAux_apply,
      cochainCupAux_apply]
    rw [hφ.apply_eq _ fun t => by rw [toMap_map_op_apply]; exact hσS _]
    congr 1
    set b := (TopCat.toSSet.obj (TopCat.of M)).map (backFace 2 (2 + 2)).op σ
    have hbS : ∀ t, toMap b t ∈ D.sheetSet i := fun t => by
      rw [toMap_map_op_apply]; exact hσS _
    let b' : (TopCat.toSSet.obj (TopCat.of T)) _⦋2⦌ :=
      ofMap ⟨fun t => ⟨π (toMap b t), hcutT (hbS t).1⟩,
        (D.cover.continuous.comp (toMap b).continuous).subtype_mk _⟩
    have hb' : singularSimplexMap 2 ((ContinuousMap.id E4).restrict T) b' =
        singularSimplexMap 2 D.projMap b :=
      ext_toMap fun t => by
        rw [toMap_singularSimplexMap, toMap_singularSimplexMap, toMap_ofMap]
        rfl
    rw [singularCochainMap_apply]
    show α b = singularCoboundary ℤ E4 ℤ 1 u (singularSimplexMap 2 D.projMap b)
    rw [← hb', hdu]
    refine congrArg α (ext_toMap fun t => ?_)
    rw [toMap_singularSimplexMap, toMap_ofMap]
    show toMap b t = D.s i (ballRetraction (π (toMap b t)))
    rw [ballRetraction_eq (hbS t).1.1]
    exact (hbS t).2
  rw [hint]
  refine hmain.trans ?_
  -- the value on the loop
  have hloopT : ∀ t, toMap (ofPath (loopPath 1 (x := ⟨z, hzc⟩) hzp)) t ∈ T := fun t => by
    rw [toMap_ofPath, loopPath_apply]
    exact hKT ⟨⟨1, _, zero_le_one, rfl⟩,
      mem_closedBall_zero_iff.2 (norm_smul_stereoInv zero_le_one _).le⟩
  let ℓ : (TopCat.toSSet.obj (TopCat.of T)) _⦋1⦌ :=
    ofMap ⟨fun t => ⟨_, hloopT t⟩, (toMap _).continuous.subtype_mk hloopT⟩
  have hℓ : singularSimplexMap 1 ((ContinuousMap.id E4).restrict T) ℓ =
      ofPath (loopPath 1 (x := ⟨z, hzc⟩) hzp) :=
    ext_toMap fun t => by rw [toMap_singularSimplexMap, toMap_ofMap]; rfl
  have hcd : singularChainBoundary _ 2 c = Finsupp.single (singularSimplexMap 1 g ℓ) 1 := by
    refine singularChainPush_injective 1 (f := (ContinuousMap.id E4).restrict (coneDomain F f))
      Subtype.val_injective ?_
    rw [singularChainPush_single, show singularChainPush 1 _ (singularChainBoundary _ 2 c) =
      loopChain 1 ⟨z, hzc⟩ from hc, loopChain_eq_single_ofPath 1 (x := ⟨z, hzc⟩) hzp]
    refine congrArg (Finsupp.single · 1) (ext_toMap fun t => ?_)
    rw [toMap_singularSimplexMap, toMap_singularSimplexMap, toMap_ofMap]
    show toMap (ofPath (loopPath 1 (x := ⟨z, hzc⟩) hzp)) t =
      ballRetraction (toMap (ofPath (loopPath 1 (x := ⟨z, hzc⟩) hzp)) t)
    rw [ballRetraction_eq]
    rw [toMap_ofPath, loopPath_apply]
    exact mem_closedBall_zero_iff.2 (norm_smul_stereoInv zero_le_one _).le
  rw [loopChain_eq_single_ofPath 1 (x := ⟨K 0, (K.contDiff 0).continuous⟩) hzp,
    Finsupp.linearCombination_single, one_smul, ← hℓ, hug, linearCombination_singularChainPush]
  calc u₀ (singularSimplexMap 1 g ℓ) =
      Finsupp.linearCombination ℤ u₀ (singularChainBoundary _ 2 c) := by
        rw [hcd, Finsupp.linearCombination_single, one_smul]
    _ = Finsupp.linearCombination ℤ β c := by rw [← hu₀, linearCombination_singularCoboundary_eq]
    _ = _ := rfl

variable (D) in
/-- **The cocycle dual to the disc over a knot in a sheet.** -/
theorem exists_cocycle_of_sheet (hπ : Manifold.IsBranchedDoubleCoverOfBall o π (branchSet F f))
    (i : Fin 2) {K : Link (𝓡 3) E3 1} (hKF : ∀ t, K 0 t ∉ F) :
    ∃ φ : singularCochain M ℤ 2, singularCoboundary ℤ M ℤ 2 φ = 0 ∧
      (∀ (a : C(Circle, F)) (b : C(ℝ, E3)), (∀ t, (a (Circle.exp t) : E3) = b t) →
        ContDiff ℝ 1 b → ∀ c, singularChainBoundary _ 2 c = singularChainPush 1 D.pushMap
            (Finsupp.single (ofPath (FundamentalGroup.circleLoop a)) 1) →
          Finsupp.linearCombination ℤ φ (D.lift c) =
            (if i = 0 then 1 else -1) * curveLinkingNumber (K 0) b) ∧
      ∀ r : ℝ, r < 1 → ∀ α ∈ relativeCocycles ℤ M ℤ (π ⁻¹' {y | r < ‖y‖}) 2,
        ∀ μ : singularChain M 4, Manifold.IsFundamentalCycle o μ →
          ∀ c, IsDisc F f ⟨K 0, (K.contDiff 0).continuous⟩ c →
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 φ α) μ =
              Finsupp.linearCombination ℤ α (singularChainPush 2 (D.sheetMap i) c) := by
  have : T2Space M := hπ.1
  obtain ⟨e, he, he1⟩ := exists_linkingCochain (K.contDiff 0) (K.periodic 0)
  obtain ⟨φ, hφ⟩ := D.exists_isSheetCocycle i (K.contDiff 0).continuous (K.periodic 0) hKF he
  exact ⟨φ, hφ.coboundary_eq_zero, fun a b hab hb c hc => hφ.linearCombination_lift
    (K.contDiff 0).continuous (K.periodic 0) hKF he he1 a b hab hb hc,
    fun r hr α hα μ hμ c hc => hφ.linearCombination_cup_eq hπ hKF he he1 hr hα hμ hc⟩

end BranchFrame

end Knot.GordonLitherland
