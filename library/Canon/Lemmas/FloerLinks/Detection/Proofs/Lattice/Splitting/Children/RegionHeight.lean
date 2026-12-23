/-
A height for the roundings of a set of regions.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitRegions
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.RoundedSide

/-!
# A height for the roundings of several regions

For a set of cubes closed under the steps across no sheet there is a smooth function on the
three-sphere, the rounding function of the set less fifteen sixteenths, whose nonnegative part has
the rounded sides of the regions in the set as components, with their edges as zeros and with the
level sets of the shares there.

## Main results

* `FloerLinks.Lattice.exists_regionHeight`
-/

noncomputable section

open Set Metric Filter Topology Grid.Cubical
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {sheets : Set Square} {R : Set Vertex}

/-- Far out the rounding function of a set of regions is constantly zero or one, on a connected
set. -/
theorem exists_radius_regionFun_const (hN : 0 < N) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ w, IsAcuteAt sheets w) (hfin : sheets.Finite) (hR : IsRegion sheets R) :
    ∃ r a : ℝ, (a = 0 ∨ a = 1) ∧ IsPreconnected {y : Space | r < ‖y‖} ∧
      ∀ y : Space, r < ‖y‖ → overlapFun κ sheets R (latticeCoords N y) = a := by
  classical
  obtain ⟨r₀, hr₀⟩ := exists_radius_of_sectorValue_lt_one (κ := κ) hN hfin
  set r := max r₀ 0
  set f : Space → ℝ := fun y => overlapFun κ sheets R (latticeCoords N y)
  have hval : ∀ y : Space, r < ‖y‖ → f y = 0 ∨ f y = 1 := by
    intro y hy
    have hv : IsNear (vertexNear N y) (latticeCoords N y) := isNear_nearestVertex _
    have hone : sectorFun sheets (vertexNear N y) (octantOf N y)
        (magnifyAt κ (vertexNear N y) (latticeCoords N y)) = 1 :=
      le_antisymm (sectorFun_le_one _)
        (not_lt.1 fun h => ((le_max_left _ _).trans_lt hy).not_ge (hr₀ y h))
    by_cases hc : cubeOf N y ∈ R
    · right
      show overlapFun κ sheets R (latticeCoords N y) = 1
      rw [overlapFun_eq_of_lt hκ hκ₁ hac hR hv hc (by rw [hone]; norm_num), hone,
        cutoff_of_ge (by norm_num), one_mul]
    · left
      show overlapFun κ sheets R (latticeCoords N y) = 0
      rw [overlapFun_eq_sum hκ hκ₁ hac hR hv]
      refine Finset.sum_eq_zero fun o ho => ?_
      have hs : ¬SameSector sheets (vertexNear N y) (octantOf N y) o := fun hs =>
        hc ((hR.mem_iff_of_sameSector hs).2 (Finset.mem_filter.1 ho).2)
      have hle := sectorFun_add_sectorFun_le
        (p := magnifyAt κ (vertexNear N y) (latticeCoords N y)) hs
      rw [cutoff_of_le (by linarith), mul_zero]
  have hrank : 1 < Module.rank ℝ Space := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hS : IsPreconnected {y : Space | r < ‖y‖} := by
    have h := ((isConnected_sphere hrank (0 : Space) zero_le_one).prod
      (isConnected_Ioi (a := r))).isPreconnected.image (fun q : Space × ℝ => q.2 • q.1)
      (continuous_snd.smul continuous_fst).continuousOn
    convert h using 1
    ext y
    constructor
    · intro hy
      have h0 : (0 : ℝ) < ‖y‖ := lt_of_le_of_lt (le_max_right _ _) hy
      refine ⟨(‖y‖⁻¹ • y, ‖y‖), ⟨?_, hy⟩, ?_⟩
      · simp [norm_smul, h0.ne']
      · simp [smul_smul, h0.ne']
    · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
      have h0 : (0 : ℝ) < t := lt_of_le_of_lt (le_max_right _ _) ht
      simp only [mem_sphere_zero_iff_norm] at hu
      simpa [norm_smul, hu, abs_of_pos h0] using ht
  have hf : Continuous f :=
    (contDiff_overlapFun hκ hκ₁ hac hR).continuous.comp (contDiff_latticeCoords N).continuous
  rcases hS.subset_or_subset (u := f ⁻¹' Iio (1 / 2)) (v := f ⁻¹' Ioi (1 / 2))
      (isOpen_Iio.preimage hf) (isOpen_Ioi.preimage hf)
      (Disjoint.preimage f (Set.disjoint_left.2 fun z (h₁ : z < 1 / 2) (h₂ : 1 / 2 < z) =>
        lt_asymm h₁ h₂))
      (fun y hy => by rcases hval y hy with h | h <;> simp [h]) with h | h
  · refine ⟨r, 0, .inl rfl, hS, fun y hy => (hval y hy).resolve_right fun e => ?_⟩
    have := h (show y ∈ {y : Space | r < ‖y‖} from hy)
    simp only [mem_preimage, mem_Iio, f] at this e
    linarith
  · refine ⟨r, 1, .inr rfl, hS, fun y hy => (hval y hy).resolve_left fun e => ?_⟩
    have := h (show y ∈ {y : Space | r < ‖y‖} from hy)
    simp only [mem_preimage, mem_Ioi, f] at this e
    linarith

/-- **The height of a set of regions.** -/
theorem exists_regionHeight (hN : 0 < N) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ w, IsAcuteAt sheets w) (hfin : sheets.Finite) (hR : IsRegion sheets R) :
    ∃ u : SphereThree → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ y, u (Canon.toSphereThree y) =
        overlapFun κ sheets R (latticeCoords N y) - 15 / 16) ∧
      (u SphereThree.northPole = -(15 / 16) ∨ u SphereThree.northPole = 1 / 16) ∧
      (∀ x, u x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0) ∧
      (∀ x, 0 ≤ u x → ∃ c ∈ R, x ∈ roundedSide N κ sheets c) ∧
      ∀ c ∈ R, ∃ x₀, 0 ≤ u x₀ ∧
        roundedSide N κ sheets c = connectedComponentIn {x | 0 ≤ u x} x₀ ∧
        frontier (roundedSide N κ sheets c) =
          connectedComponentIn {x | 0 ≤ u x} x₀ ∩ {x | u x = 0} ∧
        ∀ y w, Canon.toSphereThree y ∈ frontier (roundedSide N κ sheets c) →
          fderiv ℝ (fun z => u (Canon.toSphereThree z)) y w = 0 →
          fderiv ℝ (sectorValue N κ sheets (vertexNear N y) (octantOf N y)) y w = 0 := by
  classical
  obtain ⟨r, a, ha, hS, hr⟩ := exists_radius_regionFun_const hN hκ hκ₁ hac hfin hR
  set u : SphereThree → ℝ := Function.extend Canon.toSphereThree
    (fun y => overlapFun κ sheets R (latticeCoords N y) - 15 / 16) fun _ => a - 15 / 16
  have hu : ∀ y, u (Canon.toSphereThree y) =
      overlapFun κ sheets R (latticeCoords N y) - 15 / 16 := fun y =>
    Canon.isOpenEmbedding_toSphereThree.injective.extend_apply _ _ y
  have hpole : u SphereThree.northPole = a - 15 / 16 :=
    Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => Canon.toSphereThree_ne_northPole y hy
  have hcases : ∀ x : SphereThree, x = SphereThree.northPole ∨
      ∃ y, Canon.toSphereThree y = x := fun x => or_iff_not_imp_left.2 fun h => by
    have : x ∈ range Canon.toSphereThree := by rw [Canon.range_toSphereThree]; exact h
    exact this
  have hW : (Canon.toSphereThree '' closedBall (0 : Space) r)ᶜ ∈ 𝓝 SphereThree.northPole :=
    ((isCompact_closedBall (0 : Space) r).image Canon.continuous_toSphereThree).isClosed
      |>.isOpen_compl.mem_nhds fun ⟨z, _, hz⟩ => Canon.toSphereThree_ne_northPole z hz
  have hsm : ContDiff ℝ ∞ fun y : Space =>
      overlapFun κ sheets R (latticeCoords N y) - 15 / 16 :=
    ((contDiff_overlapFun hκ hκ₁ hac hR).comp (contDiff_latticeCoords N)).sub contDiff_const
  have hus : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := by
    intro x
    by_cases hx : x = SphereThree.northPole
    · subst hx
      refine (contMDiffAt_const (c := a - 15 / 16)).congr_of_eventuallyEq ?_
      filter_upwards [hW] with z hz
      rcases hcases z with rfl | ⟨y, rfl⟩
      · exact hpole
      · rw [hu, hr y (lt_of_not_ge fun h => hz ⟨y, by simpa using h, rfl⟩)]
    · refine (hsm.contMDiff.contMDiffAt.comp x (Canon.contMDiffOn_ofSphereThree.contMDiffAt
        (isOpen_compl_singleton.mem_nhds hx))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with z hz
      conv_lhs => rw [← Canon.toSphereThree_ofSphereThree hz]
      rw [hu]
      rfl
  have hmain : ∀ c ∈ R, ∃ x₀, 0 ≤ u x₀ ∧
      roundedSide N κ sheets c = connectedComponentIn {x | 0 ≤ u x} x₀ ∧
      frontier (roundedSide N κ sheets c) =
        connectedComponentIn {x | 0 ≤ u x} x₀ ∩ {x | u x = 0} ∧
      ∀ y w, Canon.toSphereThree y ∈ frontier (roundedSide N κ sheets c) →
        fderiv ℝ (fun z => u (Canon.toSphereThree z)) y w = 0 →
        fderiv ℝ (sectorValue N κ sheets (vertexNear N y) (octantOf N y)) y w = 0 := by
    intro c hc
    set h := roundedHeight N κ sheets c
    set Rc : Set Vertex := {c' | SameRegion sheets c c'}
    have hRc : IsRegion sheets Rc := isRegion_sameRegion sheets c
    have hsub : Rc ⊆ R := fun _ hc' => hR.mem_of_sameRegion hc' hc
    have hside : {x | 0 ≤ h x} = roundedSide N κ sheets c :=
      setOf_roundedHeight_nonneg hκ hκ₁ hac
    have hh := (contMDiff_roundedHeight (c₀ := c) hN hκ hκ₁ hac hfin).continuous
    -- on the side of the union the height of one region is that of the union or `-15/16`
    have hdich : ∀ x, 0 ≤ u x → (0 ≤ h x ∧ h x = u x) ∨ h x = -(15 / 16) := by
      intro x hx
      rcases hcases x with rfl | ⟨y, rfl⟩
      · rw [hpole] at hx
        have ha1 : a = 1 := ha.resolve_left fun e => by rw [e] at hx; norm_num at hx
        by_cases hm : SphereThree.northPole ∈ roundedSide N κ sheets c
        · left
          rw [hpole, show h SphereThree.northPole = 1 / 16 by
            rw [show h = roundedHeight N κ sheets c from rfl, roundedHeight_northPole, if_pos hm],
            ha1]
          norm_num
        · right
          rw [show h = roundedHeight N κ sheets c from rfl, roundedHeight_northPole, if_neg hm]
      · rw [hu] at hx ⊢
        rw [show h (Canon.toSphereThree y) = _ from roundedHeight_toSphereThree y]
        have hv : IsNear (vertexNear N y) (latticeCoords N y) := isNear_nearestVertex _
        obtain ⟨o, -, hF, e⟩ :=
          exists_sector_of_lt_overlapFun hκ hκ₁ hac hR hv (p := latticeCoords N y) (by linarith)
        by_cases hoc : octantCube (vertexNear N y) o ∈ Rc
        · left
          have e' : overlapFun κ sheets Rc (latticeCoords N y) =
              overlapFun κ sheets R (latticeCoords N y) := by
            rw [overlapFun_eq_of_lt hκ hκ₁ hac hRc hv hoc (by linarith),
              cutoff_of_ge hF.le, mul_one, e]
          rw [e']
          exact ⟨hx, rfl⟩
        · right
          have : overlapFun κ sheets Rc (latticeCoords N y) = 0 := by
            rw [overlapFun_eq_sum hκ hκ₁ hac hRc hv]
            refine Finset.sum_eq_zero fun o' ho' => ?_
            have hs : ¬SameSector sheets (vertexNear N y) o o' := fun hs =>
              hoc ((hRc.mem_iff_of_sameSector hs).2 (Finset.mem_filter.1 ho').2)
            have hle := sectorFun_add_sectorFun_le
              (p := magnifyAt κ (vertexNear N y) (latticeCoords N y)) hs
            rw [cutoff_of_le (by linarith), mul_zero]
          rw [this]
          norm_num
    have hin : ∀ x, 0 ≤ h x → 0 ≤ u x ∧ h x = u x := by
      have key : roundedSide N κ sheets c ⊆ {x | 0 ≤ u x} := by
        rw [roundedSide]
        refine closure_minimal ?_ (isClosed_le continuous_const hus.continuous)
        rintro _ ⟨y, hy, rfl⟩
        rw [roundedPart_eq_preimage hκ hκ₁ hac] at hy
        show 0 ≤ u (Canon.toSphereThree y)
        rw [hu, sub_nonneg]
        exact ((mem_rounding_subset_iff hκ hκ₁ hac hR hRc hsub).1 hy).1
      intro x hx
      have hxu : 0 ≤ u x := key (hside ▸ hx)
      rcases hdich x hxu with h' | h'
      · exact ⟨hxu, h'.2⟩
      · linarith
    obtain ⟨x₀, hx₀⟩ := (isConnected_roundedSide (c₀ := c) hN hκ hκ₁ hac).nonempty
    have hx₀u : 0 ≤ u x₀ := (hin x₀ (hside ▸ hx₀ : x₀ ∈ {x | 0 ≤ h x})).1
    set C := connectedComponentIn {x | 0 ≤ u x} x₀
    have hC : roundedSide N κ sheets c = C := by
      refine Subset.antisymm ((isConnected_roundedSide hN hκ hκ₁ hac).isPreconnected
        |>.subset_connectedComponentIn hx₀ fun x hx =>
          (hin x (hside ▸ hx : x ∈ {x | 0 ≤ h x})).1) ?_
      intro x hx
      have hsplit : C ⊆ h ⁻¹' Ioi (-(1 / 2)) := by
        refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
          (isOpen_Ioi.preimage hh) (isOpen_Iio.preimage hh)
          (Disjoint.preimage h (Set.disjoint_left.2
            fun z (h₁ : -(1 / 2) < z) (h₂ : z < -(1 / 2)) => lt_asymm h₁ h₂))
          (fun z hz => ?_) ⟨x₀, mem_connectedComponentIn hx₀u, ?_⟩
        · rcases hdich z (connectedComponentIn_subset {x | 0 ≤ u x} x₀ hz) with ⟨h', -⟩ | h'
          · exact .inl (show -(1 / 2) < h z by linarith)
          · exact .inr (show h z < -(1 / 2) by rw [h']; norm_num)
        · have : 0 ≤ h x₀ := (Set.ext_iff.1 hside x₀).2 hx₀
          exact show -(1 / 2) < h x₀ by linarith
      rw [← hside]
      rcases hdich x (connectedComponentIn_subset {x | 0 ≤ u x} x₀ hx) with ⟨h', -⟩ | h'
      · exact h'
      · have := hsplit hx
        simp only [mem_preimage, mem_Ioi, h'] at this
        norm_num at this
    have hedge : frontier (roundedSide N κ sheets c) = C ∩ {x | u x = 0} := by
      rw [frontier_roundedSide_eq hN hκ hκ₁ hac hfin, ← hC, ← hside]
      ext x
      exact ⟨fun (e : h x = 0) => ⟨e.ge, show u x = 0 from (hin x e.ge).2 ▸ e⟩,
        fun ⟨h', e⟩ => show h x = 0 from ((hin x h').2).trans e⟩
    refine ⟨x₀, hx₀u, hC, hedge, fun y w hy hw => ?_⟩
    rw [toSphereThree_mem_frontier_roundedSide_iff hac hκ hκ₁,
      mem_frontier_roundedPart_iff hN hac hκ hκ₁] at hy
    set v := vertexNear N y
    set o := octantOf N y
    have hv : IsNear v (latticeCoords N y) := isNear_nearestVertex _
    have hF : sectorFun sheets v o (magnifyAt κ v (latticeCoords N y)) = 15 / 16 :=
      (sectorValue_eq_magnifyAt v o y).symm.trans hy.2
    have ho : octantCube v o ∈ R := hsub hy.1.1
    obtain ⟨T, hT⟩ := exists_latticeCoords_eq N
    have hlim : Tendsto (latticeCoords N) (𝓝 y) (𝓝 (latticeCoords N y)) :=
      (contDiff_latticeCoords N).continuous.tendsto y
    have hev : (fun z => u (Canon.toSphereThree z)) =ᶠ[𝓝 y]
        fun z => sectorValue N κ sheets v o z - 15 / 16 := by
      filter_upwards [hlim.eventually (eventually_overlapFun_eq hκ hκ₁ hac hR hv ho
          (by rw [hF]; norm_num)),
        contDiff_sectorValue.continuous.continuousAt.eventually
          (lt_mem_nhds (show (7 / 8 : ℝ) < sectorValue N κ sheets v o y by
            rw [sectorValue_eq_magnifyAt, hF]; norm_num))] with z hz hz'
      rw [sectorValue_eq_magnifyAt] at hz'
      rw [hu, hz, cutoff_of_ge hz'.le, mul_one, sectorValue_eq_magnifyAt]
    rwa [hev.fderiv_eq, fderiv_sub_const] at hw
  refine ⟨u, hus, hu, by rw [hpole]; rcases ha with rfl | rfl <;> norm_num, ?_,
    fun x hx => ?_, hmain⟩
  · intro x hx h0
    rcases hcases x with rfl | ⟨y, rfl⟩
    · rw [hpole] at hx
      rcases ha with rfl | rfl <;> norm_num at hx
    have hcomp := mfderiv_comp y (hus.mdifferentiableAt (by simp) :
        MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u (Canon.toSphereThree y))
      (Canon.contMDiff_toSphereThree.mdifferentiableAt (by simp) :
        MDifferentiableAt (𝓡 3) (𝓡 3) Canon.toSphereThree y)
    rw [h0, ContinuousLinearMap.zero_comp, mfderiv_eq_fderiv,
      show u ∘ Canon.toSphereThree = fun y =>
        overlapFun κ sheets R (latticeCoords N y) - 15 / 16 from funext hu,
      fderiv_sub_const] at hcomp
    rw [hu, sub_eq_zero] at hx
    refine fderiv_overlapFun_ne_zero hκ hκ₁ hac hR (p := latticeCoords N y)
      (by rw [hx]; norm_num) (by rw [hx]; norm_num) (ContinuousLinearMap.ext fun w => ?_)
    obtain ⟨T, hT⟩ := exists_latticeCoords_eq N
    have hd : HasFDerivAt (fun y : Space => overlapFun κ sheets R (T y))
        ((fderiv ℝ (overlapFun κ sheets R) (T y)).comp T) y :=
      (((contDiff_overlapFun hκ hκ₁ hac hR).differentiable (by simp)) _).hasFDerivAt.comp y
        T.hasFDerivAt
    rw [← hT] at hcomp
    set back : Space := !₂[w.2.1 / N, w.1 / N, w.2.2 / N]
    have hb : T back = w := by
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      rw [hT]
      simp [latticeCoords, back, hN']
    have e := congrArg (fun l => l back) (hd.fderiv.symm.trans hcomp)
    rw [ContinuousLinearMap.comp_apply, hb, hT] at e
    exact e
  · have hcube : ∀ y : Space, 0 ≤ u (Canon.toSphereThree y) → cubeOf N y ∈ R := fun y hy => by
      rw [hu] at hy
      have hv : IsNear (vertexNear N y) (latticeCoords N y) := isNear_nearestVertex _
      obtain ⟨o, ho, hF, -⟩ :=
        exists_sector_of_lt_overlapFun hκ hκ₁ hac hR hv (p := latticeCoords N y) (by linarith)
      rw [← sectorFun_shrinkPoint hκ hκ₁ hv] at hF
      obtain ⟨b, hb, hs⟩ := exists_octant_of_mem_closedCube (isNear_shrinkPoint hκ hκ₁ hv) hF
        (shrinkPoint_mem_closedCube hκ (mem_closedCube_cubeOf N y))
      exact hb ▸ (hR.mem_iff_of_sameSector hs).1 ho
    have hmem : ∀ y : Space, 0 ≤ u (Canon.toSphereThree y) →
        Canon.toSphereThree y ∈ roundedSide N κ sheets (cubeOf N y) := fun y hy => by
      refine subset_closure ⟨y, ?_, rfl⟩
      rw [roundedPart_eq_preimage hκ hκ₁ hac]
      rw [hu, sub_nonneg] at hy
      refine (mem_rounding_subset_iff hκ hκ₁ hac hR (isRegion_sameRegion _ _)
        fun _ h => hR.mem_of_sameRegion h (hcube y (by rw [hu]; linarith))).2 ⟨hy, ?_⟩
      show SameRegion sheets (cubeOf N y) (cubeAt (latticeCoords N y))
      rw [← cubeOf_eq_cubeAt]
      exact Relation.ReflTransGen.refl
    rcases hcases x with rfl | ⟨y, rfl⟩
    swap
    · exact ⟨_, hcube y hx, hmem y hx⟩
    rw [hpole] at hx
    have ha1 : a = 1 := ha.resolve_left fun e => by rw [e] at hx; norm_num at hx
    have hbig : ∀ y : Space, r < ‖y‖ → 0 ≤ u (Canon.toSphereThree y) := fun y hy => by
      rw [hu, hr y hy, ha1]; norm_num
    obtain ⟨y₀, hy₀⟩ := (Canon.tendsto_toSphereThree_cocompact.eventually hW).exists
    have hy₀r : r < ‖y₀‖ := lt_of_not_ge fun h => hy₀ ⟨y₀, by simpa using h, rfl⟩
    have hc := hcube y₀ (hbig y₀ hy₀r)
    obtain ⟨x₀, -, hC, -⟩ := hmain _ hc
    refine ⟨_, hc, ?_⟩
    set S := Canon.toSphereThree '' {y : Space | r < ‖y‖}
    have hpoleS : SphereThree.northPole ∈ closure S := mem_closure_iff_nhds.2 fun U hU => by
      obtain ⟨y, hy₁, hy₂⟩ :=
        (Canon.tendsto_toSphereThree_cocompact.eventually (inter_mem hU hW)).exists
      exact ⟨_, hy₁, y, lt_of_not_ge fun h => hy₂ ⟨y, by simpa using h, rfl⟩, rfl⟩
    have hconn : IsPreconnected (closure S) :=
      (hS.image _ Canon.continuous_toSphereThree.continuousOn).closure
    have hsubset : closure S ⊆ {x | 0 ≤ u x} :=
      closure_minimal (by rintro _ ⟨y, hy, rfl⟩; exact hbig y hy)
        (isClosed_le continuous_const hus.continuous)
    have hy₀C : Canon.toSphereThree y₀ ∈ connectedComponentIn {x | 0 ≤ u x} x₀ :=
      hC ▸ hmem y₀ (hbig y₀ hy₀r)
    rw [hC, connectedComponentIn_eq hy₀C]
    exact hconn.subset_connectedComponentIn (subset_closure (mem_image_of_mem _ hy₀r)) hsubset
      hpoleS

end FloerLinks.Lattice
