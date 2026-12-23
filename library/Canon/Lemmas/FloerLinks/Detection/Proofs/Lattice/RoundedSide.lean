/-
Lemmas only: the height of the rounded side of a region in the three-sphere.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Components
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.RoundedTopology

/-!
# The height of a rounded side

The rounded part of a region is the preimage, in mesh coordinates, of the rounding of the class of
its cube.  When the sheets are finitely many, the rounding function is constant outside a ball, so
with that constant at infinity it is a smooth function on the three-sphere, and the rounded side
is where it is at least fifteen sixteenths.

## Main definitions

* `FloerLinks.Lattice.roundedHeight`: the height of a rounded side.

## Main results

* `FloerLinks.Lattice.roundedPart_eq_preimage`: the rounded part is a rounding.
* `FloerLinks.Lattice.setOf_roundedHeight_nonneg`: its side is the rounded side.
* `FloerLinks.Lattice.frontier_roundedSide_eq`: its edge is the frontier.
* `FloerLinks.Lattice.isConnected_roundedSide`: it is connected.
-/

noncomputable section

open Set Metric Filter Topology Grid.Cubical
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {sheets : Set Square} {c₀ : Vertex}

variable (N) in
/-- The cube of a point is the cube of the integral parts of its mesh coordinates. -/
theorem cubeOf_eq_cubeAt (y : Space) : cubeOf N y = cubeAt (latticeCoords N y) := by
  have key : ∀ q, normalCoord q (cubeOf N y) = ⌊pointCoord q (latticeCoords N y)⌋ := fun q => by
    have hs : (octantOf N y).side q =
        decide ((normalCoord q (vertexNear N y) : ℝ) ≤ pointCoord q (latticeCoords N y)) := by
      cases q <;> rfl
    obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_sub_nearestVertex (latticeCoords N y) q)
    rw [cubeOf, normalCoord_octantCube, hs, eq_comm, Int.floor_eq_iff]
    unfold vertexNear
    split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> push_cast <;>
      constructor <;> linarith
  exact ext_normalCoord fun q => (key q).trans (by cases q <;> rfl)

/-- The share of a sector in space is read in magnified mesh coordinates. -/
theorem sectorValue_eq_magnifyAt (v : Vertex) (o : Octant) (y : Space) :
    sectorValue N κ sheets v o y = sectorFun sheets v o (magnifyAt κ v (latticeCoords N y)) :=
  rfl

/-- Mesh coordinates are smooth. -/
theorem contDiff_latticeCoords (N : ℕ) : ContDiff ℝ ∞ (latticeCoords N) :=
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun y : Space => y i * (N : ℝ) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.mul contDiff_const
  (h 1).prodMk ((h 0).prodMk (h 2))

/-- **The rounded part is the rounding of the class of its cube**, in mesh coordinates. -/
theorem roundedPart_eq_preimage (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w) :
    roundedPart N κ sheets c₀ =
      latticeCoords N ⁻¹' rounding κ sheets {c | SameRegion sheets c₀ c} := by
  have hR := isRegion_sameRegion sheets c₀
  ext y
  have hv : IsNear (vertexNear N y) (latticeCoords N y) := isNear_nearestVertex _
  constructor
  · rintro ⟨hr, hF⟩
    change (15 / 16 : ℝ) ≤ overlapFun κ sheets _ (latticeCoords N y)
    rw [sectorValue_eq_magnifyAt] at hF
    rw [overlapFun_eq_of_lt hκ hκ₁ hac hR hv hr (by linarith), cutoff_of_ge (by linarith), mul_one]
    exact hF
  · intro (h : 15 / 16 ≤ overlapFun κ sheets _ (latticeCoords N y))
    obtain ⟨o, ho, hF, e⟩ := exists_sector_of_lt_overlapFun hκ hκ₁ hac hR hv (by linarith)
    rw [← sectorFun_shrinkPoint hκ hκ₁ hv] at hF
    obtain ⟨a, ha, hs⟩ := exists_octant_of_mem_closedCube (isNear_shrinkPoint hκ hκ₁ hv) hF
      (shrinkPoint_mem_closedCube hκ (mem_closedCube_cubeAt (latticeCoords N y)))
    rw [← cubeOf_eq_cubeAt] at ha
    obtain rfl : a = octantOf N y := octantCube_injective _ ha.symm
    refine ⟨ho.trans hs.sameRegion, ?_⟩
    rw [sectorValue_eq_magnifyAt, sectorFun, sector_eq_of_sameSector hs, ← sectorFun, ← e]
    exact h

/-- Finitely many sheets leave the rounding function constant outside a ball. -/
theorem exists_radius_overlapFun_const (hN : 0 < N) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ w, IsAcuteAt sheets w) (hfin : sheets.Finite) :
    ∃ r a : ℝ, (a = 0 ∨ a = 1) ∧ ∀ y : Space, r < ‖y‖ →
      overlapFun κ sheets {c | SameRegion sheets c₀ c} (latticeCoords N y) = a := by
  obtain ⟨r₀, hr₀⟩ := exists_radius_of_sectorValue_lt_one (κ := κ) hN hfin
  obtain ⟨r₁, hr₁⟩ := exists_radius_mem_roundedPart (c₀ := c₀) hN hac hκ hκ₁ hfin
  have hR := isRegion_sameRegion sheets c₀
  have key : ∀ y : Space, r₀ < ‖y‖ →
      (y ∈ roundedPart N κ sheets c₀ → overlapFun κ sheets {c | SameRegion sheets c₀ c}
        (latticeCoords N y) = 1) ∧
      (y ∉ roundedPart N κ sheets c₀ → overlapFun κ sheets {c | SameRegion sheets c₀ c}
        (latticeCoords N y) = 0) := by
    intro y hy
    have hv : IsNear (vertexNear N y) (latticeCoords N y) := isNear_nearestVertex _
    have hone : sectorFun sheets (vertexNear N y) (octantOf N y)
        (magnifyAt κ (vertexNear N y) (latticeCoords N y)) = 1 :=
      le_antisymm (sectorFun_le_one _) (not_lt.1 fun h => hy.not_ge (hr₀ y h))
    refine ⟨fun hmem => ?_, fun hmem => ?_⟩
    · rw [overlapFun_eq_of_lt hκ hκ₁ hac hR hv hmem.1 (by rw [hone]; norm_num), hone,
        cutoff_of_ge (by norm_num), one_mul]
    · classical
      rw [overlapFun_eq_sum hκ hκ₁ hac hR hv]
      refine Finset.sum_eq_zero fun o ho => ?_
      have hs : ¬SameSector sheets (vertexNear N y) (octantOf N y) o := fun hs =>
        hmem ⟨(Finset.mem_filter.1 ho).2.trans hs.sameRegion.symm, by
          rw [sectorValue_eq_magnifyAt, hone]; norm_num⟩
      have hle := sectorFun_add_sectorFun_le
        (p := magnifyAt κ (vertexNear N y) (latticeCoords N y)) hs
      rw [cutoff_of_le (by linarith), mul_zero]
  rcases hr₁ with h | h
  · exact ⟨max r₀ r₁, 1, .inr rfl, fun y hy => (key y ((le_max_left _ _).trans_lt hy)).1
      (h y ((le_max_right _ _).trans_lt hy))⟩
  · exact ⟨max r₀ r₁, 0, .inl rfl, fun y hy => (key y ((le_max_left _ _).trans_lt hy)).2
      (h y ((le_max_right _ _).trans_lt hy))⟩

variable (N κ sheets c₀) in
open Classical in
/-- The height of the rounded side: the rounding function less fifteen sixteenths, and at the
point at infinity the value that it has near it. -/
def roundedHeight : SphereThree → ℝ :=
  Function.extend Canon.toSphereThree
    (fun y => overlapFun κ sheets {c | SameRegion sheets c₀ c} (latticeCoords N y) - 15 / 16)
    fun _ => if SphereThree.northPole ∈ roundedSide N κ sheets c₀ then 1 / 16 else -(15 / 16)

/-- The height at a point of space. -/
theorem roundedHeight_toSphereThree (y : Space) :
    roundedHeight N κ sheets c₀ (Canon.toSphereThree y) =
      overlapFun κ sheets {c | SameRegion sheets c₀ c} (latticeCoords N y) - 15 / 16 :=
  Canon.isOpenEmbedding_toSphereThree.injective.extend_apply _ _ y

/-- The height at infinity. -/
theorem roundedHeight_northPole [Decidable (SphereThree.northPole ∈ roundedSide N κ sheets c₀)] :
    roundedHeight N κ sheets c₀ SphereThree.northPole =
      if SphereThree.northPole ∈ roundedSide N κ sheets c₀ then 1 / 16 else -(15 / 16) := by
  rw [roundedHeight, Function.extend_apply' _ _ _ fun ⟨y, hy⟩ =>
    Canon.toSphereThree_ne_northPole y hy]
  split_ifs <;> rfl

/-- **The side of the height is the rounded side.** -/
theorem setOf_roundedHeight_nonneg (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w) :
    {x | 0 ≤ roundedHeight N κ sheets c₀ x} = roundedSide N κ sheets c₀ := by
  classical
  ext x
  by_cases hx : x = SphereThree.northPole
  · subst hx
    change 0 ≤ roundedHeight N κ sheets c₀ SphereThree.northPole ↔ _
    rw [roundedHeight_northPole]
    split_ifs with h <;> simp [h]
  · obtain ⟨y, rfl⟩ : x ∈ range Canon.toSphereThree := by
      rw [Canon.range_toSphereThree]
      exact hx
    rw [toSphereThree_mem_roundedSide_iff hac hκ hκ₁, roundedPart_eq_preimage hκ hκ₁ hac]
    change 0 ≤ roundedHeight N κ sheets c₀ (Canon.toSphereThree y) ↔ _
    rw [roundedHeight_toSphereThree, sub_nonneg]
    rfl

/-- Near infinity the height is constant. -/
theorem eventually_roundedHeight_eq_northPole (hN : 0 < N) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ w, IsAcuteAt sheets w) (hfin : sheets.Finite) :
    ∀ᶠ x in 𝓝 SphereThree.northPole,
      roundedHeight N κ sheets c₀ x = roundedHeight N κ sheets c₀ SphereThree.northPole := by
  classical
  obtain ⟨r, a, ha, hr⟩ := exists_radius_overlapFun_const (c₀ := c₀) hN hκ hκ₁ hac hfin
  have hW : (Canon.toSphereThree '' closedBall (0 : Space) r)ᶜ ∈ 𝓝 SphereThree.northPole :=
    ((isCompact_closedBall (0 : Space) r).image Canon.continuous_toSphereThree).isClosed
      |>.isOpen_compl.mem_nhds fun ⟨z, _, hz⟩ => Canon.toSphereThree_ne_northPole z hz
  have hpt : ∀ y : Space, Canon.toSphereThree y ∈
    (Canon.toSphereThree '' closedBall (0 : Space) r)ᶜ →
      overlapFun κ sheets {c | SameRegion sheets c₀ c} (latticeCoords N y) = a := fun y hy =>
    hr y (lt_of_not_ge fun h => hy ⟨y, by simpa using h, rfl⟩)
  have hpole : SphereThree.northPole ∈ roundedSide N κ sheets c₀ ↔ a = 1 := by
    constructor
    · intro h
      obtain ⟨z, hz, y, hy, rfl⟩ := mem_closure_iff_nhds.1 h _ hW
      rw [roundedPart_eq_preimage hκ hκ₁ hac] at hy
      rcases ha with rfl | rfl
      · have : (15 / 16 : ℝ) ≤ 0 := hpt y hz ▸ hy
        norm_num at this
      · rfl
    · intro e
      refine mem_closure_iff_nhds.2 fun U hU => ?_
      obtain ⟨y, hy₁, hy₂⟩ := (((Canon.tendsto_toSphereThree_cocompact).eventually
        (inter_mem hU hW))).exists
      exact ⟨_, hy₁, y, by
        rw [roundedPart_eq_preimage hκ hκ₁ hac]
        change (15 / 16 : ℝ) ≤ _
        rw [hpt y hy₂, e]
        norm_num, rfl⟩
  filter_upwards [hW] with x hx
  by_cases hne : x = SphereThree.northPole
  · rw [hne]
  · obtain ⟨y, rfl⟩ : x ∈ range Canon.toSphereThree := by
      rw [Canon.range_toSphereThree]
      exact hne
    rw [roundedHeight_toSphereThree, hpt y hx, roundedHeight_northPole, if_congr hpole rfl rfl]
    rcases ha with rfl | rfl <;> norm_num

/-- The height is smooth. -/
theorem contMDiff_roundedHeight (hN : 0 < N) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ w, IsAcuteAt sheets w) (hfin : sheets.Finite) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (roundedHeight N κ sheets c₀) := by
  intro x
  by_cases hx : x = SphereThree.northPole
  · subst hx
    exact contMDiffAt_const.congr_of_eventuallyEq
      (eventually_roundedHeight_eq_northPole hN hκ hκ₁ hac hfin)
  · have hg : ContDiff ℝ ∞ fun y : Space =>
        overlapFun κ sheets {c | SameRegion sheets c₀ c} (latticeCoords N y) - 15 / 16 :=
      ((contDiff_overlapFun hκ hκ₁ hac (isRegion_sameRegion _ _)).comp
        (contDiff_latticeCoords N)).sub contDiff_const
    refine (hg.contMDiff.contMDiffAt.comp x (Canon.contMDiffOn_ofSphereThree.contMDiffAt
      (isOpen_compl_singleton.mem_nhds hx))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with z hz
    conv_lhs => rw [← Canon.toSphereThree_ofSphereThree hz]
    rw [roundedHeight_toSphereThree]
    rfl

/-- The height has no critical zero. -/
theorem mfderiv_roundedHeight_ne_zero (hN : 0 < N) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ w, IsAcuteAt sheets w) (hfin : sheets.Finite) {x : SphereThree}
    (hx : roundedHeight N κ sheets c₀ x = 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (roundedHeight N κ sheets c₀) x ≠ 0 := by
  classical
  have hne : x ≠ SphereThree.northPole := by
    rintro rfl
    rw [roundedHeight_northPole] at hx
    split_ifs at hx <;> norm_num at hx
  obtain ⟨y, rfl⟩ : x ∈ range Canon.toSphereThree := by
    rw [Canon.range_toSphereThree]
    exact hne
  intro h0
  have hR := isRegion_sameRegion sheets c₀
  have hh := (contMDiff_roundedHeight (c₀ := c₀) hN hκ hκ₁ hac hfin).mdifferentiableAt
    (x := Canon.toSphereThree y) (by simp)
  have ht : MDifferentiableAt (𝓡 3) (𝓡 3) Canon.toSphereThree y :=
    Canon.contMDiff_toSphereThree.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp y hh ht
  rw [h0, ContinuousLinearMap.zero_comp, mfderiv_eq_fderiv,
    show roundedHeight N κ sheets c₀ ∘ Canon.toSphereThree = fun y =>
      overlapFun κ sheets {c | SameRegion sheets c₀ c} (latticeCoords N y) - 15 / 16 from
    funext roundedHeight_toSphereThree, fderiv_sub_const] at hcomp
  rw [roundedHeight_toSphereThree, sub_eq_zero] at hx
  have hreg := fderiv_overlapFun_ne_zero hκ hκ₁ hac hR (p := latticeCoords N y)
    (by rw [hx]; norm_num) (by rw [hx]; norm_num)
  refine hreg (ContinuousLinearMap.ext fun w => ?_)
  set back : Space := !₂[w.2.1 / N, w.1 / N, w.2.2 / N]
  obtain ⟨T, hT⟩ := exists_latticeCoords_eq N
  have hd : HasFDerivAt (fun y : Space =>
      overlapFun κ sheets {c | SameRegion sheets c₀ c} (T y))
      ((fderiv ℝ (overlapFun κ sheets {c | SameRegion sheets c₀ c}) (T y)).comp T) y :=
    (((contDiff_overlapFun hκ hκ₁ hac hR).differentiable (by simp)) _).hasFDerivAt.comp y
      T.hasFDerivAt
  rw [← hT] at hcomp
  have e := congrArg (fun l => l back) (hd.fderiv.symm.trans hcomp)
  have hb : T back = w := by
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    rw [hT]
    simp [latticeCoords, back, hN']
  rw [ContinuousLinearMap.comp_apply, hb, hT] at e
  exact e

/-- **The edge is the frontier of the rounded side.** -/
theorem frontier_roundedSide_eq (hN : 0 < N) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ w, IsAcuteAt sheets w) (hfin : sheets.Finite) :
    frontier (roundedSide N κ sheets c₀) = {x | roundedHeight N κ sheets c₀ x = 0} := by
  rw [← setOf_roundedHeight_nonneg hκ hκ₁ hac]
  set h := roundedHeight N κ sheets c₀
  have hc := (contMDiff_roundedHeight (c₀ := c₀) hN hκ hκ₁ hac hfin).continuous
  refine Subset.antisymm (fun x hx => (frontier_le_subset_eq continuous_const hc hx).symm)
    fun x (hx : h x = 0) => ⟨subset_closure hx.ge, fun hi => ?_⟩
  refine mfderiv_roundedHeight_ne_zero hN hκ hκ₁ hac hfin hx ?_
  have hmin : IsLocalMin h x := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hi] with z hz
    exact hx.trans_le hz
  exact IsLocalMin.mfderiv_eq_zero hmin

/-- **The rounded side is connected.** -/
theorem isConnected_roundedSide (hN : 0 < N) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ w, IsAcuteAt sheets w) : IsConnected (roundedSide N κ sheets c₀) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  let back : ℝ × ℝ × ℝ → Space := fun p => !₂[p.2.1 / N, p.1 / N, p.2.2 / N]
  have hback : Continuous back := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop
  have e : roundedPart N κ sheets c₀ =
      back '' rounding κ sheets {c | SameRegion sheets c₀ c} := by
    rw [roundedPart_eq_preimage hκ hκ₁ hac]
    refine Subset.antisymm (fun y hy => ⟨_, hy, ?_⟩) ?_
    · ext i
      fin_cases i <;> simp [back, latticeCoords, hN']
    · rintro y ⟨p, hp, rfl⟩
      have : latticeCoords N (back p) = p := by simp [latticeCoords, back, hN']
      rwa [mem_preimage, this]
  rw [roundedSide, e]
  exact (((isPathConnected_rounding hκ hκ₁ hac (isRegion_sameRegion sheets c₀) (c := c₀)
    Relation.ReflTransGen.refl fun _ h => h).isConnected.image back hback.continuousOn).image _
      Canon.continuous_toSphereThree.continuousOn).closure

end FloerLinks.Lattice

end
