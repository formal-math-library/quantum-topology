/-
Reading off the crossings of a path with disjoint flat discs.
-/
import Canon.Lemmas.FundamentalGroup.CocyclePatch
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Twist

/-!
# Crossings with flat discs

For sites with disjoint flat discs and elements `x i` of a group there is a multiplicative homotopy
invariant function on the paths that avoid the boundary circles of the discs: a path off the discs
has the value `1`, and a path through the `i`-th disc from below the value `x i`.

## Main definitions

* `FurtherProofs.HaydenSundberg.IsDiscSites`: sites with disjoint flat discs.
* `FurtherProofs.HaydenSundberg.IsCrossingCocycle`: the function on paths.

## Main results

* `FurtherProofs.HaydenSundberg.IsDiscSites.exists_isCrossingCocycle`: it exists.
-/

noncomputable section

open Set Metric Topology Function

namespace FurtherProofs.HaydenSundberg

/-- The flat disc of the model space. -/
def flatDisc : Set (ℂ × ℝ) := closedBall 0 1 ×ˢ {0}

theorem isCompact_flatDisc : IsCompact flatDisc := (isCompact_closedBall 0 1).prod isCompact_singleton

theorem flatDisc_subset_twistCylinder : flatDisc ⊆ twistCylinder :=
  prod_mono_right (singleton_subset_iff.2 ⟨le_rfl, zero_le_one⟩)

theorem twistCircle_subset_flatDisc : twistCircle ⊆ flatDisc := fun _ hp =>
  ⟨mem_closedBall_zero_iff.2 hp.1.le, hp.2⟩

/-- A point of the flat disc off the circle lies over the open disc. -/
theorem fst_mem_ball_of_mem_flatDisc {p : ℂ × ℝ} (hp : p ∈ flatDisc) (hp' : p ∉ twistCircle) :
    p.1 ∈ ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hp.1).lt_of_ne fun h => hp' ⟨h, hp.2⟩)

variable {M ι H : Type*} {κ : ι → ℂ × ℝ → M} [Group H]

/-- The flat discs of the sites. -/
def siteDisc (κ : ι → ℂ × ℝ → M) (i : ι) : Set M := κ i '' flatDisc

theorem twistCircles_subset : twistCircles κ ⊆ ⋃ i, siteDisc κ i :=
  iUnion_mono fun _ => image_mono twistCircle_subset_flatDisc

/-- The open cylinder of a site, less the discs of the other sites. -/
def crossingRegion (κ : ι → ℂ × ℝ → M) (i : ι) : Set M :=
  κ i '' (ball 0 1 ×ˢ univ) \ ⋃ j ∈ ({i}ᶜ : Set ι), siteDisc κ j

open Classical in
/-- The value `x i` above the disc of the `i`-th site and `1` below it. -/
def sideLabel (κ : ι → ℂ × ℝ → M) (x : ι → H) (i : ι) (y : M) : H :=
  if ∃ p : ℂ × ℝ, 0 < p.2 ∧ κ i p = y then x i else 1

variable [TopologicalSpace M]

/-- Sites with disjoint flat discs. -/
structure IsDiscSites (κ : ι → ℂ × ℝ → M) : Prop where
  /-- The sites are open embeddings of the model space. -/
  isOpenEmbedding (i : ι) : IsOpenEmbedding (κ i)
  /-- The discs are disjoint. -/
  disjoint : Pairwise (onFun Disjoint (siteDisc κ))

/-- A function on paths that reads off the crossings with the discs of the sites: `x i` for a
crossing of the `i`-th disc from below. -/
structure IsCrossingCocycle (κ : ι → ℂ × ℝ → M) (x : ι → H)
    (Ψ : ∀ a b : M, Path a b → H) : Prop where
  /-- Off the circles the function is multiplicative and homotopy invariant. -/
  isCocycleOn : VanKampen.IsCocycleOn (twistCircles κ)ᶜ Ψ
  /-- Paths off the discs have the value `1`. -/
  eq_one {a b : M} (p : Path a b) (hp : ∀ t, p t ∉ ⋃ i, siteDisc κ i) : Ψ _ _ p = 1
  /-- Paths through one disc. -/
  eq_sideLabel (i : ι) {a b : M} (p : Path a b) (hp : ∀ t, p t ∈ crossingRegion κ i) :
    Ψ _ _ p = (sideLabel κ x i a)⁻¹ * sideLabel κ x i b

namespace IsDiscSites

variable (hκ : IsDiscSites κ)
include hκ

/-- The discs are compact. -/
theorem isCompact_siteDisc (i : ι) : IsCompact (siteDisc κ i) :=
  isCompact_flatDisc.image (hκ.isOpenEmbedding i).continuous

theorem sideLabel_apply (x : ι → H) (i : ι) (p : ℂ × ℝ) :
    sideLabel κ x i (κ i p) = if 0 < p.2 then x i else 1 := by
  classical
  refine if_congr ⟨fun ⟨q, hq, e⟩ => ?_, fun h => ⟨p, h, rfl⟩⟩ rfl rfl
  exact (hκ.isOpenEmbedding i).injective e ▸ hq

variable [T2Space M] [Finite ι]

/-- The discs form a closed set. -/
theorem isClosed_biUnion_siteDisc (s : Set ι) : IsClosed (⋃ j ∈ s, siteDisc κ j) :=
  s.toFinite.isClosed_biUnion fun j _ => (hκ.isCompact_siteDisc j).isClosed

theorem isOpen_crossingRegion (i : ι) : IsOpen (crossingRegion κ i) :=
  ((hκ.isOpenEmbedding i).isOpenMap _ (isOpen_ball.prod isOpen_univ)).sdiff
    (hκ.isClosed_biUnion_siteDisc _)

omit [T2Space M] [Finite ι] in
/-- Near the points of the cylinder of a site that are not on its disc the label is constant. -/
theorem eventually_sideLabel_eq (x : ι → H) {i : ι} {y : M} (hy : y ∈ crossingRegion κ i)
    (hy' : y ∉ siteDisc κ i) : ∀ᶠ z in 𝓝 y, sideLabel κ x i z = sideLabel κ x i y := by
  obtain ⟨⟨p, hp, rfl⟩, -⟩ := hy
  have hp2 : p.2 ≠ 0 := fun h => hy' ⟨p, ⟨ball_subset_closedBall hp.1, h⟩, rfl⟩
  rw [← (hκ.isOpenEmbedding i).map_nhds_eq, Filter.eventually_map]
  have h : ∀ᶠ q : ℂ × ℝ in 𝓝 p, (0 < q.2 ↔ 0 < p.2) := by
    rcases hp2.lt_or_gt with h | h
    · filter_upwards [continuous_snd.continuousAt.eventually_lt_const h] with q hq
      exact iff_of_false hq.not_gt h.not_gt
    · filter_upwards [continuous_snd.continuousAt.eventually_const_lt h] with q hq
      exact iff_of_true hq h
  filter_upwards [h] with q hq
  simp only [hκ.sideLabel_apply, hq]

omit [T2Space M] [Finite ι] in
/-- The regions of the crossings and the complement of the discs cover the complement of the
circles. -/
theorem compl_twistCircles_eq : (twistCircles κ)ᶜ =
    ⋃ i : Option ι, i.elim (⋃ i, siteDisc κ i)ᶜ (crossingRegion κ) := by
  ext y
  simp only [mem_compl_iff, mem_iUnion, Option.exists, Option.elim]
  constructor
  · intro hy
    by_cases h : ∃ i, y ∈ siteDisc κ i
    · obtain ⟨i, p, hp, rfl⟩ := h
      refine Or.inr ⟨i, ⟨p, ⟨fst_mem_ball_of_mem_flatDisc hp fun h => hy
        (mem_iUnion.2 ⟨i, p, h, rfl⟩), trivial⟩, rfl⟩, fun h => ?_⟩
      obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (hκ.disjoint hj) hj' ⟨p, hp, rfl⟩
    · exact Or.inl h
  · rintro (h | ⟨i, ⟨p, hp, rfl⟩, h'⟩) hy
    · exact h (mem_iUnion.1 (twistCircles_subset hy))
    · obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 hy
      by_cases hji : j = i
      · subst hji
        obtain rfl := (hκ.isOpenEmbedding j).injective e
        exact (mem_ball_zero_iff.1 hp.1).ne hq.1
      · exact h' (mem_iUnion₂.2 ⟨j, hji, q, twistCircle_subset_flatDisc hq, e⟩)

/-- **Reading off crossings.** -/
theorem exists_isCrossingCocycle (x : ι → H) :
    ∃ Ψ : ∀ a b : M, Path a b → H, IsCrossingCocycle κ x Ψ := by
  have hcl : IsClosed (⋃ i, siteDisc κ i) := by simpa using hκ.isClosed_biUnion_siteDisc univ
  have hloc : ∀ i, ∀ y ∈ crossingRegion κ i, y ∉ siteDisc κ i →
      ∀ᶠ z in 𝓝 y, sideLabel κ x i z = sideLabel κ x i y := fun i y =>
    hκ.eventually_sideLabel_eq x
  have hne : ∀ i j, i ≠ j → ∀ y ∈ crossingRegion κ i, y ∉ siteDisc κ j := fun i j hij y hy h =>
    hy.2 (mem_iUnion₂.2 ⟨j, hij.symm, h⟩)
  obtain ⟨Ψ, h1, h2⟩ := VanKampen.exists_isCocycleOn_iUnion
    (U := fun i : Option ι => i.elim (⋃ i, siteDisc κ i)ᶜ (crossingRegion κ))
    (fun i => by cases i with
      | none => exact hcl.isOpen_compl
      | some i => exact hκ.isOpen_crossingRegion i)
    (fun i => i.elim (fun _ => 1) (sideLabel κ x)) (by
      rintro (_ | i) (_ | j) y ⟨hi, hj⟩
      · exact .of_forall fun _ => rfl
      · filter_upwards [hloc j y hj fun h => hi (mem_iUnion.2 ⟨j, h⟩)] with z hz
        exact congrArg (· * _) hz
      · filter_upwards [hloc i y hi fun h => hj (mem_iUnion.2 ⟨i, h⟩)] with z hz
        exact congrArg (_ * ·⁻¹) hz
      · by_cases hij : i = j
        · subst hij
          exact .of_forall fun _ => (mul_inv_cancel _).trans (mul_inv_cancel _).symm
        · filter_upwards [hloc i y hi (hne j i (Ne.symm hij) y hj), hloc j y hj (hne i j hij y hi)]
            with z hz hz'
          exact congrArg₂ (· * ·⁻¹) hz' hz)
  refine ⟨Ψ, ⟨hκ.compl_twistCircles_eq ▸ h1, fun p hp => ?_, fun i _ _ p hp => h2 (some i) p hp⟩⟩
  exact (h2 none p hp).trans (by simp)

end IsDiscSites

end FurtherProofs.HaydenSundberg

end
