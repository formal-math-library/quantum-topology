/-
Non-negative triangle domains of a winding frame: the longitude and the radius across the band.
-/
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.FloerAnalysis.HS.Windows
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.SurgeryLabel
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingFrame

/-!
# Non-negative domains along the radius of the longitude

A triangle domain of the lower circles, the winding family and the cores that does not jump
across the longitude outside the band extends over it.  Along the radius of the longitude the
winding curve is crossed once for each turn, so below the band the value is the one at `w` less
the turns missed, `a - k`, and above it the one at `z` less those in excess, `k - a`.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.halfBands`: the closed half bands.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.exists_extension_of_noJump`: over a middle family.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- A real number that is no integer has the floor of its neighbours. -/
theorem eventually_floor_eq {r : ℝ} (h : ∀ n : ℤ, r ≠ n) : ∀ᶠ y in 𝓝 r, ⌊y⌋ = ⌊r⌋ := by
  filter_upwards [Ioo_mem_nhds ((Int.floor_le r).lt_of_ne (h _).symm) (Int.lt_floor_add_one r)]
    with y hy
  exact Int.floor_eq_iff.2 ⟨hy.1.le, hy.2⟩

/-- Two angles differ by no whole number of turns when their points differ. -/
theorem sub_div_ne_intCast {x θ : ℝ} (h : Circle.exp x ≠ Circle.exp θ) (n : ℤ) :
    (x - θ) / (2 * π) ≠ n := fun e =>
  h (Circle.exp_eq_exp.2 ⟨n, by rw [div_eq_iff (by positivity)] at e; linarith⟩)

/-- The passages through an angle that is no end of the path are those through its neighbours. -/
theorem eventually_crossCount_eq {θ s t : ℝ} (hs : Circle.exp s ≠ Circle.exp θ)
    (ht : Circle.exp t ≠ Circle.exp θ) :
    ∀ᶠ φ in 𝓝 θ, crossCount φ s t = crossCount θ s t := by
  have h : ∀ x, Circle.exp x ≠ Circle.exp θ →
      ∀ᶠ φ in 𝓝 θ, ⌊(x - φ) / (2 * π)⌋ = ⌊(x - θ) / (2 * π)⌋ := fun x hx =>
    (show ContinuousAt (fun φ => (x - φ) / (2 * π)) θ by fun_prop).eventually
      (eventually_floor_eq (sub_div_ne_intCast hx))
  filter_upwards [h s hs, h t ht] with φ e₁ e₂
  rw [crossCount, crossCount, e₁, e₂]

/-- Angles of one connected set of the circle that misses the ends of a window count alike in
it. -/
theorem windowCount_eq_of_isPreconnected {θ₁ θ₂ : ℝ} {P : Set Circle} (hP : IsPreconnected P)
    (h₁ : Circle.exp θ₁ ∉ P) (h₂ : Circle.exp θ₂ ∉ P) {x y : ℝ} (hx : Circle.exp x ∈ P)
    (hy : Circle.exp y ∈ P) : HS.windowCount θ₁ θ₂ x = HS.windowCount θ₁ θ₂ y := by
  set W : Circle → ℤ := fun u => HS.windowCount θ₁ θ₂ (Complex.arg u) with hW
  have hval : ∀ z, W (Circle.exp z) = HS.windowCount θ₁ θ₂ z := fun z =>
    HS.windowCount_eq_of_exp_eq (Circle.exp_arg _)
  have hc : ContinuousOn W P := by
    intro u hu
    obtain ⟨z, rfl⟩ := Circle.exp_surjective u
    have hne : ∀ θ, Circle.exp θ ∉ P → ∀ᶠ v in 𝓝 z,
        ⌊(v - θ) / (2 * π)⌋ = ⌊(z - θ) / (2 * π)⌋ := fun θ hθ =>
      (show ContinuousAt (fun v => (v - θ) / (2 * π)) z by fun_prop).eventually
        (eventually_floor_eq (sub_div_ne_intCast fun e : Circle.exp z = _ => hθ (e ▸ hu)))
    refine (continuousWithinAt_const (b := HS.windowCount θ₁ θ₂ z)).congr_of_eventuallyEq ?_
      (hval z)
    refine mem_of_superset (mem_nhdsWithin_of_mem_nhds
      (isLocalHomeomorph_circleExp.isOpenMap.image_mem_nhds ((hne θ₁ h₁).and (hne θ₂ h₂)))) ?_
    rintro _ ⟨v, ⟨e₁, e₂⟩, rfl⟩
    change W (Circle.exp v) = _
    rw [hval, HS.windowCount, HS.windowCount, e₁, e₂]
  rw [← hval, ← hval]
  exact hP.constant hc hx hy

namespace WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)
  {a b : ℕ}

/-- The closed half bands about the cores. -/
def halfBands : Set S :=
  ⋃ j, F.band j '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))

/-- They are closed. -/
theorem isClosed_halfBands [T2Space S] : IsClosed F.halfBands :=
  isClosed_iUnion_of_finite fun j => (F.isBand j).isClosed_image_middle

/-- A point of a band is in the half bands exactly when its height is at most a half. -/
theorem band_mem_halfBands_iff {j : Fin d} {p : ℝ × ℝ} (hp : |p.2| < 1) :
    F.band j p ∈ F.halfBands ↔ |p.2| ≤ 1 / 2 := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨j, p, ⟨mem_univ _, abs_le.1 h⟩, rfl⟩⟩
  obtain ⟨i, q, ⟨-, hq⟩, he⟩ := mem_iUnion.1 h
  have hq' : |q.2| ≤ 1 / 2 := abs_le.2 hq
  obtain rfl := F.band_disjoint i j q p (hq'.trans_lt (by norm_num)) hp he
  rwa [← ((F.isBand i).injective q p (hq'.trans_lt (by norm_num)) hp he).1]

/-- A point of a band off its middle circle is on no core. -/
theorem band_notMem_core {j : Fin d} {p : ℝ × ℝ} (hp : |p.2| < 1) (h0 : p.2 ≠ 0) :
    F.band j p ∉ circleSet F.core := by
  intro h
  obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
  obtain ⟨r, -, hr⟩ := F.exists_core_eq i u
  rw [hr] at hu
  obtain rfl := F.band_disjoint i j (r, 0) p (by simp) hp hu
  exact h0 ((F.isBand i).injective (r, 0) p (by simp) hp hu).1.symm

variable [RiemannSurface S]

omit [RiemannSurface S] in
/-- A crossing tuple is read by angles on the lower circles. -/
theorem exists_lowerAngles {σ : Fin d → Circle}
    (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) :
    ∃ par : Fin d → ℝ, SymmetricProductSpace.mk (fun i => F.lower i (Circle.exp (par i))) =
      SymmetricProductSpace.mk fun j => F.core j (σ j) := by
  obtain ⟨e, he⟩ := hσ
  choose u hu using he
  refine ⟨fun i => Complex.arg (u (e.symm i)), (mk_fibres _ _).2 ⟨e, funext fun j => ?_⟩⟩
  simp only [comp_apply, Circle.exp_arg, Equiv.symm_apply_apply]
  exact (hu j).symm

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The regions are the complement of the curves. -/
theorem regions_eq_compl (A B C : Set S) : (univ \ (A ∪ B)) \ C = (A ∪ B ∪ C)ᶜ := by
  ext x
  simp [not_or]

/-- **Extension over a middle family.**  A domain of the lower circles, the family `ξ` and the
cores that is non-negative and does not jump across `ξ` outside the half bands has there one
value near every point off the lower circles and the cores. -/
theorem exists_extension_of_noJump {f : S → ℤ} {ξ : Fin d → Circle → S}
    (hξ : CurveFamily.IsCurveFamily ξ)
    {x y v : SymmetricProductSpace S d} (hdom : HS.IsTriangleDomain F.lower ξ F.core x y v f)
    (hnn : ∀ u ∈ (univ \ (circleSet F.lower ∪ circleSet ξ)) \ circleSet F.core, 0 ≤ f u)
    (hj : ∀ u ∈ (univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands, u ∈ circleSet ξ →
      ∃ j φ, u = ξ j (Circle.exp φ) ∧ HasJump f (ξ j) φ 0) :
    ∃ g : S → ℤ,
      ContinuousOn g ((univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands) ∧
        ∀ u ∈ (univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands,
          0 ≤ g u ∧ ∀ᶠ y in 𝓝 u,
            y ∈ (univ \ (circleSet F.lower ∪ circleSet ξ)) \ circleSet F.core → f y = g u := by
  set T := (univ \ (circleSet F.lower ∪ circleSet ξ)) \ circleSet F.core with hT
  have hA : IsClosed (circleSet F.lower) :=
    isClosed_iUnion_of_finite fun i => F.isCurveFamily_lower.isClosed_range i
  have hC : IsClosed (circleSet F.core) :=
    isClosed_iUnion_of_finite fun i => F.isCurveFamily_core.isClosed_range i
  have hB : IsClosed (circleSet ξ) := isClosed_iUnion_of_finite fun i => hξ.isClosed_range i
  have hTc := regions_eq_compl (circleSet F.lower) (circleSet ξ) (circleSet F.core)
  have hconst := hdom.const
  rw [hTc] at hconst
  have hclosed := (hA.union hB).union hC
  have hloc : ∀ u ∈ (univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands,
      u ∈ closure T ∧ ∃ l, ∀ᶠ y in 𝓝 u, y ∈ T → f y = l := by
    intro u hu'
    obtain ⟨⟨-, hu⟩, huH⟩ := hu'
    by_cases huB : u ∈ circleSet ξ
    · obtain ⟨j, φ, rfl, hj⟩ := hj u ⟨⟨mem_univ _, hu⟩, huH⟩ huB
      obtain ⟨hcl, l, hl⟩ := HS.exists_eventually_eq_of_hasJump_zero hclosed hconst
        hξ (hA.union hC) (subset_union_right.trans subset_union_left)
        (fun x hx => by rcases hx with (hx | hx) | hx <;> tauto) hu hj
      rw [hT, hTc]
      exact ⟨hcl, l, hl⟩
    · have huT : u ∈ T := ⟨⟨mem_univ _, not_or.2 ⟨fun h => hu (Or.inl h), huB⟩⟩,
        fun h => hu (Or.inr h)⟩
      exact ⟨subset_closure huT, f u,
        (HS.eventually_eq_of_components hclosed hconst (by rwa [hT, hTc] at huT)).mono
          fun _ hy _ => hy⟩
  choose! hcl l hl using hloc
  have hlim : ∀ u ∈ (univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands,
      Tendsto f (𝓝[T] u) (𝓝 (l u)) := fun u hu =>
    tendsto_const_nhds.congr' ((eventually_nhdsWithin_iff.2 (hl u hu)).mono fun _ h => h.symm)
  refine ⟨extendFrom T f, continuousOn_extendFrom hcl fun u hu => ⟨_, hlim u hu⟩, fun u hu => ?_⟩
  rw [extendFrom_eq (hcl u hu) (hlim u hu)]
  obtain ⟨y, hy, hyT⟩ := mem_closure_iff_nhds.1 (hcl u hu) _ (hl u hu)
  exact ⟨hy hyT ▸ hnn y hyT, hl u hu⟩

end WindingFrame

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
