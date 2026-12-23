/-
The reference triangle in the regions of a move of the basepoint.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegions
import Canon.Lemmas.FloerAnalysis.HS.TriangleDifference
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Pairs
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductRegions

/-!
# The reference triangle

Regions of small translates for all indices carry a triangle of index zero between the tuples of
their vertices, whose multiplicities vanish off the regions.

## Main results

* `KnotFloer.SurgeryFormula.MoveRegions.testSet`: the points out of the regions.
* `KnotFloer.SurgeryFormula.dense_compl_three`: three families have dense complement.
* `FloerAnalysis.IsTriangleRegion.mem_interior_of_ball`: the open disc gives interior points.
* `KnotFloer.SurgeryFormula.MoveRegions.exists_reference`: the triangle.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 FloerAnalysis FloerAnalysis.Surgery HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery

/-- **The open disc gives interior points**, where the inverse map of a region has a derivative
that does not vanish. -/
theorem FloerAnalysis.IsTriangleRegion.mem_interior_of_ball {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] {K A B : Set S} {Φ : S → ℂ} {Ψ : ℂ → S}
    (h : IsTriangleRegion K A B Φ Ψ) {z : ℂ} (hz : ‖z‖ < 1) :
    Ψ z ∈ interior K ∧ deriv (fun w => chartAt ℂ (Ψ z) (Ψ w)) z ≠ 0 := by
  have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz
  have hint : Ψ z ∈ interior K := by
    rcases eq_const_or_isOpen_image isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
      h.inv_mdifferentiable with ⟨c, hc⟩ | ho
    · have hh : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by norm_num)
      have := (h.right_inv 0 (by simp)).symm.trans
        ((congrArg Φ ((hc 0 (by simp)).trans (hc _ hh).symm)).trans
          (h.right_inv _ (ball_subset_closedBall hh)))
      norm_num at this
    · exact interior_maximal (h.inv_mapsTo.mono_left ball_subset_closedBall).image_subset
        (ho _ subset_rfl isOpen_ball) (mem_image_of_mem Ψ hzb)
  refine ⟨hint, fun h0 => ?_⟩
  set e := chartAt ℂ (Ψ z)
  have hsrc : Ψ z ∈ e.source := mem_chart_source ℂ _
  have hΦ : DifferentiableAt ℂ (Φ ∘ e.symm) (e (Ψ z)) := mdifferentiableAt_iff_differentiableAt.1
    ((h.mdifferentiable _ (by rwa [e.left_inv hsrc])).comp (e (Ψ z))
      (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ _) (e.map_source hsrc)))
  have hΨ : DifferentiableAt ℂ (fun w => e (Ψ w)) z := mdifferentiableAt_iff_differentiableAt.1
    ((mdifferentiableAt_atlas (chart_mem_atlas ℂ _) hsrc).comp z
      (h.inv_mdifferentiable z hzb))
  have hev : (fun w => (Φ ∘ e.symm) (e (Ψ w))) =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_ball.mem_nhds hzb,
      (h.inv_mdifferentiable z hzb).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc)]
      with w hw hws
    rw [comp_apply, e.left_inv hws, h.right_inv w (ball_subset_closedBall hw), id]
  have := (hΦ.hasDerivAt.comp z hΨ.hasDerivAt).congr_of_eventuallyEq hev.symm
  rw [h0, mul_zero] at this
  exact zero_ne_one (this.unique (hasDerivAt_id z))

end FurtherProofs.RationalSurgery

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {A B C : Fin d → Circle → S}

/-- The points off the three families and out of the regions. -/
def MoveRegions.testSet (R : MoveRegions A B C) : Set S :=
  (⋃ k, R.K k)ᶜ ∩ (circleSet A ∪ circleSet B ∪ circleSet C)ᶜ

/-- Three families have dense complement. -/
theorem dense_compl_three (hA : IsCurveFamily A) (hB : IsCurveFamily B) (hC : IsCurveFamily C) :
    Dense (circleSet A ∪ circleSet B ∪ circleSet C)ᶜ := by
  have hopen : ∀ {c : Fin d → Circle → S}, IsCurveFamily c → IsOpen (circleSet c)ᶜ :=
    fun hc => (isClosed_iUnion_of_finite fun k =>
      (isCompact_range (hc.continuous k)).isClosed).isOpen_compl
  rw [compl_union, compl_union]
  exact ((dense_compl_iUnion_range hA).inter_of_isOpen_left (dense_compl_iUnion_range hB)
    (hopen hA)).inter_of_isOpen_left (dense_compl_iUnion_range hC) ((hopen hA).inter (hopen hB))

variable [Nonempty S]

/-- **The reference triangle of the regions**: its multiplicity is zero out of the regions and
one inside them. -/
theorem MoveRegions.exists_reference (R : MoveRegions A B C) (hA : IsCurveFamily A)
    (hB : IsCurveFamily B) (hC : IsCurveFamily C) :
    ∃ (x : Gen A B) (y : Gen B C) (z₀ : Gen A C)
      (ψ₀ : TriangleClass (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ C)) x.1 y.1 z₀.1)
      (f₀ : S → ℤ),
      x.1 = SymmetricProductSpace.mk (fun k => R.Ψ k (-Complex.I)) ∧
      y.1 = SymmetricProductSpace.mk (fun k => R.Ψ k (-1)) ∧
      z₀.1 = SymmetricProductSpace.mk (fun k => R.Ψ k Complex.I) ∧
      IsTriangleIndex (range ∘ A) (range ∘ B) (range ∘ C) ψ₀ 0 ∧
      HS.IsTriangleMultiplicities A B C ψ₀ f₀ ∧
      (∀ p ∉ circleSet A ∪ circleSet B ∪ circleSet C, (∀ k, p ∉ R.K k) → f₀ p = 0) ∧
      ∀ k (z : ℂ), ‖z‖ < 1 → R.Ψ k z ∉ circleSet A ∪ circleSet B ∪ circleSet C →
        f₀ (R.Ψ k z) = 1 := by
  have hKc : IsClosed (⋃ k, R.K k) := isClosed_iUnion_of_finite fun k =>
    ((R.region k).region.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (R.region k).region.inv_continuousOn).isClosed
  set D : Set S := (⋃ k, R.K k)ᶜ ∩ (circleSet A ∪ circleSet B ∪ circleSet C)ᶜ
  obtain ⟨u, h, hu, hμ, hmult, -⟩ := HS.exists_translateTriangle hA hB hC 1 R.region R.disjoint
    R.other (x := SymmetricProductSpace.mk fun k => R.Ψ k (-Complex.I))
    (y := SymmetricProductSpace.mk fun k => R.Ψ k (-1))
    (v := SymmetricProductSpace.mk fun k => R.Ψ k Complex.I) rfl rfl rfl (D := D)
    ((dense_compl_three hA hB hC).open_subset_closure_inter hKc.isOpen_compl)
    (fun p hp => hp.2) fun p hp k hk => hp.1 (mem_iUnion.2 ⟨k, hk⟩)
  obtain ⟨hx, hy, hv, ha, hb, hc⟩ := id h
  have hmem : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    simp [hz]
  have eI : ‖Complex.I‖ = 1 := Complex.norm_I
  have eI' : ‖-Complex.I‖ = 1 := by rw [norm_neg, eI]
  have e1 : ‖(-1 : ℂ)‖ = 1 := by rw [norm_neg, norm_one]
  refine ⟨⟨_, hx ⟨_, hmem _ eI'⟩ rfl ▸ ha _ eI' (by simp),
      hx ⟨_, hmem _ eI'⟩ rfl ▸ hb _ eI' (by simp) (by simp)⟩,
    ⟨_, hy ⟨_, hmem _ e1⟩ rfl ▸ hb _ e1 (by simp) (by simp),
      hy ⟨_, hmem _ e1⟩ rfl ▸ hc _ e1 (by simp) (by simp)⟩,
    ⟨_, hv ⟨_, hmem _ eI⟩ rfl ▸ ha _ eI (by simp),
      hv ⟨_, hmem _ eI⟩ rfl ▸ hc _ eI (by simp) (by simp)⟩, Quot.mk _ ⟨u, h⟩, ?_⟩
  obtain ⟨f₀, hf₀⟩ := HS.exists_isTriangleMultiplicities (Quot.mk _ ⟨u, h⟩ : TriangleClass
    (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ C)) _ _ _)
  refine ⟨f₀, rfl, rfl, rfl, hμ, hf₀, fun p hp hpK => ?_, fun k z hz hp => ?_⟩
  swap
  · obtain ⟨h₁, h₂, h₃⟩ : (∀ k', R.Ψ k z ∉ range (A k')) ∧ (∀ k', R.Ψ k z ∉ range (B k')) ∧
        ∀ k', R.Ψ k z ∉ range (C k') :=
      ⟨fun _ e => hp (Or.inl (Or.inl (mem_iUnion.2 ⟨_, e⟩))),
        fun _ e => hp (Or.inl (Or.inr (mem_iUnion.2 ⟨_, e⟩))),
        fun _ e => hp (Or.inr (mem_iUnion.2 ⟨_, e⟩))⟩
    refine (existsUnique_isTriangleMultiplicity h₁ h₂ h₃ _).unique (hf₀ _ h₁ h₂ h₃)
      ⟨u, h, rfl, ?_⟩
    have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    have hext : ∀ {w : ℂ}, w ∈ closedBall (0 : ℂ) 1 →
        diskExtension u w = SymmetricProductSpace.mk fun j => R.Ψ j w := fun {w} hw => by
      simp [diskExtension, hw, hu]
    have honly : ∀ {w : ℂ} {j : Fin d}, w ∈ closedBall (0 : ℂ) 1 → R.Ψ j w = R.Ψ k z →
        j = k ∧ w = z := fun {w j} hw e => by
      have hjk : j = k := by
        by_contra hne
        exact disjoint_left.1 (R.disjoint hne) ((R.region j).region.inv_mapsTo hw)
          (e ▸ (R.region k).region.inv_mapsTo hzb)
      subst hjk
      exact ⟨rfl, by rw [← (R.region j).region.right_inv w hw, e,
        (R.region j).region.right_inv z hzb]⟩
    refine ⟨{z}, fun _ => 1, fun w hw => ?_, fun w hw => ?_, by simp⟩
    · rw [Finset.mem_singleton]
      constructor
      · rintro ⟨r, hr, j, hj⟩
        rw [hext hw] at hr
        obtain ⟨π', hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff r _).1 hr
        exact (honly hw (show R.Ψ (π'.symm j) w = R.Ψ k z by
          simpa using (congrFun hπ (π'.symm j)).trans (by simp [hj]))).2
      · rintro rfl
        exact ⟨_, (hext hw).symm, k, rfl⟩
    · obtain rfl := Finset.mem_singleton.1 hw
      refine ⟨hz, fun r hr => ?_, R.Ψ k,
        (ContinuousLinearMap.toSpanSingleton ℂ
          (deriv (fun v => chartAt ℂ (R.Ψ k w) (R.Ψ k v)) w)).restrictScalars ℝ, rfl,
        ((R.region k).region.inv_mdifferentiable _ (mem_ball_zero_iff.2 hz)).continuousAt, ?_, ?_,
        Or.inl rfl, ?_⟩
      · rw [hext hzb] at hr
        obtain ⟨π', hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff r _).1 hr
        refine ⟨π' k, by simpa using (congrFun hπ k).symm, fun j hj => ?_⟩
        have hj' : R.Ψ (π'.symm j) w = R.Ψ k w := by simpa [hj] using congrFun hπ (π'.symm j)
        rw [← (honly hzb hj').1, π'.apply_symm_apply]
      · filter_upwards [closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 hz)] with v hv
        exact ⟨_, (hext hv).symm, k, rfl⟩
      · have hd : DifferentiableAt ℂ (fun v => chartAt ℂ (R.Ψ k w) (R.Ψ k v)) w :=
          mdifferentiableAt_iff_differentiableAt.1
            ((mdifferentiableAt_atlas (chart_mem_atlas ℂ _) (mem_chart_source ℂ _)).comp w
              ((R.region k).region.inv_mdifferentiable _ (mem_ball_zero_iff.2 hz)))
        exact hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ
      · rw [Int.cast_one, one_mul, ModelDisk.det_restrictScalars_toSpanSingleton]
        exact Complex.normSq_pos.2 ((R.region k).region.mem_interior_of_ball hz).2
  have h₁ : ∀ k, p ∉ range (A k) := fun k e => hp (Or.inl (Or.inl (mem_iUnion.2 ⟨k, e⟩)))
  have h₂ : ∀ k, p ∉ range (B k) := fun k e => hp (Or.inl (Or.inr (mem_iUnion.2 ⟨k, e⟩)))
  have h₃ : ∀ k, p ∉ range (C k) := fun k e => hp (Or.inr (mem_iUnion.2 ⟨k, e⟩))
  exact (existsUnique_isTriangleMultiplicity h₁ h₂ h₃ _).unique (hf₀ p h₁ h₂ h₃)
    (hmult p ⟨fun e => (mem_iUnion.1 e).elim hpK, hp⟩)

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
