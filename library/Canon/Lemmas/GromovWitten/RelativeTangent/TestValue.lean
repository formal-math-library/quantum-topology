/-
Values of lifts at points of converging curves.
-/
import Canon.Lemmas.GromovWitten.RelativeTangent.DiscLimit
import Canon.Lemmas.GromovWitten.Tangent.LiftCoordinate

/-!
# Values of lifts

A lift of a curve to a chart carries a point of the curve to one of a model curve.  This may be a
test point; a function of the test points gives then a value of the lift.  It is continuous in the
lift and the point.

## Main definitions

* `GromovWitten.ChartLift.testValue`.

## Main results

* `GromovWitten.TendsToLift.tendsto_testValue`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli RiemannSurface

noncomputable section

namespace GromovWitten

variable {g n d : ℕ} {c : OrbifoldChart d (StableNodalCurve.Moduli g n)} {K : CurveChart c}
  {C : StableNodalCurve g n}

/-- The value of the function `b` at the test point to which the lift carries `u`, or zero. -/
def ChartLift.testValue (r : ChartLift K C) (b : K.centre.carrier → ℂ) (u : C.carrier) : ℂ :=
  extend (fun y : K.discs.testSet (3 / 2) => K.discs.corePoint
    (K.discs.familyParam (K.param r.point)) (K.discs.norm_familyParam_lt _) y) (fun y => b y) 0
    (r.iso.toEquiv u)

/-- The value when the point is carried to a test point. -/
theorem ChartLift.testValue_eq (r : ChartLift K C) (b : K.centre.carrier → ℂ) {u : C.carrier}
    {y : K.centre.carrier} (hy : y ∈ K.discs.testSet (3 / 2)) (h : K.discs.corePoint
      (K.discs.familyParam (K.param r.point)) (K.discs.norm_familyParam_lt _) y = r.iso.toEquiv u) :
    r.testValue b u = b y := by
  rw [testValue, ← h]
  exact Injective.extend_apply (fun y y' hyy => Subtype.ext (CoverDiscs.corePoint_injOn _
    (K.discs.testSet_subset_core (by norm_num) y.2) (K.discs.testSet_subset_core (by norm_num) y'.2)
      hyy)) _ _ (⟨y, hy⟩ : K.discs.testSet (3 / 2))

/-- The value when it is not. -/
theorem ChartLift.testValue_eq_zero (r : ChartLift K C) (b : K.centre.carrier → ℂ) {u : C.carrier}
    (h : ∀ y ∈ K.discs.testSet (3 / 2), b y ≠ 0 → K.discs.corePoint
      (K.discs.familyParam (K.param r.point)) (K.discs.norm_familyParam_lt _) y ≠ r.iso.toEquiv u) :
    r.testValue b u = 0 := by
  by_cases hy : ∃ y ∈ K.discs.testSet (3 / 2), K.discs.corePoint
      (K.discs.familyParam (K.param r.point)) (K.discs.norm_familyParam_lt _) y = r.iso.toEquiv u
  · obtain ⟨y, hy, hyu⟩ := hy
    rw [r.testValue_eq b hy hyu]
    exact not_not.1 fun hb => h y hy hb hyu
  · exact extend_apply' _ _ _ fun ⟨y, hyu⟩ => hy ⟨y, y.2, hyu⟩

variable {D : ℕ → StableNodalCurve g n} {h : ∀ k, C.carrier → (D k).carrier}
  {r : ∀ k, ChartLift K (D k)} {s : ChartLift K C}
  {H : ∀ k, (K.curve s.point).carrier → (K.curve (r k).point).carrier}

/-- **The values of converging lifts** at converging points converge. -/
theorem TendsToLift.tendsto_testValue (hr : TendsToLift h r s H) {b : K.centre.carrier → ℂ}
    (hb : Continuous b) (hbs : tsupport b ⊆ K.discs.testSet (3 / 2)) {u : ∀ k, (D k).carrier}
    {u₀ : C.carrier} (hu₀ : u₀ ∉ C.branchSet ∪ range C.mark)
    (hu : ∀ V ∈ 𝓝 u₀, ∀ᶠ k in atTop, u k ∈ h k '' V) :
    Tendsto (fun k => (r k).testValue b (u k)) atTop (𝓝 (s.testValue b u₀)) := by
  -- the images of the points
  have key : ∀ V ∈ 𝓝 (s.iso.toEquiv u₀), ∀ᶠ k in atTop, (r k).iso.toEquiv (u k) ∈ H k '' V :=
    fun V hV => by
      obtain ⟨N, hN, hev⟩ := hr.tendsToIsoBy _ hu₀ V hV
      filter_upwards [hev, hu N hN] with k hk ⟨x, hx, hxu⟩
      rw [← hxu]
      exact hk hx
  by_cases hs : ∃ y ∈ K.discs.testSet (3 / 2), K.discs.corePoint
      (K.discs.familyParam (K.param s.point)) (K.discs.norm_familyParam_lt _) y = s.iso.toEquiv u₀
  · obtain ⟨y₀, hy₀, hyu⟩ := hs
    rw [s.testValue_eq b hy₀ hyu]
    refine fun S hS => mem_map.2 ?_
    have hW : b ⁻¹' S ∩ K.discs.testSet (3 / 2) ∈ 𝓝 y₀ := inter_mem (hb.continuousAt hS)
      ((K.discs.isOpen_testSet (by norm_num)).mem_nhds hy₀)
    filter_upwards [key _ (hyu ▸ image_corePoint_mem_nhds K.discs (K.param s.point) hW
      inter_subset_right), hr.isModelLimit.apply_corePoint] with k ⟨_, ⟨y, hy, rfl⟩, hyk⟩ hk
    rw [mem_preimage, (r k).testValue_eq b hy.2 ((hk y hy.2).symm.trans hyk)]
    exact hy.1
  · rw [s.testValue_eq_zero b fun y hy _ hyu => hs ⟨y, hy, hyu⟩]
    refine tendsto_const_nhds.congr' ?_
    -- the support and a neighbourhood of the limit are disjoint
    have := K.centre.compactSpace
    have := (K.curve s.point).compactSpace
    set A : Set (K.curve s.point).carrier := K.discs.corePoint
      (K.discs.familyParam (K.param s.point)) (K.discs.norm_familyParam_lt _) '' tsupport b
    have hA : IsCompact A := (isClosed_tsupport b).isCompact.image_of_continuousOn
      ((CoverDiscs.continuousOn_corePoint _).mono (hbs.trans
        (K.discs.testSet_subset_core (by norm_num))))
    set Z := (K.curve s.point).branchSet ∪ range (K.curve s.point).mark
    have hZ : Z.Finite := (finite_branchSet _).union (finite_range _)
    have hAZ : Disjoint A Z := disjoint_left.2 fun _ ⟨y, hy, hyz⟩ => hyz ▸
      corePoint_notMem_special K.discs K.normalises (K.param s.point) (hbs hy)
    obtain ⟨B, hB, hBs, hBc⟩ := local_compact_nhds
      ((hA.isClosed.union hZ.isClosed).isOpen_compl.mem_nhds (x := s.iso.toEquiv u₀) (by
        rintro (⟨y, hy, hyu⟩ | hu)
        · exact hs ⟨y, hbs hy, hyu⟩
        · exact hu₀ (s.iso.toEquiv.injective.mem_set_image.1
            (s.isNodalIso.image_special.superset hu))))
    filter_upwards [key B hB, hr.isModelLimit.apply_corePoint,
      hr.isModelLimit.isNearLimit.eventually_injOn (hA.union hBc) (hAZ.union_left
        (disjoint_left.2 fun x hx hxZ => hBs hx (.inr hxZ)))] with k ⟨z, hz, hzu⟩ hk hinj
    refine ((r k).testValue_eq_zero b fun y hy hby hyu => ?_).symm
    have hyA := mem_image_of_mem (K.discs.corePoint (K.discs.familyParam (K.param s.point))
      (K.discs.norm_familyParam_lt _)) (subset_tsupport b hby)
    refine hBs hz (.inl ?_)
    rwa [← hinj.2 (.inl hyA) (.inr hz) ((hk y hy).trans (hyu.trans hzu.symm))]

end GromovWitten
