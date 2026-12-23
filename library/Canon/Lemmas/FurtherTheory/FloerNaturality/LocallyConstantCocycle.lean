/-
Locally constant cocycles on a simply connected space.
-/
import Mathlib.Algebra.Group.Basic
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Locally constant cocycles on a simply connected space

A locally constant cocycle with values in a group, for an open covering of a simply connected and
locally path-connected space, is the coboundary of locally constant functions on the sets of the
covering.

## Main results

* `FurtherTheory.FloerNaturality.exists_mul_eq_of_cocycle`: the cocycle splits.
-/

open Filter Set Topology

namespace FurtherTheory.FloerNaturality

variable {X ι G : Type*} [TopologicalSpace X] [Group G]

/-- **A locally constant cocycle on a simply connected space splits.** -/
theorem exists_mul_eq_of_cocycle [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i) {g : ι → ι → X → G}
    (hg : ∀ i j, ∀ x ∈ U i ∩ U j, ∀ᶠ y in 𝓝 x, g i j y = g i j x)
    (hmul : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, g j k x * g i j x = g i k x) :
    ∃ c : ι → X → G, (∀ i, ∀ x ∈ U i, ∀ᶠ y in 𝓝 x, c i y = c i x) ∧
      ∀ i j, ∀ x ∈ U i ∩ U j, g i j x * c i x = c j x := by
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  choose idx hidx using hcover
  have hself : ∀ i, ∀ x ∈ U i, g i i x = 1 := fun i x hx =>
    mul_eq_left.1 (hmul i i i x ⟨⟨hx, hx⟩, hx⟩)
  let Z : FiberBundleCore ι X G :=
    { baseSet := U
      isOpen_baseSet := hU
      indexAt := idx
      mem_baseSet_at := hidx
      coordChange := fun i j x v => g i j x * v
      coordChange_self := fun i x hx v => by rw [hself i x hx, one_mul]
      continuousOn_coordChange := fun i j p hp => by
        have h1 : ∀ᶠ q in 𝓝 p, g i j q.1 = g i j p.1 :=
          continuousAt_fst.eventually (hg i j p.1 hp.1)
        have h2 : ∀ᶠ q in 𝓝 p, q.2 = p.2 :=
          continuousAt_snd.eventually (p := fun v => v = p.2)
            (by rw [nhds_discrete]; exact eventually_pure.2 rfl)
        have h3 : (fun _ => g i j p.1 * p.2) =ᶠ[𝓝 p] fun q : X × G => g i j q.1 * q.2 :=
          (h1.and h2).mono fun q hq => (congrArg₂ (· * ·) hq.1 hq.2).symm
        exact (continuousAt_const.congr h3).continuousWithinAt
      coordChange_comp := fun i j k x hx v => by rw [← mul_assoc, hmul i j k x hx] }
  have hcov : IsCoveringMap Z.proj := FiberBundle.isCoveringMap (F := G) (E := Z.Fiber)
  obtain ⟨a₀⟩ : Nonempty X := inferInstance
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id X) a₀
    ⟨a₀, (1 : G)⟩ rfl
  have hFx : ∀ x, (F x).1 = x := fun x => congrFun hF x
  refine ⟨fun i x => (Z.localTriv i (F x)).2, fun i x hx => ?_, fun i j x hx => ?_⟩
  · have hc : ContinuousAt (fun y => (Z.localTriv i (F y)).2) x :=
      continuousAt_snd.comp (((Z.localTriv i).continuousOn.continuousAt
        ((Z.localTriv i).open_source.mem_nhds ((Z.mem_localTriv_source i _).2
          ((hFx x).symm ▸ hx)))).comp F.continuous.continuousAt)
    have h1 := hc.eventually (p := fun v => v = (Z.localTriv i (F x)).2)
      (by rw [nhds_discrete]; exact eventually_pure.2 rfl)
    exact h1
  · have key : ∀ e : Z.TotalSpace, e.1 = x → g i j x * (g (idx e.1) i e.1 * (show G from e.2)) =
        g (idx e.1) j e.1 * (show G from e.2) := by
      rintro e rfl
      rw [← mul_assoc, hmul _ _ _ _ ⟨⟨hidx _, hx.1⟩, hx.2⟩]
    exact key (F x) (hFx x)

open CategoryTheory in
/-- **Locally constant objects of a category on a simply connected space are constant**: if over
the sets of an open covering there are locally constant objects, with compatible and locally
constant isomorphisms over the intersections, then there are compatible and locally constant
isomorphisms of one object with all of them. -/
theorem exists_iso_of_locallyConstant {C : Type*} [Category C] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) {A : ι → X → C} (f : ∀ i j x, x ∈ U i → x ∈ U j → (A i x ≅ A j x))
    (hf : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j), ∀ᶠ y in 𝓝 x, ∀ (hi' : y ∈ U i) (hj' : y ∈ U j),
      (⟨(A i y, A j y), f i j y hi' hj'⟩ : Σ Z : C × C, Z.1 ≅ Z.2) =
        ⟨(A i x, A j x), f i j x hi hj⟩)
    (hmul : ∀ i j k x (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k),
      f i j x hi hj ≪≫ f j k x hj hk = f i k x hi hk) :
    ∃ (A₀ : C) (s : ∀ i x, x ∈ U i → (A₀ ≅ A i x)),
      (∀ i j x (hi : x ∈ U i) (hj : x ∈ U j), s i x hi ≪≫ f i j x hi hj = s j x hj) ∧
      ∀ i x (hi : x ∈ U i), ∀ᶠ y in 𝓝 x, ∀ hi' : y ∈ U i,
        (⟨A i y, s i y hi'⟩ : Σ Z : C, A₀ ≅ Z) = ⟨A i x, s i x hi⟩ := by
  classical
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨i₀, hi₀⟩ := hcover x₀
  set A₀ := A i₀ x₀
  have hiso : ∀ i x, x ∈ U i → Nonempty (A₀ ≅ A i x) := by
    let P : X → Prop := fun x => ∀ i, x ∈ U i → Nonempty (A₀ ≅ A i x)
    have key : ∀ i x, x ∈ U i → (P x ↔ Nonempty (A₀ ≅ A i x)) := fun i x hi =>
      ⟨fun h => h i hi, fun ⟨e⟩ j hj => ⟨e ≪≫ f i j x hi hj⟩⟩
    have hP : IsLocallyConstant P := (IsLocallyConstant.iff_eventually_eq P).2 fun x => by
      obtain ⟨i, hi⟩ := hcover x
      filter_upwards [(hU i).mem_nhds hi, hf i i x hi hi] with y hy hfy
      have hA : A i y = A i x := congrArg (fun z => z.1.1) (hfy hy hy)
      rw [eq_iff_iff, key i y hy, key i x hi, hA]
    have h₀ : P x₀ := (key i₀ x₀ hi₀).2 ⟨Iso.refl _⟩
    exact fun i x hi => (hP.apply_eq_of_preconnectedSpace x x₀ ▸ h₀ : P x) i hi
  let r : ∀ Z : C, Nonempty (A₀ ≅ Z) → (A₀ ≅ Z) := fun Z hZ => hZ.some
  let h : (Σ Z : C × C, Z.1 ≅ Z.2) → (A₀ ≅ A₀) := fun e =>
    if he : Nonempty (A₀ ≅ e.1.1) ∧ Nonempty (A₀ ≅ e.1.2) then
      r e.1.1 he.1 ≪≫ e.2 ≪≫ (r e.1.2 he.2).symm else Iso.refl A₀
  let g : ι → ι → X → Aut A₀ := fun i j x =>
    if hx : x ∈ U i ∧ x ∈ U j then h ⟨(A i x, A j x), f i j x hx.1 hx.2⟩ else 1
  have hg : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j), g i j x = h ⟨(A i x, A j x), f i j x hi hj⟩ :=
    fun i j x hi hj => dif_pos ⟨hi, hj⟩
  have hh : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j), h ⟨(A i x, A j x), f i j x hi hj⟩ =
      r (A i x) (hiso i x hi) ≪≫ f i j x hi hj ≪≫ (r (A j x) (hiso j x hj)).symm :=
    fun i j x hi hj => dif_pos ⟨hiso i x hi, hiso j x hj⟩
  have hhmul : ∀ i j k x (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k),
      h ⟨(A i x, A j x), f i j x hi hj⟩ ≪≫ h ⟨(A j x, A k x), f j k x hj hk⟩ =
        h ⟨(A i x, A k x), f i k x hi hk⟩ := fun i j k x hi hj hk => by
    rw [hh, hh, hh, ← hmul i j k x hi hj hk]
    refine Iso.ext ?_
    simp
  obtain ⟨c, hc, hcg⟩ : ∃ c : ι → X → (A₀ ≅ A₀),
      (∀ i, ∀ x ∈ U i, ∀ᶠ y in 𝓝 x, c i y = c i x) ∧ ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j),
        c i x ≪≫ h ⟨(A i x, A j x), f i j x hi hj⟩ = c j x := by
    obtain ⟨c, hc, hcg⟩ := exists_mul_eq_of_cocycle hU hcover (g := g) (fun i j x hx => by
      filter_upwards [hf i j x hx.1 hx.2, (hU i).mem_nhds hx.1, (hU j).mem_nhds hx.2]
        with y hy hyi hyj
      rw [hg i j y hyi hyj, hg i j x hx.1 hx.2, hy hyi hyj]) fun i j k x hx => by
        rw [hg i j x hx.1.1 hx.1.2, hg j k x hx.1.2 hx.2, hg i k x hx.1.1 hx.2]
        exact hhmul i j k x hx.1.1 hx.1.2 hx.2
    exact ⟨c, hc, fun i j x hi hj => hg i j x hi hj ▸ hcg i j x ⟨hi, hj⟩⟩
  refine ⟨A₀, fun i x hi => c i x ≪≫ r (A i x) (hiso i x hi), fun i j x hi hj => ?_,
    fun i x hi => ?_⟩
  · beta_reduce
    rw [← hcg i j x hi hj, hh]
    refine Iso.ext ?_
    simp
  · filter_upwards [hc i x hi, hf i i x hi hi] with y hy hfy hyi
    have hA : A i y = A i x := congrArg (fun z => z.1.1) (hfy hyi hyi)
    have key : ∀ (Z : C) (hZ : Nonempty (A₀ ≅ Z)) (a : A₀ ≅ A₀), Z = A i x → a = c i x →
        (⟨Z, a ≪≫ r Z hZ⟩ : Σ Z : C, A₀ ≅ Z) =
          ⟨A i x, c i x ≪≫ r (A i x) (hiso i x hi)⟩ := by
      rintro _ hZ _ rfl rfl
      rfl
    exact key _ (hiso i y hyi) _ hA hy

end FurtherTheory.FloerNaturality
