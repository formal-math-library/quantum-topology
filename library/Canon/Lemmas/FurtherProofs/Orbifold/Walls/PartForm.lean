/-
Self-dual two-forms on the parts of a four-orbifold between walls.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Pasted
import Canon.Lemmas.FurtherProofs.Orbifold.CompactSets
import Canon.Lemmas.FurtherProofs.Orbifold.OpenPart
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.StaticForms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.StretchedForms
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Thin
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Passage

/-!
# Two-forms on the parts between walls

Let a self-dual two-form of length one on a four-orbifold have bounded derivatives near each point,
off the singular ones, and let it not depend on the place near some walls.  Then the two-form with
the same components on the part between the walls has complex structures of the forms, and it is
given at the ends.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.IsBoundedAt`: two-forms with bounded derivatives.

## Main result

* `FurtherProofs.Orbifold.WallPart.exists_twoForm`: **the two-form on the part**.
-/

open scoped Manifold NNReal Topology
open Filter Set
open FurtherProofs.InstantonKnot (IsThin fieldForm translate)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle.Ends

section Bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 4} {C : ℝ≥0}

/-- The derivative of the two-form `w` is bounded near the point `x`, off the singular points. -/
def MetricFrame.IsBoundedAt (T : MetricFrame I X 4) (C : ℝ≥0)
    (w : X → PiLp 2 fun _ : Fin 3 => ℝ) (x : X) : Prop :=
  ∀ᶠ z in 𝓝 x, lift z ∈ (regular : Set (Cover I X)) →
    (MetricBundle.trivial T ℝ).values.IsSmoothAt (fun z => fieldForm (w z)) z ∧
      ‖(MetricBundle.trivial T ℝ).values.gradient (fun z => fieldForm (w z)) z‖ ≤ C

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' 4}
  {j : OpenPartialHomeomorph X' X}

/-- Two-forms with bounded derivatives are carried along identifications. -/
theorem MetricFrame.IsIdentification.isBoundedAt [I.Boundaryless] [I'.Boundaryless]
    (h : T'.IsIdentification T j) {x : X'} (hx : x ∈ j.source)
    {w : X → PiLp 2 fun _ : Fin 3 => ℝ} (hw : T.IsBoundedAt C w (j x))
    {w' : X' → PiLp 2 fun _ : Fin 3 => ℝ} (hww' : w' =ᶠ[𝓝 x] w ∘ j) : T'.IsBoundedAt C w' x := by
  have h1 := (h.trivial (V := ℝ)).values
  filter_upwards [(j.continuousAt hx).eventually hw, j.open_source.mem_nhds hx,
    eventually_eventually_nhds.2 hww'] with z hz hzj hz' hr
  obtain ⟨h2, h3⟩ := hz ((h.isPositive.lift_mem_regular_iff hzj).2 hr)
  have h4 : (fun z => fieldForm (w' z)) =ᶠ[𝓝 z] (fun z => fieldForm (w z)) ∘ j :=
    hz'.mono fun _ => congrArg fieldForm
  refine ⟨((h1.isSmoothAt_comp_iff hzj).2 h2).congr_of_eventuallyEq h4,
    (congrArg norm ((PiLp.ext fun i => MetricBundle.deriv_congr_of_eventuallyEq h4 i).trans
      (h1.gradient_comp hzj h2.isDiffAt))).trans_le h3⟩

/-- Two-forms with bounded derivatives are so in the frames of another metric. -/
theorem MetricFrame.IsBoundedAt.exists_stretch [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [I.Boundaryless] {w : X → PiLp 2 fun _ : Fin 3 => ℝ} {x : X} (h : T.IsBoundedAt C w x)
    (hw : ∀ᶠ z in 𝓝 x, ‖w z‖ = 1) (G : T.Stretch) : ∃ C', (T.stretch G).IsBoundedAt C' w x := by
  obtain ⟨L, hL, -, hxL⟩ := exists_isCompact_cover (I := I) (isCompact_singleton (x := x))
    isOpen_univ (subset_univ _)
  obtain ⟨C', hC'⟩ := exists_norm_gradient_stretch_le G (hL.image continuous_proj) C
  refine ⟨C', ?_⟩
  filter_upwards [h, hw, (isOpenMap_proj _ isOpen_interior).mem_nhds (hxL rfl)] with z hz h1 hzL hr
  exact hC' w z (image_mono interior_subset hzL) h1 (hz hr).1 (hz hr).2

end Bounds

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ} {κ : Type} {N : κ → SliceDatum (𝓡 3)}
  {w : ∀ k, Wall F (N k) r} {ε : κ → ℝ}

/-- **The two-form with the same components** on the part between walls. -/
theorem WallPart.exists_twoForm (X : WallPart w ε) (hr : 0 ≤ r)
    (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hs : IsSharp (𝓘(ℝ, ℝ).prod (𝓡 3)) M)
    {Ω : M → PiLp 2 fun _ : Fin 3 => ℝ} (hΩ : ∀ x ∈ X.part, ‖Ω x‖ = 1)
    (h : ∀ x ∈ X.part, ∃ C : ℝ≥0, ∀ᶠ z in 𝓝 x,
      lift z ∈ (regular : Set (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) M)) →
        (MetricBundle.trivial T ℝ).values.IsSmoothAt (fun z => fieldForm (Ω z)) z ∧
          ‖(MetricBundle.trivial T ℝ).values.gradient (fun z => fieldForm (Ω z)) z‖ ≤ C)
    {v : ∀ k, (N k).UnitForm}
    (hv : ∀ k, ∀ p ∈ (w k).map.source, Ω ((w k).map p) = (v k).toFun p.2) :
    ∃ u : X.bundle.TwoForm, (∀ x, u.toFun x = Ω x) ∧ X.ends.IsAtEnds v u ∧
      ∃ (C : Set X.part) (c : ℝ≥0), X.frame.IsRoughTwoForm C c u.toFun ∧
        ∀ K, IsCompact K → IsThin X.frame.cover (proj ⁻¹' (K ∩ C)) := by
  have hM' : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) X.part :=
    hasOrder_two_iff.1 fun y => (hasOrder_two_iff.2 hM y.1).openPart
  have he (k) (p : ℝ × (N k).Slice) (hp : 0 < ε k * p.1) :
      Ω ((X.ends.endAt k).map p) = (v k).toFun p.2 := by
    rw [X.isPiece.coe_map k p hp]
    exact hv k _ ((w k).sign_mul_mem_source hr (X.ends.sign_mul_self k) hp p.2)
  have hep (k) := (X.ends.endAt k).isIdentification.toIsIdentification
  have h1 (x : X.part) (hx : ∀ k, ε k * (w k).place x < r + 1) :
      ∃ C, X.frame.IsBoundedAt C (fun x => Ω x) x := by
    obtain ⟨G, j, -, -, hj, hj', hj''⟩ := X.isPiece.exists_isIdentification
    obtain ⟨C, hC⟩ := h x x.2
    obtain ⟨C', hC'⟩ := MetricFrame.IsBoundedAt.exists_stretch (w := Ω) hC
      (eventually_of_mem (X.part.2.mem_nhds x.2) hΩ) G
    have hxj : x ∈ j.source := hj.superset hx
    refine ⟨C', hj''.toIsIdentification.isBoundedAt (w := Ω) hxj ?_ ?_⟩
    · rwa [hj' x hxj]
    · filter_upwards [j.open_source.mem_nhds hxj] with z hz using congrArg Ω (hj' z hz).symm
  -- the points near the walls
  have h2 (x : X.part) : ∃ C, X.frame.IsBoundedAt C (fun x => Ω x) x := by
    by_cases hx : ∀ k, ε k * (w k).place x < r + 1
    · exact h1 x hx
    push Not at hx
    obtain ⟨k, hk⟩ := hx
    obtain ⟨t, ht, y, rfl⟩ := X.isPiece.exists_map_eq k hr (x := x) (by linarith)
    obtain ⟨t', ht', h3⟩ := exists_endPlace_eq hr (p := 0) (by linarith) (by linarith)
    have hε (t : ℝ) : ε k * (ε k * t) = t := by
      rw [← mul_assoc, X.ends.sign_mul_self, one_mul]
    have hsrc {t : ℝ} (ht : 0 < t) : (ε k * t, y) ∈ (X.ends.endAt k).map.source := by
      rwa [(X.ends.endAt k).mem_source_map, hε]
    obtain ⟨C, hC⟩ := h1 ((X.ends.endAt k).map (ε k * t', y)) fun l => by
      by_cases hkl : k = l
      · subst hkl
        rw [X.isPiece.place_map k hr ht' y, h3]
        linarith
      · linarith [X.isPiece.place_le hkl (X.isPiece.mem_core k hr
          ((X.ends.endAt k).map.map_source (hsrc ht')))]
    have h4 : (N k).frame.cylinder.IsBoundedAt C (fun p => (v k).toFun p.2) (ε k * t', y) := by
      refine (hep k).isBoundedAt (hsrc ht') hC ?_
      filter_upwards [(X.ends.endAt k).map.open_source.mem_nhds (hsrc ht')] with p hp using
        (he k p (((X.ends.endAt k).mem_source_map p).1 hp)).symm
    have h5 : (N k).frame.cylinder.IsBoundedAt C (fun p => (v k).toFun p.2) (ε k * t, y) := by
      refine ((N k).frame.isIdentification_translate (ε k * t' - ε k * t)).isBoundedAt
        (mem_univ _) (w := fun p => (v k).toFun p.2) ?_ (.of_forall fun p => rfl)
      convert h4 using 1
      exact Prod.ext (add_sub_cancel _ _) rfl
    refine ⟨C, (hep k).symm.isBoundedAt ((X.ends.endAt k).map.map_source (hsrc ht))
      (w := fun p => (v k).toFun p.2) ?_ ?_⟩
    · rwa [(X.ends.endAt k).map.left_inv (hsrc ht)]
    · filter_upwards [(X.ends.endAt k).map.open_target.mem_nhds
        ((X.ends.endAt k).map.map_source (hsrc ht))] with z hz
      have h6 := he k _ (((X.ends.endAt k).mem_source_map _).1 ((X.ends.endAt k).map.map_target hz))
      rwa [(X.ends.endAt k).map.right_inv hz] at h6
  let S : Set X.part := {x | lift x ∉ (regular : Set (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) X.part))}
  have hS (K : Set X.part) (hK : IsCompact K) : IsThin X.frame.cover (proj ⁻¹' (K ∩ S)) := by
    have h3 : proj ⁻¹' (K ∩ S) = proj ⁻¹' K ∩
        (regular : Set (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) X.part))ᶜ :=
      ext fun y => and_congr_right fun _ => lift_mem_regular_iff.not
    rw [h3]
    exact InstantonKnot.isThin_of_countable (A := fun _ : Unit => regularᶜ)
      (fun _ => X.frame.isThin_compl_regular_of_isLocallyDouble hM' (hs.openPart _))
      ((hK.isClosed.preimage continuous_proj).inter isOpen_regular.isClosed_compl) fun y hy =>
        mem_iUnion.2 ⟨(), hy.2⟩
  obtain ⟨c, hc⟩ : ∃ c, X.frame.IsRoughTwoForm S c (fun x => Ω x) := by
    refine X.ends.exists_isRoughTwoForm (R := 0)
      (fun k y s t hs ht => (he k (s, y) hs).trans (he k (t, y) ht).symm)
      (fun k y s t hs ht h => ?_) fun x => ?_
    · have h3 {t : ℝ} (ht : 0 < ε k * t) :=
        (hep k).isPositive.lift_mem_regular_iff (((X.ends.endAt k).mem_source_map (t, y)).2 ht)
      exact fun h4 => h ((h3 hs).2 ((h3 ht).1 h4))
    · obtain ⟨C, hC⟩ := h2 x
      exact ⟨C, hC.mono fun z hz hzS => hz (not_not.1 hzS)⟩
  obtain ⟨u, hu⟩ := QuaternionBundle.exists_twoForm (F := X.bundle) hS hc fun x => hΩ x x.2
  exact ⟨u, congrFun hu, ⟨0, fun k p hp => (congrFun hu _).trans (he k p hp)⟩, S, c, hu ▸ hc, hS⟩

end FurtherProofs.Orbifold
