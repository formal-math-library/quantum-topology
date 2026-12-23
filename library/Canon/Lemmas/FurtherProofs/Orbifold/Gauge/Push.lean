/-
Sums of sections over the fibres of the manifold over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Moves
import Canon.Lemmas.FurtherProofs.Orbifold.Uniformized

/-!
# Sums over the fibres

A section with compact support on the manifold over an orbifold has a sum over the fibres, which is
a section on the orbifold.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.along`: the transport of sections by a move.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.exists_push`: the sum over the fibres.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Functions which agree at regular points agree where they are continuous. -/
theorem OrbifoldSpace.eq_of_eventually_regular [I.Boundaryless] {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {f g : Cover I X → Y} {u : Cover I X} (hf : ContinuousAt f u)
    (hg : ContinuousAt g u) (h : ∀ᶠ w in 𝓝 u, w ∈ regular → f w = g w) : f u = g u := by
  have : (𝓝[(regular : Set (Cover I X))] u).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (dense_regular u)
  have h1 : Tendsto g (𝓝[regular] u) (𝓝 (f u)) := by
    refine (hf.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds h, self_mem_nhdsWithin] with w hw hw'
      using hw hw'
  exact tendsto_nhds_unique h1 (hg.mono_left nhdsWithin_le_nhds)

namespace MetricBundle

variable (F : MetricBundle T V) {s : Cover I X → V} {m : Move I X} {u v : Cover I X}
  {k l : T.cover.Index}

/-- The section which a move carries to the section `s`. -/
def along (m : Move I X) (s : Cover I X → V) (u : Cover I X) : V :=
  (F.cover.turn (T.cover.index u) u).symm
    (F.cover.turn (T.carry m (T.cover.index u)) (move m u) (s (move m u)))

/-- At matched points sections are carried as functions. -/
theorem along_eq (h : IsMatched m u) : F.along m s u = s (move m u) := by
  rw [along, F.turn_carry h (T.cover.mem_source_index u), LinearIsometryEquiv.symm_apply_apply]

variable [I.Boundaryless]

/-- Moves preserve the changes of gauge. -/
theorem turn_symm_carry (hu : u ∈ (move m).source) (hk : u ∈ T.cover.source k)
    (hl : u ∈ T.cover.source l) (p : V) :
    F.cover.turn (T.carry m k) (move m u) ((F.cover.turn (T.carry m l) (move m u)).symm p) =
      F.cover.turn k u ((F.cover.turn l u).symm p) := by
  have hU : IsOpen ((move m).source ∩ (T.cover.source k ∩ T.cover.source l)) :=
    (move m).open_source.inter ((T.cover.isOpen_source k).inter (T.cover.isOpen_source l))
  refine EqOn.of_subset_closure
    (s := (move m).source ∩ (T.cover.source k ∩ T.cover.source l) ∩ regular)
    (f := fun u => F.cover.turn (T.carry m k) (move m u)
      ((F.cover.turn (T.carry m l) (move m u)).symm p))
    (g := fun u => F.cover.turn k u ((F.cover.turn l u).symm p)) (fun z hz => ?_) ?_ ?_
    inter_subset_left (dense_regular.open_subset_closure_inter hU) ⟨hu, hk, hl⟩
  · have hz' : IsMatched m z := ⟨hz.1.1, .inl hz.2⟩
    simp only [F.turn_carry hz' hz.1.2.1, F.turn_carry hz' hz.1.2.2]
  · exact (F.cover.contMDiffOn_turn (T.carry m k) (T.carry m l) p).continuousOn.comp
      ((move m).continuousOn.mono inter_subset_left) fun z hz =>
        ⟨T.mem_source_carry hz.1 hz.2.1, T.mem_source_carry hz.1 hz.2.2⟩
  · exact (F.cover.contMDiffOn_turn k l p).continuousOn.mono inter_subset_right

/-- The transport of a section in the gauges. -/
theorem read_along (hu : u ∈ (move m).source) (hk : u ∈ T.cover.source k) :
    F.cover.read k (F.along m s) u = F.cover.read (T.carry m k) s (move m u) := by
  have h := F.turn_symm_carry hu hk (T.cover.mem_source_index u)
    (F.cover.turn (T.carry m (T.cover.index u)) (move m u) (s (move m u)))
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact h.symm

theorem read_along_eventuallyEq (hu : u ∈ (move m).source) (hk : u ∈ T.cover.source k) :
    F.cover.read k (F.along m s) =ᶠ[𝓝 u] F.cover.read (T.carry m k) s ∘ move m := by
  filter_upwards [((move m).open_source.inter (T.cover.isOpen_source k)).mem_nhds ⟨hu, hk⟩]
    with z hz using F.read_along hz.1 hz.2

variable [FiniteDimensional ℝ V]

/-- Moves carry smooth sections to smooth sections. -/
theorem isSmoothAt_along (hs : F.cover.IsSmoothAt s (move m u)) (hu : u ∈ (move m).source) :
    F.cover.IsSmoothAt (F.along m s) u := by
  have hk := T.cover.mem_source_index u
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (F.read_along_eventuallyEq hu hk)
  exact ContMDiffAt.comp u
    ((InstantonKnot.MetricBundle.isSmoothAt_iff (T.mem_source_carry hu hk)).1 hs)
    ((contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds hu))

/-- **Moves commute with covariant derivatives** at matched points. -/
theorem deriv_along (h : IsMatched m u) (hs : F.cover.IsDiffAt s (move m u)) (i : Fin n) :
    F.cover.deriv i (F.along m s) u = F.cover.deriv i s (move m u) := by
  set k := T.cover.index u
  have hk := T.cover.mem_source_index u
  have hk' := T.mem_source_carry h.1 hk
  have h1 := F.read_along_eventuallyEq (s := s) h.1 hk
  have h3 := (InstantonKnot.MetricBundle.isDiffAt_iff hk').1 hs
  have h4 : MDifferentiableAt I I (move m) u := ((contMDiffOn_move m).contMDiffAt
    ((move m).open_source.mem_nhds h.1)).mdifferentiableAt (by simp)
  have h2 : frameDeriv T.cover.frame i (F.cover.read k (F.along m s)) u =
      frameDeriv T.cover.frame i (F.cover.read (T.carry m k) s) (move m u) := by
    rw [frameDeriv, frameDeriv, h1.mfderiv_eq, mfderiv_comp u h3 h4, ← T.mfderiv_frame i h]
    rfl
  refine (F.cover.turn k u).injective ?_
  rw [InstantonKnot.MetricBundle.turn_deriv hk ((h3.comp u h4).congr_of_eventuallyEq h1), h2,
    ← F.turn_carry h hk, InstantonKnot.MetricBundle.turn_deriv hk' hs, F.form_carry i h hk,
    F.read_along h.1 hk]

/-- A smooth section which is constant on the fibres over regular points is constant on all. -/
theorem eq_of_proj_eq {W : Set (Cover I X)} (hW : IsOpen W) (hs : ∀ w ∈ W, F.cover.IsSmoothAt s w)
    (h : ∀ w ∈ W ∩ regular, ∀ z ∈ W, proj w = proj z → s w = s z) (hu : u ∈ W) (hv : v ∈ W)
    (huv : proj u = proj v) : s u = s v := by
  have h1 {w : Cover I X} (hw : w ∈ W) (hp : proj w = proj u) :
      lift (proj u) ∈ (move (base w)).source ∧ move (base w) (lift (proj u)) = w := by
    rw [← hp]
    exact ⟨lift_mem_source w, move_base w⟩
  have h2 {w : Cover I X} (hw : w ∈ W) (hp : proj w = proj u) :
      F.along (base w) s (lift (proj u)) = s w := by
    have h3 := isMatched_base w
    rw [hp] at h3
    rw [F.along_eq h3, (h1 hw hp).2]
  have h4 {w : Cover I X} (hw : w ∈ W) (hp : proj w = proj u) :
      F.cover.IsSmoothAt (F.along (base w) s) (lift (proj u)) :=
    F.isSmoothAt_along ((h1 hw hp).2.symm ▸ hs w hw) (h1 hw hp).1
  have h5 {w : Cover I X} (hw : w ∈ W) (hp : proj w = proj u) :
      ∀ᶠ z in 𝓝 (lift (proj u)), z ∈ (move (base w)).source ∧ move (base w) z ∈ W :=
    ((move (base w)).open_source.eventually_mem (h1 hw hp).1).and
      (((move (base w)).continuousAt (h1 hw hp).1).eventually_mem
        (hW.mem_nhds ((h1 hw hp).2.symm ▸ hw)))
  have h6 : F.along (base u) s (lift (proj u)) = F.along (base v) s (lift (proj u)) := by
    refine (F.cover.turn (T.cover.index (lift (proj u))) (lift (proj u))).injective ?_
    refine eq_of_eventually_regular (ContMDiffAt.continuousAt (h4 hu rfl))
      (ContMDiffAt.continuousAt (h4 hv huv.symm)) ?_
    filter_upwards [h5 hu rfl, h5 hv huv.symm] with z hz hz' hr
    have h7 : IsMatched (base u) z := ⟨hz.1, .inl hr⟩
    have h8 : IsMatched (base v) z := ⟨hz'.1, .inl hr⟩
    rw [InstantonKnot.MetricBundle.read, InstantonKnot.MetricBundle.read, F.along_eq h7,
      F.along_eq h8, h _ ⟨hz.2, (move_mem_regular_iff _ hz.1).2 hr⟩ _ hz'.2
        ((proj_move _ hz.1).trans (proj_move _ hz'.1).symm)]
  rw [← h2 hu rfl, h6, h2 hv huv.symm]

omit [I.Boundaryless] in
/-- Finite sums of smooth sections and their derivatives. -/
private theorem isSmoothAt_sum {ι : Type*} (a : Finset ι) {g : ι → Cover I X → V}
    (hg : ∀ j ∈ a, F.cover.IsSmoothAt (g j) u) :
    F.cover.IsSmoothAt (fun w => ∑ j ∈ a, g j w) u ∧
      ∀ i, F.cover.deriv i (fun w => ∑ j ∈ a, g j w) u = ∑ j ∈ a, F.cover.deriv i (g j) u := by
  classical
  induction a using Finset.induction_on with
  | empty =>
    have h0 := InstantonKnot.MetricBundle.isSmooth_zero (F := F.cover)
    simp only [Finset.sum_empty]
    refine ⟨h0.isSmoothAt u, fun i => ?_⟩
    simpa using InstantonKnot.MetricBundle.deriv_const_smul (i := i) (h0.isDiffAt u) 0
  | insert j a hj ih =>
    have h1 := hg j (Finset.mem_insert_self j a)
    have h2 := ih fun l hl => hg l (Finset.mem_insert_of_mem hl)
    simp only [Finset.sum_insert hj]
    exact ⟨h1.add h2.1, fun i => by
      rw [InstantonKnot.MetricBundle.deriv_add h1.isDiffAt h2.1.isDiffAt, h2.2 i]⟩

/-- **The sum of a section over the fibres.**  The section has compact support in a set on which
finitely many moves act. -/
theorem exists_push [T2Space X] {W : Set (Cover I X)} {a : Finset (Move I X)}
    (hW : IsUniformized W a) (hs : F.cover.IsSmooth s) (hc : HasCompactSupport s)
    (hsW : tsupport s ⊆ W) : ∃ f : X → V, F.IsSmooth f ∧
      Function.support f ⊆ proj '' Function.support s ∧ ∀ u ∈ W, u ∈ regular →
        f (proj u) = ∑ m ∈ a, s (move m u) ∧
          ∀ i, F.deriv i f (proj u) = ∑ m ∈ a, F.cover.deriv i s (move m u) := by
  set S : Cover I X → V := fun u => ∑ m ∈ a, F.along m s u with hS
  have h1 {u : Cover I X} (hu : u ∈ W) := F.isSmoothAt_sum (u := u) a fun m hm =>
    F.isSmoothAt_along (hs.isSmoothAt (move m u)) (hW.subset_source hm hu)
  have hr {u : Cover I X} (hu : u ∈ W) (hur : u ∈ regular) {m : Move I X} (hm : m ∈ a) :
      IsMatched m u := ⟨hW.subset_source hm hu, .inl hur⟩
  have h2 {u : Cover I X} (hu : u ∈ W) (hur : u ∈ regular) : S u = ∑ m ∈ a, s (move m u) :=
    Finset.sum_congr rfl fun m hm => F.along_eq (hr hu hur hm)
  -- the sum over the fibre
  have h3 {u : Cover I X} (hu : u ∈ W) (hur : u ∈ regular) :
      S u = ∑ᶠ v ∈ W ∩ proj ⁻¹' {proj u}, s v := by
    have h4 : W ∩ proj ⁻¹' {proj u} = ((fun m => move m u) '' a : Set (Cover I X)) := by
      refine (hW.surjOn hu).antisymm ?_
      rintro _ ⟨m, hm, rfl⟩
      exact ⟨hW.mapsTo hm hu, proj_move m (hW.subset_source hm hu)⟩
    rw [h2 hu hur, h4, finsum_mem_image (hW.injOn hu hur), finsum_mem_coe_finset]
  have h5 {u v : Cover I X} (hu : u ∈ W) (hv : v ∈ W) (huv : proj u = proj v) : S u = S v := by
    refine F.eq_of_proj_eq hW.isOpen (fun w hw => (h1 hw).1) (fun w hw z hz hwz => ?_) hu hv huv
    have hz' : z ∈ regular := by
      rw [← lift_mem_regular_iff, ← hwz, lift_mem_regular_iff]
      exact hw.2
    rw [h3 hw.1 hw.2, h3 hz hz', hwz]
  classical
  set f : X → V := fun x => if h : ∃ u ∈ W, proj u = x then S h.choose else 0 with hf
  have hfW {u : Cover I X} (hu : u ∈ W) : f (proj u) = S u := by
    have h : ∃ v ∈ W, proj v = proj u := ⟨u, hu, rfl⟩
    exact (dif_pos h).trans (h5 h.choose_spec.1 hu h.choose_spec.2)
  have hfe {u : Cover I X} (hu : u ∈ W) : f ∘ proj =ᶠ[𝓝 u] S := by
    filter_upwards [hW.isOpen.mem_nhds hu] with w hw using hfW hw
  have hsupp : Function.support f ⊆ proj '' Function.support s := fun x hx => by
    have h : ∃ u ∈ W, proj u = x := by
      by_contra h
      exact hx (dif_neg h)
    obtain ⟨u, hu, rfl⟩ := h
    rw [Function.mem_support, hfW hu] at hx
    obtain ⟨m, hm, hm'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    refine ⟨move m u, fun h => hm' ?_, proj_move m (hW.subset_source hm hu)⟩
    rw [along, h, map_zero, map_zero]
  have hsm : F.IsSmooth f := by
    refine InstantonKnot.MetricBundle.isSmooth_iff.2 fun z => ?_
    by_cases hz : ∃ u ∈ W, proj u = proj z
    · obtain ⟨u, hu, huz⟩ := hz
      rw [← isSmoothAt_proj, ← huz, isSmoothAt_proj]
      exact (h1 hu).1.congr_of_eventuallyEq (hfe hu)
    · have h6 : IsClosed (proj '' tsupport s) := (hc.isCompact.image continuous_proj).isClosed
      have h7 : proj z ∉ proj '' tsupport s := by
        rintro ⟨u, hu, huz⟩
        exact hz ⟨u, hsW hu, huz⟩
      refine ((InstantonKnot.MetricBundle.isSmooth_zero (F := F.cover)).isSmoothAt
        z).congr_of_eventuallyEq ?_
      filter_upwards [continuous_proj.continuousAt.eventually_mem (h6.isOpen_compl.mem_nhds h7)]
        with w hw
      exact Function.notMem_support.1 fun h => hw (image_mono (subset_tsupport s) (hsupp h))
  refine ⟨f, hsm, hsupp, fun u hu hur => ⟨(hfW hu).trans (h2 hu hur), fun i => ?_⟩⟩
  rw [← ((hsm.isSmoothAt _).isDiffAt).deriv_proj,
    InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq (hfe hu), (h1 hu).2 i]
  exact Finset.sum_congr rfl fun m hm => F.deriv_along (hr hu hur hm) (hs.isDiffAt _) i

end MetricBundle

end FurtherProofs.Orbifold
