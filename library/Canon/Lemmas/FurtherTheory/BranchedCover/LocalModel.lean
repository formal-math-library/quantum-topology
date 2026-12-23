import Canon.Lemmas.BranchedCover.Meridian
import Canon.Lemmas.Topology.BranchedCover.IndexOfBranching
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Homotopy.Lifting

/-!
# Branched coverings are power maps along a flat branch set

Let `p : M → X` be a branched covering in the sense of Fox: a covering off `B`, in which the
components of the preimages of small open sets are a basis of neighbourhoods, and in which the
preimage of `B` does not separate small neighbourhoods.  Let `p` be proper, and let `c` be an open
copy of `ℂ × F` in `X` in which `B` is the axis `{0} × F`.  Then every component of the preimage of
this copy is a copy of `ℂ × F` on which `p` is `(z, t) ↦ (z ^ m, t)`.

So the chart index `HasBranchingIndex` exists at every point over a flat part of the branch set,
and there it is the number of sheets counted by `HasIndexOfBranching`.
-/

open Set Topology Filter

noncomputable section

namespace FurtherTheory

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {M X : Type*} [TopologicalSpace M]
  [TopologicalSpace X] {p : M → X} {B : Set X}

/-- Where the components of the preimages of open sets are neighbourhoods, they are open. -/
theorem isOpen_component (hspread : ∀ x, (𝓝 x).HasBasis (fun U : Set X => IsOpen U ∧ p x ∈ U)
    fun U => connectedComponentIn (p ⁻¹' U) x) {U : Set X} (hU : IsOpen U) (x : M) :
    IsOpen (connectedComponentIn (p ⁻¹' U) x) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hyU : p y ∈ U := connectedComponentIn_subset (p ⁻¹' U) x hy
  rw [connectedComponentIn_eq hy]
  exact (hspread y).mem_of_mem ⟨hU, hyU⟩

/-- A component of a set is closed in that set. -/
theorem closure_component_inter_subset (S : Set M) (x : M) :
    closure (connectedComponentIn S x) ∩ S ⊆ connectedComponentIn S x := by
  rintro y ⟨hy, hyS⟩
  have hx : x ∈ S := by
    by_contra h
    simp [connectedComponentIn_eq_empty h] at hy
  have h1 : IsPreconnected (insert y (connectedComponentIn S x)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hy subset_closure)
  exact h1.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hx))
    (insert_subset hyS (connectedComponentIn_subset _ _)) (mem_insert _ _)

/-- If `C` does not separate small neighbourhoods of its points, it does not separate a connected
open set in which it is closed. -/
theorem isPreconnected_diff {C O : Set M} (hO : IsOpen O) (hOc : IsPreconnected O)
    (hC : IsClosed (Subtype.val ⁻¹' C : Set O))
    (hloc : ∀ x ∈ C, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ C)) :
    IsPreconnected (O \ C) := by
  have := isPreconnected_iff_preconnectedSpace.1 hOc
  have h := isPreconnected_compl_of_forall_exists_isPreconnected_diff hC fun x hx N hN => by
    obtain ⟨V, hVN, hV, hxV, hVc⟩ := hloc x hx _ (hO.isOpenEmbedding_subtypeVal.image_mem_nhds.2 hN)
    have himage : Subtype.val '' (Subtype.val ⁻¹' V \ Subtype.val ⁻¹' C : Set O) = V \ C := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hy
        obtain ⟨z, -, rfl⟩ := hVN hy.1
        exact ⟨z, hy, rfl⟩
    refine ⟨Subtype.val ⁻¹' V, fun y hy => ?_, hV.preimage continuous_subtype_val, hxV, ?_, ?_⟩
    · obtain ⟨z, hz, e⟩ := hVN hy
      exact Subtype.ext e ▸ hz
    · exact image_nonempty.1 (himage ▸ hVc.nonempty)
    · exact IsInducing.subtypeVal.isPreconnected_image.1 (himage ▸ hVc.isPreconnected)
  have h2 := h.image _ continuous_subtype_val.continuousOn
  convert h2 using 1
  ext y
  simp [and_comm]

/-- A lift of an open map through a map that is a local homeomorphism on its image is open. -/
theorem isOpenMap_of_lift {A : Type*} [TopologicalSpace A] {s : A → M} (hs : Continuous s)
    (hps : IsOpenMap (p ∘ s)) (hp : IsLocalHomeomorphOn p (range s)) : IsOpenMap s := by
  rw [isOpenMap_iff_nhds_le]
  intro a N hN
  obtain ⟨e, he, rfl⟩ := hp (s a) ⟨a, rfl⟩
  have h1 : s ⁻¹' N ∩ s ⁻¹' e.source ∈ 𝓝 a :=
    inter_mem hN (hs.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he))
  have h2 := (e.continuousAt he).preimage_mem_nhds (hps.image_mem_nhds h1)
  filter_upwards [h2, e.open_source.mem_nhds he] with y hy hye
  obtain ⟨b, ⟨hb, hbe⟩, hby⟩ := hy
  rwa [← e.injOn hbe hye hby]

/-- The power maps of the plane are proper. -/
theorem isProperMap_pow {m : ℕ} (hm : 0 < m) : IsProperMap (fun z : ℂ => z ^ m) := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨by fun_prop, fun K hK => ?_⟩
  refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage (by fun_prop)) ?_
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.2 ⟨max 1 R, fun z hz => ?_⟩
  have h1 : ‖z‖ ^ m ≤ R := by simpa using hR _ hz
  by_cases h : ‖z‖ ≤ 1
  · exact h.trans (le_max_left _ _)
  · exact ((le_self_pow₀ (not_le.1 h).le hm.ne').trans h1).trans (le_max_right _ _)

/-- The exponential covering of the complement of the axis, in an open copy `c` of `ℂ × F`. -/
def expCover {c : ℂ × F → X} (hc : Continuous c) : C(ℂ × F, X) :=
  ⟨fun q => c (Complex.exp q.1, q.2), by fun_prop⟩

/-- **Branched coverings are power maps along a flat branch set.**  Let `p` be a branched covering
which is a proper map, and `c` an open copy of `ℂ × F` in which the branch set is the axis.  Near
each point over the axis there is an open copy of `ℂ × F` on which `p` is `(z, t) ↦ (z ^ m, t)`. -/
theorem exists_power_chart_of_isProperMap [T2Space M] (hp : IsProperMap p)
    (hcov : IsCoveringMapOn p Bᶜ)
    (hloc : ∀ x ∈ p ⁻¹' B, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ p ⁻¹' B))
    (hspread : ∀ x, (𝓝 x).HasBasis (fun U : Set X => IsOpen U ∧ p x ∈ U)
      fun U => connectedComponentIn (p ⁻¹' U) x)
    {c : ℂ × F → X} (hc : IsOpenEmbedding c) (hB : ∀ q, c q ∈ B ↔ q.1 = 0) {x : M}
    (hx : p x ∈ range c) (hxB : p x ∈ B) :
    ∃ m : ℕ, 0 < m ∧ ∃ G : ℂ × F → M, IsOpenEmbedding G ∧
      (∀ q, p (G q) = c (q.1 ^ m, q.2)) ∧ x ∈ range G := by
  classical
  have hcont := hp.continuous
  set O := connectedComponentIn (p ⁻¹' range c) x with hOdef
  have hOo : IsOpen O := isOpen_component hspread hc.isOpen_range x
  have hOp : IsPreconnected O := isPreconnected_connectedComponentIn
  have hxO : x ∈ O := mem_connectedComponentIn hx
  have hOV : O ⊆ p ⁻¹' range c := connectedComponentIn_subset _ _
  set k : p ⁻¹' range c → ℂ × F := fun y => hc.isEmbedding.toHomeomorph.symm ⟨p y, y.2⟩ with hk
  have hkc : Continuous k := hc.isEmbedding.toHomeomorph.symm.continuous.comp
    ((hcont.comp continuous_subtype_val).subtype_mk _)
  have hck : ∀ y, c (k y) = p y := fun y =>
    congrArg Subtype.val (hc.isEmbedding.toHomeomorph.apply_symm_apply _)
  -- the part off the branch set
  have hO₀ : IsPreconnected (O \ p ⁻¹' B) := by
    refine isPreconnected_diff hOo hOp ?_ hloc
    have h1 : (Subtype.val ⁻¹' (p ⁻¹' B) : Set O) = (fun y : O => (k ⟨y, hOV y.2⟩).1) ⁻¹' {0} := by
      ext y
      rw [mem_preimage, mem_preimage, mem_preimage, mem_singleton_iff, ← hB, hck]
    rw [h1]
    exact isClosed_singleton.preimage
      (continuous_fst.comp (hkc.comp (continuous_subtype_val.subtype_mk _)))
  obtain ⟨y₀, hy₀⟩ : (O \ p ⁻¹' B).Nonempty := by
    obtain ⟨V, hVO, -, -, hV⟩ := hloc x hxB O (hOo.mem_nhds hxO)
    exact hV.nonempty.mono (sdiff_subset_sdiff_left hVO)
  -- lifts of the exponential covering
  set f := expCover (F := F) hc.continuous with hf
  have hfa : ∀ q, f q = c (Complex.exp q.1, q.2) := fun _ => rfl
  have hfB : ∀ q, f q ∈ Bᶜ := fun q h => Complex.exp_ne_zero q.1 ((hB _).1 h)
  have hlift : ∀ y ∈ p ⁻¹' range c \ p ⁻¹' B, ∃ s : C(ℂ × F, M), (∀ q, p (s q) = f q) ∧
      y ∈ range s := by
    rintro y ⟨⟨q, hq⟩, hyB⟩
    have hq0 : q.1 ≠ 0 := fun h => hyB (by rw [mem_preimage, ← hq]; exact (hB q).2 h)
    obtain ⟨s, ⟨hs, hps⟩, -⟩ := hcov.existsUnique_continuousMap_lifts f
      (a₀ := (Complex.log q.1, q.2)) (e₀ := y) (by rw [hfa, Complex.exp_log hq0, ← hq]) hfB
    exact ⟨s, congrFun hps, _, hs⟩
  have huniq : ∀ s s' : C(ℂ × F, M), (∀ q, p (s q) = f q) → (∀ q, p (s' q) = f q) → ∀ q,
      s q = s' q → s = s' := fun s s' hs hs' q e =>
    (hcov.existsUnique_continuousMap_lifts f (a₀ := q) (e₀ := s q) (hs q) hfB).unique
      ⟨rfl, funext hs⟩ ⟨e.symm, funext hs'⟩
  set τ : ℂ := 2 * (Real.pi : ℂ) * Complex.I with hτ
  have hτ0 : τ ≠ 0 := Complex.two_pi_I_ne_zero
  have hshift : ∀ (s : C(ℂ × F, M)) (n : ℤ), (∀ q, p (s q) = f q) → ∃ s' : C(ℂ × F, M),
      (∀ q, p (s' q) = f q) ∧ ∀ q, s' q = s (q.1 + n * τ, q.2) := by
    intro s n hs
    refine ⟨⟨fun q => s (q.1 + n * τ, q.2), by fun_prop⟩, fun q => ?_, fun _ => rfl⟩
    show p (s (q.1 + n * τ, q.2)) = f q
    rw [hs, hfa, hfa, hτ, Complex.exp_periodic.int_mul n]
  have hfeq : ∀ q q' : ℂ × F, f q = f q' → q.2 = q'.2 ∧ ∃ n : ℤ, q'.1 = q.1 + n * τ := by
    intro q q' e
    have e1 : (Complex.exp q.1, q.2) = (Complex.exp q'.1, q'.2) := hc.injective e
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (congrArg Prod.fst e1).symm
    exact ⟨(Prod.mk.inj e1).2, n, hn⟩
  -- lifts with a common value have the same image
  have hrange : ∀ s s' : C(ℂ × F, M), (∀ q, p (s q) = f q) → (∀ q, p (s' q) = f q) → ∀ q q',
      s q = s' q' → range s ⊆ range s' := by
    intro s s' hs hs' q q' e
    obtain ⟨e2, n, hn⟩ := hfeq q q' (by rw [← hs, ← hs', e])
    obtain ⟨s'', hs'', hval⟩ := hshift s' n hs'
    have h1 : s = s'' := huniq s s'' hs hs'' q (by rw [hval, ← hn, e2, e])
    rintro _ ⟨a, rfl⟩
    exact ⟨_, by rw [h1]; exact (hval a).symm⟩
  have hopen : ∀ s : C(ℂ × F, M), (∀ q, p (s q) = f q) → IsOpen (range s) := by
    intro s hs
    have hfo : IsOpenMap f := hc.isOpenMap.comp (Complex.isOpenMap_exp.prodMap IsOpenMap.id)
    refine (isOpenMap_of_lift (p := p) s.continuous (by rwa [show p ∘ s = f from funext hs])
      (hcov.isLocalHomeomorphOn.mono ?_)).isOpen_range
    rintro _ ⟨q, rfl⟩
    show p (s q) ∈ Bᶜ
    rw [hs]
    exact hfB q
  obtain ⟨s, hs, a₀, ha₀⟩ := hlift y₀ ⟨hOV hy₀.1, hy₀.2⟩
  have hsO : range s = O \ p ⁻¹' B := by
    apply Subset.antisymm
    · have h1 : range s ⊆ O := by
        rw [hOdef, connectedComponentIn_eq hy₀.1]
        refine (isPreconnected_range s.continuous).subset_connectedComponentIn ⟨a₀, ha₀⟩ ?_
        rintro _ ⟨q, rfl⟩
        exact ⟨_, (hs q).symm⟩
      rintro _ ⟨q, rfl⟩
      exact ⟨h1 ⟨q, rfl⟩, fun h => hfB q (by rw [← hs]; exact h)⟩
    · refine hO₀.subset_left_of_subset_union (hopen s hs)
        (v := ⋃₀ {R | ∃ s' : C(ℂ × F, M), (∀ q, p (s' q) = f q) ∧ R = range s' ∧
          Disjoint (range s) (range s')}) ?_ ?_ ?_ ⟨y₀, hy₀, a₀, ha₀⟩
      · refine isOpen_sUnion ?_
        rintro _ ⟨s', hs', rfl, -⟩
        exact hopen s' hs'
      · rw [disjoint_sUnion_right]
        rintro _ ⟨s', -, rfl, h⟩
        exact h
      · intro y hy
        obtain ⟨s', hs', hys'⟩ := hlift y ⟨hOV hy.1, hy.2⟩
        by_cases h : Disjoint (range s) (range s')
        · exact Or.inr ⟨_, ⟨s', hs', rfl, h⟩, hys'⟩
        · obtain ⟨_, ⟨q, rfl⟩, q', hq'⟩ := not_disjoint_iff.1 h
          exact Or.inl (hrange s' s hs' hs q' q hq' hys')
  -- the periods of the lift
  let K : AddSubgroup ℤ :=
    { carrier := {n | ∀ q, s (q.1 + n * τ, q.2) = s q}
      zero_mem' := fun q => by simp
      add_mem' := fun {a b} ha hb q => by
        have h1 := ha (q.1 + b * τ, q.2)
        rw [← hb q, ← h1]
        push_cast
        ring_nf
      neg_mem' := fun {a} ha q => by
        have h1 := ha (q.1 + (-a : ℤ) * τ, q.2)
        rw [← h1]
        push_cast
        ring_nf }
  have hK : ∀ (n : ℤ) q, s (q.1 + n * τ, q.2) = s q → n ∈ K := by
    intro n q e
    obtain ⟨s', hs', hval⟩ := hshift s n hs
    have h1 := huniq s' s hs' hs q (by rw [hval, e])
    exact fun q' => by rw [← hval, h1]
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic K
  have ha0 : a ≠ 0 := by
    rintro rfl
    have hfin : (p ⁻¹' {f (0, 0)}).Finite :=
      (hp.isCompact_preimage isCompact_singleton).finite
        ⟨(hcov _ (hfB (0, 0))).discreteTopology_fiber⟩
    refine infinite_of_injective_forall_mem (f := fun n : ℤ => s (n * τ, 0)) (fun n n' e => ?_)
      (fun n => ?_) hfin
    · have h1 : n - n' ∈ K := hK _ (n' * τ, 0) (by
        rw [← show s (n * τ, 0) = s (n' * τ, 0) from e]
        push_cast
        ring_nf)
      rw [ha, AddSubgroup.closure_singleton_zero, AddSubgroup.mem_bot] at h1
      exact sub_eq_zero.1 h1
    · show p (s (n * τ, 0)) = f (0, 0)
      rw [hs, hfa, hfa, ← zero_add ((n : ℂ) * τ), hτ, Complex.exp_periodic.int_mul n]
  set m := a.natAbs with hm
  have hm0 : 0 < m := Int.natAbs_pos.2 ha0
  have hmem : ∀ n : ℤ, n ∈ K ↔ (m : ℤ) ∣ n := by
    intro n
    rw [ha, AddSubgroup.mem_closure_singleton, hm, Int.natAbs_dvd]
    exact ⟨fun ⟨b, hb⟩ => ⟨b, by rw [← hb, smul_eq_mul, mul_comm]⟩,
      fun ⟨b, hb⟩ => ⟨b, by rw [hb, smul_eq_mul, mul_comm]⟩⟩
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  -- small round pieces of the component are connected
  have hpiece : ∀ (t : F) (ε : ℝ), 0 < ε → ∀ y ∈ O, ∀ y' ∈ O,
      p y ∈ c '' Metric.ball (0, t) ε → p y' ∈ c '' Metric.ball (0, t) ε →
        y' ∈ connectedComponentIn (p ⁻¹' (c '' Metric.ball (0, t) ε)) y := by
    intro t ε hε
    set U := c '' Metric.ball ((0 : ℂ), t) ε with hU
    set S : Set (ℂ × F) := {w : ℂ | w.re < Real.log ε} ×ˢ Metric.ball t ε with hS
    have hUo : IsOpen U := hc.isOpenMap _ Metric.isOpen_ball
    have hSU : ∀ q, p (s q) ∈ U ↔ q ∈ S := by
      intro q
      rw [hs, hfa, hU, hc.injective.mem_set_image, ← ball_prod_same, mem_prod, hS, mem_prod,
        mem_ball_zero_iff, Complex.norm_exp, mem_ofPred_eq, ← Real.lt_log_iff_exp_lt hε]
    have hSp : IsPreconnected (s '' S) :=
      (((convex_halfSpace_re_lt _).isPreconnected).prod
        (convex_ball t ε).isPreconnected).image _ s.continuous.continuousOn
    have hSV : s '' S ⊆ p ⁻¹' U := by
      rintro _ ⟨q, hq, rfl⟩
      exact (hSU q).2 hq
    have key : ∀ y ∈ O, p y ∈ U → s '' S ⊆ connectedComponentIn (p ⁻¹' U) y := by
      intro y hy hyU
      have hCo : IsOpen (connectedComponentIn (p ⁻¹' U) y) := isOpen_component hspread hUo y
      have hyC : y ∈ connectedComponentIn (p ⁻¹' U) y := mem_connectedComponentIn hyU
      obtain ⟨y₁, ⟨hy₁C, hy₁O⟩, hy₁B⟩ :
          ((connectedComponentIn (p ⁻¹' U) y ∩ O) \ p ⁻¹' B).Nonempty := by
        by_cases hyB : p y ∈ B
        · obtain ⟨V, hV, -, -, hVc⟩ := hloc y hyB _ ((hCo.inter hOo).mem_nhds ⟨hyC, hy⟩)
          exact hVc.nonempty.mono (sdiff_subset_sdiff_left hV)
        · exact ⟨y, ⟨hyC, hy⟩, hyB⟩
      obtain ⟨q, rfl⟩ := hsO.ge ⟨hy₁O, hy₁B⟩
      have hq : q ∈ S := (hSU q).1 (connectedComponentIn_subset (p ⁻¹' U) y hy₁C)
      rw [connectedComponentIn_eq hy₁C]
      exact hSp.subset_connectedComponentIn ⟨q, hq, rfl⟩ hSV
    intro y hy y' hy' hyU hy'U
    have hne : (s '' S).Nonempty :=
      ⟨_, ((Real.log ε - 1 : ℝ), t), ⟨by simp, Metric.mem_ball_self hε⟩, rfl⟩
    obtain ⟨z, hz⟩ := hne
    rw [connectedComponentIn_eq (key y hy hyU hz), ← connectedComponentIn_eq (key y' hy' hy'U hz)]
    exact mem_connectedComponentIn hy'U
  -- so they shrink to the points over the axis
  have hshrink : ∀ y ∈ O, ∀ t : F, p y = c (0, t) → ∀ N ∈ 𝓝 y, ∃ ε > 0, ∀ y' ∈ O,
      p y' ∈ c '' Metric.ball (0, t) ε → y' ∈ N := by
    intro y hy t hyt N hN
    obtain ⟨U, ⟨hU, hyU⟩, hUN⟩ := (hspread y).mem_iff.1 hN
    have h1 : c ⁻¹' U ∈ 𝓝 ((0 : ℂ), t) :=
      hc.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds (hyt ▸ hyU))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h1
    refine ⟨ε, hε, fun y' hy' hy'U => hUN (connectedComponentIn_mono y (preimage_mono
      (image_subset_iff.2 hball)) (hpiece t ε hε y hy y' hy' ?_ hy'U))⟩
    exact ⟨_, Metric.mem_ball_self hε, hyt.symm⟩
  have hinj : ∀ y ∈ O, ∀ y' ∈ O, ∀ t : F, p y = c (0, t) → p y' = c (0, t) → y = y' := by
    intro y hy y' hy' t hyt hy't
    by_contra hne
    obtain ⟨ε, hε, h⟩ := hshrink y hy t hyt _ (isOpen_ne.mem_nhds hne)
    exact h y' hy' ⟨_, Metric.mem_ball_self hε, hy't.symm⟩ rfl
  -- each point of the axis has a point of the component over it
  have haxis : ∀ t : F, ∃ y ∈ O, p y = c (0, t) := by
    intro t
    set 𝒢 : Filter M := map (fun z : ℂ => s (Complex.log z, t)) (𝓝[≠] 0) with h𝒢
    have hne : 𝒢.NeBot := inferInstance
    have h2 : Tendsto p (Ultrafilter.of 𝒢) (𝓝 (c (0, t))) := by
      refine Tendsto.mono_left ?_ (Ultrafilter.of_le 𝒢)
      rw [h𝒢, tendsto_map'_iff]
      have h3 : Tendsto (fun z : ℂ => c (z, t)) (𝓝[≠] 0) (𝓝 (c (0, t))) :=
        ((hc.continuous.comp (by fun_prop : Continuous fun z : ℂ => (z, t))).tendsto 0).mono_left
          nhdsWithin_le_nhds
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [Function.comp_apply, hs, hfa, Complex.exp_log hz]
    obtain ⟨y, hy, hlim⟩ := hp.ultrafilter_le_nhds_of_tendsto h2
    refine ⟨y, closure_component_inter_subset _ x ⟨?_, ?_⟩, hy⟩
    · refine mem_closure_of_tendsto (f := id) hlim ?_
      refine Ultrafilter.of_le 𝒢 ?_
      rw [h𝒢, mem_map]
      exact univ_mem' fun z => (hsO.le ⟨_, rfl⟩).1
    · exact ⟨_, hy.symm⟩
  choose ξ hξO hξ using haxis
  let G : ℂ × F → M := fun q => if q.1 = 0 then ξ q.2 else s (m * Complex.log q.1, q.2)
  have hGexp : ∀ (w : ℂ) (t : F), G (Complex.exp w, t) = s (m * w, t) := by
    intro w t
    simp only [G, if_neg (Complex.exp_ne_zero w)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (Complex.exp_log (Complex.exp_ne_zero w))
    have h1 : (m * n : ℤ) ∈ K := (hmem _).2 (dvd_mul_right _ _)
    rw [hn, ← h1 (m * w, t), hτ]
    push_cast
    ring_nf
  have hpG : ∀ q, p (G q) = c (q.1 ^ m, q.2) := by
    intro q
    by_cases hq : q.1 = 0
    · simp [G, hq, hξ, hm0.ne']
    · rw [show q = (Complex.exp (Complex.log q.1), q.2) by rw [Complex.exp_log hq], hGexp, hs, hfa,
        Complex.exp_nat_mul]
  have hGO : ∀ q, G q ∈ O := by
    intro q
    by_cases hq : q.1 = 0
    · simp only [G, hq, if_true]
      exact hξO _
    · simp only [G, hq, if_false]
      exact (hsO.le ⟨_, rfl⟩).1
  have hGc : Continuous G := by
    rw [continuous_iff_continuousAt]
    rintro ⟨z, t⟩
    by_cases hz : z = 0
    · subst hz
      intro N hN
      have h0 : p (G (0, t)) = c (0, t) := by rw [hpG]; simp [hm0.ne']
      obtain ⟨ε, hε, h⟩ := hshrink _ (hGO _) t h0 N hN
      have hpow : Continuous fun q : ℂ × F => (q.1 ^ m, q.2) := by fun_prop
      have h1 : (fun q : ℂ × F => (q.1 ^ m, q.2)) ⁻¹' Metric.ball (0, t) ε ∈ 𝓝 ((0 : ℂ), t) :=
        hpow.continuousAt.preimage_mem_nhds
          (by simpa [hm0.ne'] using Metric.ball_mem_nhds ((0 : ℂ), t) hε)
      refine mem_map.2 (mem_of_superset h1 fun q hq => h _ (hGO q) ⟨_, hq, (hpG q).symm⟩)
    · set d := Complex.log z with hd
      have hlog : ContinuousAt (fun q : ℂ × F => ((m : ℂ) * (d + Complex.log (q.1 / z)), q.2))
          (z, t) := by
        refine ContinuousAt.prodMk (continuousAt_const.mul (continuousAt_const.add ?_))
          continuousAt_snd
        exact ContinuousAt.clog (continuousAt_fst.div_const z) (by simp [hz])
      refine (s.continuous.continuousAt.comp hlog).congr ?_
      filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds (show (z, t).1 ≠ 0 from hz)]
        with q hq
      have hq0 : q.1 ≠ 0 := hq
      rw [Function.comp_apply, ← hGexp, Complex.exp_add, hd, Complex.exp_log hz,
        Complex.exp_log (div_ne_zero hq0 hz), mul_div_cancel₀ _ hz]
  have hGi : Function.Injective G := by
    intro q q' e
    have e1 : (q.1 ^ m, q.2) = (q'.1 ^ m, q'.2) := hc.injective (by rw [← hpG, ← hpG, e])
    obtain ⟨e2, e3⟩ := Prod.mk.inj e1
    refine Prod.ext ?_ e3
    by_cases hq : q.1 = 0
    · rw [hq, zero_pow hm0.ne'] at e2
      rw [hq, (pow_eq_zero_iff hm0.ne').1 e2.symm]
    · have hq' : q'.1 ≠ 0 := fun h => hq (by
        rw [h, zero_pow hm0.ne'] at e2
        exact (pow_eq_zero_iff hm0.ne').1 e2)
      rw [show q = (Complex.exp (Complex.log q.1), q.2) by rw [Complex.exp_log hq],
        show q' = (Complex.exp (Complex.log q'.1), q'.2) by rw [Complex.exp_log hq'], hGexp,
        hGexp] at e
      obtain ⟨-, n, hn⟩ := hfeq (m * Complex.log q.1, q.2) (m * Complex.log q'.1, q'.2)
        (by rw [← hs, ← hs, e])
      have h1 : n ∈ K := hK n (m * Complex.log q.1, q.2) (by
        rw [e, ← e3]
        exact congrArg s (Prod.ext hn.symm rfl))
      obtain ⟨b, rfl⟩ := (hmem n).1 h1
      have h2 : Complex.log q'.1 = Complex.log q.1 + b * τ := by
        refine mul_left_cancel₀ hmC ?_
        have h3 : (m : ℂ) * Complex.log q'.1 = m * Complex.log q.1 + ((m * b : ℤ) : ℂ) * τ := hn
        rw [h3]
        push_cast
        ring
      rw [← Complex.exp_log hq, ← Complex.exp_log hq', h2, hτ, Complex.exp_periodic.int_mul b]
  have hGr : range G = O := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨q, rfl⟩
      exact hGO q
    by_cases hyB : p y ∈ B
    · obtain ⟨⟨z, t⟩, hq⟩ := hOV hy
      have hz : z = 0 := (hB (z, t)).1 (hq ▸ hyB)
      subst hz
      exact ⟨(0, t), hinj _ (hGO _) y hy t (by rw [hpG]; simp [hm0.ne']) hq.symm⟩
    · obtain ⟨q, rfl⟩ := hsO.ge ⟨hy, hyB⟩
      exact ⟨(Complex.exp (q.1 / m), q.2), by rw [hGexp, mul_div_cancel₀ _ hmC]⟩
  -- proper onto the preimage, as the power map is proper
  let G' : ℂ × F → p ⁻¹' range c := fun q => ⟨G q, _, (hpG q).symm⟩
  have hkG : k ∘ G' = Prod.map (fun z => z ^ m) id := funext fun q => by
    refine hc.injective ?_
    rw [Function.comp_apply, hck]
    exact hpG q
  have hG' : IsClosedEmbedding G' := IsClosedEmbedding.of_continuous_injective_isClosedMap
    (hGc.subtype_mk _) (fun q q' e => hGi (congrArg Subtype.val e))
    (isProperMap_of_comp_of_t2 (hGc.subtype_mk _) hkc
      (hkG ▸ (isProperMap_pow hm0).prodMap isProperMap_id)).isClosedMap
  exact ⟨m, hm0, G, ⟨IsEmbedding.subtypeVal.comp hG'.isEmbedding, hGr ▸ hOo⟩, hpG, hGr ▸ hxO⟩

/-- Branched coverings of compact spaces are power maps along a flat branch set. -/
theorem exists_power_chart [T2Space M] [CompactSpace M] [T2Space X] (hcont : Continuous p)
    (hcov : IsCoveringMapOn p Bᶜ)
    (hloc : ∀ x ∈ p ⁻¹' B, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ p ⁻¹' B))
    (hspread : ∀ x, (𝓝 x).HasBasis (fun U : Set X => IsOpen U ∧ p x ∈ U)
      fun U => connectedComponentIn (p ⁻¹' U) x)
    {c : ℂ × F → X} (hc : IsOpenEmbedding c) (hB : ∀ q, c q ∈ B ↔ q.1 = 0) {x : M}
    (hx : p x ∈ range c) (hxB : p x ∈ B) :
    ∃ m : ℕ, 0 < m ∧ ∃ G : ℂ × F → M, IsOpenEmbedding G ∧
      (∀ q, p (G q) = c (q.1 ^ m, q.2)) ∧ x ∈ range G :=
  exists_power_chart_of_isProperMap hcont.isProperMap hcov hloc hspread hc hB hx hxB

end FurtherTheory
