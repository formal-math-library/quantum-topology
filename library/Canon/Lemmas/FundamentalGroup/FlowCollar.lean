/-
A closed set that a flow carries into its interior, and the fundamental group off its interior.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FundamentalGroup.VanKampen
import Mathlib.Topology.Order.OrderClosed

/-!
# A collar given by a flow

Let a flow carry a closed set `C` into its interior in every positive time.  Every orbit crosses
the frontier at most once, so the frontier has a collar, and the complement of the interior and
`C` are deformation retracts of open sets.  When the frontier and `C` have one fundamental group,
the complement of the interior therefore has the group of the whole space.

## Main results

* `FundamentalGroup.bijective_map_inclusion_of_deformation`: a deformation retract.
* `exists_deformations_of_flow`: the deformations along the flow.
* `FundamentalGroup.bijective_map_compl_interior_of_flow`: the group off the interior.
-/

open Set Topology Filter unitInterval

noncomputable section

variable {X : Type*} [TopologicalSpace X]

namespace FundamentalGroup

/-- A subset onto which a larger set deforms, keeping it fixed, has its fundamental group. -/
theorem bijective_map_inclusion_of_deformation {A U : Set X} (hAU : A ⊆ U) (H : C(U × I, U))
    (h0 : ∀ x, H (x, 0) = x) (h1 : ∀ x, (H (x, 1) : X) ∈ A)
    (hA : ∀ x : U, (x : X) ∈ A → ∀ t, H (x, t) = x) (a : A) :
    Function.Bijective (map (ContinuousMap.inclusion hAU) a) := by
  let r : C(U, A) := ⟨fun x => ⟨H (x, 1), h1 x⟩, (continuous_subtype_val.comp
    (H.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _⟩
  have hra : ∀ y : A, r (Set.inclusion hAU y) = y := fun y =>
    Subtype.ext (show (H (Set.inclusion hAU y, 1) : X) = y from
      congrArg Subtype.val (hA (Set.inclusion hAU y) y.2 1))
  have hb := bijective_mapOfEq_of_homotopicRel (ContinuousMap.inclusion hAU) r
    (x := a) rfl (hra a)
    (by
      rw [show r.comp (ContinuousMap.inclusion hAU) = ContinuousMap.id A from
        ContinuousMap.ext hra]
      exact ⟨ContinuousMap.HomotopyRel.refl _ _⟩)
    ⟨{ toFun := fun p => H (p.2, σ p.1)
       continuous_toFun := H.continuous.comp
        (continuous_snd.prodMk (continuous_symm.comp continuous_fst))
       map_zero_left := fun x => by
        rw [symm_zero]
        exact Subtype.ext rfl
       map_one_left := fun x => by rw [symm_one]; exact h0 x
       prop' := fun t x hx => by
        rw [mem_singleton_iff] at hx
        subst hx
        exact (hA _ a.2 _).trans (Subtype.ext (congrArg Subtype.val (hA _ a.2 1)).symm) }⟩
  exact (funext fun p => mapOfEq_rfl_apply (ContinuousMap.inclusion hAU) p) ▸ hb

end FundamentalGroup

/-- A set that deforms into a path connected subset is path connected. -/
theorem IsPathConnected.of_deformation {A U : Set X} (hA : IsPathConnected A) (hAU : A ⊆ U)
    (H : C(U × I, U)) (h0 : ∀ x, H (x, 0) = x) (h1 : ∀ x, (H (x, 1) : X) ∈ A) :
    IsPathConnected U := by
  obtain ⟨a, ha, hja⟩ := hA
  refine ⟨a, hAU ha, fun {x} hx => ?_⟩
  refine ((hja (h1 ⟨x, hx⟩)).mono hAU).trans (JoinedIn.symm ?_)
  exact ⟨⟨⟨fun t => (H (⟨x, hx⟩, t) : X), continuous_subtype_val.comp
    (H.continuous.comp (continuous_const.prodMk continuous_id))⟩, congrArg Subtype.val (h0 _),
    rfl⟩, fun t => (H (⟨x, hx⟩, t)).2⟩

variable {θ : ℝ → X → X} {C : Set X}

/-- The time at which the orbit of `x` crosses the frontier of `C`, cut off at `-1` and `1`. -/
def crossingTime (θ : ℝ → X → X) (C : Set X) (x : X) : ℝ :=
  sSup (insert (-1) {s | s ∈ Icc (-1 : ℝ) 1 ∧ θ (-s) x ∈ C})

section Flow

variable (hθ : Continuous fun q : ℝ × X => θ q.1 q.2) (hθ0 : ∀ x, θ 0 x = x)
  (hθadd : ∀ s t x, θ (s + t) x = θ s (θ t x)) (hC : IsClosed C)
  (hin : ∀ t, 0 < t → MapsTo (θ t) C (interior C))

omit [TopologicalSpace X] in
/-- The times considered for the crossing are bounded. -/
theorem bddAbove_crossingTime (x : X) :
    BddAbove (insert (-1) {s | s ∈ Icc (-1 : ℝ) 1 ∧ θ (-s) x ∈ C}) :=
  ⟨1, by rintro s (rfl | ⟨⟨-, h⟩, -⟩) <;> linarith⟩

include hθadd hin in
/-- Before a time at which the orbit is in `C` it is in the interior of `C`. -/
theorem mem_interior_of_lt {x : X} {s s' : ℝ} (h : θ (-s) x ∈ C) (hlt : s' < s) :
    θ (-s') x ∈ interior C := by
  rw [show -s' = (s - s') + -s by ring, hθadd]
  exact hin _ (sub_pos.2 hlt) h

include hθ hθadd hC hin in
/-- The orbit is in `C` up to the crossing time and no longer. -/
theorem le_crossingTime_iff {x : X} {s : ℝ} (hs : -1 < s) (hs1 : s ≤ 1) :
    s ≤ crossingTime θ C x ↔ θ (-s) x ∈ C := by
  refine ⟨fun h => ?_, fun h => le_csSup (bddAbove_crossingTime x)
    (Or.inr ⟨⟨hs.le, hs1⟩, h⟩)⟩
  have hcl : IsClosed (insert (-1) {s | s ∈ Icc (-1 : ℝ) 1 ∧ θ (-s) x ∈ C}) :=
    (isClosed_singleton (x := (-1 : ℝ))).union
      (isClosed_Icc.inter (hC.preimage (hθ.comp (continuous_neg.prodMk continuous_const))))
  rcases hcl.csSup_mem ⟨_, mem_insert _ _⟩ (bddAbove_crossingTime x) with he | ⟨-, he⟩
  · exact absurd ((show crossingTime θ C x = -1 from he) ▸ h) (not_le.2 hs)
  · rcases eq_or_lt_of_le h with rfl | hlt
    · exact he
    · exact interior_subset (mem_interior_of_lt hθadd hin he hlt)

include hθ hθadd hC hin in
/-- The orbit is in the interior of `C` before the crossing time and at no other time. -/
theorem lt_crossingTime_iff {x : X} {s : ℝ} (hs : -1 ≤ s) (hs1 : s < 1) :
    s < crossingTime θ C x ↔ θ (-s) x ∈ interior C := by
  constructor
  · intro h
    obtain ⟨a, hsa, ha⟩ := exists_between (lt_min h hs1)
    exact mem_interior_of_lt hθadd hin ((le_crossingTime_iff hθ hθadd hC hin (hs.trans_lt hsa)
      (ha.le.trans (min_le_right _ _))).1 (ha.le.trans (min_le_left _ _))) hsa
  · intro h
    have hcs : Continuous fun a : ℝ => θ (-a) x :=
      hθ.comp (continuous_neg.prodMk continuous_const)
    have hev : ∀ᶠ a in 𝓝[>] s, θ (-a) x ∈ interior C ∧ a ≤ 1 :=
      ((hcs.continuousAt.eventually_mem (isOpen_interior.mem_nhds h)).filter_mono
        nhdsWithin_le_nhds).and ((eventually_le_nhds hs1).filter_mono nhdsWithin_le_nhds)
    obtain ⟨a, ⟨ha, ha1⟩, hsa⟩ := (hev.and self_mem_nhdsWithin).exists
    exact (show s < a from hsa).trans_le ((le_crossingTime_iff hθ hθadd hC hin
      (hs.trans_lt hsa) ha1).2 (interior_subset ha))

include hθ hθadd hC hin in
/-- The crossing time is continuous. -/
theorem continuous_crossingTime : Continuous (crossingTime θ C) := by
  have hbd : ∀ x, -1 ≤ crossingTime θ C x ∧ crossingTime θ C x ≤ 1 := fun x =>
    ⟨le_csSup (bddAbove_crossingTime x) (mem_insert _ _),
      csSup_le ⟨_, mem_insert _ _⟩ (by rintro s (rfl | ⟨⟨-, h⟩, -⟩) <;> linarith)⟩
  have hc : ∀ s, Continuous fun y => θ s y := fun s =>
    hθ.comp (continuous_const.prodMk continuous_id)
  refine continuous_iff_continuousAt.2 fun x => tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rcases lt_or_ge a (-1) with h | h
    · exact Eventually.of_forall fun y => h.trans_le (hbd y).1
    · have h1 : a < 1 := ha.trans_le (hbd x).2
      filter_upwards [(hc (-a)).continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds
        ((lt_crossingTime_iff hθ hθadd hC hin h h1).1 ha))] with y hy
      exact (lt_crossingTime_iff hθ hθadd hC hin h h1).2 hy
  · rcases lt_or_ge 1 a with h | h
    · exact Eventually.of_forall fun y => (hbd y).2.trans_lt h
    · have h1 : -1 < a := (hbd x).1.trans_lt ha
      filter_upwards [(hc (-a)).continuousAt.preimage_mem_nhds (hC.isOpen_compl.mem_nhds
        (show θ (-a) x ∈ Cᶜ from fun hm =>
          ha.not_ge ((le_crossingTime_iff hθ hθadd hC hin h1 h).2 hm)))] with y hy
      exact not_le.1 fun hle => hy ((le_crossingTime_iff hθ hθadd hC hin h1 h).1 hle)

include hθ hθ0 hθadd hC hin in
/-- The three parts of the space in the crossing time. -/
theorem crossingTime_sign (x : X) :
    ((0 : ℝ) < crossingTime θ C x ↔ x ∈ interior C) ∧ (0 ≤ crossingTime θ C x ↔ x ∈ C) := by
  rw [lt_crossingTime_iff hθ hθadd hC hin (by norm_num) zero_lt_one,
    le_crossingTime_iff hθ hθadd hC hin (by norm_num) zero_le_one, neg_zero, hθ0]
  exact ⟨Iff.rfl, Iff.rfl⟩

include hθ hθ0 hθadd hC hin in
/-- **The deformations along the flow.**  Two open sets cover the space, the first deforms onto
the complement of the interior of `C`, the second onto `C` and their intersection onto the
frontier, each deformation fixing its target. -/
theorem exists_deformations_of_flow :
    ∃ (U V : Set X), IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧ (interior C)ᶜ ⊆ U ∧ C ⊆ V ∧
      frontier C ⊆ U ∩ V ∧ ∃ (HU : C(U × I, U)) (HV : C(V × I, V))
        (HE : C(↥(U ∩ V) × I, ↥(U ∩ V))),
        ((∀ x, HU (x, 0) = x) ∧ (∀ x, (HU (x, 1) : X) ∈ (interior C)ᶜ) ∧
          ∀ x : U, (x : X) ∈ (interior C)ᶜ → ∀ t, HU (x, t) = x) ∧
        ((∀ x, HV (x, 0) = x) ∧ (∀ x, (HV (x, 1) : X) ∈ C) ∧
          ∀ x : V, (x : X) ∈ C → ∀ t, HV (x, t) = x) ∧
        (∀ x, HE (x, 0) = x) ∧ (∀ x, (HE (x, 1) : X) ∈ frontier C) ∧
          ∀ x : ↥(U ∩ V), (x : X) ∈ frontier C → ∀ t, HE (x, t) = x := by
  have hT := continuous_crossingTime hθ hθadd hC hin
  set τ := crossingTime θ C
  have hsign := crossingTime_sign hθ hθ0 hθadd hC hin
  set U : Set X := {x | τ x < 1}
  set V : Set X := {x | -1 < τ x}
  -- moving a point along its orbit within the open sets
  have hU : ∀ x ∈ U, ∀ c : ℝ, 0 ≤ c → θ (-c) x ∈ U := fun x hx c hc => not_le.1 fun h => by
    have h' := (le_crossingTime_iff hθ hθadd hC hin (x := θ (-c) x)
      (show (-1 : ℝ) < 1 by norm_num) le_rfl).1 h
    rw [← hθadd, show (-1 : ℝ) + -c = -(1 + c) by ring] at h'
    refine hx.not_ge ((le_crossingTime_iff hθ hθadd hC hin (by norm_num) le_rfl).2 ?_)
    rcases hc.eq_or_lt with rfl | hc'
    · simpa using h'
    · exact interior_subset (mem_interior_of_lt hθadd hin h' (by linarith))
  have hV : ∀ x ∈ V, ∀ c : ℝ, 0 ≤ c → θ c x ∈ V := fun x hx c hc => by
    refine (lt_crossingTime_iff hθ hθadd hC hin le_rfl (by norm_num)).2 ?_
    have h' := (lt_crossingTime_iff hθ hθadd hC hin le_rfl (by norm_num)).1 hx
    rw [neg_neg] at h' ⊢
    rw [← hθadd, add_comm, hθadd]
    rcases hc.eq_or_lt with rfl | hc'
    · rwa [hθ0]
    · exact hin c hc' (interior_subset h')
  have hE : ∀ x ∈ U ∩ V, ∀ u ∈ Icc (0 : ℝ) 1, θ (-(u * τ x)) x ∈ U ∩ V := fun x hx u hu => by
    rcases le_total 0 (τ x) with h | h
    · refine ⟨hU x hx.1 _ (mul_nonneg hu.1 h), ?_⟩
      have hle : u * τ x ≤ τ x := mul_le_of_le_one_left h hu.2
      refine lt_of_lt_of_le (by norm_num) ((hsign _).2.2 ?_)
      rcases eq_or_lt_of_le (mul_nonneg hu.1 h) with he | he
      · rw [← he, neg_zero, hθ0]
        exact (hsign x).2.1 h
      · exact (le_crossingTime_iff hθ hθadd hC hin (by linarith)
          (hle.trans (le_of_lt hx.1))).1 hle
    · refine ⟨?_, hV x hx.2 _ (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hu.1 h))⟩
      refine lt_of_le_of_lt (b := (0 : ℝ)) ?_ zero_lt_one
      refine not_lt.1 fun hpos => ?_
      have h1 := (hsign _).1.1 hpos
      rcases eq_or_lt_of_le (mul_nonpos_of_nonneg_of_nonpos hu.1 h) with he | he
      · rw [he, neg_zero, hθ0] at h1
        exact h.not_gt ((hsign x).1.2 h1)
      · have h2 : τ x ≤ u * τ x := by nlinarith [hu.2]
        exact h2.not_gt ((lt_crossingTime_iff hθ hθadd hC hin
          (hx.2.le.trans h2) (by linarith)).2 h1)
  -- the crossing point
  have hcross : ∀ x ∈ U ∩ V, θ (-τ x) x ∈ frontier C := fun x hx => by
    rw [hC.frontier_eq]
    exact ⟨(le_crossingTime_iff hθ hθadd hC hin hx.2 (le_of_lt hx.1)).1 le_rfl, fun h =>
      lt_irrefl _ ((lt_crossingTime_iff hθ hθadd hC hin hx.2.le hx.1).2 h)⟩
  have hAU : (interior C)ᶜ ⊆ U := fun x hx =>
    lt_of_le_of_lt (not_lt.1 fun h => hx ((hsign x).1.1 h)) zero_lt_one
  have hCV : C ⊆ V := fun x hx => (by norm_num : (-1 : ℝ) < 0).trans_le ((hsign x).2.2 hx)
  have hBE : frontier C ⊆ U ∩ V := fun x hx => ⟨hAU hx.2, hCV (hC.frontier_subset hx)⟩
  -- the three deformations
  have hflow : ∀ {S : Set X} (k : X → ℝ), Continuous k → (∀ x ∈ S, ∀ u ∈ Icc (0 : ℝ) 1,
      θ (u * k x) x ∈ S) → ∃ H : C(S × I, S), ∀ x t, (H (x, t) : X) = θ ((t : ℝ) * k x) x :=
    fun k hk hS => ⟨⟨fun p => ⟨_, hS p.1 p.1.2 p.2 p.2.2⟩, (hθ.comp
      (((continuous_subtype_val.comp continuous_snd).mul (hk.comp (continuous_subtype_val.comp
        continuous_fst))).prodMk (continuous_subtype_val.comp continuous_fst))).subtype_mk _⟩,
      fun _ _ => rfl⟩
  obtain ⟨HU, hHU⟩ := hflow (S := U) (fun x => -max (τ x) 0) (hT.max continuous_const).neg
    fun x hx u hu => by
      rw [mul_neg]
      exact hU x hx _ (mul_nonneg hu.1 (le_max_right _ _))
  obtain ⟨HV, hHV⟩ := hflow (S := V) (fun x => max (-τ x) 0) (hT.neg.max continuous_const)
    fun x hx u hu => hV x hx _ (mul_nonneg hu.1 (le_max_right _ _))
  obtain ⟨HE, hHE⟩ := hflow (S := U ∩ V) (fun x => -τ x) hT.neg
    fun x hx u hu => by
      rw [mul_neg]
      exact hE x hx u hu
  have h0U : ∀ x, HU (x, 0) = x := fun x => Subtype.ext (by simp [hHU, hθ0])
  have h0V : ∀ x, HV (x, 0) = x := fun x => Subtype.ext (by simp [hHV, hθ0])
  have h0E : ∀ x, HE (x, 0) = x := fun x => Subtype.ext (by simp [hHE, hθ0])
  have h1U : ∀ x : U, (HU (x, 1) : X) ∈ (interior C)ᶜ := fun x => by
    rw [hHU, Set.Icc.coe_one, one_mul]
    rcases le_total (τ x.1) 0 with h | h
    · rw [max_eq_right h, neg_zero, hθ0]
      exact fun hm => h.not_gt ((hsign _).1.2 hm)
    · rw [max_eq_left h]
      exact (hcross _ ⟨x.2, (by norm_num : (-1 : ℝ) < 0).trans_le h⟩).2
  have h1V : ∀ x : V, (HV (x, 1) : X) ∈ C := fun x => by
    rw [hHV, Set.Icc.coe_one, one_mul]
    rcases le_total (τ x.1) 0 with h | h
    · rw [max_eq_left (neg_nonneg.2 h)]
      exact hC.frontier_subset (hcross _ ⟨lt_of_le_of_lt h zero_lt_one, x.2⟩)
    · rw [max_eq_right (neg_nonpos.2 h), hθ0]
      exact (hsign _).2.1 h
  have h1E : ∀ x : ↥(U ∩ V), (HE (x, 1) : X) ∈ frontier C := fun x => by
    rw [hHE, Set.Icc.coe_one, one_mul]
    exact hcross _ x.2
  have hfA : ∀ x : U, (x : X) ∈ (interior C)ᶜ → ∀ t, HU (x, t) = x := fun x hx t =>
    Subtype.ext (by
      rw [hHU, max_eq_right (not_lt.1 fun h => hx ((hsign _).1.1 h)), neg_zero, mul_zero, hθ0])
  have hfC : ∀ x : V, (x : X) ∈ C → ∀ t, HV (x, t) = x := fun x hx t =>
    Subtype.ext (by
      rw [hHV, max_eq_right (neg_nonpos.2 ((hsign _).2.2 hx)), mul_zero, hθ0])
  have hfB : ∀ x : ↥(U ∩ V), (x : X) ∈ frontier C → ∀ t, HE (x, t) = x := fun x hx t =>
    Subtype.ext (by
      rw [hHE, show τ x = 0 from le_antisymm (not_lt.1 fun h => hx.2 ((hsign _).1.1 h))
        ((hsign _).2.2 (hC.frontier_subset hx)), neg_zero, mul_zero, hθ0])
  exact ⟨U, V, isOpen_lt hT continuous_const, isOpen_lt continuous_const hT,
    eq_univ_of_forall fun x => (lt_or_ge (τ x) 1).imp id fun h => show (-1 : ℝ) < τ x by linarith,
    hAU, hCV, hBE, HU, HV, HE, ⟨h0U, h1U, hfA⟩, ⟨h0V, h1V, hfC⟩, h0E, h1E, hfB⟩

namespace FundamentalGroup

include hθ hθ0 hθadd hC hin in
/-- **The fundamental group off the interior.**  Let a flow carry the closed set `C` into its
interior in every positive time, let the frontier, `C` and the complement of the interior be path
connected, and let the frontier have the fundamental group of `C`.  Then the complement of the
interior has the fundamental group of the space. -/
theorem bijective_map_compl_interior_of_flow (hAc : IsPathConnected (interior C)ᶜ)
    (hCc : IsPathConnected C) (hBc : IsPathConnected (frontier C)) {b : X} (hb : b ∈ frontier C)
    (hBC : Function.Bijective
      (map (ContinuousMap.inclusion hC.frontier_subset) (⟨b, hb⟩ : frontier C))) :
    Function.Bijective (map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(interior C)ᶜ, X))
      ⟨b, hb.2⟩) := by
  obtain ⟨U, V, hUo, hVo, hUV, hAU, hCV, hBE, HU, HV, HE, ⟨h0U, h1U, hfA⟩, ⟨h0V, h1V, hfC⟩,
    h0E, h1E, hfB⟩ := exists_deformations_of_flow hθ hθ0 hθadd hC hin
  have hjU := bijective_map_inclusion_of_deformation hAU HU h0U h1U hfA ⟨b, hb.2⟩
  have hjV := bijective_map_inclusion_of_deformation hCV HV h0V h1V hfC
    ⟨b, hC.frontier_subset hb⟩
  have hjE := bijective_map_inclusion_of_deformation hBE HE h0E h1E hfB ⟨b, hb⟩
  have hvk := fun G (inst : Group G) f g hfg => existsUnique_monoidHom_of_isOpen_union
    (H := G) (X := X) (U := U) (V := V) hUo hVo hUV
    (hAc.of_deformation hAU HU h0U h1U) (hCc.of_deformation hCV HV h0V h1V)
    (hBc.of_deformation hBE HE h0E h1E) (hBE hb).1 (hBE hb).2 f g hfg
  let ιA : C(↥(interior C)ᶜ, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let ιU : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let ιV : C(V, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let jAU := map (ContinuousMap.inclusion hAU) ⟨b, hb.2⟩
  let jCV := map (ContinuousMap.inclusion hCV) ⟨b, hC.frontier_subset hb⟩
  let jBA := map (ContinuousMap.inclusion (fun _ hx => hx.2 : frontier C ⊆ (interior C)ᶜ)) ⟨b, hb⟩
  let jBC := map (ContinuousMap.inclusion hC.frontier_subset) ⟨b, hb⟩
  -- the composites of the inclusions
  have eAU : ∀ p, map ιU ⟨b, (hBE hb).1⟩ (jAU p) = map ιA ⟨b, hb.2⟩ p := fun p => by
    obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    rfl
  have eCV : ∀ p, map ιV ⟨b, (hBE hb).2⟩ (jCV (jBC p)) = map ιA ⟨b, hb.2⟩ (jBA p) := fun p => by
    obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    rfl
  have eEU : ∀ p, map (ContinuousMap.inclusion inter_subset_left) (⟨b, hBE hb⟩ : ↥(U ∩ V))
      (map (ContinuousMap.inclusion hBE) ⟨b, hb⟩ p) = jAU (jBA p) := fun p => by
    obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    rfl
  have eEV : ∀ p, map (ContinuousMap.inclusion inter_subset_right) (⟨b, hBE hb⟩ : ↥(U ∩ V))
      (map (ContinuousMap.inclusion hBE) ⟨b, hb⟩ p) = jCV (jBC p) := fun p => by
    obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    rfl
  -- two homomorphisms that agree off the interior are equal
  have hext : ∀ h h' : FundamentalGroup X b →* FundamentalGroup X b,
      (∀ p, h (map ιA ⟨b, hb.2⟩ p) = h' (map ιA ⟨b, hb.2⟩ p)) → h = h' := by
    intro h h' hh
    refine (hvk _ inferInstance (h.comp (map ιU _)) (h.comp (map ιV _)) fun c => ?_).unique
      (y₁ := h) (y₂ := h') ⟨rfl, rfl⟩ ⟨MonoidHom.ext fun p => ?_, MonoidHom.ext fun p => ?_⟩
    · exact congrArg h (by
        obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
        rfl)
    · obtain ⟨q, rfl⟩ := hjU.2 p
      exact (congrArg h' (eAU q)).trans ((hh q).symm.trans (congrArg h (eAU q)).symm)
    · obtain ⟨q, rfl⟩ := hjV.2 p
      obtain ⟨q', rfl⟩ := hBC.2 q
      exact (congrArg h' (eCV q')).trans ((hh _).symm.trans (congrArg h (eCV q')).symm)
  -- the extension of the identity
  let eU := MulEquiv.ofBijective jAU hjU
  let eV := MulEquiv.ofBijective jCV hjV
  let eB := MulEquiv.ofBijective jBC hBC
  obtain ⟨h, ⟨hhU, -⟩, -⟩ := hvk (FundamentalGroup ↥(interior C)ᶜ ⟨b, hb.2⟩) inferInstance
    eU.symm.toMonoidHom (jBA.comp (eB.symm.toMonoidHom.comp eV.symm.toMonoidHom))
    fun c => by
      obtain ⟨p, rfl⟩ := hjE.2 c
      exact (congrArg eU.symm (eEU p)).trans ((eU.symm_apply_apply (jBA p)).trans
        (congrArg jBA ((eB.symm_apply_apply p).symm.trans (congrArg eB.symm
          ((eV.symm_apply_apply _).symm.trans (congrArg eV.symm (eEV p).symm))))))
  have hleft : ∀ p, h (map ιA ⟨b, hb.2⟩ p) = p := fun p =>
    (congrArg h (eAU p)).symm.trans
      ((DFunLike.congr_fun hhU (eU p)).trans (eU.symm_apply_apply p))
  refine Function.bijective_iff_has_inverse.2 ⟨h, hleft, fun p => ?_⟩
  exact DFunLike.congr_fun
    (hext ((map ιA ⟨b, hb.2⟩).comp h) (MonoidHom.id _) fun q => congrArg _ (hleft q)) p

end FundamentalGroup

end Flow

end
