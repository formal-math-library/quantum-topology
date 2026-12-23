/-
Quotients of orbifolds by finite groups.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.GermChart
import Canon.Lemmas.GromovWitten.FixedMaps.ChartLifts
import Canon.Lemmas.GromovWitten.FixedMaps.ProductOrbifold

/-!
# The quotient of an orbifold by a finite group

A finite group acts on an orbifold by maps that lift to the charts.  Then the quotient is an
orbifold.  The weight of an orbit is the weight of its points times the order of their stabilisers.

## Main definitions

* `StableMappingClass.Moduli.OrbifoldChart.liftGroup`: the lifts to a chart of a group that fixes
  its centre.

## Main results

* `StableMappingClass.Moduli.OrbifoldChart.exists_quotientChart`: the charts.
* `StableMappingClass.Moduli.IsOrbifoldAtlas.exists_quotient`: the atlas.
-/

open Set Filter Topology Metric Function MulAction

noncomputable section

namespace StableMappingClass.Moduli

/-- Counting a subgroup in an exact sequence. -/
theorem card_ker_mul_card {D Γ T : Type*} [Group D] [Group Γ] [Group T] {j : D →* Γ} {π : Γ →* T}
    (h : π.ker = j.range) (A : Subgroup Γ) :
    Nat.card j.ker * Nat.card A = Nat.card (A.map π) * Nat.card (A.comap j) := by
  have h1 := (π.ker.subgroupOf A).card_mul_index
  have h2 := (j.ker.subgroupOf (A.comap j)).card_mul_index
  have hle : j.ker ≤ A.comap j := fun x hx => by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hx]
    exact A.one_mem
  rw [show (π.ker.subgroupOf A).index = _ from Subgroup.relIndex_ker A π, h,
    ← Subgroup.inf_subgroupOf_right, Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (inf_le_right : j.range ⊓ A ≤ A)).toEquiv] at h1
  rw [show (j.ker.subgroupOf (A.comap j)).index = _ from Subgroup.relIndex_ker _ j,
    Subgroup.map_comap_eq, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv] at h2
  rw [← h1, ← h2]
  ring

universe u

variable {d : ℕ} {X : Type u} [TopologicalSpace X]

namespace OrbifoldChart

section Lift

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {c : OrbifoldChart d X}
  {c' : OrbifoldChart d Y} {c'' : OrbifoldChart d Z} {F : X → Y} {F' : Y → Z}
  {φ ψ : (Fin d → ℂ) → Fin d → ℂ}

theorem IsLift.tendsto (h : c.IsLift c' F φ) : Tendsto φ (𝓝 0) (𝓝 0) := by
  have := h.differentiableAt.self_of_nhds.continuousAt.tendsto
  rwa [h.map_zero] at this

theorem IsLift.comp (h' : c'.IsLift c'' F' ψ) (h : c.IsLift c' F φ) :
    c.IsLift c'' (F' ∘ F) (ψ ∘ φ) where
  map_zero := (congrArg ψ h.map_zero).trans h'.map_zero
  differentiableAt := by
    filter_upwards [h.tendsto.eventually h'.differentiableAt, h.differentiableAt] with v hv hv'
    exact hv.comp v hv'
  apply_eq := by
    filter_upwards [h.tendsto.eventually h'.apply_eq, h.apply_eq] with v hv hv'
    exact hv.trans (congrArg F' hv')

/-- The elements of the group of a chart are lifts of the identity. -/
theorem isLift_act (c : OrbifoldChart d X) (γ : c.G) : c.IsLift c id (c.act γ) where
  map_zero := map_zero _
  differentiableAt := .of_forall fun v => (c.act γ).differentiableAt
  apply_eq := by
    filter_upwards [c.isOpen_source.mem_nhds c.zero_mem] with v hv
    exact ((c.eq_iff v hv _ (c.act_mem γ v hv)).2 ⟨γ, rfl⟩).symm

/-- Two lifts of a map differ by an element of the group of the chart. -/
theorem IsLift.exists_act_eq (h : c.IsLift c' F φ) (h' : c.IsLift c' F ψ) :
    ∃ γ, ∀ᶠ v in 𝓝 0, c'.act γ (φ v) = ψ v := by
  obtain ⟨r, hr, -, hφ, hφs, hφe⟩ := h.exists_ball
  obtain ⟨r', hr', -, hψ, hψs, hψe⟩ := h'.exists_ball
  have h1 : ball (0 : Fin d → ℂ) (min r r') ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have h2 : ball (0 : Fin d → ℂ) (min r r') ⊆ ball 0 r' := ball_subset_ball (min_le_right _ _)
  obtain ⟨γ, hγ⟩ := c'.exists_forall_act_eq isOpen_ball (convex_ball 0 (min r r')) (hφ.mono h1)
    (hψ.mono h2) (hφs.mono_left h1) (hψs.mono_left h2) ((hφe.mono h1).trans (hψe.mono h2).symm)
  exact ⟨γ, eventually_of_mem (ball_mem_nhds _ (lt_min hr hr')) hγ⟩

/-- Lifts with the same invertible derivative are equal. -/
theorem IsLift.eventuallyEq (h : c.IsLift c' F φ) (h' : c.IsLift c' F ψ)
    {M : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)} (hM : HasFDerivAt φ (M : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) 0)
    (hM' : HasFDerivAt ψ (M : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) 0) : φ =ᶠ[𝓝 0] ψ := by
  obtain ⟨γ, hγ⟩ := h.exists_act_eq h'
  have hd := (((c'.act γ).hasFDerivAt.comp 0 hM).congr_of_eventuallyEq
    (hγ.mono fun _ hv => hv.symm)).unique hM'
  filter_upwards [hγ] with v hv
  rw [← hv]
  simpa using (DFunLike.congr_fun hd (M.symm (φ v))).symm

/-- A lift of an invertible map is invertible. -/
theorem IsLift.exists_inverse {F' : Y → X} (h : c.IsLift c' F φ) (h' : c'.IsLift c F' ψ)
    (hF : LeftInverse F' F) : ∃ (M : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)) (χ : (Fin d → ℂ) → Fin d → ℂ),
      HasFDerivAt φ (M : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) 0 ∧ c'.IsLift c F' χ ∧
        HasFDerivAt χ (M.symm : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) 0 := by
  have hid := c.isLift_act 1
  rw [map_one, ← hF.id] at hid
  obtain ⟨γ, hγ⟩ := (h'.comp h).exists_act_eq hid
  have hχ := (c.isLift_act γ).comp h'
  have hA := h.differentiableAt.self_of_nhds.hasFDerivAt
  have hB := hχ.differentiableAt.self_of_nhds.hasFDerivAt
  have hB' : HasFDerivAt (c.act γ ∘ ψ) (fderiv ℂ (c.act γ ∘ ψ) 0) (φ 0) := by rwa [h.map_zero]
  have hBA := ((hB'.comp 0 hA).congr_of_eventuallyEq
    (hγ.mono fun _ hv => hv.symm)).unique (hasFDerivAt_id 0)
  have hAB := (LinearMap.comp_eq_id_comm ℂ _).1 (congrArg ContinuousLinearMap.toLinearMap hBA)
  exact ⟨.equivOfInverse _ _ (fun v => DFunLike.congr_fun hBA v) fun v => DFunLike.congr_fun hAB v,
    _, hA, hχ, hB⟩

end Lift

variable {T : Type} [Group T] [MulAction T X]

/-- The **group of the lifts** of a group that acts near the centre of a chart: an element, with the
derivative of one of its lifts. -/
def liftGroup (c : OrbifoldChart d X) (hc : ∀ t : T, ∃ φ, c.IsLift c (t • ·) φ) :
    Subgroup (T × ((Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ))) where
  carrier := {p | ∃ φ, c.IsLift c (p.1 • ·) φ ∧
    HasFDerivAt φ (p.2 : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) 0}
  one_mem' := by
    refine ⟨id, ?_, hasFDerivAt_id 0⟩
    have hid := c.isLift_act 1
    rw [map_one] at hid
    exact (funext (one_smul T) : ((1 : T) • · : X → X) = id).symm ▸ hid
  mul_mem' := by
    rintro p p' ⟨φ, hφ, hM⟩ ⟨φ', hφ', hM'⟩
    refine ⟨φ ∘ φ', ?_, (hφ'.map_zero.symm ▸ hM).comp 0 hM'⟩
    exact (funext (mul_smul p.1 p'.1) : ((p.1 * p'.1) • · : X → X) = _).symm ▸ hφ.comp hφ'
  inv_mem' := by
    rintro p ⟨φ, hφ, hM⟩
    obtain ⟨ψ, hψ⟩ := hc p.1⁻¹
    obtain ⟨M, χ, hM', hχ, hχM⟩ := hφ.exists_inverse hψ (inv_smul_smul p.1)
    refine ⟨χ, hχ, ?_⟩
    rwa [← ContinuousLinearEquiv.coe_injective (hM.unique hM')] at hχM

/-- The group of a chart acts by lifts. -/
def toLiftGroup (c : OrbifoldChart d X) (hc : ∀ t : T, ∃ φ, c.IsLift c (t • ·) φ) :
    c.G →* c.liftGroup hc :=
  ((1 : c.G →* T).prod c.act).codRestrict _ fun γ => by
    refine ⟨c.act γ, ?_, (c.act γ).hasFDerivAt⟩
    exact (funext (one_smul T) : ((1 : T) • · : X → X) = id).symm ▸ c.isLift_act γ

/-- Every element of a group that acts near the centre of a chart has a lift. -/
theorem exists_mem_liftGroup (c : OrbifoldChart d X) (hc : ∀ t : T, ∃ φ, c.IsLift c (t • ·) φ)
    (t : T) : ∃ p : c.liftGroup hc, p.1.1 = t := by
  obtain ⟨φ, hφ⟩ := hc t
  obtain ⟨ψ, hψ⟩ := hc t⁻¹
  obtain ⟨M, -, hM, -⟩ := hφ.exists_inverse hψ (inv_smul_smul t)
  exact ⟨⟨(t, M), φ, hφ, hM⟩, rfl⟩

/-- The lifts of one element differ by elements of the group of the chart. -/
theorem exists_toLiftGroup_mul (c : OrbifoldChart d X) (hc : ∀ t : T, ∃ φ, c.IsLift c (t • ·) φ)
    {p p' : c.liftGroup hc} (h : p.1.1 = p'.1.1) : ∃ γ, c.toLiftGroup hc γ * p = p' := by
  obtain ⟨φ, hφ, hM⟩ := p.2
  obtain ⟨φ', hφ', hM'⟩ := p'.2
  rw [← h] at hφ'
  obtain ⟨γ, hγ⟩ := hφ.exists_act_eq hφ'
  refine ⟨γ, Subtype.ext (Prod.ext ((one_mul _).trans h) (ContinuousLinearEquiv.coe_injective ?_))⟩
  exact (((c.act γ).hasFDerivAt.comp 0 hM).congr_of_eventuallyEq
    (hγ.mono fun _ hv => hv.symm)).unique hM'

instance [Finite T] (c : OrbifoldChart d X) (hc : ∀ t : T, ∃ φ, c.IsLift c (t • ·) φ) :
    Finite (c.liftGroup hc) := by
  choose p hp using c.exists_mem_liftGroup hc
  exact .of_surjective (fun x : T × c.G => c.toLiftGroup hc x.2 * p x.1) fun p' =>
    let ⟨γ, hγ⟩ := c.exists_toLiftGroup_mul hc (hp p'.1.1)
    ⟨(p'.1.1, γ), hγ⟩

/-- **The chart of a quotient.**  A finite group `T` acts on a space `X` by lifts to a chart, and on
a neighbourhood `N` of its centre the orbits are the fibres of `q : X → Y`.  Then the chart, in
other coordinates and followed by `q`, is a chart of `Y`. -/
theorem exists_quotientChart {Y : Type*} [TopologicalSpace Y] [T2Space Y] [Finite T]
    (c : OrbifoldChart d X) (hc : ∀ t : T, ∃ φ, c.IsLift c (t • ·) φ) {q : X → Y}
    (hqc : Continuous q) (hqo : IsOpenMap q) {N : Set X} (hN : N ∈ 𝓝 (c.toFun 0))
    (hq : ∀ x ∈ N, ∀ x' ∈ N, q x = q x' ↔ ∃ t : T, t • x = x') :
    ∃ (c₁ : OrbifoldChart d X) (c' : OrbifoldChart d Y), (∃ ψ, c₁.IsLift c id ψ) ∧
      c'.source = c₁.source ∧ MapsTo c₁.toFun c₁.source N ∧ c'.toFun = q ∘ c₁.toFun ∧
      (∀ v ∈ c₁.source, c'.stabilizerCard v =
        Nat.card (stabilizer T (c₁.toFun v)) * c₁.stabilizerCard v) ∧
      ∀ {weight : X → ℕ} {chart : X → OrbifoldChart d X}, c.IsChartOf weight chart →
        c₁.IsChartOf weight chart := by
  choose α hα hαM using fun p : c.liftGroup hc => p.2
  have hmul (p p' : c.liftGroup hc) : ∀ᶠ v in 𝓝 0, α (p * p') v = α p (α p' v) := by
    refine (hα (p * p')).eventuallyEq (ψ := α p ∘ α p') ?_ (hαM (p * p')) ?_
    · exact (funext (mul_smul p.1.1 p'.1.1) : ((p.1.1 * p'.1.1) • · : X → X) = _).symm ▸
        (hα p).comp (hα p')
    · exact ((hα p').map_zero.symm ▸ hαM p :).comp 0 (hαM p')
  have hact (γ) : ∀ᶠ v in 𝓝 0, c.act γ v = α (c.toLiftGroup hc γ) v := by
    refine IsLift.eventuallyEq ?_ (hα (c.toLiftGroup hc γ)) (c.act γ).hasFDerivAt (hαM _)
    exact (funext (one_smul T) : ((1 : T) • · : X → X) = id).symm ▸ c.isLift_act γ
  have hact' (γ) (p : c.liftGroup hc) :
      ∀ᶠ v in 𝓝 0, c.act γ (α p v) = α (c.toLiftGroup hc γ * p) v := by
    filter_upwards [(hα p).tendsto.eventually (hact γ), hmul (c.toLiftGroup hc γ) p] with v hv hv'
    exact hv.trans hv'.symm
  have h1 : ∀ᶠ v in 𝓝 0, α 1 v = v := by
    have := hact 1
    rw [map_one, map_one] at this
    exact this.mono fun v hv => hv.symm
  have hcont : ContinuousAt c.toFun 0 :=
    c.continuousOn.continuousAt (c.isOpen_source.mem_nhds c.zero_mem)
  have hs0 := c.isOpen_source.eventually_mem c.zero_mem
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((hs0.and (hcont.eventually_mem hN)).and
    (((eventually_all.2 fun p => (hα p).differentiableAt.and (((hα p).tendsto.eventually hs0).and
      (hα p).apply_eq)).and h1).and (eventually_all.2 fun γ => (hact γ).and
        (eventually_all.2 (hact' γ)))))
  choose! hb1 hb2 hb3 using hb
  have hfib (v) (hv : v ∈ ball (0 : Fin d → ℂ) r) (w) (hw : w ∈ ball (0 : Fin d → ℂ) r) :
      (q ∘ c.toFun) v = (q ∘ c.toFun) w ↔ ∃ p, α p v = w := by
    refine (hq _ (hb1 v hv).2 _ (hb1 w hw).2).trans ⟨fun ⟨t, ht⟩ => ?_, ?_⟩
    · obtain ⟨p, rfl⟩ := c.exists_mem_liftGroup hc t
      obtain ⟨-, hps, hp⟩ := (hb2 v hv).1 p
      obtain ⟨γ, hγ⟩ := (c.eq_iff _ hps w (hb1 w hw).1).1 (hp.trans ht)
      exact ⟨_, ((hb3 v hv γ).2 p).symm.trans hγ⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p.1.1, ((hb2 v hv).1 p).2.2.symm⟩
  have hnhds (V) (hV : V ∈ 𝓝 (0 : Fin d → ℂ)) : q ∘ c.toFun '' V ∈ 𝓝 ((q ∘ c.toFun) 0) := by
    obtain ⟨O, hO, hOo, h0⟩ := _root_.mem_nhds_iff.1
      (inter_mem hV (c.isOpen_source.mem_nhds c.zero_mem))
    refine mem_of_superset (IsOpen.mem_nhds ?_ (mem_image_of_mem _ h0))
      (image_mono (hO.trans inter_subset_left))
    rw [image_comp]
    exact hqo _ (c.isOpen_image O (hO.trans inter_subset_right) hOo)
  obtain ⟨c', e, hs, hsU, he0, h0s, hc', hed, ⟨V, hV, h0V, heV, hsV⟩, ι, hι⟩ :=
    exists_germChart isOpen_ball (mem_ball_self hr) (fun p => (hα p).map_zero)
      (fun p v hv => ((hb2 v hv).1 p).1.differentiableWithinAt) (fun v hv => (hb2 v hv).2) hmul
      (hqc.comp_continuousOn (c.continuousOn.mono fun v hv => (hb1 v hv).1)) hfib hnhds
  replace hsU {v} (hv : v ∈ c'.source) : e.symm v ∈ ball (0 : Fin d → ℂ) r := hsU ⟨v, hv, rfl⟩
  let j : c.G →* c'.G := ι.symm.toMonoidHom.comp (c.toLiftGroup hc)
  have hj (γ) {v} (hv : v ∈ c'.source) : e.symm (c'.act (j γ) v) = c.act γ (e.symm v) := by
    refine (hι (j γ) v hv).trans (Eq.trans ?_ (hb3 _ (hsU hv) γ).1.symm)
    exact congrArg (fun p => α p (e.symm v)) (ι.apply_symm_apply _)
  have hinj {v w} (hv : v ∈ c'.source) (hw : w ∈ c'.source) : e.symm v = e.symm w ↔ v = w :=
    e.symm.injOn.eq_iff (hs hv) (hs hw)
  let c₁ : OrbifoldChart d X :=
    { G := c.G
      act := c'.act.comp j
      source := c'.source
      isOpen_source := c'.isOpen_source
      convex_source := c'.convex_source
      zero_mem := c'.zero_mem
      act_mem := fun γ => c'.act_mem (j γ)
      toFun := c.toFun ∘ e.symm
      continuousOn := c.continuousOn.comp (e.continuousOn_symm.mono hs) fun v hv =>
        (hb1 _ (hsU hv)).1
      isOpen_image := fun U hU hUo => by
        rw [image_comp]
        exact c.isOpen_image _ (image_subset_iff.2 fun v hv => (hb1 _ (hsU (hU hv))).1)
          (e.symm.isOpen_image_of_subset_source hUo (hU.trans hs))
      eq_iff := fun v hv w hw => (c.eq_iff _ (hb1 _ (hsU hv)).1 _ (hb1 _ (hsU hw)).1).trans
        (exists_congr fun γ => by
          rw [← hj γ hv, hinj (c'.act_mem _ v hv) hw]
          rfl) }
  refine ⟨c₁, c'.enlarge c.act.ker, ⟨e.symm, ?_, ?_, .of_forall fun _ => rfl⟩, rfl,
    fun v hv => (hb1 _ (hsU hv)).2, hc', fun v hv => ?_,
    fun h => ⟨fun y => ?_, fun y => ?_, fun v hv => ?_⟩⟩
  · rw [← he0, e.left_inv h0s, he0]
  · exact (c'.isOpen_source.eventually_mem c'.zero_mem).mono fun v hv =>
      hed.differentiableAt (c'.isOpen_source.mem_nhds hv)
  · -- the stabilisers
    let π : c'.G →* T := ((MonoidHom.fst T _).comp (c.liftGroup hc).subtype).comp ι.toMonoidHom
    have hπ : π.ker = j.range := by
      ext p
      refine ⟨fun hp => ?_, ?_⟩
      · obtain ⟨γ, hγ⟩ := c.exists_toLiftGroup_mul hc (p := 1) (p' := ι p) hp.symm
        exact ⟨γ, ι.symm_apply_eq.2 ((mul_one _).symm.trans hγ)⟩
      · rintro ⟨γ, rfl⟩
        exact congrArg (fun p => p.1.1) (ι.apply_symm_apply (c.toLiftGroup hc γ))
    let A : Subgroup c'.G :=
      { carrier := {p | c'.act p v = v}
        one_mem' := DFunLike.congr_fun (map_one c'.act) v
        mul_mem' := fun {p p'} hp hp' => (DFunLike.congr_fun (map_mul c'.act p p') v).trans
          ((congrArg (c'.act p) hp').trans hp)
        inv_mem' := fun {p} hp => by
          have h := DFunLike.congr_fun (map_mul c'.act p⁻¹ p) v
          rw [inv_mul_cancel, map_one] at h
          exact (congrArg (c'.act p⁻¹) hp).symm.trans h.symm }
    have hA (p : c'.G) : p ∈ A ↔ α (ι p) (e.symm v) = e.symm v := by
      rw [← hι p v hv, hinj (c'.act_mem p v hv) hv]
      rfl
    have hmap : A.map π = stabilizer T (c₁.toFun v) := by
      ext t
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ((hb2 _ (hsU hv)).1 (ι p)).2.2.symm.trans (congrArg c.toFun ((hA p).1 hp))
      · intro ht
        obtain ⟨p, rfl⟩ := c.exists_mem_liftGroup hc t
        obtain ⟨-, hps, hp⟩ := (hb2 _ (hsU hv)).1 p
        obtain ⟨γ, hγ⟩ := (c.eq_iff _ hps _ (hb1 _ (hsU hv)).1).1 (hp.trans ht)
        refine ⟨ι.symm (c.toLiftGroup hc γ * p), (hA _).2 ?_, ?_⟩
        · rw [ι.apply_symm_apply]
          exact ((hb3 _ (hsU hv) γ).2 p).symm.trans hγ
        · exact (congrArg (fun p => p.1.1) (ι.apply_symm_apply (c.toLiftGroup hc γ * p))).trans
            (one_mul p.1.1)
    have hker : j.ker = c.act.ker := by
      ext γ
      exact (EmbeddingLike.map_eq_one_iff (f := ι.symm)).trans
        ⟨fun h => MonoidHom.mem_ker.2 (congrArg (fun p : c.liftGroup hc => p.1.2) h),
          fun h => Subtype.ext (Prod.ext rfl h)⟩
    have := card_ker_mul_card hπ A
    rw [hmap, hker] at this
    exact (c'.stabilizerCard_enlarge _ v).trans this
  · exact isCompatible_of_exists_lift (fun U hU hUo hne => ⟨U, Subset.rfl, hUo, hne, c, e.symm,
      h.compatible y, hed.mono hU, fun v hv => (hb1 _ (hsU (hU hv))).1, fun _ _ => rfl⟩)
  · intro U hU hUo hne hmap
    obtain ⟨W, hW, hWo, ⟨w, hw⟩, φ, hφ, hφi, hφs, hφe⟩ := h.compatible' y U hU hUo hne
      fun u hu => by
        obtain ⟨v, hv, hvu⟩ := hmap hu
        exact ⟨e.symm v, (hb1 _ (hsU hv)).1, hvu⟩
    obtain ⟨v, hv, hvw⟩ := hmap (hW hw)
    obtain ⟨γ, hγ⟩ := (c.eq_iff _ (hφs hw) _ (hb1 _ (hsU hv)).1).1 ((hφe hw).trans hvw.symm)
    have ho := e.symm.isOpen_image_of_subset_source c'.isOpen_source hs
    have hO : e.symm '' c'.source ⊆ e.source := image_subset_iff.2 fun v hv => e.map_target (hs hv)
    have hψ : DifferentiableOn ℂ (c.act γ ∘ φ) W :=
      (c.act γ).differentiable.comp_differentiableOn hφ
    refine ⟨W ∩ (c.act γ ∘ φ) ⁻¹' (e.symm '' c'.source), inter_subset_left.trans hW,
      hψ.continuousOn.isOpen_inter_preimage hWo ho, ⟨w, hw, v, hv, hγ.symm⟩, e ∘ c.act γ ∘ φ,
      heV.comp (hψ.mono inter_subset_left) fun u hu => hsV hu.2, fun u hu u' hu' huu =>
        hφi hu.1 hu'.1 ((c.act γ).injective (e.injOn (hO hu.2) (hO hu'.2) huu)),
      fun u hu => ?_, fun u hu => ?_⟩
    · obtain ⟨x, hx, hxu⟩ := hu.2
      exact mem_of_eq_of_mem ((congrArg e hxu.symm).trans (e.right_inv (hs hx))) hx
    · refine (congrArg c.toFun (e.left_inv (hO hu.2))).trans (Eq.trans ?_ (hφe hu.1))
      exact ((c.eq_iff _ (hφs hu.1) _ (c.act_mem γ _ (hφs hu.1))).2 ⟨γ, rfl⟩).symm
  · refine (h.weight_eq _ (hb1 _ (hsU hv)).1).trans (Nat.card_congr (Equiv.subtypeEquivRight
      fun γ => ?_))
    rw [← hj γ hv, hinj (c'.act_mem _ v hv) hv]
    rfl

end OrbifoldChart

variable {weight : X → ℕ} {chart : X → OrbifoldChart d X}

/-- **Charts of an orbit space.**  A finite group acts on an orbifold by lifts to the charts, and its
orbits are the fibres of an open map `q`.  At every point there is a chart of the orbifold that is
also one of the target of `q` when it is followed by `q`. -/
theorem IsOrbifoldAtlas.exists_orbitChart [T2Space X] {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (h : IsOrbifoldAtlas weight chart) {S : Type} [Group S] [Finite S] [MulAction S X]
    [ContinuousConstSMul S X]
    (hlift : ∀ (s : S) x, ∃ φ, (chart x).IsLift (chart (s • x)) (s • ·) φ) {q : X → Y}
    (hqc : Continuous q) (hqo : IsOpenMap q) (hq : ∀ x x', q x = q x' ↔ ∃ s : S, s • x = x')
    (x : X) : ∃ (c : OrbifoldChart d X) (c' : OrbifoldChart d Y), c.IsChartOf weight chart ∧
      (∃ ψ, c.IsLift (chart x) id ψ) ∧ c'.source = c.source ∧ c'.toFun = q ∘ c.toFun ∧
        ∀ v ∈ c.source, c'.stabilizerCard v =
          Nat.card (stabilizer S (c.toFun v)) * c.stabilizerCard v := by
  -- near the point only its stabiliser acts
  have hN : ∀ᶠ p in 𝓝 (x, x), ∀ s : S, s • p.1 = p.2 → s ∈ stabilizer S x := by
    refine eventually_all.2 fun s => ?_
    by_cases hs : s ∈ stabilizer S x
    · exact .of_forall fun _ _ => hs
    · have ho : IsOpen {p : X × X | s • p.1 ≠ p.2} :=
        isOpen_ne_fun (continuous_fst.const_smul s) continuous_snd
      exact (ho.eventually_mem (x := (x, x)) hs).mono fun p hp hp' => absurd hp' hp
  obtain ⟨N, hN, N', hN', hNN⟩ := mem_nhds_prod_iff.1 hN
  have hs {x' x''} (hx' : x' ∈ N ∩ N') (hx'' : x'' ∈ N ∩ N') {s : S} (hs : s • x' = x'') :
      s ∈ stabilizer S x := hNN (mk_mem_prod hx'.1 hx''.2) s hs
  obtain ⟨c, c', h0, hcs, hcN, hcq, hcard, hc⟩ := (chart x).exists_quotientChart
    (T := stabilizer S x) (fun t => by
      have h := hlift t x
      rwa [show (t : S) • x = x from t.2] at h) hqc hqo (N := N ∩ N')
    (by rw [h.apply_zero]; exact inter_mem hN hN') fun x' hx' x'' hx'' => (hq x' x'').trans
      ⟨fun ⟨s, h⟩ => ⟨⟨s, hs hx' hx'' h⟩, h⟩, fun ⟨t, h⟩ => ⟨t, h⟩⟩
  refine ⟨c, c', hc (h.isChartOf x), h0, hcs, hcq, fun v hv => ?_⟩
  rw [hcard v hv]
  refine congrArg (· * _) (Nat.card_congr
    { toFun := fun t => ⟨t.1.1, t.2⟩
      invFun := fun s => ⟨⟨s.1, hs (hcN hv) (hcN hv) s.2⟩, s.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })

/-- **The quotient of an orbifold by a finite group** that acts by lifts to the charts is an
orbifold.  The weight of an orbit is that of its points times the order of their stabilisers, and
the charts of the quotient are charts of the orbifold, followed by the quotient map. -/
theorem IsOrbifoldAtlas.exists_quotient [T2Space X] {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (h : IsOrbifoldAtlas weight chart) {S : Type} [Group S] [Finite S] [MulAction S X]
    [ContinuousConstSMul S X] (hw : ∀ (s : S) x, weight (s • x) = weight x)
    (hlift : ∀ (s : S) x, ∃ φ, (chart x).IsLift (chart (s • x)) (s • ·) φ) {q : X → Y}
    (hqc : Continuous q) (hqo : IsOpenMap q) (hqs : Surjective q)
    (hq : ∀ x x', q x = q x' ↔ ∃ s : S, s • x = x') :
    ∃ (weight' : Y → ℕ) (chart' : Y → OrbifoldChart d Y), IsOrbifoldAtlas weight' chart' ∧
      (∀ x, weight' (q x) = Nat.card (stabilizer S x) * weight x) ∧
      ∀ x, ∃ c : OrbifoldChart d X, c.IsChartOf weight chart ∧ (∃ ψ, c.IsLift (chart x) id ψ) ∧
        c.toFun 0 = x ∧ c.source = (chart' (q x)).source ∧
          (chart' (q x)).toFun = q ∘ c.toFun := by
  choose c c' hc hlc hcs hcq hcard using h.exists_orbitChart hlift hqc hqo hq
  have hc0 {b : OrbifoldChart d X} {x : X} (hb : ∃ ψ, b.IsLift (chart x) id ψ) : b.toFun 0 = x := by
    obtain ⟨ψ, hψ⟩ := hb
    exact hψ.apply_eq.self_of_nhds.symm.trans ((congrArg _ hψ.map_zero).trans (h.apply_zero x))
  have hmap (s : S) {b : OrbifoldChart d X} (hb : b.IsChartOf weight chart) :
      (b.mapHomeomorph (.smul s)).IsChartOf weight chart :=
    hb.mapHomeomorph h (.smul s) (hw s) (hlift s) (hlift s⁻¹)
  have hW {x x' : X} (hx : q x = q x') :
      Nat.card (stabilizer S x) * weight x = Nat.card (stabilizer S x') * weight x' := by
    obtain ⟨s, rfl⟩ := (hq x x').1 hx
    rw [hw, Nat.card_congr (stabilizerEquivStabilizer rfl).toEquiv]
  refine ⟨fun y => Nat.card (stabilizer S (surjInv hqs y)) * weight (surjInv hqs y),
    fun y => c' (surjInv hqs y), ⟨fun y => ?_, fun y v hv => ?_, fun y y' => ?_⟩,
    fun x => hW (surjInv_eq hqs _), fun x => ?_⟩
  · rw [hcq, comp_apply, hc0 (hlc _), surjInv_eq hqs]
  · rw [hcs] at hv
    rw [hcard _ v hv, ← (hc _).weight_eq v hv]
    exact hW ((surjInv_eq hqs _).trans (congrFun (hcq _) v))
  · intro U hU hUo ⟨v, hv⟩ hUm
    rw [hcs] at hU
    obtain ⟨w, hw, hwv⟩ := hUm hv
    rw [hcq, hcq] at hwv
    obtain ⟨s, hs⟩ := (hq _ _).1 hwv.symm
    rw [hcs] at hw
    obtain ⟨W, hWU, hWo, hWne, φ, hφ, hφi, hφs, hφe⟩ := h.isCompatible (hmap s (hc _)).compatible
      (hc _).compatible' (U ∩ (fun v => s • (c _).toFun v) ⁻¹' (c (surjInv hqs y')).target)
      (inter_subset_left.trans hU) (((c _).continuousOn.mono hU).const_smul s
        |>.isOpen_inter_preimage hUo (c _).isOpen_target) ⟨v, hv, w, hw, hs.symm⟩ fun _ hu => hu.2
    refine ⟨W, hWU.trans inter_subset_left, hWo, hWne, φ, hφ, hφi, (hcs _).symm ▸ hφs,
      fun u hu => ?_⟩
    rw [hcq, hcq]
    exact ((congrArg q (hφe hu)).trans ((hq _ _).2 ⟨s, rfl⟩).symm)
  · obtain ⟨s, hs⟩ := (hq _ _).1 (surjInv_eq hqs (q x))
    have hl : ∃ ψ, ((c (surjInv hqs (q x))).mapHomeomorph (.smul s)).IsLift (chart x) id ψ := by
      obtain ⟨ψ, hψ⟩ := hlc (surjInv hqs (q x))
      obtain ⟨φ, hφ⟩ := hlift s (surjInv hqs (q x))
      rw [hs] at hφ
      exact ⟨_, (hφ.comp hψ).map_zero, (hφ.comp hψ).differentiableAt, (hφ.comp hψ).apply_eq⟩
    refine ⟨_, hmap s (hc _), hl, hc0 hl, (hcs _).symm, ?_⟩
    rw [hcq]
    exact funext fun v => (hq _ _).2 ⟨s, rfl⟩

end StableMappingClass.Moduli
