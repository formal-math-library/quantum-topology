/-
Cocycles on the complement of curves that are trivial on small loops.
-/
import Canon.Lemmas.FundamentalGroup.CocyclePatch
import Canon.Lemmas.Topology.CechHolonomy
import Canon.Lemmas.Topology.ConvexPuncture

/-!
# A cocycle trivial near every curve is trivial

Let `B` be a convex open set in a real normed space of dimension at least three, `D` a finite set
and `C` a closed subset of finitely many continuously differentiable curves. If a cocycle on the
paths of `B \ C` is trivial on the loops near every point of `C` in `B` outside `D`, then it is
trivial on every loop of `B \ C`: it extends over the simply connected set `B \ D`. For instance,
meridians generate the fundamental group of the complement of a graph up to conjugation.

## Main result

* `VanKampen.IsCocycleOn.eq_one_of_forall_small`: the statement above.
-/

open Set Topology unitInterval

namespace VanKampen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [Group H]

/-- A cocycle is trivial on the loops of a convex set on whose paths it is a cocycle. -/
theorem IsCocycleOn.eq_one_of_convex {X : Set E} {Φ : ∀ a b : E, Path a b → H}
    (h : IsCocycleOn X Φ) {U : Set E} (hU : Convex ℝ U) (hUX : U ⊆ X) {a : E} (p : Path a a)
    (hp : ∀ t, p t ∈ U) : Φ _ _ p = 1 := by
  have ha : a ∈ U := by simpa using hp 0
  have : ContractibleSpace U := hU.contractibleSpace ⟨a, ha⟩
  let g : C(U, E) := ⟨Subtype.val, continuous_subtype_val⟩
  refine (congr_of_forall_eq Φ p ((p.subtypeMk hp).map g.continuous) fun t => rfl).trans
    ((h.map_eq g (fun z => hUX z.2) (p.subtypeMk hp) (Path.refl (⟨a, ha⟩ : U))).trans ?_)
  exact h.of_forall_eq_const (hUX ha) _ fun t => rfl

omit [NormedSpace ℝ E] in
/-- A cocycle takes the same value on two paths with the same ends in a set on whose loops it is
trivial. -/
theorem IsCocycleOn.eq_of_loops {X S : Set E} {Φ : ∀ a b : E, Path a b → H}
    (h : IsCocycleOn X Φ) (hSX : S ⊆ X)
    (hS : ∀ (a : E) (p : Path a a), (∀ t, p t ∈ S) → Φ _ _ p = 1) {a b : E} (p q : Path a b)
    (hp : ∀ t, p t ∈ S) (hq : ∀ t, q t ∈ S) : Φ _ _ p = Φ _ _ q := by
  have hp' : ∀ t, p t ∈ X := fun t => hSX (hp t)
  have hq' : ∀ t, q t ∈ X := fun t => hSX (hq t)
  have h1 := hS a (p.trans q.symm) (Path.trans_mem hp (Path.symm_mem hq))
  have h2 := hS a (q.trans q.symm) (Path.trans_mem hq (Path.symm_mem hq))
  rw [h.1 p q.symm hp' (Path.symm_mem hq')] at h1
  rw [h.1 q q.symm hq' (Path.symm_mem hq')] at h2
  exact mul_right_cancel (h1.trans h2.symm)

variable [FiniteDimensional ℝ E] {ι : Type*} [Finite ι] {γ : ι → ℝ → E}

/-- **Extension over a complement of finitely many points.** A cocycle on the complement of
curves in a convex open set that is trivial on the loops near every point of the curves off a
finite set is trivial on every loop. -/
theorem IsCocycleOn.eq_one_of_forall_small (hE : 2 < Module.finrank ℝ E)
    (hγ : ∀ i, ContDiff ℝ 1 (γ i)) {B C D : Set E} (hB : IsOpen B) (hBc : Convex ℝ B)
    (hC : IsClosed C) (hCγ : C ⊆ ⋃ i, range (γ i)) (hD : D.Finite)
    {Φ : ∀ a b : E, Path a b → H} (h : IsCocycleOn (B \ C) Φ)
    (hsmall : ∀ x ∈ (B ∩ C) \ D, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∀ (a : E) (p : Path a a), (∀ t, p t ∈ (B ∩ U) \ C) → Φ _ _ p = 1)
    {a : E} (p : Path a a) (hp : ∀ t, p t ∈ B \ C)
    (hpD : ∀ t, p t ∉ D) : Φ _ _ p = 1 := by
  classical
  have hV : IsOpen (B \ D) := hB.sdiff hD.isClosed
  -- the good balls
  let J := {U : Set E // IsOpen U ∧ Convex ℝ U ∧ U.Nonempty ∧ U ⊆ B \ D ∧
    ∀ (a : E) (p : Path a a), (∀ t, p t ∈ U \ C) → Φ _ _ p = 1}
  have hcover : ∀ x ∈ B \ D, ∃ U : J, x ∈ U.1 := by
    intro x hx
    obtain ⟨W, hW, hxW, hWl⟩ : ∃ W : Set E, IsOpen W ∧ x ∈ W ∧
        ∀ V : Set E, Convex ℝ V → V ⊆ W → V ⊆ B →
          ∀ (a : E) (p : Path a a), (∀ t, p t ∈ V \ C) → Φ _ _ p = 1 := by
      by_cases hxC : x ∈ C
      · obtain ⟨U, hU, hxU, hUl⟩ := hsmall x ⟨⟨hx.1, hxC⟩, hx.2⟩
        exact ⟨U, hU, hxU, fun V _ hVU hVB a p hp => hUl a p fun t =>
          ⟨⟨hVB (hp t).1, hVU (hp t).1⟩, (hp t).2⟩⟩
      · exact ⟨Cᶜ, hC.isOpen_compl, hxC, fun V hVc hVC hVB a p hp =>
          h.eq_one_of_convex hVc (fun y hy => ⟨hVB hy, hVC hy⟩) p fun t => (hp t).1⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ((hW.inter hV).mem_nhds ⟨hxW, hx⟩)
    exact ⟨⟨Metric.ball x r, Metric.isOpen_ball, convex_ball x r,
      ⟨x, Metric.mem_ball_self hr⟩, fun y hy => (hball hy).2,
      hWl _ (convex_ball x r) (fun y hy => (hball hy).1) fun y hy => (hball hy).2.1⟩,
      Metric.mem_ball_self hr⟩
  have hBC : ∀ U : J, U.1 \ C ⊆ B \ C := fun U y hy => ⟨(U.2.2.2.2.1 hy.1).1, hy.2⟩
  have hpc : ∀ {W : Set E}, IsOpen W → Convex ℝ W → W.Nonempty → IsPathConnected (W \ C) :=
    fun hW hc hne => isPathConnected_diff_of_subset_curves hE hγ hC hCγ hW hc hne
  choose q hq using fun U : J => (hpc U.2.1 U.2.2.1 U.2.2.2.1).nonempty
  -- the primitive on the complement of `C`
  let f : J → E → H := fun U y => if hy : y ∈ U.1 \ C then
    Φ _ _ ((hpc U.2.1 U.2.2.1 U.2.2.2.1).joinedIn (q U) (hq U) y hy).somePath else 1
  have hf : ∀ (U : J) {x y : E} (r : Path x y), (∀ t, r t ∈ U.1 \ C) →
      f U y = f U x * Φ _ _ r := by
    intro U x y r hr
    have hx : x ∈ U.1 \ C := by simpa using hr 0
    have hy : y ∈ U.1 \ C := by simpa using hr 1
    simp only [f, dif_pos hx, dif_pos hy]
    set P := (hpc U.2.1 U.2.2.1 U.2.2.2.1).joinedIn (q U) (hq U) x hx
    rw [← h.1 P.somePath r (fun t => hBC U (P.somePath_mem t)) fun t => hBC U (hr t)]
    exact h.eq_of_loops (hBC U) U.2.2.2.2.2 _ _ (fun t => JoinedIn.somePath_mem _ t)
      (Path.trans_mem P.somePath_mem hr)
  -- transition constants
  have hconst : ∀ (U V : J) (x y : E), x ∈ (U.1 ∩ V.1) \ C → y ∈ (U.1 ∩ V.1) \ C →
      f V x * (f U x)⁻¹ = f V y * (f U y)⁻¹ := by
    intro U V x y hx hy
    have hj := (hpc (U.2.1.inter V.2.1) (U.2.2.1.inter V.2.2.1) ⟨x, hx.1⟩).joinedIn x hx y hy
    rw [hf U hj.somePath fun t => ⟨(hj.somePath_mem t).1.1, (hj.somePath_mem t).2⟩,
      hf V hj.somePath fun t => ⟨(hj.somePath_mem t).1.2, (hj.somePath_mem t).2⟩]
    group
  have hoff : ∀ {W : Set E}, IsOpen W → Convex ℝ W → W.Nonempty → ∃ y, y ∈ W \ C :=
    fun hW hc hne => (hpc hW hc hne).nonempty
  let T : J → J → H := fun U V => if hne : (U.1 ∩ V.1).Nonempty then
    f V (hoff (U.2.1.inter V.2.1) (U.2.2.1.inter V.2.2.1) hne).choose *
      (f U (hoff (U.2.1.inter V.2.1) (U.2.2.1.inter V.2.2.1) hne).choose)⁻¹ else 1
  have hT : ∀ (U V : J) (y : E), y ∈ (U.1 ∩ V.1) \ C → f V y * (f U y)⁻¹ = T U V := by
    intro U V y hy
    have hne : (U.1 ∩ V.1).Nonempty := ⟨y, hy.1⟩
    change _ = dite _ _ _
    rw [dif_pos hne]
    exact hconst U V y _ hy (hoff (U.2.1.inter V.2.1) (U.2.2.1.inter V.2.2.1) hne).choose_spec
  have hTmul : ∀ U V W : J, (U.1 ∩ V.1 ∩ W.1).Nonempty → T U W = T V W * T U V := by
    intro U V W hne
    obtain ⟨y, ⟨⟨hU, hV⟩, hW⟩, hyC⟩ := hoff ((U.2.1.inter V.2.1).inter W.2.1)
      ((U.2.2.1.inter V.2.2.1).inter W.2.2.1) hne
    rw [← hT U W y ⟨⟨hU, hW⟩, hyC⟩, ← hT V W y ⟨⟨hV, hW⟩, hyC⟩, ← hT U V y ⟨⟨hU, hV⟩, hyC⟩]
    group
  choose c hc using fun x : ↥(B \ D) => hcover x.1 x.2
  let g : J → ↥(B \ D) → H := fun U x => if (x : E) ∈ C then T (c x) U else f U x
  have hg : ∀ (U V : J) (x : ↥(B \ D)), (x : E) ∈ U.1 → (x : E) ∈ V.1 →
      g V x * (g U x)⁻¹ = T U V := by
    intro U V x hU hV
    by_cases hxC : (x : E) ∈ C
    · simp only [g, if_pos hxC]
      rw [hTmul (c x) U V ⟨x, ⟨hc x, hU⟩, hV⟩, mul_inv_cancel_right]
    · simp only [g, if_neg hxC]
      exact hT U V x ⟨⟨hU, hV⟩, hxC⟩
  let L : Topology.LocalPrimitives J ↥(B \ D) H :=
    { U := fun U => Subtype.val ⁻¹' U.1
      g := g
      isOpen_U := fun U => U.2.1.preimage continuous_subtype_val
      exists_mem_U := fun x => ⟨c x, hc x⟩
      eventually_eq := fun U V x hU hV => ⟨univ, Filter.univ_mem, fun y _ hyU hyV => by
        rw [hg U V y hyU hyV, hg U V x hU hV]⟩ }
  -- the extension
  let Ψ : ∀ a b : E, Path a b → H := fun a b r =>
    if hr : ∀ t, r t ∈ B \ D then L.hol (r.subtypeMk hr) else 1
  have hsub : (B \ C) \ D ⊆ B \ D := fun y hy => ⟨hy.1.1, hy.2⟩
  have hΨ : IsCocycleOn ((B \ C) \ D) Ψ := by
    refine ⟨fun r s hr hs => ?_, fun r s hr hs hrs => ?_⟩
    · have hr' := fun t => hsub (hr t)
      have hs' := fun t => hsub (hs t)
      simp only [Ψ, dif_pos hr', dif_pos hs', dif_pos (Path.trans_mem hr' hs'),
        Path.subtypeMk_trans r s hr' hs' (Path.trans_mem hr' hs'), L.hol_trans]
    · simp only [Ψ, dif_pos fun t => hsub (hr t), dif_pos fun t => hsub (hs t)]
      let i : C(↥((B \ C) \ D), ↥(B \ D)) := ⟨inclusion hsub, continuous_inclusion hsub⟩
      exact L.hol_eq_of_homotopic (Path.Homotopic.of_forall_eq
        (p' := (r.subtypeMk hr).map i.continuous) (q' := (s.subtypeMk hs).map i.continuous)
        (fun t => rfl) (fun t => rfl) (hrs.map i))
  have hΦ' : IsCocycleOn ((B \ C) \ D) Φ := h.mono sdiff_subset
  have hpX : ∀ t, p t ∈ (B \ C) \ D := fun t => ⟨hp t, hpD t⟩
  have hag : Φ _ _ p = Ψ _ _ p := by
    refine IsCocycleOn.eq_of_forall_mem (W := fun U : J => U.1) (fun U => U.2.1) hΦ' hΨ
      (fun y hy => ?_) (fun U a b r hr hrU => ?_) p hpX
    · obtain ⟨U, hU⟩ := hcover y (hsub hy)
      exact mem_iUnion.2 ⟨U, hU⟩
    · have hrD : ∀ t, r t ∈ B \ D := fun t => hsub (hr t)
      have ha : a ∉ C := by simpa using (hr 0).1.2
      have hb : b ∉ C := by simpa using (hr 1).1.2
      simp only [Ψ, dif_pos hrD]
      rw [L.hol_eq_of_forall_mem U (r.subtypeMk hrD) hrU]
      simp only [L, g, if_neg ha, if_neg hb]
      rw [hf U r fun t => ⟨hrU t, (hr t).1.2⟩, inv_mul_cancel_left]
  rw [hag]
  have hpD' : ∀ t, p t ∈ B \ D := fun t => hsub (hpX t)
  simp only [Ψ, dif_pos hpD']
  have hBne : B.Nonempty := ⟨a, by simpa using (hp 0).1⟩
  have := (hBc.isSimplyConnected_diff_finite hE hB hBne hD).simplyConnectedSpace
  rw [L.hol_eq_of_homotopic (SimplyConnectedSpace.paths_homotopic _ (Path.refl _)), L.hol_refl]

end VanKampen
