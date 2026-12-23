/-
Built pieces and the sides they are built from.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Built
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Invariant

/-!
# Moving levels and sides of built pieces

Built pieces are carried along smooth families of levels and sides in which the orbits ending at
zeros of index two start in the open sides.  In particular they do not depend on the function
cutting out a side, nor on the level in which a side is seen along the orbits.

## Main results

* `HandleCalculus.Trisect.Corner.IsOf.side_neg`: orbits to zeros of index two start in the side.
* `HandleCalculus.Trisect.exists_isBuilt_of_side`: levels with such sides have built pieces.
* `HandleCalculus.Trisect.IsBuilt.isCarried_family`: families of levels and sides.
* `HandleCalculus.Trisect.IsBuilt.isCarried_of_sign_eq`: functions with one side.
* `HandleCalculus.Trisect.IsBuilt.isCarried_of_hasOrbitSide`: one side seen in two levels.
-/

noncomputable section

open Set Filter Canon Bridge.HeegaardStable HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {A B : Corner M}
  {T T' : Fin 3 → Set M} {h ν : M → ℝ}

/-- The orbits of the level of a corner which end at zeros of index two start in the open side. -/
theorem Corner.IsOf.side_neg (hA : A.IsOf X φ) {y q : M} (hy : A.level y = 0)
    (hq : IsLinearZero X q 2) (ht : Tendsto (fun t => φ t y) atTop (𝓝 q)) : A.side y < 0 := by
  by_contra hn
  exact ((hA.flow ()).pos_of_tendsto (hA.cut_top.isFlowCut ())
    (hA.top_pos () y hy (not_lt.1 hn)).le hq.field_eq_zero ht).not_gt
    ((hA.top_neg_iff () q 2 hq).2 le_rfl)

variable [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 4) M}

/-- A level with a transverse side in which the orbits to zeros of index two start has built
pieces. -/
theorem exists_isBuilt_of_side (hA : A.IsOf X φ) (hh : IsFlowCut X h)
    (hν : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ν)
    (hneg : ∀ q i, IsLinearZero X q i → (h q < 0 ↔ i ≤ 1))
    (hindep : ∀ x, h x = 0 → ν x = 0 → LinearIndependent ℝ
      ![differential (𝓡 4) 𝓘(ℝ, ℝ) h x, differential (𝓡 4) 𝓘(ℝ, ℝ) ν x])
    (hK : ∀ y q, h y = 0 → IsLinearZero X q 2 →
      Tendsto (fun t => φ t y) atTop (𝓝 q) → ν y < 0) :
    ∃ v T, IsBuilt X φ ⟨h, ν, v⟩ T := by
  have hf := hA.flow ()
  obtain ⟨S, hS⟩ := exists_isCornerFamily (P := Unit) hf (isCutFamily_const hf.contMDiff_field hh)
    (isRatedFamily_const hf.contMDiff_field hν) (fun _ => hneg) (hA.cut_top.isFlowCut ())
    (hA.top_neg_iff ()) (fun _ => hindep) fun _ => hK
  obtain ⟨δ₀, hδ₀, hex⟩ := Corner.IsOf.exists_isBuilt
    (A := ⟨h, ν, fun x => A.upper (φ S x)⟩) (hS S le_rfl)
  obtain ⟨η, -, hb⟩ := hex δ₀ ⟨hδ₀, le_rfl⟩
  exact ⟨_, _, hb⟩

/-- **Built pieces are carried along families of levels and sides.** -/
theorem IsBuilt.isCarried_family {H N : ℝ → M → ℝ} {v w : M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => H q.1 q.2))
    (hN : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => N q.1 q.2))
    (hcut : ∀ t ∈ Icc (0 : ℝ) 1, IsFlowCut X (H t))
    (hneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q i, IsLinearZero X q i → (H t q < 0 ↔ i ≤ 1))
    (hindep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x = 0 → N t x = 0 → LinearIndependent ℝ
      ![differential (𝓡 4) 𝓘(ℝ, ℝ) (H t) x, differential (𝓡 4) 𝓘(ℝ, ℝ) (N t) x])
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y q, H t y = 0 → IsLinearZero X q 2 →
      Tendsto (fun s => φ s y) atTop (𝓝 q) → N t y < 0)
    (hT : IsBuilt X φ ⟨H 0, N 0, v⟩ T) (hT' : IsBuilt X φ ⟨H 1, N 1, w⟩ T')
    (o : Manifold.Orientation (𝓡 4) M) : IsCarried o T T' := by
  have hf := hT.1.flow ()
  obtain ⟨S, hS⟩ := exists_isCornerFamily (P := Icc (0 : ℝ) 1) hf
    (h := fun p => H p) (ν := fun p => N p)
    ⟨isRatedFamily_of_contMDiff hf.contMDiff_field hH continuous_subtype_val,
      fun p => (hcut p p.2).pos⟩
    (isRatedFamily_of_contMDiff hf.contMDiff_field hN continuous_subtype_val)
    (fun p => hneg p p.2) (hT.1.cut_top.isFlowCut ()) (hT.1.top_neg_iff ())
    (fun p => hindep p p.2) fun p => hK p p.2
  have hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => v (φ S q.2) :=
    ((hT.1.cut_top.contMDiff ()).comp
      (hf.isFlow.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))).comp contMDiff_snd
  have hp : IsCornerPath X φ ⟨H 0, N 0, fun x => v (φ S x)⟩ ⟨H 1, N 1, fun x => v (φ S x)⟩ :=
    ⟨H, N, fun _ x => v (φ S x), hH, hN, hV, hS S le_rfl, rfl, rfl⟩
  exact hT.isCarried (((eqvGen_isCornerPath_top hT.1 hp.isOf.1).trans _ _ _
    (Relation.EqvGen.rel _ _ hp)).trans _ _ _ (eqvGen_isCornerPath_top hp.isOf.2 hT'.1)) hT' o

/-- Functions with the same signs on a level cut out their sides with convex combinations. -/
theorem linearIndependent_convex (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {μ : M → ℝ}
    (hν : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ν) (hμ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ μ)
    (hsign : ∀ y, h y = 0 → 0 < ν y → 0 < μ y) {x : M} (hx : h x = 0) (hνx : ν x = 0)
    (hμx : μ x = 0)
    (hi : LinearIndependent ℝ
      ![differential (𝓡 4) 𝓘(ℝ, ℝ) h x, differential (𝓡 4) 𝓘(ℝ, ℝ) ν x])
    (hi' : LinearIndependent ℝ
      ![differential (𝓡 4) 𝓘(ℝ, ℝ) h x, differential (𝓡 4) 𝓘(ℝ, ℝ) μ x])
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![differential (𝓡 4) 𝓘(ℝ, ℝ) h x,
      differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => ν y + s * (μ y - ν y)) x] := by
  have hd1 : differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => ν y + s * (μ y - ν y)) x =
      (1 - s) • differential (𝓡 4) 𝓘(ℝ, ℝ) ν x + s • differential (𝓡 4) 𝓘(ℝ, ℝ) μ x := by
    rw [show (fun y => ν y + s * (μ y - ν y)) = fun y => ν y + s * (μ y + (-1) * ν y) by
        funext y; ring, differential_add_const_mul hν (w := fun y => μ y + (-1) * ν y)
        (hμ.add (contMDiff_const.mul hν)),
      differential_add_const_mul hμ hν]
    module
  obtain ⟨-, w, -, -, hw, hw1⟩ := exists_dual_of_linearIndependent_pair hi
  obtain ⟨γ, hγ0, hγc, hγh, hγd⟩ := exists_curve_in_level hh hφ hx hw
  -- along the curve both functions increase
  have hμw : 0 ≤ differential (𝓡 4) 𝓘(ℝ, ℝ) μ x w := by
    have hνγ := hasDerivAt_iff_tendsto_slope.1 (hγd ν hν)
    have hμγ := hasDerivAt_iff_tendsto_slope.1 (hγd μ hμ)
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun t (ht : (0 : ℝ) < t) => ht.ne'
    rw [hw1] at hνγ
    refine ge_of_tendsto (hμγ.mono_left hle) ?_
    filter_upwards [(hνγ.mono_left hle).eventually (eventually_gt_nhds one_pos),
      hγh.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hth (ht0 : 0 < t)
    simp only [slope_def_field, hγ0, hνx, hμx, sub_zero] at ht ⊢
    exact (div_pos (hsign _ hth ((div_pos_iff_of_pos_right ht0).1 ht)) ht0).le
  rw [hd1, LinearIndependent.pair_iff]
  intro a b hab
  have hzero : b * ((1 - s) + s * differential (𝓡 4) 𝓘(ℝ, ℝ) μ x w) = 0 := by
    have := DFunLike.congr_fun hab w
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply, hw, hw1, mul_zero, zero_add,
      mul_one] at this
    exact this
  rcases hs.2.eq_or_lt with rfl | hlt
  · exact LinearIndependent.pair_iff.1 hi' a b (by simpa using hab)
  · have hb : b = 0 := (mul_eq_zero.1 hzero).resolve_right
      (by nlinarith [mul_nonneg hs.1 hμw])
    subst hb
    exact LinearIndependent.pair_iff.1 hi a 0 (by simpa using hab)

/-- **Built pieces do not depend on the function cutting out the side.** -/
theorem IsBuilt.isCarried_of_sign_eq {μ v w : M → ℝ} (hT : IsBuilt X φ ⟨h, ν, v⟩ T)
    (hT' : IsBuilt X φ ⟨h, μ, w⟩ T')
    (hsign : ∀ x, h x = 0 → (μ x < 0 ↔ ν x < 0) ∧ (μ x = 0 ↔ ν x = 0))
    (o : Manifold.Orientation (𝓡 4) M) : IsCarried o T T' := by
  have hh : IsFlowCut X h := hT.1.cut_level.isFlowCut ()
  have hν : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ν := hT.1.rated_side.contMDiff ()
  have hμ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ μ := hT'.1.rated_side.contMDiff ()
  have hpos : ∀ x, h x = 0 → 0 < ν x → 0 < μ x := fun x hx hn =>
    (ne_iff_lt_or_gt.1 fun e => hn.ne' ((hsign x hx).2.1 e)).resolve_left fun e =>
      hn.not_gt ((hsign x hx).1.1 e)
  have hn : ∀ x, h x = 0 → ∀ s ∈ Icc (0 : ℝ) 1, ν x + s * (μ x - ν x) = 0 → ν x = 0 := by
    intro x hx s hs he
    rcases lt_trichotomy (ν x) 0 with hlt | h0 | hgt
    · rcases hs.2.eq_or_lt with rfl | h1
      · linarith [(hsign x hx).1.2 hlt]
      · linarith [mul_neg_of_pos_of_neg (sub_pos.2 h1) hlt,
          mul_nonpos_of_nonneg_of_nonpos hs.1 ((hsign x hx).1.2 hlt).le]
    · exact h0
    · rcases hs.2.eq_or_lt with rfl | h1
      · linarith [hpos x hx hgt]
      · linarith [mul_pos (sub_pos.2 h1) hgt, mul_nonneg hs.1 (hpos x hx hgt).le]
  refine IsBuilt.isCarried_family (H := fun _ => h)
    (N := fun t x => ν x + t * (μ x - ν x)) (v := v) (w := w) (hh.contMDiff.comp contMDiff_snd)
    ((hν.comp contMDiff_snd).add
      (contMDiff_fst.mul ((hμ.sub hν).comp contMDiff_snd)))
    (fun _ _ => hh) (fun _ _ => hT.1.level_neg_iff ()) ?_ ?_ (by simpa using hT)
    (by simpa using hT') o
  · intro s hs x hx he
    have h0 := hn x hx s hs he
    exact linearIndependent_convex hh (hT.1.flow ()).isFlow hν hμ hpos hx h0
      ((hsign x hx).2.2 h0) (hT.1.indep () x hx h0)
      (hT'.1.indep () x hx ((hsign x hx).2.2 h0)) hs
  · intro s hs y q hy hq ht
    have h1 : ν y < 0 := hT.1.side_neg (A := ⟨h, ν, v⟩) hy hq ht
    have h2 := (hsign y hy).1.2 h1
    rcases hs.2.eq_or_lt with rfl | h3
    · linarith
    · linarith [mul_neg_of_pos_of_neg (sub_pos.2 h3) h1,
        mul_nonpos_of_nonneg_of_nonpos hs.1 h2.le]

/-- The side of the corner is, along the orbits, the side cut out of the level of `h` by `ν`. -/
def Corner.HasOrbitSide (A : Corner M) (φ : ℝ → M → M) (h ν : M → ℝ) : Prop :=
  ∀ x, A.level x = 0 → (A.side x < 0 ↔ ν (crossPoint φ h x) < 0) ∧
    (A.side x = 0 ↔ ν (crossPoint φ h x) = 0)

omit [T2Space M] [CompactSpace M] in
/-- The side of a corner is the one it cuts out of its own level. -/
theorem Corner.IsOf.hasOrbitSide (hA : A.IsOf X φ) : A.HasOrbitSide φ A.level A.side := by
  intro x hx
  rw [(crossPoint_eq_of_flow_eq (hA.cut_level.isFlowCut ()) (hA.flow ()).isFlow
    ((hA.flow ()).isFlow.map_zero x) hx).2]
  exact ⟨Iff.rfl, Iff.rfl⟩

omit [T2Space M] [CompactSpace M] in
/-- Levels with the same zeros below cross the same orbits. -/
theorem mem_crossed_of_neg_iff (hflow : IsConvergentFlow X φ) {a : M → ℝ} (ha : IsFlowCut X a)
    (hh : IsFlowCut X h) (hiff : ∀ x, X x = 0 → (a x < 0 ↔ h x < 0)) {x : M} (hx : a x = 0) :
    x ∈ IsFlowCut.crossed φ h := by
  obtain ⟨p, hp, htp⟩ := hflow.exists_tendsto_atBot x
  obtain ⟨q, hq, htq⟩ := hflow.exists_tendsto_atTop x
  obtain ⟨hap, haq⟩ := (ha.mem_crossed_iff hflow.isFlow hp hq htp htq).1
    ⟨0, by rwa [hflow.isFlow.map_zero]⟩
  exact (hh.mem_crossed_iff hflow.isFlow hp hq htp htq).2 ⟨(hiff p hp).1 hap,
    (hh.ne_zero_of_field_eq_zero hq).lt_or_gt.resolve_left fun e =>
      haq.not_gt ((hiff q hq).2 e)⟩

/-- Near the compact levels of a family a function is constant along the orbits and cuts out the
side of a corner. -/
theorem Corner.IsOf.exists_orbit_side (hA : A.IsOf X φ) {C : Set M} (hC : IsCompact C)
    (hCc : C ⊆ IsFlowCut.crossed φ A.level) :
    ∃ u : M → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ x ∈ C, u x = A.side (crossPoint φ A.level x)) ∧
      (∀ a : M → ℝ, IsFlowCut X a → ∀ x ∈ C, a x = 0 → u x = 0 → LinearIndependent ℝ
        ![differential (𝓡 4) 𝓘(ℝ, ℝ) a x, differential (𝓡 4) 𝓘(ℝ, ℝ) u x]) ∧
      ∀ x ∈ C, ∀ q, IsLinearZero X q 2 → Tendsto (fun t => φ t x) atTop (𝓝 q) → u x < 0 := by
  have hh : IsFlowCut X A.level := hA.cut_level.isFlowCut ()
  have hφ := (hA.flow ()).isFlow
  obtain ⟨u, hu, hue⟩ := exists_invariant_extension hh hφ hC hCc (hA.rated_side.contMDiff ())
  refine ⟨u, hu, fun x hx => (hue x hx).self_of_nhds, fun a ha x hx hax hux => ?_,
    fun x hx q hq ht => ?_⟩
  · exact linearIndependent_of_invariant hh ha hφ (hA.rated_side.contMDiff ()) hu (hCc hx) hax
      (hue x hx) (hA.indep () _ (apply_crossPoint (hCc hx))
        ((hue x hx).self_of_nhds.symm.trans hux))
  · rw [(hue x hx).self_of_nhds]
    refine hA.side_neg (apply_crossPoint (hCc hx)) hq ?_
    have := ht.comp (tendsto_atTop_add_const_right atTop
      (-IsFlowCut.crossTime φ A.level x) tendsto_id)
    refine this.congr fun t => ?_
    show φ (t + -IsFlowCut.crossTime φ A.level x) x = φ t (crossPoint φ A.level x)
    rw [hφ.map_add]
    rfl

/-- **Built pieces of one side seen in two levels are carried.** -/
theorem IsBuilt.isCarried_of_hasOrbitSide (hT : IsBuilt X φ A T) (hT' : IsBuilt X φ B T')
    (hside : B.HasOrbitSide φ A.level A.side) (o : Manifold.Orientation (𝓡 4) M) :
    IsCarried o T T' := by
  have hA := hT.1
  have hf := hA.flow ()
  have hh : IsFlowCut X A.level := hA.cut_level.isFlowCut ()
  have hgen : Relation.EqvGen (IsCutPath X ∅) A.level B.level :=
    eqvGen_isCutPath hf hh (hT'.1.cut_level.isFlowCut ()) (fun x hx => by
      obtain ⟨i, hi⟩ := hf.isLinearZero x hx
      exact (hT'.1.level_neg_iff () x i hi).trans (hA.level_neg_iff () x i hi).symm)
      isCompact_empty (by simp) (by simp)
  let Good : (M → ℝ) → Prop := fun a =>
    IsFlowCut X a ∧ ∀ q i, IsLinearZero X q i → (a q < 0 ↔ i ≤ 1)
  have hsame : ∀ {a}, Good a → ∀ x, X x = 0 → (a x < 0 ↔ A.level x < 0) := fun ha x hx => by
    obtain ⟨i, hi⟩ := hf.isLinearZero x hx
    exact (ha.2 x i hi).trans (hA.level_neg_iff () x i hi).symm
  suffices key : ∀ a b, Relation.EqvGen (IsCutPath X ∅) a b → (Good a ↔ Good b) ∧
      (Good a → ∀ (E F : Corner M) (T T' : Fin 3 → Set M), E.level = a → F.level = b →
        E.HasOrbitSide φ A.level A.side → F.HasOrbitSide φ A.level A.side →
        IsBuilt X φ E T → IsBuilt X φ F T' → IsCarried o T T') from
    (key _ _ hgen).2 ⟨hh, hA.level_neg_iff ()⟩ A B T T' rfl rfl hA.hasOrbitSide hside hT hT'
  clear hT hT' hside hgen
  intro a b hgen
  induction hgen with
  | rel a b hab =>
    obtain ⟨H, hH, hHcut, hHz, -, rfl, rfl⟩ := hab
    have hz : ∀ (p : Icc (0 : ℝ) 1) q i, IsLinearZero X q i → (H p q < 0 ↔ H 0 q < 0) :=
      fun p q i hq => hHz p q hq.field_eq_zero
    have hend : ∀ p : Icc (0 : ℝ) 1, Good (H 0) → Good (H p) := fun p h0 =>
      ⟨hHcut.isFlowCut p, fun q i hq => (hz p q i hq).trans (h0.2 q i hq)⟩
    refine ⟨⟨hend ⟨1, by simp⟩, fun h1 => ⟨hHcut.isFlowCut ⟨0, by simp⟩, fun q i hq =>
      (hz ⟨1, by simp⟩ q i hq).symm.trans (h1.2 q i hq)⟩⟩, fun h0 => ?_⟩
    rintro ⟨-, ν₀, v₀⟩ ⟨-, ν₁, v₁⟩ T T' rfl rfl hE hF hT hT'
    have hC : IsCompact (Prod.snd '' {q : Icc (0 : ℝ) 1 × M | H q.1 q.2 = 0}) :=
      ((isClosed_eq hHcut.continuous continuous_const).isCompact).image continuous_snd
    obtain ⟨u, hu, hue, hindep, huK⟩ := hA.exists_orbit_side hC (by
      rintro x ⟨⟨p, x⟩, hx, rfl⟩
      exact mem_crossed_of_neg_iff hf (hHcut.isFlowCut p) hh (hsame (hend p h0)) hx)
    have hmem : ∀ {t x}, t ∈ Icc (0 : ℝ) 1 → H t x = 0 →
        x ∈ Prod.snd '' {q : Icc (0 : ℝ) 1 × M | H q.1 q.2 = 0} :=
      fun {t x} ht hx => ⟨(⟨t, ht⟩, x), hx, rfl⟩
    have hb : ∀ t ∈ Icc (0 : ℝ) 1, ∃ v T, IsBuilt X φ ⟨H t, u, v⟩ T := fun t ht =>
      exists_isBuilt_of_side hA (hHcut.isFlowCut ⟨t, ht⟩) hu (hend ⟨t, ht⟩ h0).2
        (fun x hx => hindep _ (hHcut.isFlowCut ⟨t, ht⟩) x (hmem ht hx) hx)
        fun y q hy => huK y (hmem ht hy) q
    obtain ⟨v, S, hS⟩ := hb 0 (by simp)
    obtain ⟨v', S', hS'⟩ := hb 1 (by simp)
    refine (IsBuilt.isCarried_of_sign_eq hT hS (fun x hx => ?_) o).trans
      ((IsBuilt.isCarried_family (H := H) (N := fun _ => u) hH (hu.comp contMDiff_snd)
        (fun t ht => hHcut.isFlowCut ⟨t, ht⟩) (fun t ht => (hend ⟨t, ht⟩ h0).2)
        (fun t ht x hx => hindep _ (hHcut.isFlowCut ⟨t, ht⟩) x (hmem ht hx) hx)
        (fun t ht y q hy => huK y (hmem ht hy) q) hS hS' o).trans
          (IsBuilt.isCarried_of_sign_eq hS' hT' (fun x hx => ?_) o))
    · rw [hue x (hmem (by simp) hx)]
      exact ⟨(hE x hx).1.symm, (hE x hx).2.symm⟩
    · rw [hue x (hmem (by simp) hx)]
      exact hF x hx
  | refl a =>
    refine ⟨Iff.rfl, fun _ => ?_⟩
    rintro ⟨a', ν₀, v₀⟩ ⟨a'', ν₁, v₁⟩ T T' (rfl : a' = a) (rfl : a'' = a') hE hF hT hT'
    exact IsBuilt.isCarried_of_sign_eq hT hT'
      (fun x hx => ⟨(hF x hx).1.trans (hE x hx).1.symm, (hF x hx).2.trans (hE x hx).2.symm⟩) o
  | symm a b _ ih =>
    exact ⟨ih.1.symm, fun hb E F T T' hEa hFb hE hF hT hT' =>
      (ih.2 (ih.1.2 hb) F E T' T hFb hEa hF hE hT' hT).symm⟩
  | trans a b c _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun ha E F T T' hEa hFc hE hF hT hT' => ?_⟩
    have hb := ih.1.1 ha
    have hCc : {x | b x = 0} ⊆ IsFlowCut.crossed φ A.level := fun x hx =>
      mem_crossed_of_neg_iff hf hb.1 hh (hsame hb) hx
    obtain ⟨u, hu, hue, hindep, huK⟩ := hA.exists_orbit_side
      (isClosed_eq hb.1.contMDiff.continuous continuous_const).isCompact hCc
    obtain ⟨v, S, hS⟩ := exists_isBuilt_of_side hA hb.1 hu hb.2
      (fun x hx => hindep b hb.1 x hx hx) fun y q hy => huK y hy q
    have hG : (Corner.mk b u v).HasOrbitSide φ A.level A.side := fun x hx => by
      show (u x < 0 ↔ _) ∧ (u x = 0 ↔ _)
      rw [hue x hx]
      exact ⟨Iff.rfl, Iff.rfl⟩
    exact (ih.2 ha E ⟨b, u, v⟩ T S hEa rfl hE hG hT hS).trans
      (ih'.2 hb ⟨b, u, v⟩ F S T' rfl hFc hG hF hS hT')

end HandleCalculus.Trisect

end
