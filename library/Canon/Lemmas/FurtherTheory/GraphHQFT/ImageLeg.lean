/-
Images of the tracks of the arcs on a coupon under isomorphisms of G-graphs.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ImageTrack

/-!
# Images of the tracks of the arcs on a coupon

A track of a coupon gives tracks of the arcs on its bases.  An isomorphism of `G`-graphs is
compatible with this.

## Main results

* `FurtherTheory.GraphHQFT.GGraph.Iso.mapsTrack_leg`: the arcs on a coupon along the image of a
  track have the images of their tracks.
-/

open Set Filter Topology CategoryTheory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q : GGraph X x}

namespace GGraph.Iso

variable (f : P.Iso Q)

/-- A curve on the image of a stratum comes from a curve on the stratum. -/
theorem exists_curve (e : P.graph.Stratum) (κ : C(I, ℝ × ℝ))
    (hκ : ∀ s, κ s ∈ Q.graph.face (e.map f.arc f.coupon)) :
    ∃ κ₀ : C(I, ℝ × ℝ), ∀ s, κ₀ s ∈ P.graph.face e ∧
      f.toDiffeomorph (P.graph.rise e (κ₀ s) 0) = Q.graph.rise (e.map f.arc f.coupon) (κ s) 0 := by
  have h : ∀ s, ∃ p ∈ P.graph.face e,
      f.toDiffeomorph (P.graph.rise e p 0) = Q.graph.rise (e.map f.arc f.coupon) (κ s) 0 := by
    intro s
    have h : Q.graph.rise (e.map f.arc f.coupon) (κ s) 0 ∈
        f.toDiffeomorph '' ((P.graph.rise e · 0) '' P.graph.face e) := by
      rw [f.image_face]
      exact ⟨_, hκ s, rfl⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, h⟩ := h
    exact ⟨p, hp, h⟩
  choose κ₀ hκ₀ H using h
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hc : CompactSpace box := isCompact_iff_compactSpace.1 RibbonGraph.isCompact_box
  have hj : IsClosedEmbedding fun p : box => f.toDiffeomorph (P.graph.thick e p) :=
    f.toDiffeomorph.toHomeomorph.isClosedEmbedding.comp
      ((continuousOn_iff_continuous_domRestrict.1 (P.graph.continuousOn_thick e)).isClosedEmbedding
        (injOn_iff_injective.1 (P.graph.injOn_thick e)))
  have hl : Continuous fun s =>
      (⟨((κ₀ s).1, (κ₀ s).2, 0), P.graph.face_subset e (hκ₀ s) h0⟩ : box) := by
    refine hj.isEmbedding.continuous_iff.2 (Continuous.congr ?_ fun s => (H s).symm)
    exact (Q.graph.continuousOn_thick (e.map f.arc f.coupon)).comp_continuous
      (f := fun s => ((κ s).1, (κ s).2, (0 : ℝ))) (by fun_prop)
      fun s => Q.graph.face_subset _ (hκ s) h0
  have hl' := continuous_subtype_val.comp hl
  exact ⟨⟨κ₀, hl'.fst.prodMk hl'.snd.fst⟩, fun s => ⟨hκ₀ s, H s⟩⟩

/-- What holds for the points closely above each place of a compact part of a curve on a stratum
holds up to a common height. -/
theorem exists_height (e : P.graph.Stratum) {κ : C(I, ℝ × ℝ)} (hκ : ∀ s, κ s ∈ P.graph.face e)
    {K : Set I} (hK : IsCompact K) {A : Set Q.space.W}
    (H : ∀ s ∈ K, ∀ᶠ p in 𝓝 (((κ s).1, (κ s).2, 0) : ℝ × ℝ × ℝ), (p.1, p.2.1) ∈ P.graph.face e →
      0 < p.2.2 → f.toDiffeomorph (P.graph.thick e p) ∈ A) :
    ∃ ε > 0, ∀ z ∈ Ioc 0 ε, ∀ s ∈ K, f.toDiffeomorph (P.graph.rise e (κ s) z) ∈ A := by
  have h : ∀ᶠ z in 𝓝 (0 : ℝ), ∀ s ∈ K, 0 < z → f.toDiffeomorph (P.graph.rise e (κ s) z) ∈ A := by
    refine hK.eventually_forall_of_forall_eventually fun s hs => ?_
    have hc : Tendsto (fun q : ℝ × I => ((κ q.2).1, (κ q.2).2, q.1)) (𝓝 (0, s))
        (𝓝 ((κ s).1, (κ s).2, 0)) :=
      (by fun_prop : Continuous fun q : ℝ × I => ((κ q.2).1, (κ q.2).2, q.1)).tendsto _
    exact (hc.eventually (H s hs)).mono fun q hq hz => hq (hκ _) hz
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨δ / 2, half_pos hδ, fun z hz s hs => H ?_ s hs hz.1⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hz.1]
  exact hz.2.trans_lt (half_lt_self hδ)

/-- An isomorphism carries the ends of an arc to those of its image. -/
theorem map_end (r : Fin P.graph.arcs) (b : Bool) :
    f.toDiffeomorph (P.graph.rise (.inl r) (1 / 2, level b) 0) =
      Q.graph.rise (.inl (f.arc r)) (1 / 2, level b) 0 := by
  have hp : ((1 / 2, level b) : ℝ × ℝ) ∈ P.graph.face (.inl r) := ⟨rfl, RibbonGraph.level_mem b⟩
  obtain ⟨q, hq, h⟩ : f.toDiffeomorph (P.graph.rise (.inl r) (1 / 2, level b) 0) ∈
      (Q.graph.rise (.inl (f.arc r)) · 0) '' Q.graph.face (.inl (f.arc r)) := by
    have := f.image_face (.inl r)
    rw [Sum.map_inl] at this
    rw [← this]
    exact ⟨_, ⟨_, hp, rfl⟩, rfl⟩
  obtain rfl : q = (1 / 2, level b) :=
    Prod.ext hq.1 (((f.framing_eq (.inl r) _ hp q hq h.symm).1 b).1 rfl)
  exact h.symm

end GGraph.Iso

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

theorem box_subset_long (b : Bool) {ε : ℝ} (hε : 0 ≤ ε) : box ⊆ long b ε := by
  rintro p ⟨h₁, h₂, h₃⟩
  refine ⟨h₁, ⟨?_, ?_⟩, h₃⟩ <;> cases b <;> simp only [level, Bool.false_eq_true, if_false, if_true]
    <;> linarith [h₂.1, h₂.2]

theorem setOf_mem_nhds (b : Bool) {ε : ℝ} (hε : 0 < ε) :
    {p ∈ long b ε | |p.2.1 - level b| ≤ ε} ∈ 𝓝 ((1 / 2, level b, 0) : ℝ × ℝ × ℝ) := by
  refine inter_mem (long_mem_nhds b hε) ?_
  have hc : Continuous fun p : ℝ × ℝ × ℝ => |p.2.1 - level b| := by fun_prop
  exact hc.continuousAt.eventually_le_const (by simpa using hε)

theorem joint_half (n i : ℕ) (e top : Bool) (z : ℝ) :
    joint n i e top (1 / 2) 0 z = (portPlace n i (1 / 2), level top, z) := by
  unfold joint
  split_ifs <;> norm_num

theorem level_injective : Function.Injective level := by
  rintro (_ | _) (_ | _) h <;> simp_all [level]

theorem isLocalDiffeomorphAt_end {c : Fin Γ.coupons} {top b : Bool} {r : Fin Γ.arcs}
    (h : (r, b) ∈ Γ.legs c top) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (Γ.arc r) (1 / 2, level b, 0) :=
  isLocalDiffeomorphAt (Γ.isThick_arc r) ⟨by norm_num, level_mem b, by norm_num⟩ fun e he hl =>
    he c top (level_injective hl ▸ h)

/-- The places above an arc closely beyond its end `b`. -/
def beyond (b : Bool) (ε : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc 0 1 ×ˢ Icc (level b - (1 - level b) * ε) (level b + level b * ε) ×ˢ Ioc 0 1

theorem convex_beyond (b : Bool) (ε : ℝ) : Convex ℝ (beyond b ε) :=
  (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Ioc _ _))

theorem mem_of_mem_beyond {b : Bool} {ε : ℝ} (hε : 0 < ε) {p : ℝ × ℝ × ℝ} (hp : p ∈ beyond b ε) :
    p ∈ long b ε ∧ 0 < p.2.2 ∧ |p.2.1 - level b| ≤ ε ∧
      0 ≤ (level b - 1 / 2) * (p.2.1 - level b) := by
  obtain ⟨h₁, ⟨h₂, h₃⟩, h₄, h₅⟩ := hp
  cases b <;> simp only [level, Bool.false_eq_true, if_false, if_true] at h₂ h₃ ⊢
  · exact ⟨⟨h₁, ⟨by simp [level]; linarith, by simp [level]; linarith⟩, by linarith, h₅⟩, h₄,
      abs_le.2 ⟨by linarith, by linarith⟩, by nlinarith⟩
  · exact ⟨⟨h₁, ⟨by simp [level]; linarith, by simp [level]; linarith⟩, by linarith, h₅⟩, h₄,
      abs_le.2 ⟨by linarith, by linarith⟩, by nlinarith⟩

/-- What is closely above an arc near its end `b` and not beyond it is above inner points. -/
theorem mem_beyond_or {b : Bool} {ε : ℝ} (hε' : ε ≤ 1 / 3) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ long b ε) (h0 : 0 < p.2.2) (h : |p.2.1 - level b| ≤ ε) :
    p ∈ beyond b ε ∨ p ∈ box ∧ p.2.1 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h₁, ⟨h₂, h₃⟩, h₄, h₅⟩ := hp
  obtain ⟨h₆, h₇⟩ := abs_le.1 h
  cases b <;> simp only [level, Bool.false_eq_true, if_false, if_true] at h₂ h₃ h₆ h₇
  · rcases le_or_gt p.2.1 0 with h | h
    · exact .inl ⟨h₁, ⟨by simp [level]; linarith, by simp [level]; linarith⟩, h0, h₅⟩
    · exact .inr ⟨⟨h₁, ⟨h.le, by linarith⟩, h₄, h₅⟩, h, by linarith⟩
  · rcases le_or_gt 1 p.2.1 with h | h
    · exact .inl ⟨h₁, ⟨by simp [level]; linarith, by simp [level]; linarith⟩, h0, h₅⟩
    · exact .inr ⟨⟨h₁, ⟨by linarith, h.le⟩, h₄, h₅⟩, by linarith, h⟩

/-- The points above an arc, closely before and beyond its end `b`. -/
def collar (r : Fin Γ.arcs) (b : Bool) (ε : ℝ) : Set W.W :=
  Γ.arc r '' {p ∈ long b ε | 0 < p.2.2 ∧ |p.2.1 - level b| ≤ ε}

end RibbonGraph

namespace GGraph.Iso

variable (f : P.Iso Q)

theorem mem_legs {c : Fin P.graph.coupons} {top b : Bool} {r : Fin P.graph.arcs}
    (h : (r, b) ∈ P.graph.legs c top) : (f.arc r, b) ∈ Q.graph.legs (f.coupon c) top := by
  rw [f.legs_eq]
  exact List.mem_map_of_mem h

/-- Near an attached end what is above an arc is carried to what is above its image. -/
theorem eventually_mem_collar_arc {c : Fin P.graph.coupons} {top b : Bool} {r : Fin P.graph.arcs}
    (h : (r, b) ∈ P.graph.legs c top) {ε : ℝ} (hε : 0 < ε)
    (hi : InjOn (Q.graph.arc (f.arc r)) (RibbonGraph.long b ε)) :
    ∀ᶠ p in 𝓝 ((1 / 2, level b, 0) : ℝ × ℝ × ℝ), (p.1, p.2.1) ∈ P.graph.face (.inl r) →
      0 < p.2.2 → f.toDiffeomorph (P.graph.arc r p) ∈ Q.graph.collar (f.arc r) b ε := by
  have hp : ((1 / 2, level b) : ℝ × ℝ) ∈ P.graph.face (.inl r) := ⟨rfl, RibbonGraph.level_mem b⟩
  have hq : ((1 / 2, level b) : ℝ × ℝ) ∈ Q.graph.face (.inl (f.arc r)) :=
    ⟨rfl, RibbonGraph.level_mem b⟩
  refine (eventually_exists_above (T := P.graph.arc r) (T' := Q.graph.arc (f.arc r))
    (s := {p | (p.1, p.2.1) ∈ P.graph.face (.inl r) ∧ p.2.2 = 0}) rfl rfl
    (P.graph.isLocalDiffeomorphAt_end h) (Q.graph.isLocalDiffeomorphAt_end (f.mem_legs h))
    (f.toDiffeomorph.isLocalDiffeomorph _) (f.map_end r b)
    (f.framing_eq (.inl r) _ hp _ hq (f.map_end r b)).2
    (RibbonGraph.setOf_mem_nhds b hε) ?_ (RibbonGraph.setOf_mem_nhds b hε)).mono ?_
  · rintro p ⟨hp, hp0⟩ p' hp' hpp
    obtain ⟨q, hq, hqp⟩ : f.toDiffeomorph (P.graph.arc r p) ∈
        (Q.graph.rise (.inl (f.arc r)) · 0) '' Q.graph.face (.inl (f.arc r)) := by
      have := f.image_face (.inl r)
      rw [Sum.map_inl] at this
      rw [← this]
      exact ⟨_, ⟨_, hp, rfl⟩,
        congrArg (fun z => f.toDiffeomorph (P.graph.arc r (p.1, p.2.1, z))) hp0.symm⟩
    exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hi (RibbonGraph.box_subset_long b hε.le
      (Q.graph.face_subset _ hq (by norm_num))) hp'.1 (hqp.trans hpp))).symm
  · intro p hp hps hp0
    obtain ⟨p', hp', h0', h⟩ := hp ⟨hps, rfl⟩ hp0
    exact ⟨p', ⟨hp'.1, h0', hp'.2⟩, h.symm⟩

/-- Near an attached end what is above the coupon is carried to what is above the image of the
arc or closely beyond. -/
theorem eventually_mem_collar_coupon {c : Fin P.graph.coupons} {top b : Bool}
    {r : Fin P.graph.arcs} (i : Fin (P.graph.legs c top).length)
    (h : (P.graph.legs c top).get i = (r, b)) {n j : ℕ} (hj : j < n) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 3) (hl : ∀ p ∈ RibbonGraph.long b ε, |p.2.1 - level b| ≤ ε →
      Q.graph.arc (f.arc r) p =
        Q.graph.coupon (f.coupon c) (joint n j b top p.1 (p.2.1 - level b) p.2.2)) :
    ∀ᶠ p in 𝓝 ((portPlace (P.graph.legs c top).length i (1 / 2), level top, 0) : ℝ × ℝ × ℝ),
      (p.1, p.2.1) ∈ P.graph.face (.inr c) → 0 < p.2.2 →
        f.toDiffeomorph (P.graph.coupon c p) ∈ Q.graph.collar (f.arc r) b ε := by
  have hm : (r, b) ∈ P.graph.legs c top := h ▸ List.get_mem _ i
  have hp : ((1 / 2, level b) : ℝ × ℝ) ∈ P.graph.face (.inl r) := ⟨rfl, RibbonGraph.level_mem b⟩
  have hq : ((1 / 2, level b) : ℝ × ℝ) ∈ Q.graph.face (.inl (f.arc r)) :=
    ⟨rfl, RibbonGraph.level_mem b⟩
  have hz : ∀ z ∈ Icc (-1 : ℝ) 1, P.graph.rise (.inl r) (1 / 2, level b) z =
      P.graph.coupon c (portPlace (P.graph.legs c top).length i (1 / 2), level top, z) := by
    intro z hz
    have := P.graph.arc_level c top i (s := 1 / 2) (by norm_num) hz
    rw [h, RibbonGraph.joint_half] at this
    exact this
  refine (eventually_exists_above (T := P.graph.coupon c) (T' := Q.graph.arc (f.arc r))
    (a := (portPlace (P.graph.legs c top).length i (1 / 2), level top, 0))
    (q := (1 / 2, level b, 0))
    (s := {p | (p.1, p.2.1) ∈ P.graph.face (.inr c) ∧ p.2.2 = 0}) rfl rfl
    (RibbonGraph.isLocalDiffeomorphAt (P.graph.isThick_coupon c)
      ⟨RibbonGraph.portPlace_mem i (by norm_num), RibbonGraph.level_mem top, by norm_num⟩ (by simp))
    (Q.graph.isLocalDiffeomorphAt_end (f.mem_legs hm))
    (f.toDiffeomorph.isLocalDiffeomorph _) ?_ ?_
    (RibbonGraph.setOf_mem_nhds b hε) ?_ (RibbonGraph.setOf_mem_nhds b hε)).mono ?_
  · rw [← hz 0 (by norm_num)]
    exact f.map_end r b
  · refine sameRay_congr ?_ rfl (f.framing_eq (.inl r) _ hp _ hq (f.map_end r b)).2
    have hz' : (fun z => f.toDiffeomorph (P.graph.rise (.inl r) (1 / 2, level b) z)) =ᶠ[𝓝 0]
        fun z => f.toDiffeomorph
          (P.graph.coupon c (portPlace (P.graph.legs c top).length i (1 / 2), level top, z)) :=
      eventually_of_mem (Icc_mem_nhds (by norm_num) (by norm_num)) fun z h =>
        congrArg f.toDiffeomorph (hz z h)
    exact congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => D 1) hz'.mfderiv_eq
  · rintro p ⟨hp, hp0⟩ p' hp' hpp
    obtain ⟨q, hq, hqp⟩ : f.toDiffeomorph (P.graph.coupon c p) ∈
        (Q.graph.rise (.inr (f.coupon c)) · 0) '' Q.graph.face (.inr (f.coupon c)) := by
      have := f.image_face (.inr c)
      rw [Sum.map_inr] at this
      rw [← this]
      exact ⟨_, ⟨_, hp, rfl⟩,
        congrArg (fun z => f.toDiffeomorph (P.graph.coupon c (p.1, p.2.1, z))) hp0.symm⟩
    have hqb := Q.graph.face_subset _ hq (z := 0) (by norm_num)
    rcases RibbonGraph.mem_box_or b hε hp'.1 with hb | ⟨h₁, h₂⟩
    · exact Q.graph.height_eq hb hqb (hpp.symm.trans hqp.symm)
    · have := Q.graph.injOn_thick (.inr (f.coupon c)) (RibbonGraph.joint_mem_box ⟨j, hj⟩ hp'.1.1
        (h₁.trans hε') h₂ hp'.1.2.2) hqb ((hl p' hp'.1 h₁).symm.trans (hpp.symm.trans hqp.symm))
      have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) this
      unfold joint at this
      split_ifs at this <;> exact this
  · intro p hp hps hp0
    obtain ⟨p', hp', h0', h⟩ := hp ⟨hps, rfl⟩ hp0
    exact ⟨p', ⟨hp'.1, h0', hp'.2⟩, h.symm⟩

end GGraph.Iso

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

theorem convex_face (e : Γ.Stratum) : Convex ℝ (Γ.face e) := by
  cases e with
  | inl r => exact (convex_singleton _).prod (convex_Icc _ _)
  | inr c => exact (convex_Icc _ _).prod (convex_Icc _ _)

/-- The straight curve between two places. -/
def line (a b : ℝ × ℝ) : C(I, ℝ × ℝ) :=
  ⟨fun s => AffineMap.lineMap a b (s : ℝ), by fun_prop⟩

theorem lineMap_mem_Ioo {x s : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hs : s ∈ Ico (0 : ℝ) 1) :
    AffineMap.lineMap (1 / 2) x s ∈ Ioo (0 : ℝ) 1 := by
  rw [AffineMap.lineMap_apply_ring']
  obtain ⟨h₀, h₁⟩ := hx
  obtain ⟨h₂, h₃⟩ := hs
  constructor <;> nlinarith

theorem copyPoint_mem_above (e : Γ.Stratum) (a : unitSquare) :
    (Γ.copyPoint e a : W.W) ∈ Γ.above e :=
  ⟨_, ⟨⟨a.2.1, a.2.2, by norm_num⟩, one_pos⟩, rfl⟩

theorem line_mem_face (e : Γ.Stratum) {a b : ℝ × ℝ} (ha : a ∈ Γ.face e) (hb : b ∈ Γ.face e)
    (s : I) : line a b s ∈ Γ.face e :=
  (Γ.convex_face e).lineMap_mem ha hb s.2

/-- The path closely above a curve on a stratum. -/
theorem exists_path_of_curve (e : Γ.Stratum) {κ : C(I, ℝ × ℝ)} (hκ : ∀ s, κ s ∈ Γ.face e) {η : ℝ}
    (hη : η ∈ Ioc (0 : ℝ) 1) {u v : I} (huv : u ≤ v) {x y : ↥Γ.supportᶜ}
    (hx : (x : W.W) = Γ.rise e (κ u) η) (hy : (y : W.W) = Γ.rise e (κ v) η) :
    ∃ α : Path x y, ∀ t, ∃ s ∈ Icc u v, (α t : W.W) = Γ.rise e (κ s) η := by
  have huv' : (u : ℝ) ≤ v := huv
  have hI : ∀ t : I, AffineMap.lineMap (u : ℝ) (v : ℝ) (t : ℝ) ∈ Icc (u : ℝ) v := fun t =>
    (convex_Icc (u : ℝ) v).lineMap_mem ⟨le_rfl, huv'⟩ ⟨huv', le_rfl⟩ t.2
  let g : I → I := fun t => ⟨_, u.2.1.trans (hI t).1, (hI t).2.trans v.2.2⟩
  have hg : Continuous g := Continuous.subtype_mk (by fun_prop) _
  refine ⟨⟨⟨fun t => ⟨Γ.rise e (κ (g t)) η, Γ.rise_notMem e (hκ _) hη⟩, Continuous.subtype_mk
    ((Γ.continuousOn_thick e).comp_continuous
      (f := fun t => ((κ (g t)).1, (κ (g t)).2, η)) (by fun_prop) fun t =>
        Γ.face_subset e (hκ _) ⟨by linarith [hη.1], hη.2⟩) _⟩, ?_, ?_⟩, fun t => ⟨g t, hI t, rfl⟩⟩
  · exact Subtype.ext (by simp [g, hx])
  · exact Subtype.ext (by simp [g, hy])

end RibbonGraph

namespace GGraph.Iso

variable (f : P.Iso Q)

/-- The image of a track of a coupon, followed by the way to an attached arc, is the image of the
track followed by such a way. -/
theorem mapsTrack_trans {p : P.Point} {q : Q.Point} {c : Fin P.graph.coupons} {top b : Bool}
    {r : Fin P.graph.arcs} (i : Fin (P.graph.legs c top).length)
    (h : (P.graph.legs c top).get i = (r, b))
    (i' : Fin (Q.graph.legs (f.coupon c) top).length) (hi : (i' : ℕ) = i)
    {r' : Fin Q.graph.arcs} (h' : (Q.graph.legs (f.coupon c) top).get i' = (r', b))
    {γ : P.Track p (.inr c)} {γ' : Q.Track q (.inr (f.coupon c))} (hγ : f.MapsTrack γ γ')
    {J : ↥P.graph.supportᶜ} (hJ : (J : P.space.W) = P.graph.arc r (1 / 2, level b, 1))
    {l : Path (P.graph.copy (.inr c)) J} (hl : ∀ s, (l s : P.space.W) ∈ P.graph.above (.inr c))
    {m : Path J (P.graph.copy (.inl r))} (hm : ∀ s, (m s : P.space.W) ∈ P.graph.above (.inl r))
    {J' : ↥Q.graph.supportᶜ} (hJ' : (J' : Q.space.W) = Q.graph.arc r' (1 / 2, level b, 1))
    {l' : Path (Q.graph.copy (.inr (f.coupon c))) J'}
    (hl' : ∀ s, (l' s : Q.space.W) ∈ Q.graph.above (.inr (f.coupon c)))
    {m' : Path J' (Q.graph.copy (.inl r'))}
    (hm' : ∀ s, (m' s : Q.space.W) ∈ Q.graph.above (.inl r')) :
    f.MapsTrack (γ.trans (.mk (l.trans m))) (γ'.trans (.mk (l'.trans m'))) := by
  obtain rfl : r' = f.arc r := by
    have := RibbonGraph.get_of_eq_map (f.legs_eq c top) i'
    rw [h', show i'.cast (RibbonGraph.length_of_eq_map (f.legs_eq c top)) = i from Fin.ext hi, h]
      at this
    exact congrArg Prod.fst this
  obtain ⟨ε, hε, hcont, hinj, hlong⟩ := Q.graph.exists_long i' h'
  set a₁ : ℝ × ℝ := (portPlace (Q.graph.legs (f.coupon c) top).length i' (1 / 2), level top)
  set a₂ : ℝ × ℝ := (1 / 2, level b)
  have ha₁ : a₁ ∈ Q.graph.face (.inr (f.coupon c)) :=
    mk_mem_prod (RibbonGraph.portPlace_mem i' (by norm_num)) (RibbonGraph.level_mem top)
  have ha₂ : a₂ ∈ Q.graph.face (.inl (f.arc r)) := mk_mem_prod rfl (RibbonGraph.level_mem b)
  obtain ⟨κ₁, hκ₁⟩ := f.exists_curve (.inr c) (RibbonGraph.line (1 / 2, 1 / 2) a₁)
    (Q.graph.line_mem_face _ (Q.graph.centre_mem_face _) ha₁)
  obtain ⟨κ₂, hκ₂⟩ := f.exists_curve (.inl r) (RibbonGraph.line a₂ (1 / 2, 1 / 2))
    (Q.graph.line_mem_face _ ha₂ (Q.graph.centre_mem_face _))
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  -- the joint
  set b₁ : ℝ × ℝ := (portPlace (P.graph.legs c top).length i (1 / 2), level top)
  have hb₁ : b₁ ∈ P.graph.face (.inr c) :=
    mk_mem_prod (RibbonGraph.portPlace_mem i (by norm_num)) (RibbonGraph.level_mem top)
  have hb₂ : a₂ ∈ P.graph.face (.inl r) := mk_mem_prod rfl (RibbonGraph.level_mem b)
  have hj : ∀ z ∈ Icc (-1 : ℝ) 1, P.graph.rise (.inr c) b₁ z = P.graph.rise (.inl r) a₂ z := by
    intro z hz
    have := P.graph.arc_level c top i (s := 1 / 2) (by norm_num) hz
    rw [h, RibbonGraph.joint_half] at this
    exact this.symm
  have hj' : ∀ z ∈ Icc (-1 : ℝ) 1,
      Q.graph.rise (.inr (f.coupon c)) a₁ z = Q.graph.rise (.inl (f.arc r)) a₂ z := by
    intro z hz
    have := Q.graph.arc_level (f.coupon c) top i' (s := 1 / 2) (by norm_num) hz
    rw [h', RibbonGraph.joint_half] at this
    exact this.symm
  have hinj₀ : ∀ (e : P.graph.Stratum) {p q : ℝ × ℝ}, p ∈ P.graph.face e → q ∈ P.graph.face e →
      f.toDiffeomorph (P.graph.rise e p 0) = f.toDiffeomorph (P.graph.rise e q 0) → p = q := by
    intro e p q hp hq hpq
    have := P.graph.injOn_thick e (P.graph.face_subset e hp h0) (P.graph.face_subset e hq h0)
      (f.toDiffeomorph.injective hpq)
    exact Prod.ext (congrArg (·.1) this) (congrArg (·.2.1) this)
  have hκ₁1 : κ₁ 1 = b₁ := by
    refine hinj₀ (.inr c) (hκ₁ 1).1 hb₁ ((hκ₁ 1).2.trans ?_)
    rw [hj 0 h0, f.map_end r b]
    have : RibbonGraph.line (1 / 2, 1 / 2) a₁ 1 = a₁ := by simp [RibbonGraph.line]
    rw [this]
    exact hj' 0 h0
  have hκ₂0 : κ₂ 0 = a₂ := by
    refine hinj₀ (.inl r) (hκ₂ 0).1 hb₂ ((hκ₂ 0).2.trans ?_)
    rw [f.map_end r b]
    have : RibbonGraph.line a₂ (1 / 2, 1 / 2) 0 = a₂ := by simp [RibbonGraph.line]
    rw [this]
    rfl
  -- heights
  obtain ⟨s₁, hs₁, hV⟩ : ∃ s₁ : I, s₁ < 1 ∧ ∀ s ∈ Icc s₁ 1,
      ∀ᶠ p in 𝓝 (((κ₁ s).1, (κ₁ s).2, 0) : ℝ × ℝ × ℝ), (p.1, p.2.1) ∈ P.graph.face (.inr c) →
        0 < p.2.2 → f.toDiffeomorph (P.graph.coupon c p) ∈ Q.graph.collar (f.arc r) b ε := by
    have H := eventually_eventually_nhds.2
      (f.eventually_mem_collar_coupon i h i'.2 hε.1 hε.2 hlong)
    have hc : Tendsto (fun s => (((κ₁ s).1, (κ₁ s).2, 0) : ℝ × ℝ × ℝ)) (𝓝 1) (𝓝 (b₁.1, b₁.2, 0)) :=
      (by fun_prop : Continuous fun s => (((κ₁ s).1, (κ₁ s).2, 0) : ℝ × ℝ × ℝ)).tendsto' _ _
        (by rw [hκ₁1])
    obtain ⟨l, hl₁, hl⟩ := exists_Ioc_subset_of_mem_nhds (hc.eventually H) ⟨0, zero_lt_one⟩
    obtain ⟨s₁, h₁, h₂⟩ := exists_between hl₁
    exact ⟨s₁, h₂, fun s hs => hl ⟨h₁.trans_le hs.1, hs.2⟩⟩
  have hfar : ∀ {p : ℝ × ℝ × ℝ}, p ∈ box → p ∈ RibbonGraph.long b ε :=
    fun hp => RibbonGraph.box_subset_long b hε.1.le hp
  set A : Set Q.space.W := Q.graph.arc (f.arc r) '' {p ∈ RibbonGraph.long b ε | 0 < p.2.2}
  have hA : Q.graph.above (.inl (f.arc r)) ⊆ A := image_mono fun p hp => ⟨hfar hp.1, hp.2⟩
  have hA' : Q.graph.collar (f.arc r) b ε ⊆ A := image_mono fun p hp => ⟨hp.1, hp.2.1⟩
  obtain ⟨η₁, hη₁, H₁⟩ := f.exists_height (.inr c) (fun s => (hκ₁ s).1) (K := Icc 0 s₁)
    isCompact_Icc fun s hs => f.eventually_mem_above (.inr c) (hκ₁ s).1
      (Q.graph.line_mem_face _ (Q.graph.centre_mem_face _) ha₁ s) (by
        have := RibbonGraph.lineMap_mem_Ioo ha₁.1 ⟨s.2.1, hs.2.trans_lt hs₁⟩
        simpa [RibbonGraph.line] using this) (by
        have := RibbonGraph.lineMap_mem_Ioo ha₁.2 ⟨s.2.1, hs.2.trans_lt hs₁⟩
        simpa [RibbonGraph.line] using this) (hκ₁ s).2
  obtain ⟨η₂, hη₂, H₂⟩ := f.exists_height (.inr c) (fun s => (hκ₁ s).1) (K := Icc s₁ 1)
    isCompact_Icc hV
  have hin : ∀ s : I, 0 < s → ∀ᶠ p in 𝓝 (((κ₂ s).1, (κ₂ s).2, 0) : ℝ × ℝ × ℝ),
      (p.1, p.2.1) ∈ P.graph.face (.inl r) → 0 < p.2.2 →
        f.toDiffeomorph (P.graph.arc r p) ∈ Q.graph.above (.inl (f.arc r)) := by
    intro s hs
    refine f.eventually_mem_above (.inl r) (hκ₂ s).1
      (Q.graph.line_mem_face _ ha₂ (Q.graph.centre_mem_face _) s) ?_ ?_ (hκ₂ s).2
    · norm_num [RibbonGraph.line, a₂, AffineMap.lineMap_apply]
    · have h₁ := RibbonGraph.level_mem b
      have h₂ : (0 : ℝ) < s := hs
      simp only [RibbonGraph.line, a₂, ContinuousMap.coe_mk, AffineMap.snd_lineMap,
        AffineMap.lineMap_apply_ring']
      constructor <;> nlinarith [h₁.1, h₁.2, s.2.2]
  obtain ⟨η₃, hη₃, H₃⟩ := f.exists_height (.inl r) (fun s => (hκ₂ s).1) (K := univ) (A := A)
    isCompact_univ fun s _ => by
      rcases eq_or_lt_of_le (unitInterval.nonneg' : 0 ≤ s) with rfl | hs
      · rw [hκ₂0]
        exact (f.eventually_mem_collar_arc (h ▸ List.get_mem _ i) hε.1 hinj).mono
          fun p hp h₁ h₂ => hA' (hp h₁ h₂)
      · exact (hin s hs).mono fun p hp h₁ h₂ => hA (hp h₁ h₂)
  obtain ⟨η₄, hη₄, H₄⟩ := f.exists_height (.inl r) (fun s => (hκ₂ s).1) (K := {1})
    isCompact_singleton fun s hs => hin s (by rw [mem_singleton_iff.1 hs]; exact zero_lt_one)
  obtain ⟨η, hη, hη₁', hη₂', hη₃', hη₄'⟩ :
      ∃ η ∈ Ioc (0 : ℝ) 1, η ≤ η₁ ∧ η ≤ η₂ ∧ η ≤ η₃ ∧ η ≤ η₄ :=
    ⟨min (min (min η₁ η₂) (min η₃ η₄)) 1, ⟨by positivity, min_le_right _ _⟩, by simp, by simp,
      by simp, by simp⟩
  -- the paths
  let x₀ : ↥P.graph.supportᶜ := ⟨_, P.graph.rise_notMem (.inr c) (hκ₁ 0).1 hη⟩
  let x₁ : ↥P.graph.supportᶜ := ⟨_, P.graph.rise_notMem (.inr c) (hκ₁ s₁).1 hη⟩
  let x₂ : ↥P.graph.supportᶜ := ⟨_, P.graph.rise_notMem (.inr c) (hκ₁ 1).1 hη⟩
  let x₃ : ↥P.graph.supportᶜ := ⟨_, P.graph.rise_notMem (.inl r) (hκ₂ 1).1 hη⟩
  have hη' : η ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hη.1], hη.2⟩
  have hx₂ : (x₂ : P.space.W) = P.graph.rise (.inl r) (κ₂ 0) η := by
    change P.graph.rise (.inr c) (κ₁ 1) η = _
    rw [hκ₁1, hκ₂0, hj η hη']
  obtain ⟨α, hα⟩ := P.graph.exists_path_of_curve (.inr c) (fun s => (hκ₁ s).1) hη
    (unitInterval.nonneg' : 0 ≤ s₁) (x := x₀) (y := x₁) rfl rfl
  obtain ⟨β, hβ⟩ := P.graph.exists_path_of_curve (.inr c) (fun s => (hκ₁ s).1) hη
    (unitInterval.le_one' : s₁ ≤ 1) (x := x₁) (y := x₂) rfl rfl
  obtain ⟨ζ, hζ⟩ := P.graph.exists_path_of_curve (.inl r) (fun s => (hκ₂ s).1) hη
    (unitInterval.nonneg' : (0 : I) ≤ 1) (x := x₂) (y := x₃) hx₂ rfl
  obtain ⟨ρ, hρ⟩ := P.graph.exists_path_above (.inr c) (x := x₀)
    (P.graph.rise_mem_above _ (hκ₁ 0).1 hη) (P.graph.copy_mem_above _)
  obtain ⟨ρ₂, hρ₂⟩ := P.graph.exists_path_above (.inl r) (x := x₃)
    (P.graph.rise_mem_above _ (hκ₂ 1).1 hη) (P.graph.copy_mem_above _)
  obtain ⟨v, hv⟩ : ∃ v : Path x₂ J, ∀ s, (v s : P.space.W) ∈ P.graph.above (.inr c) ∧
      (v s : P.space.W) ∈ P.graph.above (.inl r) := by
    have hK : ({b₁.1} : Set ℝ) ×ˢ ({b₁.2} : Set ℝ) ×ˢ Ioc (0 : ℝ) 1 ⊆ {p ∈ box | 0 < p.2.2} := by
      rintro p ⟨h₁, h₂, h₃⟩
      exact ⟨⟨h₁ ▸ hb₁.1, h₂ ▸ hb₁.2, by linarith [h₃.1], h₃.2⟩, h₃.1⟩
    obtain ⟨v, hv⟩ := P.graph.exists_path_of_convex (T := P.graph.coupon c) (x := x₂) (y := J)
      (((P.graph.continuousOn_thick (.inr c)).mono fun _ hp => hp.1).mono hK)
      ((convex_singleton _).prod ((convex_singleton _).prod (convex_Ioc _ _)))
      (fun p hp => P.graph.thick_notMem (.inr c) (hK hp).1 (hK hp).2.ne')
      ⟨(b₁.1, b₁.2, η), ⟨rfl, rfl, hη⟩, by rw [← hκ₁1]; rfl⟩
      ⟨(b₁.1, b₁.2, 1), ⟨rfl, rfl, by norm_num⟩, (hj 1 (by norm_num)).trans hJ.symm⟩
    refine ⟨v, fun s => ?_⟩
    obtain ⟨⟨p₁, p₂, z⟩, ⟨rfl : p₁ = b₁.1, rfl : p₂ = b₁.2, hz⟩, hp⟩ := hv s
    rw [← hp]
    refine ⟨P.graph.rise_mem_above (.inr c) hb₁ hz, ?_⟩
    change P.graph.rise (.inr c) b₁ z ∈ _
    rw [hj z ⟨by linarith [hz.1], hz.2⟩]
    exact P.graph.rise_mem_above (.inl r) hb₂ hz
  obtain ⟨ρ', hρ'⟩ := Q.graph.exists_path_above (.inr (f.coupon c)) (x := f.mapCompl x₀)
    (H₁ η ⟨hη.1, hη₁'⟩ 0 ⟨le_rfl, unitInterval.nonneg'⟩) (Q.graph.copy_mem_above _)
  obtain ⟨ρ₂', hρ₂'⟩ := Q.graph.exists_path_above (.inl (f.arc r)) (x := f.mapCompl x₃)
    (H₄ η ⟨hη.1, hη₄'⟩ 1 rfl) (Q.graph.copy_mem_above _)
  obtain ⟨ν, hν⟩ : ∃ ν : Path (f.mapCompl x₁) J', ∀ s,
      (ν s : Q.space.W) ∈ Q.graph.above (.inr (f.coupon c)) ∧ (ν s : Q.space.W) ∈ A := by
    have hK : ∀ p ∈ RibbonGraph.beyond b ε,
        Q.graph.arc (f.arc r) p ∈ Q.graph.above (.inr (f.coupon c)) := by
      intro p hp
      obtain ⟨h₁, h₂, h₃, h₄⟩ := RibbonGraph.mem_of_mem_beyond hε.1 hp
      refine ⟨_, ⟨RibbonGraph.joint_mem_box i' h₁.1 (h₃.trans hε.2) h₄ h₁.2.2, ?_⟩,
        (hlong p h₁ h₃).symm⟩
      unfold joint
      split_ifs <;> exact h₂
    have hm₁ : (f.mapCompl x₁ : Q.space.W) ∈ Q.graph.arc (f.arc r) '' RibbonGraph.beyond b ε := by
      obtain ⟨p, ⟨hp, h0, hpb⟩, hpx⟩ := H₂ η ⟨hη.1, hη₂'⟩ s₁ ⟨le_rfl, unitInterval.le_one'⟩
      rcases RibbonGraph.mem_beyond_or hε.2 hp h0 hpb with hb | ⟨hbox, hI⟩
      · exact ⟨p, hb, hpx⟩
      · obtain ⟨q, hq, hqx⟩ := H₁ η ⟨hη.1, hη₁'⟩ s₁ ⟨unitInterval.nonneg', le_rfl⟩
        obtain ⟨e, -, -, he⟩ := Q.graph.arc_coupon _ _ p hbox q hq.1 (hpx.trans hqx.symm)
        rw [he] at hI
        cases e
        · exact absurd hI.1 (lt_irrefl _)
        · exact absurd hI.2 (lt_irrefl _)
    have hm₂ : (J' : Q.space.W) ∈ Q.graph.arc (f.arc r) '' RibbonGraph.beyond b ε :=
      ⟨(1 / 2, level b, 1), ⟨by norm_num, by cases b <;> simp [level, hε.1.le], by norm_num⟩,
        hJ'.symm⟩
    obtain ⟨ν, hν⟩ := Q.graph.exists_path_of_convex
      (hcont.mono fun p hp => (RibbonGraph.mem_of_mem_beyond hε.1 hp).1)
      (RibbonGraph.convex_beyond b ε) (fun p hp => by
        obtain ⟨q, hq, hqp⟩ := hK p hp
        rw [← hqp]
        exact Q.graph.thick_notMem _ hq.1 hq.2.ne') hm₁ hm₂
    refine ⟨ν, fun s => ?_⟩
    obtain ⟨p, hp, hps⟩ := hν s
    obtain ⟨h₁, h₂, -⟩ := RibbonGraph.mem_of_mem_beyond hε.1 hp
    exact ⟨hps ▸ hK p hp, p, ⟨h₁, h₂⟩, hps⟩
  -- the homotopies
  have hP₁ : (Path.Homotopic.Quotient.mk ρ).trans (.mk l) =
      (Path.Homotopic.Quotient.mk α).trans ((Path.Homotopic.Quotient.mk β).trans (.mk v)) := by
    simp only [← Path.Homotopic.Quotient.mk_trans]
    refine Path.Homotopic.Quotient.eq.2 (P.graph.homotopic_of_above (.inr c) _ _
      (P.graph.trans_mem_above hρ hl) (P.graph.trans_mem_above (fun t => ?_)
        (P.graph.trans_mem_above (fun t => ?_) fun t => (hv t).1)))
    · obtain ⟨s, -, hs⟩ := hα t
      exact hs ▸ P.graph.rise_mem_above _ (hκ₁ s).1 hη
    · obtain ⟨s, -, hs⟩ := hβ t
      exact hs ▸ P.graph.rise_mem_above _ (hκ₁ s).1 hη
  have hP₂ : (Path.Homotopic.Quotient.mk v).trans (.mk m) =
      (Path.Homotopic.Quotient.mk ζ).trans (.mk ρ₂) := by
    simp only [← Path.Homotopic.Quotient.mk_trans]
    refine Path.Homotopic.Quotient.eq.2 (P.graph.homotopic_of_above (.inl r) _ _
      (P.graph.trans_mem_above (fun t => (hv t).2) hm) (P.graph.trans_mem_above (fun t => ?_) hρ₂))
    obtain ⟨s, -, hs⟩ := hζ t
    exact hs ▸ P.graph.rise_mem_above _ (hκ₂ s).1 hη
  have hQ₁ : (Path.Homotopic.Quotient.mk ρ').trans (.mk l') =
      (Path.Homotopic.Quotient.mk (α.map f.mapCompl.continuous)).trans (.mk ν) := by
    simp only [← Path.Homotopic.Quotient.mk_trans]
    refine Path.Homotopic.Quotient.eq.2 (Q.graph.homotopic_of_above (.inr (f.coupon c)) _ _
      (Q.graph.trans_mem_above hρ' hl') (Q.graph.trans_mem_above (fun t => ?_) fun t => (hν t).1))
    obtain ⟨s, hs₀, hs⟩ := hα t
    change f.toDiffeomorph (α t) ∈ _
    rw [hs]
    exact H₁ η ⟨hη.1, hη₁'⟩ s hs₀
  have hQ₂ : (Path.Homotopic.Quotient.mk ν).trans (.mk m') =
      (Path.Homotopic.Quotient.mk (β.map f.mapCompl.continuous)).trans
        ((Path.Homotopic.Quotient.mk (ζ.map f.mapCompl.continuous)).trans (.mk ρ₂')) := by
    simp only [← Path.Homotopic.Quotient.mk_trans]
    refine Path.Homotopic.Quotient.eq.2 (Q.graph.homotopic_of_convex
      (RibbonGraph.isCompact_long b ε) hcont hinj (K := {p ∈ RibbonGraph.long b ε | 0 < p.2.2})
      ?_ (fun p hp => hp.1) ?_ _ _
      (Q.graph.trans_mem_above (fun t => (hν t).2) fun t => hA (hm' t))
      (Q.graph.trans_mem_above (fun t => ?_) (Q.graph.trans_mem_above (fun t => ?_)
        fun t => hA (hρ₂' t))))
    · exact (RibbonGraph.convex_long b ε).inter ((convex_Ioi (0 : ℝ)).linear_preimage
        ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))))
    · rintro p ⟨hp, h0⟩
      rcases RibbonGraph.mem_box_or b hε.1 hp with hb | ⟨h₁, h₂⟩
      · exact Q.graph.thick_notMem (.inl (f.arc r)) hb h0.ne'
      · rw [hlong p hp h₁]
        refine Q.graph.thick_notMem (.inr (f.coupon c))
          (RibbonGraph.joint_mem_box i' hp.1 (h₁.trans hε.2) h₂ hp.2.2) ?_
        unfold joint
        split_ifs <;> exact h0.ne'
    · obtain ⟨s, hs₀, hs⟩ := hβ t
      change f.toDiffeomorph (β t) ∈ _
      rw [hs]
      exact hA' (H₂ η ⟨hη.1, hη₂'⟩ s hs₀)
    · obtain ⟨s, hs₀, hs⟩ := hζ t
      change f.toDiffeomorph (ζ t) ∈ _
      rw [hs]
      exact H₃ η ⟨hη.1, hη₃'⟩ s trivial
  -- the images
  have hq : (q.1 : Q.space.W) = f.toDiffeomorph p.1 := by
    obtain ⟨_, _, δ, δ', _, _, _, _, hδ, -⟩ := hγ
    have := hδ 0
    rwa [Path.source, Path.source] at this
  obtain ⟨q, hq'⟩ := q
  obtain rfl : q = f.mapCompl p.1 := Subtype.ext hq
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  have h₀ : RibbonGraph.line (1 / 2, 1 / 2) a₁ 0 = (1 / 2, 1 / 2) := by simp [RibbonGraph.line]
  have h₁ : RibbonGraph.line a₂ (1 / 2, 1 / 2) 1 = (1 / 2, 1 / 2) := by simp [RibbonGraph.line]
  obtain rfl := f.mapsTrack_unique hγ ⟨x₀, f.mapCompl x₀, γ.trans ρ.symm,
    (γ.trans ρ.symm).map f.mapCompl.continuous, ρ, ρ', by
      simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc], rfl, fun _ => rfl, fun s => ⟨hρ s, hρ' s⟩, κ₁ 0,
    (hκ₁ 0).1, η, hη, h₀ ▸ (hκ₁ 0).2, rfl,
    fun z hz => H₁ z ⟨hz.1, hz.2.trans hη₁'⟩ 0 ⟨le_rfl, unitInterval.nonneg'⟩⟩
  refine ⟨x₃, f.mapCompl x₃, (γ.trans ρ.symm).trans (α.trans (β.trans ζ)),
    ((γ.trans ρ.symm).trans (α.trans (β.trans ζ))).map f.mapCompl.continuous, ρ₂, ρ₂', ?_, ?_,
    fun _ => rfl, fun s => ⟨hρ₂ s, hρ₂' s⟩, κ₂ 1, (hκ₂ 1).1, η, hη, h₁ ▸ (hκ₂ 1).2, rfl,
    fun z hz => H₄ z ⟨hz.1, hz.2.trans hη₄'⟩ 1 rfl⟩
  · rw [Path.Homotopic.Quotient.mk_trans l m, ← Path.Homotopic.Quotient.trans_assoc]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
    rw [← hP₂, ← Path.Homotopic.Quotient.trans_assoc (.mk β), ← Path.Homotopic.Quotient.trans_assoc
      (.mk α), ← hP₁, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.trans_assoc (.symm (.mk ρ)), Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  · rw [Path.map_trans, Path.map_trans, Path.map_trans, Path.map_trans]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
    rw [← hQ₂, ← Path.Homotopic.Quotient.trans_assoc (.mk (α.map _)), ← hQ₁,
      Path.Homotopic.Quotient.trans_assoc]

/-- **The arcs on a coupon along the image of a track** have the images of their tracks. -/
theorem mapsTrack_leg {p : P.Point} {q : Q.Point} {c : Fin P.graph.coupons}
    {γ : P.Track p (.inr c)} {γ' : Q.Track q (.inr (f.coupon c))} (hγ : f.MapsTrack γ γ')
    (top : Bool) (i : Fin (Q.graph.legs (f.coupon c) top).length) :
    f.MapsTrack (leg γ top (i.cast (RibbonGraph.length_of_eq_map (f.legs_eq c top))))
      (leg γ' top i) := by
  have hi := RibbonGraph.get_of_eq_map (f.legs_eq c top) i
  refine f.mapsTrack_trans (i.cast (RibbonGraph.length_of_eq_map (f.legs_eq c top))) rfl i rfl
    (Prod.ext rfl (Prod.ext_iff.1 hi).2) hγ
    (congrArg Subtype.val (P.graph.copyPoint_endPlace c top _))
    (fun s => P.graph.copyPoint_mem_above _ _) (fun s => P.graph.copyPoint_mem_above (.inl _) _)
    ((congrArg Subtype.val (Q.graph.copyPoint_endPlace (f.coupon c) top i)).trans (congrArg
      (fun b => Q.graph.arc _ (1 / 2, level b, 1)) (Prod.ext_iff.1 hi).2))
    (fun s => Q.graph.copyPoint_mem_above _ _) fun s => Q.graph.copyPoint_mem_above (.inl _) _

end GGraph.Iso

end FurtherTheory.GraphHQFT
