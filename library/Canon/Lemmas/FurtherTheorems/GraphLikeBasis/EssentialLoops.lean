/-
Closed curves that run through one set and back through another.
-/
import Canon.Lemmas.FurtherProofs.ClosedPositivity.WalkClasses
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Topology.SimplyConnectedCover
import Canon.Lemmas.Topology.TorusWinding
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.Subpath

/-!
# Essential loops

Two closed simply connected sets `S` and `D` meet in two ends of `S`, like a handle and the disc it
is attached to.  In a neighbourhood of the two sets a closed curve which runs once through `S` from
end to end, and back in `D`, is not null-homotopic, and all such curves are freely homotopic.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.IsCutLoop S D p q β`: the closed curve `β` runs from `p` to `q` in
  `S` and back in `D`.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_isCutLoop`: simple closed curves in `S ∪ D` are cut in two.
* `FurtherTheorems.GraphLikeBasis.exists_opens_loopHomotopic`: the curves are essential and homotopic.
-/

open Set Function Topology
open scoped unitInterval Real

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {X : Type*} [TopologicalSpace X] {S D : Set X} {p q : X} {β β' : ℝ → X}

/-- The closed curve `β` runs from `p` to `q` in the set `S` and back to `p` in the set `D`. -/
structure IsCutLoop (S D : Set X) (p q : X) (β : ℝ → X) : Prop where
  continuous : Continuous β
  periodic : Periodic β 1
  zero : β 0 = p
  exists_time : ∃ c ∈ Icc (0 : ℝ) 1, β c = q ∧ (∀ t ∈ Icc 0 c, β t ∈ S) ∧ ∀ t ∈ Icc c 1, β t ∈ D

/-- A closed curve cut in two is homotopic to the composite of its two parts. -/
theorem IsCutLoop.exists_path (h : IsCutLoop S D p q β) : ∃ (P : Path p p) (A : Path p q)
    (B : Path q p), (∀ t : I, P t = β t) ∧ P.Homotopic (A.trans B) ∧ (∀ t, A t ∈ S) ∧
      ∀ t, B t ∈ D := by
  obtain ⟨hβ, hp, rfl, c, hc, rfl, hS, hD⟩ := h
  have h1 : β 1 = β 0 := by simpa using hp 0
  let P : Path (β 0) (β 0) := ⟨⟨fun t => β t, hβ.comp continuous_subtype_val⟩, by simp, by simpa⟩
  have e0 : P 0 = β 0 := P.source
  have e1 : P 1 = β 0 := P.target
  have ec : P ⟨c, hc⟩ = β c := rfl
  refine ⟨P, (P.subpath 0 ⟨c, hc⟩).cast e0.symm rfl, (P.subpath ⟨c, hc⟩ 1).cast rfl e1.symm,
    fun _ => rfl, ?_, fun t => ?_, fun t => ?_⟩
  · have h := Path.Homotopic.pathCast
      ⟨Path.Homotopy.subpathTransSubpath P 0 ⟨c, hc⟩ 1⟩ e0.symm e1.symm
    rw [Path.subpath_zero_one] at h
    exact h.symm
  · have h := mem_range_self (f := P.subpath 0 ⟨c, hc⟩) t
    rw [Path.range_subpath_of_le _ _ _ (show (0 : I) ≤ ⟨c, hc⟩ from hc.1)] at h
    obtain ⟨s, hs, he⟩ := h
    exact he ▸ hS s hs
  · have h := mem_range_self (f := P.subpath ⟨c, hc⟩ 1) t
    rw [Path.range_subpath_of_le _ _ _ (show ⟨c, hc⟩ ≤ (1 : I) from hc.2)] at h
    obtain ⟨s, hs, he⟩ := h
    exact he ▸ hD s hs

/-- Closed curves cut alike by simply connected sets are freely homotopic. -/
theorem IsCutLoop.loopHomotopic (hS : IsSimplyConnected S) (hD : IsSimplyConnected D)
    (h : IsCutLoop S D p q β) (h' : IsCutLoop S D p q β') : Surface.LoopHomotopic β β' := by
  obtain ⟨P, A, B, hP, hAB, hA, hB⟩ := h.exists_path
  obtain ⟨P', A', B', hP', hAB', hA', hB'⟩ := h'.exists_path
  refine FurtherProofs.ClosedPositivity.loopHomotopic_of_homotopic h.periodic h'.periodic hP hP'
    (Path.refl p) ?_
  have h1 : P.Homotopic P' := (hAB.trans ((hS.homotopic_of_mem A A' hA hA').hcomp
    (hD.homotopic_of_mem B B' hB hB'))).trans hAB'.symm
  refine h1.trans (Path.Homotopic.symm ?_)
  rw [Path.refl_symm]
  exact .trans ⟨Path.Homotopy.reflTrans _⟩ ⟨Path.Homotopy.transRefl _⟩

/-- A closed curve along one of whose parts a map to the circle winds once, while it is constant
along the other, is not null-homotopic. -/
theorem IsCutLoop.not_loopHomotopic (h : IsCutLoop S D p q β) {f : X → Circle} (hf : Continuous f)
    {s : X → ℝ} (hs : ContinuousOn s S) (hfS : ∀ x ∈ S, f x = Circle.exp (2 * π * s x))
    (hfD : ∀ x ∈ D, f x = 1) (hp : s p = 0) (hq : s q = 1) (z : X) :
    ¬ Surface.LoopHomotopic β fun _ => z := by
  rintro ⟨H, hH, h0, h1, hper⟩
  obtain ⟨hβ, -, hβ0, c, hc, hβc, hS, hD⟩ := h
  obtain ⟨e, he⟩ := Circle.exp_surjective (f (H (0, 0)))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨f ∘ H, hf.comp hH⟩ : C(ℝ × ℝ, Circle)) (0, 0) e he
  have hL : ∀ x, Circle.exp (L x) = f (H x) := fun x => congrFun hL x
  -- the lift grows by one amount along all the curves
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun x : ℝ × ℝ => L (x.1, x.2 + 1)) (G := L)
    (by fun_prop) (by fun_prop) fun x => by rw [hL, hL, hper]
  obtain ⟨m', hm'⟩ := Circle.exists_int_of_exp_eq (F := fun t : ℝ => L (1, t))
    (G := fun _ => L (1, 0)) (by fun_prop) (by fun_prop) fun t => by rw [hL, hL, h1, h1]
  have e1 := hm (1, 0)
  have e2 := hm' 0
  have e3 := hm' 1
  -- its growth along the two parts
  have hc' : (0 : ℝ) ≤ c := hc.1
  have : PreconnectedSpace (Icc (0 : ℝ) c) := Subtype.preconnectedSpace isPreconnected_Icc
  have : Nonempty (Icc (0 : ℝ) c) := ⟨⟨0, le_rfl, hc'⟩⟩
  have : PreconnectedSpace (Icc c 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have : Nonempty (Icc c 1) := ⟨⟨1, hc.2, le_rfl⟩⟩
  obtain ⟨a, ha⟩ := Circle.exists_int_of_exp_eq (F := fun t : Icc (0 : ℝ) c => L (0, t))
    (G := fun t => 2 * π * s (β t)) (by fun_prop) (continuous_const.mul
      (continuousOn_iff_continuous_domRestrict.1 (hs.comp hβ.continuousOn hS))) fun t => by
    rw [hL, h0, hfS _ (hS t t.2)]
  obtain ⟨b, hb⟩ := Circle.exists_int_of_exp_eq (F := fun t : Icc c 1 => L (0, t))
    (G := fun _ => L (0, 1)) (by fun_prop) (by fun_prop) fun t => by
    rw [hL, hL, h0, h0, hfD _ (hD t t.2), hfD _ (hD 1 ⟨hc.2, le_rfl⟩)]
  have a0 := ha ⟨0, le_rfl, hc'⟩
  have a1 := ha ⟨c, hc', le_rfl⟩
  have b0 := hb ⟨c, le_rfl, hc.2⟩
  have b1 := hb ⟨1, hc.2, le_rfl⟩
  have e4 := hm (0, 0)
  simp only [hβ0, hβc, hp, hq, zero_add] at a0 a1 b0 b1 e1 e2 e3 e4
  have := Real.pi_pos
  linarith

/-- A simple closed curve in the union of two closed sets, which passes from one to the other at two
points only, is cut in two by them, up to its starting point and direction. -/
theorem exists_isCutLoop {γ : ℝ → X} (hγ : Continuous γ) (hper : Periodic γ 1)
    (hinj : ∀ t t', γ t = γ t' → ∃ n : ℤ, t' = t + n) (hS : IsClosed S) (hD : IsClosed D)
    (hSD : ∀ t, γ t ∈ S ∪ D) (hpq : ∀ t, γ t ∈ S → γ t ∈ D → γ t = p ∨ γ t = q)
    (hp : p ∈ range γ) (hq : q ∈ range γ) (hpS : p ∈ S ∩ D) (hqS : q ∈ S ∩ D) (hne : p ≠ q)
    (hnS : ∃ t, γ t ∉ S) (hnD : ∃ t, γ t ∉ D) :
    ∃ t₀ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ IsCutLoop S D p q fun t => γ (t₀ + ε * t) := by
  obtain ⟨t₀, rfl⟩ := hp
  obtain ⟨t₁, rfl⟩ := hq
  obtain ⟨c, hc, hc1, hct⟩ : ∃ c, 0 < c ∧ c < 1 ∧ γ (t₀ + c) = γ t₁ := by
    have h : γ (t₀ + Int.fract (t₁ - t₀)) = γ t₁ := by
      have h1 := hper.int_mul ⌊t₁ - t₀⌋ (t₀ + Int.fract (t₁ - t₀))
      rw [← h1]
      congr 1
      linarith [Int.fract_add_floor (t₁ - t₀)]
    refine ⟨_, (Int.fract_nonneg _).lt_of_ne fun h0 => hne ?_, Int.fract_lt_one _, h⟩
    rw [← h, ← h0, add_zero]
  have hγ' : Continuous fun t => γ (t₀ + t) := by fun_prop
  -- between the two points the curve stays in one of the sets
  have key : ∀ a b, 0 ≤ a → b ≤ 1 → c ∉ Ioo a b → (∀ t ∈ Ioo a b, γ (t₀ + t) ∈ S) ∨
      ∀ t ∈ Ioo a b, γ (t₀ + t) ∈ D := fun a b ha hb hcab => by
    have h := isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_Ioo (a := a) (b := b))
      _ _ (hS.preimage hγ') (hD.preimage hγ') (fun t _ => hSD _) (eq_empty_of_forall_notMem ?_)
    · exact h
    rintro t ⟨ht, htS, htD⟩
    rcases hpq _ htS htD with h | h
    · obtain ⟨n, hn⟩ := hinj _ _ h
      have h1 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [ht.2]
      have h2 : (n : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith [ht.1]
      have h1 := Int.cast_lt.1 h1
      have h2 := Int.cast_lt.1 h2
      omega
    · obtain ⟨n, hn⟩ := hinj _ _ (h.trans hct.symm)
      have h1 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [ht.2]
      have h2 : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.1]
      have h1 := Int.cast_lt.1 h1
      have h2 := Int.cast_lt.1 h2
      obtain rfl : n = 0 := by omega
      exact hcab (by rwa [show c = t by simpa using hn])
  have hγ1 : γ (t₀ + 1) = γ t₀ := hper _
  -- the closed parts
  have hcl : ∀ {W : Set X} {a b}, γ (t₀ + a) ∈ W → γ (t₀ + b) ∈ W →
      (∀ t ∈ Ioo a b, γ (t₀ + t) ∈ W) → ∀ t ∈ Icc a b, γ (t₀ + t) ∈ W := fun ha hb h t ht => by
    rcases ht.1.eq_or_lt with rfl | h1
    · exact ha
    rcases ht.2.eq_or_lt with rfl | h2
    · exact hb
    exact h t ⟨h1, h2⟩
  have hall : ∀ {W : Set X}, (∀ t ∈ Icc 0 c, γ (t₀ + t) ∈ W) → (∀ t ∈ Icc c 1, γ (t₀ + t) ∈ W) →
      ∀ t, γ t ∈ W := fun {W} h1 h2 t => by
    have h3 : γ (t₀ + Int.fract (t - t₀)) = γ t := by
      rw [← hper.int_mul ⌊t - t₀⌋ (t₀ + Int.fract (t - t₀))]
      congr 1
      linarith [Int.fract_add_floor (t - t₀)]
    rw [← h3]
    rcases le_total (Int.fract (t - t₀)) c with h | h
    · exact h1 _ ⟨Int.fract_nonneg _, h⟩
    · exact h2 _ ⟨h, (Int.fract_lt_one _).le⟩
  have h0S : γ (t₀ + 0) ∈ S ∩ D := by rwa [add_zero]
  have h1S : γ (t₀ + 1) ∈ S ∩ D := by rwa [hγ1]
  rw [← hct] at hqS ⊢
  rcases key 0 c le_rfl hc1.le fun h => lt_irrefl _ h.2 with h1 | h1 <;>
    rcases key c 1 hc.le le_rfl fun h => lt_irrefl _ h.1 with h2 | h2
  · obtain ⟨t, ht⟩ := hnS
    exact absurd (hall (hcl h0S.1 hqS.1 h1) (hcl hqS.1 h1S.1 h2) t) ht
  · exact ⟨t₀, 1, .inl rfl, by fun_prop, fun t => by simp [← add_assoc, hper _], by simp, c,
      ⟨hc.le, hc1.le⟩, by simp, by simpa using hcl h0S.1 hqS.1 h1,
      by simpa using hcl hqS.2 h1S.2 h2⟩
  · refine ⟨t₀, -1, .inr rfl, by fun_prop, fun t => ?_, by simp, 1 - c, ⟨by linarith, by linarith⟩,
      ?_, fun t ht => ?_, fun t ht => ?_⟩
    · have := hper (t₀ + -1 * (t + 1))
      rw [← this]
      congr 1
      ring
    · have := hper (t₀ + -1 * (1 - c))
      rw [← this]
      congr 1
      ring
    · have := hper (t₀ + -1 * t)
      rw [← this, show t₀ + -1 * t + 1 = t₀ + (1 - t) by ring]
      exact hcl hqS.1 h1S.1 h2 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · have := hper (t₀ + -1 * t)
      rw [← this, show t₀ + -1 * t + 1 = t₀ + (1 - t) by ring]
      exact hcl h0S.2 hqS.2 h1 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · obtain ⟨t, ht⟩ := hnD
    exact absurd (hall (hcl h0S.2 hqS.2 h1) (hcl hqS.2 h1S.2 h2) t) ht

/-- A coordinate on a closed set `S`, an integer where `S` meets the closed set `D`, gives a map to
the circle on a neighbourhood of both sets, which is constant on `D`. -/
theorem exists_circleMap [NormalSpace X] {s : X → ℝ} (hS : IsClosed S) (hD : IsClosed D)
    (hs : ContinuousOn s S) (hSD : ∀ x ∈ S, x ∈ D → Circle.exp (2 * π * s x) = 1) {U : Set X}
    (hU : IsOpen U) (hSU : S ⊆ U) (hDU : D ⊆ U) :
    ∃ V : TopologicalSpace.Opens X, S ⊆ V ∧ D ⊆ V ∧ (V : Set X) ⊆ U ∧ ∃ f : V → Circle,
      Continuous f ∧ (∀ x : V, ↑x ∈ S → f x = Circle.exp (2 * π * s x)) ∧
        ∀ x : V, ↑x ∈ D → f x = 1 := by
  classical
  let g : X → ℂ := fun x => if x ∈ D then 1 else Circle.exp (2 * π * s x)
  have hgS : ∀ x ∈ S, g x = Circle.exp (2 * π * s x) := fun x hx => by
    by_cases h : x ∈ D
    · simp [g, h, hSD x hx h]
    · simp [g, h]
  have hgD : ∀ x ∈ D, g x = 1 := fun x hx => by simp [g, hx]
  have hg : ContinuousOn g (S ∪ D) := by
    refine ContinuousOn.union_of_isClosed (ContinuousOn.congr ?_ hgS)
      (continuousOn_const.congr hgD) hS hD
    exact (by fun_prop : Continuous fun t => (Circle.exp (2 * π * t) : ℂ)).comp_continuousOn hs
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq (hS.union hD)
    ⟨(S ∪ D).domRestrict g, continuousOn_iff_continuous_domRestrict.1 hg⟩
  have hG : ∀ x ∈ S ∪ D, G x = g x := fun x hx => DFunLike.congr_fun hG ⟨x, hx⟩
  have hGS : ∀ x ∈ S, G x = Circle.exp (2 * π * s x) := fun x hx =>
    (hG x (.inl hx)).trans (hgS x hx)
  have hGD : ∀ x ∈ D, G x = 1 := fun x hx => (hG x (.inr hx)).trans (hgD x hx)
  let V : TopologicalSpace.Opens X := ⟨U ∩ {x | G x ≠ 0},
    hU.inter (isOpen_ne.preimage (map_continuous G))⟩
  have hV : ∀ x : V, G x ≠ 0 := fun x => x.2.2
  refine ⟨V, fun x hx => ⟨hSU hx, by simp [hGS x hx]⟩, fun x hx => ⟨hDU hx, by simp [hGD x hx]⟩,
    inter_subset_left, fun x => ⟨G x / ‖G x‖, TorusWinding.div_norm_mem (hV x)⟩, ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · exact Continuous.subtype_mk (((map_continuous G).comp continuous_subtype_val).div
      (by fun_prop) fun x => by simpa using hV x) _
  · refine Subtype.ext (?_ : G x / (‖G x‖ : ℂ) = _)
    rw [hGS x hx, Circle.norm_coe, Complex.ofReal_one, div_one]
  · exact Subtype.ext (by simp [hGD x hx])

/-- A closed curve of an open subset which is cut in two in the space is cut in the subset. -/
theorem IsCutLoop.restrict {V : TopologicalSpace.Opens X} {β : ℝ → V} (hp : p ∈ V) (hq : q ∈ V)
    (h : IsCutLoop S D p q fun t => (β t : X)) :
    IsCutLoop (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' D) (⟨p, hp⟩ : V) ⟨q, hq⟩ β := by
  obtain ⟨hβ, hper, h0, c, hc, hcq, hS, hD⟩ := h
  exact ⟨continuous_induced_rng.2 hβ, fun t => Subtype.ext (hper t), Subtype.ext h0, c, hc,
    Subtype.ext hcq, hS, hD⟩

/-- **Essential loops.**  Let `S` and `D` be closed simply connected sets, and let a coordinate on
`S`, an integer where `S` meets `D`, be zero at `p` and one at `q`.  In a neighbourhood of the two
sets the closed curves which run from `p` to `q` in `S` and back in `D` are freely homotopic, and
none is null-homotopic. -/
theorem exists_opens_loopHomotopic [NormalSpace X] {s : X → ℝ} (hS : IsClosed S) (hD : IsClosed D)
    (hSs : IsSimplyConnected S) (hDs : IsSimplyConnected D) (hs : ContinuousOn s S)
    (hSD : ∀ x ∈ S, x ∈ D → Circle.exp (2 * π * s x) = 1) (hp : s p = 0) (hq : s q = 1)
    {U : Set X} (hU : IsOpen U) (hSU : S ⊆ U) (hDU : D ⊆ U) :
    ∃ V : TopologicalSpace.Opens X, S ⊆ V ∧ D ⊆ V ∧ (V : Set X) ⊆ U ∧ ∀ β : ℝ → V,
      IsCutLoop S D p q (fun t => (β t : X)) → (∀ z, ¬ Surface.LoopHomotopic β fun _ => z) ∧
        ∀ β' : ℝ → V, IsCutLoop S D p q (fun t => (β' t : X)) → Surface.LoopHomotopic β β' := by
  obtain ⟨V, hSV, hDV, hVU, f, hf, hfS, hfD⟩ := exists_circleMap hS hD hs hSD hU hSU hDU
  have hsc : ∀ {W : Set X}, W ⊆ V → IsSimplyConnected W →
      IsSimplyConnected (Subtype.val ⁻¹' W : Set V) := fun hW h => by
    rwa [← IsEmbedding.subtypeVal.isSimplyConnected_image,
      image_preimage_eq_of_subset (by simpa using hW)]
  refine ⟨V, hSV, hDV, hVU, fun β hβ => ?_⟩
  have hpV : p ∈ V := by
    obtain ⟨-, -, rfl, -⟩ := hβ
    exact (β 0).2
  have hqV : q ∈ V := by
    obtain ⟨-, -, -, c, -, rfl, -⟩ := hβ
    exact (β c).2
  exact ⟨(hβ.restrict hpV hqV).not_loopHomotopic hf (s := fun x => s x)
    (hs.comp continuous_subtype_val.continuousOn fun _ hx => hx) hfS hfD hp hq, fun β' hβ' =>
    (hβ.restrict hpV hqV).loopHomotopic (hsc hSV hSs) (hsc hDV hDs) (hβ'.restrict hpV hqV)⟩

end FurtherTheorems.GraphLikeBasis
