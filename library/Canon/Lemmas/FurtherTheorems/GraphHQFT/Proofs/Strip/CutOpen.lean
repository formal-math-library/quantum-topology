/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Replacement
import Canon.Lemmas.AlgebraicTopology.KanRealization.LiftSimplex
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedCells
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.ExtendFrom

/-!
# Systems of tetrahedra cut open along faces

A space is cut open along slits by a map that closes them again.  Simplices that meet the slits only
in their boundary lift to the opened space.  So a system of tetrahedra with slits along some of its
faces becomes a system on the opened space, where these faces are free.

## Main definitions

* `FieldTheoryResults.CutOpen.IsClosing`: maps that close slits.
* `FieldTheoryResults.CutOpen.opened`: the system cut open.

## Main results

* `FieldTheoryResults.CutOpen.IsClosing.exists_lift`: maps are lifted.
* `FieldTheoryResults.CutOpen.IsClosing.exists_homeomorph`: the opened space is unique.
* `FieldTheoryResults.CutOpen.isGlued_opened`: a glued system stays glued.
-/

open Set Function Filter Topology
open DefectTQFT DefectTQFT.TetraSystem
open FieldTheoryResults.Orbifold (faceMapping)
open Relation (EqvGen)

noncomputable section

namespace FieldTheoryResults.CutOpen

section Simplex

/-- The inner points of a simplex. -/
def openSimplex (n : ℕ) : Set (stdSimplex ℝ (Fin n)) :=
  {y | ∀ i, 0 < y i}

variable {n : ℕ}

theorem convex_image_openSimplex : Convex ℝ (Subtype.val '' openSimplex n) := by
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ a b ha hb hab
  refine ⟨⟨_, convex_stdSimplex ℝ (Fin n) y.2 z.2 ha hb hab⟩, fun i => ?_, rfl⟩
  show 0 < a * y i + b * z i
  rcases ha.eq_or_lt' with rfl | ha
  · rw [zero_add] at hab
    rw [hab]
    simpa using hz i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (hy i)) (mul_nonneg hb (hz i).le)

theorem dense_openSimplex [NeZero n] : Dense (openSimplex n) := by
  intro q
  let c : stdSimplex ℝ (Fin n) := stdSimplex.barycenter
  have hc : ∀ l, 0 < c l := fun l => by
    show 0 < (stdSimplex.barycenter : stdSimplex ℝ (Fin n)).1 l
    rw [stdSimplex.barycenter_apply]
    simpa using Nat.pos_of_ne_zero (NeZero.ne n)
  let u : ℕ → ℝ := fun n => 1 / (n + 1)
  have hu : ∀ n, u n ∈ Ioc (0 : ℝ) 1 := fun n => ⟨by positivity,
    (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  let z : ℕ → stdSimplex ℝ (Fin n) := fun m => ⟨u m • c.1 + (1 - u m) • q.1,
    convex_stdSimplex ℝ (Fin n) c.2 q.2 (hu m).1.le (sub_nonneg.2 (hu m).2) (by ring)⟩
  refine mem_closure_of_tendsto (f := z) (b := atTop) ?_ (Eventually.of_forall fun m l => ?_)
  · have h0 : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_subtype_rng.2 ?_
    have h := (h0.smul_const c.1).add (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).smul_const q.1)
    rwa [zero_smul, sub_zero, one_smul, zero_add] at h
  · exact add_pos_of_pos_of_nonneg (mul_pos (hu m).1 (hc l))
      (mul_nonneg (sub_nonneg.2 (hu m).2) (q.2.1 l))

theorem isPreconnected_openSimplex : IsPreconnected (openSimplex n) :=
  IsInducing.subtypeVal.isPreconnected_image.1 convex_image_openSimplex.isPreconnected

/-- The inner points of a simplex are connected near every point. -/
theorem exists_preconnected_openSimplex (y : stdSimplex ℝ (Fin n)) {N : Set (stdSimplex ℝ (Fin n))}
    (hN : N ∈ 𝓝 y) : ∃ N' ∈ 𝓝 y, N' ⊆ N ∧ IsPreconnected (N' ∩ openSimplex n) := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨Metric.ball y ε, Metric.ball_mem_nhds y hε, hb, ?_⟩
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  have h : Subtype.val '' (Metric.ball y ε ∩ openSimplex n) =
      Metric.ball y.1 ε ∩ Subtype.val '' openSimplex n := by
    ext z
    constructor
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      exact ⟨hz, z, hz', rfl⟩
    · rintro ⟨hz, z, hz', rfl⟩
      exact ⟨z, ⟨hz, hz'⟩, rfl⟩
  rw [h]
  exact ((convex_ball y.1 ε).inter convex_image_openSimplex).isPreconnected

end Simplex

section Closing

variable {E W Δ : Type*} [TopologicalSpace E] [TopologicalSpace W] [TopologicalSpace Δ]

/-- A map that closes the slits `K` of a space. -/
structure IsClosing (c : C(E, W)) (K : Set W) : Prop where
  surjective : Surjective c
  /-- Only points of the slits are identified. -/
  eq_of_notMem : ∀ {e e'}, c e ∉ K → c e = c e' → e = e'
  finite_fibre : ∀ w, (c ⁻¹' {w}).Finite
  /-- The complement of the slits is dense and near every point connected. -/
  dense : Dense (c ⁻¹' K)ᶜ
  exists_preconnected : ∀ e, ∀ U ∈ 𝓝 e, ∃ V ∈ 𝓝 e, V ⊆ U ∧ IsPreconnected (V \ c ⁻¹' K)

theorem IsClosing.comp_homeomorph {c : C(E, W)} {K : Set W} (hc : IsClosing c K) {E' : Type*}
    [TopologicalSpace E'] (u : E' ≃ₜ E) : IsClosing (c.comp (u : C(E', E))) K where
  surjective := hc.surjective.comp u.surjective
  eq_of_notMem h h' := u.injective (hc.eq_of_notMem h h')
  finite_fibre w := Finite.preimage (f := u) u.injective.injOn (hc.finite_fibre w)
  dense := hc.dense.preimage u.isOpenMap
  exists_preconnected e U hU := by
    obtain ⟨V, hV, hVU, h⟩ := hc.exists_preconnected (u e) (u '' U) (u.isOpenMap.image_mem_nhds hU)
    refine ⟨u ⁻¹' V, u.continuous.continuousAt.preimage_mem_nhds hV, fun x hx => ?_, ?_⟩
    · obtain ⟨y, hy, h⟩ := hVU hx
      rwa [← u.injective h]
    · exact u.isPreconnected_preimage.2 h

/-- Near a point only points near its fibre are sent, from a compact space. -/
theorem exists_nhds_preimage_subset [CompactSpace E] [T2Space W] (c : C(E, W)) {w : W} {U : Set E}
    (hU : IsOpen U) (h : c ⁻¹' {w} ⊆ U) : ∃ V ∈ 𝓝 w, c ⁻¹' V ⊆ U := by
  refine ⟨(c '' Uᶜ)ᶜ, ((hU.isClosed_compl.isCompact.image
    c.continuous).isClosed.isOpen_compl).mem_nhds ?_, fun e he =>
      by_contra fun hn => he ⟨e, hn, rfl⟩⟩
  rintro ⟨e, he, rfl⟩
  exact he (h rfl)

/-- **Maps are lifted**: a map that meets the slits outside a dense set only lifts through the
closing, if the dense set is connected near every point. -/
theorem IsClosing.exists_lift [CompactSpace E] [T2Space E] [T2Space W] {c : C(E, W)} {K : Set W}
    (hc : IsClosing c K) {D : Set Δ} (hD : Dense D)
    (hcon : ∀ y, ∀ N ∈ 𝓝 y, ∃ N' ∈ 𝓝 y, N' ⊆ N ∧ IsPreconnected (N' ∩ D)) (g : C(Δ, W))
    (hg : ∀ y ∈ D, g y ∉ K) : ∃ f : C(Δ, E), ∀ y, c (f y) = g y := by
  classical
  choose f₀ hf₀ using fun y => hc.surjective (g y)
  -- the values near a point are near its fibre
  have hev : ∀ y, ∀ O : E → Set E, (∀ e, e ∈ O e ∧ IsOpen (O e)) →
      ∀ᶠ z in 𝓝 y, f₀ z ∈ ⋃ e ∈ c ⁻¹' {g y}, O e := fun y O hO => by
    obtain ⟨V, hV, hsub⟩ := exists_nhds_preimage_subset c (w := g y)
      (isOpen_biUnion fun e (_ : e ∈ c ⁻¹' {g y}) => (hO e).2)
      fun e he => mem_biUnion he (hO e).1
    exact (g.continuous.continuousAt.eventually_mem hV).mono fun z hz =>
      hsub (show c (f₀ z) ∈ V from (hf₀ z).symm ▸ hz)
  have hcont : ContinuousOn f₀ D := fun z hz => by
    refine ContinuousAt.continuousWithinAt fun O hO => ?_
    obtain ⟨O', hO', hopen, hmem⟩ := mem_nhds_iff.1 hO
    refine (hev z (fun e => if e = f₀ z then O' else univ) fun e => ?_).mono fun x hx => ?_
    · split_ifs with h
      exacts [⟨h ▸ hmem, hopen⟩, ⟨mem_univ _, isOpen_univ⟩]
    · obtain ⟨e, he, hx⟩ := mem_iUnion₂.1 hx
      have : e = f₀ z := (hc.eq_of_notMem ((hf₀ z).symm ▸ hg z hz) ((hf₀ z).trans he.symm)).symm
      rw [if_pos this] at hx
      exact hO' hx
  have key : ∀ y, ∃ e, c e = g y ∧ Tendsto f₀ (𝓝[D] y) (𝓝 e) := fun y => by
    obtain ⟨U, hU, hdisj⟩ := (hc.finite_fibre (g y)).t2_separation
    obtain ⟨N, hN, hNs, hpre⟩ := hcon y _ (hev y U hU)
    obtain ⟨z₀, hz₀, hz₀D⟩ := hD.inter_nhds_nonempty hN
    obtain ⟨e₀, he₀, hz₀U⟩ := mem_iUnion₂.1 (hNs hz₀D)
    have himg : f₀ '' (N ∩ D) ⊆ U e₀ := by
      refine (hpre.image f₀ (hcont.mono inter_subset_right)).subset_left_of_subset_union (hU e₀).2
        (isOpen_biUnion fun e (_ : e ∈ c ⁻¹' {g y} \ {e₀}) => (hU e).2) ?_ ?_
        ⟨_, mem_image_of_mem f₀ ⟨hz₀D, hz₀⟩, hz₀U⟩
      · exact disjoint_iUnion₂_right.2 fun e he => hdisj he₀ he.1 fun h => he.2 h.symm
      · rintro _ ⟨z, hz, rfl⟩
        obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 (hNs hz.1)
        by_cases h : e = e₀
        · exact Or.inl (h ▸ hze)
        · exact Or.inr (mem_iUnion₂.2 ⟨e, ⟨he, h⟩, hze⟩)
    refine ⟨e₀, he₀, fun O hO => ?_⟩
    obtain ⟨O', hO', hopen, hmem⟩ := mem_nhds_iff.1 hO
    have hev' := hev y (fun e => if e = e₀ then O' else U e) fun e => by
      split_ifs with h
      exacts [⟨h ▸ hmem, hopen⟩, hU e]
    show ∀ᶠ z in 𝓝[D] y, f₀ z ∈ O
    filter_upwards [nhdsWithin_le_nhds hev', nhdsWithin_le_nhds hN, self_mem_nhdsWithin]
      with z hz hzN hzD
    obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hz
    by_cases h : e = e₀
    · rw [if_pos h] at hze
      exact hO' hze
    · rw [if_neg h] at hze
      exact ((hdisj he he₀ h).ne_of_mem hze (himg (mem_image_of_mem f₀ ⟨hzN, hzD⟩)) rfl).elim
  refine ⟨⟨extendFrom D f₀, continuous_extendFrom hD fun y => (key y).imp fun e h => h.2⟩,
    fun y => ?_⟩
  obtain ⟨e, he, hlim⟩ := key y
  exact (congrArg c (extendFrom_eq (hD y) hlim)).trans he

/-- **The opened space is unique** up to homeomorphisms over the closed one. -/
theorem IsClosing.exists_homeomorph {E' : Type*} [TopologicalSpace E'] [CompactSpace E] [T2Space E]
    [CompactSpace E'] [T2Space E'] [T2Space W] {c : C(E, W)} {c' : C(E', W)} {K : Set W}
    (hc : IsClosing c K) (hc' : IsClosing c' K) : ∃ f : E ≃ₜ E', ∀ e, c' (f e) = c e := by
  obtain ⟨f, hf⟩ := hc'.exists_lift hc.dense (fun e U hU => hc.exists_preconnected e U hU) c
    fun e he => he
  obtain ⟨g, hg⟩ := hc.exists_lift hc'.dense (fun e U hU => hc'.exists_preconnected e U hU) c'
    fun e he => he
  have hgf : ∀ e, g (f e) = e := congrFun (Continuous.ext_on hc.dense
    (g.continuous.comp f.continuous) continuous_id fun e he =>
      (hc.eq_of_notMem he ((hf e).symm.trans (hg (f e)).symm)).symm)
  have hfg : ∀ e, f (g e) = e := congrFun (Continuous.ext_on hc'.dense
    (f.continuous.comp g.continuous) continuous_id fun e he =>
      (hc'.eq_of_notMem he ((hg e).symm.trans (hf (g e)).symm)).symm)
  exact ⟨⟨⟨f, g, hgf, hfg⟩, f.continuous, g.continuous⟩, hf⟩

end Closing

section System

variable {E W : Type} [TopologicalSpace E] [TopologicalSpace W] {B : Set W} (T : TetraSystem W B)
  (cut : Set (Fin T.card × Fin 4))

/-- The slits along some faces. -/
def slits : Set W :=
  ⋃ a ∈ cut, range (faceMapping T a)

/-- Points of two tetrahedra on glued faces that are not cut, with the same coordinates there. -/
def GlueOff (x x' : Fin T.card × stdSimplex ℝ (Fin 4)) : Prop :=
  ∃ j j' q, (x.1, j) ∉ cut ∧ T.mate (x.1, j) = some (x'.1, j') ∧
    x.2 = stdSimplex.map j.succAbove q ∧ x'.2 = stdSimplex.map j'.succAbove q

variable {T cut}

theorem faceMapping_mem_slits {a : Fin T.card × Fin 4} (ha : a ∈ cut) (q : stdSimplex ℝ (Fin 3)) :
    faceMapping T a q ∈ slits T cut :=
  mem_biUnion ha (mem_range_self q)

variable (hcut : ∀ a ∈ cut, ∃ b ∈ cut, T.mate a = some b)

include hcut

/-- A face that is glued to a cut one is cut. -/
theorem mem_of_mate {a b : Fin T.card × Fin 4} (h : T.mate a = some b) : a ∈ cut ↔ b ∈ cut := by
  have key : ∀ {a b}, T.mate a = some b → a ∈ cut → b ∈ cut := fun {a b} h ha => by
    obtain ⟨b', hb', e⟩ := hcut a ha
    rwa [Option.some_injective _ (h.symm.trans e)]
  exact ⟨key h, key (T.mate_symm _ _ h)⟩

/-- Points of the open tetrahedra and open faces are in the slits only on the cut faces. -/
theorem cell_mem_slits_iff {t : Fin T.card} {y : stdSimplex ℝ (Fin 4)}
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1) :
    T.cell t y ∈ slits T cut ↔ ∃ j, y j = 0 ∧ (t, j) ∈ cut := by
  constructor
  · intro h
    obtain ⟨b, hb, q, e⟩ := mem_iUnion₂.1 h
    rcases T.cell_injective _ _ _ _ hy e.symm with ⟨rfl, rfl⟩ | ⟨j, j', hm, hj, hj', hq⟩
    · exact ⟨b.2, stdSimplex.map_succAbove_apply_self _ _, hb⟩
    · have hbj : b.2 = j' := by
        by_contra hne
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
        have h0 : y (j.succAbove i) = 0 := by
          rw [hq i, hi]
          exact stdSimplex.map_succAbove_apply_self _ _
        exact Fin.succAbove_ne j i (Finset.card_le_one.1 hy _ (by simpa using h0) _
          (by simpa using hj))
      exact ⟨j, hj, (mem_of_mate hcut hm).2 (hbj ▸ hb)⟩
  · rintro ⟨j, hj, hc⟩
    obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq j y hj
    exact faceMapping_mem_slits hc q

theorem cell_notMem_slits {t : Fin T.card} {y : stdSimplex ℝ (Fin 4)} (hy : y ∈ openSimplex 4) :
    T.cell t y ∉ slits T cut := fun h => by
  have h0 : (Finset.univ.filter fun i => y i = 0) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun i _ => (hy i).ne'
  obtain ⟨j, hj, -⟩ := (cell_mem_slits_iff hcut (by rw [h0]; simp)).1 h
  exact (hy j).ne' hj

variable {c : C(E, W)} (hc : IsClosing c (slits T cut))
  {f : Fin T.card → C(stdSimplex ℝ (Fin 4), E)} (hf : ∀ t y, c (f t y) = T.cell t y)

include hc hf

/-- Glued faces that are not cut are glued in the opened space. -/
theorem lift_face [T2Space E] {a b : Fin T.card × Fin 4} (h : T.mate a = some b) (ha : a ∉ cut)
    (q : stdSimplex ℝ (Fin 3)) :
    f a.1 (stdSimplex.map a.2.succAbove q) = f b.1 (stdSimplex.map b.2.succAbove q) := by
  have key : EqOn (fun q => f a.1 (stdSimplex.map a.2.succAbove q))
      (fun q => f b.1 (stdSimplex.map b.2.succAbove q)) (openSimplex 3) := fun q hq => by
    refine hc.eq_of_notMem ?_ ((hf _ _).trans ((T.cell_face a b h q).trans (hf _ _).symm))
    rw [hf, cell_mem_slits_iff hcut]
    · rintro ⟨j, hj, hm⟩
      rcases Fin.eq_self_or_eq_succAbove a.2 j with rfl | ⟨i, rfl⟩
      · exact ha hm
      · exact (hq i).ne' ((stdSimplex.map_succAbove_apply a.2 q i).symm.trans hj)
    · refine Finset.card_le_one.2 fun i hi i' hi' => ?_
      have hone : ∀ i, i ∈ (Finset.univ.filter fun i =>
          (stdSimplex.map a.2.succAbove q) i = 0) → i = a.2 := fun i hi => by
        rcases Fin.eq_self_or_eq_succAbove a.2 i with rfl | ⟨l, rfl⟩
        · rfl
        · exact ((hq l).ne' ((stdSimplex.map_succAbove_apply a.2 q l).symm.trans
            (Finset.mem_filter.1 hi).2)).elim
      rw [hone i hi, hone i' hi']
  exact congrFun (Continuous.ext_on dense_openSimplex
    ((f a.1).continuous.comp (stdSimplex.continuous_map _))
    ((f b.1).continuous.comp (stdSimplex.continuous_map _)) key) q

omit hcut in
/-- The opened tetrahedra cover the opened space. -/
theorem exists_lift_eq [T2Space E] (e : E) : ∃ t y, f t y = e := by
  have hcl : IsClosed (⋃ t, range (f t)) :=
    isClosed_iUnion_of_finite fun t => (isCompact_range (f t).continuous).isClosed
  have h : (c ⁻¹' slits T cut)ᶜ ⊆ ⋃ t, range (f t) := fun e he => by
    obtain ⟨t, y, hy⟩ := T.cell_surjective (c e)
    exact mem_iUnion.2 ⟨t, y, (hc.eq_of_notMem he (hy.symm.trans (hf t y).symm)).symm⟩
  have := closure_minimal h hcl
  rw [hc.dense.closure_eq] at this
  exact (mem_iUnion.1 (this (mem_univ e)))

/-- **Points of the opened tetrahedra are one point by gluing off the cut only.** -/
theorem eqvGen_glueOff [T2Space E] (hT : T.IsGlued) (hinj : ∀ t, Injective (T.cell t))
    {x x' : Fin T.card × stdSimplex ℝ (Fin 4)} (h : f x.1 x.2 = f x'.1 x'.2) :
    EqvGen (GlueOff T cut) x x' := by
  by_contra hne
  have hfi : ∀ t, Injective (f t) := fun t y y' hy => hinj t (by rw [← hf, ← hf, hy])
  set e := f x.1 x.2 with he
  let S : Prop → Set (Fin T.card) := fun P =>
    {s | ∃ z, f s z = e ∧ (EqvGen (GlueOff T cut) x (s, z) ↔ P)}
  have hnear : ∀ {C : Set E}, IsClosed C → ∀ᶠ p in 𝓝 e, p ∈ C → e ∈ C := fun {C} hC => by
    by_cases hm : e ∈ C
    · exact Eventually.of_forall fun _ _ => hm
    · exact (hC.isOpen_compl.eventually_mem hm).mono fun p hp hp' => (hp hp').elim
  have h₁ : ∀ᶠ p in 𝓝 e, ∀ s, p ∈ range (f s) → e ∈ range (f s) :=
    eventually_all.2 fun s => hnear (isCompact_range (f s).continuous).isClosed
  have h₂ : ∀ᶠ p in 𝓝 e, ∀ a : Fin T.card × Fin 4,
      p ∈ range (fun q => f a.1 (stdSimplex.map a.2.succAbove q)) →
        e ∈ range fun q => f a.1 (stdSimplex.map a.2.succAbove q) :=
    eventually_all.2 fun a => hnear
      (isCompact_range ((f a.1).continuous.comp (stdSimplex.continuous_map _))).isClosed
  obtain ⟨V, hV, hVU, hpre⟩ := hc.exists_preconnected e _ (h₁.and h₂)
  have hclosed : ∀ P, IsClosed (⋃ s ∈ S P, range (f s)) := fun P =>
    (S P).toFinite.isClosed_biUnion fun s _ => (isCompact_range (f s).continuous).isClosed
  have hnon : ∀ {P s}, s ∈ S P →
      ((V \ c ⁻¹' slits T cut) ∩ ⋃ s ∈ S P, range (f s)).Nonempty := fun {P s} hs => by
    obtain ⟨z, hz, -⟩ := id hs
    obtain ⟨y, hy, hyV⟩ := dense_openSimplex.inter_nhds_nonempty
      ((f s).continuous.continuousAt.preimage_mem_nhds (hz.symm ▸ hV))
    refine ⟨f s y, ⟨hyV, fun hm => ?_⟩, mem_biUnion hs (mem_range_self y)⟩
    rw [mem_preimage, hf] at hm
    exact cell_notMem_slits hcut hy hm
  obtain ⟨p, ⟨hpV, hpK⟩, hp₁, hp₂⟩ := isPreconnected_closed_iff.1 hpre _ _ (hclosed True)
    (hclosed False) (fun p hp => by
      obtain ⟨s, y, rfl⟩ := exists_lift_eq hc hf p
      obtain ⟨z, hz⟩ := (hVU hp.1).1 s (mem_range_self y)
      by_cases hP : EqvGen (GlueOff T cut) x (s, z)
      · exact Or.inl (mem_biUnion (show s ∈ S True from ⟨z, hz, iff_true_intro hP⟩)
          (mem_range_self y))
      · exact Or.inr (mem_biUnion (show s ∈ S False from ⟨z, hz, iff_false_intro hP⟩)
          (mem_range_self y)))
    (hnon (s := x.1) ⟨x.2, rfl, iff_true_intro (.refl _)⟩)
    (hnon (s := x'.1) ⟨x'.2, h.symm, iff_false_intro hne⟩)
  -- a glued face through the near point goes through the point as well
  have one : ∀ {u u' : Fin T.card × stdSimplex ℝ (Fin 4)}, T.Glue u u' → T.cell u.1 u.2 = c p →
      ∀ z, f u.1 z = e → ∃ z', f u'.1 z' = e ∧ GlueOff T cut (u.1, z) (u'.1, z') := by
    rintro ⟨t, y⟩ ⟨t', y'⟩ ⟨j, j', q, hm, hu, hu'⟩ hcell z hz
    dsimp only at hm hu hu' hcell hz ⊢
    have hoff : (t, j) ∉ cut := fun hj => hpK (by
      rw [mem_preimage, ← hcell, hu]
      exact faceMapping_mem_slits hj q)
    have hp : f t y = p := hc.eq_of_notMem (by rw [hf, hcell]; exact hpK) ((hf t y).trans hcell)
    obtain ⟨q₀, hq₀⟩ := (hVU hpV).2 (t, j) ⟨q, by rw [← hp, hu]⟩
    obtain rfl := hfi t (hz.trans hq₀.symm)
    exact ⟨_, (lift_face hcut hc hf hm hoff q₀).symm.trans hq₀, j, j', q₀, hoff, hm, rfl, rfl⟩
  have key : ∀ {u u' : Fin T.card × stdSimplex ℝ (Fin 4)}, EqvGen T.Glue u u' →
      T.cell u.1 u.2 = c p →
        (∀ z, f u.1 z = e → ∃ z', f u'.1 z' = e ∧ EqvGen (GlueOff T cut) (u.1, z) (u'.1, z')) ∧
        ∀ z', f u'.1 z' = e → ∃ z, f u.1 z = e ∧ EqvGen (GlueOff T cut) (u.1, z) (u'.1, z') := by
    intro u u' huu'
    induction huu' with
    | rel u u' hg =>
      refine fun hcell => ⟨fun z hz => ?_, fun z' hz' => ?_⟩
      · obtain ⟨z', hz', hg'⟩ := one hg hcell z hz
        exact ⟨z', hz', .rel _ _ hg'⟩
      · obtain ⟨z, hz, hg'⟩ := one (glue_symm hg) ((T.cell_eq_of_glue hg).symm.trans hcell) z' hz'
        exact ⟨z, hz, .symm _ _ (.rel _ _ hg')⟩
    | refl u => exact fun _ => ⟨fun z hz => ⟨z, hz, .refl _⟩, fun z hz => ⟨z, hz, .refl _⟩⟩
    | symm u u' hg ih =>
      refine fun hcell => ⟨fun z hz => ?_, fun z' hz' => ?_⟩
      · obtain ⟨z', hz', hg'⟩ := (ih ((eq_of_eqvGen_cell hg).trans hcell)).2 z hz
        exact ⟨z', hz', hg'.symm⟩
      · obtain ⟨z, hz, hg'⟩ := (ih ((eq_of_eqvGen_cell hg).trans hcell)).1 z' hz'
        exact ⟨z, hz, hg'.symm⟩
    | trans u u' u'' hg hg' ih ih' =>
      refine fun hcell => ⟨fun z hz => ?_, fun z hz => ?_⟩
      · obtain ⟨z', hz', h₁⟩ := (ih hcell).1 z hz
        obtain ⟨z'', hz'', h₂⟩ := (ih' ((eq_of_eqvGen_cell hg).symm.trans hcell)).1 z' hz'
        exact ⟨z'', hz'', h₁.trans _ _ _ h₂⟩
      · obtain ⟨z', hz', h₁⟩ := (ih' ((eq_of_eqvGen_cell hg).symm.trans hcell)).2 z hz
        obtain ⟨z'', hz'', h₂⟩ := (ih hcell).2 z' hz'
        exact ⟨z'', hz'', h₂.trans _ _ _ h₁⟩
  obtain ⟨s, ⟨z, hz, hs⟩, y, hy⟩ := mem_iUnion₂.1 hp₁
  obtain ⟨s', ⟨z', hz', hs'⟩, y', hy'⟩ := mem_iUnion₂.1 hp₂
  obtain ⟨z'', hz'', hg⟩ := (key (hT (s, y) (s', y') (by rw [← hf, ← hf, hy, hy']))
    (by rw [← hf, hy])).1 z hz
  obtain rfl := hfi s' (hz'.trans hz''.symm)
  exact hs'.1 ((hs.2 trivial).trans _ _ _ hg)

variable (hT : T.IsGlued) (hinj : ∀ t, Injective (T.cell t)) {B' : Set E}
  (hB : ∀ e, e ∈ B' ↔ c e ∈ slits T cut ∪ B)

open scoped Classical in
/-- **The system cut open** along glued faces. -/
def opened [T2Space E] : TetraSystem E B' where
  card := T.card
  cell := f
  positive := T.positive
  mate a := if a ∈ cut then none else T.mate a
  mate_symm a b h := by
    split_ifs at h with ha
    rw [if_neg (mt (mem_of_mate hcut h).2 ha), T.mate_symm a b h]
  mate_ne a h := by
    split_ifs at h
    exact T.mate_ne a h
  cell_face a b h q := by
    split_ifs at h with ha
    exact lift_face hcut hc hf h ha q
  direction a b h := by
    split_ifs at h
    exact T.direction a b h
  cell_injective t t' y y' hy e := by
    rcases T.cell_injective t t' y y' hy (by rw [← hf, ← hf, e]) with h | ⟨j, j', hm, hj, hj', h⟩
    · exact Or.inl h
    by_cases hcj : (t, j) ∈ cut
    · have key : ∀ {x x' : Fin T.card × stdSimplex ℝ (Fin 4)}, EqvGen (GlueOff T cut) x x' →
          (x = (t, y) ↔ x' = (t, y)) := fun {x x'} hx => by
        have no : ∀ {x x' : Fin T.card × stdSimplex ℝ (Fin 4)}, GlueOff T cut x x' →
            x ≠ (t, y) := by
          rintro _ x' ⟨i, i', q, hi, -, hx, -⟩ rfl
          have hi' : y i = 0 := by
            rw [show y = stdSimplex.map i.succAbove q from hx]
            exact stdSimplex.map_succAbove_apply_self i q
          have hij : i = j := Finset.card_le_one.1 hy _ (by simpa using hi') _ (by simpa using hj)
          exact hi (hij ▸ hcj)
        induction hx with
        | rel x x' h =>
          refine iff_of_false (no h) fun e => ?_
          obtain ⟨i, i', q, hi, hm, hx, hx'⟩ := h
          exact no (x' := x) ⟨i', i, q, mt (mem_of_mate hcut hm).2 hi,
            T.mate_symm _ _ hm, hx', hx⟩ e
        | refl x => exact Iff.rfl
        | symm x x' _ ih => exact ih.symm
        | trans x x' x'' _ _ ih ih' => exact ih.trans ih'
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1
        ((key (eqvGen_glueOff hcut hc hf hT hinj (x := (t, y)) (x' := (t', y')) e)).1 rfl)
      exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨j, j', by rw [if_neg hcj, hm], hj, hj', h⟩
  cell_surjective := exists_lift_eq hc hf
  mem_boundary t y hy := by
    rw [hB, hf, mem_union, cell_mem_slits_iff hcut hy, T.mem_boundary t y hy, ← exists_or]
    refine exists_congr fun j => ?_
    split_ifs with h
    · exact ⟨fun h' => ⟨h'.elim And.left And.left, rfl⟩, fun h' => Or.inl ⟨h'.1, h⟩⟩
    · exact ⟨fun h' => h'.resolve_left fun h'' => h h''.2, Or.inr⟩

theorem positive_opened [T2Space E] (t : Fin T.card) :
    (opened hcut hc hf hT hinj hB).positive t = T.positive t :=
  rfl

theorem mate_opened [T2Space E] (a b : Fin T.card × Fin 4) :
    (opened hcut hc hf hT hinj hB).mate a = some b ↔ a ∉ cut ∧ T.mate a = some b := by
  classical
  change (if a ∈ cut then none else T.mate a) = some b ↔ _
  split_ifs with h
  · simp [h]
  · simp [h]

/-- **The opened system is glued.** -/
theorem isGlued_opened [T2Space E] : (opened hcut hc hf hT hinj hB).IsGlued := fun x x' h =>
  (eqvGen_glueOff hcut hc hf hT hinj h).mono fun a b ⟨j, j', q, hj, hm, ha, hb⟩ =>
    ⟨j, j', q, by
      classical
      exact (if_neg hj).trans hm, ha, hb⟩

end System

end FieldTheoryResults.CutOpen
