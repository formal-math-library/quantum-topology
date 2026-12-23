/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionInteriorMove
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionInteriorPort
import Canon.Lemmas.Skein.SLnCut.RelativePosition

/-!
# A web made straight at a wall

A web with finitely many transversal crossings with a wall is moved along the wall until its
crossings are at given points of a wall chart, the strands of one direction first, and made
straight there.

## Main definitions

* `FurtherTheorems.SLnInjective.CrossesWall`: finitely many crossings across a wall.
* `FurtherTheorems.SLnInjective.HasStrands`: straight strands at given points of a wall.

## Main results

* `FurtherTheorems.SLnInjective.CrossesWall.exists_isotopic_hasStrands`: the crossings are moved and
  made straight.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Skein Skein.KRel Skein.SLnCut Skein.Fibred

noncomputable section

namespace Skein.FramedWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n : ℕ} {W W' W'' : FramedWeb I S n} {B B' : Set (S × ℝ)}

/-- Webs that agree outside a set agree outside every larger set. -/
theorem AgreeOutside.mono (h : AgreeOutside B W W') (hB : B ⊆ B') : AgreeOutside B' W W' := by
  have key : ∀ {s t : Set (S × ℝ)}, s \ B = t \ B → s \ B' = t \ B' := fun hs => by
    rw [← union_eq_self_of_subset_left hB, ← sdiff_sdiff, hs, sdiff_sdiff]
  refine ⟨?_, key h.2.1, fun k => key (h.2.2 k)⟩
  rw [← union_eq_self_of_subset_left (show pairsOver B ⊆ pairsOver B' from fun x hx => hB hx),
    ← sdiff_sdiff, h.1, sdiff_sdiff]

/-- Agreement outside two sets. -/
theorem AgreeOutside.trans (h : AgreeOutside B W W') (h' : AgreeOutside B' W' W'') :
    AgreeOutside (B ∪ B') W W'' := by
  have h1 := h.mono (subset_union_left (t := B'))
  have h2 := h'.mono (subset_union_right (s := B))
  exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, fun k => (h1.2.2 k).trans (h2.2.2 k)⟩

/-- Agreement is symmetric. -/
theorem AgreeOutside.symm (h : AgreeOutside B W W') : AgreeOutside B W' W :=
  ⟨h.1.symm, h.2.1.symm, fun k => (h.2.2 k).symm⟩

/-- Webs that agree off a wall have the same crossings with it. -/
theorem AgreeOutside.crossings_eq_of_notMem {A : Set S} (h : AgreeOutside B W W')
    (hB : ∀ p ∈ B, p.1 ∉ A) : W'.carrier ∩ Prod.fst ⁻¹' A = W.carrier ∩ Prod.fst ⁻¹' A :=
  Subset.antisymm (fun p hp => ⟨h.symm.mem_carrier hp.1 fun hpB => hB p hpB hp.2, hp.2⟩)
    fun p hp => ⟨h.mem_carrier hp.1 fun hpB => hB p hpB hp.2, hp.2⟩

end Skein.FramedWeb

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Space → S × ℝ}
  {W W' : FramedWeb (𝓡∂ 2) S n}

/-- The web `W` crosses the wall `A` in finitely many points, in directions across the wall. -/
structure CrossesWall (A : Set S) (W : FramedWeb (𝓡∂ 2) S n) : Prop where
  /-- The vertices are off the wall. -/
  vertices : ∀ p ∈ W.vertices, p.1 ∉ A
  /-- The directions at the wall are across it. -/
  across : ∀ x ∈ W.frames, x.1.1 ∈ A → IsAcross A x
  /-- There are finitely many crossings. -/
  finite : (W.carrier ∩ Prod.fst ⁻¹' A).Finite

/-- The web `W` crosses the wall `A` in the points `r i` of the chart `ψ`, in straight strands with
the directions `b i`. -/
structure HasStrands (A : Set S) (ψ : Space → S × ℝ) {ι : Type*} (r : ι → Space) (b : ι → Bool)
    (W : FramedWeb (𝓡∂ 2) S n) : Prop where
  /-- The vertices are off the wall. -/
  vertices : ∀ p ∈ W.vertices, p.1 ∉ A
  /-- The crossings. -/
  crossings : W.carrier ∩ Prod.fst ⁻¹' A = range (ψ ∘ r)
  /-- The strands near the crossings. -/
  frames : ∀ i, ∀ᶠ q in 𝓝 (r i), ∀ z : TangentPair (𝓡 3) Space, z.1 = q →
    (tangentPairMap ψ z ∈ W.frames ↔ z ∈ crossLine (b i) (r i))

/-- Changes off the wall keep the transversality. -/
theorem CrossesWall.congr (h : CrossesWall A W) {K : Set (S × ℝ)}
    (hW : FramedWeb.AgreeOutside K W W') (hK : ∀ p ∈ K, p.1 ∉ A) : CrossesWall A W' where
  vertices p hp hA := h.vertices p (hW.symm.2.1.subset ⟨hp, fun hpK => hK p hpK hA⟩).1 hA
  across x hx hA := h.across x (hW.symm.1.subset ⟨hx, fun hxK => hK _ hxK hA⟩).1 hA
  finite := hW.crossings_eq_of_notMem hK ▸ h.finite

/-- Changes in a closed set off the wall keep the strands. -/
theorem HasStrands.congr {ι : Type*} {r : ι → Space} {b : ι → Bool} (h : HasStrands A ψ r b W)
    (hψ : Continuous ψ) {K : Set (S × ℝ)} (hKc : IsClosed K)
    (hW : FramedWeb.AgreeOutside K W W') (hK : ∀ p ∈ K, p.1 ∉ A) : HasStrands A ψ r b W' where
  vertices p hp hA := h.vertices p (hW.symm.2.1.subset ⟨hp, fun hpK => hK p hpK hA⟩).1 hA
  crossings := (hW.crossings_eq_of_notMem hK).trans h.crossings
  frames i := by
    have hi : ψ (r i) ∉ K := fun hi => hK _ hi (h.crossings.symm.subset (mem_range_self i)).2
    filter_upwards [h.frames i, (hKc.isOpen_compl.preimage hψ).mem_nhds hi] with q hq hqK z hz
    rw [← hq z hz]
    have hzK : tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ z ∉ pairsOver K := by
      rw [← hz] at hqK
      exact hqK
    exact ⟨fun hx => (hW.symm.1.subset ⟨hx, hzK⟩).1, fun hx => (hW.1.subset ⟨hx, hzK⟩).1⟩

/-- **Crossings moved along a wall.**  The crossings of a web with a wall in a wall chart are moved
to any other points of the wall in the chart; the speeds across the wall stay the same. -/
theorem CrossesWall.exists_isotopic_move [T2Space S] (h : CrossesWall A W)
    (hψ : IsWallChart o A ch ψ) {ι : Type*} [Finite ι] {r r' : ι → Space} (hr : Injective r)
    (hr' : Injective r') (h0 : ∀ i, r i 0 = 0) (h0' : ∀ i, r' i 0 = 0)
    (hc : W.carrier ∩ Prod.fst ⁻¹' A = range (ψ ∘ r)) :
    ∃ (W' : FramedWeb (𝓡∂ 2) S n) (L : Set (S × ℝ)), W.Isotopic W' ∧ IsClosed L ∧ L ⊆ range ψ ∧
      FramedWeb.AgreeOutside L W W' ∧ CrossesWall A W' ∧
      W'.carrier ∩ Prod.fst ⁻¹' A = range (ψ ∘ r') ∧
      ∀ i, ∀ x ∈ W.frames, x.1 = ψ (r i) → ∃ x' ∈ W'.frames, x'.1 = ψ (r' i) ∧
        fibreCoord ψ x'.1 x'.2.1 0 = fibreCoord ψ x.1 x.2.1 0 := by
  have hF := hψ.isFibreChart
  obtain ⟨Φ, g, hΦ, hg, hΦψ, hg0, hgr, hΦA⟩ := exists_isPush_wall hψ hr hr' h0 h0'
  obtain ⟨W', L, hWW', hf, hv, hLc, hL, hag⟩ := exists_isotopic_push (fun x hx => by
    obtain ⟨q, rfl⟩ := hx
    exact disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S)) (fst_mem_interior hψ q))
    hΦ W
  have hcar : W'.carrier = Φ '' W.carrier := by
    show Sigma.fst '' W'.frames = Φ '' (Sigma.fst '' W.frames)
    rw [hf, image_image, image_image]
    rfl
  have hcr : W'.carrier ∩ Prod.fst ⁻¹' A = range (ψ ∘ r') := by
    have h1 : Φ '' (W.carrier ∩ Prod.fst ⁻¹' A) = W'.carrier ∩ Prod.fst ⁻¹' A := by
      rw [hcar]
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨mem_image_of_mem _ hx.1, (hΦA x).2 hx.2⟩
      · rintro ⟨⟨x, hx, rfl⟩, hxA⟩
        exact ⟨x, ⟨hx, (hΦA x).1 hxA⟩, rfl⟩
    rw [← h1, hc, ← range_comp]
    exact congrArg range (funext fun i => (hΦψ (r i)).trans (congrArg ψ (hgr i)))
  refine ⟨W', L, hWW', hLc, hL, hag, ⟨?_, ?_, hcr ▸ finite_range _⟩, hcr, fun i x hx hxr => ?_⟩
  · rw [hv]
    rintro _ ⟨p, hp, rfl⟩ hpA
    exact h.vertices p hp ((hΦA p).1 hpA)
  · rw [hf]
    rintro _ ⟨x, hx, rfl⟩ hxA
    exact (h.across x hx ((hΦA x.1).1 hxA)).image Φ hΦA
  · obtain ⟨z, hz, rfl⟩ := exists_tangentPairMap_eq hψ hxr
    have hmd : MDifferentiableAt (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ z.1 :=
      hF.contMDiff.mdifferentiableAt (by simp)
    have h1 : tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ
        (tangentPairMap ψ z) = tangentPairMap ψ (tangentPairMap (J' := 𝓡 3) g z) := by
      rw [← tangentPairMap_comp_apply (Φ.mdifferentiable (by simp) _) hmd,
        ← tangentPairMap_comp_apply (J' := 𝓡 3) (hF.contMDiff.mdifferentiableAt (by simp))
          (hg.contMDiff.mdifferentiableAt (by simp))]
      exact congrArg (tangentPairMap · z) (funext hΦψ)
    refine ⟨_, hf ▸ mem_image_of_mem _ hx, ?_, ?_⟩
    · show Φ (ψ z.1) = _
      rw [hz, hΦψ, hgr]
    · have h2 : ∀ v : Space, fderiv ℝ g z.1 v 0 = v 0 := fun v => by
        have h3 : HasFDerivAt (fun q : Space => q 0)
            ((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).comp (fderiv ℝ g z.1)) z.1 :=
          ((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp z.1
            (hg.differentiable (by simp) z.1).hasFDerivAt).congr_of_eventuallyEq
            (Eventually.of_forall fun q => (hg0 q).symm)
        exact congrArg (fun L : Space →L[ℝ] ℝ => L v)
          (h3.unique (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt)
      rw [h1]
      refine (congrArg (fun v : Space => v 0) (fibreCoord_mfderiv hF (g z.1) _)).trans (Eq.trans ?_
        (congrArg (fun v : Space => v 0) (fibreCoord_mfderiv hF z.1 z.2.1)).symm)
      exact (congrArg (fun L : Space →L[ℝ] Space => L z.2.1 0) mfderiv_eq_fderiv).trans (h2 z.2.1)

/-- **Crossings made straight.**  The crossings of a web with a wall in a wall chart are made
straight strands of the same directions at the same points. -/
theorem CrossesWall.exists_isotopic_hasStrands [T2Space S] (h : CrossesWall A W)
    (hψ : IsWallChart o A ch ψ) (hA : IsClosed A) {ι : Type*} [Finite ι] {r : ι → Space}
    (hr : Injective r) (h0 : ∀ i, r i 0 = 0) (hc : W.carrier ∩ Prod.fst ⁻¹' A = range (ψ ∘ r))
    {b : ι → Bool}
    (hb : ∀ i, ∃ x ∈ W.frames, x.1 = ψ (r i) ∧ 0 < dirSign (b i) * fibreCoord ψ x.1 x.2.1 0) :
    ∃ (W' : FramedWeb (𝓡∂ 2) S n) (L : Set (S × ℝ)), W.Isotopic W' ∧ IsClosed L ∧ L ⊆ range ψ ∧
      FramedWeb.AgreeOutside L W W' ∧ HasStrands A ψ r b W' := by
  classical
  have hF := hψ.isFibreChart
  have hrA : ∀ i, (ψ (r i)).1 ∈ A := fun i => (fst_mem_iff hψ _).2 (h0 i)
  -- disjoint neighbourhoods of the crossings
  obtain ⟨U, hU, hdisj⟩ := (finite_range (ψ ∘ r)).t2_separation
  obtain ⟨R, hR⟩ := (finite_range r).isBounded.subset_ball 0
  set O : ι → Set (S × ℝ) := fun i => U (ψ (r i)) ∩ ψ '' Metric.ball 0 R with hO
  have hOo : ∀ i, IsOpen (O i) := fun i =>
    (hU _).2.inter (hF.isLocalDiffeomorph.isOpenMap _ Metric.isOpen_ball)
  have hOr : ∀ i, ψ (r i) ∈ O i := fun i =>
    ⟨(hU _).1, mem_image_of_mem _ (hR (mem_range_self i))⟩
  have hOd : ∀ i j, i ≠ j → Disjoint (O i) (O j) := fun i j hij =>
    (hdisj (mem_range_self i) (mem_range_self j) fun h => hij (hr (hF.injective h))).mono
      inter_subset_left inter_subset_left
  have key : ∀ T : Finset ι, ∃ W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' ∧
      W'.vertices = W.vertices ∧ FramedWeb.AgreeOutside (⋃ i ∈ T, O i) W W' ∧
      (∀ p ∈ W'.carrier, p.1 ∈ A → p ∈ W.carrier) ∧
      ∀ i ∈ T, ∀ᶠ q in 𝓝 (r i), ∀ z : TangentPair (𝓡 3) Space, z.1 = q →
        (tangentPairMap ψ z ∈ W'.frames ↔ z ∈ crossLine (b i) (r i)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨W, .refl _, rfl, ⟨rfl, rfl, fun _ => rfl⟩, fun _ hp _ => hp, fun i hi =>
        absurd hi (Finset.notMem_empty i)⟩
    | @insert j T hj ih =>
      obtain ⟨W₁, hW₁, hv₁, ha₁, hc₁, hs₁⟩ := ih
      have hjT : ψ (r j) ∉ ⋃ i ∈ T, O i := by
        simp only [mem_iUnion, not_exists]
        exact fun i hi hmem => disjoint_left.1 (hOd i j fun h => hj (h ▸ hi)) hmem (hOr j)
      have hfr : ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ), x.1 = ψ (r j) →
          (x ∈ W₁.frames ↔ x ∈ W.frames) := fun x hx =>
        ⟨fun h1 => (ha₁.symm.1.subset ⟨h1, fun h2 => hjT (hx ▸ h2)⟩).1,
          fun h1 => (ha₁.1.subset ⟨h1, fun h2 => hjT (hx ▸ h2)⟩).1⟩
      obtain ⟨x, hx, hxr, hxb⟩ := hb j
      have hx₁ : x ∈ W₁.frames := (hfr x hxr).2 hx
      obtain ⟨W₂, b', hW₂, hv₂, ha₂, hc₂, hsg, hs₂⟩ := exists_isotopic_straight hψ hA W₁ (h0 j)
        ⟨x, hx₁, hxr⟩ (fun hv => h.vertices _ (hv₁ ▸ hv) (hrA j))
        (fun y hy hyr => (h.across y ((hfr y hyr).1 hy) (hyr ▸ hrA j)).fibreCoord_ne_zero hψ
          hyr.symm (h0 j)) (hOo j) (hOr j)
      have hbj : b' = b j := by
        have h1 := hsg x hx₁ hxr
        cases b' <;> cases hbj : b j <;> first | rfl | skip
        all_goals
          rw [hbj] at hxb
          simp only [dirSign, cond_true, cond_false] at h1 hxb
          linarith
      rw [hbj] at hs₂
      refine ⟨W₂, hW₁.trans _ _ _ hW₂, hv₂.trans hv₁, (ha₁.trans ha₂).mono ?_, fun p hp hpA =>
        hc₁ p (hc₂ p hp hpA) hpA, fun i hi => ?_⟩
      · rw [Finset.set_biUnion_insert, union_comm]
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hs₂
        · have hij : i ≠ j := fun h => hj (h ▸ hi)
          filter_upwards [hs₁ i hi, ((hOo i).preimage hF.contMDiff.continuous).mem_nhds (hOr i)]
            with q hq hqO z hz
          rw [← hq z hz]
          have hzO : tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ z ∉ pairsOver (O j) := fun h1 =>
            disjoint_left.1 (hOd i j hij) hqO (hz ▸ h1)
          exact ⟨fun hx => (ha₂.symm.1.subset ⟨hx, hzO⟩).1, fun hx => (ha₂.1.subset ⟨hx, hzO⟩).1⟩
  have := Fintype.ofFinite ι
  obtain ⟨W', hW', hv', ha', hc', hs'⟩ := key Finset.univ
  refine ⟨W', ψ '' Metric.closedBall 0 R, hW',
    ((isCompact_closedBall 0 R).image hF.contMDiff.continuous).isClosed, image_subset_range _ _,
    ha'.mono (iUnion₂_subset fun i _ => inter_subset_right.trans (image_mono
      Metric.ball_subset_closedBall)), hv' ▸ h.vertices, Subset.antisymm ?_ ?_,
      fun i => hs' i (Finset.mem_univ i)⟩
  · exact fun p hp => hc.subset ⟨hc' p hp.1 hp.2, hp.2⟩
  · rintro _ ⟨i, rfl⟩
    refine ⟨?_, hrA i⟩
    have h1 := (hs' i (Finset.mem_univ i)).self_of_nhds
      ⟨r i, dirSign (b i) • !₂[1, 0, 0], EuclideanSpace.single 2 1⟩ rfl
    refine ⟨_, h1.2 (mem_iUnion.2 ⟨0, 1, 1, 0, one_pos, one_pos, tangentPair_ext ?_
      (one_smul ℝ (dirSign (b i) • !₂[1, 0, 0] : Space)).symm ?_⟩), rfl⟩
    · ext l
      fin_cases l
      exacts [h0 i, rfl, rfl]
    · show (EuclideanSpace.single 2 1 : Space) = (1 : ℝ) • EuclideanSpace.single 2 1 +
        (0 : ℝ) • dirSign (b i) • !₂[1, 0, 0]
      rw [one_smul, zero_smul, add_zero]

/-- Finitely many directions are put in a row with one direction first. -/
theorem exists_equiv_sorted {ι : Type*} [Finite ι] (b : ι → Bool) :
    ∃ (w : List Bool) (e : ι ≃ Fin w.length), (∀ i, w.get (e i) = b i) ∧
      ∃ a c, w = List.replicate a true ++ List.replicate c false := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨List.replicate (Fintype.card {i // b i = true}) true ++
    List.replicate (Fintype.card {i // ¬ b i = true}) false,
    ((Equiv.sumCompl fun i => b i = true).symm.trans (((Fintype.equivFin _).sumCongr
      (Fintype.equivFin _)).trans finSumFinEquiv)).trans (finCongr (by simp)), fun i => ?_, _, _,
    rfl⟩
  by_cases h : b i = true
  · simp [h]
  · simp [h]

/-- A point over the domain of the base chart of a wall chart has coordinates. -/
theorem apply_of_mem_source (hψ : IsWallChart o A ch ψ) {p : S × ℝ} (hp : p.1 ∈ ch.source) :
    ψ !₂[ch p.1 0, ch p.1 1, p.2] = p := by
  refine Prod.ext ((hψ.isFibreChart.proj _).trans ?_) (hψ.height _)
  refine Eq.trans (congrArg ch.symm ?_) (ch.left_inv hp)
  ext i
  fin_cases i <;> rfl

/-- **A web made straight at a wall.**  Let the crossings of a web with a wall and a point of a
second wall chart be in one wall chart.  Then the web is moved along the wall until it crosses the
wall in given points of the second chart in straight strands, those of one direction first. -/
theorem CrossesWall.exists_isotopic_sorted [T2Space S] (h : CrossesWall A W) (hA : IsClosed A)
    (hψ : IsWallChart o A ch ψ) {ch' : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ' : Space → S × ℝ} (hψ' : IsWallChart o A ch' ψ')
    (hc : ∀ p ∈ W.carrier, p.1 ∈ A → p.1 ∈ ch.source) (hp : (ψ' 0).1 ∈ ch.source)
    {r : ∀ N, Fin N → Space} (hr : ∀ N, Injective (r N)) (h0 : ∀ N j, r N j 0 = 0) :
    ∃ (W' : FramedWeb (𝓡∂ 2) S n) (L : Set (S × ℝ)) (w : List Bool), W.Isotopic W' ∧ IsClosed L ∧
      L ⊆ range ψ ∪ range ψ' ∧ FramedWeb.AgreeOutside L W W' ∧
      HasStrands A ψ' (r w.length) w.get W' ∧ w.length = (W.carrier ∩ Prod.fst ⁻¹' A).ncard ∧
      ∃ a c, w = List.replicate a true ++ List.replicate c false := by
  have : Finite ↥(W.carrier ∩ Prod.fst ⁻¹' A) := h.finite.to_subtype
  obtain ⟨N, ⟨e₀⟩⟩ := Finite.exists_equiv_fin ↥(W.carrier ∩ Prod.fst ⁻¹' A)
  -- the crossings are moved to the fibre over the point of the second chart
  set r₀ : ↥(W.carrier ∩ Prod.fst ⁻¹' A) → Space := fun i => !₂[ch i.1.1 0, ch i.1.1 1, i.1.2]
  have hr₀ : ∀ i, ψ (r₀ i) = i := fun i => apply_of_mem_source hψ (hc i i.2.1 i.2.2)
  set p : ↥(W.carrier ∩ Prod.fst ⁻¹' A) → Space := fun i => !₂[0, 0, (e₀ i : ℝ)]
  have hpinj : Injective p := fun i j hij =>
    e₀.injective (Fin.ext (Nat.cast_injective (R := ℝ) (congrArg (fun q : Space => q 2) hij)))
  have hpc : ∀ i, (ψ' (p i)).1 ∈ ch.source := fun i => by
    rw [hψ'.isFibreChart.proj] at hp ⊢
    exact hp
  set r₁ : ↥(W.carrier ∩ Prod.fst ⁻¹' A) → Space := fun i =>
    !₂[ch (ψ' (p i)).1 0, ch (ψ' (p i)).1 1, (ψ' (p i)).2]
  have hr₁ : ∀ i, ψ (r₁ i) = ψ' (p i) := fun i => apply_of_mem_source hψ (hpc i)
  obtain ⟨W₁, L₁, hW₁, hL₁, hL₁', ha₁, h₁, hc₁, -⟩ := h.exists_isotopic_move hψ (r := r₀) (r' := r₁)
    (fun i j hij => Subtype.ext (by rw [← hr₀, hij, hr₀]))
    (fun i j hij => hpinj (hψ'.isFibreChart.injective (by rw [← hr₁, hij, hr₁])))
    (fun i => (fst_mem_iff hψ _).1 (by rw [hr₀]; exact i.2.2))
    (fun i => (fst_mem_iff hψ _).1 (by rw [hr₁]; exact (fst_mem_iff hψ' _).2 rfl))
    (by rw [show ψ ∘ r₀ = Subtype.val from funext hr₀, Subtype.range_coe])
  rw [show ψ ∘ r₁ = ψ' ∘ p from funext hr₁] at hc₁
  -- the directions
  choose x hx hxp using fun i => (hc₁.symm.subset (mem_range_self i)).1
  obtain ⟨w, e, hw, hac⟩ := exists_equiv_sorted fun i =>
    decide (0 < fibreCoord ψ' (x i).1 (x i).2.1 0)
  obtain ⟨W₂, L₂, hW₂, hL₂, hL₂', ha₂, h₂, hc₂, hs₂⟩ := h₁.exists_isotopic_move hψ' hpinj
    (r' := r w.length ∘ e) ((hr _).comp e.injective) (fun _ => rfl) (fun i => h0 _ _) hc₁
  rw [← comp_assoc, e.surjective.range_comp] at hc₂
  obtain ⟨W₃, L₃, hW₃, hL₃, hL₃', ha₃, h₃⟩ := h₂.exists_isotopic_hasStrands hψ' hA (hr w.length)
    (h0 _) hc₂ (b := w.get) fun j => by
      obtain ⟨i, rfl⟩ := e.surjective j
      obtain ⟨y, hy, hyr, hyx⟩ := hs₂ i (x i) (hx i) (hxp i)
      refine ⟨y, hy, hyr, ?_⟩
      have h4 := (h₁.across (x i) (hx i) (by
        rw [hxp]
        exact (fst_mem_iff hψ' _).2 rfl)).fibreCoord_ne_zero hψ' (hxp i).symm rfl
      rw [hyx, hw]
      by_cases h5 : 0 < fibreCoord ψ' (x i).1 (x i).2.1 0
      · simp [dirSign, h5]
      · simpa [dirSign, h5] using lt_of_le_of_ne (not_lt.1 h5) h4
  refine ⟨W₃, L₁ ∪ L₂ ∪ L₃, w, (hW₁.trans _ _ _ hW₂).trans _ _ _ hW₃, (hL₁.union hL₂).union hL₃,
    union_subset (union_subset_union hL₁' hL₂') (hL₃'.trans subset_union_right),
    (ha₁.trans ha₂).trans ha₃, h₃, ?_, hac⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_fin]

end FurtherTheorems.SLnInjective
