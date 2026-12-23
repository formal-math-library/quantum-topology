/-
Cutting a closed three-manifold along two collared tori and gluing it again crosswise.
-/
import Canon.Lemmas.Gauge.KirkKlassen.FrameSign
import Canon.Lemmas.Supplements.Excision.ProductChart
import Canon.Lemmas.Manifold.Regluing
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.FurtherProofs.SingularDetection.TorusCrossing

/-!
# Excision along collared tori

Two disjoint collared tori in a closed oriented three-manifold miss the link, and the 1-manifold `ω`
consists of lines of the collars over the same points of the torus.  The manifold is cut along
the tori and glued again crosswise.  The result is a closed oriented three-manifold with a link and
a 1-manifold, and the two are related by an excision along tori.

## Main definitions

* `FarTopology.Excision.exchange`: the exchange of the positive sides of the collars.
* `FarTopology.Excision.IsCollarPair.regluing`: the data of the regluing.

## Main result

* `FarTopology.Excision.IsCollarPair.exists_torusExcision`
-/

open scoped Manifold ContDiff
open Set Topology Function Manifold

noncomputable section

namespace FarTopology.Excision

/-! ### Local diffeomorphisms and curves with ends on a link -/

section Locus

variable {A B : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]
  [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) B] [IsManifold (𝓡 3) ∞ B]
  {f : A → B} {p : A}

/-- A map carries a chart to one near a point where it is a local diffeomorphism. -/
theorem exists_chart_of_isLocalDiffeomorphAt (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f p)
    {φ : OpenPartialHomeomorph A (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ A) (hp : p ∈ φ.source) :
    ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ B, f p ∈ ψ.source ∧
      ∀ y ∈ ψ.source, ∃ q ∈ φ.source, f q = y ∧ ψ y = φ q := by
  have hs : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (f ∘ φ.symm) (φ p) := by
    refine IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_chart_symm hφ (φ.map_source hp)) ?_
    rwa [φ.left_inv hp]
  obtain ⟨ψ, hψ, h1, h2⟩ :=
    Supplements.Excision.exists_mem_maximalAtlas_of_isLocalDiffeomorphAt hs
      (φ.open_target.mem_nhds (φ.map_source hp)) 0
  rw [comp_apply, φ.left_inv hp] at h1
  refine ⟨ψ, hψ, h1, fun y hy => ?_⟩
  obtain ⟨h3, h4⟩ := h2 y hy
  rw [add_zero] at h3 h4
  exact ⟨φ.symm (ψ y), φ.map_target h3, h4, (φ.right_inv h3).symm⟩

/-- A curve with ends on a link is one near the image of a point where a map is a local
diffeomorphism. -/
theorem exists_chart_of_isLinkLocusAt (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f p)
    {K C : Set A} {K' C' : Set B} (h : InstantonFloer.IsLinkLocus K C)
    (hK : ∀ q, f q ∈ K' ↔ q ∈ K) (hC : ∀ q, f q ∈ C' ↔ q ∈ C) :
    (f p ∈ C' \ K' → ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ B, f p ∈ φ.source ∧
      ∀ y ∈ φ.source, y ∈ C' ↔ φ y 1 = 0 ∧ φ y 2 = 0) ∧
    (f p ∈ C' ∩ K' → ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ B, f p ∈ φ.source ∧
      ∀ y ∈ φ.source, (y ∈ K' ↔ φ y 1 = 0 ∧ φ y 2 = 0) ∧
        (y ∈ C' ↔ φ y 0 = 0 ∧ φ y 2 = 0 ∧ 0 ≤ φ y 1)) := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨φ, hφ, hq, h3⟩ := h.2.1 p ⟨(hC p).1 h1, fun h4 => h2 ((hK p).2 h4)⟩
    obtain ⟨ψ, hψ, hq', h4⟩ := exists_chart_of_isLocalDiffeomorphAt hf hφ hq
    refine ⟨ψ, hψ, hq', fun y hy => ?_⟩
    obtain ⟨x, hx, rfl, e⟩ := h4 y hy
    rw [e, hC]
    exact h3 x hx
  · rintro ⟨h1, h2⟩
    obtain ⟨φ, hφ, hq, h3⟩ := h.2.2 p ⟨(hC p).1 h1, (hK p).1 h2⟩
    obtain ⟨ψ, hψ, hq', h4⟩ := exists_chart_of_isLocalDiffeomorphAt hf hφ hq
    refine ⟨ψ, hψ, hq', fun y hy => ?_⟩
    obtain ⟨x, hx, rfl, e⟩ := h4 y hy
    rw [e, hC, hK]
    exact h3 x hx

end Locus

/-! ### The exchange of the positive sides -/

/-- The exchange of the positive sides of two collars. -/
def exchange {Y : Type} (c : Fin 2 → TorusLine → Y) : Y → Y :=
  extend (fun p : Fin 2 × TorusLine => c p.1 p.2)
    (fun p => c (if 0 < p.2.2 then p.1.rev else p.1) p.2) id

variable {X : TwistedLink} {F : Finset (Circle × Circle)} {c : Fin 2 → TorusLine → X.Y}
  (hc : IsCollarPair X F c)

include hc

theorem IsCollarPair.exchange_collar (i : Fin 2) (q : TorusLine) :
    exchange c (c i q) = c (if 0 < q.2 then i.rev else i) q :=
  Injective.extend_apply (f := fun p : Fin 2 × TorusLine => c p.1 p.2)
    (fun _ _ h => Prod.ext (hc.eq_and_eq h).1 (hc.eq_and_eq h).2) _ _ (i, q)

omit hc in
/-- Off the collars nothing is moved. -/
theorem exchange_of_notMem {Y : Type} {c : Fin 2 → TorusLine → Y} {y : Y}
    (hy : y ∉ ⋃ i, range (c i)) : exchange c y = y :=
  extend_apply' _ _ _ fun ⟨p, hp⟩ => hy (mem_iUnion.2 ⟨p.1, p.2, hp⟩)

theorem IsCollarPair.exchange_exchange (y : X.Y) : exchange c (exchange c y) = y := by
  by_cases hy : y ∈ ⋃ i, range (c i)
  · obtain ⟨i, q, rfl⟩ := mem_iUnion.1 hy
    rw [hc.exchange_collar, hc.exchange_collar]
    split_ifs
    · rw [Fin.rev_rev]
    · rfl
  · rw [exchange_of_notMem hy, exchange_of_notMem hy]

/-- A subset that meets both collars in the same way is kept. -/
theorem IsCollarPair.exchange_mem_iff {S : Set X.Y} (hS : ∀ i j q, c i q ∈ S → c j q ∈ S)
    (y : X.Y) : exchange c y ∈ S ↔ y ∈ S := by
  by_cases hy : y ∈ ⋃ i, range (c i)
  · obtain ⟨i, q, rfl⟩ := mem_iUnion.1 hy
    rw [hc.exchange_collar]
    exact ⟨hS _ _ _, hS _ _ _⟩
  · rw [exchange_of_notMem hy]

/-- A point of a collar at height zero is on the tori and the others are not. -/
theorem IsCollarPair.collar_mem_coreTori_iff (i : Fin 2) (q : TorusLine) :
    c i q ∈ coreTori c ↔ q.2 = 0 :=
  ⟨fun h => not_not.1 fun hq => hc.notMem_coreTori i q.1 hq h,
    fun h => mem_iUnion.2 ⟨i, q.1, congrArg (c i) (Prod.ext rfl h.symm)⟩⟩

/-- Near a point off the tori the exchange carries a collar to a collar. -/
theorem IsCollarPair.eventually_exchange (i : Fin 2) {q : TorusLine} (hq : q.2 ≠ 0) :
    ∀ᶠ r in 𝓝 q, exchange c (c i r) = c (if 0 < q.2 then i.rev else i) r := by
  rcases hq.lt_or_gt with h | h
  · filter_upwards [continuous_snd.continuousAt.eventually_lt_const h] with r hr
    rw [hc.exchange_collar, if_neg hr.not_gt, if_neg h.not_gt]
  · filter_upwards [continuous_snd.continuousAt.eventually_const_lt h] with r hr
    rw [hc.exchange_collar, if_pos hr, if_pos h]

/-- Off the tori the exchange is a local diffeomorphism of the collars. -/
theorem IsCollarPair.isLocalDiffeomorphAt_exchange (i : Fin 2) {q : TorusLine} (hq : q.2 ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (exchange c) (c i q) :=
  isLocalDiffeomorphAt_of_eventually_comp_eq (hc.isLocalDiffeomorph i q)
    (hc.isLocalDiffeomorph _ q) (hc.eventually_exchange i hq)

/-- Off the tori the exchange preserves the orientation of the collars. -/
theorem IsCollarPair.preservesAt_exchange (i : Fin 2) {q : TorusLine} (hq : q.2 ≠ 0) :
    X.orientation.PreservesAt X.orientation (exchange c) (c i q) := by
  obtain ⟨x, rfl⟩ : ∃ x, torusCoord x = q := by
    obtain ⟨u, hu⟩ := Circle.exp_surjective q.1.1
    obtain ⟨v, hv⟩ := Circle.exp_surjective q.1.2
    exact ⟨WithLp.toLp 2 ![u, v, q.2], Prod.ext (Prod.ext hu hv) rfl⟩
  refine ((hc.1 i).2.2.1.preservesAt x).of_comp_right
    (((hc.1 (if 0 < (torusCoord x).2 then i.rev else i)).2.2.1.preservesAt x).congr_of_eventuallyEq
      ((isLocalDiffeomorph_torusCoord x).contMDiffAt.continuousAt.eventually
        ((hc.eventually_exchange i hq).mono fun r hr => hr.symm)))
    ((hc.isLocalDiffeomorphAt_exchange i hq).mdifferentiableAt (by simp))
    (((isLocalDiffeomorph_torusCoord x).comp _ _
      (hc.isLocalDiffeomorph i _)).mdifferentiableAt (by simp))

/-- The data of the regluing: the complement of the tori is glued to the collars by the exchange of
the positive sides. -/
def IsCollarPair.regluing : Regluing X.Y where
  U := ⟨(coreTori c)ᶜ, hc.isClosed_coreTori.isOpen_compl⟩
  Z := ⟨⋃ i, range (c i), isOpen_iUnion fun i => (hc.1 i).1.isOpen_range⟩
  σ := exchange c
  τ := exchange c
  cover y := by
    by_cases h : y ∈ coreTori c
    · obtain ⟨i, p, hp⟩ := mem_iUnion.1 h
      exact Or.inr (mem_iUnion.2 ⟨i, (p, 0), hp⟩)
    · exact Or.inl h
  τ_σ := hc.exchange_exchange
  σ_τ := hc.exchange_exchange
  σ_mem y hU hZ := by
    obtain ⟨i, q, rfl⟩ := mem_iUnion.1 hZ
    rw [hc.exchange_collar]
    exact ⟨fun h => hU ((hc.collar_mem_coreTori_iff i q).2 ((hc.collar_mem_coreTori_iff _ q).1 h)),
      mem_iUnion.2 ⟨_, q, rfl⟩⟩
  σ_of_notMem y h := by
    by_cases hZ : y ∈ ⋃ i, range (c i)
    · obtain ⟨i, q, rfl⟩ := mem_iUnion.1 hZ
      have hq : q.2 = 0 := (hc.collar_mem_coreTori_iff i q).1 (not_not.1 fun hU => h ⟨hU, hZ⟩)
      rw [hc.exchange_collar, if_neg hq.not_gt]
    · exact exchange_of_notMem hZ
  continuousOn_σ := by
    rintro y ⟨hU, hZ⟩
    obtain ⟨i, q, rfl⟩ := mem_iUnion.1 hZ
    exact (hc.isLocalDiffeomorphAt_exchange i fun hq => hU
      ((hc.collar_mem_coreTori_iff i q).2 hq)).contMDiffAt.continuousAt.continuousWithinAt
  continuousOn_τ := by
    rintro y ⟨hU, hZ⟩
    obtain ⟨i, q, rfl⟩ := mem_iUnion.1 hZ
    exact (hc.isLocalDiffeomorphAt_exchange i fun hq => hU
      ((hc.collar_mem_coreTori_iff i q).2 hq)).contMDiffAt.continuousAt.continuousWithinAt

/-! ### The reglued manifold -/

theorem IsCollarPair.isSmooth_regluing : hc.regluing.IsSmooth (𝓡 3) ∞ := by
  have h (y : X.Y) (hU : y ∈ hc.regluing.U) (hZ : y ∈ hc.regluing.Z) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (exchange c) y := by
    obtain ⟨i, q, rfl⟩ := mem_iUnion.1 hZ
    exact (hc.isLocalDiffeomorphAt_exchange i fun hq => hU
      ((hc.collar_mem_coreTori_iff i q).2 hq)).contMDiffAt
  exact ⟨h, h⟩

/-- The part of the collars up to height one. -/
private theorem IsCollarPair.isCompact_thick : IsCompact (⋃ i, c i '' (univ ×ˢ Icc (-1) 1)) :=
  isCompact_iUnion fun i => (isCompact_univ.prod isCompact_Icc).image (hc.1 i).1.continuous

private theorem IsCollarPair.isOpen_thin : IsOpen (⋃ i, c i '' (univ ×ˢ Ioo (-1) 1)) :=
  isOpen_iUnion fun i => (hc.1 i).1.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)

theorem IsCollarPair.t2Space_regluing : T2Space hc.regluing.Space := by
  refine hc.regluing.t2Space fun a b _ ha _ hb => ⟨(⋃ i, c i '' (univ ×ˢ Icc (-1) 1))ᶜ,
    ⋃ i, c i '' (univ ×ˢ Ioo (-1) 1), hc.isCompact_thick.isClosed.isOpen_compl, hc.isOpen_thin,
    fun h => ha ?_, ?_, fun y hy _ _ h => h ?_⟩
  · obtain ⟨i, q, -, hq⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨i, q, hq⟩
  · obtain ⟨i, p, hp⟩ := mem_iUnion.1 (not_not.1 hb)
    exact mem_iUnion.2 ⟨i, (p, 0), ⟨mem_univ _, by norm_num, by norm_num⟩, hp⟩
  · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨_, q, ⟨hq.1, hq.2.1.le, hq.2.2.le⟩, (hc.exchange_collar i q).symm⟩

theorem IsCollarPair.compactSpace_regluing : CompactSpace hc.regluing.Space := by
  refine hc.regluing.compactSpace hc.isOpen_thin.isClosed_compl.isCompact hc.isCompact_thick
    (fun y hy h => hy ?_) (fun y hy => ?_) fun y => ?_
  · obtain ⟨i, p, hp⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨i, (p, 0), ⟨mem_univ _, by norm_num, by norm_num⟩, hp⟩
  · obtain ⟨i, q, -, hq⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨i, q, hq⟩
  · by_cases hy : y ∈ ⋃ i, c i '' (univ ×ˢ Ioo (-1) 1)
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hy
      exact Or.inr (mem_iUnion.2
        ⟨_, q, ⟨hq.1, hq.2.1.le, hq.2.2.le⟩, (hc.exchange_collar i q).symm⟩)
    · exact Or.inl hy

/-- **Excision along collared tori.**  Two collared tori which `ω` crosses in the same odd number of
points are the tori of an excision. -/
theorem IsCollarPair.exists_torusExcision (hF : Odd F.card) :
    ∃ (X' : TwistedLink) (D : TorusExcision X X'), D.feet = F ∧ D.collar = c := by
  let R := hc.regluing
  have hR : R.IsSmooth (𝓡 3) ∞ := hc.isSmooth_regluing
  have : IsManifold (𝓡 3) ∞ R.Space := Regluing.isManifold hR
  have := hc.t2Space_regluing
  have := hc.compactSpace_regluing
  -- the two parts of the new manifold
  let cut : X.Y → R.Space := Regluing.Space.mk
  let join : X.Y → R.Space := fun y => ⟨exchange c y⟩
  have hproj := Regluing.isLocalDiffeomorph_proj hR
  have hcut : ∀ y ∈ R.U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ cut y := fun y hy =>
    isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorph_subtype_val R.U ⟨y, hy⟩)
      ((isLocalDiffeomorphAt_inl (⟨y, hy⟩ : R.U)).comp _ _ (hproj _))
  have hjoin : ∀ y ∈ R.Z, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ join y := fun y hy =>
    isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorph_subtype_val R.Z ⟨y, hy⟩)
      ((isLocalDiffeomorphAt_inr (⟨y, hy⟩ : R.Z)).comp _ _ (hproj _))
  have hR1 : R.IsSmooth (𝓡 3) 1 := ⟨fun y hU hZ => (hR.1 y hU hZ).of_le (by simp),
    fun y hU hZ => (hR.2 y hU hZ).of_le (by simp)⟩
  obtain ⟨o, hoU, hoZ⟩ := Regluing.exists_orientation hR1 X.orientation fun y hU hZ => by
    obtain ⟨i, q, rfl⟩ := mem_iUnion.1 hZ
    exact hc.preservesAt_exchange i fun hq => hU ((hc.collar_mem_coreTori_iff i q).2 hq)
  have hval (W : TopologicalSpace.Opens X.Y) (y : W) :
      MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : W → X.Y) y :=
    contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
  have hocut : ∀ y ∈ R.U, X.orientation.PreservesAt o cut y := fun y hy =>
    (X.orientation.restrictOpens_preserves R.U ⟨y, hy⟩).of_comp_right (hoU ⟨y, hy⟩)
      ((hcut y hy).mdifferentiableAt (by simp)) (hval _ _)
  have hojoin : ∀ y ∈ R.Z, X.orientation.PreservesAt o join y := fun y hy =>
    (X.orientation.restrictOpens_preserves R.Z ⟨y, hy⟩).of_comp_right (hoZ ⟨y, hy⟩)
      ((hjoin y hy).mdifferentiableAt (by simp)) (hval _ _)
  -- the link and the 1-manifold are kept by the exchange
  have hK (y : X.Y) : exchange c y ∈ X.link ↔ y ∈ X.link := hc.exchange_mem_iff
    (fun i _ q h => absurd h (disjoint_left.1 (hc.1 i).2.2.2.1 ⟨q, rfl⟩)) y
  have hω (y : X.Y) : exchange c y ∈ X.curve ↔ y ∈ X.curve := hc.exchange_mem_iff
    (fun i j q h => (hc.1 j).2.2.2.2.superset ((hc.1 i).2.2.2.2.subset h)) y
  let K' : Set R.Space := {y | y.val ∈ X.link}
  let ω' : Set R.Space := {y | y.val ∈ X.curve}
  have hKU : X.link ⊆ R.U := fun y hy => hc.notMem_coreTori_of_mem_link hy
  have hK' : InstantonFloer.IsSmoothLink K' := by
    obtain ⟨n, e, he, hd, hU⟩ := X.isSmoothLink
    have heU (i z) : e i z ∈ R.U := hKU (hU.subset (mem_iUnion.2 ⟨i, z, rfl⟩))
    refine ⟨n, fun i z => cut (e i z), fun i => ?_, fun i j hij => disjoint_left.2 ?_, ?_⟩
    · refine isSmoothEmbedding_of_injective_mfderiv (by simp)
        (fun z => (hcut _ (heU i z)).contMDiffAt.comp z ((he i).contMDiff z))
        (fun a b h => (he i).isEmbedding.injective (congrArg Regluing.Space.val h)) fun z => ?_
      have h1 : mfderiv (𝓡 1) (𝓡 3) (cut ∘ e i) z =
          (mfderiv (𝓡 3) (𝓡 3) cut (e i z)).comp (mfderiv (𝓡 1) (𝓡 3) (e i) z) :=
        mfderiv_comp z ((hcut _ (heU i z)).mdifferentiableAt (by simp))
          (((he i).contMDiff z).mdifferentiableAt (by simp))
      show Injective (mfderiv (𝓡 1) (𝓡 3) (cut ∘ e i) z)
      rw [h1]
      exact ((hcut _ (heU i z)).mfderivToContinuousLinearEquiv (by simp)).injective.comp
        (((he i).isImmersion.isImmersionAt z).injective_mfderiv (by simp))
    · rintro _ ⟨z, rfl⟩ ⟨z', h⟩
      exact disjoint_left.1 (hd hij) ⟨z, rfl⟩ ⟨z', congrArg Regluing.Space.val h⟩
    · ext ⟨y⟩
      show _ ↔ y ∈ X.link
      rw [← hU, mem_iUnion, mem_iUnion]
      exact exists_congr fun i => exists_congr fun z =>
        ⟨congrArg Regluing.Space.val, congrArg Regluing.Space.mk⟩
  -- every point of the new manifold comes from one of the parts
  have hpt (y' : R.Space) : ∃ (f : X.Y → R.Space) (y : X.Y), f y = y' ∧
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y ∧ (∀ q, f q ∈ K' ↔ q ∈ X.link) ∧
        ∀ q, f q ∈ ω' ↔ q ∈ X.curve := by
    obtain ⟨y⟩ := y'
    by_cases hy : y ∈ R.U
    · exact ⟨cut, y, rfl, hcut y hy, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    · exact ⟨join, y, congrArg Regluing.Space.mk (R.σ_of_notMem y fun h => hy h.1),
        hjoin y ((R.cover y).resolve_left hy), hK, hω⟩
  have hω' : InstantonFloer.IsLinkLocus K' ω' := by
    refine ⟨isOpen_compl_iff.1 (R.isOpen_iff.2 ⟨?_, ?_⟩), fun y' h => ?_, fun y' h => ?_⟩
    · exact X.isLinkLocus.1.isOpen_compl.preimage continuous_subtype_val
    · convert X.isLinkLocus.1.isOpen_compl.preimage
        (continuous_subtype_val : Continuous (Subtype.val : R.Z → X.Y)) using 1
      exact ext fun y => not_congr (hω y)
    · obtain ⟨f, y, rfl, hf, h1, h2⟩ := hpt y'
      exact (exists_chart_of_isLinkLocusAt hf X.isLinkLocus h1 h2).1 h
    · obtain ⟨f, y, rfl, hf, h1, h2⟩ := hpt y'
      exact (exists_chart_of_isLinkLocusAt hf X.isLinkLocus h1 h2).2 h
  let X' : TwistedLink :=
    { Y := R.Space, orientation := o, link := K', curve := ω', isSmoothLink := hK',
      isLinkLocus := hω' }
  let c' : Fin 2 → TorusLine → X'.Y := fun i q => join (c i q)
  have hcZ (i q) : c i q ∈ R.Z := mem_iUnion.2 ⟨i, q, rfl⟩
  have hc'l (i) : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (c' i) := fun q =>
    (hc.isLocalDiffeomorph i q).comp _ _ (hjoin _ (hcZ i q))
  have hc'e {i j q r} (h : c' i q = c' j r) : c i q = c j r :=
    R.σ_injective (congrArg Regluing.Space.val h)
  have hc' : IsCollarPair X' F c' := by
    refine ⟨fun i => ⟨(hc'l i).isLocalHomeomorph.isOpenEmbedding_of_injective fun a b h =>
      (hc.eq_and_eq (hc'e h)).2, (hc'l i).contMDiff, fun q => ?_, ?_, ?_⟩, ?_⟩
    · have h1 := frameSign_mfderiv_of_preservesAt (hojoin _ (hcZ i (torusCoord q))) rfl fun k =>
        mfderiv (𝓡 3) (𝓡 3) (c i ∘ torusCoord) q
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))
      refine (congrArg _ (funext fun k => ?_)).trans (h1.trans ((hc.1 i).2.2.1 q))
      exact DFunLike.congr_fun (mfderiv_comp q ((hjoin _ (hcZ i _)).mdifferentiableAt (by simp))
        (((isLocalDiffeomorph_torusCoord q).comp _ _
          (hc.isLocalDiffeomorph i _)).mdifferentiableAt (by simp))) _
    · refine disjoint_left.2 ?_
      rintro _ ⟨q, rfl⟩ h
      exact disjoint_left.1 (hc.1 i).2.2.2.1 ⟨q, rfl⟩ ((hK _).1 h)
    · exact (ext fun q => hω (c i q)).trans (hc.1 i).2.2.2.2
    · refine disjoint_left.2 ?_
      rintro _ ⟨q, rfl⟩ ⟨r, h⟩
      exact absurd (hc.eq_and_eq (hc'e h)).1 (by decide)
  have hcore (y : X.Y) : cut y ∈ coreTori c' ↔ y ∈ coreTori c := by
    have h0 (i) (p : Circle × Circle) : exchange c (c i (p, 0)) = c i (p, 0) := by
      rw [hc.exchange_collar, if_neg (lt_irrefl 0)]
    rw [coreTori, coreTori, mem_iUnion, mem_iUnion]
    exact exists_congr fun i => exists_congr fun p =>
      ⟨fun h => (h0 i p).symm.trans (congrArg Regluing.Space.val h),
        fun h => congrArg Regluing.Space.mk ((h0 i p).trans h)⟩
  obtain ⟨D, h1, h2, -⟩ := exists_torusExcision_of_cut (X' := X') F c c' cut hF hc hc'
    (fun y hy => ⟨hcut y hy, hocut y hy⟩)
    ⟨fun y hy h => hy ((hcore y).1 h), fun a _ b _ h => congrArg Regluing.Space.val h,
      fun ⟨y⟩ hy => ⟨y, fun h => hy ((hcore y).2 h), rfl⟩⟩
    (fun i p s hs => congrArg Regluing.Space.mk (by rw [hc.exchange_collar, if_neg hs.not_gt]))
    (fun i p s hs => congrArg Regluing.Space.mk (by
      rw [hc.exchange_collar, if_pos hs, Fin.rev_rev]))
    (ext fun ⟨y⟩ => ⟨fun ⟨x, hx, h⟩ => show y ∈ X.link from
      (show x = y from congrArg Regluing.Space.val h) ▸ hx, fun h => ⟨y, h, rfl⟩⟩)
    fun _ _ => Iff.rfl
  exact ⟨X', D, h1, h2⟩

end FarTopology.Excision
