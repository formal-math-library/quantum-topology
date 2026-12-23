/-
Coordinates on the closure of the relative directions.
-/
import Canon.Lemmas.Jacobi.Compactification.Gauge

/-!
# The linear model of a corner

Near a limit of relative directions the vertices fall into clusters, the sets of equal points of
the gauge of the whole set.  The coordinates are those of the anchors of the clusters, for each
cluster of at least two vertices one scale, zero at the limit, and the coordinates of the cluster.
They are given by smooth functions of the directions, with a smooth inverse defined for all real
values of the coordinates near those of the limit.

## Main definitions

* `Jacobi.Compactification.ConeChart`: the coordinates.

## Main results

* `Jacobi.Compactification.nonempty_coneChart`: they exist at every limit.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped ContDiff Classical

noncomputable section

namespace Jacobi.Compactification

open Convergence (Space)

variable {ι : Type} [Fintype ι] {κ : ι → Finset (Fin 3)}

/-- Coordinates about a limit of relative directions. -/
structure ConeChart (κ : ι → Finset (Fin 3)) (A : Finset ι) (a : ι)
    (d₀ : Finset ι → ι → Space) : Type 1 where
  /-- The names of the coordinates. -/
  J : Type
  /-- There are finitely many. -/
  fintype : Fintype J
  /-- One less than the dimension of the configurations relative to the anchor. -/
  card_add_one : @Fintype.card J fintype + 1 = ∑ i ∈ A.erase a, (κ i).card
  /-- The coordinates that are scales. -/
  boundary : Set J
  /-- The coordinates of directions. -/
  g : (Finset ι → ι → Space) → J → ℝ
  /-- The directions of given coordinates. -/
  e : (J → ℝ) → Finset ι → ι → Space
  /-- The gauged configuration of given coordinates. -/
  v : (J → ℝ) → ι → Space
  /-- The directions described. -/
  O : Set (Finset ι → ι → Space)
  /-- The coordinates used. -/
  U : Set (J → ℝ)
  /-- The vertex of the gauge. -/
  top : ι
  /-- The coordinate of the gauge. -/
  face : Fin 3
  /-- The sign of the gauge. -/
  σ : ℝ
  isOpen_O : IsOpen O
  mem_O : d₀ ∈ O
  isOpen_U : IsOpen U
  g_mem_U : ∀ d ∈ O, g d ∈ U
  contDiffOn_g : ContDiffOn ℝ ∞ g O
  contDiffOn_e : ContDiffOn ℝ ∞ e U
  contDiffOn_v : ContDiffOn ℝ ∞ v U
  top_mem : top ∈ A
  congr : ∀ d d', (∀ C ⊆ A, 2 ≤ C.card → d C = d' C) → g d = g d'
  nondegenerate : ∀ w ∈ U, ∀ C ⊆ A, 2 ≤ C.card → ∃ i ∈ C, ∃ j ∈ C, e w C i ≠ e w C j
  of_pos : ∀ w ∈ U, (∀ j ∈ boundary, 0 < w j) →
    Adapted κ A a (v w) ∧ σ * v w top face = 1 ∧ g (e w) = w ∧
      ∀ C ⊆ A, 2 ≤ C.card → e w C = direction C (v w)
  of_mem : ∀ d ∈ O ∩ relativeDirections κ A a, (∀ j ∈ boundary, 0 < g d j) ∧
    0 < gaugeScale top face σ a (d A) ∧ ∀ i ∈ A, v (g d) i = gauge top face σ a (d A) i

attribute [local instance] ConeChart.fintype

/-- Coordinates exist about every limit of relative directions. -/
theorem nonempty_coneChart (A : Finset ι) (a : ι) (ha : a ∈ A) (h2 : 2 ≤ A.card)
    (hmin : ∀ i ∈ A, κ a ⊆ κ i) (hchain : ∀ i ∈ A, ∀ j ∈ A, κ i ⊆ κ j ∨ κ j ⊆ κ i)
    (d₀ : Finset ι → ι → Space) (hd₀ : d₀ ∈ closure (relativeDirections κ A a)) :
    Nonempty (ConeChart κ A a d₀) := by
  induction A using Finset.strongInduction generalizing a with
  | _ A ih =>
  obtain ⟨hnorm, hsupp⟩ := closure_relativeDirections_apply ha hd₀ h2
  -- the gauge
  obtain ⟨i₁, hi₁, hne₁⟩ : ∃ i ∈ A, d₀ A i ≠ d₀ A a := by
    obtain ⟨i, hi, j, hj, hij⟩ := hnorm.exists_ne
    by_contra! h
    exact hij ((h i hi).trans (h j hj).symm)
  obtain ⟨face, hface⟩ : ∃ k, (d₀ A i₁ - d₀ A a) k ≠ 0 := by
    by_contra! h
    exact hne₁ (sub_eq_zero.1 (PiLp.ext h))
  -- the anchors of the fibres of the differences
  have hrep : ∀ i ∈ A, ∃ r ∈ A.filter (fun j => d₀ A j = d₀ A i),
      (d₀ A i = d₀ A a → r = a) ∧ ∀ j ∈ A.filter (fun j => d₀ A j = d₀ A i), κ r ⊆ κ j := by
    intro i hi
    by_cases hia : d₀ A i = d₀ A a
    · exact ⟨a, Finset.mem_filter.2 ⟨ha, hia.symm⟩, fun _ => rfl,
        fun j hj => hmin j (Finset.mem_filter.1 hj).1⟩
    · obtain ⟨r, hr, hr'⟩ := (A.filter fun j => d₀ A j = d₀ A i).exists_min_image
        (fun j => (κ j).card) ⟨i, Finset.mem_filter.2 ⟨hi, rfl⟩⟩
      refine ⟨r, hr, fun h => absurd h hia, fun j hj => ?_⟩
      rcases hchain r (Finset.mem_filter.1 hr).1 j (Finset.mem_filter.1 hj).1 with h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (hr' j hj)).ge
  let anc : ι → ι := fun i =>
    if h : ∃ r ∈ A, d₀ A r = d₀ A i ∧ (d₀ A i = d₀ A a → r = a) ∧
      ∀ j ∈ A, d₀ A j = d₀ A i → κ r ⊆ κ j then h.choose else a
  have hanc : ∀ i ∈ A, anc i ∈ A ∧ d₀ A (anc i) = d₀ A i ∧ (d₀ A i = d₀ A a → anc i = a) ∧
      ∀ j ∈ A, d₀ A j = d₀ A i → κ (anc i) ⊆ κ j := by
    intro i hi
    have h : ∃ r ∈ A, d₀ A r = d₀ A i ∧ (d₀ A i = d₀ A a → r = a) ∧
        ∀ j ∈ A, d₀ A j = d₀ A i → κ r ⊆ κ j := by
      obtain ⟨r, hr, hra, hrmin⟩ := hrep i hi
      exact ⟨r, (Finset.mem_filter.1 hr).1, (Finset.mem_filter.1 hr).2, hra,
        fun j hj hji => hrmin j (Finset.mem_filter.2 ⟨hj, hji⟩)⟩
    simp only [anc, dif_pos h]
    exact h.choose_spec
  have hanc_congr : ∀ i j, d₀ A i = d₀ A j → anc i = anc j := fun i j h => by
    simp only [anc]
    simp_rw [h]
  have hanc_self : ∀ i ∈ A, anc (anc i) = anc i := fun i hi => hanc_congr _ _ (hanc i hi).2.1
  have hanc_a : anc a = a := (hanc a ha).2.2.1 rfl
  -- the top
  set top := anc i₁ with htop
  obtain ⟨htopA, htopd, -, -⟩ := hanc i₁ hi₁
  have htoph : anc top = top := hanc_self i₁ hi₁
  have htopne : top ≠ a := fun h => hne₁ (by rw [← htopd, ← htop, h])
  rw [← htop] at htopA htopd
  rw [← htopd] at hface
  have hfaceκ : face ∈ κ top := by
    by_contra h
    exact hface (hsupp top htopA face h)
  set σ : ℝ := if 0 < (d₀ A top - d₀ A a) face then 1 else -1 with hσ
  have hσσ : σ * σ = 1 := by rw [hσ]; split <;> norm_num
  have hscale : 0 < gaugeScale top face σ a (d₀ A) := by
    rw [gaugeScale, hσ]
    split
    · simpa using ‹0 < (d₀ A top - d₀ A a) face›
    · rw [neg_one_mul, neg_pos]
      exact lt_of_le_of_ne (not_lt.1 ‹_›) hface
  -- the clusters
  let F : ι → Finset ι := fun r => A.filter fun j => anc j = r
  have hFA : ∀ r, F r ⊆ A := fun r => Finset.filter_subset _ _
  have hF : ∀ {r j}, j ∈ F r → j ∈ A ∧ anc j = r := fun h => Finset.mem_filter.1 h
  have hFd : ∀ {r i j}, i ∈ F r → j ∈ F r → d₀ A i = d₀ A j := fun hi hj => by
    rw [← (hanc _ (hF hi).1).2.1, ← (hanc _ (hF hj).1).2.1, (hF hi).2, (hF hj).2]
  let R : Finset ι := A.image anc
  have hR : ∀ {r}, r ∈ R → r ∈ A ∧ anc r = r := fun h => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
    exact ⟨(hanc i hi).1, hanc_self i hi⟩
  have hrF : ∀ {r}, r ∈ R → r ∈ F r := fun h => Finset.mem_filter.2 (hR h)
  let Big : Finset ι := R.filter fun r => 2 ≤ (F r).card
  have hBig : ∀ {r}, r ∈ Big → r ∈ R ∧ 2 ≤ (F r).card := fun h => Finset.mem_filter.1 h
  have hss : ∀ r, F r ⊂ A := fun r => by
    refine Finset.ssubset_iff_subset_ne.2 ⟨hFA r, fun h => ?_⟩
    have h1 : anc a = r := (hF (h ▸ ha)).2
    have h3 : anc top = r := (hF (h ▸ htopA)).2
    exact htopne (by rw [← htoph, h3, ← h1, hanc_a])
  have hsubF : ∀ {r}, r ∈ R → ∀ i ∈ F r, κ r ⊆ κ i := fun {r} hr i hi => by
    have h := (hanc r (hR hr).1).2.2.2 i (hFA r hi) (hFd hi (hrF hr))
    rwa [(hR hr).2] at h
  have hsubDir : ∀ {r}, r ∈ R → relativeDirections κ A a ⊆ relativeDirections κ (F r) r :=
    fun hr => relativeDirections_mono (hFA _) (hrF hr) (hsubF hr)
  have hchild : ∀ r : {r // r ∈ Big}, Nonempty (ConeChart κ (F r) r d₀) := fun r =>
    ih (F r) (hss r) r (hrF (hBig r.2).1) (hBig r.2).2 (hsubF (hBig r.2).1)
      (fun i hi j hj => hchain i (hFA _ hi) j (hFA _ hj))
      (closure_mono (hsubDir (hBig r.2).1) hd₀)
  let Ξ : ∀ r : {r // r ∈ Big}, ConeChart κ (F r) r d₀ := fun r => (hchild r).some
  -- the coordinates
  let free : Finset (Σ _ : ι, Fin 3) := ((R.erase a).sigma κ).erase ⟨top, face⟩
  let J : Type := {p // p ∈ free} ⊕ (Σ r : {r // r ∈ Big}, Option (Ξ r).J)
  let pos : Set J := {j | match j with
    | Sum.inl _ => False
    | Sum.inr ⟨_, none⟩ => True
    | Sum.inr ⟨r, some j⟩ => j ∈ (Ξ r).boundary}
  let sub : ∀ r : {r // r ∈ Big}, (J → ℝ) → (Ξ r).J → ℝ := fun r w j => w (Sum.inr ⟨r, some j⟩)
  let gA : (Finset ι → ι → Space) → ι → Space := fun d => gauge top face σ a (d A)
  let g : (Finset ι → ι → Space) → J → ℝ := fun d j => match j with
    | Sum.inl p => gA d p.1.1 p.1.2
    | Sum.inr ⟨r, none⟩ => (Ξ r).σ * (gA d (Ξ r).top - gA d r.1) (Ξ r).face
    | Sum.inr ⟨r, some j⟩ => (Ξ r).g d j
  let base : (J → ℝ) → ι → Space := fun w i => (WithLp.equiv 2 _).symm fun k =>
    if h : (⟨i, k⟩ : Σ _ : ι, Fin 3) ∈ free then w (Sum.inl ⟨_, h⟩)
    else if i = top ∧ k = face then σ else 0
  let v : (J → ℝ) → ι → Space := fun w i => base w (anc i) +
    if h : anc i ∈ Big then (if i = anc i then (0 : Space) else
      w (Sum.inr ⟨⟨anc i, h⟩, none⟩) • (Ξ ⟨anc i, h⟩).v (sub _ w) i) else 0
  let cross : Finset ι → Prop := fun C => ∃ i ∈ C, ∃ j ∈ C, anc i ≠ anc j
  let e : (J → ℝ) → Finset ι → ι → Space := fun w C =>
    if C ⊆ A ∧ 2 ≤ C.card then
      (if cross C then direction C (v w) else
        if h : ∃ r : {r // r ∈ Big}, C ⊆ F r then (Ξ h.choose).e (sub _ w) C else d₀ C)
    else d₀ C
  -- non-crossing sets lie in one big cluster
  have hfib : ∀ {C : Finset ι}, C ⊆ A → 2 ≤ C.card → ¬cross C →
      ∃ r : {r // r ∈ Big}, C ⊆ F r := by
    intro C hC hC2 hx
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (by omega : 0 < C.card)
    have hsub : C ⊆ F (anc c) := fun i hi => Finset.mem_filter.2
      ⟨hC hi, by_contra fun h => hx ⟨i, hi, c, hc, h⟩⟩
    exact ⟨⟨anc c, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (hC hc),
      hC2.trans (Finset.card_le_card hsub)⟩⟩, hsub⟩
  -- the coordinates of the limit
  let U : Set (J → ℝ) := {w | (∀ r, sub r w ∈ (Ξ r).U)} ∩
    {w | (∀ r, sub r w ∈ (Ξ r).U) ∧ ∀ i ∈ A, ∀ j ∈ A, anc i ≠ anc j → v w i ≠ v w j}
  have hsubc : ∀ r, ContDiff ℝ ∞ (sub r) := fun r =>
    contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _
  have hS : IsOpen {w : J → ℝ | ∀ r, sub r w ∈ (Ξ r).U} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun r => (Ξ r).isOpen_U.preimage (hsubc r).continuous
  have hbase : ∀ i, ContDiff ℝ ∞ fun w => base w i := fun i => by
    refine contDiff_euclidean.2 fun k => ?_
    simp only [base, WithLp.equiv_symm_apply, PiLp.toLp_apply]
    split
    · exact contDiff_apply ℝ ℝ _
    · exact contDiff_const
  have hv : ContDiffOn ℝ ∞ v {w | ∀ r, sub r w ∈ (Ξ r).U} := by
    refine contDiffOn_pi.2 fun i => (hbase _).contDiffOn.add ?_
    by_cases h : anc i ∈ Big
    · simp only [dif_pos h]
      by_cases hi : i = anc i
      · simp only [if_pos hi]
        exact contDiffOn_const
      · simp only [if_neg hi]
        exact (contDiff_apply ℝ ℝ _).contDiffOn.smul
          (((contDiff_apply ℝ Space i).comp_contDiffOn (Ξ _).contDiffOn_v).comp
            (hsubc _).contDiffOn fun w hw => hw _)
    · simp only [dif_neg h]
      exact contDiffOn_const
  have hUo : IsOpen U := by
    refine hS.inter ?_
    have : {w : J → ℝ | (∀ r, sub r w ∈ (Ξ r).U) ∧
        ∀ i ∈ A, ∀ j ∈ A, anc i ≠ anc j → v w i ≠ v w j} =
        {w | ∀ r, sub r w ∈ (Ξ r).U} ∩ v ⁻¹' {x | ∀ i ∈ A, ∀ j ∈ A, anc i ≠ anc j → x i ≠ x j} :=
      rfl
    rw [this]
    refine hv.continuousOn.isOpen_inter_preimage hS ?_
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
        isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  have hUsub : ∀ w ∈ U, ∀ r, sub r w ∈ (Ξ r).U := fun w hw => hw.1
  let O₁ : Set (Finset ι → ι → Space) :=
    {d | 0 < gaugeScale top face σ a (d A)} ∩ ⋂ r, (Ξ r).O
  have hgs : ContDiff ℝ ∞ fun d : Finset ι → ι → Space => gaugeScale top face σ a (d A) :=
    contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) face).contDiff.comp
      (((contDiff_apply ℝ Space top).comp (contDiff_apply ℝ (ι → Space) A)).sub
        ((contDiff_apply ℝ Space a).comp (contDiff_apply ℝ (ι → Space) A))))
  have hO₁ : IsOpen O₁ := (isOpen_lt continuous_const hgs.continuous).inter
    (isOpen_iInter_of_finite fun r => (Ξ r).isOpen_O)
  have hgAc : ∀ i, ContDiffOn ℝ ∞ (fun d => gA d i) O₁ := fun i => by
    exact (hgs.contDiffOn.inv fun d hd => hd.1.ne').smul
      (((contDiff_apply ℝ Space i).comp (contDiff_apply ℝ (ι → Space) A)).sub
        ((contDiff_apply ℝ Space a).comp (contDiff_apply ℝ (ι → Space) A))).contDiffOn
  have hgc : ContDiffOn ℝ ∞ g O₁ := by
    refine contDiffOn_pi.2 fun j => ?_
    rcases j with p | ⟨r, _ | j⟩
    · exact (EuclideanSpace.proj (𝕜 := ℝ) _).contDiff.comp_contDiffOn (hgAc _)
    · exact contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (Ξ r).face).contDiff.comp_contDiffOn
        ((hgAc (Ξ r).top).sub (hgAc r.1)))
    · exact ((contDiff_apply ℝ ℝ j).comp_contDiffOn (Ξ r).contDiffOn_g).mono fun d hd =>
        mem_iInter.1 hd.2 r
  let O : Set (Finset ι → ι → Space) := O₁ ∩ g ⁻¹' U
  have hOo : IsOpen O := hgc.continuousOn.isOpen_inter_preimage hO₁ hUo
  -- the anchors carry the free coordinates
  have hbase_g : ∀ d, 0 < gaugeScale top face σ a (d A) →
      (∀ i ∈ A, ∀ k, k ∉ κ i → (d A i - d A a) k = 0) →
      ∀ r ∈ R, base (g d) r = gA d r := fun d hd hdsupp r hr => by
    refine PiLp.ext fun k => ?_
    simp only [base, WithLp.equiv_symm_apply, PiLp.toLp_apply]
    split
    · rfl
    · rename_i hnf
      by_cases hr' : r = top ∧ k = face
      · rw [if_pos hr']
        obtain ⟨rfl, rfl⟩ := hr'
        exact (gauge_top_face hσσ hd.ne').symm
      · rw [if_neg hr']
        simp only [free, Finset.mem_erase, Finset.mem_sigma, not_and, ne_eq] at hnf
        by_cases hra : r = a
        · simp only [hra, gA, gauge_anchor, PiLp.zero_apply]
        · have hk : k ∉ κ r := hnf (fun h => hr' ⟨congrArg Sigma.fst h, eq_of_heq
            (by cases h; rfl)⟩) ⟨hra, hr⟩
          simp only [gA, gauge, PiLp.smul_apply, hdsupp r (hR hr).1 k hk, smul_zero]
  have hg₀ : g d₀ ∈ U := by
    have hsub₀ : ∀ r, sub r (g d₀) ∈ (Ξ r).U := fun r => (Ξ r).g_mem_U d₀ (Ξ r).mem_O
    refine ⟨hsub₀, hsub₀, fun i hi j hj hij => ?_⟩
    have hv₀ : ∀ i ∈ A, v (g d₀) i = gA d₀ i := fun i hi => by
      have hb := hbase_g d₀ hscale hsupp (anc i) (Finset.mem_image_of_mem _ hi)
      have he : gA d₀ (anc i) = gA d₀ i := by simp only [gA, gauge, (hanc i hi).2.1]
      simp only [v, hb, he]
      split
      · rename_i hB
        split
        · rw [add_zero]
        · have h0 : g d₀ (Sum.inr ⟨⟨anc i, hB⟩, none⟩) = 0 := by
            have hd : d₀ A (Ξ ⟨anc i, hB⟩).top = d₀ A (anc i) :=
              hFd (Ξ ⟨anc i, hB⟩).top_mem (hrF (hBig hB).1)
            simp [g, gA, gauge, hd]
          rw [h0, zero_smul, add_zero]
      · rw [add_zero]
    rw [hv₀ i hi, hv₀ j hj]
    intro h
    simp only [gA, gauge] at h
    exact hij (hanc_congr _ _ (sub_left_inj.1
      (smul_right_injective _ (inv_ne_zero hscale.ne') h)))
  -- smoothness of the directions
  have he : ContDiffOn ℝ ∞ e U := by
    refine contDiffOn_pi.2 fun C => ?_
    simp only [e]
    split
    · rename_i hC
      split
      · rename_i hx
        intro w hw
        obtain ⟨i, hi, j, hj, hij⟩ := hx
        exact ((contDiffAt_direction
          ⟨i, hi, j, hj, hw.2.2 i (hC.1 hi) j (hC.1 hj) hij⟩).comp_contDiffWithinAt
          w ((hv.mono fun w hw => hw.1) w hw))
      · split
        · exact ((contDiff_apply ℝ (ι → Space) C).comp_contDiffOn (Ξ _).contDiffOn_e).comp
            (hsubc _).contDiffOn fun w hw => hw.1 _
        · exact contDiffOn_const
    · exact contDiffOn_const
  refine ⟨{
    J := J
    fintype := inferInstance
    card_add_one := ?_
    boundary := pos
    g := g
    e := e
    v := v
    O := O
    U := U
    top := top
    face := face
    σ := σ
    isOpen_O := hOo
    mem_O := ⟨⟨hscale, mem_iInter.2 fun r => (Ξ r).mem_O⟩, hg₀⟩
    isOpen_U := hUo
    g_mem_U := fun d hd => hd.2
    contDiffOn_g := hgc.mono inter_subset_left
    contDiffOn_e := he
    contDiffOn_v := hv.mono fun w hw => hw.1
    top_mem := htopA
    congr := ?_
    nondegenerate := ?_
    of_pos := ?_
    of_mem := ?_ }⟩
  · -- the number of coordinates
    have hsplit : ∀ r ∈ R, ∑ i ∈ F r \ {a}, (κ i).card =
        (if r = a then 0 else (κ r).card) + ∑ i ∈ (F r).erase r, (κ i).card := fun r hr => by
      have hFerase : (F r).erase r \ {a} = (F r).erase r := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem]
        intro h
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 h
        exact hne (by rw [← (hF hmem).2, hanc_a])
      by_cases hra : r = a
      · rw [if_pos hra, zero_add, hra, Finset.sdiff_singleton_eq_erase]
      · rw [if_neg hra, ← Finset.add_sum_erase (F r \ {a}) _
          (Finset.mem_sdiff.2 ⟨hrF hr, by simpa using hra⟩), Finset.sdiff_singleton_eq_erase,
          Finset.erase_right_comm, ← Finset.sdiff_singleton_eq_erase, hFerase]
    have htot : ∑ i ∈ A.erase a, (κ i).card =
        ∑ r ∈ R, (if r = a then 0 else (κ r).card) + ∑ r ∈ R, ∑ i ∈ (F r).erase r, (κ i).card := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl hsplit,
        ← Finset.sum_fiberwise_of_maps_to (g := anc) (t := R) fun i hi =>
          Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hi)]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp [F, and_comm, and_assoc]
    have hfree : free.card + 1 = ∑ r ∈ R, (if r = a then 0 else (κ r).card) := by
      rw [Finset.card_erase_add_one (Finset.mem_sigma.2 ⟨Finset.mem_erase.2 ⟨htopne,
        Finset.mem_image.2 ⟨top, htopA, htoph⟩⟩, hfaceκ⟩), Finset.card_sigma,
        ← Finset.filter_ne' R a, Finset.sum_filter]
      exact Finset.sum_congr rfl fun r _ => by split_ifs <;> simp_all
    have hbig : ∑ r : {r // r ∈ Big}, (@Fintype.card (Ξ r).J (Ξ r).fintype + 1) =
        ∑ r ∈ R, ∑ i ∈ (F r).erase r, (κ i).card := by
      rw [Finset.sum_congr rfl fun r _ => (Ξ r).card_add_one,
        Finset.sum_coe_sort Big fun r => ∑ i ∈ (F r).erase r, (κ i).card]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnB => ?_
      rw [Finset.sum_eq_zero]
      intro i hi
      exfalso
      refine hnB (Finset.mem_filter.2 ⟨hr, Finset.one_lt_card.2
        ⟨i, Finset.mem_of_mem_erase hi, r, hrF hr, (Finset.mem_erase.1 hi).1⟩⟩)
    rw [htot, ← hfree, ← hbig, Fintype.card_sum, Fintype.card_coe, Fintype.card_sigma]
    simp only [Fintype.card_option]
    ring
  · intro d d' h
    have hA : d A = d' A := h A subset_rfl h2
    funext j
    rcases j with p | ⟨r, _ | j⟩
    · simp only [g, gA, hA]
    · simp only [g, gA, hA]
    · exact congrFun ((Ξ r).congr d d' fun C hC hC2 => h C (hC.trans (hFA _)) hC2) j
  · intro w hw C hC hC2
    simp only [e, if_pos (And.intro hC hC2)]
    split
    · rename_i hx
      obtain ⟨i, hi, j, hj, hij⟩ := hx
      exact direction_ne ⟨i, hi, j, hj, hw.2.2 i (hC hi) j (hC hj) hij⟩
    · rename_i hx
      rw [dif_pos (hfib hC hC2 hx)]
      exact (Ξ _).nondegenerate _ (hw.1 _) C (hfib hC hC2 hx).choose_spec hC2
  · intro w hw hpos
    have hchildw := fun r : {r // r ∈ Big} =>
      (Ξ r).of_pos _ (hw.1 r) fun j hj => hpos (Sum.inr ⟨r, some j⟩) hj
    have hvF : ∀ (r : {r // r ∈ Big}), ∀ i ∈ F r,
        v w i = base w r + w (Sum.inr ⟨r, none⟩) • (Ξ r).v (sub r w) i := by
      rintro ⟨r, hr⟩ i hi
      obtain ⟨-, rfl⟩ := hF hi
      simp only [v, dif_pos hr]
      split
      · rename_i hia
        have h0 : (Ξ ⟨anc i, hr⟩).v (sub ⟨anc i, hr⟩ w) i = 0 :=
          (congrArg ((Ξ ⟨anc i, hr⟩).v (sub _ w)) hia).trans (hchildw ⟨anc i, hr⟩).1.anchor
        rw [h0, smul_zero]
      · rfl
    have hvR : ∀ r ∈ R, v w r = base w r := fun r hr => by
      simp only [v, (hR hr).2]
      split <;> simp
    have hva : v w a = 0 := by
      rw [hvR a (Finset.mem_image.2 ⟨a, ha, hanc_a⟩)]
      refine PiLp.ext fun k => ?_
      simp [base, free, Ne.symm htopne]
    have hvtop : σ * v w top face = 1 := by
      rw [hvR top (Finset.mem_image.2 ⟨top, htopA, htoph⟩)]
      simp [base, free, hσσ]
    have hinj : InjOn (v w) A := by
      intro i hi j hj hij
      by_cases h : anc i = anc j
      · by_contra hne
        have hmem : ∀ l ∈ ({i, j} : Finset ι), l ∈ F (anc i) := by
          simp [F, Finset.mem_filter, h, show i ∈ A from hi, show j ∈ A from hj]
        have hr : anc i ∈ Big := Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hi,
          Finset.one_lt_card.2 ⟨i, hmem i (by simp), j, hmem j (by simp), hne⟩⟩
        rw [hvF ⟨_, hr⟩ i (hmem i (by simp)), hvF ⟨_, hr⟩ j (hmem j (by simp)),
          add_right_inj] at hij
        exact hne ((hchildw ⟨_, hr⟩).1.injOn (hmem i (by simp)) (hmem j (by simp))
          (smul_right_injective _ (hpos (Sum.inr ⟨⟨_, hr⟩, none⟩) trivial).ne' hij))
      · exact absurd hij (hw.2.2 i hi j hj h)
    have hsuppv : ∀ i ∈ A, ∀ k, k ∉ κ i → v w i k = 0 := by
      intro i hi k hk
      have hbase0 : base w (anc i) k = 0 := by
        have hk' : k ∉ κ (anc i) := fun h => hk ((hanc i hi).2.2.2 i hi rfl h)
        simp only [base, WithLp.equiv_symm_apply, PiLp.toLp_apply]
        rw [dif_neg (by simp [free, hk']), if_neg]
        rintro ⟨h1, rfl⟩
        exact hk' (h1 ▸ hfaceκ)
      simp only [v, PiLp.add_apply, hbase0, zero_add]
      split
      · rename_i hr
        split
        · rfl
        · rw [PiLp.smul_apply, (hchildw ⟨_, hr⟩).1.support i
            (Finset.mem_filter.2 ⟨hi, rfl⟩) k hk, smul_zero]
      · rfl
    have hdirF : ∀ (r : {r // r ∈ Big}), ∀ C ⊆ F r.1, direction C ((Ξ r).v (sub r w)) =
        direction C (v w) := fun r C hC =>
      (direction_eq_of_sub (hpos (Sum.inr ⟨r, none⟩) trivial) fun i hi j hj => by
        rw [hvF r i (hC hi), hvF r j (hC hj), add_sub_add_left_eq_sub, smul_sub]).symm
    have hecross : ∀ C ⊆ A, 2 ≤ C.card → e w C = direction C (v w) := by
      intro C hC hC2
      simp only [e, if_pos (And.intro hC hC2)]
      split
      · rfl
      · rename_i hx
        rw [dif_pos (hfib hC hC2 hx), (hchildw _).2.2.2 C (hfib hC hC2 hx).choose_spec hC2,
          hdirF _ C (hfib hC hC2 hx).choose_spec]
    refine ⟨⟨hva, hinj, hsuppv⟩, hvtop, ?_, hecross⟩
    have hga : ∀ i ∈ A, gA (e w) i = v w i := fun i hi => by
      have hs := spread_pos (A := A) (x := v w)
        ⟨top, htopA, a, ha, fun h => htopne (hinj htopA ha h)⟩
      simp only [gA, hecross A subset_rfl h2]
      rw [gauge_eq_of_sub (y := v w) (inv_ne_zero hs.ne') (direction_sub htopA ha)
        (direction_sub hi ha), gauge_of_normal hva hvtop]
    funext j
    rcases j with ⟨⟨r, k⟩, hp⟩ | ⟨r, _ | j⟩
    · have hr : r ∈ R := Finset.mem_of_mem_erase
        (Finset.mem_sigma.1 (Finset.mem_of_mem_erase hp)).1
      simp only [g, hga r (hR hr).1, hvR r hr, base, WithLp.equiv_symm_apply, PiLp.toLp_apply]
      rw [dif_pos hp]
    · have hr := hrF (hBig r.2).1
      simp only [g, hga _ (hFA _ (Ξ r).top_mem), hga _ (hFA _ hr)]
      rw [hvF r _ (Ξ r).top_mem, hvF r _ hr, (hchildw r).1.anchor, smul_zero, add_zero,
        add_sub_cancel_left, PiLp.smul_apply, smul_eq_mul, mul_left_comm, (hchildw r).2.1, mul_one]
    · simp only [g]
      rw [(Ξ r).congr (e w) ((Ξ r).e (sub r w)) fun C hC hC2 => by
        rw [hecross C (hC.trans (hFA _)) hC2, (hchildw r).2.2.2 C hC hC2, hdirF r C hC],
        (hchildw r).2.2.1]
  · rintro d ⟨hdO, hdP⟩
    obtain ⟨y, hy, hyd⟩ := id hdP
    have hs : 0 < gaugeScale top face σ a (d A) := hdO.1.1
    have hdsupp := (closure_relativeDirections_apply ha (subset_closure hdP) h2).2
    have hchildd := fun r : {r // r ∈ Big} =>
      (Ξ r).of_mem d ⟨mem_iInter.1 hdO.1.2 r, hsubDir (hBig r.2).1 hdP⟩
    -- the gauge of a cluster is proportional to that of the whole
    have hprop : ∀ (r : {r // r ∈ Big}), 0 < g d (Sum.inr ⟨r, none⟩) ∧ ∀ i ∈ F r.1,
        gA d i - gA d r.1 = g d (Sum.inr ⟨r, none⟩) • gauge (Ξ r).top (Ξ r).face (Ξ r).σ r
          (d (F r)) i := by
      intro r
      have hrr := hrF (hBig r.2).1
      have hsF := spread_pos (hy.exists_ne (hFA r.1) (hBig r.2).2)
      have hsA := spread_pos (hy.exists_ne subset_rfl h2)
      set c : ℝ := (gaugeScale top face σ a (d A))⁻¹ * ((spread A y)⁻¹ * spread (F r) y) with hc
      have hkey : ∀ i ∈ F r.1, gA d i - gA d r.1 = c • (d (F r) i - d (F r) r) := fun i hi => by
        simp only [gA, gauge, ← smul_sub, sub_sub_sub_cancel_right, hyd A subset_rfl h2,
          hyd (F r) (hFA _) (hBig r.2).2, direction_sub (hFA _ hi) (hFA _ hrr),
          direction_sub hi hrr, smul_smul, hc]
        congr 1
        field_simp
      have hnone : g d (Sum.inr ⟨r, none⟩) = c * gaugeScale (Ξ r).top (Ξ r).face (Ξ r).σ r
          (d (F r)) := by
        simp only [g, hkey _ (Ξ r).top_mem, gaugeScale, PiLp.smul_apply, smul_eq_mul]
        ring
      refine ⟨hnone ▸ mul_pos (mul_pos (inv_pos.2 hs) (mul_pos (inv_pos.2 hsA) hsF))
        (hchildd r).2.1, fun i hi => ?_⟩
      rw [hnone, gauge, smul_smul, mul_assoc, mul_inv_cancel₀ (hchildd r).2.1.ne', mul_one,
        hkey i hi]
    refine ⟨?_, hs, fun i hi => ?_⟩
    · rintro (p | ⟨r, _ | j⟩) hj
      · exact hj.elim
      · exact (hprop r).1
      · exact (hchildd r).1 j hj
    · change v (g d) i = gA d i
      have hb := hbase_g d hs hdsupp (anc i) (Finset.mem_image_of_mem _ hi)
      simp only [v, hb]
      by_cases h : anc i ∈ Big
      · simp only [dif_pos h]
        by_cases hia : i = anc i
        · rw [if_pos hia, add_zero]
          exact congrArg (gA d) hia.symm
        · rw [if_neg hia, (hchildd ⟨_, h⟩).2.2 i (Finset.mem_filter.2 ⟨hi, rfl⟩),
            ← (hprop ⟨_, h⟩).2 i (Finset.mem_filter.2 ⟨hi, rfl⟩), add_sub_cancel]
      · rw [dif_neg h, add_zero]
        have hia : anc i = i := by
          by_contra hne
          exact h (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hi, Finset.one_lt_card.2
            ⟨i, Finset.mem_filter.2 ⟨hi, rfl⟩, anc i,
              hrF (Finset.mem_image_of_mem _ hi), Ne.symm hne⟩⟩)
        rw [hia]

end Jacobi.Compactification
