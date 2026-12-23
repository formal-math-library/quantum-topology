/-
Families of walls with disjoint collars, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.ThreeManifold.TwoSided
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.Sides
import Canon.Published2.BicollaredFamily
import Mathlib.Topology.PartitionOfUnity

/-!
# Families of walls with collars

In the proofs a family of disjoint connected walls comes with chosen collars that are disjoint and
locally finite; officially every wall only has some bicollar.  The collars of the proofs are, up to
the length of their fibres, official bicollars that are closed, disjoint and locally finite.  The
walls of such a family with collars are an official family in every space.  In paracompact Hausdorff
spaces, so in manifolds and their coverings, the converse holds too: any official bicollars can be
shrunk along their fibres until they are the collars of a family of the proofs.

## Main results

* `Published2.Links.CollaredWalls.exists_collar_eq_iff`: which maps are the collars of a family.
* `Published2.Links.CollaredWalls.isBicollaredFamily`: walls with collars are an official family.
* `Published2.Links.CollaredWalls.exists_collar_eq`: official bicollars shrink to such collars.
* `Published2.Links.CollaredWalls.exists_wall_eq_iff`: the families of walls are the same.
-/

open Function Set Topology

namespace Published2.Links.CollaredWalls

variable {ι X : Type*} [TopologicalSpace X]

/-- The open heights of a collar of width two. -/
theorem exists_heights : ∃ e : ℝ ≃ₜ Ioo (-2 : ℝ) 2, (e 0 : ℝ) = 0 := by
  let e : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  have h0 : (e 0 : ℝ) = 0 := by simp [e, orderIsoIooNegOneOne, Set.codRestrict]
  refine ⟨e.trans
    { toFun t := ⟨2 * t, by constructor <;> linarith [t.2.1, t.2.2]⟩
      invFun t := ⟨t / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩
      left_inv t := Subtype.ext (by simp)
      right_inv t := Subtype.ext (by simp [mul_div_cancel₀])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, ?_⟩
  simp [h0]

/-- A closed collar of width two gives an official bicollar of its middle, with the real line as the
open heights, exactly when its middle is the given set and its inside is open. -/
theorem exists_bicollar_eq_iff (e : ℝ ≃ₜ Ioo (-2 : ℝ) 2) (he : (e 0 : ℝ) = 0) {S : Set X}
    {c : S × Icc (-2 : ℝ) 2 → X} (hc : IsClosedEmbedding c) :
    (∃ B : (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)).Bicollar,
      ∀ x t, B.toFun (x, t) = c (x, ⟨e t, Ioo_subset_Icc_self (e t).2⟩)) ↔
      (∀ x, c (x, ⟨0, by norm_num⟩) = x) ∧ IsOpen (c '' {q | |(q.2 : ℝ)| < 2}) := by
  let φ : ℝ → Icc (-2 : ℝ) 2 := fun t => ⟨e t, Ioo_subset_Icc_self (e t).2⟩
  have hφ : IsEmbedding φ := IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
    (show IsEmbedding (Subtype.val ∘ e) from IsEmbedding.subtypeVal.comp e.isEmbedding)
  have h0 : φ 0 = ⟨0, by norm_num⟩ := Subtype.ext he
  have hr : c '' {q | |(q.2 : ℝ)| < 2} = range (c ∘ Prod.map id φ) := by
    rw [range_comp]
    refine congrArg _ (Subset.antisymm (fun q hq => ?_) ?_)
    · exact ⟨(q.1, e.symm ⟨q.2, abs_lt.1 hq⟩), Prod.ext rfl (Subtype.ext (by simp [φ]))⟩
    · rintro - ⟨q, rfl⟩
      exact abs_lt.2 (e q.2).2
  have hcφ : IsEmbedding (c ∘ Prod.map id φ) := hc.isEmbedding.comp (IsEmbedding.id.prodMap hφ)
  rw [hr]
  refine ⟨fun ⟨B, hB⟩ => ⟨fun x => ?_, ?_⟩, fun h =>
    ⟨⟨⟨_, hcφ.continuous⟩, ⟨hcφ, h.2⟩, fun x => ?_⟩, fun x t => rfl⟩⟩
  · rw [← h0]
    exact (hB x 0).symm.trans (B.zero x)
  · have h : (B.toFun : S × ℝ → X) = c ∘ Prod.map id φ := funext fun q => hB q.1 q.2
    exact h ▸ B.isOpenEmbedding.isOpen_range
  · change c (x, φ 0) = x
    rw [h0, h.1]

/-- **The collars of the proofs are official bicollars**: walls `V` and maps `c` are the walls and
collars of a family of the proofs exactly when `V` is an official family of walls and the maps are
closed embeddings that are, with the real line as their open heights, official bicollars of the
walls, disjoint and locally finite. -/
theorem exists_collar_eq_iff (e : ℝ ≃ₜ Ioo (-2 : ℝ) 2) (he : (e 0 : ℝ) = 0) {V : ι → Set X}
    {c : ∀ i, V i × Icc (-2 : ℝ) 2 → X} :
    (∃ 𝒲 : Canon.CollaredWalls ι X,
      (⟨𝒲.wall, 𝒲.collar⟩ : Σ V : ι → Set X, ∀ i, V i × Icc (-2 : ℝ) 2 → X) = ⟨V, c⟩) ↔
      BicollaredFamily.IsBicollaredFamily V ∧ (∀ i, IsClosedEmbedding (c i)) ∧
      (∀ i, ∃ B : (⟨Subtype.val, continuous_subtype_val⟩ : C(V i, X)).Bicollar,
        ∀ x t, B.toFun (x, t) = c i (x, ⟨e t, Ioo_subset_Icc_self (e t).2⟩)) ∧
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) ∧
      LocallyFinite fun i => range (c i) := by
  constructor
  · rintro ⟨𝒲, h⟩
    cases h
    have hsub : ∀ i, 𝒲.wall i ⊆ range (𝒲.collar i) := fun i x hx => ⟨_, 𝒲.collar_zero i ⟨x, hx⟩⟩
    have hB := fun i => (exists_bicollar_eq_iff e he (𝒲.isClosedEmbedding i)).2
      ⟨𝒲.collar_zero i, 𝒲.isOpen_inside i⟩
    refine ⟨⟨𝒲.locallyFinite.subset hsub, fun i j h => (𝒲.disjoint h).mono (hsub i) (hsub j),
      𝒲.isConnected, fun i => ⟨?_, ⟨(hB i).choose⟩⟩⟩, 𝒲.isClosedEmbedding, hB, 𝒲.disjoint,
      𝒲.locallyFinite⟩
    let a : Icc (-2 : ℝ) 2 := ⟨0, by norm_num⟩
    have h : range (fun x : 𝒲.wall i => (x, a)) = Prod.snd ⁻¹' {a} := by
      ext
      simp [Prod.ext_iff, eq_comm]
    have h' : IsClosedEmbedding fun x : 𝒲.wall i => (x, a) :=
      ⟨isEmbedding_prodMkLeft _, h ▸ isClosed_singleton.preimage continuous_snd⟩
    have e : 𝒲.collar i ∘ (fun x => (x, a)) = Subtype.val := funext (𝒲.collar_zero i)
    change IsClosedEmbedding (Subtype.val : 𝒲.wall i → X)
    exact e ▸ (𝒲.isClosedEmbedding i).comp h'
  · rintro ⟨hV, hc, hB, hd, hf⟩
    have h := fun i => (exists_bicollar_eq_iff e he (hc i)).1 (hB i)
    exact ⟨⟨V, c, hV.isConnected, hc, fun i => (h i).1, fun i => (h i).2, hd, hf⟩, rfl⟩

/-- **The walls of a family with disjoint collars are an official family of walls**, in every
topological space. -/
theorem isBicollaredFamily (𝒲 : Canon.CollaredWalls ι X) :
    BicollaredFamily.IsBicollaredFamily 𝒲.wall := by
  obtain ⟨e, he⟩ := exists_heights
  exact ((exists_collar_eq_iff e he).1 ⟨𝒲, rfl⟩).1

/-- A bicollar of a closed set in a paracompact Hausdorff space, shrunk along its fibres, is a
closed collar of width two in any given neighbourhood. -/
theorem exists_collar [T2Space X] [ParacompactSpace X] {S U : Set X} (hS : IsClosed S)
    (C : (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)).Bicollar) (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ g : C(S, ℝ), (∀ x, 0 < g x) ∧
      IsClosedEmbedding (fun q : S × Icc (-2 : ℝ) 2 => C.toFun (q.1, g q.1 * q.2)) ∧
      IsOpen ((fun q : S × Icc (-2 : ℝ) 2 => C.toFun (q.1, g q.1 * q.2)) '' {q | |(q.2 : ℝ)| < 2}) ∧
      ∀ x, ∀ t : Icc (-2 : ℝ) 2, C.toFun (x, g x * t) ∈ U := by
  have hc : IsClosedEmbedding (Subtype.val : S → X) := hS.isClosedEmbedding_subtypeVal
  have : ParacompactSpace S := hc.paracompactSpace
  have hC := C.isOpenEmbedding
  obtain ⟨G, hG, hSG, hGU⟩ := normal_exists_closure_subset hS (hC.isOpen_range.inter hU)
    fun x hx => ⟨⟨_, C.zero ⟨x, hx⟩⟩, hSU hx⟩
  obtain ⟨f, hf⟩ := ThreeManifold.exists_width (S := S)
    (V := {p | C.toFun (p.1, p.2) ∈ G}) (hG.preimage (by fun_prop)) fun x => by
      change C.toFun (x, 0) ∈ G
      rw [C.zero]
      exact hSG x.2
  have hf0 : ∀ x, f x / 4 ≠ 0 := fun x => (div_pos (hf x).1.1 four_pos).ne'
  let σ : S × ℝ ≃ₜ S × ℝ :=
    { toFun := fun p => (p.1, f p.1 / 4 * p.2)
      invFun := fun p => (p.1, (f p.1 / 4)⁻¹ * p.2)
      left_inv := fun p => Prod.ext rfl (inv_mul_cancel_left₀ (hf0 p.1) p.2)
      right_inv := fun p => Prod.ext rfl (mul_inv_cancel_left₀ (hf0 p.1) p.2)
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_fst.prodMk
        ((Continuous.inv₀ (by fun_prop) fun p => hf0 p.1).mul continuous_snd) }
  let g : S × Icc (-2 : ℝ) 2 → S × ℝ := σ ∘ Prod.map id Subtype.val
  have hg : IsClosedEmbedding g := σ.isClosedEmbedding.comp
    (IsClosedEmbedding.id.prodMap isClosed_Icc.isClosedEmbedding_subtypeVal)
  have hgG : ∀ q, C.toFun (g q) ∈ G := fun q => by
    have h := abs_le.2 q.2.2
    have h' : |f q.1 / 4 * (q.2 : ℝ)| < f q.1 := by
      rw [abs_mul, abs_of_pos (div_pos (hf q.1).1.1 four_pos)]
      nlinarith [(hf q.1).1.1]
    exact (hf q.1).2 ⟨_, abs_le.1 (h'.le.trans (hf q.1).1.2)⟩ h'
  refine ⟨⟨fun x => f x / 4, by fun_prop⟩, fun x => div_pos (hf x).1.1 four_pos,
    ⟨hC.isEmbedding.comp hg.isEmbedding, ?_⟩, ?_, fun x t =>
      (hGU (subset_closure (hgG (x, t)))).2⟩
  · obtain ⟨T, hT, hTg⟩ := hC.isInducing.isClosed_iff.1 hg.isClosed_range
    have h : range (C.toFun ∘ g) = T ∩ closure G := by
      rw [range_comp, ← hTg]
      refine Subset.antisymm ?_ fun y hy => ?_
      · rintro - ⟨p, hp, rfl⟩
        obtain ⟨q, rfl⟩ := hTg.subset hp
        exact ⟨hp, subset_closure (hgG q)⟩
      · obtain ⟨p, rfl⟩ := (hGU hy.2).1
        exact ⟨p, hy.1, rfl⟩
    change IsClosed (range (C.toFun ∘ g))
    exact h ▸ hT.inter isClosed_closure
  · have h : Prod.map id Subtype.val '' {q : S × Icc (-2 : ℝ) 2 | |(q.2 : ℝ)| < 2} =
        {p : S × ℝ | |p.2| < 2} := by
      ext p
      refine ⟨?_, fun hp => ⟨(p.1, ⟨p.2, abs_le.1 (le_of_lt hp)⟩), hp, rfl⟩⟩
      rintro ⟨q, hq, rfl⟩
      exact hq
    change IsOpen (C.toFun ∘ σ ∘ Prod.map id Subtype.val '' _)
    rw [image_comp, image_comp, h]
    exact hC.isOpenMap _ (σ.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const))

/-- **Official bicollars shrink to the collars of the proofs**: in a paracompact Hausdorff space any
bicollars `B` of an official family of walls, shrunk along their fibres by positive continuous
functions, are the collars of a family of the proofs. -/
theorem exists_collar_eq [T2Space X] [ParacompactSpace X] {V : ι → Set X}
    (h : BicollaredFamily.IsBicollaredFamily V)
    (B : ∀ i, (⟨Subtype.val, continuous_subtype_val⟩ : C(V i, X)).Bicollar) :
    ∃ (𝒲 : Canon.CollaredWalls ι X) (g : ∀ i, C(V i, ℝ)), (∀ i x, 0 < g i x) ∧
      (⟨𝒲.wall, 𝒲.collar⟩ : Σ V : ι → Set X, ∀ i, V i × Icc (-2 : ℝ) 2 → X) =
        ⟨V, fun i q => (B i).toFun (q.1, g i q.1 * q.2)⟩ := by
  have hc : ∀ i, IsClosed (V i) := fun i => by
    have h : IsClosedEmbedding (Subtype.val : V i → X) := (h.isTwoSided i).1
    simpa only [Subtype.range_coe] using h.isClosed_range
  let U : ι → Set X := fun i => (⋃ j : {j // j ≠ i}, V j)ᶜ
  have hU : ∀ i, IsOpen (U i) := fun i => ((h.locallyFinite.comp_injective
    Subtype.val_injective).isClosed_iUnion fun j => hc j.1).isOpen_compl
  have hVU : ∀ i j, ∀ x ∈ V i, x ∈ U j ↔ i = j := fun i j x hx => by
    refine ⟨fun hj => by_contra fun hij => hj (mem_iUnion.2 ⟨⟨i, hij⟩, hx⟩), ?_⟩
    rintro rfl hj
    obtain ⟨⟨j, hj⟩, hxj⟩ := mem_iUnion.1 hj
    exact disjoint_left.1 (h.pairwise_disjoint hj) hxj hx
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate (h.locallyFinite.isClosed_iUnion hc) U hU
    (iUnion_mono fun i x hx => (hVU i i x hx).2 rfl)
  have h1 : ∀ i, ∀ x ∈ V i, f i x = 1 := fun i x hx => by
    rw [← f.sum_eq_one (mem_iUnion.2 ⟨i, hx⟩), finsum_eq_single _ i fun j hj => ?_]
    by_contra h0
    exact hj ((hVU i j x hx).1 (hf j (subset_closure h0))).symm
  have h2 : Pairwise fun i j => Disjoint {x | 1 / 2 < f i x} {x | 1 / 2 < f j x} := fun i j hij =>
    disjoint_left.2 fun x (hi : 1 / 2 < f i x) (hj : 1 / 2 < f j x) => by
      have hs := f.sum_le_one x
      classical
      let s := (f.locallyFinite.point_finite x).toFinset
      rw [finsum_eq_sum_of_support_subset _ (s := s ∪ {i, j}) fun k hk =>
        Finset.mem_union_left _ ((Finite.mem_toFinset _).2 hk)] at hs
      have h' := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => f k x)
        (Finset.subset_union_right (s₁ := s) (s₂ := {i, j})) fun k _ _ => f.nonneg k x
      rw [Finset.sum_pair hij] at h'
      linarith
  choose g hg hgc ho hgf using fun i => exists_collar (hc i) (B i)
    (isOpen_lt continuous_const (f i).continuous) fun x hx => by
      change 1 / 2 < f i x
      rw [h1 i x hx]
      norm_num
  have hgf : ∀ i, range (fun q : V i × Icc (-2 : ℝ) 2 => (B i).toFun (q.1, g i q.1 * q.2)) ⊆
      {x | 1 / 2 < f i x} := fun i => range_subset_iff.2 fun q => hgf i q.1 q.2
  exact ⟨⟨V, _, h.isConnected, hgc, fun i x => by simpa using (B i).zero x, ho,
    fun i j hij => (h2 hij).mono (hgf i) (hgf j),
    f.locallyFinite.subset fun i x hx => (lt_trans (by norm_num) (hgf i hx)).ne'⟩, g, hg, rfl⟩

/-- **The families of walls in a paracompact Hausdorff space are the same**: subsets are the walls
of a family with disjoint collars exactly when they are an official family of walls. -/
theorem exists_wall_eq_iff [T2Space X] [ParacompactSpace X] {V : ι → Set X} :
    (∃ 𝒲 : Canon.CollaredWalls ι X, 𝒲.wall = V) ↔ BicollaredFamily.IsBicollaredFamily V := by
  refine ⟨fun ⟨𝒲, h⟩ => h ▸ isBicollaredFamily 𝒲, fun h => ?_⟩
  obtain ⟨𝒲, _, -, h𝒲⟩ := exists_collar_eq h fun i => (h.isTwoSided i).2.some
  exact ⟨𝒲, congrArg Sigma.fst h𝒲⟩

end Published2.Links.CollaredWalls
