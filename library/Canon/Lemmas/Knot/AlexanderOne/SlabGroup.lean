/-
The fundamental group of the complement of a compressed surface.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.OpenCover
import Canon.Lemmas.FundamentalGroup.SimplyConnectedUnion
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Compression does not change the group of the complement

Let `F` be a closed set of a Hausdorff space `M` and `e` a tube: an open partial homeomorphism
with source `B(0, 2) × ℝ × ℝ` whose target meets `F` in `S¹ × ℝ × 0`.  The core disc is
`D = e (D² × 0 × 0)` and the slab is `H = e (D² × [-1, 1] × 0)`.  The compressed set replaces the
band `e (S¹ × (-1, 1) × 0)` of `F` by the two caps `e (D² × ±1 × 0)`.

Both complements are the complement `Y` of `F ∪ H` with simply connected pieces added along
simply connected overlaps, so they have the same fundamental group.

## Main results

* `Knot.AlexanderOne.bijective_map_inclusion_slab`: the inclusions of the complement of `F ∪ H`
  in the two complements induce bijections of fundamental groups.
* `Knot.AlexanderOne.compressedGroup`: the complement of `F ∪ D` is path connected if and only if
  that of the compressed set is, and then their fundamental groups are isomorphic.
-/

open Set Metric Topology
open scoped unitInterval

namespace Knot.AlexanderOne

variable {M : Type*} [TopologicalSpace M]

/-- An open partial homeomorphism carries a simply connected part of its source to a simply
connected set. -/
theorem isSimplyConnected_image {A : Type*} [TopologicalSpace A] (e : OpenPartialHomeomorph A M)
    {s : Set A} (hs : s ⊆ e.source) (hsc : IsSimplyConnected s) : IsSimplyConnected (e '' s) := by
  have : SimplyConnectedSpace s := hsc
  exact (e.homeomorphOfImageSubsetSource hs rfl).symm.toHomotopyEquiv.simplyConnectedSpace

/-- A star convex set is simply connected. -/
theorem isSimplyConnected_of_starConvex {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V] {s : Set V} {x : V}
    (h : StarConvex ℝ x s) (hx : x ∈ s) : IsSimplyConnected s :=
  have := h.contractibleSpace ⟨x, hx⟩
  show SimplyConnectedSpace s from inferInstance

/-- A half of the plane without the segment that reaches its edge is star convex. -/
theorem starConvex_halfPlane_diff (c : ℝ) (hc : c = 1 ∨ c = -1) :
    StarConvex ℝ ((2 * c, 0) : ℝ × ℝ) {p : ℝ × ℝ | 0 < c * p.1 ∧ (p.2 ≠ 0 ∨ 1 < c * p.1)} := by
  intro p hp a b ha hb hab
  have h2 : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  obtain ⟨h1, h3⟩ := hp
  simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
    mul_zero, zero_add]
  have e1 : c * (a * (2 * c) + b * p.1) = 2 * a + b * (c * p.1) := by
    rw [show c * (a * (2 * c) + b * p.1) = 2 * a * (c * c) + b * (c * p.1) by ring, h2, mul_one]
  rw [e1]
  refine ⟨?_, ?_⟩
  · rcases hb.eq_or_lt with h | h
    · subst h
      simp only [add_zero] at hab
      subst hab
      simp
    · have := mul_pos h h1
      linarith
  rcases h3 with h3 | h3
  · rcases hb.eq_or_lt with rfl | hb'
    · exact Or.inr (by linarith)
    · exact Or.inl (mul_ne_zero hb'.ne' h3)
  · right
    rcases ha.eq_or_lt with h | h
    · subst h
      simp only [zero_add] at hab
      subst hab
      simpa using h3
    · have := mul_le_mul_of_nonneg_left h3.le hb
      linarith

/-- The slab off the closed disc, on the upper side: the part of `B(0, 2) × (-1, 1) × ℝ` that
lies above the middle plane or outside the closed unit disc is contractible. -/
theorem contractibleSpace_upper :
    ContractibleSpace {p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ | p.1 ∈ ball 0 2 ∧ p.2.1 ∈ Ioo (-1 : ℝ)
        1 ∧
      (0 < p.2.2 ∨ 1 < ‖p.1‖)} := by
  set A : Set (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) := {p | p.1 ∈ ball 0 2 ∧ p.2.1 ∈ Ioo (-1 : ℝ) 1 ∧
      (0 < p.2.2 ∨ 1 < ‖p.1‖)} with hA
  -- raise, then contract the convex upper part
  let up : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ × ℝ := fun p =>
      (p.1, p.2.1, p.2.2 + (|p.2.2| + 1))
  have hup : ∀ p ∈ A, ∀ t : I, (p.1, p.2.1, p.2.2 + (t : ℝ) * (|p.2.2| + 1)) ∈ A := by
    intro p hp t
    refine ⟨hp.1, hp.2.1, hp.2.2.imp_left fun h => ?_⟩
    have := t.2.1
    positivity
  have hpos : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ, 0 < (up p).2.2 := fun p => by
    show 0 < p.2.2 + (|p.2.2| + 1)
    have := neg_abs_le p.2.2
    linarith
  have hconv : ∀ p ∈ A, ∀ t : I,
      (1 - (t : ℝ)) • up p + (t : ℝ) • ((0, 0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) ∈ A := by
    intro p hp t
    have h0 := t.2.1
    have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
    refine ⟨?_, ?_, Or.inl ?_⟩
    · exact (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 2) (x := p.1) hp.1 (mem_ball_self two_pos)
        h1 h0 (by ring)
    · exact (convex_Ioo (-1 : ℝ) 1) (x := p.2.1) hp.2.1 (y := (0 : ℝ)) (by norm_num) h1 h0
        (by ring)
    · have h2 := hpos p
      show 0 < (1 - (t : ℝ)) * (up p).2.2 + (t : ℝ) * 1
      rcases h0.eq_or_lt with h | h
      · rw [← h]; linarith
      · positivity
  have htop : ((0, 0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) ∈ A :=
    ⟨mem_ball_self two_pos, by norm_num, Or.inl one_pos⟩
  let H₁ : C(I × A, A) :=
    ⟨fun z => ⟨_, hup z.2.1 z.2.2 z.1⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let H₂ : C(I × A, A) :=
    ⟨fun z => ⟨_, hconv z.2.1 z.2.2 z.1⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let m : C(A, A) := ⟨fun a => H₁ (1, a), by fun_prop⟩
  have k₁ : (ContinuousMap.id A).Homotopic m :=
    ⟨{ toContinuousMap := H₁
       map_zero_left := fun a => by ext1; simp [H₁]
       map_one_left := fun a => rfl }⟩
  have k₂ : m.Homotopic (ContinuousMap.const A ⟨_, htop⟩) :=
    ⟨{ toContinuousMap := H₂
       map_zero_left := fun a => by ext1; simp [H₂, H₁, m, up]
       map_one_left := fun a => by ext1; simp [H₂] }⟩
  exact (contractible_iff_id_nullhomotopic A).2 ⟨_, k₁.trans k₂⟩

/-- The open slab without the closed middle disc is simply connected. -/
theorem isSimplyConnected_slab_diff :
    IsSimplyConnected {p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ | p.1 ∈ ball 0 2 ∧ p.2.1 ∈ Ioo (-1 : ℝ)
        1 ∧
      (p.2.2 ≠ 0 ∨ 1 < ‖p.1‖)} := by
  set S : Set (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) := {p | p.1 ∈ ball 0 2 ∧ p.2.1 ∈ Ioo (-1 : ℝ) 1 ∧
      (p.2.2 ≠ 0 ∨ 1 < ‖p.1‖)} with hS
  set P : Set (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) := {p | p.1 ∈ ball 0 2 ∧ p.2.1 ∈ Ioo (-1 : ℝ) 1 ∧
      (0 < p.2.2 ∨ 1 < ‖p.1‖)} with hP
  let τ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ≃ₜ (EuclideanSpace ℝ (Fin 2)) × ℝ × ℝ :=
    (Homeomorph.refl (EuclideanSpace ℝ (Fin 2))).prodCongr
        ((Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ))
  have hPc : IsSimplyConnected P :=
    have : ContractibleSpace P := contractibleSpace_upper
    show SimplyConnectedSpace P from inferInstance
  have hNc : IsSimplyConnected (τ '' P) := by
    have : SimplyConnectedSpace P := hPc
    exact (τ.image P).symm.toHomotopyEquiv.simplyConnectedSpace
  have hN : τ '' P = {p | p.1 ∈ ball 0 2 ∧ p.2.1 ∈ Ioo (-1 : ℝ) 1 ∧
      (p.2.2 < 0 ∨ 1 < ‖p.1‖)} := by
    ext p
    rw [τ.image_eq_preimage_symm]
    simp [P, τ, Homeomorph.prodCongr]
  have hsub : S = P ∪ τ '' P := by
    rw [hN]
    ext p
    simp only [hS, hP, mem_union, mem_ofPred_eq, ne_iff_lt_or_gt]
    tauto
  -- the common part is an annulus times a plane
  have hcap : IsPathConnected (P ∩ τ '' P) := by
    have hEq : P ∩ τ '' P = (ball (0 : EuclideanSpace ℝ (Fin 2)) 2 ∩ {z | 1 < ‖z‖}) ×ˢ
        (Ioo (-1 : ℝ) 1 ×ˢ univ) := by
      rw [hN]
      ext p
      simp only [hP, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ, and_true]
      refine ⟨?_, fun h => ⟨⟨h.1.1, h.2, Or.inr h.1.2⟩, h.1.1, h.2, Or.inr h.1.2⟩⟩
      rintro ⟨⟨h1, h2, h3⟩, -, -, h4⟩
      refine ⟨⟨h1, ?_⟩, h2⟩
      rcases h3 with h3 | h3
      · rcases h4 with h4 | h4
        · exact absurd h4 (not_lt.2 h3.le)
        · exact h4
      · exact h3
    rw [hEq]
    refine IsPathConnected.prod ?_ (((convex_Ioo (-1 : ℝ) 1).prod convex_univ).isPathConnected
      ⟨(0, 0), by norm_num⟩)
    have hpol : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 ∩ {z | 1 < ‖z‖} =
        (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => q.1 • q.2) '' (Ioo (1 : ℝ) 2 ×ˢ sphere 0 1) := by
      ext z
      constructor
      · rintro ⟨h1, h2 : 1 < ‖z‖⟩
        refine ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨⟨h2, mem_ball_zero_iff.1 h1⟩, ?_⟩, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (by linarith)]
        · simp [smul_smul, mul_inv_cancel₀ (by linarith : ‖z‖ ≠ 0)]
      · rintro ⟨⟨r, u⟩, ⟨⟨hr1, hr2⟩, hu⟩, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hu
        have : ‖r • u‖ = r := by
          rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
        exact ⟨mem_ball_zero_iff.2 (this.trans_lt hr2), show 1 < ‖r • u‖ by rw [this]; exact hr1⟩
    rw [hpol]
    refine (IsPathConnected.prod ((convex_Ioo (1 : ℝ) 2).isPathConnected ⟨3 / 2, by norm_num⟩)
      (isPathConnected_sphere ?_ 0 zero_le_one)).image (by fun_prop)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  rw [hsub]
  have hPo : IsOpen P := by
    simp only [hP, ofPred_and, ofPred_or]
    exact (isOpen_ball.preimage continuous_fst).inter ((isOpen_Ioo.preimage (by fun_prop)).inter
      ((isOpen_lt continuous_const (by fun_prop)).union
        (isOpen_lt continuous_const (by fun_prop))))
  have hNo : IsOpen (τ '' P) := τ.isOpenMap _ hPo
  set Z := ↥(P ∪ τ '' P)
  have key : ∀ Q ⊆ P ∪ τ '' P, IsSimplyConnected Q →
      IsSimplyConnected (Subtype.val ⁻¹' Q : Set Z) := fun Q hQ hQs => by
    have : SimplyConnectedSpace Q := hQs
    have hi : IsEmbedding (Subtype.val : (Subtype.val ⁻¹' Q : Set Z) → Z) := .subtypeVal
    have himg : (Subtype.val '' (Subtype.val ⁻¹' Q : Set Z)) = Q := by
      rw [Subtype.image_preimage_coe, inter_eq_right.2 hQ]
    exact ((IsEmbedding.subtypeVal.homeomorphImage (Subtype.val ⁻¹' Q : Set Z)).trans
      (Homeomorph.setCongr himg)).toHomotopyEquiv.simplyConnectedSpace
  refine SimplyConnectedSpace.of_isOpen_union (hPo.preimage continuous_subtype_val)
    (hNo.preimage continuous_subtype_val) (eq_univ_of_forall fun z => z.2)
    (key P subset_union_left hPc) (key _ subset_union_right hNc) ?_
  rw [← preimage_inter]
  refine IsInducing.subtypeVal.isPathConnected_iff.2 ?_
  rwa [Subtype.image_preimage_coe, inter_eq_right.2 (inter_subset_left.trans subset_union_left)]

variable [T2Space M] (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) M)
  (hs : e.source = ball 0 2 ×ˢ univ ×ˢ univ) {F : Set M} (hF : IsClosed F)
  (hFe : e.target ∩ F = e '' (sphere 0 1 ×ˢ univ ×ˢ {0}))

include hs hF hFe in
/-- **The complement of the slab.**  With the slab `H`, the inclusions of `Y = (F ∪ H)ᶜ` in the
complement of `F` and the core disc and in the complement of the compressed set preserve path
connectedness and induce bijections of fundamental groups. -/
theorem bijective_map_inclusion_slab :
    let A := (F ∪ e '' (closedBall 0 1 ×ˢ {0} ×ˢ {0}))ᶜ
    let B := ((F \ e '' (sphere 0 1 ×ˢ Ioo (-1 : ℝ) 1 ×ˢ {0})) ∪
      e '' (closedBall 0 1 ×ˢ {-1, 1} ×ˢ {0}))ᶜ
    let Y := (F ∪ e '' (closedBall 0 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ {0}))ᶜ
    ∀ (hYA : Y ⊆ A) (hYB : Y ⊆ B),
      ((IsPathConnected A ↔ IsPathConnected Y) ∧ (IsPathConnected B ↔ IsPathConnected Y)) ∧
        (IsPathConnected Y → ∀ y : Y,
          Function.Bijective (FundamentalGroup.map (ContinuousMap.inclusion hYA) y) ∧
          Function.Bijective (FundamentalGroup.map (ContinuousMap.inclusion hYB) y)) := by
  intro A B Y' hYA hYB
  set H := e '' (closedBall 0 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ {0}) with hH
  have hHs : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆
      e.source := by
    rw [hs]
    exact prod_mono (closedBall_subset_ball one_lt_two) (prod_mono (subset_univ _) (subset_univ _))
  have hHc : IsClosed H := by
    refine IsCompact.isClosed ?_
    exact ((isCompact_closedBall _ _).prod (isCompact_Icc.prod
        isCompact_singleton)).image_of_continuousOn
      (e.continuousOn.mono hHs)
  set Y := (F ∪ H)ᶜ with hY
  have hYo : IsOpen Y := (hF.union hHc).isOpen_compl
  -- the points of the tube, read in its coordinates
  have hsrc : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ, p ∈ e.source ↔ p.1 ∈ ball 0 2 := fun p => by
      simp [hs]
  have hmemIm : ∀ {p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ}
      {T : Set (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)}, p ∈ e.source → T ⊆ e.source →
      (e p ∈ e '' T ↔ p ∈ T) := fun {p T} hp hT =>
    ⟨fun ⟨q, hq, he⟩ => e.injOn (hT hq) hp he ▸ hq, fun h => ⟨p, h, rfl⟩⟩
  have hcirc : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ (univ : Set ℝ) ×ˢ ({0} : Set ℝ) ⊆
      e.source := fun p hp =>
    (hsrc p).2 (sphere_subset_closedBall.trans (closedBall_subset_ball one_lt_two) hp.1)
  have hFp : ∀ p ∈ e.source, e p ∈ F ↔ ‖p.1‖ = 1 ∧ p.2.2 = 0 := fun p hp => by
    rw [show e p ∈ F ↔ e p ∈ e.target ∩ F by simp [e.map_source hp], hFe, hmemIm hp hcirc]
    simp
  have hHp : ∀ p ∈ e.source, e p ∈ H ↔ ‖p.1‖ ≤ 1 ∧ p.2.1 ∈ Icc (-1 : ℝ) 1 ∧ p.2.2 = 0 :=
    fun p hp => by rw [hH, hmemIm hp hHs]; simp
  -- the three pieces
  let K : ℝ → Set (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) := fun c => ball 0 1 ×ˢ
      {q : ℝ × ℝ | 0 < c * q.1}
  let W : Set (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) := ball 0 2 ×ˢ Ioo (-1 : ℝ) 1 ×ˢ univ
  have hK : ∀ c, K c ⊆ e.source := fun c p hp =>
    (hsrc p).2 (ball_subset_ball one_le_two hp.1)
  have hW : W ⊆ e.source := fun p hp => (hsrc p).2 hp.1
  have hKo : ∀ c, IsOpen (e '' K c) := fun c => e.isOpen_image_of_subset_source
    (isOpen_ball.prod (isOpen_lt continuous_const (by fun_prop))) (hK c)
  have hWo : IsOpen (e '' W) := e.isOpen_image_of_subset_source
    (isOpen_ball.prod (isOpen_Ioo.prod isOpen_univ)) hW
  have hYimg : ∀ T ⊆ e.source, Y ∩ e '' T = e '' {p ∈ T | ¬ (‖p.1‖ = 1 ∧ p.2.2 = 0) ∧
      ¬ (‖p.1‖ ≤ 1 ∧ p.2.1 ∈ Icc (-1 : ℝ) 1 ∧ p.2.2 = 0)} := fun T hT => by
    ext m
    constructor
    · rintro ⟨hm, p, hp, rfl⟩
      simp only [hY, mem_compl_iff, mem_union, not_or, hFp p (hT hp), hHp p (hT hp)] at hm
      exact ⟨p, ⟨hp, hm⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hm⟩, rfl⟩
      refine ⟨?_, p, hp, rfl⟩
      simpa only [hY, mem_compl_iff, mem_union, not_or, hFp p (hT hp), hHp p (hT hp)] using hm
  have hVK : ∀ c : ℝ, c = 1 ∨ c = -1 →
      IsSimplyConnected (e '' K c) ∧ IsSimplyConnected (Y ∩ e '' K c) := fun c hc => by
    have hc2 : 0 < c * (2 * c) := by rcases hc with rfl | rfl <;> norm_num
    refine ⟨isSimplyConnected_image e (hK c) (isSimplyConnected_of_starConvex
      (x := ((0 : EuclideanSpace ℝ (Fin 2)), ((2 * c, 0) : ℝ × ℝ)))
          (((convex_ball 0 1).starConvex (mem_ball_self
        one_pos)).prod ((convex_halfSpace_gt (by
          exact { map_add := fun x y => by simp [mul_add]
                  map_smul := fun a x => by simp [mul_left_comm] }) 0).starConvex hc2))
      ⟨mem_ball_self one_pos, hc2⟩), ?_⟩
    rw [hYimg _ (hK c)]
    refine isSimplyConnected_image e ((sep_subset _ _).trans (hK c)) ?_
    have hEq : {p ∈ K c | ¬ (‖p.1‖ = 1 ∧ p.2.2 = 0) ∧
        ¬ (‖p.1‖ ≤ 1 ∧ p.2.1 ∈ Icc (-1 : ℝ) 1 ∧ p.2.2 = 0)} =
        ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ {q : ℝ × ℝ | 0 < c * q.1 ∧
            (q.2 ≠ 0 ∨ 1 < c * q.1)} := by
      ext p
      simp only [K, mem_ofPred_eq, mem_prod, mem_ball_zero_iff, mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, -, h4⟩
        refine ⟨h1, h2, or_iff_not_imp_left.2 fun h5 => ?_⟩
        push Not at h5
        by_contra h6
        exact h4 ⟨h1.le, by rcases hc with rfl | rfl <;> constructor <;> linarith, h5⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, h2⟩, fun h => (ne_of_lt h1) h.1, fun h => ?_⟩
        rcases h3 with h3 | h3
        · exact h3 h.2.2
        · rcases hc with rfl | rfl <;> linarith [h.2.1.1, h.2.1.2]
    rw [hEq]
    refine isSimplyConnected_of_starConvex (x := ((0 : EuclideanSpace ℝ (Fin 2)),
        ((2 * c, 0) : ℝ × ℝ)))
      (((convex_ball 0 1).starConvex (mem_ball_self one_pos)).prod
        (starConvex_halfPlane_diff c hc)) ⟨mem_ball_self one_pos, hc2, Or.inr ?_⟩
    rcases hc with rfl | rfl <;> norm_num
  have hVW : IsSimplyConnected (e '' W) ∧ IsSimplyConnected (Y ∩ e '' W) := by
    refine ⟨isSimplyConnected_image e hW (isSimplyConnected_of_starConvex
      (((convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 2).prod
          ((convex_Ioo (-1 : ℝ) 1).prod convex_univ)).starConvex
        (x := (0, 0, 0)) ⟨mem_ball_self two_pos, by norm_num, mem_univ _⟩)
      ⟨mem_ball_self two_pos, by norm_num, mem_univ _⟩), ?_⟩
    rw [hYimg _ hW]
    refine isSimplyConnected_image e ((sep_subset _ _).trans hW) ?_
    convert isSimplyConnected_slab_diff using 2
    ext p
    simp only [W, mem_prod, mem_univ, and_true, mem_Icc, mem_Ioo]
    constructor
    · rintro ⟨⟨h1, h2⟩, -, h4⟩
      refine ⟨h1, h2, or_iff_not_imp_left.2 fun h5 => ?_⟩
      push Not at h5
      by_contra h6
      exact h4 ⟨not_lt.1 h6, ⟨h2.1.le, h2.2.le⟩, h5⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, fun h => ?_, fun h => ?_⟩
      · rcases h3 with h3 | h3
        · exact h3 h.2
        · linarith [h.1]
      · rcases h3 with h3 | h3
        · exact h3 h.2.2
        · linarith [h.1]
  have hKdisj : e '' K 1 ∩ e '' K (-1) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro m ⟨⟨p, hp, rfl⟩, hm⟩
    have h1 : 0 < 1 * p.2.1 := hp.2
    have h2 : 0 < (-1) * p.2.1 := ((hmemIm (hK 1 hp) (hK (-1))).1 hm).2
    linarith
  have hDH : e '' (closedBall 0 1 ×ˢ ({0} : Set ℝ) ×ˢ ({0} : Set ℝ)) ⊆ H := by
    refine image_mono (prod_mono Subset.rfl (prod_mono ?_ Subset.rfl))
    simp
  have hA : A = Y ∪ e '' K 1 ∪ e '' K (-1) := by
    ext m
    constructor
    · intro hm
      simp only [A, mem_compl_iff, mem_union, not_or] at hm
      obtain ⟨hmF, hmD⟩ := hm
      by_cases hmH : m ∈ H
      · obtain ⟨p, hp, rfl⟩ := hmH
        obtain ⟨hp1, hp2, hp3⟩ := hp
        have hps : p ∈ e.source := hHs ⟨hp1, hp2, hp3⟩
        rw [hFp p hps] at hmF
        have hn : p.1 ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
          rw [mem_ball_zero_iff]
          exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 hp1) fun h => hmF ⟨h, hp3⟩
        have hz : p.2.1 ≠ 0 := fun h => hmD ⟨p, ⟨hp1, h, hp3⟩, rfl⟩
        rcases lt_or_gt_of_ne hz with h | h
        · exact Or.inr ⟨p, ⟨hn, by simpa using h⟩, rfl⟩
        · exact Or.inl (Or.inr ⟨p, ⟨hn, by simpa using h⟩, rfl⟩)
      · exact Or.inl (Or.inl (by simp [hY, hmF, hmH]))
    · have hKA : ∀ c, e '' K c ⊆ A := by
        rintro c m ⟨p, hp, rfl⟩
        simp only [A, mem_compl_iff, mem_union, not_or]
        refine ⟨fun h => (ne_of_lt (mem_ball_zero_iff.1 hp.1)) ((hFp p (hK c hp)).1 h).1, ?_⟩
        rintro ⟨q, hq, he⟩
        have := e.injOn (hHs ⟨hq.1, by simp [show q.2.1 = 0 from hq.2.1], hq.2.2⟩) (hK c hp) he
        subst this
        have h0 : 0 < c * q.2.1 := hp.2
        rw [show q.2.1 = 0 from hq.2.1, mul_zero] at h0
        exact lt_irrefl _ h0
      rintro ((hm | hm) | hm)
      · exact fun h => hm (h.imp_right fun h => hDH h)
      · exact hKA _ hm
      · exact hKA _ hm
  have hB : B = Y ∪ e '' W := by
    have hband : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ioo (-1 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆
        e.source := fun p hp =>
      hcirc ⟨hp.1, mem_univ _, hp.2.2⟩
    have hcap : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ ({-1, 1} : Set ℝ) ×ˢ ({0} : Set ℝ) ⊆
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ ({0} : Set ℝ) := by
      refine prod_mono Subset.rfl (prod_mono ?_ Subset.rfl)
      rintro x (rfl | rfl) <;> norm_num
    ext m
    constructor
    · intro hm
      simp only [B, mem_compl_iff, mem_union, not_or] at hm
      obtain ⟨hmF, hmC⟩ := hm
      by_cases hband' : m ∈ e '' (sphere 0 1 ×ˢ Ioo (-1 : ℝ) 1 ×ˢ {0})
      · obtain ⟨p, hp, rfl⟩ := hband'
        exact Or.inr ⟨p, ⟨(hsrc p).1 (hband hp), hp.2.1, mem_univ _⟩, rfl⟩
      by_cases hmH : m ∈ H
      · obtain ⟨p, hp, rfl⟩ := hmH
        refine Or.inr ⟨p, ⟨(hsrc p).1 (hHs hp), ⟨?_, ?_⟩, mem_univ _⟩, rfl⟩
        · exact lt_of_le_of_ne hp.2.1.1 fun h => hmC ⟨p, ⟨hp.1, Or.inl h.symm, hp.2.2⟩, rfl⟩
        · exact lt_of_le_of_ne hp.2.1.2 fun h => hmC ⟨p, ⟨hp.1, Or.inr h, hp.2.2⟩, rfl⟩
      · exact Or.inl fun h => h.elim (fun h => hmF ⟨h, hband'⟩) hmH
    · rintro (hm | ⟨p, hp, rfl⟩) h
      · exact hm (h.imp (fun h => h.1) fun h => image_mono hcap h)
      · rcases h with ⟨h1, h2⟩ | h
        · rw [hFp p (hW hp)] at h1
          exact h2 ⟨p, ⟨mem_sphere_zero_iff_norm.2 h1.1, hp.2.1, h1.2⟩, rfl⟩
        · have h := (hmemIm (hW hp) (hcap.trans hHs)).1 h
          rcases h.2.1 with h' | h'
          · exact (ne_of_gt hp.2.1.1) h'
          · exact (ne_of_lt hp.2.1.2) h'
  obtain ⟨hv1, hw1⟩ := hVK 1 (Or.inl rfl)
  obtain ⟨hv2, hw2⟩ := hVK (-1) (Or.inr rfl)
  have hw2' : IsSimplyConnected ((Y ∪ e '' K 1) ∩ e '' K (-1)) := by
    rwa [union_inter_distrib_right, hKdisj, union_empty]
  obtain ⟨pc1, bij1⟩ :=
    FundamentalGroup.isPathConnected_union_iff_and_bijective_map_inclusion hYo (hKo 1) hv1 hw1
  obtain ⟨pc2, bij2⟩ := FundamentalGroup.isPathConnected_union_iff_and_bijective_map_inclusion
    (hYo.union (hKo 1)) (hKo (-1)) hv2 hw2'
  obtain ⟨pc3, bij3⟩ :=
    FundamentalGroup.isPathConnected_union_iff_and_bijective_map_inclusion hYo hWo hVW.1 hVW.2
  refine ⟨⟨by rw [hA]; exact pc2.trans pc1, by rw [hB]; exact pc3⟩, fun hYc y => ?_⟩
  refine ⟨?_, ?_⟩
  · clear hYB
    revert hYA
    rw [hA]
    intro hYA
    let g := ContinuousMap.inclusion
      (subset_union_left : Y ∪ e '' K 1 ⊆ Y ∪ e '' K 1 ∪ e '' K (-1))
    let f := ContinuousMap.inclusion (subset_union_left : Y ⊆ Y ∪ e '' K 1)
    show Function.Bijective ⇑(FundamentalGroup.map (g.comp f) y)
    rw [show ⇑(FundamentalGroup.map (g.comp f) y) =
      FundamentalGroup.map g (f y) ∘ FundamentalGroup.map f y from
        funext (FundamentalGroup.map_comp_apply g f y)]
    exact (bij2 (pc1.2 hYc) _).comp (bij1 hYc y)
  · clear hYA
    revert hYB
    rw [hB]
    intro hYB
    exact bij3 hYc y

omit [T2Space M] in
/-- The set of the slab lies in the complement of `F` and the core disc and in that of the
compressed set. -/
theorem slab_compl_subset :
    (F ∪ e '' (closedBall 0 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ {0}))ᶜ ⊆
        (F ∪ e '' (closedBall 0 1 ×ˢ {0} ×ˢ {0}))ᶜ ∧
      (F ∪ e '' (closedBall 0 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ {0}))ᶜ ⊆
        ((F \ e '' (sphere 0 1 ×ˢ Ioo (-1 : ℝ) 1 ×ˢ {0})) ∪
          e '' (closedBall 0 1 ×ˢ {-1, 1} ×ˢ {0}))ᶜ := by
  refine ⟨compl_subset_compl.2 (union_subset_union_right F (image_mono (prod_mono Subset.rfl
    (prod_mono (by simp) Subset.rfl)))), compl_subset_compl.2 (union_subset_union sdiff_subset
      (image_mono (prod_mono Subset.rfl (prod_mono ?_ Subset.rfl))))⟩
  rintro x (rfl | rfl) <;> norm_num

include hs hF hFe in
/-- **The complement of a compressed set.**  The complement of `F` and the core disc is path
connected if and only if the complement of the compressed set is, and then their fundamental
groups are isomorphic. -/
theorem compressedGroup :
    let A := (F ∪ e '' (closedBall 0 1 ×ˢ {0} ×ˢ {0}))ᶜ
    let B := ((F \ e '' (sphere 0 1 ×ˢ Ioo (-1 : ℝ) 1 ×ˢ {0})) ∪
      e '' (closedBall 0 1 ×ˢ {-1, 1} ×ˢ {0}))ᶜ
    (IsPathConnected A ↔ IsPathConnected B) ∧
      (IsPathConnected A → ∀ (x : A) (y : B),
        Nonempty (FundamentalGroup A x ≃* FundamentalGroup B y)) := by
  intro A B
  obtain ⟨hsubA, hsubB⟩ := slab_compl_subset e (F := F)
  obtain ⟨⟨hpA, hpB⟩, hbij⟩ := bijective_map_inclusion_slab e hs hF hFe hsubA hsubB
  refine ⟨hpA.trans hpB.symm, fun h x y => ?_⟩
  have hYc := hpA.1 h
  obtain ⟨z, hz⟩ := hYc.nonempty
  obtain ⟨hbA, hbB⟩ := hbij hYc ⟨z, hz⟩
  have := isPathConnected_iff_pathConnectedSpace.1 h
  have := isPathConnected_iff_pathConnectedSpace.1 (hpB.2 hYc)
  exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x _).trans
    ((MulEquiv.ofBijective _ hbA).symm.trans ((MulEquiv.ofBijective _ hbB).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ y)))⟩

end Knot.AlexanderOne
