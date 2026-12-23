/-
A given skein of a thickened punctured surface and flat links beside it span the skeins.
-/
import Canon.Lemmas.FurtherNotions.ColouredCylinder.Proofs.LinkSpan
import Canon.Lemmas.FurtherNotions.ColouredCylinder.Proofs.PuncturedSurface
import Canon.Lemmas.FurtherNotions.FlatCrossing.Flat

/-!
# A given skein of a thickened punctured surface and flat links beside it

Let `S` be a connected closed surface with finitely many marked points.  Modulo the radical the
skeins of the thickened punctured surface are spanned by a given skein near the height zero, away
from the marked points and not in the radical, with framed links beside it.  These links pass the
heights of the given skein close to the marked points, and can be made flat there.

## Main results

* `FurtherNotions.ColouredCylinder.exists_isTubes`: tubes round the marked points.
* `FurtherNotions.ColouredCylinder.radical_sup_span_flat_eq_top`
-/

open scoped Manifold ContDiff
open BordismB Function Metric Set Skein WRT FurtherNotions.FlatCrossing

noncomputable section

namespace FurtherNotions.ColouredCylinder

section Tubes

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {κ : Type*} [Finite κ] {c : κ → S} {E : κ → ℂ → S}
  (hEl : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i)) (hEi : ∀ i, Injective (E i))
  (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j))) (hE0 : ∀ i, E i 0 = c i)
include hEl hEi hEd hE0

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] hEl in
/-- The points of the charts other than the centres are not marked. -/
theorem mem_punctured_of_mem_annulus (i : κ) {v : ℂ} (hv : v ∈ annulus) :
    E i v ∈ QuantumRep.punctured (range c) := fun h => by
  rw [(finite_range c).isClosed.closure_eq] at h
  obtain ⟨j, hj⟩ := h
  obtain rfl : i = j := by_contra fun hij =>
    disjoint_left.1 (hEd hij) (mem_range_self v) ⟨0, (hE0 j).trans hj⟩
  exact hv.1.ne' (norm_eq_zero.2 (hEi i (hj.symm.trans (hE0 i).symm)))

/-- **Tubes round the marked points** of a surface, in the thickened punctured surface. -/
theorem exists_isTubes : ∃ e : κ → ℂ × ℝ → QuantumRep.punctured (range c) × ℝ,
    IsTubes ((𝓡 2).prod 𝓘(ℝ, ℝ)) (annulus ×ˢ univ) e ∧
      ∀ i, ∀ v ∈ annulus, ∀ z, Prod.map Subtype.val id (e i (v, z)) = (E i v, z) := by
  classical
  let g : ℂ → ℂ := fun v => if v ∈ annulus then v else 1 / 2
  have hg : ∀ v, g v ∈ annulus := fun v => by
    by_cases hv : v ∈ annulus
    · simpa only [g, if_pos hv]
    · simp only [g, if_neg hv]
      constructor <;> norm_num
  have hgv : ∀ v ∈ annulus, g v = v := fun v hv => if_pos hv
  let e : κ → ℂ × ℝ → QuantumRep.punctured (range c) × ℝ := fun i q =>
    (⟨E i (g q.1), mem_punctured_of_mem_annulus hEi hEd hE0 i (hg q.1)⟩, q.2)
  have he : ∀ i, ∀ v ∈ annulus, ∀ z, Prod.map Subtype.val id (e i (v, z)) = (E i v, z) :=
    fun i v hv z => Prod.ext (congrArg (E i) (hgv v hv)) rfl
  refine ⟨e, ⟨fun i q hq => ?_, fun i j q hq q' hq' h => ?_⟩, he⟩
  · have hν : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.map (Subtype.val : QuantumRep.punctured (range c) → S) (id : ℝ → ℝ)) :=
      (Manifold.isLocalDiffeomorph_subtype_val _).prodMap
        (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
    have hνi : Injective (Prod.map (Subtype.val : QuantumRep.punctured (range c) → S)
      (id : ℝ → ℝ)) := Subtype.val_injective.prodMap injective_id
    have : Nonempty (QuantumRep.punctured (range c) × ℝ) := ⟨e i q⟩
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.map (E i) (id : ℝ → ℝ)) q := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact (hEl i).prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph q
    have h2 := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hν (e i q))
      ((Diffeomorph.refl _ _ ∞).isLocalDiffeomorph (e i q))
      (Filter.Eventually.of_forall fun u => leftInverse_invFun hνi u)
    rw [he i q.1 hq.1 q.2] at h2
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (h1.comp _ _ h2) ?_
    filter_upwards [(isOpen_annulus.prod isOpen_univ).mem_nhds hq] with q' hq'
    exact (congrArg (invFun _) (he i q'.1 hq'.1 q'.2).symm).trans (leftInverse_invFun hνi _)
  · have h1 := (he i q.1 hq.1 q.2).symm.trans
      ((congrArg (Prod.map Subtype.val id) h).trans (he j q'.1 hq'.1 q'.2))
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    obtain rfl : i = j := by_contra fun hij =>
      disjoint_left.1 (hEd hij) ⟨_, h2⟩ (mem_range_self _)
    exact ⟨rfl, Prod.ext (hEi i h2) h3⟩

end Tubes

variable {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier] {κ : Type*} [Finite κ]
  [Nonempty κ] {c : κ → S.carrier} {E : κ → ℂ → S.carrier}
  (hEl : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i)) (hE0 : ∀ i, E i 0 = c i)
  {e : κ → ℂ × ℝ → QuantumRep.punctured (range c) × ℝ}
  (heT : IsTubes ((𝓡 2).prod 𝓘(ℝ, ℝ)) (annulus ×ˢ univ) e)
  (he : ∀ i, ∀ v ∈ annulus, ∀ z, Prod.map Subtype.val id (e i (v, z)) = (E i v, z))
include hEl hE0 heT he

/-- **A given skein and flat links beside it.**  Let a combination of framed links at heights
between `-a` and `a`, away from the marked points, not lie in the radical.  Modulo the radical every
skein of the thickened punctured surface is a combination of this one with framed links beside it,
which at these heights consist of flat strips close to the marked points. -/
theorem radical_sup_span_flat_eq_top {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p)
    {a m r : ℝ} (ha : 0 < a) (hr : 0 < r) (hm : 0 < m - r) (hm1 : m + r < 1) {σ : Type*}
    {s : Finset σ} (w : σ → ℂ)
    {L : σ → FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (range c) × ℝ)}
    (hLa : ∀ k ∈ s, ∀ y ∈ L k, |y.2| ≤ a ∧ ∀ i, (y.1 : S.carrier) ∉ E i '' ball 0 1)
    (hL : ∑ k ∈ s, w k • SkeinModule.mk (puncturedOrientation S (range c)) ℂ A (L k) ∉
      QuantumRep.radical (puncturedOrientation S (range c)) A) :
    QuantumRep.radical (puncturedOrientation S (range c)) A ⊔ Submodule.span ℂ
      {x | ∃ (J : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (range c) × ℝ))
          (N : κ → ℕ), IsFlat annulus e a m r N J ∧
        (∀ y ∈ J, |y.2| ≤ a → ∃ i, ∃ v ∈ annulus, e i (v, y.2) = y) ∧
        ∑ k ∈ s, w k • SkeinModule.mk (puncturedOrientation S (range c)) ℂ A ((L k).union J) =
          x} = ⊤ := by
  -- the part of the thickened surface off the marked points
  have hO : IsOpen (⋃ i, E i '' ball 0 (1 / 2)) := isOpen_iUnion fun i =>
    (hEl i).isLocalHomeomorph.isOpenMap _ isOpen_ball
  have hsub : (⋃ i, E i '' ball 0 (1 / 2))ᶜ ⊆ (QuantumRep.punctured (range c) : Set S.carrier) := by
    intro x hx hxc
    rw [(finite_range c).isClosed.closure_eq] at hxc
    obtain ⟨i, rfl⟩ := hxc
    exact hx (mem_iUnion.2 ⟨i, 0, mem_ball_self (by norm_num), hE0 i⟩)
  let C : Set (QuantumRep.punctured (range c) × ℝ) :=
    (Subtype.val ⁻¹' (⋃ i, E i '' ball 0 (1 / 2))ᶜ) ×ˢ Icc (-(a + 1)) (a + 1)
  have hC : IsCompact C := by
    refine IsCompact.prod ?_ isCompact_Icc
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,
      image_preimage_eq_of_subset (Subtype.range_coe ▸ hsub)]
    exact hO.isClosed_compl.isCompact
  obtain ⟨T, H, ι, hT, -, h⟩ := exists_filling_punctured S (finite_range c) (range_nonempty c)
  have := nonempty_punctured S (finite_range c) (range_nonempty c)
  refine eq_top_iff.2 ((radical_sup_span_union_eq_top hp hA h hC w (fun k hk y hy => ?_)
    hL).ge.trans (sup_le_sup_left (Submodule.span_le.2 ?_) _))
  · obtain ⟨h1, h2⟩ := hLa k hk y hy
    refine ⟨fun h => ?_, abs_le.1 (h1.trans (by linarith))⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact h2 i (image_mono (ball_subset_ball (by norm_num)) hi)
  rintro _ ⟨J, hCJ, rfl⟩
  -- a link off this part is close to the centre lines of the tubes, but not near them
  have hν : Injective (Prod.map (Subtype.val : QuantumRep.punctured (range c) → S.carrier)
    (id : ℝ → ℝ)) := Subtype.val_injective.prodMap injective_id
  have hJ : ∀ y ∈ J, |y.2| ≤ a + 1 → ∃ i, ∃ v ∈ annulus, ‖v‖ < 1 / 2 ∧ e i (v, y.2) = y := by
    intro y hy hya
    have h : (y.1 : S.carrier) ∈ ⋃ i, E i '' ball 0 (1 / 2) := by_contra fun h =>
      disjoint_left.1 hCJ (show y ∈ C from ⟨h, abs_le.1 hya⟩) hy
    obtain ⟨i, v, hv, hvy⟩ := mem_iUnion.1 h
    have hv' : ‖v‖ < 1 / 2 := mem_ball_zero_iff.1 hv
    have hva : v ∈ annulus := ⟨norm_pos_iff.2 fun h0 => y.1.2 (subset_closure ⟨i, by
      rw [← hvy, h0, hE0]⟩), hv'.trans (by norm_num)⟩
    exact ⟨i, v, hva, hv', hν ((he i v hva y.2).trans (Prod.ext hvy rfl))⟩
  obtain ⟨δ, hδ, hδJ⟩ : ∃ δ > 0, ∀ i, ∀ v ∈ ball (0 : ℂ) δ, ∀ z,
      (E i v, z) ∉ QuantumRep.shadow J := by
    have hF : IsClosed (Prod.fst '' QuantumRep.shadow J) := ((J.isCompact_coe.image
      (continuous_subtype_val.prodMap continuous_id)).image continuous_fst).isClosed
    have h0 : ∀ᶠ v in nhds (0 : ℂ), ∀ i, E i v ∉ Prod.fst '' QuantumRep.shadow J := by
      refine Filter.eventually_all.2 fun i =>
        (hEl i).contMDiff.continuous.continuousAt.preimage_mem_nhds (hF.isOpen_compl.mem_nhds ?_)
      rintro ⟨_, ⟨y, -, rfl⟩, hy⟩
      exact y.1.2 (subset_closure ⟨i, ((hE0 i).symm.trans hy.symm)⟩)
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 h0
    exact ⟨δ, hδ, fun i v hv z hz => h v hv i (mem_image_of_mem Prod.fst hz)⟩
  have hQ : ∀ i, ∀ v ∈ annulus, ∀ z ∈ Ioo (-(a + 1)) (a + 1), e i (v, z) ∈ (J : Set _) →
      v ∈ closedBall 0 (1 / 2) \ ball 0 δ := fun i v hv z hz hvJ => by
    have hez : (e i (v, z)).2 = z := congrArg Prod.snd (he i v hv z)
    obtain ⟨j, w, hw, hw2, hwe⟩ := hJ _ hvJ (by rw [hez]; exact abs_le.2 ⟨hz.1.le, hz.2.le⟩)
    obtain ⟨-, h1⟩ := heT.eq_of_eq _ _ _ ⟨hw, trivial⟩ _ ⟨hv, trivial⟩ hwe
    refine ⟨?_, fun hvδ => hδJ i v hvδ z ⟨_, hvJ, he i v hv z⟩⟩
    obtain rfl : w = v := congrArg Prod.fst h1
    exact mem_closedBall_zero_iff.2 hw2.le
  obtain ⟨Ct, N, J', -, hCt, hmove, hflat⟩ := exists_isFlat ha (lt_add_one a)
    ⟨fun i y hy => heT.isLocalDiffeomorphAt i y ⟨hy.1, trivial⟩,
      fun i j y hy y' hy' => heT.eq_of_eq i j y ⟨hy.1, trivial⟩ y' ⟨hy'.1, trivial⟩⟩ hr hm hm1 J
    ((isCompact_closedBall _ _).diff isOpen_ball) (fun v hv => ⟨hδ.trans_le (by simpa using hv.2),
      (mem_closedBall_zero_iff.1 hv.1).trans_lt (by norm_num)⟩) hQ
  refine Submodule.subset_span ⟨J', N, hflat, fun y hy hya => ?_, Finset.sum_congr rfl
    fun k hk => congrArg _ (SkeinModule.mk_eq_of_isotopic _ ℂ A ?_)⟩
  · rcases hmove.1 hy with h | h
    · obtain ⟨i, v, hv, -, h⟩ := hJ y h (by linarith)
      exact ⟨i, v, hv, h⟩
    · obtain ⟨i, ⟨v, z⟩, hv, rfl⟩ := mem_iUnion.1 h
      have hva := (hCt hv).1
      exact ⟨i, v, hva, by rw [show (e i (v, z)).2 = z from congrArg Prod.snd (he i v hva z)]⟩
  · have h0 : ∀ i, ∀ v ∈ annulus, ∀ z, e i (v, z) ∉ L k := fun i v hv z h =>
      (hLa k hk _ h).2 i ⟨v, mem_ball_zero_iff.2 hv.2, (congrArg Prod.fst (he i v hv z)).symm⟩
    have h1 : Disjoint (L k : Set _) ((J : Set _) ∪ ⋃ i, e i '' Ct) := by
      refine disjoint_left.2 fun y hy => ?_
      rintro (h | h)
      · obtain ⟨i, v, hv, -, h⟩ := hJ y h ((hLa k hk y hy).1.trans (by linarith))
        exact h0 i v hv y.2 (by rw [h]; exact hy)
      · obtain ⟨i, ⟨v, z⟩, hv, rfl⟩ := mem_iUnion.1 h
        exact h0 i v (hCt hv).1 z hy
    exact Relation.EqvGen.symm _ _ (hmove.2 _ _ _ h1 (FramedLink.coe_union (h1.mono_right
      subset_union_left)) (FramedLink.coe_union (h1.mono_right hmove.1)))

end FurtherNotions.ColouredCylinder
