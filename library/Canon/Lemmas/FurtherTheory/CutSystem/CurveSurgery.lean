/-
Cutting a surface along curves and filling the holes.
-/
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.SingularHomology.EulerParts
import Canon.Lemmas.Surface.PlanarSubset

/-!
# Surgery on a surface along disjoint curves

A compact surface is cut along the middle curves of finitely many disjoint annuli.  Each side of
each curve is then an open end, a punctured disc, and filling the punctures gives a compact
surface again.  Its Euler characteristic is larger by two for each curve.

## Main definitions

* `FurtherTheory.CurveSurgery.bandSide b`: a side of the standard band as a punctured plane.

## Main results

* `FurtherTheory.CurveSurgery.exists_filling`: filling the ends of a space.
* `FurtherTheory.CurveSurgery.eulerCharacteristic_filling`: its Euler characteristic.
* `FurtherTheory.CurveSurgery.exists_opened`: the surface after surgery.
* `FurtherTheory.CurveSurgery.exists_surgery`: its Euler characteristic.
-/

open Set Metric Topology Function AlgebraicTopology Surface

noncomputable section

namespace FurtherTheory.CurveSurgery

universe u

/-- **Filling the ends.**  Let finitely many disjoint punctured discs be open in a Hausdorff space
`W`, each closed near its centre, and let `W` be compact off smaller punctured discs.  Then `W`
is an open subset of a compact Hausdorff space in which the discs are whole, and only their
centres are new. -/
theorem exists_filling {W : Type u} [TopologicalSpace W] [T2Space W] {κ : Type} [Finite κ]
    {e : κ → ({0}ᶜ : Set ℂ) → W} (he : ∀ k, IsOpenEmbedding (e k))
    (hd : Pairwise fun k l => Disjoint (range (e k)) (range (e l)))
    (hcl : ∀ k, IsClosed (e k '' {z | ‖(z : ℂ)‖ ≤ 1}))
    (hK : IsCompact (⋃ k, e k '' {z | ‖(z : ℂ)‖ < 1})ᶜ) :
    ∃ (T : Type u) (_ : TopologicalSpace T) (j : W → T) (d : κ → ℂ → T),
      T2Space T ∧ CompactSpace T ∧ IsOpenEmbedding j ∧ (∀ k, IsOpenEmbedding (d k)) ∧
      (∀ k (z : ({0}ᶜ : Set ℂ)), d k z = j (e k z)) ∧
      (Pairwise fun k l => Disjoint (range (d k)) (range (d l))) ∧
      (range j)ᶜ = range fun k => d k 0 := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · refine ⟨W, ‹_›, id, fun k => isEmptyElim k, ‹_›, ?_, .id, isEmptyElim, isEmptyElim,
      isEmptyElim, by rw [range_id, compl_univ, range_eq_empty]⟩
    rw [iUnion_of_empty, compl_empty] at hK
    exact ⟨hK⟩
  let _ : TopologicalSpace κ := ⊥
  have : DiscreteTopology κ := ⟨rfl⟩
  have : Nonempty (κ × ℂ) := ⟨(k₀, 0)⟩
  have huniq : ∀ {k l z w}, e k z = e l w → k = l ∧ z = w := by
    intro k l z w h
    obtain rfl : k = l := by_contra fun hne =>
      disjoint_left.1 (hd hne) (mem_range_self z) ⟨w, h.symm⟩
    exact ⟨rfl, (he k).injective h⟩
  -- the gluing data
  let U : TopologicalSpace.Opens (κ × ℂ) :=
    ⟨{p | p.2 ≠ 0}, isOpen_ne_fun continuous_snd continuous_const⟩
  let σ : κ × ℂ → W := fun p =>
    if h : p.2 ≠ 0 then e p.1 ⟨p.2, h⟩ else e k₀ ⟨1, one_ne_zero⟩
  have hσ : ∀ k (z : ({0}ᶜ : Set ℂ)), σ (k, z) = e k z := fun k z => dif_pos z.2
  have hσU : ∀ O : Set (κ × ℂ), σ '' (O ∩ U) = ⋃ k, e k '' {z | (k, (z : ℂ)) ∈ O} := by
    intro O
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨⟨k, z⟩, ⟨hO, hz⟩, rfl⟩
      exact ⟨k, ⟨z, hz⟩, hO, (hσ k ⟨z, hz⟩).symm⟩
    · rintro ⟨k, z, hz, rfl⟩
      exact ⟨(k, z), ⟨hz, z.2⟩, hσ k z⟩
  have hopen : ∀ O : Set (κ × ℂ), IsOpen O → IsOpen (σ '' (O ∩ U)) := fun O hO => by
    rw [hσU]
    exact isOpen_iUnion fun k => (he k).isOpenMap _
      (hO.preimage (continuous_const.prodMk continuous_subtype_val))
  have hinj : InjOn σ U := by
    rintro ⟨k, z⟩ hz ⟨l, w⟩ hw h
    rw [hσ k ⟨z, hz⟩, hσ l ⟨w, hw⟩] at h
    obtain ⟨rfl, h⟩ := huniq h
    exact congrArg (Prod.mk k) (congrArg Subtype.val h)
  have hc : ContinuousOn σ U := by
    refine continuousOn_prod_of_discrete_left.2 fun k => ?_
    rw [continuousOn_iff_continuous_domRestrict]
    exact (he k).continuous.congr fun z => (hσ k z).symm
  have hτ : ContinuousOn (invFunOn σ U) (σ '' U) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, hinj.leftInvOn_invFunOn hx]
    intro O hO
    rw [Filter.mem_map]
    filter_upwards [(hopen _ isOpen_interior).mem_nhds
      ⟨x, ⟨mem_interior_iff_mem_nhds.2 hO, hx⟩, rfl⟩] with y hy
    obtain ⟨x', ⟨hx', hx'U⟩, rfl⟩ := hy
    rw [mem_preimage, hinj.leftInvOn_invFunOn hx'U]
    exact interior_subset hx'
  let D : Manifold.OpenGluing (κ × ℂ) W := .ofInjOn U σ hinj hc
    (by simpa using hopen univ isOpen_univ) hτ
  have hDe : ∀ k (z : ({0}ᶜ : Set ℂ)), D.inl (k, (z : ℂ)) = D.inr (e k z) := fun k z =>
    D.inl_eq_inr_iff.2 ⟨z.2, hσ k z⟩
  refine ⟨D.Space, inferInstance, D.inr, fun k z => D.inl (k, z), ?_, ?_, D.isOpenEmbedding_inr,
    fun k => D.isOpenEmbedding_inl.comp ?_, hDe, fun k l hkl => ?_, ?_⟩
  · refine D.t2Space ?_
    rintro ⟨k, z⟩ y hz hy
    obtain rfl : z = 0 := not_not.1 hz
    refine ⟨{k} ×ˢ ball 0 1, (e k '' {z | ‖(z : ℂ)‖ ≤ 1})ᶜ, (isOpen_discrete _).prod isOpen_ball,
      (hcl k).isOpen_compl, ⟨rfl, by simp⟩, ?_, ?_⟩
    · rintro ⟨w, -, rfl⟩
      exact hy ⟨(k, w), w.2, hσ k w⟩
    · rintro ⟨l, w⟩ ⟨rfl, hw⟩ hwU h
      exact h ⟨⟨w, hwU⟩, (mem_ball_zero_iff.1 hw).le, (hσ l ⟨w, hwU⟩).symm⟩
  · refine D.compactSpace (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1)) hK ?_ ?_
    · rintro ⟨k, z⟩
      rcases le_or_gt ‖z‖ 1 with h | h
      · exact Or.inl ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩
      · have hz : z ≠ 0 := norm_pos_iff.1 (one_pos.trans h)
        refine Or.inr ⟨hz, fun h' => ?_⟩
        obtain ⟨l, w, hw, hwe⟩ := mem_iUnion.1 h'
        obtain ⟨-, rfl⟩ := huniq (hwe.trans (hσ k ⟨z, hz⟩))
        exact lt_asymm h hw
    · intro y
      by_cases hy : y ∈ ⋃ k, e k '' {z | ‖(z : ℂ)‖ < 1}
      · obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hy
        have hzU : (k, (z : ℂ)) ∈ (U : Set (κ × ℂ)) := z.2
        refine Or.inr ⟨⟨(k, z), z.2, hσ k z⟩, mem_univ _, ?_⟩
        change (invFunOn σ U (e k z)).2 ∈ _
        rw [← hσ, hinj.leftInvOn_invFunOn hzU]
        exact mem_closedBall_zero_iff.2 (le_of_lt hz)
      · exact Or.inl hy
  · refine .of_continuous_injective_isOpenMap (by fun_prop) (fun z w h => congrArg Prod.snd h) ?_
    intro O hO
    rw [← singleton_prod]
    exact (isOpen_discrete _).prod hO
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact hkl (congrArg Prod.fst (D.inl_injective hw)).symm
  · ext t
    constructor
    · intro ht
      obtain ⟨⟨k, z⟩ | y, rfl⟩ := D.surjective_proj t
      · by_cases hz : z = 0
        · exact ⟨k, by rw [hz]; rfl⟩
        · exact (ht ⟨e k ⟨z, hz⟩, (hDe k ⟨z, hz⟩).symm⟩).elim
      · exact (ht ⟨y, rfl⟩).elim
    · rintro ⟨k, rfl⟩ ⟨y, hy⟩
      exact (D.inl_eq_inr_iff.1 hy.symm).1 rfl

/-- The homology of finitely many disjoint open copies of a space. -/
theorem isHomologyFinite_iUnion_range {X Y κ : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Finite κ] {d : κ → Y → X} (hd : ∀ k, IsOpenEmbedding (d k))
    (hdisj : Pairwise fun k l => Disjoint (range (d k)) (range (d l))) {N : ℕ}
    (hY : IsHomologyFinite Y N) :
    ∃ N', N ≤ N' ∧ IsHomologyFinite ↥(⋃ k, range (d k)) N' ∧
      eulerCharacteristic ↥(⋃ k, range (d k)) = Nat.card κ * eulerCharacteristic Y := by
  have := Fintype.ofFinite κ
  have e := fun k => (hd k).isEmbedding.toHomeomorph
  obtain ⟨N', hN, h1, h2⟩ := exists_isHomologyFinite_of_parts (fun k => range (d k))
    (fun k => (hd k).isOpen_range) hdisj Finset.univ fun k _ => hY.of_homeomorph (e k)
  have hU : (⋃ k ∈ (Finset.univ : Finset κ), range (d k)) = ⋃ k, range (d k) := by simp
  rw [hU] at h1 h2
  refine ⟨N', hN, h1, h2.trans ?_⟩
  rw [Finset.sum_congr rfl fun k _ => (eulerCharacteristic_eq_of_homeomorph (e k)).symm]
  simp [Nat.card_eq_fintype_card]

/-- The punctured plane has Euler characteristic zero. -/
theorem isHomologyFinite_puncturedPlane :
    ∃ N, IsHomologyFinite ({0}ᶜ : Set ℂ) N ∧ eulerCharacteristic ({0}ᶜ : Set ℂ) = 0 := by
  have := (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, mem_Ioi.2 one_pos⟩
  obtain ⟨h1, h2⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
    (isHomologyFinite_of_contractibleSpace (X := Ioi (0 : ℝ)))
  let c : ({0}ᶜ : Set ℂ) ≃ₜ Circle × Ioi (0 : ℝ) := homeomorphUnitSphereProd ℂ
  exact ⟨_, h1.of_homeomorph c.symm, (eulerCharacteristic_eq_of_homeomorph c).trans h2⟩

/-- **The Euler characteristic after filling the ends**: each disc adds one. -/
theorem eulerCharacteristic_filling {T W κ : Type} [TopologicalSpace T] [TopologicalSpace W]
    [Finite κ] {j : W → T} {d : κ → ℂ → T} {e : κ → ({0}ᶜ : Set ℂ) → W} (hj : IsOpenEmbedding j)
    (hd : ∀ k, IsOpenEmbedding (d k)) (he : ∀ k, IsOpenEmbedding (e k))
    (hde : ∀ k (z : ({0}ᶜ : Set ℂ)), d k z = j (e k z))
    (hdisj : Pairwise fun k l => Disjoint (range (d k)) (range (d l)))
    (hcov : (range j)ᶜ = range fun k => d k 0) {N : ℕ} (hW : IsHomologyFinite W N) :
    eulerCharacteristic T = eulerCharacteristic W + Nat.card κ := by
  have hd0 : ∀ k, d k 0 ∉ range j := fun k => hcov.ge ⟨k, rfl⟩
  have hedisj : Pairwise fun k l => Disjoint (range (j ∘ e k)) (range (j ∘ e l)) :=
    fun k l hkl => (hdisj hkl).mono (by rintro _ ⟨z, rfl⟩; exact ⟨z, hde k z⟩)
      (by rintro _ ⟨z, rfl⟩; exact ⟨z, hde l z⟩)
  obtain ⟨M, hM, hM0⟩ := isHomologyFinite_puncturedPlane
  obtain ⟨N₁, -, h1, h1χ⟩ := isHomologyFinite_iUnion_range hd hdisj
    (isHomologyFinite_of_contractibleSpace (X := ℂ))
  obtain ⟨N₂, -, h2, h2χ⟩ := isHomologyFinite_iUnion_range (fun k => hj.comp (he k)) hedisj hM
  have hI : range j ∩ (⋃ k, range (d k)) = ⋃ k, range (j ∘ e k) := by
    ext t
    simp only [mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨ht, k, z, rfl⟩
      have hz : z ∈ ({0}ᶜ : Set ℂ) := fun h => hd0 k (mem_singleton_iff.1 h ▸ ht)
      exact ⟨k, ⟨z, hz⟩, (hde k ⟨z, hz⟩).symm⟩
    · rintro ⟨k, z, rfl⟩
      exact ⟨mem_range_self _, k, z, hde k z⟩
  have hU : interior (range j) ∪ interior (⋃ k, range (d k)) = univ := by
    rw [hj.isOpen_range.interior_eq, (isOpen_iUnion fun k => (hd k).isOpen_range).interior_eq]
    refine eq_univ_of_forall fun t => or_iff_not_imp_left.2 fun ht => ?_
    obtain ⟨k, rfl⟩ := hcov.le ht
    exact mem_iUnion.2 ⟨k, mem_range_self _⟩
  rw [← hI] at h2 h2χ
  let L := max N (max N₁ N₂)
  have h3 := (IsHomologyFinite.of_cover (N := L) _ _ hU
    ((hW.of_homeomorph hj.isEmbedding.toHomeomorph).mono (by omega)) (h1.mono (by omega))
    (h2.mono (by omega))).2
  rw [h3, h2χ, h1χ, hM0, ← eulerCharacteristic_eq_of_homeomorph hj.isEmbedding.toHomeomorph,
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace ℂ]
  ring

/-- The sign of a side of a band. -/
def sideSign (b : Bool) : ℝ := bif b then 1 else -1

/-- The sign is an involution. -/
theorem sideSign_mul_self (b : Bool) : sideSign b * sideSign b = 1 := by
  cases b <;> simp [sideSign]

/-- The sign is not zero. -/
theorem sideSign_ne_zero (b : Bool) : sideSign b ≠ 0 := by
  cases b <;> simp [sideSign]

/-- A side of the standard band as a punctured plane, the rim at the puncture. -/
def bandSide (b : Bool) (z : ({0}ᶜ : Set ℂ)) : Circle × ℝ :=
  ((homeomorphUnitSphereProd ℂ z).1, sideSign b * (homeomorphUnitSphereProd ℂ z).2)

/-- The height of a point of a side is, up to sign, its distance from the puncture. -/
@[simp]
theorem bandSide_snd (b : Bool) (z : ({0}ᶜ : Set ℂ)) :
    (bandSide b z).2 = sideSign b * ‖(z : ℂ)‖ := by
  simp [bandSide]

/-- A point of the standard band lies on one side only. -/
theorem eq_of_bandSide_eq {b b' : Bool} {z w : ({0}ᶜ : Set ℂ)} (h : bandSide b z = bandSide b' w) :
    b = b' := by
  have h1 := congrArg Prod.snd h
  have hz : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 z.2
  have hw : 0 < ‖(w : ℂ)‖ := norm_pos_iff.2 w.2
  rw [bandSide_snd, bandSide_snd] at h1
  cases b <;> cases b' <;> simp [sideSign] at h1 ⊢ <;> linarith

/-- A nonzero number is on one of the two sides. -/
theorem exists_sideSign_mul_pos {t : ℝ} (ht : t ≠ 0) : ∃ b, sideSign b * t = |t| := by
  rcases lt_or_gt_of_ne ht with h | h
  · exact ⟨false, by simp [sideSign, abs_of_neg h]⟩
  · exact ⟨true, by simp [sideSign, abs_of_pos h]⟩

/-- A side of the standard band is open. -/
theorem isOpenEmbedding_bandSide (b : Bool) : IsOpenEmbedding (bandSide b) := by
  have h1 : IsOpenEmbedding fun p : Circle × Ioi (0 : ℝ) => (p.1, sideSign b * (p.2 : ℝ)) :=
    IsOpenEmbedding.id.prodMap ((Homeomorph.mulLeft₀ _ (sideSign_ne_zero b)).isOpenEmbedding.comp
      isOpen_Ioi.isOpenEmbedding_subtypeVal)
  let c : ({0}ᶜ : Set ℂ) ≃ₜ Circle × Ioi (0 : ℝ) := homeomorphUnitSphereProd ℂ
  exact h1.comp c.isOpenEmbedding

/-- The points of a side of the standard band. -/
theorem exists_bandSide_eq {b : Bool} {p : Circle × ℝ} (hp : 0 < sideSign b * p.2) :
    ∃ z : ({0}ᶜ : Set ℂ), ‖(z : ℂ)‖ = sideSign b * p.2 ∧ bandSide b z = p := by
  let c : ({0}ᶜ : Set ℂ) ≃ₜ Circle × Ioi (0 : ℝ) := homeomorphUnitSphereProd ℂ
  let z := c.symm (p.1, ⟨sideSign b * p.2, hp⟩)
  have hz : c z = (p.1, ⟨sideSign b * p.2, hp⟩) := c.apply_symm_apply _
  have h2 : bandSide b z = ((c z).1, sideSign b * ((c z).2 : ℝ)) := rfl
  have h3 : ‖(z : ℂ)‖ = ((c z).2 : ℝ) := (homeomorphUnitSphereProd_apply_snd_coe ℂ z).symm
  refine ⟨z, by rw [h3, hz], ?_⟩
  rw [h2, hz]
  exact Prod.ext rfl (by simp only; rw [← mul_assoc, sideSign_mul_self, one_mul])

/-- **Cutting a surface along disjoint curves and filling the holes.**  Cut a compact surface along
the middle curves of disjoint open annuli.  What is left is open in a compact surface, where each
side `e k` of a curve has become a disc `d k` without its centre. -/
theorem exists_opened {S : Type u} [TopologicalSpace S] [T2Space S] [CompactSpace S] {ι : Type}
    [Finite ι] {A : ι → Circle × ℝ → S} (hA : ∀ i, IsOpenEmbedding (A i))
    (hd : Pairwise fun i k => Disjoint (range (A i)) (range (A k))) {C : Set S}
    (hC : C = ⋃ i, A i '' (univ ×ˢ {0})) :
    ∃ e : ι × Bool → ({0}ᶜ : Set ℂ) → ↥Cᶜ, (∀ k z, (e k z : S) = A k.1 (bandSide k.2 z)) ∧
      (∀ k, IsOpenEmbedding (e k)) ∧ (Pairwise fun k l => Disjoint (range (e k)) (range (e l))) ∧
      ∃ (T : Type u) (_ : TopologicalSpace T) (j : ↥Cᶜ → T) (d : ι × Bool → ℂ → T), T2Space T ∧
        CompactSpace T ∧ IsOpenEmbedding j ∧ (∀ k, IsOpenEmbedding (d k)) ∧
        (∀ k (z : ({0}ᶜ : Set ℂ)), d k z = j (e k z)) ∧
        (Pairwise fun k l => Disjoint (range (d k)) (range (d l))) ∧
        (range j)ᶜ = range fun k => d k 0 := by
  have huniq : ∀ {i k p q}, A i p = A k q → i = k ∧ p = q := by
    intro i k p q h
    obtain rfl : i = k := by_contra fun hne =>
      disjoint_left.1 (hd hne) (mem_range_self p) ⟨q, h.symm⟩
    exact ⟨rfl, (hA i).injective h⟩
  have hAC : ∀ i p, A i p ∈ C ↔ p.2 = 0 := fun i p => by
    rw [hC]
    refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, p, ⟨mem_univ _, h⟩, rfl⟩⟩
    obtain ⟨k, q, ⟨-, hq⟩, hqe⟩ := mem_iUnion.1 h
    obtain ⟨-, rfl⟩ := huniq hqe
    exact hq
  have hcomp : ∀ K : Set ℝ, IsCompact K → IsClosed (⋃ i, A i '' (univ ×ˢ K)) := fun K hK =>
    isClosed_iUnion_of_finite fun i =>
      ((isCompact_univ.prod hK).image (hA i).continuous).isClosed
  have hCo : IsOpen Cᶜ := (hC ▸ hcomp {0} isCompact_singleton).isOpen_compl
  have hside : ∀ (k : ι × Bool) (z : ({0}ᶜ : Set ℂ)), A k.1 (bandSide k.2 z) ∈ Cᶜ := fun k z h => by
    have := (hAC _ _).1 h
    simp only [bandSide_snd, mul_eq_zero, sideSign_ne_zero, norm_eq_zero, false_or] at this
    exact z.2 this
  let e : ι × Bool → ({0}ᶜ : Set ℂ) → ↥Cᶜ := fun k z => ⟨A k.1 (bandSide k.2 z), hside k z⟩
  have he : ∀ k, IsOpenEmbedding (e k) := fun k =>
    (IsOpenEmbedding.of_comp_iff _ hCo.isOpenEmbedding_subtypeVal).1
      ((hA k.1).comp (isOpenEmbedding_bandSide k.2))
  have hed : Pairwise fun k l => Disjoint (range (e k)) (range (e l)) := by
    intro k l hkl
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    obtain ⟨h1, h2⟩ := huniq (congrArg Subtype.val hw)
    exact hkl (Prod.ext h1.symm (eq_of_bandSide_eq h2).symm)
  have hcl : ∀ k, IsClosed (e k '' {z | ‖(z : ℂ)‖ ≤ 1}) := by
    intro k
    have hB : IsClosed (A k.1 '' (univ ×ˢ ((fun t => sideSign k.2 * t) '' Icc 0 1))) :=
      ((isCompact_univ.prod (isCompact_Icc.image (by fun_prop))).image
        (hA k.1).continuous).isClosed
    convert hB.preimage (continuous_subtype_val (p := (· ∈ Cᶜ))) using 1
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨mem_univ _, ‖(z : ℂ)‖, ⟨norm_nonneg _, hz⟩, (bandSide_snd _ _).symm⟩, rfl⟩
    · rintro ⟨p, ⟨-, t, ht, htp⟩, hpx⟩
      have h1 : sideSign k.2 * p.2 = t := by
        rw [← htp]
        simp only [← mul_assoc, sideSign_mul_self, one_mul]
      have h0 : p.2 ≠ 0 := fun h => x.2 (hpx ▸ (hAC _ _).2 h)
      have ht0 : 0 < sideSign k.2 * p.2 := by
        rw [h1]
        refine lt_of_le_of_ne ht.1 fun h => h0 ?_
        rw [← htp, ← h]
        simp
      obtain ⟨z, hz, hzp⟩ := exists_bandSide_eq ht0
      exact ⟨z, by rw [mem_ofPred_eq, hz, h1]; exact ht.2, Subtype.ext (by rw [← hpx, ← hzp])⟩
  have hK : IsCompact (⋃ k, e k '' {z | ‖(z : ℂ)‖ < 1})ᶜ := by
    rw [Subtype.isCompact_iff]
    have hB : IsClosed (⋃ i, A i '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ :=
      (isOpen_iUnion fun i => (hA i).isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).isClosed_compl
    convert hB.isCompact using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ h
      obtain ⟨i, p, ⟨-, hp⟩, hpy⟩ := mem_iUnion.1 h
      have h0 : p.2 ≠ 0 := fun h => y.2 (hpy ▸ (hAC _ _).2 h)
      obtain ⟨b, hb⟩ := exists_sideSign_mul_pos h0
      obtain ⟨z, hz, hzp⟩ := exists_bandSide_eq (hb ▸ abs_pos.2 h0)
      exact hy (mem_iUnion.2 ⟨(i, b), z, by
        rw [mem_ofPred_eq, hz, hb]; exact abs_lt.2 hp, Subtype.ext (by rw [← hpy, ← hzp])⟩)
    · intro hx
      have hxC : x ∈ Cᶜ := fun h => by
        rw [hC] at h
        obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 h
        exact hx (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, by rw [mem_singleton_iff.1 hp]; norm_num⟩, rfl⟩)
      refine ⟨⟨x, hxC⟩, fun h => ?_, rfl⟩
      obtain ⟨k, z, hz, hze⟩ := mem_iUnion.1 h
      refine hx (mem_iUnion.2 ⟨k.1, _, ⟨mem_univ _, ?_⟩, congrArg Subtype.val hze⟩)
      rw [bandSide_snd, mem_Ioo, ← abs_lt, abs_mul, abs_norm]
      rcases k with ⟨i, b⟩
      cases b <;> simpa [sideSign] using hz
  exact ⟨e, fun _ _ => rfl, he, hed, exists_filling he hed hcl hK⟩

/-- **Surgery along `n` curves.**  Cut a compact surface along the middle curves of `n` disjoint
open annuli.  What is left is an open subset, with a finite complement, of a compact surface whose
Euler characteristic is larger by `2 n`. -/
theorem exists_surgery {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    (hS : ∀ x : S, IsPlanarAt x) {N : ℕ} (hSf : IsHomologyFinite S N) {ι : Type} [Finite ι]
    {A : ι → Circle × ℝ → S} (hA : ∀ i, IsOpenEmbedding (A i))
    (hd : Pairwise fun i k => Disjoint (range (A i)) (range (A k))) {C : Set S}
    (hC : C = ⋃ i, A i '' (univ ×ˢ {0})) :
    ∃ (T : Type) (_ : TopologicalSpace T) (j : ↥Cᶜ → T), T2Space T ∧ CompactSpace T ∧
      (∀ t : T, IsPlanarAt t) ∧ IsOpenEmbedding j ∧ (range j)ᶜ.Finite ∧
      eulerCharacteristic T = eulerCharacteristic S + 2 * Nat.card ι := by
  obtain ⟨e, hev, he, hed, T, hT, j, d, hT2, hTc, hj, hdo, hde, hdd, hcov⟩ := exists_opened hA hd hC
  have hCo : IsOpen Cᶜ := hC ▸ (isClosed_iUnion_of_finite fun i =>
    ((isCompact_univ.prod isCompact_singleton).image (hA i).continuous).isClosed).isOpen_compl
  refine ⟨T, hT, j, hT2, hTc, fun t => ?_, hj, hcov ▸ finite_range _, ?_⟩
  · by_cases ht : t ∈ range j
    · obtain ⟨x, rfl⟩ := ht
      exact ((isPlanarAt_subtype_iff hCo).1 (hS x)).map hj
    · obtain ⟨k, rfl⟩ := hcov.le ht
      exact (isPlanarAt_complex 0).map (hdo k)
  · obtain ⟨M, hM, hM0⟩ := isHomologyFinite_puncturedPlane
    obtain ⟨hB, hB0⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
      (isHomologyFinite_of_contractibleSpace (X := ℝ))
    obtain ⟨N₁, -, h1, h1χ⟩ := isHomologyFinite_iUnion_range hA hd hB
    obtain ⟨N₂, -, h2, h2χ⟩ := isHomologyFinite_iUnion_range
      (fun k => hCo.isOpenEmbedding_subtypeVal.comp (he k)) (fun k l hkl => by
      refine disjoint_left.2 ?_
      rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
      exact disjoint_left.1 (hed hkl) (mem_range_self z) ⟨w, Subtype.ext hw⟩) hM
    have hI : Cᶜ ∩ (⋃ i, range (A i)) = ⋃ k, range (Subtype.val ∘ e k) := by
      ext x
      simp only [mem_inter_iff, mem_iUnion]
      constructor
      · rintro ⟨hx, i, p, rfl⟩
        have h0 : p.2 ≠ 0 := fun h => hx (hC ▸ mem_iUnion.2 ⟨i, p, ⟨mem_univ _, h⟩, rfl⟩)
        obtain ⟨b, hb⟩ := exists_sideSign_mul_pos h0
        obtain ⟨z, -, hzp⟩ := exists_bandSide_eq (hb ▸ abs_pos.2 h0)
        exact ⟨(i, b), z, (hev _ z).trans (congrArg (A i) hzp)⟩
      · rintro ⟨k, z, rfl⟩
        exact ⟨(e k z).2, k.1, _, (hev k z).symm⟩
    have hU : interior Cᶜ ∪ interior (⋃ i, range (A i)) = univ := by
      rw [hCo.interior_eq, (isOpen_iUnion fun i => (hA i).isOpen_range).interior_eq]
      refine eq_univ_of_forall fun x => or_iff_not_imp_left.2 fun hx => ?_
      obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 (hC.le (not_not.1 hx))
      exact mem_iUnion.2 ⟨i, mem_range_self _⟩
    rw [← hI] at h2 h2χ
    let L := max N (max N₁ N₂)
    have hW : IsHomologyFinite ↥Cᶜ L :=
      IsHomologyFinite.left_of_cover hU (hSf.mono (by omega)) (h2.mono (by omega))
    have h3 := (IsHomologyFinite.of_cover (N := L) _ _ hU hW (h1.mono (by omega))
      (h2.mono (by omega))).2
    rw [eulerCharacteristic_filling hj hdo he hde hdd hcov hW, h3, h1χ, h2χ, hB0, hM0,
      Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    push_cast
    ring

end FurtherTheory.CurveSurgery
