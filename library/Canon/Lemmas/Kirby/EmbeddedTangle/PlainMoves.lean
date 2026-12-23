/-
Kirby tangles without dotted unknots and the undotted tangles that draw them.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Pieces
import Canon.Lemmas.Kirby.EmbeddedTangle.StackLaws
import Canon.Lemmas.FurtherNotions.KirbyHandles.Draws
import Canon.Lemmas.Tangle.CurveLevels
import Canon.Lemmas.Tangle.FramedEndSets
import Canon.Lemmas.Tangle.FramedRound
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Lemmas.Tangle.WidenBox

/-!
# Kirby tangles without dotted unknots

A Kirby tangle in the cube without dotted unknots is plain.  It is drawn by one undotted tangle,
which determines it up to isotopy.

## Main results

* `Kirby.CubeTangle.IsPlain.isIsotopic`: uniqueness up to isotopy.
* `Kirby.CubeTangle.IsPlain.stack`, `Kirby.CubeTangle.IsPlain.halves`: plain Kirby tangles on top of
  each other and side by side.
-/

open CategoryTheory MonoidalCategory Function Metric Set TangleB Manifold
open FurtherNotions.KirbyHandles

noncomputable section

namespace FurtherNotions.KirbyHandles.Undotted

/-- The undotted tangle of a framed tangle with the blackboard framing depends on its points. -/
theorem Draws.of_carrier_eq {A B : Undotted} {T : A ⟶ B} {a c a' c' : ℕ} {S : FramedTangleB a c}
    {S' : FramedTangleB a' c'} (h : Draws T S) (hS : S.IsBlackboard) (hS' : S'.IsBlackboard)
    (hw : S.width = S'.width) (hh : S.height = S'.height) (hc : S.carrier = S'.carrier) :
    Draws T S' := by
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_carrier_eq hw hh hc
  obtain ⟨s, r, hR⟩ := exists_isReparam_reverse_of_carrier_eq hw hh hc
  have hb : (S.reverse s r).IsBlackboard :=
    ⟨fun i t ht => hS.1 i _ (revParam_mem_Icc _ ht), fun j t => hS.2 j _⟩
  exact (h.reverse s r).of_freeEndIsotopic
    (FramedTangleB.isReparam_of_isBlackboard hb hS' hR).fixedEndIsotopic.isotopic.freeEndIsotopic

end FurtherNotions.KirbyHandles.Undotted

namespace Kirby.CubeTangle

variable {X Y Z X₁ Y₁ X₂ Y₂ : Finset ℝ} {A B C D : Undotted} {T : A ⟶ B} {T' : B ⟶ C}
  {K K' : CubeTangle X Y}

/-- The end points of a Kirby tangle in the cube. -/
theorem range_endPoint (K : CubeTangle X Y) : range K.toKirbyTangle.endPoint =
    {p | p.2.1 = 0 ∧ (p.1 ∈ X ∧ p.2.2 = 0 ∨ p.1 ∈ Y ∧ p.2.2 = 1)} := by
  ext ⟨x, y, z⟩
  have h : (x, y, z) ∈ range K.toKirbyTangle.endPoint → y = 0 := by
    rintro ⟨e, he⟩
    have h := (K.toKirbyTangle.endPoint_mem_endLines e).2.2.1
    rwa [he] at h
  simp only [mem_ofPred_eq, K.mem_source_iff, K.mem_target_iff]
  constructor
  · intro hp
    obtain rfl := h hp
    rw [TangleB.range_endPoint, K.height_eq] at hp
    obtain ⟨hp, rfl | rfl⟩ := hp
    exacts [⟨rfl, Or.inl ⟨hp, rfl⟩⟩, ⟨rfl, Or.inr ⟨hp, rfl⟩⟩]
  · rw [TangleB.range_endPoint, K.height_eq]
    rintro ⟨rfl, ⟨hp, rfl⟩ | ⟨hp, rfl⟩⟩
    exacts [⟨hp, Or.inl rfl⟩, ⟨hp, Or.inr rfl⟩]

/-- **Plain Kirby tangles drawn by one undotted tangle are isotopic.** -/
theorem IsPlain.isIsotopic (h : K.IsPlain T) (h' : K'.IsPlain T) : K.IsIsotopic K' := by
  have key : ∀ {a c a' c' : ℕ} {S : FramedTangleB a c} {S' : FramedTangleB a' c'},
      Undotted.Draws T S → Undotted.Draws T S' → S.IsBlackboard → S'.IsBlackboard →
      S.toTangleB.HasVerticalEnds → S'.toTangleB.HasVerticalEnds → S.width = S'.width →
      S.height = S'.height → range S.endPoint = range S'.endPoint →
      ∃ Θ, IsSupportedFamily (openBox S.width S.height) Θ ∧
        pushPair (Θ 1) '' halfPlanes S = halfPlanes S' := by
    intro a c a' c' S S' h h' hb hb' hv hv' hw hh he
    obtain ⟨rfl, rfl⟩ := h.components h'
    obtain ⟨s, r, hi⟩ := h.exists_reverse h'
    have hR : (S.reverse s r).IsBlackboard :=
      ⟨fun i t ht => hb.1 i _ (revParam_mem_Icc _ ht), fun j t => hb.2 j _⟩
    have hc : (S.reverse s r).carrier = S.carrier := carrier_reverse _ s r
    have he' : range (S.reverse s r).endPoint = range S.endPoint := range_endPoint_congr rfl hc
    obtain ⟨Θ, -, hΘ, -, ho, hF, -⟩ :=
      FurtherNotions.RelativeHandlebody.exists_supportedFamily_of_isInnerIsotopic
        (FramedTangleB.IsInnerIsotopic.of_fixedEndIsotopic
          (hi.fixedEndIsotopic_of_endPoints_eq hw hh (he'.trans he)) (hv.reverse s r) hv'
            hR.hasBlackboardEnds hb'.hasBlackboardEnds)
    refine ⟨Θ, hΘ, ?_⟩
    rw [← image_halfPlanes (hΘ.bijective 1).1 ho hF]
    congr 1
    exact halfPlanes_eq_of_carrier_eq rfl rfl hc.symm fun p hp =>
      ⟨_, mem_halfPlanes_of_isBlackboard hb hp,
        mem_halfPlanes_of_isBlackboard hR (hc.symm.subset hp)⟩
  obtain ⟨Θ, hΘ, hp⟩ := key h.2 h'.2 K.toKirbyTangle.isBlackboard K'.toKirbyTangle.isBlackboard
    K.hasVerticalEnds K'.hasVerticalEnds (K.width_eq.trans K'.width_eq.symm)
    (K.height_eq.trans K'.height_eq.symm) (K.range_endPoint.trans K'.range_endPoint.symm)
  rw [K.width_eq, K.height_eq] at hΘ
  exact ⟨Θ, hΘ, hp, by rw [h.1, h'.1, image_empty]⟩

/-! ### Plain Kirby tangles on top of each other and side by side -/

/-- A vertical juxtaposition is vertical where its parts meet. -/
theorem IsStack.isVerticalAt {K₁ : CubeTangle X Z} {K₂ : CubeTangle Z Y} (h : K₁.IsStack K₂ K) :
    K.toKirbyTangle.IsVerticalAt (1 / 2) := by
  obtain ⟨δ, hδ, hs⟩ := h.isSeam_half.1
  have key : ∀ x y, ∀ z ∈ Icc (0 : ℝ) 1, |z - 1 / 2| < δ →
      ((x, y, z) ∈ K.undotted ↔ x ∈ Z ∧ y = 0) := fun x y z hz hzδ => by
    rw [hs z hz hzδ, h.mem_undotted_iff, mul_one_div_cancel two_ne_zero, sub_self,
      mem_undotted_one_iff, mem_undotted_zero_iff, or_self]
  refine K.toKirbyTangle.isVerticalAt_of_lines (ζ₀ := 1 / 2 - δ) (ζ₁ := 1 / 2 + δ) (by linarith)
    (by linarith) fun q hq hz₀ hz₁ => ?_
  have hq' := (key q.1 q.2.1 q.2.2 (mem_Icc_of_mem_undotted hq)
    (abs_lt.2 ⟨by linarith, by linarith⟩)).1 hq
  exact ⟨hq'.2, fun z h₃ h₄ h₅ h₆ => (key _ _ _ ⟨h₅.le, K.height_eq ▸ h₆.le⟩
    (abs_lt.2 ⟨by linarith, by linarith⟩)).2 ⟨hq'.1, rfl⟩⟩

/-- **Plain Kirby tangles on top of each other** are drawn by the composite. -/
theorem IsPlain.stack {K₁ : CubeTangle X Z} {K₂ : CubeTangle Z Y} (h₁ : K₁.IsPlain T)
    (h₂ : K₂.IsPlain T') (h : K₁.IsStack K₂ K) : K.IsPlain (T ≫ T') := by
  refine ⟨by rw [h.2, h₁.1, h₂.1, image_empty, image_empty, union_empty], ?_⟩
  have hb := K.toKirbyTangle.isBlackboard
  have hslab : ∀ {a c : ℕ} {S : FramedTangleB a c} {z₀ z₁ : ℝ},
      S.IsSlabOf K.toKirbyTangle.toFramedTangleB z₀ z₁ → ∀ {x y z : ℝ}, (x, y, z) ∈ S.carrier ↔
        (x, y, z + z₀) ∈ K.undotted ∧ z ∈ Icc 0 (z₁ - z₀) := fun {a c S z₀ z₁} hS {x y z} => by
    rw [undotted, ← image_fst_orientedCarrier, ← image_fst_orientedCarrier]
    constructor
    · rintro ⟨⟨_, v⟩, hv, rfl⟩
      obtain ⟨h₃, h₄⟩ := (hS.2.2.1 _ v).1 hv
      exact ⟨⟨_, h₃, by simp⟩, h₄⟩
    · rintro ⟨⟨⟨_, v⟩, hv, rfl⟩, hz⟩
      exact ⟨_, (hS.2.2.1 (x, y, z) v).2 ⟨by simpa using hv, hz⟩, rfl⟩
  have hv := K.hasVerticalEnds
  have hh := K.height_eq
  obtain ⟨a₁, c₁, S₁, hS₁⟩ := FramedTangleB.exists_isSlabOf le_rfl (half_pos one_pos)
    (by rw [hh]; norm_num) (hv.isVerticalAt (Or.inl rfl)) h.isVerticalAt (hb.isFlatAt _)
      (hb.isFlatAt _)
  obtain ⟨a₂, c₂, S₂, hS₂⟩ := FramedTangleB.exists_isSlabOf (half_pos one_pos).le
    (by rw [hh]; norm_num) le_rfl h.isVerticalAt (hv.isVerticalAt (Or.inr rfl)) (hb.isFlatAt _)
      (hb.isFlatAt _)
  have hP := hS₁.isProduct hS₂ K.toKirbyTangle.isSlabOf_self (half_pos one_pos).le
    (by rw [hh]; norm_num)
  have key : ∀ {a c a' c' : ℕ} {A B : Undotted} {T : A ⟶ B} {R : FramedTangleB a c}
      {S : FramedTangleB a' c'} {z₀ z₁ : ℝ}, Undotted.Draws T R → R.IsBlackboard → R.width = 1 →
      R.height = 1 → S.IsSlabOf K.toKirbyTangle.toFramedTangleB z₀ z₁ → z₁ - z₀ = 1 / 2 →
      (∀ x y z, (x, y, z) ∈ R.carrier ↔ (x, y, z / 2) ∈ S.carrier) → Undotted.Draws T S := by
    intro a c a' c' A B T R S z₀ z₁ hR hRb hRw hRh hS hz hc
    have hi := isIncrDiffeo_half
    refine (hR.of_freeEndIsotopic (R.isotopic_rescale isIncrDiffeo_id hi rfl
      (zero_div 2)).freeEndIsotopic).of_carrier_eq (hRb.rescale _ _ _ _)
        (FramedTangleB.isBlackboard_of_forall_mem_framing
          (fun p ν hq => ((hS.2.2.2 p ν).1 hq).1) hb) (hRw.trans (K.width_eq.symm.trans hS.1.symm))
            ((congrArg (· / 2) hRh).trans (hz.symm.trans hS.2.1.symm)) ?_
    refine (image_carrier_rescale R.toTangleB isIncrDiffeo_id hi rfl (zero_div 2)).trans ?_
    ext ⟨x, y, z⟩
    rw [show z = 2 * z / 2 by ring, ← hc]
    refine ⟨?_, fun h => ⟨_, h, rfl⟩⟩
    rintro ⟨⟨x', y', z'⟩, hq, e⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, e⟩ := e
    obtain rfl : z' = 2 * z := by linarith
    exact hq
  refine Undotted.Draws.comp (key h₁.2 K₁.toKirbyTangle.isBlackboard K₁.width_eq K₁.height_eq hS₁
    (by norm_num) fun x y z => ?_) (key h₂.2 K₂.toKirbyTangle.isBlackboard K₂.width_eq K₂.height_eq
      hS₂ (by rw [hh]; norm_num) fun x y z => ?_) hP
  · rw [hslab hS₁, h.mem_undotted_iff, add_zero, mul_div_cancel₀ _ two_ne_zero, sub_zero]
    constructor
    · intro hp
      obtain ⟨h₃, h₄⟩ := mem_Icc_of_mem_undotted hp
      exact ⟨Or.inl hp, div_nonneg h₃ two_pos.le, div_le_div_of_nonneg_right h₄ two_pos.le⟩
    · rintro ⟨hp | hp, h₃, h₄⟩
      · exact hp
      · have h₅ : 0 ≤ z - 1 := (mem_Icc_of_mem_undotted hp).1
        obtain rfl : z = 1 := by linarith
        rw [sub_self, mem_undotted_zero_iff] at hp
        exact K₁.mem_undotted_one_iff.2 hp
  · rw [hslab hS₂, h.mem_undotted_iff, hh, show 2 * (z / 2 + 1 / 2) = z + 1 by ring,
      add_sub_cancel_right]
    constructor
    · intro hp
      obtain ⟨h₃, h₄⟩ := mem_Icc_of_mem_undotted hp
      exact ⟨Or.inr hp, by linarith, by linarith⟩
    · rintro ⟨hp | hp, h₃, h₄⟩
      · have h₅ : z + 1 ≤ 1 := (mem_Icc_of_mem_undotted hp).2
        obtain rfl : z = 0 := by linarith
        rw [zero_add, mem_undotted_one_iff] at hp
        exact K₂.mem_undotted_zero_iff.2 hp
      · exact hp

/-- **Plain Kirby tangles side by side** are drawn by the tensor product. -/
theorem IsPlain.halves {S : C ⟶ D} {K₁ : CubeTangle X₁ Y₁} {K₂ : CubeTangle X₂ Y₂}
    (h₁ : K₁.IsPlain T) (h₂ : K₂.IsPlain S) (h : K₁.IsHalves K₂ K) : K.IsPlain (T ⊗ₘ S) := by
  refine ⟨by rw [h.2, h₁.1, h₂.1, image_empty, image_empty, union_empty], ?_⟩
  have hi := isIncrDiffeo_half
  have key : ∀ {X Y : Finset ℝ} {A B : Undotted} {T : A ⟶ B} {K : CubeTangle X Y}, K.IsPlain T →
      ∃ R : FramedTangleB K.arcs K.circles, Undotted.Draws T R ∧ R.IsBlackboard ∧ R.width = 1 / 2 ∧
        R.height = 1 ∧ R.carrier = (fun q => (q.1 / 2, q.2)) '' K.undotted := fun {X Y A B T K} h =>
    ⟨_, h.2.of_freeEndIsotopic (K.toKirbyTangle.isotopic_rescale hi isIncrDiffeo_id
      (zero_div 2) rfl).freeEndIsotopic, K.toKirbyTangle.isBlackboard.rescale _ _ _ _,
        congrArg (· / 2) K.width_eq, K.height_eq,
          image_carrier_rescale K.toKirbyTangle.toTangleB hi isIncrDiffeo_id (zero_div 2) rfl⟩
  obtain ⟨R₁, hR₁, hb₁, hw₁, hh₁, hc₁⟩ := key h₁
  obtain ⟨R₂, hR₂, hb₂, hw₂, hh₂, hc₂⟩ := key h₂
  have hP := FramedTangleB.isTensor_tensor R₁ R₂ (hh₁.trans hh₂.symm)
  refine (hR₁.tensor hR₂ hP).of_carrier_eq (FramedTangleB.tensor_isBlackboard hb₁ hb₂ _)
    K.toKirbyTangle.isBlackboard ?_ ?_ ?_
  · rw [hP.1.2.2.1, hw₁, hw₂, K.width_eq]
    norm_num
  · rw [hP.1.2.1, hh₁, K.height_eq]
  · rw [hP.1.carrier_eq, hc₁, hc₂, hw₁, image_image]
    refine Eq.trans ?_ h.1.symm
    congr 1
    refine image_congr fun q _ => ?_
    ext <;> simp [add_div]

end Kirby.CubeTangle

end
