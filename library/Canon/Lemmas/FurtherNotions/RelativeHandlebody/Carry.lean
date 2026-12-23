/-
The image of a relative 2-handlebody under an isotopy of its front face.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Composition

/-!
# Relative 2-handlebodies carried by an isotopy of the front face

An isotopy of the front face carries the feet of the 1-handles and the framed link of a relative
2-handlebody to those of another one, which is isotopic to it.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Handlebody.carryTo`: the image of a relative 2-handlebody under an
  isotopy of the front face, when the feet of the new 1-handles are given.
* `FurtherNotions.RelativeHandlebody.Handlebody.carry`: the same with the images of the feet.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsCarriedTo.isEmbedding`: the isotopy identifies the
  front boundaries.
* `FurtherNotions.RelativeHandlebody.Handlebody.isIsotopic_carryTo`: the image is isotopic to the given
  handlebody.
* `FurtherNotions.RelativeHandlebody.Handlebody.trace_carryTo`: its framed link is drawn as the image of
  the given one.
-/

open Set Function Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s t : ℕ}

/-- Some of the feet of handles are feet of handles again. -/
theorem IsFeet.mono {A B : Set AttachingMap} (h : IsFeet B) (hAB : A ⊆ B) : IsFeet A where
  finite := h.finite.subset hAB
  contDiff φ hφ := h.contDiff φ (hAB hφ)
  injective φ hφ ψ hψ := h.injective φ (hAB hφ) ψ (hAB hψ)
  det_false_pos φ hφ := h.det_false_pos φ (hAB hφ)
  det_true_neg φ hφ := h.det_true_neg φ (hAB hφ)

/-! ### Isotopies of the front face -/

namespace Handlebody.IsFaceIsotopy

variable {h h' : ℝ} {F : ℝ → Space → Space}

/-- Every map of an isotopy of the front face is smooth. -/
theorem contDiff_apply (hF : IsFaceIsotopy s t h h' F) (u : ℝ) : ContDiff ℝ ∞ (F u) :=
  hF.contDiff.comp (contDiff_const.prodMk contDiff_id)

/-- Every map of an isotopy of the front face is bijective. -/
theorem bijective (hF : IsFaceIsotopy s t h h' F) (u : ℝ) : Bijective (F u) := by
  obtain ⟨G, -, h1, h2⟩ := hF.exists_inverse u
  exact ⟨h1.injective, h2.surjective⟩

/-- Every map of an isotopy of the front face has an injective derivative at every point. -/
theorem injective_fderiv (hF : IsFaceIsotopy s t h h' F) (u : ℝ) (p : Space) :
    Injective (fderiv ℝ (F u) p) := by
  obtain ⟨G, hG, h1, -⟩ := hF.exists_inverse u
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have e : (fderiv ℝ G (F u p)).comp (fderiv ℝ (F u) p) = ContinuousLinearMap.id ℝ Space := by
    rw [← fderiv_comp p (hG.differentiable hn _) ((hF.contDiff_apply u).differentiable hn p),
      h1.comp_eq_id, fderiv_id]
  exact LeftInverse.injective (g := fderiv ℝ G (F u p)) fun v => DFunLike.congr_fun e v

/-- The maps of an isotopy of the front face preserve the orientation. -/
theorem det_pos (hF : IsFaceIsotopy s t h h' F) (u : ℝ) (p : Space) :
    0 < (fderiv ℝ (F u) p).det := by
  have hc : Continuous fun u => (fderiv ℝ (F u) p).det :=
    ContinuousLinearMap.continuous_det.comp
      (ContDiff.fderiv (n := 0) hF.contDiff (g := fun _ => p) contDiff_const (by simp)).continuous
  by_contra hle
  obtain ⟨w, hw⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨u, not_lt.1 hle⟩ ⟨0, by
    show 0 ≤ (fderiv ℝ (F 0) p).det
    rw [hF.zero, fderiv_id]
    exact (LinearMap.det_id (M := Space)).ge.trans' zero_le_one⟩
  exact (LinearMap.bot_lt_ker_of_det_eq_zero hw).ne'
    (LinearMap.ker_eq_bot.2 (hF.injective_fderiv w p))

/-- The last map of an isotopy carries the feet on the ceiling to those on the new ceiling. -/
theorem apply_standardFoot (hF : IsFaceIsotopy s t h h' F) {i : ℕ} (hi : i < t) (b : Bool)
    {v : Space} (hv : v ∈ closedBall (0 : Space) 2) :
    F 1 (standardFoot i h b v) = standardFoot i h' b v := by
  obtain ⟨c, hc, hF'⟩ := hF.ceiling
  rw [hF' 1 _ (Or.inr ⟨_, ⟨i, hi, rfl⟩, b, v, hv, rfl⟩), hc]
  exact (congrFun₂ (raise_standardFoot (h' - h) i h) b v).trans (by rw [add_sub_cancel])

/-- The last map of an isotopy carries the slab to the new slab. -/
theorem apply_mem_slab_iff (hF : IsFaceIsotopy s t h h' F) {p : Space} :
    F 1 p ∈ slab h' ↔ p ∈ slab h := by
  obtain ⟨c, hc, hF'⟩ := hF.ceiling
  have h1 : 0 < F 1 p 2 ↔ 0 < p 2 := by
    rw [← not_iff_not, not_lt, not_lt]
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · rwa [← (hF.bijective 1).1 (hF.floor 1 _ (Or.inl hp))]
    · rwa [hF.floor 1 _ (Or.inl hp)]
  have h2 : F 1 p 2 < h' ↔ p 2 < h := by
    rw [← not_iff_not, not_lt, not_lt]
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · have hq : h ≤ raise (-c 1) (F 1 p) 2 := by
        rw [raise_apply_two, hc]
        linarith
      have e := hF' 1 _ (Or.inl hq)
      rw [raise_raise, neg_add_cancel, raise_zero, id] at e
      rwa [(hF.bijective 1).1 e] at hq
    · rw [hF' 1 _ (Or.inl hp), raise_apply_two, hc]
      have hp' : h ≤ p 2 := hp
      linarith
  exact and_congr h1 h2

end Handlebody.IsFaceIsotopy

open Handlebody

/-! ### The image of a handlebody -/

namespace OneHandlebody

variable (V : OneHandlebody s t) {h' : ℝ} {F : ℝ → Space → Space}

include V in
/-- The feet of the handles on the floor and on the ceiling of a slab of any height at least `1`. -/
theorem isFeet_standardFeet_union (hh : 1 ≤ h') :
    IsFeet (standardFeet s 0 ∪ standardFeet t h') := by
  have h1 : IsFeet (standardFeet s 0) :=
    V.isFeet.mono (subset_union_left.trans subset_union_left)
  have h2 : IsFeet (standardFeet t h') := by
    have e := raiseFeet_standardFeet (h' - V.height) t V.height
    rw [add_sub_cancel] at e
    rw [← e]
    exact (V.isFeet.mono subset_union_right).raise _
  refine h1.union h2 fun φ hφ ψ hψ b c v hv w hw e => ?_
  have h3 := abs_le.1 (abs_sub_le_of_mem_standardFeet hφ b hv)
  have h4 := abs_le.1 (abs_sub_le_of_mem_standardFeet hψ c hw)
  rw [e] at h3
  linarith

/-- The 1-handles carried by an isotopy of the front face. -/
def carry (hF : IsFaceIsotopy s t V.height h' F) (hh : 1 ≤ h') : OneHandlebody s t where
  height := h'
  one_le_height := hh
  handles := (fun φ b v => F 1 (φ b v)) '' V.handles
  isFeet := by
    have hV : IsFeet V.handles := V.isFeet.mono (subset_union_right.trans subset_union_left)
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hd : ∀ φ ∈ V.handles, ∀ b v, (fderiv ℝ (fun v => F 1 (φ b v)) v).det =
        (fderiv ℝ (F 1) (φ b v)).det * (fderiv ℝ (φ b) v).det := fun φ hφ b v => by
      rw [← comp_def (F 1), fderiv_comp v ((hF.contDiff_apply 1).differentiable hn _)
        ((hV.contDiff φ hφ b).differentiable hn v)]
      exact LinearMap.det_comp _ _
    have h1 : IsFeet ((fun φ b v => F 1 (φ b v)) '' V.handles) :=
      { finite := hV.finite.image _
        contDiff := by
          rintro _ ⟨φ, hφ, rfl⟩ b
          exact (hF.contDiff_apply 1).comp (hV.contDiff φ hφ b)
        injective := by
          rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩ b c v hv w hw e
          obtain ⟨rfl, h1, h2⟩ := hV.injective φ hφ ψ hψ b c v hv w hw ((hF.bijective 1).1 e)
          exact ⟨rfl, h1, h2⟩
        det_false_pos := by
          rintro _ ⟨φ, hφ, rfl⟩ v hv
          rw [hd φ hφ]
          exact mul_pos (hF.det_pos 1 _) (hV.det_false_pos φ hφ v hv)
        det_true_neg := by
          rintro _ ⟨φ, hφ, rfl⟩ v hv
          rw [hd φ hφ]
          exact mul_neg_of_pos_of_neg (hF.det_pos 1 _) (hV.det_true_neg φ hφ v hv) }
    rw [union_right_comm]
    refine (V.isFeet_standardFeet_union hh).union h1 ?_
    rintro φ hφ _ ⟨ψ, hψ, rfl⟩ b c v hv w hw e
    exfalso
    obtain ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ := hφ
    · rw [← hF.floor 1 _ (Or.inr ⟨_, ⟨i, hi, rfl⟩, b, v, hv, rfl⟩)] at e
      obtain ⟨rfl, -, -⟩ := V.isFeet.injective _ (Or.inl (Or.inl ⟨i, hi, rfl⟩)) ψ
        (Or.inl (Or.inr hψ)) b c v hv w hw ((hF.bijective 1).1 e)
      have := (V.mem_slab _ hψ b 0 (mem_closedBall_self zero_le_two)).1
      exact (standardFoot_zero_two i 0 b).not_gt this
    · rw [← hF.apply_standardFoot hi b hv] at e
      obtain ⟨rfl, -, -⟩ := V.isFeet.injective _ (Or.inr ⟨i, hi, rfl⟩) ψ
        (Or.inl (Or.inr hψ)) b c v hv w hw ((hF.bijective 1).1 e)
      have := (V.mem_slab _ hψ b 0 (mem_closedBall_self zero_le_two)).2
      exact (standardFoot_zero_two i V.height b).not_lt this
  mem_slab := by
    rintro _ ⟨φ, hφ, rfl⟩ b v hv
    exact hF.apply_mem_slab_iff.2 (V.mem_slab φ hφ b v hv)

end OneHandlebody

/-- The 1-handles of `V'` are those of `V` carried by the map `g`. -/
def OneHandlebody.IsCarriedTo (V V' : OneHandlebody s t) (g : Space → Space) : Prop :=
  (∀ φ ∈ V.handles, ∃ φ' ∈ V'.handles, ∀ b, EqOn (φ' b) (g ∘ φ b) (closedBall 0 2)) ∧
    ∀ φ' ∈ V'.handles, ∃ φ ∈ V.handles, ∀ b, EqOn (φ' b) (g ∘ φ b) (closedBall 0 2)

namespace OneHandlebody.IsCarriedTo

variable {V V' : OneHandlebody s t} {F : ℝ → Space → Space}

/-- Every foot of `V` is carried to a foot of `V'`, also on the floor and on the ceiling. -/
theorem exists_feet (h : V.IsCarriedTo V' (F 1)) (hF : IsFaceIsotopy s t V.height V'.height F)
    {φ : AttachingMap} (hφ : φ ∈ V.region.feet) :
    ∃ φ' ∈ V'.region.feet, ∀ b, EqOn (φ' b) (F 1 ∘ φ b) (closedBall 0 2) := by
  obtain (⟨i, hi, rfl⟩ | hφ) | ⟨i, hi, rfl⟩ := hφ
  · exact ⟨_, Or.inl (Or.inl ⟨i, hi, rfl⟩), fun b v hv =>
      (hF.floor 1 _ (Or.inr ⟨_, ⟨i, hi, rfl⟩, b, v, hv, rfl⟩)).symm⟩
  · obtain ⟨φ', hφ', e⟩ := h.1 φ hφ
    exact ⟨φ', Or.inl (Or.inr hφ'), e⟩
  · exact ⟨_, Or.inr ⟨i, hi, rfl⟩, fun b v hv => (hF.apply_standardFoot hi b hv).symm⟩

/-- Every foot of `V'` is the image of a foot of `V`, also on the floor and on the ceiling. -/
theorem exists_feet' (h : V.IsCarriedTo V' (F 1)) (hF : IsFaceIsotopy s t V.height V'.height F)
    {φ' : AttachingMap} (hφ' : φ' ∈ V'.region.feet) :
    ∃ φ ∈ V.region.feet, ∀ b, EqOn (φ' b) (F 1 ∘ φ b) (closedBall 0 2) := by
  obtain (⟨i, hi, rfl⟩ | hφ') | ⟨i, hi, rfl⟩ := hφ'
  · exact ⟨_, Or.inl (Or.inl ⟨i, hi, rfl⟩), fun b v hv =>
      (hF.floor 1 _ (Or.inr ⟨_, ⟨i, hi, rfl⟩, b, v, hv, rfl⟩)).symm⟩
  · obtain ⟨φ, hφ, e⟩ := h.2 φ' hφ'
    exact ⟨φ, Or.inl (Or.inr hφ), e⟩
  · exact ⟨_, Or.inr ⟨i, hi, rfl⟩, fun b v hv => (hF.apply_standardFoot hi b hv).symm⟩

/-- The last map of an isotopy of the front face that carries the 1-handles of `V` to those of `V'`
embeds the front boundary of `V` in that of `V'`. -/
theorem isEmbedding (h : V.IsCarriedTo V' (F 1)) (hF : IsFaceIsotopy s t V.height V'.height F) :
    V.region.IsEmbedding V'.region (F 1) where
  contDiff := hF.contDiff_apply 1
  injective_fderiv p _ := hF.injective_fderiv 1 p
  mem_outside p hp := by
    refine ⟨hF.apply_mem_slab_iff.2 hp.1, fun hq => ?_⟩
    simp only [mem_iUnion] at hq
    obtain ⟨ψ, hψ, b, v, hv, e⟩ := hq
    obtain ⟨φ, hφ, hφψ⟩ := h.exists_feet' hF hψ
    rw [hφψ b (closedBall_subset_closedBall (by norm_num) hv)] at e
    exact hp.2 (mem_biUnion hφ (mem_iUnion.2 ⟨b, v, hv, (hF.bijective 1).1 e⟩))
  rel_iff p _ q _ := by
    constructor
    · rintro (e | ⟨ψ, hψ, b, v, hv, e, e'⟩)
      · exact Or.inl ((hF.bijective 1).1 e)
      · obtain ⟨φ, hφ, hφψ⟩ := h.exists_feet' hF hψ
        rw [hφψ _ (mem_closedBall_of_mem_shell hv)] at e
        rw [hφψ _ (mem_closedBall_of_mem_shell (invert_mem_shell hv))] at e'
        exact Or.inr ⟨φ, hφ, b, v, hv, (hF.bijective 1).1 e, (hF.bijective 1).1 e'⟩
    · rintro (rfl | ⟨φ, hφ, b, v, hv, rfl, rfl⟩)
      · exact Or.inl rfl
      · obtain ⟨ψ, hψ, hφψ⟩ := h.exists_feet hF hφ
        exact Or.inr ⟨ψ, hψ, b, v, hv, (hφψ _ (mem_closedBall_of_mem_shell hv)).symm,
          (hφψ _ (mem_closedBall_of_mem_shell (invert_mem_shell hv))).symm⟩
  exists_eq_of_rel p hp q hq _ := by
    obtain ⟨p', rfl⟩ := (hF.bijective 1).2 q
    refine ⟨p', ⟨hF.apply_mem_slab_iff.1 hq.1, fun hp' => hq.2 ?_⟩, rfl⟩
    simp only [mem_iUnion] at hp' ⊢
    obtain ⟨φ, hφ, b, v, hv, rfl⟩ := hp'
    obtain ⟨ψ, hψ, hφψ⟩ := h.exists_feet hF hφ
    exact ⟨ψ, hψ, b, v, hv, hφψ b (closedBall_subset_closedBall (by norm_num) hv)⟩

/-- The points outside the feet are carried to such points. -/
theorem image_outside (h : V.IsCarriedTo V' (F 1))
    (hF : IsFaceIsotopy s t V.height V'.height F) :
    F 1 '' (V.region.outside : Set Space) = V'.region.outside := by
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact (h.isEmbedding hF).mem_outside p hp
  obtain ⟨p, rfl⟩ := (hF.bijective 1).2 q
  refine ⟨p, ⟨hF.apply_mem_slab_iff.1 hq.1, fun hp => hq.2 ?_⟩, rfl⟩
  simp only [mem_iUnion] at hp ⊢
  obtain ⟨φ, hφ, b, v, hv, rfl⟩ := hp
  obtain ⟨ψ, hψ, e⟩ := h.exists_feet hF hφ
  exact ⟨ψ, hψ, b, v, hv, e b (closedBall_subset_closedBall (by norm_num) hv)⟩

end OneHandlebody.IsCarriedTo

/-- The 1-handles are carried to their images under the isotopy. -/
theorem OneHandlebody.isCarriedTo_carry (V : OneHandlebody s t) {h' : ℝ} {F : ℝ → Space → Space}
    (hF : IsFaceIsotopy s t V.height h' F) (hh : 1 ≤ h') : V.IsCarriedTo (V.carry hF hh) (F 1) :=
  ⟨fun _ hφ => ⟨_, mem_image_of_mem _ hφ, fun _ _ _ => rfl⟩, by
    rintro _ ⟨φ, hφ, rfl⟩
    exact ⟨φ, hφ, fun _ _ _ => rfl⟩⟩

namespace Handlebody

variable (W : Handlebody s t) {h' : ℝ} {F : ℝ → Space → Space}

/-- The relative 2-handlebody with the 1-handles `V'`, to which an isotopy of the front face carries
those of `W`, and with the framed link carried along. -/
def carryTo (V' : OneHandlebody s t) (hF : IsFaceIsotopy s t W.height V'.height F)
    (h : W.toOneHandlebody.IsCarriedTo V' (F 1)) : Handlebody s t :=
  ⟨V', (h.isEmbedding hF).mapLink W.link⟩

/-- The points of the carried framed link are the images of the points of the framed link. -/
theorem trace_carryTo (V' : OneHandlebody s t) (hF : IsFaceIsotopy s t W.height V'.height F)
    (h : W.toOneHandlebody.IsCarriedTo V' (F 1)) : (W.carryTo V' hF h).trace = F 1 '' W.trace :=
  (h.isEmbedding hF).trace_mapLink W.link

/-- A relative 2-handlebody is isotopic to its image under an isotopy of the front face. -/
theorem isIsotopic_carryTo (V' : OneHandlebody s t) (hF : IsFaceIsotopy s t W.height V'.height F)
    (h : W.toOneHandlebody.IsCarriedTo V' (F 1)) : W.IsIsotopic (W.carryTo V' hF h) :=
  Or.inl ⟨F, hF, h.1, h.2, W.trace_carryTo V' hF h⟩

/-- The relative 2-handlebody carried by an isotopy of the front face: the feet of the 1-handles and
the framed link are moved together. -/
def carry (hF : IsFaceIsotopy s t W.height h' F) (hh : 1 ≤ h') : Handlebody s t :=
  W.carryTo _ hF (W.isCarriedTo_carry hF hh)

/-- The points of the framed link of the carried handlebody are the images of those of the given
one. -/
theorem trace_carry (hF : IsFaceIsotopy s t W.height h' F) (hh : 1 ≤ h') :
    (W.carry hF hh).trace = F 1 '' W.trace :=
  W.trace_carryTo _ hF _

/-- A relative 2-handlebody is isotopic to its image under an isotopy of the front face. -/
theorem isIsotopic_carry (hF : IsFaceIsotopy s t W.height h' F) (hh : 1 ≤ h') :
    W.IsIsotopic (W.carry hF hh) :=
  W.isIsotopic_carryTo _ hF _

end Handlebody

end FurtherNotions.RelativeHandlebody

end
