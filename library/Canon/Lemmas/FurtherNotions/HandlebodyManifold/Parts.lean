/-
The parts of the 4-manifold of 1-handles on the two sides of a wall.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.BodyMap

/-!
# The two sides of a wall

Let `F` be a function on space whose sign is the same at identified points of a region.  Then the
4-manifold of the 1-handles is cut along the zero set of `F` into two parts.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Region.part`: the points at which `F` has a given sign.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.IsBodyEmbedding.range_map`: another region that is carried
  to the points of one sign has this part as its image.
* `FurtherNotions.RelativeHandlebody.Region.part_zero_subset_closure`: the wall lies in the closure of
  the two parts.
-/

open Set

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Region

variable {R S : Region} {g : Space → Space} {F : Space → ℝ} {σ τ : SignType}

/-- The points of the 4-manifold at which `F` has the sign `σ`; for `σ = 0` this is a wall. -/
def part (S : Region) (F : Space → ℝ) (σ : SignType) : Set S.Body :=
  S.toBody '' {x | SignType.sign (F (face x)) = σ}

/-- The sign of `F` is the same at identified points. -/
def IsCut (S : Region) (F : Space → ℝ) : Prop :=
  ∀ x y, S.BackRel x y → SignType.sign (F (face x)) = SignType.sign (F (face y))

/-- A point behind the region gives a point of the part with the sign of `F` there. -/
theorem IsCut.toBody_mem_part_iff (hF : S.IsCut F) {x : S.back} :
    S.toBody x ∈ S.part F σ ↔ SignType.sign (F (face x)) = σ := by
  refine ⟨?_, fun h => ⟨x, h, rfl⟩⟩
  rintro ⟨y, hy, e⟩
  exact (hF _ _ (toBody_eq_toBody_iff.1 e)).symm.trans hy

/-- The parts of different signs are disjoint. -/
theorem IsCut.disjoint_part (hF : S.IsCut F) (h : σ ≠ τ) :
    Disjoint (S.part F σ) (S.part F τ) := by
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hx'
  exact h (hx.symm.trans (hF.toBody_mem_part_iff.1 hx'))

/-- Besides the two parts there is only the wall. -/
theorem IsCut.compl_part_union_part (hF : S.IsCut F) :
    (S.part F (-1) ∪ S.part F 1)ᶜ = S.part F 0 := by
  ext x
  obtain ⟨x, rfl⟩ := S.surjective_toBody x
  rw [mem_compl_iff, mem_union, hF.toBody_mem_part_iff, hF.toBody_mem_part_iff,
    hF.toBody_mem_part_iff]
  cases SignType.sign (F (face x)) <;> decide

/-- The projection of the half-space to its boundary is an open map. -/
theorem isOpenMap_face : IsOpenMap face := by
  refine .of_sections fun x => ⟨fun p => behind p (x.1 0), ?_, behind_face x,
    fun p => face_behind p _⟩
  exact (Continuous.subtype_mk (split.symm.continuous.comp (by fun_prop)) _).continuousAt

/-- The wall lies in the closure of the two parts when `F` increases steadily in one direction. -/
theorem part_zero_subset_closure {e : Space} (h : ∀ p t, F (p + t • e) = F p + t) (hσ : σ ≠ 0) :
    S.part F 0 ⊆ closure (S.part F σ) := by
  have h0 : (0 : ℝ) ∈ closure {t : ℝ | SignType.sign t = σ} := by
    cases σ
    · exact absurd rfl hσ
    · simp only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff]
      exact (closure_Iio (0 : ℝ)).ge self_mem_Iic
    · simp only [SignType.pos_eq_one, sign_eq_one_iff]
      exact (closure_Ioi (0 : ℝ)).ge self_mem_Ici
  rintro _ ⟨x, hx, rfl⟩
  have h1 : IsOpenMap fun y : S.back => face y :=
    isOpenMap_face.comp S.back.isOpen.isOpenMap_subtype_val
  have h2 : face x ∈ closure {p | SignType.sign (F p) = σ} := by
    have hc : Continuous fun t : ℝ => face x + t • e := by fun_prop
    refine (congrArg (· ∈ closure _) (by simp)).mp (map_mem_closure hc h0 fun t ht => ?_)
    rwa [mem_ofPred_eq, h, sign_eq_zero_iff.1 hx, zero_add]
  exact map_mem_closure isOpenQuotientMap_toBody.continuous
    (h1.preimage_closure_subset_closure_preimage h2) fun y hy => ⟨y, hy, rfl⟩

/-- A region that is carried to the points of one sign has this part as its image. -/
theorem IsBodyEmbedding.range_map (h : R.IsBodyEmbedding S g)
    (hg : g '' R.carrier = {p | p ∈ S.carrier ∧ SignType.sign (F p) = σ}) :
    range h.map = S.part F σ := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := R.surjective_toBody y
    refine ⟨h.mapBack y, ?_, rfl⟩
    change SignType.sign (F (face (thicken g y.1))) = σ
    rw [face_thicken]
    exact (hg.le ⟨_, y.2.1, rfl⟩).2
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨p, hp, e⟩ := hg.ge ⟨x.2.1, hx⟩
    have e' : thicken g (behind p (x.1.1 0)) = x.1 :=
      ext_face (by rw [face_thicken, face_behind, e])
        (by rw [thicken_apply_zero, behind_apply_zero, abs_of_nonneg x.1.2])
    have hp' : face (behind p (x.1.1 0)) ∈ R.carrier := by rwa [face_behind]
    refine ⟨R.toBody ⟨behind p (x.1.1 0), hp', fun hx => ?_⟩, congrArg S.toBody (Subtype.ext e')⟩
    simp only [mem_iUnion] at hx
    obtain ⟨φ, hφ, b, v, hv, hb⟩ := hx
    obtain ⟨ψ, hψ, he⟩ := h.exists_foot φ hφ
    refine x.2.2 (mem_biUnion hψ (mem_iUnion.2 ⟨b, v, hv, ?_⟩))
    rw [← e', ← hb]
    exact ext_face (by
      rw [face_thicken, face_thicken, face_thicken]
      exact he b (face_mem_closedBall (le_trans hv (by norm_num)))) (by simp)

end FurtherNotions.RelativeHandlebody.Region

end
