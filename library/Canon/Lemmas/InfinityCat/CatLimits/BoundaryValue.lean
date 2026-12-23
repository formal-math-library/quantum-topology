import Canon.Lemmas.InfinityCat.CatLimits.BoundaryLegs
import Canon.Lemmas.InfinityCat.CatLimits.StageCuts

/-!
# The forced values at the last vertex of a simplex

At the last vertex of `Δ[n]` a cone on the boundary determines the values at the chains of
stages that omit a vertex and at those that pass through an earlier vertex.  These form a
simplicial subset of the chains of stages, and the values a map out of its product with the
apex.

## Main definitions and results

* `InfinityCat.BotStages.proper`: the subset of those chains.
* `InfinityCat.ConeData.properMap`: the forced values as a map.
* `InfinityCat.ConeData.properMap_small`, `InfinityCat.ConeData.properMap_comp`: what they are.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve

namespace InfinityCat

/-- The last vertex of a simplex. -/
abbrev lastIdx (n : ℕ) : Idx.{u} (op ⦋n⦌) :=
  ⟨Fin.last n⟩

variable {n : ℕ} {p : SSet.uliftFunctor.{u + 1, u}.obj (Δ[n] : SSet.{u}) ⟶ CatInfty.{u}}
  {B : SSet.{u}} {d : SimplexCategoryᵒᵖ}

namespace BotStages

variable {i : Idx.{u} (op ⦋n⦌)}

/-- Chains of stages at a vertex that is not the last omit the last vertex. -/
theorem small_of_ne_last (v : (BotStages (op ⦋n⦌) i).obj d) (hi : i ≠ lastIdx n) : Small v :=
  ⟨lastIdx n, fun h => hi (le_antisymm (ULift.up_le.2 (Fin.le_last i.down))
    (le_of_mem_support h))⟩

/-- Faces and degeneracies of small chains of stages are small. -/
theorem Small.map {d' : SimplexCategoryᵒᵖ} {v : (BotStages (op ⦋n⦌) i).obj d} (h : Small v)
    (θ : d ⟶ d') : Small ((BotStages (op ⦋n⦌) i).map θ v) :=
  let ⟨c, hc⟩ := h
  ⟨c, fun hc' => hc (support_map_subset θ v hc')⟩

/-- The chains of stages at the last vertex that omit a vertex or pass through an earlier
one. -/
def proper (n : ℕ) : (BotStages.{u} (op ⦋n⦌) (lastIdx n)).Subcomplex where
  obj _ := {v | Small v ∨ ∃ c, c ≠ lastIdx n ∧ Through c v}
  map θ _ hv := hv.imp (fun h => h.map θ) fun ⟨c, hc, h⟩ => ⟨c, hc, h.map θ⟩

theorem mem_proper_iff (v : (BotStages (op ⦋n⦌) (lastIdx n)).obj d) :
    v ∈ (proper n).obj d ↔ Small v ∨ ∃ c, c ≠ lastIdx n ∧ Through c v :=
  Iff.rfl

theorem comp_mem_proper (hi : i ≠ lastIdx n) (v : (BotStages (op ⦋n⦌) i).obj d)
    (w : (Chains i (lastIdx n)).obj d) : comp v w ∈ (proper n).obj d :=
  Or.inr ⟨i, hi, through_comp v w⟩

end BotStages

open BotStages

namespace ConeData

variable (M : ConeData (bdDiagram p) B)

theorem bdLeg_congr {j : Idx.{u} (op ⦋n⦌)} {v v' : (BotStages (op ⦋n⦌) j).obj d} (h : v = v')
    (hv : Small v) (hv' : Small v') (t : B.obj d) : M.bdLeg v hv t = M.bdLeg v' hv' t := by
  subst h
  rfl

variable {v : (BotStages (op ⦋n⦌) (lastIdx n)).obj d} {c c' : Idx.{u} (op ⦋n⦌)}

/-- The forced value at a chain of stages through an earlier vertex. -/
noncomputable def throughValue (hc : c ≠ lastIdx n) (h : Through c v) (t : B.obj d) :
    ((simplexValue p (topSimplex (op ⦋n⦌))).obj ⟨lastIdx n⟩).carrier.obj d :=
  CatObj.act (((simplexValue p (topSimplex (op ⦋n⦌))).map ⟨c⟩ ⟨lastIdx n⟩).app d (cutRight h))
    (M.bdLeg (cutLeft h) (small_of_ne_last _ hc) t)

/-- At a small chain the two forced values agree. -/
theorem throughValue_eq_bdLeg (hc : c ≠ lastIdx n) (h : Through c v) (hv : Small v)
    (t : B.obj d) : M.throughValue hc h t = M.bdLeg v hv t :=
  (M.bdLeg_comp _ _ (small_of_ne_last _ hc)
    ((comp_cutLeft_cutRight h).symm ▸ hv) t).symm.trans
      (M.bdLeg_congr (comp_cutLeft_cutRight h) _ hv t)

/-- The forced value does not depend on the vertex passed through. -/
theorem throughValue_congr_of_le (hc : c ≠ lastIdx n) (hc' : c' ≠ lastIdx n) (h : Through c v)
    (h' : Through c' v) (hcc : c ≤ c') (t : B.obj d) :
    M.throughValue hc h t = M.throughValue hc' h' t := by
  have h₁ := M.bdLeg_comp (cutLeft (through_cutLeft h h' hcc))
    (cutRight (through_cutLeft h h' hcc)) (small_of_ne_last _ hc) (small_of_ne_last _ hc') t
  rw [M.bdLeg_congr (comp_cutLeft_cutRight (through_cutLeft h h' hcc)) _
      (small_of_ne_last _ hc') t,
    M.bdLeg_congr (cutLeft_cutLeft h h' hcc) _ (small_of_ne_last _ hc) t] at h₁
  unfold throughValue
  rw [← comp_cutRight_cutRight h h' hcc, map_app_chainsComp, CatObj.act_sComp, ← h₁]

theorem throughValue_congr (hc : c ≠ lastIdx n) (hc' : c' ≠ lastIdx n) (h : Through c v)
    (h' : Through c' v) (t : B.obj d) : M.throughValue hc h t = M.throughValue hc' h' t :=
  (le_total c c').elim (fun hcc => M.throughValue_congr_of_le hc hc' h h' hcc t)
    fun hcc => (M.throughValue_congr_of_le hc' hc h' h hcc t).symm

theorem throughValue_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (hc : c ≠ lastIdx n)
    (h : Through c v) (t : B.obj d) :
    M.throughValue hc (h.map θ) (B.map θ t) =
      ((simplexValue p (topSimplex (op ⦋n⦌))).obj ⟨lastIdx n⟩).carrier.map θ
        (M.throughValue hc h t) := by
  unfold throughValue
  rw [M.bdLeg_congr (cutLeft_map h θ) _ ((small_of_ne_last _ hc).map θ),
    M.bdLeg_map θ _ (small_of_ne_last _ hc), cutRight_map,
    NatTrans.naturality_apply ((simplexValue p (topSimplex (op ⦋n⦌))).map ⟨c⟩ ⟨lastIdx n⟩),
    CatObj.act_map]

open scoped Classical in
/-- The forced value at a proper chain of stages. -/
noncomputable def properValue (hv : v ∈ (proper n).obj d) (t : B.obj d) :
    ((simplexValue p (topSimplex (op ⦋n⦌))).obj ⟨lastIdx n⟩).carrier.obj d :=
  if h : Small v then M.bdLeg v h t
  else M.throughValue (hv.resolve_left h).choose_spec.1 (hv.resolve_left h).choose_spec.2 t

theorem properValue_small (hv : v ∈ (proper n).obj d) (h : Small v) (t : B.obj d) :
    M.properValue hv t = M.bdLeg v h t :=
  dif_pos h

theorem properValue_through (hv : v ∈ (proper n).obj d) (hc : c ≠ lastIdx n) (h : Through c v)
    (t : B.obj d) : M.properValue hv t = M.throughValue hc h t := by
  by_cases hs : Small v
  · rw [M.properValue_small hv hs, M.throughValue_eq_bdLeg hc h hs]
  · rw [properValue, dif_neg hs]
    exact M.throughValue_congr _ _ _ _ t

/-- The forced values as a map. -/
noncomputable def properMap :
    (proper n : SSet.{u}) ⊗ B ⟶
      ((simplexValue p (topSimplex (op ⦋n⦌))).obj ⟨lastIdx n⟩).carrier where
  app d := ↾fun x => M.properValue x.1.2 x.2
  naturality d d' θ := by
    ext ⟨⟨v, hv⟩, t⟩
    change M.properValue ((proper n).map θ hv) (B.map θ t) = _
    rcases hv with h | ⟨c, hc, h⟩
    · exact (M.properValue_small _ (h.map θ) _).trans ((M.bdLeg_map θ v h _ t).trans
        (congrArg _ (M.properValue_small (Or.inl h) h t).symm))
    · exact (M.properValue_through _ hc (h.map θ) _).trans ((M.throughValue_map θ hc h t).trans
        (congrArg _ (M.properValue_through (Or.inr ⟨c, hc, h⟩) hc h t).symm))

theorem properMap_small (hv : v ∈ (proper n).obj d) (h : Small v) (t : B.obj d) :
    M.properMap.app d (⟨v, hv⟩, t) = M.bdLeg v h t :=
  M.properValue_small hv h t

theorem properMap_comp {i : Idx.{u} (op ⦋n⦌)} (hi : i ≠ lastIdx n)
    (a : (BotStages (op ⦋n⦌) i).obj d) (w : (Chains i (lastIdx n)).obj d) (t : B.obj d) :
    M.properMap.app d (⟨comp a w, comp_mem_proper hi a w⟩, t) =
      CatObj.act (((simplexValue p (topSimplex (op ⦋n⦌))).map ⟨i⟩ ⟨lastIdx n⟩).app d w)
        (M.bdLeg a (small_of_ne_last a hi) t) := by
  refine (M.properValue_through (comp_mem_proper hi a w) hi (through_comp a w) t).trans ?_
  have hl : cutLeft (through_comp a w) = a := by
    refine ext (fun _ => rfl) fun k => ?_
    ext x
    constructor
    · rintro ⟨hx | ⟨y, hy, rfl⟩, hxi⟩
      · exact hx
      · obtain rfl : y = i :=
          le_antisymm (WithBot.coe_le_coe.1 hxi) ((w.obj k).left_le y hy)
        exact (a.obj k).path.right
    · exact fun hx => ⟨Or.inl hx, (a.obj k).path.le_right x hx⟩
  have hr : cutRight (through_comp a w) = w := by
    refine Chains.ext fun k => ?_
    ext x
    constructor
    · rintro ⟨hx | ⟨y, hy, hyx⟩, hix⟩
      · obtain rfl : x = i :=
          le_antisymm (WithBot.coe_le_coe.1 ((a.obj k).path.le_right _ hx)) hix
        exact (w.obj k).left
      · exact WithBot.coe_injective hyx ▸ hy
    · exact fun hx => ⟨Or.inr ⟨x, hx, rfl⟩, (w.obj k).left_le x hx⟩
  unfold throughValue
  rw [M.bdLeg_congr hl _ (small_of_ne_last a hi) t, hr]

end ConeData

end InfinityCat
