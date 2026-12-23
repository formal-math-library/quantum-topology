import Canon.ClassicalLanglands.MarkedPoints
import Canon.Lemmas.LanglandsTheory.GraphUnion.Incidence

/-!
# The formal completion of the graphs

A map of an affine scheme to a closed subset that is cut out by a finitely generated ideal factors
through an infinitesimal neighbourhood of the subset.  So the functor of points `graphsCompletion`
is that of the formal completion of the union of the graphs, the union of their infinitesimal
neighbourhoods.

## Main results

* `LanglandsTheory.GraphUnion.range_subset_support_iff`: maps to a closed subset.
* `LanglandsTheory.GraphUnion.mem_graphsCompletion_iff`: the completion of the graphs of a tuple.
* `LanglandsTheory.GraphUnion.exists_markedIncidence_iff`: the fibres of the incidence.
-/

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ClassicalLanglands Opposite
open Scheme (IdealSheafData)

noncomputable section

namespace LanglandsTheory.GraphUnion

/-- A map of an affine scheme lands in the closed subset of an ideal that is finitely generated on
it exactly when it lands in one of the infinitesimal neighbourhoods. -/
theorem range_subset_support_iff {T Y : Scheme.{u}} [IsAffine T] (f : T ⟶ Y)
    (I : Y.IdealSheafData) (hI : ((I.comap f).ideal ⟨⊤, isAffineOpen_top T⟩).FG) :
    Set.range f ⊆ I.support ↔ ∃ n : ℕ, I ^ (n + 1) ≤ f.ker := by
  set J := I.comap f with hJ
  have h (n : ℕ) : I ^ (n + 1) ≤ f.ker ↔ J ^ (n + 1) = ⊥ := by
    rw [← IdealSheafData.map_bot, IdealSheafData.le_map_iff_comap_le, le_bot_iff,
      IdealSheafData.comap_pow]
  have h' : Set.range f ⊆ I.support ↔ J.support = ⊤ := by
    rw [hJ, IdealSheafData.support_comap, ← SetLike.coe_set_eq]
    exact Set.range_subset_iff.trans Set.eq_univ_iff_forall.symm
  simp only [h, h']
  refine ⟨fun hs => ?_, fun ⟨n, hn⟩ => by
    rw [← J.support_pow_succ n, hn, IdealSheafData.support_bot]⟩
  have h1 : J.radical = Scheme.nilradical T := by
    rw [← J.vanishingIdeal_support, hs, IdealSheafData.vanishingIdeal_top]
  obtain ⟨n, hn⟩ := hI.isNilpotent_iff_le_nilradical.2
    (Ideal.le_radical.trans (congrFun (congrArg IdealSheafData.ideal h1) _).le)
  exact ⟨n, IdealSheafData.ext_of_isAffine (by simp [pow_succ, hn])⟩

variable {B : Scheme.{u}} {X S T : Over B} {ι : Type v} [Fintype ι] [IsSeparated X.hom]
  [LocallyOfFiniteType X.hom] [IsAffine T.left]

/-- **The formal completion of the graphs** of a tuple: an affine point `(a, y)` of `S × X` lies in
it exactly when it factors through an infinitesimal neighbourhood of the graphs. -/
theorem mem_graphsCompletion_iff (x : ι → (S ⟶ X)) (a : T ⟶ S) (y : T ⟶ X) :
    y ∈ (graphsCompletion x).obj (op (Over.mk a)) ↔
      ∃ n : ℕ, graphsIdeal x ^ (n + 1) ≤
        (pullback.lift y.left a.left (by simp) : T.left ⟶ pullback X.hom S.hom).ker := by
  have h1 : (pullback.lift y.left (𝟙 T.left) (by simp) : T.left ⟶ pullback X.hom T.hom) ≫
      testMap a = pullback.lift y.left a.left (by simp) := by
    apply pullback.hom_ext <;> simp only [testMap, pullback.map, Category.assoc, pullback.lift_fst,
      pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id, Category.id_comp]
  have h2 := liesInGraphs_iff_range_subset (fun i => a ≫ x i) y
  rw [← support_graphsIdeal, range_subset_support_iff _ _
    (IdealSheafData.fg_ideal_comap _ (fg_graphsIdeal _) _)] at h2
  refine Iff.trans ?_ (h2.trans (exists_congr fun n => ?_))
  · exact forall_congr' fun t => exists_congr fun i => by simp
  · rw [← comap_graphsIdeal, ← h1, ← IdealSheafData.map_bot, ← IdealSheafData.map_bot,
      IdealSheafData.le_map_iff_comap_le, IdealSheafData.le_map_iff_comap_le,
      ← IdealSheafData.comap_pow, IdealSheafData.comap_comp]

/-- **The incidence**: its points over a tuple are those of the formal completion of the graphs. -/
theorem exists_markedIncidence_iff (x : ι → (T ⟶ X)) (y : T ⟶ X) :
    (∃ p : (markedIncidence X ι).obj (op T), p.1 = (x, y)) ↔
      ∃ n : ℕ, graphsIdeal x ^ (n + 1) ≤
        (pullback.lift y.left (𝟙 T.left) (by simp) : T.left ⟶ pullback X.hom T.hom).ker :=
  (⟨by rintro ⟨⟨_, h⟩, rfl⟩; exact h, fun h => ⟨⟨(x, y), h⟩, rfl⟩⟩ : _ ↔ _).trans
    (mem_graphsCompletion_iff x (𝟙 T) y)

end LanglandsTheory.GraphUnion
