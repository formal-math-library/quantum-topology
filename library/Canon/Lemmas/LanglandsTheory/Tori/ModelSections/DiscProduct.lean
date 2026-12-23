import Canon.Lemmas.ClassicalLanglands.DiscSubtuple

/-!
# The ideal of the graphs as the product of those of the points

In the functions on the disc of a tuple the ideal of the graphs is the product of the ideals of
the graphs of the points.

## Main results

* `LanglandsTheory.prod_pointDiscIdeal_eq`
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite ClassicalLanglands
open Scheme (IdealSheafData)

namespace LanglandsTheory

variable {B : Scheme.{u}} {X S : Over B} {ι : Type v} [Fintype ι] [IsProper X.hom]
  [IsAffine S.left]

/-- The product of the ideals of the points is their union's, in every neighbourhood. -/
theorem map_prod_pointDiscIdeal (x : ι → (S ⟶ X)) (n : ℕ) :
    (∏ i, pointDiscIdeal x i).map (discRestrict x n) = nbhdIdeal x n := by
  classical
  change Ideal.mapHom (discRestrict x n) (∏ i, pointDiscIdeal x i) = _
  rw [map_prod]
  simp only [Ideal.mapHom_apply, map_discRestrict_pointDiscIdeal]
  have key : ∀ {Z : Scheme.{u}} [IsAffine Z] (f : Z ⟶ pullback X.hom S.hom) (s : Finset ι),
      ∏ i ∈ s, ((pullback.lift (x i).left (𝟙 S.left) (by simp) :
          S.left ⟶ pullback X.hom S.hom).ker.comap f).ideal ⟨⊤, isAffineOpen_top Z⟩ =
        ((∏ i ∈ s, (pullback.lift (x i).left (𝟙 S.left) (by simp) :
          S.left ⟶ pullback X.hom S.hom).ker : (pullback X.hom S.hom).IdealSheafData).comap f).ideal
            ⟨⊤, isAffineOpen_top Z⟩ := fun f s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj, IdealSheafData.comap_mul, ih]
      rfl
  exact key (Z := (graphsNeighbourhood x).obj n) (graphsIdeal x ^ (n + 1)).subschemeι Finset.univ

/-- **The ideal of the graphs in the disc is the product of those of the points.** -/
theorem prod_pointDiscIdeal_eq (x : ι → (S ⟶ X)) :
    ∏ i, pointDiscIdeal x i = discKer x 0 := by
  classical
  set L := ∏ i, pointDiscIdeal x i
  refine le_antisymm (prod_pointDiscIdeal_le x) ?_
  have hL : L ≤ discKer x 0 := prod_pointDiscIdeal_le x
  have hfg : (nbhdIdeal x 1).FG :=
    IdealSheafData.fg_ideal_comap (X := (graphsNeighbourhood x).obj 1) _ (fg_graphsIdeal x) _
  obtain ⟨N, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hfg
  have hgen : ∀ m, ∃ t ∈ L, discRestrict x 1 t = g m := fun m => by
    have hm : g m ∈ nbhdIdeal x 1 := hg ▸ Submodule.subset_span ⟨m, rfl⟩
    rwa [← map_prod_pointDiscIdeal x 1,
      Ideal.mem_map_iff_of_surjective _ (surjective_discRestrict x 1)] at hm
  choose q hq hqg using hgen
  have hq1 : discKer x 0 ≤ Ideal.span (Set.range q) ⊔ discKer x 1 := by
    intro t ht
    have hmem := Ideal.mem_map_of_mem (discRestrict x 1) ht
    rw [map_discKer_zero, show nbhdIdeal x 1 = Ideal.span (Set.range g) from hg.symm,
      show g = discRestrict x 1 ∘ q from funext fun m => (hqg m).symm, Set.range_comp,
      ← Ideal.map_span] at hmem
    have key := Ideal.comap_map_of_surjective _ (surjective_discRestrict x 1)
      (Ideal.span (Set.range q))
    rw [← RingHom.ker_eq_comap_bot] at key
    exact key.le hmem
  rw [Ideal.eq_span_range_of_tower (discKer x) (antitone_discKer x)
    (eq_zero_of_forall_mem_discKer x) (exists_sub_mem_discKer x)
    (fun _ _ h => discKer_le_pow_sup x h) (discKer_zero_pow_le x) q (fun m => hL (hq m)) hq1,
    Ideal.span_le]
  rintro _ ⟨m, rfl⟩
  exact hq m

end LanglandsTheory

end
