/-
The local relations that the source lists determine the relations of foams between all webs.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Biequivalence
import Canon.Lemmas.FoamCategories.Sl2.ListedConsequences

/-!
# The listed local relations and all webs

Between ladders the relations of foams are the consequences of isotopies and of the local relations
that Lauda, Queffelec and Rose list (`FoamCat.Sl2.localRelation_iff_listed`).  Every web is a direct
sum of shifted ladders, so the list determines the relations of the foams between all webs.

* `FoamCat.Sl2.AllWebs.exists_sum_comp_eq_id`: the identity of a web factors through ladders.
* `FoamCat.Sl2.AllWebs.eq_zero_iff_mem_ideal_listedRelations`: **a combination of foams is zero
  exactly when it follows from the list wherever it is completed to foams between ladders.**
-/

open CategoryTheory Bicategory PresentedBicategory

noncomputable section

namespace FoamCat.Sl2.AllWebs

attribute [local instance] InducedLinear.homPreadditive AllWebs.grading

variable {m : ℕ}

/-- The identity of a web is a sum of foams through ladders. -/
theorem exists_sum_comp_eq_id {k : Type} [CommRing k] {x y : FoamDiagrams m k} (hy : y.1 ≠ none)
    (w : (FoamDiagrams.toWebs m k).obj x ⟶ (FoamDiagrams.toWebs m k).obj y) :
    ∃ (n : ℕ) (f : Fin n → (x ⟶ y)) (p : ∀ i, w ⟶ (FoamDiagrams.toWebs m k).map (f i))
      (q : ∀ i, (FoamDiagrams.toWebs m k).map (f i) ⟶ w), ∑ i, p i ≫ q i = 𝟙 w := by
  obtain ⟨n, f, t, ⟨e⟩⟩ := (((FoamDiagrams.bijOn_toWebs m k).2.2).2 hy).2.2 w
  refine ⟨n, f, fun i => (e.hom () i).1, fun i => (e.inv i ()).1, ?_⟩
  have h : ∑ i, e.hom () i ≫ e.inv i () = 𝟙 (Shifted.shift w 0) :=
    (congrFun (congrFun e.hom_inv_id ()) ()).trans (Mat_.id_apply_self _ _)
  have h' := congrArg Subtype.val h
  rw [AddSubgroup.val_finsetSum] at h'
  exact h'

/-- **The list of local relations is complete for foams between all webs.**  A combination `η` of
foams between two webs, not only ladders, is zero exactly when every combination `c` of foams
between ladders to which it is completed, by foams `α` from a ladder and `β` to a ladder, is a
consequence of isotopies and of the local relations that the source lists. -/
theorem eq_zero_iff_mem_ideal_listedRelations {x y : FoamDiagrams m} (hy : y.1 ≠ none)
    {w w' : (FoamDiagrams.toWebs m ℤ).obj x ⟶ (FoamDiagrams.toWebs m ℤ).obj y} (η : w ⟶ w') :
    η = 0 ↔ ∀ (f g : x ⟶ y) (α : (FoamDiagrams.toWebs m ℤ).map f ⟶ w)
      (β : w' ⟶ (FoamDiagrams.toWebs m ℤ).map g) (c : Sl2.Cell m) (hc),
      (FoamDiagrams.toWebs m ℤ).map₂ (cell f g c hc) = α ≫ η ≫ β →
        c ∈ ideal ℤ Rung.act Sl2.Gen.reg Sl2.Gen.dom Sl2.Gen.cod listedRelations x.1 f.1 g.1 := by
  have hbij : ∀ f g : x ⟶ y, Function.Bijective fun θ : f ⟶ g =>
      (FoamDiagrams.toWebs m ℤ).map₂ θ := fun f g =>
    (InducedLinear.homEquiv _ _).symm.bijective.comp (bijective_map₂_ladderTranslation _ _ hy)
  have h0 : ∀ f g : x ⟶ y, (FoamDiagrams.toWebs m ℤ).map₂ (0 : f ⟶ g) = 0 := fun f g =>
    congrArg InducedBicategory.mkHom₂ (map_zero (FoamDiagrams.translation m ℤ).map₂)
  simp only [FurtherTheory.Sl2Foam.ideal_listedRelations]
  constructor
  · rintro rfl f g α β c hc h
    rw [Limits.zero_comp, Limits.comp_zero, ← h0 f g] at h
    exact cell_eq_zero_iff.1 ((hbij f g).1 h)
  · intro h
    obtain ⟨n, f, p, q, hpq⟩ := exists_sum_comp_eq_id hy w
    obtain ⟨n', f', p', q', hpq'⟩ := exists_sum_comp_eq_id hy w'
    have key : ∀ i j, q i ≫ η ≫ p' j = 0 := fun i j => by
      obtain ⟨θ, hθ⟩ := (hbij (f i) (f' j)).2 (q i ≫ η ≫ p' j)
      obtain ⟨c, hc, rfl⟩ := exists_cell θ
      rw [← hθ]
      exact (congrArg _ (cell_eq_zero_iff.2 (h _ _ (q i) (p' j) c hc hθ))).trans (h0 _ _)
    calc η = (∑ i, p i ≫ q i) ≫ η ≫ ∑ j, p' j ≫ q' j := by
          rw [hpq, hpq', Category.id_comp, Category.comp_id]
      _ = ∑ j, ∑ i, p i ≫ (q i ≫ η ≫ p' j) ≫ q' j := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      _ = 0 := Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => by
          rw [key, Limits.zero_comp, Limits.comp_zero]

end FoamCat.Sl2.AllWebs
