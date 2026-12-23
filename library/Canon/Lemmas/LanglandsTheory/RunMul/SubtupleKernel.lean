import Canon.Lemmas.ClassicalLanglands.DiscInclusion.Completion
import Canon.Lemmas.ClassicalLanglands.DiscSubtuple

/-!
# Functions on the disc of a tuple that vanish near some of its points

For a subtuple over the same test scheme the neighbourhoods of its graphs are closed in those of
the tuple.  So restriction to its disc is surjective modulo the powers of the ideal of its graphs,
the inverse image of such a power is the power of the inverse image of the ideal, and the latter
cuts out, in the disc of the tuple, exactly the graphs of the points of the subtuple.

## Main definitions

* `LanglandsTheory.RunMul.subtupleIdeal`: the functions that vanish on the graphs of a subtuple.

## Main results

* `LanglandsTheory.RunMul.exists_discMap_sub_mem`
* `LanglandsTheory.RunMul.comap_discKer_eq_pow`
* `LanglandsTheory.RunMul.fg_subtupleIdeal`
* `LanglandsTheory.RunMul.subtupleIdeal_le_pointDiscIdeal`
* `LanglandsTheory.RunMul.prod_pointDiscIdeal_le_subtupleIdeal`
-/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite ClassicalLanglands
open Scheme (IdealSheafData)

namespace LanglandsTheory.RunMul

variable {B : Scheme.{u}} {X S : Over B} {ι : Type v} [Fintype ι] {κ : Type w} [Fintype κ]
  [IsProper X.hom] {x : ι → (S ⟶ X)} {x' : κ → (S ⟶ X)} {a : S ⟶ S}
  (h : IsSubtuple a x x') (ha : a = 𝟙 S)
include h ha

/-- The ideal of the graphs of a tuple lies in that of a subtuple. -/
theorem graphsIdeal_pow_le_of_subtuple (n : ℕ) : graphsIdeal x ^ n ≤ graphsIdeal x' ^ n := by
  subst ha
  refine pow_le_pow_left' ?_ n
  have e := h.comap_graphsIdeal_le
  rwa [show testMap (X := X) (𝟙 S) = 𝟙 _ by apply pullback.hom_ext <;> simp [testMap],
    IdealSheafData.comap_id] at e

/-- Over the same test scheme the map of neighbourhoods is the inclusion. -/
theorem neighbourhoodMap_eq_inclusion (n : ℕ) :
    h.neighbourhoodMap.app n =
      IdealSheafData.inclusion (graphsIdeal_pow_le_of_subtuple h ha (n + 1)) := by
  subst ha
  apply (cancel_mono (graphsIdeal x ^ (n + 1)).subschemeι).mp
  refine (h.neighbourhoodMap_ι n).trans (Eq.trans ?_ (IdealSheafData.inclusion_subschemeι _).symm)
  rw [show testMap (X := X) (𝟙 S) = 𝟙 _ by apply pullback.hom_ext <;> simp [testMap]]
  exact Category.comp_id _

variable [IsAffine S.left]

/-- Restriction between the neighbourhoods of a tuple and a subtuple is surjective. -/
theorem surjective_appTop_neighbourhoodMap (n : ℕ) :
    Function.Surjective (h.neighbourhoodMap.app n).appTop.hom := by
  have : IsClosedImmersion (h.neighbourhoodMap.app n) := by
    rw [neighbourhoodMap_eq_inclusion h ha]
    exact inferInstanceAs
      (IsClosedImmersion (IdealSheafData.inclusion (graphsIdeal_pow_le_of_subtuple h ha (n + 1))))
  exact Scheme.Hom.app_surjective _ ⊤ (isAffineOpen_top ((graphsNeighbourhood x).obj n))

/-- **Restriction to the disc of a subtuple is surjective modulo every neighbourhood.** -/
theorem exists_discMap_sub_mem (n : ℕ) (r : discRing x') :
    ∃ b, h.discMap.hom b - r ∈ discKer x' n := by
  obtain ⟨c, hc⟩ := surjective_appTop_neighbourhoodMap h ha n (discRestrict x' n r)
  obtain ⟨b, rfl⟩ := surjective_discRestrict x n c
  exact ⟨b, by rw [mem_discKer, map_sub, h.discRestrict_discMap, hc, sub_self]⟩

omit ha in
/-- The functions on the disc of a tuple that vanish on the graphs of a subtuple. -/
def subtupleIdeal : Ideal (discRing x) :=
  (discKer x' 0).comap h.discMap.hom

omit ha [IsAffine S.left] in
/-- A function vanishes on the graphs of a subtuple when its restriction does. -/
theorem mem_subtupleIdeal {r : discRing x} :
    r ∈ subtupleIdeal h ↔ h.discMap.hom r ∈ discKer x' 0 :=
  Iff.rfl

omit ha [IsAffine S.left] in
/-- The functions that vanish on the graphs of a tuple vanish on those of a subtuple. -/
theorem discKer_le_subtupleIdeal : discKer x 0 ≤ subtupleIdeal h := fun r hr => by
  rw [mem_subtupleIdeal, mem_discKer, h.discRestrict_discMap, (mem_discKer x).1 hr, map_zero]

/-- The ideal of the graphs of a subtuple in a neighbourhood of those of the tuple. -/
theorem map_subtupleIdeal (n : ℕ) :
    (subtupleIdeal h).map (discRestrict x n) =
      ((graphsIdeal x').comap (graphsIdeal x ^ (n + 1)).subschemeι).ideal
        ⟨⊤, isAffineOpen_top ((graphsNeighbourhood x).obj n)⟩ := by
  have hker : RingHom.ker (((graphsNeighbourhood x).map (homOfLE (Nat.zero_le n))).appTop.hom) ≤
      ((graphsIdeal x').comap (graphsIdeal x ^ (n + 1)).subschemeι).ideal
        ⟨⊤, isAffineOpen_top ((graphsNeighbourhood x).obj n)⟩ := by
    rw [ker_appTop_eq_nbhdIdeal_pow, pow_one]
    refine IdealSheafData.comap_mono (f := (graphsIdeal x ^ (n + 1)).subschemeι) ?_ _
    simpa using graphsIdeal_pow_le_of_subtuple h ha 1
  have hmap : subtupleIdeal h = (RingHom.ker (h.neighbourhoodMap.app 0).appTop.hom).comap
      (discRestrict x 0) := by
    ext r
    rw [mem_subtupleIdeal, mem_discKer, h.discRestrict_discMap, Ideal.mem_comap, RingHom.mem_ker]
  have hk0 : RingHom.ker (h.neighbourhoodMap.app 0).appTop.hom =
      ((graphsIdeal x').comap (graphsIdeal x ^ (0 + 1)).subschemeι).ideal
        ⟨⊤, isAffineOpen_top ((graphsNeighbourhood x).obj 0)⟩ := by
    have h1 := congrArg (fun I : ((graphsNeighbourhood x).obj 0).IdealSheafData =>
      I.ideal ⟨⊤, isAffineOpen_top ((graphsNeighbourhood x).obj 0)⟩)
      (Scheme.ker_of_isAffine (h.neighbourhoodMap.app 0))
    dsimp only at h1
    rw [neighbourhoodMap_eq_inclusion h ha 0] at h1 ⊢
    refine (IdealSheafData.equivOfIsAffine.apply_symm_apply _).symm.trans (h1.symm.trans ?_)
    exact congrArg (fun I : ((graphsNeighbourhood x).obj 0).IdealSheafData =>
      I.ideal ⟨⊤, isAffineOpen_top ((graphsNeighbourhood x).obj 0)⟩)
      ((IdealSheafData.ker_inclusion _).trans
        (congrArg (fun I => IdealSheafData.comap I (graphsIdeal x ^ (0 + 1)).subschemeι)
          (pow_one (graphsIdeal x'))))
  have hz : (((graphsIdeal x').comap (graphsIdeal x ^ (n + 1)).subschemeι).ideal
      ⟨⊤, isAffineOpen_top ((graphsNeighbourhood x).obj n)⟩).map
        ((graphsNeighbourhood x).map (homOfLE (Nat.zero_le n))).appTop.hom =
      ((graphsIdeal x').comap (graphsIdeal x ^ (0 + 1)).subschemeι).ideal
        ⟨⊤, isAffineOpen_top ((graphsNeighbourhood x).obj 0)⟩ := by
    refine (IdealSheafData.ideal_comap_top_of_isAffine
      (X := (graphsNeighbourhood x).obj 0) (Y := (graphsNeighbourhood x).obj n)
      _ ((graphsNeighbourhood x).map (homOfLE (Nat.zero_le n)))).symm.trans ?_
    refine congrArg (fun I : ((graphsNeighbourhood x).obj 0).IdealSheafData =>
      I.ideal ⟨⊤, isAffineOpen_top _⟩) ?_
    refine (IdealSheafData.comap_comp _ _ _).symm.trans ?_
    exact congrArg (IdealSheafData.comap _) (IdealSheafData.inclusion_subschemeι _)
  have hcomp : (discRestrict x 0 : discRing x →+* _) =
      ((graphsNeighbourhood x).map (homOfLE (Nat.zero_le n))).appTop.hom.comp (discRestrict x n) :=
    RingHom.ext fun r => (map_discRestrict x (homOfLE (Nat.zero_le n)) r).symm
  rw [hmap, hk0, ← hz, hcomp, ← Ideal.comap_comap]
  erw [Ideal.comap_map_of_surjective _ (surjective_appTop_graphsNeighbourhood_map x _),
    ← RingHom.ker_eq_comap_bot, sup_eq_left.2 hker]
  exact Ideal.map_comap_of_surjective _ (surjective_discRestrict x n) _

/-- **The inverse image of a neighbourhood's kernel is a power of the ideal of the subtuple.** -/
theorem comap_discKer_eq_pow (n : ℕ) :
    (discKer x' n).comap h.discMap.hom = subtupleIdeal h ^ (n + 1) := by
  have hk : RingHom.ker (h.neighbourhoodMap.app n).appTop.hom =
      ((graphsIdeal x').comap (graphsIdeal x ^ (n + 1)).subschemeι).ideal
        ⟨⊤, isAffineOpen_top ((graphsNeighbourhood x).obj n)⟩ ^ (n + 1) := by
    have h1 := congrArg (fun I : ((graphsNeighbourhood x).obj n).IdealSheafData =>
      I.ideal ⟨⊤, isAffineOpen_top ((graphsNeighbourhood x).obj n)⟩)
      (Scheme.ker_of_isAffine (h.neighbourhoodMap.app n))
    dsimp only at h1
    rw [neighbourhoodMap_eq_inclusion h ha n] at h1 ⊢
    refine (IdealSheafData.equivOfIsAffine.apply_symm_apply _).symm.trans (h1.symm.trans ?_)
    refine (congrArg (fun I : ((graphsNeighbourhood x).obj n).IdealSheafData =>
      I.ideal ⟨⊤, isAffineOpen_top ((graphsNeighbourhood x).obj n)⟩)
      ((IdealSheafData.ker_inclusion _).trans (IdealSheafData.comap_pow _ _ _))).trans ?_
    exact congrFun (IdealSheafData.ideal_pow _ _) _
  have e : (discKer x' n).comap h.discMap.hom =
      ((subtupleIdeal h ^ (n + 1)).map (discRestrict x n)).comap (discRestrict x n) := by
    rw [Ideal.map_pow, map_subtupleIdeal h ha n]
    refine Eq.trans ?_ (congrArg (Ideal.comap (discRestrict x n)) hk)
    ext r
    rw [Ideal.mem_comap, Ideal.mem_comap, RingHom.mem_ker, mem_discKer, h.discRestrict_discMap]
  rw [e, Ideal.comap_map_of_surjective _ (surjective_discRestrict x n), ← RingHom.ker_eq_comap_bot,
    show RingHom.ker (discRestrict x n) = discKer x n from rfl, sup_eq_left, discKer_eq_pow x n]
  exact Ideal.pow_right_mono (discKer_le_subtupleIdeal h) _

/-- The ideal of a subtuple is finitely generated. -/
theorem fg_subtupleIdeal : (subtupleIdeal h).FG := by
  have hfg : ((subtupleIdeal h).map (discRestrict x 0)).FG := by
    rw [map_subtupleIdeal h ha 0]
    exact IdealSheafData.fg_ideal_comap (X := (graphsNeighbourhood x).obj 0) _
      (fg_graphsIdeal x') _
  obtain ⟨N, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hfg
  have hlift : ∀ i, ∃ r ∈ subtupleIdeal h, discRestrict x 0 r = g i := fun i =>
    (Ideal.mem_map_iff_of_surjective _ (surjective_discRestrict x 0)).1
      (hg ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose r hr hrg using hlift
  have e : subtupleIdeal h = Ideal.span (Set.range r) ⊔ discKer x 0 := by
    refine le_antisymm (fun t ht => ?_) (sup_le (Ideal.span_le.2 ?_) (discKer_le_subtupleIdeal h))
    · have hmem := Ideal.mem_map_of_mem (discRestrict x 0) ht
      rw [show (subtupleIdeal h).map (discRestrict x 0) = Ideal.span (Set.range g) from hg.symm,
        show Set.range g = discRestrict x 0 '' Set.range r by
          rw [← Set.range_comp]; exact congrArg Set.range (funext fun i => (hrg i).symm),
        ← Ideal.map_span] at hmem
      have key := Ideal.comap_map_of_surjective _ (surjective_discRestrict x 0)
        (Ideal.span (Set.range r))
      rw [← RingHom.ker_eq_comap_bot] at key
      exact key.le hmem
    · rintro _ ⟨i, rfl⟩
      exact hr i
  rw [e]
  exact (Submodule.fg_span (Set.finite_range r)).sup (fg_discKer_zero x)

/-- The ideal of a subtuple lies in that of each of its points. -/
theorem subtupleIdeal_le_pointDiscIdeal {i : ι} {j : κ} (hij : x i = x' j) :
    subtupleIdeal h ≤ pointDiscIdeal x i := by
  rw [pointDiscIdeal, ← Ideal.map_le_iff_le_comap, map_subtupleIdeal h ha 0]
  refine IdealSheafData.comap_mono (f := (graphsIdeal x ^ (0 + 1)).subschemeι) ?_ _
  simpa only [hij] using graphsIdeal_le_ker x' j

/-- The product of the ideals of the points of a subtuple lies in its ideal. -/
theorem prod_pointDiscIdeal_le_subtupleIdeal (σ : κ → ι) (hσ : ∀ j, x (σ j) = x' j) :
    ∏ j, pointDiscIdeal x (σ j) ≤ subtupleIdeal h := by
  subst ha
  rw [subtupleIdeal, ← Ideal.map_le_iff_le_comap]
  change Ideal.mapHom h.discMap.hom (∏ j, pointDiscIdeal x (σ j)) ≤ _
  rw [map_prod]
  simp only [Ideal.mapHom_apply]
  rw [Finset.prod_congr rfl fun j _ => h.map_pointDiscIdeal (i := σ j) (j := j)
    ((Category.id_comp _).trans (hσ j))]
  exact prod_pointDiscIdeal_le x'

end LanglandsTheory.RunMul

end
