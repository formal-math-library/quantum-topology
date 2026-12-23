import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Initial vertices of base changes along functors with universal arrows

Let `π : S ⟶ X` be a left fibration with a strongly initial vertex `s` and let `e` be a universal
arrow from `π s` to `G : A ⟶ X`.  The objects under `s` along the base change of `π` are trivially
fibred both over that base change and over the objects under `π s` along `G`.  So the ends
of lifts of `e` that start at `s` are strongly initial in the base change (Lurie, *Higher topos theory*, Proposition 4.4.4.5).

## Main results

* `InfinityCat.isStronglyInitial_pullback_of_edge`: the initial vertices.
* `InfinityCat.isUniversalArrow_of_isStronglyInitial_pullback`: the converse.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

namespace underObjects

variable {A S X : SSet.{u}}

/-- The image in `π s / G` of an object under `s` along the base change of `π` by `G`. -/
def toBaseObjects (π : S ⟶ X) (G : A ⟶ X) (s : S _⦋0⦌) :
    underObjects (pullback.fst π G) s ⟶ underObjects G (π.app _ s) :=
  mk (base _ _ ≫ pullback.snd π G) (homotopy (𝟙 _) ≫ π)
    (by rw [← Category.assoc, (homotopy_ends _).1, const_comp])
    (by rw [← Category.assoc, (homotopy_ends _).2, Category.id_comp, Category.assoc,
      pullback.condition, Category.assoc])

/-- The image of an object under `s` is a trivial fibration. -/
theorem trivialFibrations_toBaseObjects {π : S ⟶ X} (hπ : leftFibrations π) (G : A ⟶ X)
    (s : S _⦋0⦌) : trivialFibrations (toBaseObjects π G s) := by
  intro Y Z i hi
  have : Mono i := hi
  refine ⟨fun {f f'} sq => ?_⟩
  have hA : homotopy f ≫ π = (i ▷ Δ[1]) ≫ homotopy f' := by
    have h := congrArg homotopy sq.w
    rw [homotopy_comp, homotopy_comp, toBaseObjects, homotopy_mk, ← Category.assoc,
      ← homotopy_comp, Category.comp_id] at h
    exact h
  obtain ⟨L, hLq, hLi, hL₀⟩ := hπ.exists_homotopy_lift i (homotopy f') (homotopy f) (SSet.const s)
    hA (by rw [const_comp, (homotopy_ends _).1]) (by rw [comp_const, (homotopy_ends _).1])
  have hw : (ι₁ ≫ L) ≫ π = (f' ≫ base G (π.app _ s)) ≫ G := by
    rw [Category.assoc, hLq, (homotopy_ends f').2]
  refine ⟨⟨⟨mk (pullback.lift (ι₁ ≫ L) (f' ≫ base G _) hw) L hL₀
      (pullback.lift_fst _ _ _).symm, hom_ext ?_ ?_, hom_ext ?_ ?_⟩⟩⟩
  · rw [Category.assoc, mk_base]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ← ι₁_comp_assoc, hLi, (homotopy_ends f).2]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, ← sq.w, Category.assoc,
        toBaseObjects, mk_base, Category.assoc]
  · rw [homotopy_comp, homotopy_mk, hLi]
  · rw [Category.assoc, toBaseObjects, mk_base, ← Category.assoc, mk_base, pullback.lift_snd]
  · rw [homotopy_comp, toBaseObjects, homotopy_mk, ← Category.assoc, ← homotopy_comp,
      Category.comp_id, homotopy_mk, hLq]

/-- The objects under a strongly initial vertex along a map are trivially fibred over its
source. -/
theorem trivialFibrations_base_along (G : A ⟶ S) {s : S _⦋0⦌}
    (hs : IsStronglyInitial s) : trivialFibrations (base G s) :=
  MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
    (isPullback_toArrowsUnder G s)
    (trivialFibrations_base_of_isStronglyInitial hs)

/-- The image of the vertex of an edge out of `s` is the vertex of its image. -/
theorem toBaseObjects_app_ofEdge {π : S ⟶ X} {G : A ⟶ X} {s : S _⦋0⦌}
    (v : (pullback π G : SSet.{u}) _⦋0⦌) (f : Edge s ((pullback.fst π G).app _ v))
    (e : Edge (π.app _ s) (G.app _ ((pullback.snd π G).app _ v)))
    (hef : e.edge = π.app _ f.edge) :
    (toBaseObjects π G s).app _ (ofEdge f) = ofEdge e := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (hom_ext ?_ ?_))
  · rw [Category.assoc, toBaseObjects, mk_base, ← Category.assoc, mk_base, mk_base, const_comp]
  · rw [homotopy_comp, toBaseObjects, homotopy_mk, ← Category.assoc, ← homotopy_comp,
      Category.comp_id, homotopy_mk, homotopy_mk, Category.assoc, SSet.yonedaEquiv_symm_comp,
      hef]

end underObjects

open underObjects in
/-- **Initial vertices of base changes.**  A vertex of the base change along `G` at the end of an
edge out of a strongly initial vertex is strongly initial, if the image of the edge is a universal
arrow to `G`. -/
theorem isStronglyInitial_pullback_of_edge {A S X : SSet.{u}} [Quasicategory A] [Quasicategory X]
    {π : S ⟶ X} (hπ : leftFibrations π) {s : S _⦋0⦌} (hs : IsStronglyInitial s) {G : A ⟶ X}
    (v : (pullback π G : SSet.{u}) _⦋0⦌) (f : Edge s ((pullback.fst π G).app _ v))
    (e : Edge (π.app _ s) (G.app _ ((pullback.snd π G).app _ v)))
    (hef : e.edge = π.app _ f.edge) (he : IsUniversalArrow G e) :
    IsStronglyInitial v := by
  have hT := trivialFibrations_toBaseObjects hπ G s
  let q : (underObjects (pullback.fst π G) s) _⦋0⦌ := ofEdge f
  have hq : (toBaseObjects π G s).app _ q = ofEdge e := toBaseObjects_app_ofEdge v f e hef
  have hqi : IsStronglyInitial q := (isStronglyInitial_app_iff_of_trivialFibration hT q).1
    (hq.symm ▸ isStronglyInitial_of_isUniversalArrow he)
  have h := (isStronglyInitial_app_iff_of_trivialFibration
    (trivialFibrations_base_along _ hs) q).2 hqi
  rwa [base_ofEdge] at h

open underObjects in
/-- **Universal arrows from initial vertices.**  If the end of an edge out of a strongly initial
vertex is strongly initial in the base change along `G`, the image of the edge is a universal
arrow to `G`. -/
theorem isUniversalArrow_of_isStronglyInitial_pullback {A S X : SSet.{u}} [Quasicategory A]
    [Quasicategory X] {π : S ⟶ X} (hπ : leftFibrations π) {s : S _⦋0⦌} (hs : IsStronglyInitial s)
    {G : A ⟶ X} (v : (pullback π G : SSet.{u}) _⦋0⦌) (f : Edge s ((pullback.fst π G).app _ v))
    (e : Edge (π.app _ s) (G.app _ ((pullback.snd π G).app _ v)))
    (hef : e.edge = π.app _ f.edge) (hv : IsStronglyInitial v) : IsUniversalArrow G e := by
  let q : (underObjects (pullback.fst π G) s) _⦋0⦌ := ofEdge f
  have hq : IsStronglyInitial q := (isStronglyInitial_app_iff_of_trivialFibration
    (trivialFibrations_base_along _ hs) q).1 ((base_ofEdge f).symm ▸ hv)
  exact isUniversalArrow_of_isStronglyInitial (toBaseObjects_app_ofEdge v f e hef ▸
    (isStronglyInitial_app_iff_of_trivialFibration (trivialFibrations_toBaseObjects hπ G s) q).2
      hq)

end InfinityCat
