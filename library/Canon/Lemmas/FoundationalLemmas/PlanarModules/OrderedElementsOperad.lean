import Canon.Lemmas.FoundationalLemmas.PlanarModules.FaithfulFunctorOperad
import Canon.Lemmas.InfinityCat.OrderedElements

/-!
# Ordered elements over the simplex category as generalized non-symmetric ∞-operads

Let `F` be a functor from `Δᵒᵖ` to partial orders. The nerve of its ordered elements, a pair
`([n], x)` with `x ∈ F [n]`, lies over `N(Δᵒᵖ)`. If for every `n` the elementary inert maps out
of `[n]` identify `F [n]`, as a partial order, with the compatible families over `G_{[n]/}`,
then this nerve is a generalized non-symmetric ∞-operad.

## Main results

* `FoundationalLemmas.PlanarModules.isGeneralizedNonSymmetricOperad_elementsProj`.
-/

open CategoryTheory Limits Simplicial Opposite SimplexCategory

noncomputable section

namespace FoundationalLemmas.PlanarModules

/-! ### Ordered elements over `Δᵒᵖ` -/

open InfinityCat (OrderedElements)

variable (F : SimplexCategoryᵒᵖ ⥤ PartOrd.{0})

/-- The projection of the nerve of the ordered elements to `N(Δᵒᵖ)`. -/
abbrev elementsProj : liftedNerve (OrderedElements F) ⟶ SSet.deltaOpNerve.{0} :=
  liftedNerveMap (OrderedElements.π F)

variable {F}

/-- A morphism that carries the one element to the other has a coCartesian edge. -/
theorem isCocartesianEdge_edge {x y : OrderedElements F} {f : x ⟶ y}
    (h : F.map f.1 x.val = y.val) : SSet.IsCocartesianEdge (elementsProj F) (edge f) :=
  SSet.isCocartesianEdge_uliftFunctor_nerveMap _ f fun _ g w hw =>
    OrderedElements.isCoCartesian F f h g w hw

/-- A morphism with a coCartesian edge carries the one element to the other. -/
theorem map_eq_of_isCocartesianEdge {x y : OrderedElements F} {f : x ⟶ y}
    (h : SSet.IsCocartesianEdge (elementsProj F) (edge f)) : F.map f.1 x.val = y.val := by
  refine le_antisymm f.2 ?_
  obtain ⟨⟨k, hk⟩, -, hk'⟩ := SSet.exists_lift_of_isCocartesianEdge_uliftFunctor_nerveMap _ _ h
    (⟨f.1, le_rfl⟩ : x ⟶ ⟨y.base, F.map f.1 x.val⟩) (𝟙 _) (Category.comp_id _)
  obtain rfl : k = 𝟙 _ := hk'
  rw [F.map_id] at hk
  exact hk

/-- An element moved to an object equal to its own. -/
abbrev valOver (x : OrderedElements F) {b : SimplexCategoryᵒᵖ} (h : x.base = b) : F.obj b :=
  F.map (eqToHom h) x.val

/-- A morphism lying over a conjugate of `ψ` carries the one element below the other along
`ψ`. -/
theorem map_valOver_le {x y : OrderedElements F} (e : x ⟶ y) {b b' : SimplexCategoryᵒᵖ}
    (hx : x.base = b) (hy : y.base = b') (ψ : b ⟶ b')
    (h : e.1 = eqToHom hx ≫ ψ ≫ eqToHom hy.symm) :
    F.map ψ (valOver x hx) ≤ valOver y hy := by
  subst hx hy
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h
  subst h
  simpa [valOver] using e.2

/-- A morphism lying over a conjugate of `ψ` that carries the one element to the other does so
along `ψ`. -/
theorem map_valOver_eq {x y : OrderedElements F} (e : x ⟶ y) {b b' : SimplexCategoryᵒᵖ}
    (hx : x.base = b) (hy : y.base = b') (ψ : b ⟶ b')
    (h : e.1 = eqToHom hx ≫ ψ ≫ eqToHom hy.symm) (he : F.map e.1 x.val = y.val) :
    F.map ψ (valOver x hx) = valOver y hy := by
  subst hx hy
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h
  subst h
  simpa [valOver] using he

variable (F)

/-- The elementary inert map at an object of `G_{[n]/}`. -/
abbrev leg {n : ℕ} (k : ElementaryUnder n) :
    (elementaryCone n).obj WithInitial.star ⟶ (elementaryCone n).obj (WithInitial.of k) :=
  (elementaryCone n).map (WithInitial.homTo k)

/-- The elementary inert maps out of every `[n]` reflect the order of `F [n]`. -/
def ReflectsOrder : Prop :=
  ∀ (n : ℕ) (u v : F.obj ((elementaryCone n).obj WithInitial.star)),
    (∀ k, F.map (leg k) u ≤ F.map (leg k) v) → u ≤ v

/-- Every compatible family over `G_{[n]/}` is that of an element of `F [n]`. -/
def GluesFamilies : Prop :=
  ∀ (n : ℕ) (y : ∀ k, F.obj ((elementaryCone n).obj (WithInitial.of k))),
    (∀ (k k' : ElementaryUnder n) (f : k ⟶ k'),
      F.map ((elementaryCone n).map (WithInitial.incl.map f)) (y k) = y k') →
    ∃ x, ∀ k, F.map (leg k) x = y k

variable {F}

/-- The legs still reflect the order when their diagram is given up to equality. -/
theorem le_of_legs (hR : ReflectsOrder F) {n : ℕ}
    {E : WithInitial (ElementaryUnder n) ⥤ SimplexCategoryᵒᵖ} (hE : E = elementaryCone n)
    (u v : F.obj (E.obj WithInitial.star))
    (h : ∀ k, F.map (E.map (WithInitial.homTo k)) u ≤ F.map (E.map (WithInitial.homTo k)) v) :
    u ≤ v := by
  subst hE
  exact hR n u v h

/-- If the elementary inert maps identify every `F [n]` with the compatible families over
`G_{[n]/}`, the nerve of the ordered elements of `F` is a generalized non-symmetric
∞-operad. -/
theorem isGeneralizedNonSymmetricOperad_elementsProj (hR : ReflectsOrder F)
    (hG : GluesFamilies F) : SSet.IsGeneralizedNonSymmetricOperad (elementsProj F) := by
  refine isGeneralizedNonSymmetricOperad_liftedNerveMap ?_ ?_ ?_
  · intro x b w _
    exact ⟨⟨b, F.map w x.val⟩, rfl, ⟨w, le_rfl⟩, (Category.comp_id w).symm,
      isCocartesianEdge_edge rfl⟩
  · intro n D hD hcart
    have hb : ∀ k, (D.obj k).base = (elementaryCone n).obj (WithInitial.of k) :=
      fun k => Functor.congr_obj hD k
    have hy : ∀ (k k' : ElementaryUnder n) (f : k ⟶ k'),
        F.map ((elementaryCone n).map (WithInitial.incl.map f)) (valOver _ (hb k)) =
          valOver _ (hb k') := fun k k' f =>
      map_valOver_eq (D.map f) (hb k) (hb k') _ (Functor.congr_hom hD f)
        (map_eq_of_isCocartesianEdge (hcart f))
    obtain ⟨x, hx⟩ := hG n _ hy
    let val : ∀ w, F.obj ((elementaryCone n).obj w) := fun w =>
      match w with
      | .star => x
      | .of k => valOver _ (hb k)
    have hval : ∀ {a b : WithInitial (ElementaryUnder n)} (f : a ⟶ b),
        F.map ((elementaryCone n).map f) (val a) = val b := by
      rintro (_ | _) (_ | _) f
      · exact hy _ _ f
      · exact f.elim
      · rw [Subsingleton.elim f (WithInitial.homTo _)]
        exact hx _
      · rw [Subsingleton.elim f (𝟙 _), CategoryTheory.Functor.map_id, F.map_id]
        rfl
    exact ⟨
      { obj := fun w => ⟨(elementaryCone n).obj w, val w⟩
        map := fun f => ⟨(elementaryCone n).map f, (hval f).le⟩
        map_id := fun _ => Subtype.ext ((elementaryCone n).map_id _)
        map_comp := fun f g => Subtype.ext ((elementaryCone n).map_comp f g) },
      rfl, fun k => OrderedElements.mk_map_eqToHom F (D.obj k) (hb k),
      fun a b f => isCocartesianEdge_edge (hval f)⟩
  · intro n C hC hcart x w hlift
    refine ⟨⟨w, le_of_legs hR hC _ _ fun k => ?_⟩, rfl⟩
    obtain ⟨g, hg⟩ := hlift k
    exact ((OrderedElements.map_map_apply F w ((C ⋙ OrderedElements.π F).map
      (WithInitial.homTo k)) x.val).trans
        (congrArg (fun φ => F.map φ x.val) hg.symm)).le.trans
          (g.2.trans (map_eq_of_isCocartesianEdge (hcart (WithInitial.homTo k))).ge)

end FoundationalLemmas.PlanarModules
