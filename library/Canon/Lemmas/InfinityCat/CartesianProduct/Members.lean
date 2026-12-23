import Canon.Lemmas.ComplementaryLemmas.CartesianStructure.Products
import Canon.Lemmas.ComplementaryLemmas.Spectral.MonoidOfAlgebra
import Canon.Lemmas.InfinityCat.CartesianProduct.Diagrams
import Canon.Lemmas.InfinityCat.FullSubfamily

/-!
# Product diagrams on the parts of pointed finite sets

A diagram on the parts of a pointed finite set is a product diagram when its value at every part is
the product of its values at the points of this part.  Product diagrams are closed under pushforward
along maps of pointed finite sets.

See more: Lurie, *Higher algebra*, Proposition 2.4.1.5.

## Main definitions and results

* `InfinityCat.FinPart.productDiagrams`: the product diagrams.
* `InfinityCat.FinPart.isPushforwardClosed_productDiagrams`
-/

universe v u

open CategoryTheory SSet Simplicial Limits ComplementaryLemmas Opposite

noncomputable section

namespace InfinityCat

/-- A cone is a product if its composites with products are one. -/
theorem isProductCone_of_sigma {X : SSet.{u}} {J : Type} {K : J → Type} {x : hoFunctor.obj X}
    {y : J → hoFunctor.obj X} {z : ∀ j, K j → hoFunctor.obj X} {p : ∀ j, x ⟶ y j}
    {q : ∀ j k, y j ⟶ z j k}
    (h : IsProductCone (Fan.mk x fun s : Σ j, K j => p s.1 ≫ q s.1 s.2))
    (hq : ∀ j, IsProductCone (Fan.mk (y j) (q j))) : IsProductCone (Fan.mk x p) := by
  rw [isProductCone_iff_bijective] at h ⊢
  intro A a
  let G := (hoFunctor.map (constFunctor A X)).toFunctor
  have hb : Function.Bijective fun (g : ∀ j, a ⟶ G.obj (y j)) (s : Σ j, K j) =>
      g s.1 ≫ G.map (q s.1 s.2) :=
    (Equiv.piCurry fun j k => (a ⟶ G.obj (z j k))).symm.bijective.comp
      (Function.Bijective.piMap fun j => (isProductCone_iff_bijective _).1 (hq j) A a)
  refine (Function.Bijective.of_comp_iff' hb _).1 ?_
  refine (congrArg Function.Bijective (funext fun f => funext fun s => ?_)).mpr (h A a)
  exact (Category.assoc _ _ _).trans (congrArg (f ≫ ·) (G.map_comp _ _).symm)

section Comparison

variable {A B J : Type*} [Category* A] [Category* B] [Category* J] [Quiver.IsThin A] {X : SSet.{u}}
  (Φ : J ⥤ hoFunctor.obj X) {s : A ⥤ J} {t : B ⥤ J} {r : B ⥤ A} (c : r ⋙ s ⟶ t)
  {ι κ : Type} {cell : ι → A} {cell' : κ → B}

/-- Products of values at cells, moved along isomorphisms. -/
theorem isProductCone_of_isIso (hc : ∀ b, IsIso (Φ.map (c.app b)))
    (h : ∀ a : A, IsProductCone (Fan.mk (Φ.obj (s.obj a))
      fun i : {i // Nonempty (a ⟶ cell i)} => Φ.map (s.map i.2.some))) (b : B)
    (hb : ∀ i, Nonempty (r.obj b ⟶ cell i) →
      ∃! j, Nonempty (b ⟶ cell' j) ∧ Nonempty (r.obj (cell' j) ⟶ cell i)) :
    IsProductCone (Fan.mk (Φ.obj (t.obj b))
      fun j : {j // Nonempty (b ⟶ cell' j)} => Φ.map (t.map j.2.some)) := by
  let p (j : {j // Nonempty (b ⟶ cell' j)}) := Φ.map (s.map (r.map j.2.some))
  refine CartesianStructure.isProductCone_fan_of_iso (g := p) (asIso (Φ.map (c.app b))).symm
    (fun j => asIso (Φ.map (c.app (cell' j.1)))) (fun j => ?_) ?_
  · refine (IsIso.eq_inv_comp _).2 ?_
    rw [asIso_hom, ← Φ.map_comp, ← Φ.map_comp]
    exact congrArg Φ.map (c.naturality _).symm
  · refine isProductCone_of_sigma
      (K := fun j => {i // Nonempty (r.obj (cell' j.1) ⟶ cell i)})
      (q := fun j k => Φ.map (s.map k.2.some)) ?_ fun j => h _
    let σ : (Σ j : {j // Nonempty (b ⟶ cell' j)}, {i // Nonempty (r.obj (cell' j.1) ⟶ cell i)}) →
        {i // Nonempty (r.obj b ⟶ cell i)} :=
      fun x => ⟨x.2.1, ⟨r.map x.1.2.some ≫ x.2.2.some⟩⟩
    have hσ : Function.Bijective σ := by
      refine ⟨fun x y hxy => ?_, fun i => ?_⟩
      · obtain ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ := x
        obtain ⟨⟨j', hj'⟩, ⟨i', hi'⟩⟩ := y
        obtain rfl : i = i' := congrArg Subtype.val hxy
        obtain rfl : j = j' := (hb i ⟨r.map hj.some ≫ hi.some⟩).unique ⟨hj, hi⟩ ⟨hj', hi'⟩
        rfl
      · obtain ⟨j, ⟨hj, hj'⟩, -⟩ := hb i.1 i.2
        exact ⟨⟨⟨j, hj⟩, ⟨i.1, hj'⟩⟩, rfl⟩
    refine CartesianStructure.isProductCone_of_iso (Equiv.ofBijective σ hσ) (Iso.refl _)
      (fun _ => Iso.refl _) (fun x => ?_) (h (r.obj b))
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    change Φ.map (s.map (r.map x.1.2.some)) ≫ Φ.map (s.map x.2.2.some) = Φ.map (s.map _)
    rw [← Φ.map_comp, ← s.map_comp]
    exact congrArg (fun f => Φ.map (s.map f)) (Subsingleton.elim _ _)

end Comparison

section Nerve

variable {J Q : Type (max u v)} [Category.{v} J] [Category.{v} Q] {X : SSet.{max u v}}
  (G : nerve J ⟶ X)

/-- The functor to the homotopy category given by a map from a nerve. -/
def diagramOfNerve : J ⥤ hoFunctor.obj X :=
  nerveToHomotopyCategory J ⋙ (hoFunctor.map G).toFunctor

/-- Product diagrams that are restrictions. -/
theorem isProductDiagram_nerveMap_comp_iff {ι : Type} {cell : ι → Q} (t : Q ⥤ J) :
    IsProductDiagram cell (nerveMap t ≫ G) ↔
      ∀ b : Q, IsProductCone (Fan.mk ((diagramOfNerve G).obj (t.obj b))
        fun i : {i // Nonempty (b ⟶ cell i)} => (diagramOfNerve G).map (t.map i.2.some)) := by
  have h₀ (a : Q) : (nerveMap t ≫ G).app (op ⦋0⦌) (nerveEquiv.symm a) =
      G.app (op ⦋0⦌) (nerveEquiv.symm (t.obj a)) :=
    congrArg (G.app _) (ComposableArrows.ext₀ rfl)
  have h₁ {a b : Q} (f : a ⟶ b) : ((nerve.edgeMk f).map (nerveMap t ≫ G)).edge =
      ((nerve.edgeMk (t.map f)).map G).edge := congrArg (G.app _) (nerveMap_app_mk₁ t f)
  exact forall_congr' fun b =>
    ⟨isProductCone_edgeFan_congr (h₀ _).symm (fun _ => (h₀ _).symm) fun _ => (h₁ _).symm,
      isProductCone_edgeFan_congr (h₀ _) (fun _ => h₀ _) fun _ => h₁ _⟩

end Nerve

namespace FinPart

open SatakeTheory OrderedElements

variable {D : SSet.{u}} {m n : FinPtd.{u}}

/-- The part of one point. -/
def point (m : FinPtd.{u}) (i : Fin m.card) : Fibre partsFunctor m :=
  ⟨⟨OrderDual.toDual {i}⟩⟩

/-- The part of one point lies under the parts that contain it. -/
theorem nonempty_hom_point_iff (b : Fibre partsFunctor m) (i : Fin m.card) :
    Nonempty (b ⟶ point m i) ↔ i ∈ OrderDual.ofDual b.val.down :=
  ⟨fun ⟨⟨h⟩⟩ => h rfl, fun h => ⟨⟨fun _ hj => (Set.mem_singleton_iff.1 hj) ▸ h⟩⟩⟩

variable (D) in
/-- The diagrams that send a part to the product of their values at its points. -/
def productDiagrams : Set ((diagrams D) _⦋0⦌) :=
  {x | ∀ (m : FinPtd.{u}) (h : (diagramsProj D).app _ x = nerveEquiv.symm m),
    IsProductDiagram (point m) (diagramOf x h)}

/-- **Product diagrams are closed under pushforward.** -/
theorem isPushforwardClosed_productDiagrams [Quasicategory D] :
    IsPushforwardClosed (diagramsProj D) (productDiagrams D) := by
  intro e hc hx n' hn
  obtain ⟨m, n, α, he⟩ := ComposableArrows.mk₁_surjective ((diagramsProj D).app _ e)
  obtain rfl : n = n' := nerveEquiv.symm.injective ((proj_δ_zero he).symm.trans hn)
  have h₀ := hx m (proj_δ_one he)
  rw [← nerveMap_source_edgeDiagram he, isProductDiagram_nerveMap_comp_iff] at h₀
  suffices h₁ : IsProductDiagram (point n) (diagramOf ((diagrams D).δ 0 e) (proj_δ_zero he)) from h₁
  rw [← nerveMap_target_edgeDiagram he, isProductDiagram_nerveMap_comp_iff]
  refine fun b => isProductCone_of_isIso (diagramOfNerve (edgeDiagram e he)) (cross α) (fun b =>
    (isInvertibleEdge_iff_isIso_class _).1 (isInvertibleEdge_cross he hc b)) h₀ b fun i hi => ?_
  obtain ⟨j, hj, hij⟩ := (nonempty_hom_point_iff _ i).1 hi
  refine ⟨j, ⟨(nonempty_hom_point_iff _ _).2 hj, (nonempty_hom_point_iff _ _).2 ⟨j, rfl, hij⟩⟩,
    fun k hk => ?_⟩
  obtain ⟨k', rfl, hk'⟩ := (nonempty_hom_point_iff _ i).1 hk.2
  exact Option.some_injective _ (hk'.symm.trans hij)

end FinPart

end InfinityCat
