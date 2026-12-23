import Canon.Lemmas.LanglandsTheory.UnitAssociative.EdgeScalars
import Canon.Lemmas.LanglandsTheory.UnitAssociative.PartValues

/-!
# Sections at parts with all positions as leaves

Where every position of the level of a part is a leaf, the positions of a section at a point over
the part are those of the level, in their order, and along an edge they move as the positions do.

## Main results

* `LanglandsTheory.fibre_eq_of_full`: the inputs of a position;
* `LanglandsTheory.crossing_eq_zero_of_full`: no sign where positions keep their order;
* `LanglandsTheory.isIso_algHom_of_sectionEdge`: constant algebras give isomorphisms.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry DerivedGeometry.Koszul CommDGAlgCat

namespace LanglandsTheory

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {k : Type u} [CommRing k] {β : W ⟶ DGAlgebra k} {n : ℕ}
  {σ : ComposableArrows O n} {x y : SubOperation π σ}

/-- With all positions leaves, leaves are numbered as positions. -/
theorem val_orderEmbOfFin_leaves (hx : x.leaves = Finset.univ) (c : Fin x.leaves.card) :
    (x.leaves.orderEmbOfFin rfl c : ℕ) = c := by
  have hc : x.leaves.card = (π.obj (σ.obj x.level)).card := by
    rw [hx, Finset.card_univ, Fintype.card_fin]
  have h := Finset.orderEmbOfFin_unique (s := x.leaves) rfl (f := Fin.cast hc)
    (fun c => (Finset.ext_iff.1 hx _).2 (Finset.mem_univ _)) fun _ _ h => h
  exact congrArg Fin.val (congrFun h c).symm

variable {s : partPoints ω σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) σ s) {P : PartPoint ω σ x}
  {Q : PartPoint ω σ y} {e : SSet.Edge P.point Q.point} {f : x ⟶ y}
  {v w : (moduleFamily k) _⦋0⦌}

include hs in
/-- With all positions leaves there is one module for each position of the level. -/
theorem card_eq_of_full (hx : x.leaves = Finset.univ) (hv : v = s.app _ P.point) :
    (π.obj (σ.obj x.level)).card = (vertexTuple v).index.card := by
  subst hv
  rw [← card_section_point hs P, hx, Finset.card_univ, Fintype.card_fin]

variable (φ : SSet.Edge v w) (hv : v = s.app _ P.point) (hw : w = s.app _ Q.point)
  (hφ : φ.edge = s.app _ e.edge)
  (he : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e.edge =
    ComposableArrows.mk₁ f)
  (hx : x.leaves = Finset.univ) (hy : y.leaves = Finset.univ)
  (ψ : Fin (π.obj (σ.obj x.level)).card → Fin (π.obj (σ.obj y.level)).card)
  (hψ : ∀ a, positionMap π (σ.map (homOfLE f.level_le)) a = some (ψ a))

include hv hw hφ he hψ in
/-- Along an edge positions move as those of the levels. -/
theorem indexHom_eq_of_full (a : Fin (π.obj (σ.obj x.level)).card) :
    (levelEdgeMap φ).indexHom (Fin.cast (card_eq_of_full hs hx hv) a) =
      some (Fin.cast (card_eq_of_full hs hy hw) (ψ a)) := by
  subst hv hw
  obtain rfl : φ = e.map s := SSet.Edge.ext hφ
  have hc : x.leaves.card = (π.obj (σ.obj x.level)).card := by
    rw [hx, Finset.card_univ, Fintype.card_fin]
  have hd : y.leaves.card = (π.obj (σ.obj y.level)).card := by
    rw [hy, Finset.card_univ, Fintype.card_fin]
  have h₁ : x.leaves.orderEmbOfFin rfl (Fin.cast hc.symm a) = a :=
    Fin.ext (val_orderEmbOfFin_leaves hx _)
  have h₂ : y.leaves.orderEmbOfFin rfl (Fin.cast hd.symm (ψ a)) = ψ a :=
    Fin.ext (val_orderEmbOfFin_leaves hy _)
  have hl : SubOperation.leavesMap f (Fin.cast hc.symm a) = some (Fin.cast hd.symm (ψ a)) :=
    (leavesMap_eq_some_iff f).2 (((congrArg _ h₁).trans (hψ a)).trans (congrArg some h₂.symm))
  have key := indexHom_eq_leavesMap hs he (Fin.cast hc.symm a)
  rw [hl, Option.map_some] at key
  exact key

include hv hw hφ he hψ in
/-- The inputs of a position are the positions over it. -/
theorem fibre_eq_of_full (d : Fin (π.obj (σ.obj y.level)).card) :
    fibre (levelEdgeMap φ).indexHom (Fin.cast (card_eq_of_full hs hy hw) d) =
      ({a | ψ a = d} : Finset _).map (finCongr (card_eq_of_full hs hx hv)).toEmbedding := by
  ext c
  obtain ⟨a, rfl⟩ := (finCongr (card_eq_of_full hs hx hv)).surjective c
  rw [mem_fibre, Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_filter,
    and_iff_right (Finset.mem_univ _), finCongr_apply,
    indexHom_eq_of_full hs φ hv hw hφ he hx hy ψ hψ, Option.some.injEq, Fin.cast_inj]

include hs hv hw hφ he hx hy hψ in
/-- Where positions keep their order there is no sign. -/
theorem crossing_eq_zero_of_full (hm : Monotone ψ) (S : Finset (Fin (vertexTuple v).index.card))
    (d : Fin (vertexTuple v).index.card → ℤ) :
    crossing (levelEdgeMap φ).indexHom S d = 0 := by
  refine crossing_eq_zero d fun a _ b _ => ?_
  obtain ⟨a, rfl⟩ := (finCongr (card_eq_of_full hs hx hv)).surjective a
  obtain ⟨b, rfl⟩ := (finCongr (card_eq_of_full hs hx hv)).surjective b
  rintro ⟨hlt, i, j, hi, hj, h⟩
  rw [finCongr_apply, indexHom_eq_of_full hs φ hv hw hφ he hx hy ψ hψ,
    Option.some.injEq] at hi hj
  subst hi hj
  exact (hm (le_of_lt (show a < b from hlt))).not_gt h

include hs hv hφ in
/-- An edge over a constant algebra gives an isomorphism of algebras. -/
theorem isIso_algHom_of_sectionEdge
    (hβ : β.app _ ((pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ e.edge) =
      (DGAlgebra k).σ 0 (β.app _ P.val)) : IsIso (levelEdgeMap φ).algHom := by
  subst hv
  have h₁ := congrArg Prod.fst
    (ConcreteCategory.congr_hom (NatTrans.congr_app hs.1 (op ⦋1⦌)) e.edge)
  have h₀ := congrArg Prod.fst
    (ConcreteCategory.congr_hom (NatTrans.congr_app hs.1 (op ⦋0⦌)) P.point)
  exact isIso_algHom_of_constant φ ((congrArg _ hφ).trans
    (h₁.trans (hβ.trans (congrArg ((DGAlgebra k).σ 0) h₀.symm))))

end LanglandsTheory

end
