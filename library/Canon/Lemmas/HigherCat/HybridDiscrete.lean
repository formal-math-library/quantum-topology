import Canon.HigherCat.Hybrid
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.DiscretePullback

/-!
# The discreteness condition up to weak equivalence

The discreteness condition `HigherCat.SatisfiesSC` asks for a levelwise weak homotopy equivalence
from the diagram behind a `0` to a constant diagram at a discrete simplicial set. This file
collects what follows from the definition alone: maps into discrete simplicial sets extend along
weak homotopy equivalences, a diagram isomorphic to a constant discrete one satisfies the
condition, the maps of a diagram that satisfies it are weak homotopy equivalences, and the
condition is invariant under levelwise weak homotopy equivalences.

## Main results

* `HigherCat.discrete_hom_ext_of_surjective`, `HigherCat.exists_comp_eq_discrete`: maps into
  discrete simplicial sets and weak homotopy equivalences.
* `HigherCat.SatisfiesSC.of_iso`: the strict form of the condition implies it.
* `HigherCat.SatisfiesSC.isWeakEquivalence_map`: the diagram behind the `0` is essentially
  constant.
* `HigherCat.satisfiesSC_iff_of_isWeakEquivalence`: invariance under levelwise weak homotopy
  equivalences.
* `HigherCat.satisfiesSC_iff_isWeakEquivalence`: the condition in elementary terms.
* `HigherCat.satisfiesSC_iff_iso_of_iso_discrete`: for a diagram with discrete levels behind
  the `0` the condition is the strict one.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {n : ℕ}

/-! ### Maps into discrete simplicial sets -/

/-- Two maps into a discrete simplicial set agree as soon as they agree after a map that is
surjective on connected components. -/
theorem discrete_hom_ext_of_surjective {K L : SSet.{u}} {T : Type u} {d : K ⟶ L}
    (hd : Function.Surjective (SSet.mapπ₀ d)) {v w : L ⟶ discrete.obj T} (h : d ≫ v = d ≫ w) :
    v = w := by
  apply discreteHomEquiv.injective
  funext c
  obtain ⟨c', rfl⟩ := hd c
  have e := congrArg discreteHomEquiv h
  rw [discreteHomEquiv_comp, discreteHomEquiv_comp] at e
  exact congrFun e c'

/-- A map into a discrete simplicial set extends along every weak homotopy equivalence. -/
theorem exists_comp_eq_discrete {K L : SSet.{u}} {T : Type u} {d : K ⟶ L}
    (hd : IsWeakEquivalence d) (b : K ⟶ discrete.obj T) :
    ∃ c : L ⟶ discrete.obj T, d ≫ c = b := by
  let e : SSet.π₀ K ≃ SSet.π₀ L := Equiv.ofBijective _ hd.bijective_mapπ₀
  refine ⟨discreteHomEquiv.symm (discreteHomEquiv b ∘ e.symm), ?_⟩
  apply discreteHomEquiv.injective
  rw [discreteHomEquiv_comp, Equiv.apply_symm_apply]
  funext c
  exact congrArg (discreteHomEquiv b) (e.symm_apply_apply c)

/-! ### The discreteness condition -/

/-- The strict form of the discreteness condition implies it: if for every choice of the
earlier indices the diagram behind the `0` at place `j` is isomorphic to a constant diagram at
a discrete simplicial set, then the discreteness condition holds at place `j`. -/
theorem SatisfiesSC.of_iso {X : NUpleSimplicialSpace.{u} n} {j : Fin n}
    (h : ∀ k : Fin n → SimplexCategory, ∃ S : Type u,
      Nonempty ((freezeFunctor j k).op ⋙ X ≅
        NUpleSimplicialSpace.const n (discrete.obj S))) : SatisfiesSC X j := by
  intro k
  obtain ⟨S, ⟨e⟩⟩ := h k
  exact ⟨S, e.hom, fun x => isWeakEquivalence_of_isIso (e.hom.app x)⟩

/-- Under the discreteness condition at place `j`, every map of the diagram behind the `0` at
place `j` is a weak homotopy equivalence: the diagram is essentially constant. -/
theorem SatisfiesSC.isWeakEquivalence_map {X : NUpleSimplicialSpace.{u} n} {j : Fin n}
    (h : SatisfiesSC X j) (k : Fin n → SimplexCategory) {x y : Fin n → SimplexCategory}
    (f : x ⟶ y) : IsWeakEquivalence (X.map ((freezeFunctor j k).map f).op) := by
  obtain ⟨S, α, hα⟩ := h k
  have hn : ((freezeFunctor j k).op ⋙ X).map f.op ≫ α.app (op x) = α.app (op y) :=
    (α.naturality f.op).trans (Category.comp_id _)
  refine IsWeakEquivalence.of_comp_right (hα (op x)) ?_
  change IsWeakEquivalence (((freezeFunctor j k).op ⋙ X).map f.op ≫ α.app (op x))
  rw [hn]
  exact hα (op y)

/-- The discreteness condition passes from a diagram to one that receives a levelwise weak
homotopy equivalence from it. -/
theorem SatisfiesSC.of_isWeakEquivalence_app {X Y : NUpleSimplicialSpace.{u} n} {j : Fin n}
    (φ : X ⟶ Y) (hφ : ∀ x, IsWeakEquivalence (φ.app x)) (h : SatisfiesSC X j) :
    SatisfiesSC Y j := by
  intro k
  obtain ⟨S, α, hα⟩ := h k
  choose β hβ using fun x : (Fin n → SimplexCategory)ᵒᵖ =>
    exists_comp_eq_discrete (hφ ((freezeFunctor j k).op.obj x)) (α.app x)
  refine ⟨S, ⟨β, fun x y f => ?_⟩, fun x => ?_⟩
  · refine discrete_hom_ext_of_surjective
      (hφ ((freezeFunctor j k).op.obj x)).bijective_mapπ₀.2 ?_
    have h1 : φ.app ((freezeFunctor j k).op.obj x) ≫ ((freezeFunctor j k).op ⋙ Y).map f =
        ((freezeFunctor j k).op ⋙ X).map f ≫ φ.app ((freezeFunctor j k).op.obj y) :=
      (φ.naturality ((freezeFunctor j k).op.map f)).symm
    rw [← Category.assoc, h1, Category.assoc, hβ y, ← Category.assoc, hβ x]
    exact α.naturality f
  · refine IsWeakEquivalence.of_comp_left (hφ ((freezeFunctor j k).op.obj x)) ?_
    rw [hβ x]
    exact hα x

/-- The discreteness condition passes from a diagram to one that maps to it by a levelwise weak
homotopy equivalence. -/
theorem SatisfiesSC.of_isWeakEquivalence_app' {X Y : NUpleSimplicialSpace.{u} n} {j : Fin n}
    (φ : X ⟶ Y) (hφ : ∀ x, IsWeakEquivalence (φ.app x)) (h : SatisfiesSC Y j) :
    SatisfiesSC X j := by
  intro k
  obtain ⟨S, β, hβ⟩ := h k
  exact ⟨S, Functor.whiskerLeft (freezeFunctor j k).op φ ≫ β, fun x => (hφ _).comp (hβ x)⟩

/-- The discreteness condition is invariant under levelwise weak homotopy equivalences. -/
theorem satisfiesSC_iff_of_isWeakEquivalence {X Y : NUpleSimplicialSpace.{u} n} (j : Fin n)
    (φ : X ⟶ Y) (hφ : ∀ x, IsWeakEquivalence (φ.app x)) : SatisfiesSC X j ↔ SatisfiesSC Y j :=
  ⟨SatisfiesSC.of_isWeakEquivalence_app φ hφ, SatisfiesSC.of_isWeakEquivalence_app' φ hφ⟩

/-- The discreteness condition at place `j` in elementary terms: for every choice of the
earlier indices, the level behind the `0` with all later indices `0` maps to a discrete
simplicial set by a weak homotopy equivalence, and every degeneracy map from it to a level
behind the `0` is a weak homotopy equivalence. -/
theorem satisfiesSC_iff_isWeakEquivalence (X : NUpleSimplicialSpace.{u} n) (j : Fin n) :
    SatisfiesSC X j ↔ ∀ k : Fin n → SimplexCategory,
      (∃ (S : Type u) (a : X.obj (op ((freezeFunctor j k).obj (zeroIndex n))) ⟶ discrete.obj S),
        IsWeakEquivalence a) ∧
      ∀ x : Fin n → SimplexCategory,
        IsWeakEquivalence (X.map ((freezeFunctor j k).map (toZero x)).op) := by
  constructor
  · intro h k
    obtain ⟨S, α, hα⟩ := h k
    exact ⟨⟨S, α.app (op (zeroIndex n)), hα _⟩, fun x => h.isWeakEquivalence_map k (toZero x)⟩
  · intro h k
    obtain ⟨⟨S, a, ha⟩, hd⟩ := h k
    choose β hβ using fun x : (Fin n → SimplexCategory)ᵒᵖ =>
      exists_comp_eq_discrete (hd x.unop) a
    have hz : ∀ {x y : Fin n → SimplexCategory} (f : y ⟶ x), f ≫ toZero x = toZero y :=
      fun f => funext fun i => Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _
    refine ⟨S, ⟨β, fun x y f => ?_⟩, fun x => ?_⟩
    · refine discrete_hom_ext_of_surjective (hd x.unop).bijective_mapπ₀.2 ?_
      have e : X.map ((freezeFunctor j k).map (toZero x.unop)).op ≫
          ((freezeFunctor j k).op ⋙ X).map f =
            X.map ((freezeFunctor j k).map (toZero y.unop)).op := by
        change X.map ((freezeFunctor j k).map (toZero x.unop)).op ≫
          X.map ((freezeFunctor j k).map f.unop).op = _
        rw [← X.map_comp, ← op_comp, ← Functor.map_comp, hz]
      rw [← Category.assoc, e, hβ y, ← Category.assoc, hβ x]
      exact (Category.comp_id _).symm
    · refine IsWeakEquivalence.of_comp_left (hd x.unop) ?_
      rw [hβ x]
      exact ha

/-! ### Diagrams with discrete levels -/

/-- A weak homotopy equivalence between simplicial sets that are isomorphic to discrete ones is
an isomorphism. -/
theorem isIso_of_isWeakEquivalence_of_iso_discrete {K L : SSet.{u}} {S T : Type u}
    (eK : K ≅ discrete.obj S) (eL : L ≅ discrete.obj T) {a : K ⟶ L} (ha : IsWeakEquivalence a) :
    IsIso a := by
  let f : S ⟶ T := (eK.inv ≫ a ≫ eL.hom).app (op ⦋0⦌)
  have hf : discrete.map f = eK.inv ≫ a ≫ eL.hom := discrete_hom_ext fun x => rfl
  have hw : IsWeakEquivalence (discrete.map f) := by
    rw [hf]
    exact (isWeakEquivalence_of_isIso _).comp (ha.comp (isWeakEquivalence_of_isIso _))
  have hi : IsIso f := (isWeakEquivalence_discrete_map_iff_isIso f).1 hw
  have hd : IsIso (eK.inv ≫ a ≫ eL.hom) := hf ▸ (inferInstance : IsIso (discrete.map f))
  have e : a = eK.hom ≫ (eK.inv ≫ a ≫ eL.hom) ≫ eL.inv := by simp
  rw [e]
  infer_instance

/-- For a diagram whose levels behind the `0` at place `j` are isomorphic to discrete simplicial
sets, the discreteness condition is the strict one: for every choice of the earlier indices, the
diagram behind the `0` is isomorphic to a constant diagram at a discrete simplicial set. -/
theorem satisfiesSC_iff_iso_of_iso_discrete {X : NUpleSimplicialSpace.{u} n} {j : Fin n}
    (hX : ∀ k x : Fin n → SimplexCategory, ∃ T : Type u,
      Nonempty (X.obj (op ((freezeFunctor j k).obj x)) ≅ discrete.obj T)) :
    SatisfiesSC X j ↔ ∀ k : Fin n → SimplexCategory, ∃ S : Type u,
      Nonempty ((freezeFunctor j k).op ⋙ X ≅
        NUpleSimplicialSpace.const n (discrete.obj S)) := by
  refine ⟨fun h k => ?_, SatisfiesSC.of_iso⟩
  obtain ⟨S, α, hα⟩ := h k
  have hi : ∀ x, IsIso (α.app x) := fun x => by
    obtain ⟨T, ⟨e⟩⟩ := hX k x.unop
    exact isIso_of_isWeakEquivalence_of_iso_discrete e (Iso.refl _) (hα x)
  have : IsIso α := NatIso.isIso_of_isIso_app α
  exact ⟨S, ⟨asIso α⟩⟩

end HigherCat
