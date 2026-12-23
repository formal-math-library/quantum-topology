import Canon.DerivedGeometry.NegatedSheaves
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.BaseChangeEdgeEnds
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyFibration
import Canon.Lemmas.DerivedGeometry.NegatedSheavesEdge
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CoherentTriangle
import Canon.Lemmas.InfinityCat.Segal.FamilySegal

/-!
# Twisting families of modules by signs of arrows

Negation of a tuple of modules commutes with every simplex of maps of tuples that has one input
over each position.  So a map to the family of modules over one position and a sign for each arrow
of the source, multiplicative in the arrows, give a second map with the same algebras and the same
values at vertices, in which every arrow is followed by negation when its sign is minus one.

## Main definitions and results

* `LanglandsTheory.SignTwist.twist`: the twisted map.
* `LanglandsTheory.SignTwist.twist_comp_algebra`, `LanglandsTheory.SignTwist.twist_comp_nFin`:
  it lies over the same base.
* `LanglandsTheory.SignTwist.comp_twist`, `LanglandsTheory.SignTwist.twist_twist`: pullback and
  composition of signs.
* `LanglandsTheory.SignTwist.twist_app_mk₁`, `LanglandsTheory.SignTwist.isCoCartesianEdge_twist`:
  the twist on edges.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SimplicialCategory
  InfinityCat DerivedGeometry CoherentNerve SSet
open DerivedGeometry.Koszul (crossing crossing_eq_zero)

noncomputable section

namespace LanglandsTheory.SignTwist

variable {k : Type u} [CommRing k]

/-- Negation at a level commutes with a map of tuples that has one input over each position. -/
theorem negLevel_comp {X Y : SemifreeTuple k} {n : SimplexCategoryᵒᵖ}
    (φ : X.level n ⟶ Y.level n) (hφ : ∀ j, ∃ a, Koszul.fibre φ.indexHom j = {a}) :
    X.negLevel n ≫ φ = φ ≫ Y.negLevel n := by
  refine ModuleTuple.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm) fun j x => ?_
  obtain ⟨a, ha⟩ := hφ j
  have hone : ∀ S : Finset (Fin X.index.card), S = {a} →
      ((∑ _b ∈ S, (1 : ℤ)).negOnePow : ℤ) = -1 := fun S hS => by
    subst hS
    exact (congrArg (fun z : ℤ => (z.negOnePow : ℤ)) (Finset.sum_singleton _ _)).trans rfl
  change (Int.negOnePow (crossing _ _ _) : ℤ) • (φ.maps j).toFun _ =
    (Int.negOnePow (crossing _ _ _) : ℤ) • -((φ.maps j).toFun x)
  rw [crossing_eq_zero, crossing_eq_zero]
  · simp only [Int.negOnePow_zero, Units.val_one, one_smul]
    refine (MultilinearMap.map_signs _ (fun _ => 1) x _ fun b _ => ⟨?_, ?_⟩).trans
      ((congrArg (· • (φ.maps j).toFun x) (hone _ ha)).trans (neg_one_zsmul _))
    · change ∑ c ∈ Koszul.fibre (𝟙 X.index : X.index ⟶ X.index) b, (x c).degree = _
      exact (Finset.sum_congr (ModuleTuple.fibre_id b) fun _ _ => rfl).trans (Finset.sum_singleton _ _)
    · rw [Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul]
      rfl
  · rintro b hb c hc ⟨hbc, -⟩
    have hS := (congrArg (fun ψ => Koszul.fibre ψ j) (Category.comp_id φ.indexHom)).trans ha
    exact hbc.ne ((Finset.mem_singleton.1 (hS ▸ hb)).trans (Finset.mem_singleton.1 (hS ▸ hc)).symm)
  · rintro b - c - ⟨hbc, i, i', hi, hi', h⟩
    obtain rfl : b = i := Option.some_injective _ hi
    obtain rfl : c = i' := Option.some_injective _ hi'
    exact lt_asymm hbc h

/-- Negation is an involution. -/
theorem negHom_comp_negHom (X : (moduleTuples k).Obj) :
    SemifreeTuple.negHom X ≫ SemifreeTuple.negHom X = 𝟙 X := by
  refine Subtype.ext (NatTrans.ext (funext fun n => ?_))
  change SemifreeTuple.negLevel X n ≫ SemifreeTuple.negLevel X n = 𝟙 _
  refine ModuleTuple.Hom.ext (Category.comp_id _) (Category.comp_id _) fun j x => ?_
  change (Int.negOnePow (crossing _ _ _) : ℤ) • -(-(x j).val) = (x j).val
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  · exact neg_neg _
  · rintro b - c - ⟨hbc, i, i', hi, hi', h⟩
    obtain rfl : b = i := Option.some_injective _ hi
    obtain rfl : c = i' := Option.some_injective _ hi'
    exact lt_asymm hbc h

/-- The endomorphism of a tuple of a sign. -/
def signHom (X : (moduleTuples k).Obj) (ε : ℤˣ) : X ⟶ X :=
  if ε = 1 then 𝟙 X else SemifreeTuple.negHom X

/-- Sign one gives the identity. -/
theorem signHom_one (X : (moduleTuples k).Obj) : signHom X 1 = 𝟙 X := if_pos rfl

/-- Sign minus one gives negation. -/
theorem signHom_neg_one (X : (moduleTuples k).Obj) :
    signHom X (-1) = SemifreeTuple.negHom X := if_neg (by decide)

/-- Signs compose by multiplication. -/
theorem signHom_mul (X : (moduleTuples k).Obj) (ε δ : ℤˣ) :
    signHom X (ε * δ) = signHom X ε ≫ signHom X δ := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [one_mul, signHom_one, Category.id_comp]
  · rcases Int.units_eq_one_or δ with rfl | rfl
    · rw [mul_one, signHom_one, Category.comp_id]
    · rw [neg_mul_neg, one_mul, signHom_one, signHom_neg_one, negHom_comp_negHom]

/-- A simplex of maps with one input over each position. -/
def HasSingleInputs {X Y : (moduleTuples k).Obj} {d : SimplexCategoryᵒᵖ}
    (F : (sHom X Y).obj d) : Prop :=
  ∀ (n : SimplexCategoryᵒᵖ) (θ : d ⟶ n) (j), ∃ a, Koszul.fibre (F.1.app n θ).indexHom j = {a}

/-- Signs commute with the simplices with one input over each position. -/
theorem sHomComp_signHom {X Y : (moduleTuples k).Obj} {d : SimplexCategoryᵒᵖ}
    (F : (sHom X Y).obj d) (hF : HasSingleInputs F) (ε : ℤˣ) :
    (sHomComp X Y Y).app d (F, constSimplex (signHom Y ε) d) =
      (sHomComp X X Y).app d (constSimplex (signHom X ε) d, F) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [signHom_one, signHom_one, sHomComp_constSimplex_id_left, sHomComp_constSimplex_id_right]
  · rw [signHom_neg_one, signHom_neg_one]
    refine Subtype.ext (Functor.functorHom_ext fun n θ => ?_)
    exact (negLevel_comp (F.1.app n θ) (hF n θ)).symm

/-- The signs of arrows, as values of maps to a nerve. -/
abbrev Signs : Type := SingleObj (ULift.{u + 1} ℤˣ)

variable {J : Type u} [LinearOrder J]

/-- A functor of the thickened order all whose simplices have one input over each position. -/
def IsSingle (S : EnrichedFunctor SSet.{u} (SimplicialThickening J) (moduleTuples k).Obj) : Prop :=
  ∀ (i j : SimplicialThickening J) (d : SimplexCategoryᵒᵖ) (σ : (i ⟶[SSet] j).obj d),
    HasSingleInputs ((S.map i j).app d σ)

variable (S : EnrichedFunctor SSet.{u} (SimplicialThickening J) (moduleTuples k).Obj)
  (g : J ⥤ Signs.{u})

/-- The sign of an arrow. -/
abbrev signOf {i j : J} (h : i ≤ j) : ℤˣ := ULift.down.{u + 1} (g.map (homOfLE h))

/-- The sign of an identity is one. -/
theorem signOf_refl (i : J) : signOf g (le_refl i) = 1 := congrArg ULift.down (g.map_id i)

/-- The sign of a composite is the product. -/
theorem signOf_trans {i j l : J} (h : i ≤ j) (h' : j ≤ l) :
    signOf g (h.trans h') = signOf g h * signOf g h' :=
  (congrArg ULift.down ((congrArg g.map (homOfLE_comp h h').symm).trans
    (g.map_comp _ _))).trans (mul_comm _ _)

/-- The twist of one mapping object: each simplex followed by the sign. -/
def twistMap (i j : SimplicialThickening J) :
    (i ⟶[SSet] j) ⟶ sHom (S.obj i) (S.obj j) where
  app d := ↾fun (σ : ComposableArrows (i ⟶ j) d.unop.len) =>
    (sHomComp _ _ _).app d ((S.map i j).app d σ,
      constSimplex (signHom (S.obj j) (signOf g (SimplicialThickening.Path.le (σ.obj 0)))) d)
  naturality d d' f := by
    ext σ
    have h : i.as ≤ j.as :=
      SimplicialThickening.Path.le ((show ComposableArrows (i ⟶ j) d.unop.len from σ).obj 0)
    change (sHomComp _ _ _).app d' ((S.map i j).app d' ((i ⟶[SSet] j).map f σ),
        constSimplex (signHom (S.obj j) (signOf g h)) d') =
      (sHom (S.obj i) (S.obj j)).map f ((sHomComp _ _ _).app d ((S.map i j).app d σ,
        constSimplex (signHom (S.obj j) (signOf g h)) d))
    rw [map_sHomComp, map_constSimplex, NatTrans.naturality_apply]

/-- The twist of a functor of the thickened order. -/
def twistFunctor (hS : IsSingle S) :
    EnrichedFunctor SSet.{u} (SimplicialThickening J) (moduleTuples k).Obj where
  obj := S.obj
  map := twistMap S g
  map_id i := by
    apply (SSet.unitHomEquiv _).injective
    have h : (S.map i i).app (op ⦋0⦌) ((eId SSet i).app (op ⦋0⦌) PUnit.unit) =
        (eId SSet (S.obj i)).app (op ⦋0⦌) PUnit.unit :=
      ConcreteCategory.congr_hom (congr_app (S.map_id i) (op ⦋0⦌)) PUnit.unit
    change (sHomComp _ _ _).app (op ⦋0⦌)
      ((S.map i i).app (op ⦋0⦌) ((eId SSet i).app (op ⦋0⦌) PUnit.unit),
        constSimplex (signHom (S.obj i) (signOf g (le_refl i.as))) (op ⦋0⦌)) = _
    rw [h, signOf_refl, signHom_one, sHomComp_constSimplex_id_right]
    rfl
  map_comp i j l := by
    ext d ⟨σ, τ⟩
    have hij : i.as ≤ j.as := SimplicialThickening.Path.le (σ.obj 0)
    have hjl : j.as ≤ l.as := SimplicialThickening.Path.le (τ.obj 0)
    have h : (S.map i l).app d ((eComp SSet i j l).app d (σ, τ)) =
        (sHomComp _ _ _).app d ((S.map i j).app d σ, (S.map j l).app d τ) :=
      ConcreteCategory.congr_hom (congr_app (S.map_comp i j l) d)
        ((σ, τ) : (i ⟶[SSet] j).obj d × (j ⟶[SSet] l).obj d)
    change (sHomComp _ _ _).app d ((S.map i l).app d ((eComp SSet i j l).app d (σ, τ)),
        constSimplex (signHom (S.obj l) (signOf g (hij.trans hjl))) d) =
      (sHomComp _ _ _).app d
        ((sHomComp _ _ _).app d ((S.map i j).app d σ,
          constSimplex (signHom (S.obj j) (signOf g hij)) d),
        (sHomComp _ _ _).app d ((S.map j l).app d τ,
          constSimplex (signHom (S.obj l) (signOf g hjl)) d))
    rw [h, signOf_trans g hij hjl, signHom_mul, ← sHomComp_constSimplex, sHomComp_assoc,
      sHomComp_assoc]
    refine congrArg (fun a => (sHomComp _ _ _).app d ((S.map i j).app d σ, a)) ?_
    rw [← sHomComp_assoc, ← sHomComp_assoc]
    refine congrArg (fun a => (sHomComp _ _ _).app d
      (a, constSimplex (signHom (S.obj l) (signOf g hjl)) d)) ?_
    exact sHomComp_signHom _ (hS j l d τ) _

/-- A simplex lying over one position has one input over each position. -/
theorem isSingle_of_toNerveApp {n : ℕ}
    (T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1))))
      (moduleTuples k).Obj)
    (hT : toNerveApp (isConstantOnEdges_moduleTuplesToFinPtd k) n T =
      (Functor.const _).obj (FinPtd.of.{u + 1} 1)) : IsSingle T := by
  intro i j d σ m θ
  let G := moduleTuplesToFinPtd k
  have key : ∀ {a b : ℕ} (α : Fin a → Option (Fin b)),
      (⟨a, b, α⟩ : Σ a b : ℕ, (Fin a → Option (Fin b))) = ⟨1, 1, some⟩ →
        ∀ q, ∃ c, Koszul.fibre α q = {c} := by
    intro a b α h
    cases h
    exact fun q => ⟨q, Finset.ext fun c => by simp [Koszul.mem_fibre]⟩
  let v : d ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ d.unop 0).op
  let F := ((T.map i j).app d σ).1
  have hv : (F.app m θ).indexHom = (F.app (op ⦋0⦌) v).indexHom := by
    have h₁ := indexHom_restrict k F (𝟙 d) θ
    have h₂ := indexHom_restrict k F (𝟙 d) v
    rw [Category.id_comp] at h₁ h₂
    exact h₁.trans h₂.symm
  let P : i ⟶ j := ((i ⟶[SSet] j).map v σ : ComposableArrows (i ⟶ j) 0).obj 0
  have hP : (F.app (op ⦋0⦌) v).indexHom = G.map ((CoherentNerve.underlying T).map P) := by
    have h₁ : (sHom (T.obj i) (T.obj j)).map v ((T.map i j).app d σ) =
        homEquiv' (T.obj i) (T.obj j) ((CoherentNerve.underlying T).map P) := by
      rw [CoherentNerve.underlying_map, Equiv.apply_symm_apply, ← NatTrans.naturality_apply]
      exact congrArg ((T.map i j).app _) (ComposableArrows.ext₀ rfl)
    have h₂ := (congrArg (fun z => G.map ((homEquiv' (T.obj i) (T.obj j)).symm z)) h₁).trans
      (congrArg G.map ((homEquiv' (T.obj i) (T.obj j)).symm_apply_apply _))
    refine Eq.trans ?_ h₂
    change _ = ((((sHom (T.obj i) (T.obj j)).map v ((T.map i j).app d σ)).1).app (op ⦋0⦌)
      (𝟙 (op ⦋0⦌))).indexHom
    change _ = (F.app (op ⦋0⦌) (v ≫ 𝟙 _)).indexHom
    rw [Category.comp_id]
  have hle : i.as ≤ j.as := SimplicialThickening.Path.le P
  have hG : G.map ((CoherentNerve.underlying T).map P) =
      G.map ((CoherentNerve.underlying T).map (edgePath i.as j.as hle)) := by
    refine (map_underlying_eq_of_hom (isConstantOnEdges_moduleTuplesToFinPtd k) T
      (p := edgePath i.as j.as hle) (q := P) ⟨⟨⟨?_⟩⟩⟩).symm
    rintro t (rfl | rfl)
    · exact P.left
    · exact P.right
  let F' : ∀ C : ComposableArrows FinPtd.{u + 1} n, Σ a b : ℕ, (Fin a → Option (Fin b)) := fun C =>
    ⟨(C.obj i.as.down).card, (C.obj j.as.down).card, C.map (homOfLE hle)⟩
  have h' : (⟨_, _, G.map ((CoherentNerve.underlying T).map (edgePath i.as j.as hle))⟩ :
      Σ a b : ℕ, (Fin a → Option (Fin b))) = ⟨1, 1, some⟩ := congrArg F' hT
  intro p
  obtain ⟨c, hc⟩ := key _ h' p
  exact ⟨c, (congrArg (fun α => Koszul.fibre α p) (hv.trans (hP.trans hG))).trans hc⟩

/-- A map of simplices takes the twist to the twist of the restriction. -/
theorem twistFunctor_comp {J' : Type u} [LinearOrder J'] (f : J' →o J) (hS : IsSingle S)
    (hS' : IsSingle ((SimplicialThickening.functor f).comp SSet S)) :
    twistFunctor ((SimplicialThickening.functor f).comp SSet S) (f.monotone.functor ⋙ g) hS' =
      (SimplicialThickening.functor f).comp SSet (twistFunctor S g hS) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  rfl

variable {A A' : SSet.{u + 1}} (s : A ⟶ moduleFamily k)
  (hs : s ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1))
  (ε : A ⟶ nerve Signs.{u})

include hs in
/-- Every simplex of a map to the modules over one position has one input over each position. -/
theorem isSingle_app {d : SimplexCategoryᵒᵖ} (a : A.obj d) : IsSingle (s.app d a) := by
  refine isSingle_of_toNerveApp _ ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hs d) a).trans rfl

/-- The signs of the arrows of a simplex, on the order of its vertices. -/
abbrev signsAt {d : SimplexCategoryᵒᵖ} (a : A.obj d) : ULift.{u} (Fin (d.unop.len + 1)) ⥤ Signs.{u} :=
  CoherentNerve.down.{u} _ ⋙ (show ComposableArrows Signs.{u} d.unop.len from ε.app d a)

/-- **The twist of a map to the modules over one position by signs of arrows.** -/
def twist : A ⟶ moduleFamily k where
  app d := ↾fun a => twistFunctor (s.app d a) (signsAt ε a) (isSingle_app s hs a)
  naturality d d' f := by
    ext a
    have key : ∀ (T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d'.unop.len + 1))))
        (moduleTuples k).Obj) (g' : ULift.{u} (Fin (d'.unop.len + 1)) ⥤ Signs.{u}) (hT : IsSingle T),
        T = (SimplicialThickening.functor f.unop.toOrderHom.uliftMap).comp SSet (s.app d a) →
        g' = f.unop.toOrderHom.uliftMap.monotone.functor ⋙ signsAt ε a →
          twistFunctor T g' hT = (SimplicialThickening.functor f.unop.toOrderHom.uliftMap).comp SSet
            (twistFunctor (s.app d a) (signsAt ε a) (isSingle_app s hs a)) := by
      rintro T g' hT rfl rfl
      exact twistFunctor_comp _ _ _ _ hT
    refine key _ _ (isSingle_app s hs _) (NatTrans.naturality_apply s f a) ?_
    change CoherentNerve.down.{u} _ ⋙ ε.app d' (A.map f a) = _
    rw [NatTrans.naturality_apply]
    rfl

/-- Postcomposition with a sign has the algebra part of what it is composed with. -/
theorem algebraPart_sHomComp_signHom {X Y : (moduleTuples k).Obj} {d : SimplexCategoryᵒᵖ}
    (F : (sHom X Y).obj d) (δ : ℤˣ) :
    (algebraPart X Y).app d ((sHomComp X Y Y).app d (F, constSimplex (signHom Y δ) d)).1 =
      (algebraPart X Y).app d F.1 := by
  rcases Int.units_eq_one_or δ with rfl | rfl
  · rw [signHom_one, sHomComp_constSimplex_id_right]
  · rw [signHom_neg_one]
    refine Functor.functorHom_ext fun n θ => ?_
    exact Category.comp_id _

/-- The twist has the algebras of the map. -/
theorem twist_comp_algebra :
    twist s hs ε ≫ moduleFamilyToAlgebra k = s ≫ moduleFamilyToAlgebra k := by
  ext d a
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  ext d' σ
  exact Subtype.ext (algebraPart_sHomComp_signHom _ _)

/-- A sign keeps the positions. -/
theorem map_signHom_finPtd (X : (moduleTuples k).Obj) (δ : ℤˣ) :
    (moduleTuplesToFinPtd k).map (signHom X δ) = 𝟙 _ := by
  rcases Int.units_eq_one_or δ with rfl | rfl
  · rw [signHom_one, CategoryTheory.Functor.map_id]
  · rw [signHom_neg_one]
    rfl

/-- The maps underlying the twist are those of the functor, followed by signs. -/
theorem underlying_twistFunctor_map (hS : IsSingle S) {i j : SimplicialThickening J} (p : i ⟶ j) :
    (CoherentNerve.underlying (twistFunctor S g hS)).map p =
      (CoherentNerve.underlying S).map p ≫
        signHom (S.obj j) (signOf g (SimplicialThickening.Path.le p)) := by
  change _ = (show S.obj i ⟶ S.obj j from (CoherentNerve.underlying S).map p) ≫
    signHom (S.obj j) (signOf g (SimplicialThickening.Path.le p))
  rw [CoherentNerve.underlying_map]
  refine (homEquiv' (S.obj i) (S.obj j)).symm_apply_eq.2 ?_
  rw [homEquiv'_comp, CoherentNerve.underlying_map, Equiv.apply_symm_apply, ← constSimplex_zero]
  rfl

/-- The twist lies over one position. -/
theorem twist_comp_nFin :
    twist s hs ε ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
  refine Eq.trans ?_ hs
  ext d a
  let T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
    (moduleTuples k).Obj := s.app d a
  refine congrArg (CoherentNerve.up.{u} _ ⋙ ·) ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq ?_
  change (moduleTuplesToFinPtd k).map ((CoherentNerve.underlying
      (twistFunctor T (signsAt ε a) (isSingle_app s hs a))).map (edgePath i j (leOfHom h))) =
    (moduleTuplesToFinPtd k).map ((CoherentNerve.underlying T).map (edgePath i j (leOfHom h)))
  refine (congrArg (moduleTuplesToFinPtd k).map
    (underlying_twistFunctor_map T (signsAt ε a) (isSingle_app s hs a) _)).trans ?_
  exact (((moduleTuplesToFinPtd k).map_comp _ _).trans
    (congrArg (_ ≫ ·) (map_signHom_finPtd _ _))).trans (Category.comp_id _)

/-- The twist commutes with pullback along a map of the source. -/
theorem comp_twist (f : A' ⟶ A)
    (hf : (f ≫ s) ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1)) :
    twist (f ≫ s) hf (f ≫ ε) = f ≫ twist s hs ε :=
  rfl

/-- Where all the signs of a simplex are one the twist is the map. -/
theorem twist_app_of_forall {d : SimplexCategoryᵒᵖ} (a : A.obj d)
    (h : ∀ (i j : ULift.{u} (Fin (d.unop.len + 1))) (hij : i ≤ j), signOf (signsAt ε a) hij = 1) :
    (twist s hs ε).app d a = s.app d a := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  ext d' σ
  let σ' : ComposableArrows (i ⟶ j) d'.unop.len := σ
  change (sHomComp _ _ _).app d' ((EnrichedFunctor.map (s.app d a) i j).app d' σ,
    constSimplex (signHom _ (signOf (signsAt ε a) (SimplicialThickening.Path.le (σ'.obj 0)))) d') = _
  rw [h, signHom_one, sHomComp_constSimplex_id_right]
  rfl

/-- The twist has the values of the map at vertices. -/
theorem twist_app_zero (a : A _⦋0⦌) : (twist s hs ε).app _ a = s.app _ a :=
  twist_app_of_forall s hs ε a fun i j hij => by
    obtain rfl : i = j := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
    exact signOf_refl _ i

/-- Two twists are the twist by the product of the signs. -/
theorem twist_twist (ε' ε'' : A ⟶ nerve Signs.{u})
    (h : ∀ {d : SimplexCategoryᵒᵖ} (a : A.obj d) (i j : ULift.{u} (Fin (d.unop.len + 1)))
      (hij : i ≤ j),
      signOf (signsAt ε'' a) hij = signOf (signsAt ε a) hij * signOf (signsAt ε' a) hij) :
    twist (twist s hs ε) (twist_comp_nFin s hs ε) ε' = twist s hs ε'' := by
  ext d a
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  ext d' σ
  let σ' : ComposableArrows (i ⟶ j) d'.unop.len := σ
  have hij := SimplicialThickening.Path.le (σ'.obj 0)
  change (sHomComp _ _ _).app d'
      ((sHomComp _ _ _).app d' ((EnrichedFunctor.map (s.app d a) i j).app d' σ,
        constSimplex (signHom _ (signOf (signsAt ε a) hij)) d'),
      constSimplex (signHom _ (signOf (signsAt ε' a) hij)) d') =
    (sHomComp _ _ _).app d' ((EnrichedFunctor.map (s.app d a) i j).app d' σ,
      constSimplex (signHom _ (signOf (signsAt ε'' a) hij)) d')
  rw [h, signHom_mul, ← sHomComp_constSimplex, sHomComp_assoc]

/-- The twist of a functor on one arrow is that arrow followed by its sign. -/
theorem twist_app_mk₁ (a : A _⦋1⦌) {X Y : (moduleTuples k).Obj} (f : X ⟶ Y)
    (ha : s.app _ a = (ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :
    (twist s hs ε).app _ a = (ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁
      (f ≫ signHom Y (signOf (signsAt ε a)
        (show (⟨0⟩ : ULift.{u} (Fin 2)) ≤ ⟨1⟩ from Fin.zero_le (1 : Fin 2))))) := by
  change twistFunctor (s.app _ a) (signsAt ε a) (isSingle_app s hs a) = _
  have key : ∀ (hS : IsSingle (CoherentNerve.ofOrderFunctor
      (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ f))) (g : ULift.{u} (Fin 2) ⥤ Signs.{u}),
      twistFunctor _ g hS = CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙
        ComposableArrows.mk₁ (f ≫ signHom Y (signOf g
          (show (⟨0⟩ : ULift.{u} (Fin 2)) ≤ ⟨1⟩ from Fin.zero_le (1 : Fin 2))))) := by
    intro hS g
    refine EnrichedFunctor.ext _ (fun i => ?_) fun i j => ?_
    · obtain ⟨⟨i⟩⟩ := i
      fin_cases i <;> rfl
    obtain ⟨⟨i⟩⟩ := i
    obtain ⟨⟨j⟩⟩ := j
    fin_cases i <;> fin_cases j
    all_goals refine (Category.comp_id _).trans ?_
    all_goals ext d σ
    · exact (sHomComp_constSimplex (𝟙 X) (signHom X (signOf g (le_refl (⟨0⟩ : ULift.{u} (Fin 2)))))
        d).trans (congrArg (constSimplex · d) (by rw [signOf_refl, signHom_one, Category.comp_id]; rfl))
    · exact sHomComp_constSimplex f (signHom Y (signOf g _)) d
    · exact absurd (SimplicialThickening.Path.le ((σ : ComposableArrows _ _).obj 0))
        (by decide : ¬ (1 : Fin 2) ≤ 0)
    · exact (sHomComp_constSimplex (𝟙 Y) (signHom Y (signOf g (le_refl (⟨1⟩ : ULift.{u} (Fin 2)))))
        d).trans (congrArg (constSimplex · d) (by rw [signOf_refl, signHom_one, Category.comp_id]; rfl))
  have gen : ∀ (T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
      (moduleTuples k).Obj) (hS : IsSingle T),
      T = CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ f) →
      twistFunctor T (signsAt ε a) hS = CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙
        ComposableArrows.mk₁ (f ≫ signHom Y (signOf (signsAt ε a)
          (show (⟨0⟩ : ULift.{u} (Fin 2)) ≤ ⟨1⟩ from Fin.zero_le (1 : Fin 2))))) := by
    rintro T hS rfl
    exact key hS _
  exact gen _ (isSingle_app s hs a) ha

/-- On a degenerate edge a sign minus one gives the edge of negation. -/
theorem twist_app_of_eq_σ (a : A _⦋1⦌) (v : (moduleFamily k) _⦋0⦌)
    (ha : s.app _ a = (moduleFamily k).σ 0 v)
    (hε : signOf (signsAt ε a)
      (show (⟨0⟩ : ULift.{u} (Fin 2)) ≤ ⟨1⟩ from Fin.zero_le (1 : Fin 2)) = -1) :
    (twist s hs ε).app _ a = SemifreeTuple.negEdge (v.obj ⟨⟨0⟩⟩) := by
  obtain ⟨X, rfl⟩ : ∃ X, v = (ofNerve (moduleTuples k).Obj).app (op ⦋0⦌) (ComposableArrows.mk₀ X) :=
    ⟨tupleOf v, (tupleVertex_tupleOf v).symm⟩
  rw [twist_app_mk₁ s hs ε a (𝟙 X) (ha.trans (CoherentNerve.σ_ofNerve_mk₀ X)), hε,
    signHom_neg_one, Category.id_comp]
  rfl

/-- Negation is an invertible edge of modules. -/
theorem isInvertibleEdge_ofNerve_signHom (X : (moduleTuples k).Obj) (δ : ℤˣ) :
    (moduleFamily k).IsInvertibleEdge
      ((ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ (signHom X δ))) := by
  let e : (nerve (moduleTuples k).Obj).Edge (nerveEquiv.symm X) (nerveEquiv.symm X) :=
    nerve.edgeMk (signHom X δ)
  have h : signHom X δ ≫ signHom X δ = 𝟙 X := by
    rw [← signHom_mul, Int.units_mul_self, signHom_one]
  let I : e.InvStruct :=
    { inv := e
      homInvId := ((nerve.nonempty_compStruct_iff (signHom X δ) (signHom X δ) (𝟙 X)).2 h).some.ofEq
        rfl rfl (Edge.ext_iff.1 (nerve.edgeMk_id X))
      invHomId := ((nerve.nonempty_compStruct_iff (signHom X δ) (signHom X δ) (𝟙 X)).2 h).some.ofEq
        rfl rfl (Edge.ext_iff.1 (nerve.edgeMk_id X)) }
  exact ⟨(I.map (ofNerve (moduleTuples k).Obj)).ofEq rfl⟩

variable [Algebra ℚ k]

/-- **The twist keeps coCartesian edges.** -/
theorem isCoCartesianEdge_twist (a : A _⦋1⦌)
    (ha : IsCoCartesianEdge (moduleFamilyProj k) (s.app _ a)) :
    IsCoCartesianEdge (moduleFamilyProj k) ((twist s hs ε).app _ a) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  obtain ⟨X, Y, f, hf⟩ : ∃ (X Y : (moduleTuples k).Obj) (f : X ⟶ Y),
      s.app _ a = (ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ (s.app _ a)⟩
  let N := ofNerve (moduleTuples k).Obj
  let δ := signOf (signsAt ε a)
    (show (⟨0⟩ : ULift.{u} (Fin 2)) ≤ ⟨1⟩ from Fin.zero_le (1 : Fin 2))
  let t := N.app (op ⦋2⦌) (ComposableArrows.mk₂ f (signHom Y δ))
  have h₂ : (moduleFamily k).δ 2 t = s.app _ a :=
    ((SSet.δ_naturality_apply N 2 _).symm.trans (congrArg _ (nerve.δ₂_mk₂_eq _ _))).trans hf.symm
  have h₀ : (moduleFamily k).δ 0 t = N.app (op ⦋1⦌) (ComposableArrows.mk₁ (signHom Y δ)) :=
    (SSet.δ_naturality_apply N 0 _).symm.trans (congrArg _ (nerve.δ₀_mk₂_eq _ _))
  have h₁ : (moduleFamily k).δ 1 t = (twist s hs ε).app _ a :=
    ((SSet.δ_naturality_apply N 1 _).symm.trans (congrArg _ (nerve.δ₁_mk₂_eq _ _))).trans
      (twist_app_mk₁ s hs ε a f hf).symm
  rw [← h₁]
  refine IsCoCartesianEdge.long_of_triangle (innerFibration_moduleFamilyProj k) t
    (h₂.symm ▸ ha) ?_
  rw [h₀]
  exact isCoCartesianEdge_of_isInvertibleEdge (innerFibration_moduleFamilyProj k)
    (Edge.mk' _) (isInvertibleEdge_ofNerve_signHom Y δ)

end LanglandsTheory.SignTwist
