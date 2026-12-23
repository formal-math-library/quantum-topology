import Canon.DerivedGeometry.AnimatedAlgebra
import Canon.Lemmas.InfinityCat.Subdiagram.Bounded

/-!
# Small subdiagrams of product-preserving diagrams of spaces

A functor to spaces on the opposite of a small category that takes given cospans to products and
given objects to points has, around every small set of its simplices, a subdiagram of bounded
size that does the same: the inverse homotopy equivalences and their homotopies are added to
the operations under which the subdiagram is closed.

## Main results

* `InfinityCat.isHomotopyEquivalence_of_restrict`: a homotopy equivalence restricted to
  subobjects stable under an inverse and its homotopies is one.
* `CoherentNerve.Subdiagram.spaceMap_diagramMap`: the maps of spaces of a subdiagram.
* `CoherentNerve.Subdiagram.exists_bounded_products`: the bound.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat DerivedGeometry

noncomputable section

namespace InfinityCat

/-- A map into the target that lands in the image of an injection lifts along it. -/
theorem exists_lift_of_forall_mem_range {X A Y : SSet.{u}} (ι : A ⟶ Y)
    (hι : ∀ e, Function.Injective (ι.app e)) (g : X ⟶ Y)
    (hg : ∀ e x, g.app e x ∈ Set.range (ι.app e)) : ∃ g' : X ⟶ A, g' ≫ ι = g := by
  choose l hl using hg
  refine ⟨{ app := fun e => ↾(l e), naturality := fun e e' θ => ?_ }, ?_⟩
  · ext x
    refine hι e' ?_
    change ι.app e' (l e' (X.map θ x)) = ι.app e' (A.map θ (l e x))
    rw [hl, NatTrans.naturality_apply ι, hl, NatTrans.naturality_apply g]
  · ext e x
    exact hl e x

/-- A map between subobjects that lies over a homotopy equivalence, with an inverse and
homotopies that keep the subobjects, is a homotopy equivalence. -/
theorem isHomotopyEquivalence_of_restrict {A B X Y : SSet.{u}} {f : X ⟶ Y} {f' : A ⟶ B}
    (ιA : A ⟶ X) (ιB : B ⟶ Y) (hA : ∀ e, Function.Injective (ιA.app e))
    (hB : ∀ e, Function.Injective (ιB.app e)) (hf : f' ≫ ιB = ιA ≫ f) (g : Y ⟶ X)
    (H : SSet.Homotopy (f ≫ g) (𝟙 X)) (H' : SSet.Homotopy (g ≫ f) (𝟙 Y))
    (hg : ∀ e b, g.app e (ιB.app e b) ∈ Set.range (ιA.app e))
    (hH : ∀ e a t, H.h.app e (ιA.app e a, t) ∈ Set.range (ιA.app e))
    (hH' : ∀ e b t, H'.h.app e (ιB.app e b, t) ∈ Set.range (ιB.app e)) :
    IsHomotopyEquivalence f' := by
  have monoA : Mono ιA := by
    have : ∀ e, Mono (ιA.app e) := fun e => (mono_iff_injective _).2 (hA e)
    exact NatTrans.mono_of_mono_app ιA
  have monoB : Mono ιB := by
    have : ∀ e, Mono (ιB.app e) := fun e => (mono_iff_injective _).2 (hB e)
    exact NatTrans.mono_of_mono_app ιB
  obtain ⟨g', hg'⟩ := exists_lift_of_forall_mem_range ιA hA (ιB ≫ g) hg
  obtain ⟨K, hK⟩ := exists_lift_of_forall_mem_range ιA hA ((ιA ▷ Δ[1]) ≫ H.h)
    fun e x => hH e x.1 x.2
  obtain ⟨K', hK'⟩ := exists_lift_of_forall_mem_range ιB hB ((ιB ▷ Δ[1]) ≫ H'.h)
    fun e x => hH' e x.1 x.2
  refine ⟨g', ⟨SSet.RelativeMorphism.Homotopy.mk K ?_ ?_ ?_⟩,
    ⟨SSet.RelativeMorphism.Homotopy.mk K' ?_ ?_ ?_⟩⟩
  · rw [← cancel_mono ιA, Category.assoc, hK, SSet.ι₀_comp_assoc, H.h₀, ← Category.assoc, ← hf,
      Category.assoc, ← hg', ← Category.assoc]
    rfl
  · rw [← cancel_mono ιA, Category.assoc, hK, SSet.ι₁_comp_assoc, H.h₁, Category.comp_id]
    exact (Category.id_comp _).symm
  · ext n ⟨⟨x, hx⟩, _⟩
    exact hx.elim
  · rw [← cancel_mono ιB, Category.assoc, hK', SSet.ι₀_comp_assoc, H'.h₀, ← Category.assoc, ← hg',
      Category.assoc, ← hf, ← Category.assoc]
    rfl
  · rw [← cancel_mono ιB, Category.assoc, hK', SSet.ι₁_comp_assoc, H'.h₁, Category.comp_id]
    exact (Category.id_comp _).symm
  · ext n ⟨⟨x, hx⟩, _⟩
    exact hx.elim

end InfinityCat

namespace CoherentNerve.Subdiagram

variable {C : Type} [Category.{u} C] {p : opIndex C ⟶ SimplicialNerve Kan.{u}} {F : Family p}

/-- The nerve of the opposite of a small category has small sets of simplices. -/
theorem small_opIndex (C : Type) [Category.{u} C] (n : SimplexCategoryᵒᵖ) :
    Small.{u} ((opIndex C).obj n) := by
  let α := Σ o : Fin (n.unop.len + 1) → C, ∀ i j, i ≤ j → (o j ⟶ o i)
  refine small_of_injective (β := α)
    (f := fun x : ComposableArrows (AsSmall.{u + 1} Cᵒᵖ) n.unop.len =>
      ⟨fun i => ((x ⋙ (AsSmall.down : AsSmall.{u + 1} Cᵒᵖ ⥤ Cᵒᵖ)).obj i).unop,
        fun i j h => ((x ⋙ (AsSmall.down : AsSmall.{u + 1} Cᵒᵖ ⥤ Cᵒᵖ)).map (homOfLE h)).unop⟩) ?_
  intro x y h
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
  refine CategoryTheory.Functor.hext (fun i => ?_) fun i j f => ?_
  · exact congrArg (fun z => AsSmall.up.obj (op z)) (congrFun h₁ i)
  · have key : ∀ (o o' : Fin (n.unop.len + 1) → C) (a : ∀ i j, i ≤ j → (o j ⟶ o i))
        (a' : ∀ i j, i ≤ j → (o' j ⟶ o' i)), o = o' → HEq a a' →
        HEq ((AsSmall.up : Cᵒᵖ ⥤ AsSmall.{u + 1} Cᵒᵖ).map (a i j (leOfHom f)).op)
          ((AsSmall.up : Cᵒᵖ ⥤ AsSmall.{u + 1} Cᵒᵖ).map (a' i j (leOfHom f)).op) := by
      intro o o' a a' e ha
      subst e
      cases eq_of_heq ha
      rfl
    exact key _ _ _ _ h₁ h₂

/-- The inclusion of the spaces of a subdiagram. -/
def inclusion (hF : F.IsClosed) (a : C) :
    spaceAt (diagramMap hF) a ⟶ spaceAt p a :=
  eqToHom (congrArg (fun X : Kan.{u} => X.obj) (objAt_diagramMap hF (opVertex a))) ≫
    (F.hom (opVertex a)).hom

/-- The image of the inclusion of a space of a subdiagram is the image of its morphism. -/
theorem range_inclusion (hF : F.IsClosed) (a : C) (e : SimplexCategoryᵒᵖ) :
    Set.range ((inclusion hF a).app e) = Set.range ((F.hom (opVertex a)).hom.app e) := by
  have key : ∀ {A A' B : SSet.{u}} (h : A' = A) (g : A ⟶ B),
      Set.range ((eqToHom h ≫ g).app e) = Set.range (g.app e) := by
    intro A A' B h g
    subst h
    rfl
  exact key _ _

/-- The inclusion of a space of a subdiagram is injective where its morphism is. -/
theorem injective_inclusion (hF : F.IsClosed) (a : C) (e : SimplexCategoryᵒᵖ)
    (h : Function.Injective ((F.hom (opVertex a)).hom.app e)) :
    Function.Injective ((inclusion hF a).app e) := by
  have key : ∀ {A A' B : SSet.{u}} (h' : A' = A) (g : A ⟶ B),
      Function.Injective (g.app e) → Function.Injective ((eqToHom h' ≫ g).app e) := by
    intro A A' B h' g hg
    subst h'
    exact hg
  exact key _ _ h

/-- The morphism of a simplex of dimension `0` of a mapping object of Kan complexes commutes
with morphisms as the simplex does. -/
theorem hom_comm_of_sComp_eq {X Y P Q : Kan.{u}} {ι : X ⟶ P} {κ : Y ⟶ Q}
    {y : (sHom X Y).obj (op ⦋0⦌)} {x : (sHom P Q).obj (op ⦋0⦌)}
    (h : sComp y (constSimplex κ (op ⦋0⦌)) = sComp (constSimplex ι (op ⦋0⦌)) x) :
    ((homEquiv' X Y).symm y).hom ≫ κ.hom = ι.hom ≫ ((homEquiv' P Q).symm x).hom := by
  suffices h' : (homEquiv' X Y).symm y ≫ κ = ι ≫ (homEquiv' P Q).symm x from
    congrArg InducedCategory.Hom.hom h'
  apply (homEquiv' X Q).injective
  rw [homEquiv'_comp, homEquiv'_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    ← constSimplex_zero, ← constSimplex_zero]
  exact h

/-- The maps of spaces of a subdiagram commute with the inclusions. -/
theorem spaceMap_diagramMap (hF : F.IsClosed) {a b : C} (f : a ⟶ b) :
    spaceMap (diagramMap hF) f ≫ inclusion hF a = inclusion hF b ≫ spaceMap p f := by
  have key : ∀ {A A' B B' P P' Q Q' : SSet.{u}} (eA : A' = A) (eB : B = B') (eP : P' = P)
      (eQ : Q = Q') (y : A ⟶ B) (x : P ⟶ Q) (ι : A ⟶ P) (κ : B ⟶ Q) (ι' : A' ⟶ P') (κ' : B' ⟶ Q'),
      y ≫ κ = ι ≫ x → eqToHom eA.symm ≫ ι' ≫ eqToHom eP = ι → eqToHom eB ≫ κ' = κ ≫ eqToHom eQ →
      (eqToHom eA ≫ y ≫ eqToHom eB) ≫ κ' = ι' ≫ eqToHom eP ≫ x ≫ eqToHom eQ := by
    intro A A' B B' P P' Q Q' eA eB eP eQ y x ι κ ι' κ' h hι hκ
    subst eA eB eP eQ
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hι hκ ⊢
    rw [hκ, hι, h]
  let σ : (opIndex C) _⦋1⦌ := opEdge f
  let i : ULift.{u} (Fin 2) := ⟨0⟩
  let j : ULift.{u} (Fin 2) := ⟨1⟩
  let w : (Chains i j).obj (op ⦋0⦌) := nerveEquiv.symm SSet.edgePath
  have hi : vert (n := op ⦋1⦌) σ i = opVertex b := ComposableArrows.ext₀ rfl
  have hj : vert (n := op ⦋1⦌) σ j = opVertex a := ComposableArrows.ext₀ rfl
  have cast_comp : ∀ {A A' A'' B B' B'' : SSet.{u}} (a : A'' = A') (c : A' = A) (m : A ⟶ B)
      (c' : B = B') (a' : B' = B''), eqToHom a ≫ (eqToHom c ≫ m ≫ eqToHom c') ≫ eqToHom a' =
        eqToHom (a.trans c) ≫ m ≫ eqToHom (c'.trans a') := by
    intro A A' A'' B B' B'' a c m c' a'
    subst a c c' a'
    simp
  have hom_source : ∀ {v v' : (opIndex C) _⦋0⦌} (_ : v = v') {A : SSet.{u}}
      (c : A = (F.obj v').obj) (e₁ : (F.obj v).obj = A) (e₂ : (objAt p v').obj = (objAt p v).obj),
      eqToHom e₁ ≫ (eqToHom c ≫ (F.hom v').hom) ≫ eqToHom e₂ = (F.hom v).hom := by
    intro v v' e A c e₁ e₂
    subst e c
    simp
  have hom_target : ∀ {v v' : (opIndex C) _⦋0⦌} (_ : v = v') {A : SSet.{u}}
      (c : A = (F.obj v').obj) (e₁ : (F.obj v).obj = A) (e₂ : (objAt p v).obj = (objAt p v').obj),
      eqToHom e₁ ≫ eqToHom c ≫ (F.hom v').hom = (F.hom v).hom ≫ eqToHom e₂ := by
    intro v v' e A c e₁ e₂
    subst e c
    simp
  have cast_hom : ∀ {P Q P' Q' : Kan.{u}} (hP : P' = P) (hQ : Q' = Q)
      (x : (sHom P' Q').obj (op ⦋0⦌)),
      ((homEquiv' P Q).symm (sCast hP hQ x)).hom =
        eqToHom (congrArg (fun z : Kan.{u} => z.obj) hP).symm ≫ ((homEquiv' P' Q').symm x).hom ≫
          eqToHom (congrArg (fun z : Kan.{u} => z.obj) hQ) := by
    intro P Q P' Q' hP hQ x
    subst hP hQ
    simp
    rfl
  have h := hom_comm_of_sComp_eq (isLift_lift hF (n := op ⦋1⦌) σ i j w)
  have e₁ : SSet.infinityCategoryOfSpaces.edgeMap ((diagramMap hF).app _ σ) =
      ((homEquiv' (F.obj (vert σ i)) (F.obj (vert σ j))).symm (lift hF σ i j w)).hom := rfl
  have e₂ : SSet.infinityCategoryOfSpaces.edgeMap (p.app _ σ) =
      eqToHom (congrArg (fun z : Kan.{u} => z.obj) (valueAt_obj p σ i)) ≫
        ((homEquiv' _ _).symm (arrowValue p σ i j w)).hom ≫
          eqToHom (congrArg (fun z : Kan.{u} => z.obj) (valueAt_obj p σ j)).symm := by
    rw [arrowValue, cast_hom]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, eqToHom_trans_assoc]
    exact ((Category.comp_id _).trans (Category.id_comp _)).symm.trans (by simp; rfl)
  have e₃ : spaceMap p f =
      eqToHom ((spaceAt_source p f).trans
        (congrArg (fun z : Kan.{u} => z.obj) (valueAt_obj p σ i))) ≫
        ((homEquiv' _ _).symm (arrowValue p σ i j w)).hom ≫
          eqToHom ((congrArg (fun z : Kan.{u} => z.obj) (valueAt_obj p σ j)).symm.trans
            (spaceAt_target p f)) := by
    refine (congrArg (fun z => eqToHom (spaceAt_source p f) ≫ z ≫ eqToHom (spaceAt_target p f))
      e₂).trans ?_
    exact cast_comp _ _ _ _ _
  refine Eq.trans ?_ (congrArg (fun z => inclusion hF b ≫ z) e₃).symm
  refine key (spaceAt_source (diagramMap hF) f) (spaceAt_target (diagramMap hF) f) _ _ _ _
    (F.hom (vert σ i)).hom (F.hom (vert σ j)).hom _ _ (e₁ ▸ h) ?_ ?_
  · exact hom_source hi _ _ _
  · exact hom_target hj _ _ _

/-- A cospan whose legs are to go to a product projection. -/
structure ProductShape (C : Type) [Category.{u} C] where
  /-- The first factor. -/
  fst : C
  /-- The second factor. -/
  snd : C
  /-- The vertex. -/
  apex : C
  /-- The first leg. -/
  inl : fst ⟶ apex
  /-- The second leg. -/
  inr : snd ⟶ apex

variable (C) in
/-- A small set of Kan complexes bounds subdiagrams that contain given seeds and keep the
products and points of a diagram. -/
theorem exists_bounded_products (I T Z : Type u) (P : T → ProductShape C) (pt : Z → C) :
    ∃ V : Set Kan.{u}, Small.{u} V ∧ ∀ (p : opIndex C ⟶ SimplicialNerve Kan.{u}),
      (∀ t, TakesToProduct p (P t).inl (P t).inr) → (∀ z, TakesToPoint p (pt z)) →
      ∀ s : I → Element p, ∃ (F : Family p) (hF : F.IsClosed), (∀ a, F.obj a ∈ V) ∧
        (∀ a e, Function.Injective ((F.hom a).hom.app e)) ∧ (∀ i, s i ∈ F.image) ∧
        (∀ t, TakesToProduct (diagramMap hF) (P t).inl (P t).inr) ∧
        ∀ z, TakesToPoint (diagramMap hF) (pt z) := by
  let Sx : Type u := Σ e : ULift.{u} SimplexCategoryᵒᵖ, (Δ[1] : SSet.{u}).obj e.down
  let S₀ : Type u := ULift.{u} SimplexCategoryᵒᵖ
  -- sections of products, the two homotopies of products, sections and homotopies of points
  let Ω : Type u := ((T × S₀) ⊕ (T × Sx)) ⊕ ((T × Sx × Bool) ⊕ ((Z × S₀) ⊕ (Z × Sx)))
  let ar : Ω → Type u := fun o => match o with
    | .inl (.inl _) => ULift.{u} Bool
    | .inl (.inr _) => PUnit
    | .inr (.inl _) => ULift.{u} Bool
    | .inr (.inr (.inl _)) => PEmpty
    | .inr (.inr (.inr _)) => PUnit
  obtain ⟨V, hV, key⟩ := exists_bounded (opIndex C) (small_opIndex C) I Ω ar
  refine ⟨V, hV, fun p hP hpt s => ?_⟩
  classical
  choose g hgH using hP
  choose s₀ hsH using hpt
  let H := fun t => (hgH t).1.some
  let H' := fun t => (hgH t).2.some
  let K₀ := fun z => (hsH z).1.some
  let el : ∀ (a : C) (e : SimplexCategoryᵒᵖ), (spaceAt p a).obj e → Element p :=
    fun a e z => ⟨opVertex a, e, z⟩
  let pairOp (t : T) (e : SimplexCategoryᵒᵖ)
      (k : (spaceAt p (P t).fst ⊗ spaceAt p (P t).snd : SSet.{u}).obj e → Element p)
      (y : ULift.{u} Bool → Element p) : Option (Element p) :=
    if h : ∃ x : (spaceAt p (P t).fst).obj e × (spaceAt p (P t).snd).obj e,
        y ⟨false⟩ = el _ e x.1 ∧ y ⟨true⟩ = el _ e x.2 then some (k h.choose) else none
  let unOp (a : C) (e : SimplexCategoryᵒᵖ) (k : (spaceAt p a).obj e → Element p)
      (y : PUnit.{u + 1} → Element p) : Option (Element p) :=
    if h : ∃ x : (spaceAt p a).obj e, y PUnit.unit = el _ e x then some (k h.choose) else none
  let op' : ∀ o : Ω, (ar o → Element p) → Option (Element p) := fun o => match o with
    | .inl (.inl (t, e)) => pairOp t e.down fun x => el _ _ ((g t).app e.down x)
    | .inl (.inr (t, st)) => unOp _ st.1.down fun x => el _ _ ((H t).h.app _ (x, st.2))
    | .inr (.inl (t, st, b)) => pairOp t st.1.down fun x =>
        if b then el _ _ ((H' t).h.app _ (x, st.2)).2 else el _ _ ((H' t).h.app _ (x, st.2)).1
    | .inr (.inr (.inl (z, e))) => fun _ => some (el _ _ ((s₀ z).app e.down PUnit.unit))
    | .inr (.inr (.inr (z, st))) => unOp _ st.1.down fun x =>
        el _ _ ((K₀ z).h.app _ (x, st.2))
  obtain ⟨F, hF, hFV, hinj, hseed, hop⟩ := key p s op'
  refine ⟨F, hF, hFV, hinj, hseed, fun t => ?_, fun z => ?_⟩
  all_goals
    have hmem : ∀ (a : C) (e : SimplexCategoryᵒᵖ) (x : (spaceAt p a).obj e),
        el a e x ∈ F.image ↔ x ∈ Set.range ((inclusion hF a).app e) := fun a e x => by
      rw [range_inclusion]
      rfl
    have hinj' : ∀ a e, Function.Injective ((inclusion hF a).app e) := fun a e =>
      injective_inclusion hF a e (hinj _ e)
    have el_inj : ∀ (a : C) (e : SimplexCategoryᵒᵖ) (x x' : (spaceAt p a).obj e),
        el a e x = el a e x' → x = x' := fun a e x x' h =>
      eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2
    have hun : ∀ (a : C) (e : SimplexCategoryᵒᵖ) (k : (spaceAt p a).obj e → Element p)
        (x : (spaceAt p a).obj e), unOp a e k (fun _ => el a e x) = some (k x) := fun a e k x => by
      have h : ∃ x', el a e x = el a e x' := ⟨x, rfl⟩
      refine (dif_pos h).trans ?_
      rw [el_inj a e _ _ h.choose_spec.symm]
  · have hpair : ∀ (e : SimplexCategoryᵒᵖ) (k : (spaceAt p (P t).fst ⊗ spaceAt p (P t).snd :
          SSet.{u}).obj e → Element p) (x : (spaceAt p (P t).fst ⊗ spaceAt p (P t).snd : SSet.{u}).obj e),
        pairOp t e k (fun r => if r.down then el _ e x.2 else el _ e x.1) = some (k x) := by
      intro e k x
      have h : ∃ x' : (spaceAt p (P t).fst).obj e × (spaceAt p (P t).snd).obj e,
          el _ e x.1 = el _ e x'.1 ∧ el _ e x.2 = el _ e x'.2 := ⟨x, rfl, rfl⟩
      refine (dif_pos h).trans ?_
      refine congrArg (fun z => some (k z)) ?_
      exact Prod.ext (el_inj _ e _ _ h.choose_spec.1.symm) (el_inj _ e _ _ h.choose_spec.2.symm)
    have hargs : ∀ (e : SimplexCategoryᵒᵖ)
        (b : (spaceAt (diagramMap hF) (P t).fst ⊗ spaceAt (diagramMap hF) (P t).snd : SSet.{u}).obj e)
        (r : ULift.{u} Bool), (if r.down then el _ e ((inclusion hF _).app e b.2)
          else el _ e ((inclusion hF _).app e b.1)) ∈ F.image := by
      rintro e b ⟨_ | _⟩
      · exact (hmem _ e _).2 ⟨b.1, rfl⟩
      · exact (hmem _ e _).2 ⟨b.2, rfl⟩
    refine isHomotopyEquivalence_of_restrict (inclusion hF _)
      (inclusion hF (P t).fst ⊗ₘ inclusion hF (P t).snd) (hinj' _)
      (fun e x y h => Prod.ext (hinj' _ e (congrArg Prod.fst h)) (hinj' _ e (congrArg Prod.snd h)))
      ?_ (g t) (H t) (H' t) (fun e b => ?_) (fun e x st => ?_) fun e b st => ?_
    · rw [lift_map, spaceMap_diagramMap, spaceMap_diagramMap, comp_lift]
    · exact (hmem _ e _).1 (hop (.inl (.inl (t, ⟨e⟩))) _ (hargs e b) _
        (hpair e (fun x => el _ _ ((g t).app e x)) ((inclusion hF _).app e b.1, (inclusion hF _).app e b.2)))
    · exact (hmem _ e _).1 (hop (.inl (.inr (t, ⟨⟨e⟩, st⟩)))
        (fun _ => el _ e ((inclusion hF _).app e x)) (fun _ => (hmem _ e _).2 ⟨x, rfl⟩) _
        (hun _ e (fun y => el _ _ ((H t).h.app e (y, st))) ((inclusion hF _).app e x)))
    · obtain ⟨y₁, hy₁⟩ := (hmem _ e _).1
        (hop (.inr (.inl (t, ⟨⟨e⟩, st⟩, false))) _ (hargs e b) _
          (hpair e (fun x => el _ _ ((H' t).h.app e (x, st)).1)
            ((inclusion hF _).app e b.1, (inclusion hF _).app e b.2)))
      obtain ⟨y₂, hy₂⟩ := (hmem _ e _).1
        (hop (.inr (.inl (t, ⟨⟨e⟩, st⟩, true))) _ (hargs e b) _
          (hpair e (fun x => el _ _ ((H' t).h.app e (x, st)).2)
            ((inclusion hF _).app e b.1, (inclusion hF _).app e b.2)))
      exact ⟨(y₁, y₂), Prod.ext hy₁ hy₂⟩
  · refine isHomotopyEquivalence_of_restrict (inclusion hF _) (𝟙 _) (hinj' _)
      (fun _ => Function.injective_id) (toUnit_unique _ _) (s₀ z) (K₀ z) (hsH z).2.some
      (fun e b => ?_) (fun e x st => ?_) fun e b st => ⟨_, rfl⟩
    · exact (hmem _ e _).1 (hop (.inr (.inr (.inl (z, ⟨e⟩)))) (fun r => r.elim)
        (fun r => r.elim) _ rfl)
    · exact (hmem _ e _).1 (hop (.inr (.inr (.inr (z, ⟨⟨e⟩, st⟩))))
        (fun _ => el _ e ((inclusion hF _).app e x)) (fun _ => (hmem _ e _).2 ⟨x, rfl⟩) _
        (hun _ e (fun y => el _ _ ((K₀ z).h.app e (y, st))) ((inclusion hF _).app e x)))

end CoherentNerve.Subdiagram

end
