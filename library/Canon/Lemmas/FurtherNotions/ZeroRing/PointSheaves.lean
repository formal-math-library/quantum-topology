import Canon.DerivedGeometry.QCoh
import Canon.Lemmas.InfinityCat.PrLDuality.NerveTrivialFibration
import Canon.Lemmas.InfinityCat.ZeroStableCategory

/-!
# Quasi-coherent sheaves over the zero ring

Over the zero ring all dg algebras and all their modules are zero, so a map of tuples of modules is
a map of their positions and the family of modules is a trivial fibration onto its base.  Hence a
prestack over the zero ring has one quasi-coherent sheaf.

## Main results

* `InfinityCat.trivialFibrations_of_vertices`: trivial fibrations given by lifts of vertices.
* `InfinityCat.trivialFibrations_coCartesianSectionsProj`: sections of a trivial fibration.
* `CoherentNerve.exists_ofOrderFunctor_eq`: coherent nerves with constant mapping objects.
* `DerivedGeometry.trivialFibrations_moduleFamilyProj`: the family of modules.
* `DerivedGeometry.Prestack.isEquivalence_from_qcoh`: the quasi-coherent sheaves.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet MorphismProperty InfinityCat

namespace InfinityCat

/-- A map of simplicial sets is a trivial fibration if it is surjective on vertices and its
simplices are those of the target with a choice of lifts of their vertices. -/
theorem trivialFibrations_of_vertices {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : Function.Surjective (p.app (op ⦋0⦌)))
    (hex : ∀ {n : ℕ} (y : Y _⦋n⦌) (x : Fin (n + 1) → X _⦋0⦌),
      (∀ i, p.app _ (x i) = Y.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op y) →
        ∃ s : X _⦋n⦌, p.app _ s = y ∧ ∀ i, X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op s = x i)
    (huniq : ∀ {n : ℕ} (s t : X _⦋n⦌), p.app _ s = p.app _ t →
      (∀ i, X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op s =
        X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op t) → s = t) :
    trivialFibrations p := by
  refine (SSet.rlp_monomorphisms ▸ ?_ : (monomorphisms SSet.{u}).rlp p)
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {β τ} sq => ?_⟩
  match m, β, τ, sq with
  | 0, β, τ, _ =>
    obtain ⟨x, hx⟩ := hp (SSet.yonedaEquiv τ)
    exact ⟨⟨{ l := SSet.yonedaEquiv.symm x, fac_left := boundary.hom_ext₀
              fac_right := SSet.yonedaEquiv.injective (by
                rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hx]) }⟩⟩
  | n + 1, β, τ, sq =>
    obtain ⟨s, hs, hv⟩ := hex (SSet.yonedaEquiv τ)
      (fun i => β.app (op ⦋0⦌) (boundaryVertex n i)) fun i =>
        (congrArg (fun φ => φ.app (op ⦋0⦌) (boundaryVertex n i)) sq.w).trans
          (CoherentNerve.app_objEquiv_symm τ (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i))
    refine ⟨⟨⟨SSet.yonedaEquiv.symm s, boundary.hom_ext fun v => SSet.yonedaEquiv.injective ?_,
      SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hs])⟩⟩⟩
    rw [boundary.ι_ι_assoc]
    refine (SSet.yonedaEquiv_naturality _ _).symm.trans ?_
    rw [SSet.yonedaEquiv.apply_symm_apply]
    refine huniq _ _ ?_ fun i => ?_
    · rw [NatTrans.naturality_apply, hs, ← SSet.yonedaEquiv_comp, Category.assoc, sq.w,
        boundary.ι_ι_assoc]
      exact SSet.yonedaEquiv_naturality _ _
    · rw [← CategoryTheory.Functor.map_comp_apply, ← CoherentNerve.app_objEquiv_symm]
      exact (hv ((SimplexCategory.δ v).toOrderHom i)).trans
        (congrArg (β.app (op ⦋0⦌)) (Subtype.ext rfl))

/-- The coCartesian sections of a trivial fibration form a trivial fibration over the parameters. -/
theorem trivialFibrations_coCartesianSectionsProj {X B K T : SSet.{u}} {q : X ⟶ B}
    (hq : trivialFibrations q) (g : K ⊗ T ⟶ B) :
    trivialFibrations (coCartesianSectionsProj q g) := by
  intro A C i hi
  refine ⟨fun {σ τ} sq => ?_⟩
  have := trivialFibrations_ihom_map hq K i hi
  have sq' : CommSq (σ ≫ (coCartesianSections q g).ι ≫ fst _ _) i ((ihom K).map q)
      (τ ≫ MonoidalClosed.curry g) := ⟨by
    rw [Category.assoc, Category.assoc, coCartesianSectionsFamily_comp]
    exact (Category.assoc _ _ _).symm.trans ((sq.w =≫ _).trans (Category.assoc _ _ _))⟩
  have hr : Subcomplex.range (lift sq'.lift τ) ≤ coCartesianSections q g := by
    rintro d _ ⟨c, rfl⟩
    refine ⟨ConcreteCategory.congr_hom (NatTrans.congr_app sq'.fac_right d) c, fun v e => ?_⟩
    intro n σ₀ ρ h₀ _
    have := hq _ (monomorphisms.infer_property Λ[n + 2, 0].ι)
    have sq₀ : CommSq σ₀ Λ[n + 2, 0].ι q ρ := ⟨h₀⟩
    exact ⟨sq₀.lift, sq₀.fac_left, sq₀.fac_right⟩
  refine ⟨⟨⟨Subcomplex.lift _ hr, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (coCartesianSections q g).ι, Category.assoc, Subcomplex.lift_ι]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, sq'.fac_left, Category.assoc]
    · rw [Category.assoc, lift_snd, ← sq.w, Category.assoc]
  · rw [Subcomplex.lift_ι_assoc, lift_snd]

/-- The fibres of a trivial fibration are equivalent to the point. -/
theorem isEquivalence_from_fibre {X B Z : SSet.{u}} {q : X ⟶ B} (hq : trivialFibrations q)
    (hZ : Limits.IsTerminal Z) [Quasicategory Z] (b : B _⦋0⦌) :
    IsEquivalence (hZ.from (fibre q b : SSet.{u})) := by
  have h : trivialFibrations (hZ.from (fibre q b : SSet.{u})) := by
    intro A C i hi
    refine ⟨fun {σ τ} _ => ?_⟩
    have := hq i hi
    have sq : CommSq (σ ≫ (fibre q b).ι) i q (SSet.const b) := ⟨by
      rw [Category.assoc, fibre_ι_comp, SSet.comp_const, SSet.comp_const]⟩
    exact ⟨⟨⟨Subcomplex.lift sq.lift (range_le_fibre _ _ _ sq.fac_right), by
      rw [← cancel_mono (fibre q b).ι, Category.assoc, Subcomplex.lift_ι, sq.fac_left],
      hZ.hom_ext _ _⟩⟩⟩
  have := quasicategory_of_trivialFibrations h
  exact isEquivalence_of_trivialFibration _ fun n => h _ (monomorphisms.infer_property _)

end InfinityCat

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- If all simplices of the mapping objects are constant, a coherent diagram on a linear order is a
functor on it. -/
theorem exists_ofOrderFunctor_eq {J : Type v} [LinearOrder J]
    (hC : ∀ (X Y : C) (d : SimplexCategoryᵒᵖ) (s : (sHom X Y).obj d),
      ∃ f : X ⟶ Y, constSimplex f d = s)
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening J) C) :
    ∃ x : J ⥤ C, ofOrderFunctor x = S := by
  have hG : IsConstantOnEdges (𝟭 C) := fun X Y e => by
    obtain ⟨f, rfl⟩ := hC X Y _ e
    unfold SimplicialObject.δ
    rw [map_constSimplex, map_constSimplex]
  refine ⟨orderFunctor hG S, enrichedFunctor_ext_of_sigma fun i j e σ => ?_⟩
  refine congrArg (fun p => (⟨S.obj i, S.obj j, p⟩ : Σ X Y : C, (sHom X Y).obj e)) ?_
  have hij : i.as ≤ j.as := SimplicialThickening.Path.le (σ.obj 0)
  obtain ⟨f, hf⟩ := hC _ _ e ((S.map i j).app e σ)
  have h₁ : (underlying S).map (edgePath i.as j.as hij) = (underlying S).map (σ.obj 0) :=
    map_underlying_eq_of_hom hG S (p := edgePath i.as j.as hij) (q := σ.obj 0) ⟨⟨⟨by
      rintro t (rfl | rfl)
      · exact (σ.obj 0).left
      · exact (σ.obj 0).right⟩⟩⟩
  have h₂ : homEquiv' i j (σ.obj 0) =
      (i ⟶[SSet] j).map (SimplexCategory.const ⦋0⦌ e.unop 0).op σ := ComposableArrows.ext₀ rfl
  have h₃ : (underlying S).map (σ.obj 0) = f := by
    rw [underlying_map, h₂, NatTrans.naturality_apply, ← hf, map_constSimplex, constSimplex_zero,
      Equiv.symm_apply_apply]
  exact (congrArg (fun g => constSimplex g e) (h₁.trans h₃)).trans hf

end CoherentNerve

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Subsingleton k]

/-- A dg algebra over the zero ring is zero. -/
theorem subsingleton_dgAlgebra (A : DGAlgCat.{u} k) : Subsingleton A.carrier :=
  Module.subsingleton k A.carrier

/-- A dg module over the zero ring is zero. -/
theorem subsingleton_dgModule {A : DGAlgCat.{u} k} (M : DGModule A) : Subsingleton M.carrier :=
  have := subsingleton_dgAlgebra A
  Module.subsingleton A.carrier M.carrier

/-- Over the zero ring two maps of dg algebras agree. -/
theorem subsingleton_algebraHom (A B : CommDGAlgCat.{u} k) : Subsingleton (A ⟶ B) :=
  have := subsingleton_dgAlgebra B.obj
  ⟨fun _ _ => ObjectProperty.hom_ext _
    (DGAlgCat.Hom.ext (AlgHom.ext fun _ => Subsingleton.elim _ _))⟩

/-- Over the zero ring there is a map between any two dg algebras. -/
theorem nonempty_algebraHom (A B : CommDGAlgCat.{u} k) : Nonempty (A ⟶ B) :=
  have := subsingleton_dgAlgebra B.obj
  ⟨ObjectProperty.homMk
    { toAlgHom :=
        { toFun := fun _ => 0
          map_one' := Subsingleton.elim _ _
          map_mul' := fun _ _ => Subsingleton.elim _ _
          map_zero' := rfl
          map_add' := fun _ _ => Subsingleton.elim _ _
          commutes' := fun _ => Subsingleton.elim _ _ }
      map_mem := fun _ => zero_mem _
      map_d := fun _ => Subsingleton.elim _ _ }⟩

/-- Over the zero ring a map of tuples is determined by its map of positions. -/
theorem ModuleTuple.hom_ext_of_subsingleton {X Y : ModuleTuple.{u} k} {f g : X ⟶ Y}
    (h : f.indexHom = g.indexHom) : f = g :=
  Hom.ext ((subsingleton_algebraHom _ _).elim _ _) h fun j _ =>
    (subsingleton_dgModule (Y.obj j)).elim _ _

/-- Over the zero ring every map of positions comes from a map of tuples. -/
theorem ModuleTuple.exists_indexHom_eq {X Y : ModuleTuple.{u} k} (α : X.index ⟶ Y.index) :
    ∃ f : X ⟶ Y, f.indexHom = α := by
  obtain ⟨φ⟩ := nonempty_algebraHom X.alg Y.alg
  have h (j) : Subsingleton (Y.obj j).carrier := subsingleton_dgModule (Y.obj j)
  exact ⟨{ algHom := φ
           indexHom := α
           maps := fun j =>
            { toFun := fun _ => 0
              mem' := fun _ => zero_mem _
              congr' := fun _ => rfl
              map_add' := fun _ _ _ _ _ _ _ => Subsingleton.elim _ _
              map_smul' := fun _ _ _ _ _ => Subsingleton.elim _ _
              d_apply' := fun _ => Subsingleton.elim _ _ } }, rfl⟩

/-- Simplices of algebras over the zero ring are determined by their algebras. -/
theorem dgAlgebra_ext_of_subsingleton {n : ℕ} {a b : (DGAlgebra k) _⦋n⦌}
    (h : ∀ i, EnrichedFunctor.obj a i = EnrichedFunctor.obj b i) : a = b := by
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun i j d s => ?_
  have key : ∀ {R S R' S' : (semifreeAlgebras k).Obj} (x : (sHom R S).obj d)
      (y : (sHom R' S').obj d), R = R' → S = S' →
        (⟨R, S, x⟩ : Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d) = ⟨R', S', y⟩ := by
    rintro R S _ _ x y rfl rfl
    rw [show x = y from Subtype.ext (Functor.HomObj.ext (funext₂ fun _ _ =>
      (subsingleton_algebraHom _ _).elim _ _))]
  exact key _ _ (h i) (h j)

/-- Over the zero ring every map of positions comes from a map of semifree tuples. -/
theorem exists_app_indexHom_eq (X Y : (moduleTuples k).Obj)
    (α : SemifreeTuple.index X ⟶ SemifreeTuple.index Y) :
    ∃ f : X ⟶ Y, ∀ n, (f.1.app n).indexHom = α := by
  choose f hf using fun n : SimplexCategoryᵒᵖ =>
    ModuleTuple.exists_indexHom_eq (X := (SemifreeTuple.forms X).obj n)
      (Y := (SemifreeTuple.forms Y).obj n) α
  refine ⟨⟨{ app := f, naturality := fun m n φ => ModuleTuple.hom_ext_of_subsingleton ?_ },
    fun n θ => (subsingleton_algebraHom _ _).elim _ _⟩, hf⟩
  exact (Category.id_comp _).trans ((hf n).trans ((hf m).symm.trans (Category.comp_id _).symm))

/-- Over the zero ring the spaces of maps of tuples are discrete. -/
theorem exists_constSimplex_eq (X Y : (moduleTuples k).Obj) (d : SimplexCategoryᵒᵖ)
    (s : (sHom X Y).obj d) : ∃ f : X ⟶ Y, CoherentNerve.constSimplex f d = s := by
  obtain ⟨F, hF⟩ := s
  obtain ⟨f, hf⟩ := exists_app_indexHom_eq X Y (F.app d (𝟙 d)).indexHom
  refine ⟨f, Subtype.ext (Functor.HomObj.ext (funext₂ fun n θ =>
    ModuleTuple.hom_ext_of_subsingleton ((hf n).trans ?_)))⟩
  have h := indexHom_restrict k F (𝟙 d) θ
  rw [Category.id_comp] at h
  exact h.symm

instance full_moduleTuplesToFinPtd : (moduleTuplesToFinPtd k).Full where
  map_surjective {X Y} α := by
    obtain ⟨f, hf⟩ := exists_app_indexHom_eq X Y α
    exact ⟨f, hf _⟩

instance faithful_moduleTuplesToFinPtd : (moduleTuplesToFinPtd k).Faithful where
  map_injective {X Y f g} h := by
    have (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ) :
        (f.1.app n).indexHom = (f.1.app (op ⦋0⦌)).indexHom :=
      (Category.id_comp _).symm.trans ((congrArg ModuleTuple.Hom.indexHom
        (f.1.naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op)).trans (Category.comp_id _))
    exact Subtype.ext (NatTrans.ext (funext fun n =>
      ModuleTuple.hom_ext_of_subsingleton ((this f n).trans (h.trans (this g n).symm))))

/-- Over the zero ring the family of modules is a trivial fibration: a tuple of modules is an
algebra with a finite set of positions. -/
theorem trivialFibrations_moduleFamilyProj : trivialFibrations (moduleFamilyProj k) := by
  have hp {n : ℕ} (S : (moduleFamily k) _⦋n⦌) : (moduleFamilyProj k).app (op ⦋n⦌) S =
      ((moduleFamilyToAlgebra k).app (op ⦋n⦌) S, (moduleFamilyToNFin k).app (op ⦋n⦌) S) := rfl
  have halg {n : ℕ}
      {S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1))))
        (moduleTuples k).Obj}
      {R : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1))))
        (semifreeAlgebras k).Obj}
      (h : ∀ i, SemifreeTuple.alg (S.obj ⟨ULift.up i⟩) = R.obj ⟨ULift.up i⟩) :
      (moduleFamilyToAlgebra k).app (op ⦋n⦌) S = R :=
    dgAlgebra_ext_of_subsingleton fun i => h i.as.down
  have hfin (n : ℕ) (F : ComposableArrows (moduleTuples k).Obj n) :
      (moduleFamilyToNFin k).app (op ⦋n⦌) ((CoherentNerve.ofNerve _).app (op ⦋n⦌) F) =
        F ⋙ moduleTuplesToFinPtd k :=
    CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k) n F
  refine trivialFibrations_of_vertices ?_ ?_ ?_
  · rintro ⟨R, m⟩
    let R' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
      (semifreeAlgebras k).Obj := R
    let m' : ComposableArrows FinPtd.{u + 1} 0 := m
    let X : (moduleTuples k).Obj := show SemifreeTuple k from
      { alg := R'.obj ⟨ULift.up 0⟩
        index := FinPtd.of (m'.obj 0).card
        obj := fun _ => SemifreeModule.free _ (ι := PEmpty) PEmpty.elim }
    refine ⟨(CoherentNerve.ofNerve _).app (op ⦋0⦌) (nerveEquiv.symm X), (hp _).trans
      (congrArg₂ Prod.mk (halg fun i => ?_)
        ((hfin 0 _).trans (ComposableArrows.ext₀ (G := m') rfl)))⟩
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    rfl
  · rintro n ⟨a, m⟩ x hx
    let a' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1))))
      (semifreeAlgebras k).Obj := a
    let m' : ComposableArrows FinPtd.{u + 1} n := m
    let X (i : Fin (n + 1)) : (moduleTuples k).Obj := EnrichedFunctor.obj (x i) ⟨ULift.up 0⟩
    have hm (i) : (moduleTuplesToFinPtd k).obj (X i) = m'.obj i :=
      congrArg (fun F : ComposableArrows FinPtd.{u + 1} 0 => F.obj 0)
        (congrArg Prod.snd ((hp _).symm.trans (hx i)))
    have ha (i) : SemifreeTuple.alg (X i) = a'.obj ⟨ULift.up i⟩ :=
      congrArg (fun F : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
        (semifreeAlgebras k).Obj => F.obj ⟨ULift.up 0⟩)
        (congrArg Prod.fst ((hp _).symm.trans (hx i)))
    let F : ComposableArrows (moduleTuples k).Obj n :=
      { obj := X
        map := fun {i j} f => (moduleTuplesToFinPtd k).preimage
          (eqToHom (hm i) ≫ m'.map f ≫ eqToHom (hm j).symm)
        map_id := fun i => (moduleTuplesToFinPtd k).map_injective (by simp)
        map_comp := fun f g => (moduleTuplesToFinPtd k).map_injective (by simp) }
    refine ⟨(CoherentNerve.ofNerve _).app (op ⦋n⦌) F, (hp _).trans
      (congrArg₂ Prod.mk (halg ha) ((hfin n F).trans ?_)), fun i => ?_⟩
    · exact CategoryTheory.Functor.ext (G := m') hm fun i j f => by simp [F]
    · refine (NatTrans.naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj)
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op F).symm.trans
          (Eq.trans ?_ (CoherentNerve.eq_ofNerve_zero (x i)).symm)
      exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl)
  · intro n s t h hv
    obtain ⟨x, rfl⟩ := CoherentNerve.exists_ofOrderFunctor_eq exists_constSimplex_eq s
    obtain ⟨y, rfl⟩ := CoherentNerve.exists_ofOrderFunctor_eq exists_constSimplex_eq t
    have hxy : x ⋙ moduleTuplesToFinPtd k = y ⋙ moduleTuplesToFinPtd k := by
      rw [← CoherentNerve.orderFunctor_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k),
        ← CoherentNerve.orderFunctor_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k)]
      exact congrArg (CoherentNerve.down.{u} n ⋙ ·) (congrArg Prod.snd h)
    have hobj (i) : x.obj i = y.obj i :=
      congrArg (fun S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
        (moduleTuples k).Obj => S.obj ⟨ULift.up 0⟩) (hv i.down)
    refine congrArg CoherentNerve.ofOrderFunctor (CategoryTheory.Functor.ext hobj fun i j f =>
      (moduleTuplesToFinPtd k).map_injective ?_)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
    exact CategoryTheory.Functor.congr_hom hxy f

namespace Prestack

variable [Algebra ℚ k] (Y : Prestack k)

/-- Over the zero ring the quasi-coherent sheaves on a prestack are the trivial symmetric monoidal
infinity-category. -/
theorem trivialFibrations_qcohProj : trivialFibrations (qcohProj Y) :=
  trivialFibrations_coCartesianSectionsProj trivialFibrations_moduleFamilyProj _

/-- **A prestack over the zero ring has one quasi-coherent sheaf.** -/
theorem isEquivalence_from_qcoh :
    IsEquivalence (ZeroCategory.isTerminalPoint.from (QCoh Y : SSet.{u + 1})) :=
  isEquivalence_from_fibre (trivialFibrations_qcohProj Y) _ _

end Prestack

end DerivedGeometry
