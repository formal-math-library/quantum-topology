import Canon.Bridge.Proofs.InfinityCat.ToNerveEquivalence
import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveTruncated
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.DerivedCategory.HomotopyCategory
import Canon.Lemmas.InfinityCat.DerivedCategory.Quasicategory
import Canon.Lemmas.InfinityCat.DerivedCategory.Reindex
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.BoundaryFilling
import Mathlib.Algebra.Homology.SingleHomology

/-!
# The heart of the derived infinity-category

Between fibrant complexes with homology in degree `0` alone the complexes of maps are exact in
positive degrees and their classes of degree `0` are the morphisms of homology in degree `0`, so
homology in degree `0` is an equivalence of the full subcategory they span with the nerve of the
abelian category.

## Main results

* `InfinityCat.isEquivalence_heart_derivedHomologyZero`
-/

universe w v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet EnrichedDGCategory

noncomputable section

namespace InfinityCat

namespace DerivedHeart

variable (A : Type u) [Category.{v} A] [Abelian A]

/-- The full subcategory on the complexes with homology in degree `0` alone. -/
abbrev heart : SSet.{max u v} :=
  (fullSubcomplex (derivedInfinityCategory A) (derivedGE A 0 ∩ derivedLE A 0) : SSet.{max u v})

/-- The nerve of a category, read in a small equivalent category. -/
def toSmall : nerve A ⟶ nerve (AsSmall.{max u v} A) where
  app _ := ↾fun F => F ⋙ AsSmall.up

/-- Reading the nerve in a small equivalent category is an isomorphism. -/
instance isIso_toSmall : IsIso (toSmall A) :=
  ⟨⟨{ app := fun _ => ↾fun F => F ⋙ AsSmall.down }, rfl, rfl⟩⟩

/-- Homology in degree `0` on the heart, valued in a small category. -/
abbrev heartFunctor : heart A ⟶ nerve (AsSmall.{max u v} A) :=
  ((fullSubcomplex (derivedInfinityCategory A) (derivedGE A 0 ∩ derivedLE A 0)).ι ≫
    derivedHomologyZero A) ≫ toSmall A

variable {A}

/-- The complex of an object of the heart. -/
abbrev complex (x : (heart A) _⦋0⦌) : CochainComplex A ℤ :=
  reindexUp A (derivedUnderlying A x.1)

instance (x : (heart A) _⦋0⦌) : (complex x).IsLE 0 :=
  (mem_derivedGE_iff x.1 0 0 neg_zero).1 ((vertex_mem_fullSubcomplex_iff x.1).1 x.2).1

instance (x : (heart A) _⦋0⦌) : (complex x).IsGE 0 :=
  (mem_derivedLE_iff x.1 0 0 neg_zero).1 ((vertex_mem_fullSubcomplex_iff x.1).1 x.2).2

instance (x : (heart A) _⦋0⦌) : (complex x).IsKInjective :=
  isKInjective_derivedUnderlying x.1

/-- A vertex of a simplex is read off from its vertices. -/
theorem map_const_eq {m : ℕ} (s : (derivedInfinityCategory A) _⦋m⦌) (i : Fin (m + 1))
    (y : (derivedInfinityCategory A) _⦋0⦌)
    (h : DGNerve.Simplex.obj s.1 i = derivedUnderlying A y) :
    (derivedInfinityCategory A).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op s = y :=
  DerivedHo.vertex_ext h

/-- A chain map between objects of the heart is an edge of it. -/
theorem exists_edge {x y : (heart A) _⦋0⦌} (φ : complex x ⟶ complex y) :
    ∃ e : Edge x y, e.edge.1.1 = DGNerve.chainEdge φ := by
  let s : (derivedInfinityCategory A) _⦋1⦌ := ⟨DGNerve.chainEdge φ, fun w => by
    show IsFibrantComplex A ((DGNerve.chainEdge φ).obj (w.toOrderHom 0))
    match w.toOrderHom 0 with
    | 0 => exact (vertex_mem_fullSubcomplex_iff x.1.1).1 x.1.2
    | 1 => exact (vertex_mem_fullSubcomplex_iff y.1.1).1 y.1.2⟩
  have h₀ : (derivedInfinityCategory A).δ 1 s = x.1 := DerivedHo.vertex_ext rfl
  have h₁ : (derivedInfinityCategory A).δ 0 s = y.1 := DerivedHo.vertex_ext rfl
  refine ⟨Edge.mk ⟨s, fun w => ?_⟩ (Subtype.ext h₀) (Subtype.ext h₁), rfl⟩
  obtain ⟨i, rfl⟩ : ∃ i, w = SimplexCategory.const ⦋0⦌ ⦋1⦌ i :=
    ⟨_, SimplexCategory.eq_const_of_zero w⟩
  match i with
  | 0 => exact (map_const_eq s 0 x.1 rfl).symm ▸ (vertex_mem_fullSubcomplex_iff x.1).1 x.2
  | 1 => exact (map_const_eq s 1 y.1 rfl).symm ▸ (vertex_mem_fullSubcomplex_iff y.1).1 y.2

/-- An edge of the heart is the edge of a chain map. -/
theorem exists_eq_chainEdge {x y : (heart A) _⦋0⦌} (e : Edge x y) :
    ∃ φ : complex x ⟶ complex y, e.edge.1.1 = DGNerve.chainEdge φ :=
  DGNerve.exists_eq_chainEdge (a := derivedUnderlying A x.1) (b := derivedUnderlying A y.1)
    e.edge.1.1
    (congrArg (fun z : (heart A) _⦋0⦌ => derivedUnderlying A z.1) e.src_eq)
    (congrArg (fun z : (heart A) _⦋0⦌ => derivedUnderlying A z.1) e.tgt_eq)

/-- The image of an edge is the map of homology of its chain map. -/
theorem heartFunctor_app {a b : ChainComplex A ℤ} (s : (heart A) _⦋1⦌)
    (φ : reindexUp A a ⟶ reindexUp A b) (h : s.1.1 = DGNerve.chainEdge φ) :
    (heartFunctor A).app (op ⦋1⦌) s = ComposableArrows.mk₁
      ((AsSmall.up : A ⥤ AsSmall.{max u v} A).map (HomologicalComplex.homologyMap φ 0)) := by
  show ((dgNerveToHomotopyCategory ℤ (ChainComplex A ℤ)).app (op ⦋1⦌) s.1.1 ⋙
    homotopyHomologyZero A) ⋙ AsSmall.up = _
  rw [h]
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact congrArg (fun f => AsSmall.up.map (HomologicalComplex.homologyMap f 0))
    (CochainComplex.HomComplex.Cocycle.homOf_ofHom_eq_self φ)

end DerivedHeart

open DerivedHeart in
/-- Homology in degree `0` identifies the full subcategory on the complexes with homology in
degree `0` alone with the nerve of the abelian category. -/
theorem isEquivalence_heart_derivedHomologyZero (A : Type u) [Category.{v} A] [Abelian A]
    [IsGrothendieckAbelian.{w} A] :
    IsEquivalence ((fullSubcomplex (derivedInfinityCategory A)
      (derivedGE A 0 ∩ derivedLE A 0)).ι ≫ derivedHomologyZero A) := by
  refine IsEquivalence.of_comp_right (isEquivalence_of_isIso (toSmall A)) ?_
  refine isEquivalence_toNerve (fun n β => ?_) (fun {x y} e e' h => ?_) (fun x y g => ?_)
    (fun d => ?_)
  · let ιh := (fullSubcomplex (derivedInfinityCategory A) (derivedGE A 0 ∩ derivedLE A 0)).ι
    let ιd := (fullSubcomplex (dgNerve ℤ (ChainComplex A ℤ))
      {x | IsFibrantComplex A (x.obj 0)}).ι
    obtain ⟨τ, hτ⟩ := exists_boundary_filler_dgNerve ℤ n (β ≫ ιh ≫ ιd) fun a b e he => by
      obtain ⟨y, hy⟩ := CochainComplex.IsKInjective.exists_δ_eq_of_isLE_of_isGE
        (K := complex (β.app _ (boundaryVertex (n + 2) a)))
        (L := complex (β.app _ (boundaryVertex (n + 2) b))) 0 0
        (n := -((n + 1 : ℕ) : ℤ)) (by omega)
        (CochainComplex.HomComplex.Cocycle.mk e (-(n : ℤ)) (by omega) he)
        (-((n + 1 + 1 : ℕ) : ℤ)) (by omega)
      exact ⟨y, hy⟩
    have hv : ∀ w : (Δ[n + 3] : SSet.{max u v}) _⦋0⦌, w ∈ (∂Δ[n + 3]).obj (op ⦋0⦌) := fun w => by
      simp [boundary_obj_eq_univ]
    let τ₁ : Δ[n + 3] ⟶ derivedInfinityCategory A :=
      Subcomplex.lift τ (range_le_fullSubcomplex _ fun w => by
        have h : τ.app (op ⦋0⦌) w = (β.app _ ⟨w, hv w⟩).1.1 :=
          ConcreteCategory.congr_hom (congr_app hτ (op ⦋0⦌)) ⟨w, hv w⟩
        rw [h]
        exact (vertex_mem_fullSubcomplex_iff _).1 (β.app _ ⟨w, hv w⟩).1.2)
    have hτ₁ : ∂Δ[n + 3].ι ≫ τ₁ = β ≫ ιh := by
      refine (cancel_mono ιd).1 ?_
      exact hτ
    refine ⟨Subcomplex.lift τ₁ (range_le_fullSubcomplex _ fun w => ?_), ?_⟩
    · rw [show τ₁.app (op ⦋0⦌) w = (β.app _ ⟨w, hv w⟩).1 from
        ConcreteCategory.congr_hom (congr_app hτ₁ (op ⦋0⦌)) ⟨w, hv w⟩]
      exact (vertex_mem_fullSubcomplex_iff _).1 (β.app _ ⟨w, hv w⟩).2
    · rw [← cancel_mono ιh, Category.assoc, Subcomplex.lift_ι]
      exact hτ₁
  · obtain ⟨φ, hφ⟩ := exists_eq_chainEdge e
    obtain ⟨φ', hφ'⟩ := exists_eq_chainEdge e'
    have h' : HomologicalComplex.homologyMap φ 0 = HomologicalComplex.homologyMap φ' 0 := by
      have := (((nerve.mk₁_homEquiv_apply (e.map (heartFunctor A))).trans
        (ComposableArrows.mk₁_hom _)).symm.trans (congrArg ComposableArrows.mk₁ h)).trans
        ((nerve.mk₁_homEquiv_apply (e'.map (heartFunctor A))).trans (ComposableArrows.mk₁_hom _))
      rw [Edge.map_edge, Edge.map_edge, heartFunctor_app _ _ hφ,
        heartFunctor_app _ _ hφ'] at this
      have h'' : Arrow.mk ((AsSmall.up : A ⥤ AsSmall.{max u v} A).map
          (HomologicalComplex.homologyMap φ 0)) =
            Arrow.mk (AsSmall.up.map (HomologicalComplex.homologyMap φ' 0)) :=
        congrArg (fun F : ComposableArrows _ 1 => Arrow.mk F.hom) this
      exact congrArg ULift.down (Arrow.mk_injective _ _ h'')
    obtain ⟨H⟩ := CochainComplex.IsKInjective.nonempty_homotopy_of_homologyMap_eq φ φ' h'
    obtain ⟨t, ht₂, ht₀, ht₁, hobj⟩ := DGNerve.exists_triangle_of_homotopy H
    have hfib : ∀ i : Fin 3, IsFibrantComplex A (t.obj i) := fun i => by
      rw [hobj]
      match i with
      | 0 => exact (vertex_mem_fullSubcomplex_iff x.1.1).1 x.1.2
      | 1 => exact (vertex_mem_fullSubcomplex_iff y.1.1).1 y.1.2
      | 2 => exact (vertex_mem_fullSubcomplex_iff y.1.1).1 y.1.2
    let t' : (derivedInfinityCategory A) _⦋2⦌ := ⟨t, fun w => hfib (w.toOrderHom 0)⟩
    have hmem : ∀ w : ⦋0⦌ ⟶ ⦋2⦌, (derivedInfinityCategory A).map w.op t' ∈
        derivedGE A 0 ∩ derivedLE A 0 := fun w => by
      obtain ⟨i, rfl⟩ : ∃ i, w = SimplexCategory.const ⦋0⦌ ⦋2⦌ i :=
        ⟨_, SimplexCategory.eq_const_of_zero w⟩
      match i with
      | 0 =>
        rw [map_const_eq t' 0 x.1 (congrFun hobj 0)]
        exact (vertex_mem_fullSubcomplex_iff x.1).1 x.2
      | 1 =>
        rw [map_const_eq t' 1 y.1 (congrFun hobj 1)]
        exact (vertex_mem_fullSubcomplex_iff y.1).1 y.2
      | 2 =>
        rw [map_const_eq t' 2 y.1 (congrFun hobj 2)]
        exact (vertex_mem_fullSubcomplex_iff y.1).1 y.2
    let c : Edge.CompStruct e (Edge.id y) e' := Edge.CompStruct.mk ⟨t', hmem⟩
      (Subtype.ext (Subtype.ext (ht₂.trans hφ.symm)))
      (Subtype.ext (Subtype.ext (ht₀.trans (DGNerve.σ_zero_eq_chainEdge y.1.1).symm)))
      (Subtype.ext (Subtype.ext (ht₁.trans hφ'.symm)))
    have hc := Truncated.HomotopyCategory.homMk_comp_homMk c.toTruncated
    rw [Edge.toTruncated_id] at hc
    erw [Truncated.HomotopyCategory.homMk_id, Category.comp_id] at hc
    exact hc
  · obtain ⟨φ, hφ⟩ := CochainComplex.IsKInjective.exists_map_eq_of_isLE_of_isGE
      (K := complex x) (L := complex y) g.down
    obtain ⟨e, he⟩ := exists_edge φ
    refine ⟨e, nerve.homEquiv.symm.injective ?_⟩
    rw [Equiv.symm_apply_apply]
    refine Edge.ext ?_
    rw [Edge.map_edge, heartFunctor_app _ _ he, hφ]
    rfl
  · obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{w} A
    let E := ChainComplex.cochainComplexEquivalence A
    let S := (HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj (ULift.down d)
    let M := R.obj (E.inverse.obj S)
    have : QuasiIso (η.app (E.inverse.obj S)) := (hη _).2
    have : QuasiIso (E.functor.map (η.app (E.inverse.obj S))) :=
      (quasiIso_cochainComplexEquivalence_functor_map_iff _).2 inferInstance
    let i : ∀ j, (reindexUp A M.obj).homology j ≅ S.homology j := fun j =>
      (isoOfQuasiIsoAt (E.functor.map (η.app (E.inverse.obj S))) j).symm ≪≫
        (HomologicalComplex.homologyFunctor A _ j).mapIso (E.counitIso.app S)
    let x : (derivedInfinityCategory A) _⦋0⦌ :=
      ⟨(nerveToDGNerve ℤ (ChainComplex A ℤ)).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (ZeroCycles.mk M.obj)), fun w => M.property⟩
    have hx : ∀ j, j ≠ 0 → (reindexUp A (derivedUnderlying A x)).ExactAt j := fun j hj => by
      rw [HomologicalComplex.exactAt_iff_isZero_homology]
      exact (HomologicalComplex.isZero_single_obj_homology _ _ _ _ hj).of_iso (i j)
    have hx' : x ∈ derivedGE A 0 ∩ derivedLE A 0 :=
      ⟨(mem_derivedGE_iff x 0 0 neg_zero).2 ((CochainComplex.isLE_iff _ _).2 fun j hj =>
        hx j hj.ne'), (mem_derivedLE_iff x 0 0 neg_zero).2 ((CochainComplex.isGE_iff _ _).2
        fun j hj => hx j hj.ne)⟩
    exact ⟨⟨x, (vertex_mem_fullSubcomplex_iff x).2 hx'⟩, ⟨AsSmall.up.mapIso
      (i 0 ≪≫ HomologicalComplex.singleObjHomologySelfIso _ 0 (ULift.down d))⟩⟩

end InfinityCat

end
