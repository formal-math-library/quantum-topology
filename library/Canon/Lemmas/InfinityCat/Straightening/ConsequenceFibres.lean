import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique
import Canon.Lemmas.InfinityCat.Straightening.MappingSpace

/-!
# Equivalent coCartesian fibrations have equivalent fibres

An invertible edge of the ∞-category of coCartesian fibrations over `S` is a map over `S` that
has an inverse up to homotopies over `S` with coCartesian components.  Such homotopies restrict to
the fibres, where their components are invertible, so the maps of fibres are equivalences.

## Main results

* `InfinityCat.Straightening.areNaturallyEquivalent_fibreMap`: homotopic maps over the base have
  naturally equivalent maps of fibres.
* `InfinityCat.Straightening.exists_fibrewise_equivalence`: the map of an invertible edge of
  coCartesian fibrations preserves coCartesian edges and is an equivalence on each fibre.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory SimplicialCategory
open Opposite InfinityFoundations

namespace InfinityCat.Straightening

section Nerve

variable {C : Type*} [Category.{u} C] [SimplicialCategory C]

/-- The arrow that an edge of a coherent nerve is. -/
noncomputable def arrowOfEdge (s : (SimplicialNerve C) _⦋1⦌) : Arrow C :=
  Arrow.mk ((CoherentNerve.underlying s).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))))

/-- An edge of a coherent nerve is a map between the objects that its ends are. -/
theorem exists_arrowOfEdge_eq (s : (SimplicialNerve C) _⦋1⦌)
    {x y : (SimplicialNerve C) _⦋0⦌} (hx : (SimplicialNerve C).δ 1 s = x)
    (hy : (SimplicialNerve C).δ 0 s = y) :
    ∃ f : EnrichedFunctor.obj x ⟨⟨0⟩⟩ ⟶ EnrichedFunctor.obj y ⟨⟨0⟩⟩,
      arrowOfEdge s = Arrow.mk f := by
  subst hx hy
  exact ⟨_, rfl⟩

/-- A degenerate edge is an identity. -/
theorem arrowOfEdge_σ (x : (SimplicialNerve C) _⦋0⦌) :
    arrowOfEdge ((SimplicialNerve C).σ 0 x) =
      Arrow.mk (𝟙 (EnrichedFunctor.obj x ⟨⟨0⟩⟩ : C)) := by
  have hp : ∀ p : (SimplicialThickening.mk (⟨0⟩ : ULift.{u} (Fin 1))) ⟶
      SimplicialThickening.mk ⟨0⟩, p = 𝟙 _ := fun p ↦ by
    ext t
    have : t = ⟨0⟩ := ULift.ext _ _ (Fin.fin_one_eq_zero _)
    subst this
    exact iff_of_true (SimplicialThickening.Path.left p) (SimplicialThickening.Path.left _)
  refine (congrArg (Arrow.mk (T := C)) ((CoherentNerve.underlying_comp_map _ x _).trans
    ((congrArg (CoherentNerve.underlying x).map (hp _)).trans
      ((CoherentNerve.underlying x).map_id _)))).trans ?_
  rfl

/-- A triangle of a coherent nerve is a homotopy from its long side to the composite of the
short ones. -/
theorem exists_edge_of_arrowOfEdge_eq (T : (SimplicialNerve C) _⦋2⦌) {X Y Z : C} {f : X ⟶ Y}
    {g : Y ⟶ Z} {k : X ⟶ Z} (h₂ : arrowOfEdge ((SimplicialNerve C).δ 2 T) = Arrow.mk f)
    (h₀ : arrowOfEdge ((SimplicialNerve C).δ 0 T) = Arrow.mk g)
    (h₁ : arrowOfEdge ((SimplicialNerve C).δ 1 T) = Arrow.mk k) :
    ∃ e : (sHom X Z) _⦋1⦌, (sHom X Z).δ 1 e = homEquiv' X Z k ∧
      (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g) := by
  obtain ⟨e, he₁, he₀⟩ := CoherentNerve.exists_edge_of_two_simplex T
  have h₂' := (congrArg Arrow.mk (CoherentNerve.underlying_face_map T 2)).symm.trans h₂
  have h₀' := (congrArg Arrow.mk (CoherentNerve.underlying_face_map T 0)).symm.trans h₀
  have h₁' := (congrArg Arrow.mk (CoherentNerve.underlying_face_map T 1)).symm.trans h₁
  have key : ∀ {A B D : C} (a : A ⟶ B) (b : B ⟶ D) (c : A ⟶ D) (e : (sHom A D) _⦋1⦌),
      (homEquiv' A D).symm ((sHom A D).δ 1 e) = c →
      (homEquiv' A D).symm ((sHom A D).δ 0 e) = a ≫ b →
      Arrow.mk a = Arrow.mk f → Arrow.mk b = Arrow.mk g → Arrow.mk c = Arrow.mk k →
      ∃ e : (sHom X Z) _⦋1⦌, (sHom X Z).δ 1 e = homEquiv' X Z k ∧
        (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g) := by
    intro A B D a b c e h h' ha hb hc
    obtain rfl : A = X := congrArg Comma.left ha
    obtain rfl : B = Y := congrArg Comma.right ha
    obtain rfl : D = Z := congrArg Comma.right hb
    obtain rfl := Arrow.mk_injective _ _ ha
    obtain rfl := Arrow.mk_injective _ _ hb
    obtain rfl := Arrow.mk_injective _ _ hc
    exact ⟨e, (Equiv.symm_apply_eq _).1 h, (Equiv.symm_apply_eq _).1 h'⟩
  exact key _ _ _ e he₁ he₀ h₂' h₀' h₁'

end Nerve

variable {S : SSet.{u}}

section Fibres

variable {X Y : Over S}

/-- The map of fibres is the restriction of the map. -/
@[reassoc (attr := simp)]
theorem fibreMap_ι {A B : SSet.{u}} {p : A ⟶ S} {q : B ⟶ S} (F : A ⟶ B) (h : F ≫ q = p)
    (s : S _⦋0⦌) : fibreMap F h s ≫ (fibre q s).ι = (fibre p s).ι ≫ F :=
  Subcomplex.lift_ι _ _

/-- An invertible edge between maps over the base restricts to an invertible transformation of
the maps of fibres. -/
theorem areNaturallyEquivalent_fibreMap (hY : IsCoCartesianFibration Y.hom) {φ ψ : X ⟶ Y}
    (e : (SimplicialCategory.sHom X Y) _⦋1⦌) (he : IsInvertibleEdge (Edge.mk' e))
    (h₁ : (SimplicialCategory.sHom X Y).δ 1 e = homEquiv' X Y φ)
    (h₀ : (SimplicialCategory.sHom X Y).δ 0 e = homEquiv' X Y ψ) (s : S _⦋0⦌) :
    AreNaturallyEquivalent (fibreMap φ.left (Over.w φ) s) (fibreMap ψ.left (Over.w ψ) s) := by
  let h := (overSHomIsoMapOver X Y).hom.app (op ⦋1⦌) e
  have hh : IsInvertibleEdge (Edge.mk' h) :=
    isInvertibleEdge_of_edge_eq rfl (he.map (overSHomIsoMapOver X Y).hom)
  have hlift : ((fibre X.hom s).ι ▷ Δ[1] ≫ h.1) ≫ Y.hom = SSet.const s := by
    rw [Category.assoc, h.2, whiskerRight_fst_assoc, fibre_ι_comp, comp_const]
  refine ⟨Subcomplex.lift ((fibre X.hom s).ι ▷ Δ[1] ≫ h.1) (range_le_fibre Y.hom s _ hlift),
    ?_, ?_, fun k => isInvertibleEdge_fibre hY _ ?_⟩
  · refine (cancel_mono (fibre Y.hom s).ι).1 ?_
    rw [Category.assoc, Subcomplex.lift_ι, fibreMap_ι, ι₀_comp_assoc]
    refine congrArg (_ ≫ ·)
      (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_))
    exact ConcreteCategory.congr_hom
      (congrArg (fun w : (sHom X Y) _⦋0⦌ => w.1.app d (d.unop.const ⦋0⦌ 0).op) h₁) x
  · refine (cancel_mono (fibre Y.hom s).ι).1 ?_
    rw [Category.assoc, Subcomplex.lift_ι, fibreMap_ι, ι₁_comp_assoc]
    refine congrArg (_ ≫ ·)
      (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_))
    exact ConcreteCategory.congr_hom
      (congrArg (fun w : (sHom X Y) _⦋0⦌ => w.1.app d (d.unop.const ⦋0⦌ 0).op) h₀) x
  · refine (congrArg (IsCoCartesianEdge Y.hom) ?_).mp
      (isCoCartesianEdge_component_of_invertible hY h hh k.1)
    rfl

end Fibres

/-- An invertible edge of coCartesian fibrations has maps over the base in both directions that
preserve coCartesian edges and are inverse up to invertible edges of maps over the base. -/
theorem exists_homotopy_inverse {v w : (coCartesianFibrationCategory S) _⦋0⦌}
    (i : Edge v w) (hi : (coCartesianFibrationCategory S).IsInvertibleEdge i.edge) :
    ∃ (φ : coCartesianFibrationCategory.toOver v ⟶ coCartesianFibrationCategory.toOver w)
      (ψ : coCartesianFibrationCategory.toOver w ⟶ coCartesianFibrationCategory.toOver v),
      PreservesCoCartesianEdges φ ∧
      (∃ e : (sHom (coCartesianFibrationCategory.toOver v)
          (coCartesianFibrationCategory.toOver v)) _⦋1⦌, IsInvertibleEdge (Edge.mk' e) ∧
        (sHom _ _).δ 1 e = homEquiv' _ _ (𝟙 _) ∧ (sHom _ _).δ 0 e = homEquiv' _ _ (φ ≫ ψ)) ∧
      ∃ e : (sHom (coCartesianFibrationCategory.toOver w)
          (coCartesianFibrationCategory.toOver w)) _⦋1⦌, IsInvertibleEdge (Edge.mk' e) ∧
        (sHom _ _).δ 1 e = homEquiv' _ _ (𝟙 _) ∧ (sHom _ _).δ 0 e = homEquiv' _ _ (ψ ≫ φ) := by
  obtain ⟨I⟩ := hi
  obtain ⟨f, hf⟩ := exists_arrowOfEdge_eq (C := (coCartesianSubcategory S).Obj) i.edge i.src_eq
    i.tgt_eq
  obtain ⟨g, hg⟩ := exists_arrowOfEdge_eq (C := (coCartesianSubcategory S).Obj) I.inv.edge
    (I.inv.src_eq.trans i.tgt_eq) (I.inv.tgt_eq.trans i.src_eq)
  obtain ⟨e, he₁, he₀⟩ := exists_edge_of_arrowOfEdge_eq I.homInvId.simplex
    ((congrArg arrowOfEdge I.homInvId.d₂).trans hf) ((congrArg arrowOfEdge I.homInvId.d₀).trans hg)
    ((congrArg arrowOfEdge (I.homInvId.d₁.trans
      (congrArg ((coCartesianFibrationCategory S).σ 0) i.src_eq))).trans (arrowOfEdge_σ v))
  obtain ⟨e', he₁', he₀'⟩ := exists_edge_of_arrowOfEdge_eq I.invHomId.simplex
    ((congrArg arrowOfEdge I.invHomId.d₂).trans hg) ((congrArg arrowOfEdge I.invHomId.d₀).trans hf)
    ((congrArg arrowOfEdge (I.invHomId.d₁.trans
      (congrArg ((coCartesianFibrationCategory S).σ 0) i.tgt_eq))).trans (arrowOfEdge_σ w))
  exact ⟨f.1, g.1, (homEquiv'_mem_coCartesianMappingSpace_iff _).1 f.2,
    ⟨e.1, isInvertibleEdge_of_edge_eq
      (ConcreteCategory.congr_hom ((SimplicialCategory.sHom _ _).map_id _) _) (e.2.1 (𝟙 _)),
      congrArg Subtype.val he₁, congrArg Subtype.val he₀⟩,
    ⟨e'.1, isInvertibleEdge_of_edge_eq
      (ConcreteCategory.congr_hom ((SimplicialCategory.sHom _ _).map_id _) _) (e'.2.1 (𝟙 _)),
      congrArg Subtype.val he₁', congrArg Subtype.val he₀'⟩⟩

/-- **An invertible edge of coCartesian fibrations is a fibrewise equivalence.** -/
theorem exists_fibrewise_equivalence {v w : (coCartesianFibrationCategory S) _⦋0⦌}
    (i : Edge v w) (hi : (coCartesianFibrationCategory S).IsInvertibleEdge i.edge) :
    ∃ φ : coCartesianFibrationCategory.toOver v ⟶ coCartesianFibrationCategory.toOver w,
      PreservesCoCartesianEdges φ ∧ ∀ s : S _⦋0⦌, IsEquivalence (fibreMap φ.left (Over.w φ) s) := by
  obtain ⟨φ, ψ, hφ, ⟨e, he, he₁, he₀⟩, ⟨e', he', he₁', he₀'⟩⟩ := exists_homotopy_inverse i hi
  refine ⟨φ, hφ, fun s => ?_⟩
  have hv : IsCoCartesianFibration (coCartesianFibrationCategory.toOver v).hom :=
    (show (coCartesianSubcategory S).Obj from EnrichedFunctor.obj v ⟨⟨0⟩⟩).2
  have hw : IsCoCartesianFibration (coCartesianFibrationCategory.toOver w).hom :=
    (show (coCartesianSubcategory S).Obj from EnrichedFunctor.obj w ⟨⟨0⟩⟩).2
  have := hv.1
  have := hw.1
  have hid : ∀ {X : Over S}, fibreMap (𝟙 X : X ⟶ X).left (Over.w (𝟙 X)) s =
      𝟙 (fibre X.hom s : SSet.{u}) := fun {X} => by
    rw [← cancel_mono (fibre X.hom s).ι]
    simp
  have hcomp : ∀ {X Y Z : Over S} (φ : X ⟶ Y) (ψ : Y ⟶ Z),
      fibreMap (φ ≫ ψ).left (Over.w (φ ≫ ψ)) s =
        fibreMap φ.left (Over.w φ) s ≫ fibreMap ψ.left (Over.w ψ) s := fun φ ψ => by
    rw [← cancel_mono (fibre _ s).ι]
    simp
  refine ⟨inferInstanceAs (Quasicategory (fibre _ s : SSet.{u})),
    inferInstanceAs (Quasicategory (fibre _ s : SSet.{u})), fibreMap ψ.left (Over.w ψ) s, ?_, ?_⟩
  · have h := areNaturallyEquivalent_fibreMap hv e he he₁ he₀ s
    rwa [hid, hcomp] at h
  · have h := areNaturallyEquivalent_fibreMap hw e' he' he₁' he₀' s
    rw [hid, hcomp] at h
    exact h.symm

end InfinityCat.Straightening
