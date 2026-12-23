import Canon.AlgebraicTopology.Quasicategory.CatInftyStar
import Canon.InfinityCat.CatInfty
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.EdgeSubcomplexQuasicategory
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.RelativeLocalization.FibreInvariants
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors
import Canon.Lemmas.InfinityCat.Stable.RightExactPrecomposition
import Canon.Lemmas.InfinityCat.Straightening.Point

/-!
# `Cat_∞^⋆` is an ∞-category

The homotopy coherent nerve `SSet.quasicategoryOfQuasicategories` of quasi-categories with the
coherent cores of the functor complexes is isomorphic to `InfinityCat.CatInfty`, built on the
cores, since an invertible edge of a quasi-category extends along the coherent isomorphism.  So it
is a quasi-category.  In a triangle of it the functor of the long side is naturally equivalent to
the composite of the functors of the short sides, and both composition and natural equivalence
keep right exactness; so the subcategory `SSet.catInftyStar` is a quasi-category.

See more: Lurie, *Higher topos theory*, §1.2.11 and Definition 3.0.0.1.

## Main results

* `FoundationalLemmas.isoCatInfty`: the isomorphism with `InfinityCat.CatInfty`.
* `FoundationalLemmas.quasicategory_quasicategoryOfQuasicategories`
* `FoundationalLemmas.isRightExact_of_triangle`: the long side of a triangle is right exact when
  the short sides are.
* `FoundationalLemmas.quasicategory_catInftyStar`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet InfinityCat

noncomputable section

namespace FoundationalLemmas

/-- In a quasi-category an invertible edge extends along the coherent isomorphism, so the core
lies in the coherent core. -/
theorem core_le_coherentCore {X : SSet.{u}} [Quasicategory X] :
    InfinityCat.core X ≤ SSet.coherentCore X := fun n s hs e => by
  obtain ⟨g, hg⟩ := exists_coherentIso_of_isInvertibleEdge (x := X.map e.op s)
    ((InfinityCat.isInvertibleEdge_iff_edge _).1 (hs e))
  refine ⟨g, ?_⟩
  have h := congrArg SSet.yonedaEquiv hg
  rwa [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h

/-- An edge that extends along the coherent isomorphism is invertible, so the coherent core lies
in the core. -/
theorem coherentCore_le_core (X : SSet.{u}) :
    SSet.coherentCore X ≤ InfinityCat.core X := fun _ s hs e => by
  obtain ⟨j, hj⟩ := hs e
  obtain ⟨I⟩ : Nonempty (coherentIso.hom.map j).InvStruct :=
    ⟨coherentIso.invStructHom.map j⟩
  exact InfinityCat.isInvertibleEdge_of_edge_eq (f := coherentIso.hom.map j) hj
    ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- The inclusion of coherent cores in cores, as a simplicial functor. -/
def toCatObj : EnrichedFunctor SSet.{u} QCat.KanCore.{u} CatObj.{u} where
  obj X := X
  map X Y := Subcomplex.homOfLE (coherentCore_le_core (sHom (C := QCat.{u}) X Y))
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The functor complex between quasi-categories is a quasi-category. -/
theorem quasicategory_sHom (X Y : QCat.{u}) : Quasicategory (sHom (C := QCat.{u}) X Y) := by
  have := Y.property
  infer_instance

/-- The inclusion of cores in coherent cores, as a simplicial functor. -/
def ofCatObj : EnrichedFunctor SSet.{u} CatObj.{u} QCat.KanCore.{u} where
  obj X := X
  map X Y :=
    have := quasicategory_sHom X.toQCat Y.toQCat
    Subcomplex.homOfLE (core_le_coherentCore (X := sHom (C := QCat.{u}) X.toQCat Y.toQCat))
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The homotopy coherent nerve on coherent cores is that on cores. -/
def isoCatInfty : quasicategoryOfQuasicategories.{u} ≅ CatInfty.{u} where
  hom :=
    { app := fun _ => ↾fun S => EnrichedFunctor.comp SSet S toCatObj
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => ↾fun S => EnrichedFunctor.comp SSet S ofCatObj
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- `Cat_∞` is a quasi-category. -/
theorem quasicategory_quasicategoryOfQuasicategories :
    Quasicategory quasicategoryOfQuasicategories.{u} :=
  have := InfinityCat.Straightening.quasicategory_catInfty.{u}
  quasicategory_of_iso isoCatInfty.symm

/-- The functor of an edge of `Cat_∞` is the map of the edge of cores. -/
theorem edgeFunctor_eq (s : quasicategoryOfQuasicategories.{u} _⦋1⦌) :
    quasicategoryOfQuasicategories.edgeFunctor s =
      (CoherentNerve.underlying (EnrichedFunctor.comp SSet s toCatObj)).map
        (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) := by
  rw [CoherentNerve.underlying_map]
  have hp : CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)) =
      { I := Set.univ, left := trivial, right := trivial
        left_le := fun k _ => show (0 : Fin 2) ≤ k.down from Fin.zero_le _
        le_right := fun k _ => show k.down ≤ 1 from Fin.le_last _ } := by
    ext ⟨i⟩
    fin_cases i <;> simp [CoherentNerve.edgePath]
  rw [hp]
  rfl

/-- Right exactness is invariant under natural equivalence. -/
theorem isRightExact_of_areNaturallyEquivalent {X Y : SSet.{u}} [Quasicategory X]
    [Quasicategory Y] {F G : X ⟶ Y} (h : AreNaturallyEquivalent F G) (hG : IsRightExact G) :
    IsRightExact F :=
  (InfinityCat.isRightExact_iff_isColimitCocone _).2 fun K _ c x hc =>
    (IsColimitCocone.comp_iff_of_areNaturallyEquivalent h hc.1).2
      ((InfinityCat.isRightExact_iff_isColimitCocone _).1 hG K c x hc)

/-- In a triangle of `Cat_∞` the functor of the long side is right exact when those of the short
sides are. -/
theorem isRightExact_of_triangle (t : quasicategoryOfQuasicategories.{u} _⦋2⦌)
    (h₂ : IsRightExact
      (quasicategoryOfQuasicategories.edgeFunctor (quasicategoryOfQuasicategories.δ 2 t)))
    (h₀ : IsRightExact
      (quasicategoryOfQuasicategories.edgeFunctor (quasicategoryOfQuasicategories.δ 0 t))) :
    IsRightExact
      (quasicategoryOfQuasicategories.edgeFunctor (quasicategoryOfQuasicategories.δ 1 t)) := by
  let T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 3))) CatObj.{u} :=
    EnrichedFunctor.comp SSet t toCatObj
  obtain ⟨e, he₁, he₀⟩ := CoherentNerve.exists_edge_of_two_simplex T
  have hne := CatTransfer.areNaturallyEquivalent_of_edge e
    ((Equiv.symm_apply_eq _).1 he₁) ((Equiv.symm_apply_eq _).1 he₀)
  have key : ∀ k : Fin 3, IsRightExact
      (quasicategoryOfQuasicategories.edgeFunctor (quasicategoryOfQuasicategories.δ k t)) ↔
      IsRightExact (X := (T.obj ⟨⟨k.succAbove 0⟩⟩).carrier) (Y := (T.obj ⟨⟨k.succAbove 1⟩⟩).carrier)
        ((CoherentNerve.underlying T).map
          (CoherentNerve.edgePath (⟨k.succAbove 0⟩ : ULift.{u} (Fin 3)) ⟨k.succAbove 1⟩
            ((Fin.succAboveOrderEmb k).monotone (Fin.zero_le (1 : Fin 2))))) := fun k => by
    rw [edgeFunctor_eq, ← CoherentNerve.underlying_face_map T k]
    rfl
  refine (key 1).2 ?_
  exact isRightExact_of_areNaturallyEquivalent hne
    (InfinityCat.isRightExact_comp ((key 2).1 h₂) ((key 0).1 h₀))

/-- `Cat_∞^⋆` consists of the simplices all of whose edges are in it. -/
theorem catInftyStar_eq_edgeSubcomplex :
    catInftyStar.{u} =
      edgeSubcomplex quasicategoryOfQuasicategories (catInftyStar.obj (op ⦋1⦌)) := by
  ext ⟨n⟩ σ
  refine ⟨fun h e => catInftyStar.map e.op h, fun h => ⟨fun i => ?_, fun e => ?_⟩⟩
  · have h₀ := (h (SimplexCategory.σ 0 ≫ i)).1 (SimplexCategory.δ 0)
    rw [← Functor.map_comp_apply, ← op_comp, ← Category.assoc,
      show SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ from
        SimplexCategory.δ_comp_σ_self (i := 0), Category.id_comp] at h₀
    exact h₀
  · have h₁ := (h e).2 (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at h₁

/-- The edges of `Cat_∞^⋆` are closed under composition. -/
theorem catInftyStar_triangle (t : quasicategoryOfQuasicategories.{u} _⦋2⦌)
    (h₂ : quasicategoryOfQuasicategories.δ 2 t ∈ catInftyStar.obj (op ⦋1⦌))
    (h₀ : quasicategoryOfQuasicategories.δ 0 t ∈ catInftyStar.obj (op ⦋1⦌)) :
    quasicategoryOfQuasicategories.δ 1 t ∈ catInftyStar.obj (op ⦋1⦌) := by
  have hsplit : ∀ {m : ℕ} (f : ⦋m⦌ ⟶ ⦋1⦌),
      (∀ i, f.toOrderHom i = 0) ∨ (∀ i, f.toOrderHom i = 1) → ∃ g : ⦋m⦌ ⟶ ⦋1⦌,
        f ≫ SimplexCategory.δ (1 : Fin 3) = g ≫ SimplexCategory.δ (2 : Fin 3) ∨
          f ≫ SimplexCategory.δ (1 : Fin 3) = g ≫ SimplexCategory.δ (0 : Fin 3) := by
    rintro m f (hf | hf)
    · refine ⟨SimplexCategory.const _ _ 0, Or.inl ?_⟩
      ext i
      simp [SimplexCategory.δ, hf i]
    · refine ⟨SimplexCategory.const _ _ 1, Or.inr ?_⟩
      ext i
      simp [SimplexCategory.δ, hf i]
  refine ⟨fun i => ?_, fun e => ?_⟩
  · obtain ⟨g, hg⟩ := hsplit i (by
      rcases Fin.exists_fin_two.1 ⟨i.toOrderHom 0, rfl⟩ with h | h
      · exact Or.inl fun j => by rw [Subsingleton.elim (α := Fin 1) j 0, h]
      · exact Or.inr fun j => by rw [Subsingleton.elim (α := Fin 1) j 0, h])
    rw [CategoryTheory.SimplicialObject.δ_def, ← Functor.map_comp_apply, ← op_comp]
    rcases hg with hg | hg <;> rw [hg, op_comp, Functor.map_comp_apply]
    · exact h₂.1 g
    · exact h₀.1 g
  · by_cases he : e = 𝟙 _
    · subst he
      rw [op_id, Functor.map_id_apply]
      refine isRightExact_of_triangle t ?_ ?_
      · have h := h₂.2 (𝟙 _)
        rwa [op_id, Functor.map_id_apply] at h
      · have h := h₀.2 (𝟙 _)
        rwa [op_id, Functor.map_id_apply] at h
    · obtain ⟨g, hg⟩ := hsplit e (by
        have hm := e.toOrderHom.monotone (Fin.zero_le (1 : Fin 2))
        rcases Fin.exists_fin_two.1 ⟨e.toOrderHom 0, rfl⟩ with h | h <;>
          rcases Fin.exists_fin_two.1 ⟨e.toOrderHom 1, rfl⟩ with h' | h'
        · exact Or.inl fun j => by fin_cases j <;> assumption
        · refine absurd (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))) he
          fin_cases j <;> assumption
        · exact absurd (h ▸ h' ▸ hm) (by decide)
        · exact Or.inr fun j => by fin_cases j <;> assumption)
      rw [CategoryTheory.SimplicialObject.δ_def, ← Functor.map_comp_apply, ← op_comp]
      rcases hg with hg | hg <;> rw [hg, op_comp, Functor.map_comp_apply]
      · exact h₂.2 g
      · exact h₀.2 g

/-- `Cat_∞^⋆` is a quasi-category: a subcategory of the quasi-category `Cat_∞`. -/
theorem quasicategory_catInftyStar : Quasicategory (catInftyStar.{u} : SSet.{u + 1}) := by
  have := quasicategory_quasicategoryOfQuasicategories.{u}
  rw [catInftyStar_eq_edgeSubcomplex]
  exact quasicategory_edgeSubcomplex _ catInftyStar_triangle

end FoundationalLemmas
