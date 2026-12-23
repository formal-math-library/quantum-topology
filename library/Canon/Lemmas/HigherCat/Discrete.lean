import Canon.Lemmas.HigherCat.HomotopyClass
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Discrete simplicial sets

The discrete (constant) simplicial set on a type `S` has the elements of `S` as its simplices in
every degree. This file collects the facts that make discrete simplicial sets usable as test
objects for weak homotopy equivalences:

* a map into a discrete simplicial set is constant on every simplex and along every edge, so
  maps `K ⟶ discrete.obj S` are the functions `π₀ K → S` (`discreteHomEquiv`);
* homotopic maps into a discrete simplicial set are equal, so homotopy classes of maps into it
  are again the functions `π₀ K → S` (`discreteClassEquiv`);
* discrete simplicial sets are Kan complexes (`discrete_kanComplex`);
* a map that induces bijections on homotopy classes of maps into all discrete simplicial sets
  induces a bijection on connected components (`bijective_mapπ₀_of_bijective_precomp`);
* a map between discrete simplicial sets induces bijections on homotopy classes of maps into
  all Kan complexes exactly when the underlying function is bijective
  (`bijective_precomp_discrete_map_iff`).

The statements are about homotopy classes of maps only, so that they can serve to test the
notion of weak homotopy equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

/-- The discrete simplicial set on a type, as a functor: Mathlib's constant simplicial object.
All simplices of `discrete.obj S`, in every degree, are the elements of `S`, and all faces and
degeneracies are the identity. -/
abbrev discrete : Type u ⥤ SSet.{u} :=
  SimplicialObject.const (Type u)

variable {S T : Type u} {K L : SSet.{u}}

/-- A map into a discrete simplicial set takes the same value on a simplex and on each of its
faces and degeneracies. -/
theorem discrete_app_map (φ : K ⟶ discrete.obj S) {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m)
    (x : K.obj n) : φ.app m (K.map f x) = φ.app n x :=
  NatTrans.naturality_apply φ f x

/-- A map into a discrete simplicial set is constant along every edge. -/
theorem discrete_app_edge (φ : K ⟶ discrete.obj S) {x₀ x₁ : K _⦋0⦌} (e : SSet.Edge x₀ x₁) :
    φ.app _ x₀ = φ.app _ x₁ := by
  have h₀ := discrete_app_map φ (SimplexCategory.δ (1 : Fin 2)).op e.edge
  have h₁ := discrete_app_map φ (SimplexCategory.δ (0 : Fin 2)).op e.edge
  have e₀ : K.map (SimplexCategory.δ (1 : Fin 2)).op e.edge = x₀ := e.src_eq
  have e₁ : K.map (SimplexCategory.δ (0 : Fin 2)).op e.edge = x₁ := e.tgt_eq
  rw [e₀] at h₀
  rw [e₁] at h₁
  exact h₀.trans h₁.symm

/-- The vertex number `i` of a simplex of a simplicial set. -/
abbrev vertex {n : SimplexCategory} (x : K.obj (op n)) (i : Fin (n.len + 1)) : K _⦋0⦌ :=
  K.map (SimplexCategory.const ⦋0⦌ n i).op x

/-- The vertices of the image of a simplex under a simplicial operator are vertices of the
simplex. -/
theorem vertex_map {n m : SimplexCategory} (f : m ⟶ n) (x : K.obj (op n))
    (i : Fin (m.len + 1)) : vertex (K.map f.op x) i = vertex x (f.toOrderHom i) := by
  simp only [vertex]
  rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]

/-- Two vertices of one simplex lie in the same connected component. -/
theorem π₀_mk_vertex_eq {n : SimplexCategory} (x : K.obj (op n)) (i j : Fin (n.len + 1)) :
    SSet.π₀.mk (vertex x i) = SSet.π₀.mk (vertex x j) := by
  induction n using SimplexCategory.rec with | _ n
  wlog h : i ≤ j generalizing i j
  · exact (this j i (le_of_not_ge h)).symm
  refine SSet.π₀.sound (SSet.Edge.mk (K.map (SimplexCategory.mkOfLe i j h).op x) ?_ ?_)
  · change K.map (SimplexCategory.δ (1 : Fin 2)).op
      (K.map (SimplexCategory.mkOfLe i j h).op x) = _
    rw [← Functor.map_comp_apply, ← op_comp]
    have e : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.mkOfLe i j h =
        SimplexCategory.const ⦋0⦌ ⦋n⦌ i := SimplexCategory.Hom.ext_zero_left _ _ rfl
    rw [e]
  · change K.map (SimplexCategory.δ (0 : Fin 2)).op
      (K.map (SimplexCategory.mkOfLe i j h).op x) = _
    rw [← Functor.map_comp_apply, ← op_comp]
    have e : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.mkOfLe i j h =
        SimplexCategory.const ⦋0⦌ ⦋n⦌ j := SimplexCategory.Hom.ext_zero_left _ _ rfl
    rw [e]

/-- Maps from a simplicial set `K` to the discrete simplicial set on `S` correspond to functions
from the set of connected components of `K` to `S`: a map is sent to its values on vertices. -/
def discreteHomEquiv : (K ⟶ discrete.obj S) ≃ (SSet.π₀ K → S) where
  toFun φ := SSet.π₀.lift (φ.app (op ⦋0⦌)) (fun _ _ e => discrete_app_edge φ e)
  invFun g :=
    { app := fun n => ↾fun x => g (SSet.π₀.mk (vertex (n := n.unop) x 0))
      naturality := by
        intro n m f
        ext x
        induction n using Opposite.rec with | _ n
        induction m using Opposite.rec with | _ m
        obtain ⟨f, rfl⟩ : ∃ f' : m ⟶ n, f = f'.op := ⟨f.unop, rfl⟩
        change g (SSet.π₀.mk (vertex (K.map f.op x) 0)) = g (SSet.π₀.mk (vertex x 0))
        rw [vertex_map, π₀_mk_vertex_eq x _ 0] }
  left_inv φ := by
    ext n x
    exact discrete_app_map φ _ x
  right_inv g := by
    funext c
    induction c with | _ x
    change g (SSet.π₀.mk (vertex x 0)) = g (SSet.π₀.mk x)
    congr 2
    change K.map _ x = x
    rw [SimplexCategory.const_eq_id]
    simp

/-- The function on connected components attached to a map into a discrete simplicial set is
its value on vertices. -/
@[simp]
theorem discreteHomEquiv_mk (φ : K ⟶ discrete.obj S) (x : K _⦋0⦌) :
    discreteHomEquiv φ (SSet.π₀.mk x) = φ.app _ x :=
  rfl

/-- The correspondence between maps into a discrete simplicial set and functions on connected
components is natural in the source. -/
theorem discreteHomEquiv_comp (f : K ⟶ L) (φ : L ⟶ discrete.obj S) :
    discreteHomEquiv (f ≫ φ) = discreteHomEquiv φ ∘ SSet.mapπ₀ f := by
  funext c
  induction c with | _ x
  rfl

/-- Homotopic maps into a discrete simplicial set are equal. -/
theorem eq_of_homotopy_discrete {f g : K ⟶ discrete.obj S} (H : SSet.Homotopy f g) : f = g := by
  have H' := H.toSimplicialObjectHomotopy
  ext n x
  induction n using Opposite.rec with | _ n
  induction n using SimplexCategory.rec with | _ n
  have key : ∀ i : Fin (n + 1), H'.h i = H'.h 0 := by
    obtain _ | n := n
    · intro i
      rw [Fin.fin_one_eq_zero i]
    · intro i
      induction i using Fin.induction with
      | zero => rfl
      | succ j ih =>
        have := H'.h_succ_comp_δ_castSucc_succ j
        have e : ∀ k, (discrete.obj S).δ (n := n + 1) k = 𝟙 S := fun k => rfl
        rw [e] at this
        erw [Category.comp_id, Category.comp_id] at this
        rw [this, ih]
  have h0 := H'.h_zero_comp_δ_zero n
  have h1 := H'.h_last_comp_δ_last n
  have e : ∀ k, (discrete.obj S).δ (n := n) k = 𝟙 S := fun k => rfl
  rw [e] at h0 h1
  erw [Category.comp_id] at h0 h1
  rw [← h0, ← h1, key]

/-- Two maps into a discrete simplicial set with the same homotopy class are equal. -/
theorem eq_of_homotopyClass_mk_eq_discrete {f g : K ⟶ discrete.obj S}
    (h : HomotopyClass.mk f = HomotopyClass.mk g) : f = g := by
  rw [HomotopyClass.mk_eq_mk_iff] at h
  induction h with
  | rel _ _ h => exact eq_of_homotopy_discrete h.some
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Homotopy classes of maps from `K` to the discrete simplicial set on `S` correspond to
functions from the set of connected components of `K` to `S`. -/
def discreteClassEquiv : HomotopyClass K (discrete.obj S) ≃ (SSet.π₀ K → S) where
  toFun := Quot.lift (fun φ => discreteHomEquiv φ)
    (fun _ _ h => congrArg _ (eq_of_homotopy_discrete h.some))
  invFun g := HomotopyClass.mk (discreteHomEquiv.symm g)
  left_inv c := by
    obtain ⟨φ, rfl⟩ := HomotopyClass.mk_surjective c
    exact congrArg HomotopyClass.mk (discreteHomEquiv.symm_apply_apply φ)
  right_inv g := discreteHomEquiv.apply_symm_apply g

/-- The function on connected components attached to the homotopy class of a map into a discrete
simplicial set is the one attached to the map. -/
@[simp]
theorem discreteClassEquiv_mk (φ : K ⟶ discrete.obj S) :
    discreteClassEquiv (HomotopyClass.mk φ) = discreteHomEquiv φ :=
  rfl

/-- Under the correspondence with functions on connected components, precomposition on homotopy
classes of maps into a discrete simplicial set is precomposition with the map induced on
connected components. -/
theorem discreteClassEquiv_precomp (f : K ⟶ L) (c : HomotopyClass L (discrete.obj S)) :
    discreteClassEquiv (HomotopyClass.precomp f _ c) = discreteClassEquiv c ∘ SSet.mapπ₀ f := by
  obtain ⟨φ, rfl⟩ := HomotopyClass.mk_surjective c
  exact discreteHomEquiv_comp f φ

/-- The value at a vertex of a face of a horn, as a simplex of the standard simplex. -/
theorem horn_face_vertex (n : ℕ) (i j : Fin (n + 2)) (h : j ≠ i) (k : Fin (n + 1)) :
    ((Λ[n + 1, i] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op
        (SSet.horn.face i j h)).val =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (j.succAbove k)) :=
  rfl

/-- Every map from a horn to a discrete simplicial set is constant. -/
theorem discrete_horn_const (n : ℕ) (i : Fin (n + 2))
    (f : (Λ[n + 1, i] : SSet.{u}) ⟶ discrete.obj S) :
    ∃ c : S, f = Λ[n + 1, i].ι ≫ SSet.const (Y := discrete.obj S) c := by
  have key : ∀ (j j' : Fin (n + 2)) (h : j ≠ i) (h' : j' ≠ i),
      f.app _ (SSet.horn.face i j h) = f.app _ (SSet.horn.face i j' h') := by
    intro j j' h h'
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h.symm
    obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq h'.symm
    rw [← discrete_app_map f (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op,
      ← discrete_app_map f (SimplexCategory.const ⦋0⦌ ⦋n⦌ k').op (SSet.horn.face i j' h')]
    congr 1
    apply Subtype.ext
    rw [horn_face_vertex, horn_face_vertex, hk, hk']
  obtain ⟨j₀, h₀⟩ : ∃ j₀ : Fin (n + 2), j₀ ≠ i := exists_ne i
  refine ⟨f.app _ (SSet.horn.face i j₀ h₀), ?_⟩
  apply SSet.horn.hom_ext
  intro j h
  rw [key j j₀ h h₀]
  rfl

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- Discrete simplicial sets are Kan complexes: a horn in a discrete simplicial set is constant,
and the constant simplex fills it. -/
instance discrete_kanComplex (S : Type u) : SSet.KanComplex (discrete.obj S) := by
  rw [SSet.KanComplex, isFibrant_iff, fibration_iff]
  intro A B i hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  constructor
  intro f g sq
  obtain ⟨c, rfl⟩ := discrete_horn_const n i f
  exact ⟨⟨{ l := SSet.const (Y := discrete.obj S) c
            fac_left := rfl
            fac_right := by apply IsTerminal.hom_ext terminalIsTerminal }⟩⟩

/-- The connected components of the discrete simplicial set on `S` are the elements of `S`. -/
def π₀DiscreteEquiv (S : Type u) : SSet.π₀ (discrete.obj S) ≃ S where
  toFun := discreteHomEquiv (𝟙 (discrete.obj S))
  invFun s := SSet.π₀.mk (X := discrete.obj S) s
  left_inv c := by
    induction c with | _ x
    rfl
  right_inv _ := rfl

/-- The component of a vertex of a discrete simplicial set is the vertex. -/
@[simp]
theorem π₀DiscreteEquiv_mk (s : S) :
    π₀DiscreteEquiv S (SSet.π₀.mk (X := discrete.obj S) s) = s :=
  rfl

/-- On connected components, the map of discrete simplicial sets induced by a function is that
function. -/
theorem π₀DiscreteEquiv_mapπ₀ (f : S → T) (c : SSet.π₀ (discrete.obj S)) :
    π₀DiscreteEquiv T (SSet.mapπ₀ (discrete.map (↾f)) c) = f (π₀DiscreteEquiv S c) := by
  induction c with | _ x
  rfl

/-- A function `φ` such that precomposition with it is a bijection on functions into every type
of one universe is itself a bijection. -/
theorem bijective_of_bijective_comp {A B : Type u} (φ : A → B)
    (h : ∀ S : Type u, Function.Bijective (fun g : B → S => g ∘ φ)) : Function.Bijective φ := by
  constructor
  · obtain ⟨g, hg⟩ := (h A).2 id
    exact Function.LeftInverse.injective (g := g) (fun a => congrFun hg a)
  · intro b
    by_contra hb
    classical
    have := (h (ULift.{u} Bool)).1 (a₁ := fun _ => ULift.up true)
      (a₂ := fun z => ULift.up (decide (z ∈ Set.range φ))) (by
        funext a
        simp)
    have hb' := congrFun this b
    simp only [ULift.up_inj] at hb'
    exact hb (by simpa using hb'.symm)

/-- A map of simplicial sets that induces a bijection on homotopy classes of maps into every
discrete simplicial set induces a bijection on connected components. -/
theorem bijective_mapπ₀_of_bijective_precomp {f : K ⟶ L}
    (h : ∀ S : Type u, Function.Bijective (HomotopyClass.precomp f (discrete.obj S))) :
    Function.Bijective (SSet.mapπ₀ f) := by
  apply bijective_of_bijective_comp
  intro S
  have e : (fun g : SSet.π₀ L → S => g ∘ SSet.mapπ₀ f) =
      discreteClassEquiv ∘ HomotopyClass.precomp f (discrete.obj S) ∘ discreteClassEquiv.symm := by
    funext g
    simp only [Function.comp_apply]
    rw [discreteClassEquiv_precomp, Equiv.apply_symm_apply]
  rw [e]
  exact discreteClassEquiv.bijective.comp ((h S).comp discreteClassEquiv.symm.bijective)

/-- A map between discrete simplicial sets induces a bijection on homotopy classes of maps into
every Kan complex exactly when the underlying function is bijective. -/
theorem bijective_precomp_discrete_map_iff (f : S → T) :
    (∀ (W : SSet.{u}) [SSet.KanComplex W],
        Function.Bijective (HomotopyClass.precomp (discrete.map (↾f)) W)) ↔
      Function.Bijective f := by
  constructor
  · intro h
    have hb := bijective_mapπ₀_of_bijective_precomp (f := discrete.map (↾f))
      (fun S' => h (discrete.obj S'))
    have e : f = π₀DiscreteEquiv T ∘ SSet.mapπ₀ (discrete.map (↾f)) ∘ (π₀DiscreteEquiv S).symm := by
      funext s
      simp only [Function.comp_apply]
      rw [π₀DiscreteEquiv_mapπ₀, Equiv.apply_symm_apply]
    rw [e]
    exact (π₀DiscreteEquiv T).bijective.comp (hb.comp (π₀DiscreteEquiv S).symm.bijective)
  · intro h W _
    have : IsIso (↾f : S ⟶ T) := (isIso_iff_bijective _).2 h
    refine HomotopyClass.precomp_bijective_of_homotopyInverse (discrete.map (↾f))
      (discrete.map (inv (↾f : S ⟶ T))) ?_ ?_ W
    · rw [← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
    · rw [← CategoryTheory.Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]

end HigherCat
