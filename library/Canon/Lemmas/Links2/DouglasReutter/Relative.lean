import Canon.DouglasReutter.State
import Canon.Lemmas.Bicategory.Semistrict.TraceNondegenerate
import Canon.Lemmas.Links2.DouglasReutter.OrdSimplex

/-!
# States and 2-morphisms relative to a subcomplex

* `Published2.DouglasReutter.restrict`: the restriction of a state to a subcomplex.
* `Published2.DouglasReutter.glue`: vectors at the tetrahedra of a subcomplex and at the others.
* `Published2.DouglasReutter.posBasis`, `Published2.DouglasReutter.dualVector`: a basis of the
  positive associator state space at a tetrahedron, and its dual family.
-/

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex
open DouglasReutter

namespace Published2.DouglasReutter

universe w' w v u u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  {M : SemistrictMonoidal B} {V : Type u₁} [LinearOrder V] {K L : PreAbstractSimplicialComplex V}

/-- The restriction `Γ|_L` of a state of `K` to a subcomplex `L`. -/
def restrict (Γ : State M K) (hL : L ≤ K) : State M L where
  obj e := Γ.obj ⟨e.1, e.2.1, hL e.2.2⟩
  hom t := Γ.hom ⟨t.1, t.2.1, t.2.2.1, hL t.2.2.2⟩
  isSimple_obj _ := Γ.isSimple_obj _
  simple_hom _ := Γ.simple_hom _

open scoped Classical in
/-- A 2-morphism at every tetrahedron of `K`, from those at the tetrahedra of `L` and those at the
other tetrahedra of `K`. -/
noncomputable def glue {Γ : State M K} (hL : L ≤ K) {s : Bool}
    (x : ∀ κ, (restrict Γ hL).AssocSpace s κ)
    (e : ∀ κ : {κ : K.OrdTetrahedron // (OrdSimplex.tetrahedron κ).support ∉ L.faces},
      Γ.AssocSpace s κ.1) (κ : K.OrdTetrahedron) : Γ.AssocSpace s κ :=
  if hκ : (OrdSimplex.tetrahedron κ).support ∈ L.faces then
    x ⟨κ.1, κ.2.1, κ.2.2.1, κ.2.2.2.1, hκ⟩
  else e ⟨κ, hκ⟩

/-- The vector glued at a tetrahedron of `L`. -/
theorem glue_of_mem {Γ : State M K} {hL : L ≤ K} {s : Bool}
    (x : ∀ κ, (restrict Γ hL).AssocSpace s κ)
    (e : ∀ κ : {κ : K.OrdTetrahedron // (OrdSimplex.tetrahedron κ).support ∉ L.faces},
      Γ.AssocSpace s κ.1) {κ : K.OrdTetrahedron}
    (hκ : (OrdSimplex.tetrahedron κ).support ∈ L.faces) :
    glue hL x e κ = x ⟨κ.1, κ.2.1, κ.2.2.1, κ.2.2.2.1, hκ⟩ :=
  dif_pos hκ

/-- The vector glued at a tetrahedron outside `L`. -/
theorem glue_of_notMem {Γ : State M K} {hL : L ≤ K} {s : Bool}
    (x : ∀ κ, (restrict Γ hL).AssocSpace s κ)
    (e : ∀ κ : {κ : K.OrdTetrahedron // (OrdSimplex.tetrahedron κ).support ∉ L.faces},
      Γ.AssocSpace s κ.1) {κ : K.OrdTetrahedron}
    (hκ : (OrdSimplex.tetrahedron κ).support ∉ L.faces) : glue hL x e κ = e ⟨κ, hκ⟩ :=
  dif_neg hκ

open scoped Classical in
/-- Changing the vector at one tetrahedron outside `L`. -/
theorem glue_update {Γ : State M K} {hL : L ≤ K} {s : Bool}
    (x : ∀ κ, (restrict Γ hL).AssocSpace s κ)
    (e : ∀ κ : {κ : K.OrdTetrahedron // (OrdSimplex.tetrahedron κ).support ∉ L.faces},
      Γ.AssocSpace s κ.1)
    (κ₁ : {κ : K.OrdTetrahedron // (OrdSimplex.tetrahedron κ).support ∉ L.faces})
    (a : Γ.AssocSpace s κ₁.1) :
    glue hL x (Function.update e κ₁ a) = Function.update (glue hL x e) κ₁.1 a := by
  funext κ
  by_cases hκ : (OrdSimplex.tetrahedron κ).support ∈ L.faces
  · have hne : κ ≠ κ₁.1 := by
      rintro rfl
      exact κ₁.2 hκ
    exact (glue_of_mem _ _ hκ).trans
      ((glue_of_mem _ _ hκ).symm.trans (Function.update_of_ne hne _ _).symm)
  · rcases eq_or_ne κ κ₁.1 with rfl | hne
    · exact (glue_of_notMem _ _ hκ).trans
        ((Function.update_self _ _ _).trans (Function.update_self _ _ _).symm)
    · exact (glue_of_notMem _ _ hκ).trans
        ((Function.update_of_ne (fun h => hne (congrArg Subtype.val h)) _ _).trans
          ((glue_of_notMem _ _ hκ).symm.trans (Function.update_of_ne hne _ _).symm))

variable {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] (h : M.IsPrefusion k)

/-- A basis of the finite-dimensional space `V⁺(Γ, κ)`. -/
noncomputable def posBasis (Γ : State M K) (κ : K.OrdTetrahedron) :
    Module.Basis (Fin (Module.finrank k (Γ.AssocSpace true κ))) k (Γ.AssocSpace true κ) :=
  have : FiniteDimensional k (Γ.AssocSpace true κ) :=
    (h.isFiniteSemisimpleCategory _ _).finiteDimensional_hom _ _
  Module.finBasis k (Γ.AssocSpace true κ)

variable [IsAlgClosed k] {P : M.PlanarPivotal} (S : Pivotal P)

/-- The pairing of the associator state spaces at a tetrahedron is perfect. -/
theorem isPerfPair_pairing (Γ : State M K) (κ : K.OrdTetrahedron) : (Γ.pairing h S κ).IsPerfPair :=
  h.isPerfPair_tracePairing S _ _

/-- The `i`-th vector of the family of `V⁻(Γ, κ)` dual to the basis of `V⁺(Γ, κ)`: it pairs with a
vector of `V⁺(Γ, κ)` to its `i`-th coordinate. -/
noncomputable def dualVector (Γ : State M K) (κ : K.OrdTetrahedron)
    (i : Fin (Module.finrank k (Γ.AssocSpace true κ))) : Γ.AssocSpace false κ :=
  have := isPerfPair_pairing h S Γ κ
  (Γ.pairing h S κ).toPerfPair.symm ((posBasis h Γ κ).coord i)

/-- The dual family pairs with its basis by the Kronecker delta. -/
theorem pairing_dualVector (Γ : State M K) (κ : K.OrdTetrahedron)
    (i j : Fin (Module.finrank k (Γ.AssocSpace true κ))) :
    Γ.pairing h S κ (dualVector h S Γ κ i) (posBasis h Γ κ j) = if i = j then 1 else 0 := by
  have := isPerfPair_pairing h S Γ κ
  refine (LinearMap.congr_fun ((Γ.pairing h S κ).apply_symm_toPerfPair_self
    ((posBasis h Γ κ).coord i)) (posBasis h Γ κ j)).trans (((posBasis h Γ κ).coord_apply i _).trans ?_)
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

end Published2.DouglasReutter
