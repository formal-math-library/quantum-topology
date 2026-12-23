/-
Lemmas on equivariantly homotopic maps.
-/
import Canon.HigherCat.EquivariantHomotopy
import Canon.Lemmas.HigherCat.Equivariant

/-!
# Lemmas on equivariantly homotopic maps

Evaluation of the internal hom at a vertex, precomposition with a map and the constant maps
are maps of simplicial sets, and they restrict to the equivariant maps when the data are
equivariant. So equivariantly homotopic maps have values in one path component, equivariant
maps in one path component stay so after precomposition with an equivariant map, and for a
trivial action the constant maps at two vertices in one path component are equivariantly
homotopic. Equivariant homotopy is an equivalence relation on equivariant maps, the
projections of a product with the diagonal action are equivariant, and any two maps to a
simplicial set with one simplex in each dimension are equivariantly homotopic.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace HigherCat

section Maps

variable (P Y : SSet.{u})

/-- Evaluation of the internal hom from `P` to `Y` at a vertex `x` of `P`: a simplex of maps
is evaluated at the degenerate simplex on `x`. -/
def ihomEvalAt (x : P _⦋0⦌) : (ihom P).obj Y ⟶ Y where
  app n := ↾fun a => a.app n (𝟙 n) (P.map (n.unop.const ⦋0⦌ 0).op x)
  naturality n m θ := by
    ext a
    have h : a.app m (𝟙 n ≫ θ) (P.map θ (P.map (n.unop.const ⦋0⦌ 0).op x)) =
        Y.map θ (a.app n (𝟙 n) (P.map (n.unop.const ⦋0⦌ 0).op x)) :=
      congrArg (fun f => f (P.map (n.unop.const ⦋0⦌ 0).op x)) (a.naturality θ (𝟙 n))
    have e : P.map (m.unop.const ⦋0⦌ 0).op x = P.map θ (P.map (n.unop.const ⦋0⦌ 0).op x) :=
      Functor.map_comp_apply P (n.unop.const ⦋0⦌ 0).op θ x
    exact (congrArg₂ (fun b p => a.app m b p)
      ((Category.comp_id θ).trans (Category.id_comp θ).symm) e).trans h

/-- The value at a vertex of the vertex of the internal hom that a map is. -/
theorem ihomEvalAt_ofNatTrans {P Y : SSet.{u}} (f : P ⟶ Y) (x : P _⦋0⦌) :
    (ihomEvalAt P Y x).app (op ⦋0⦌) (Functor.HomObj.ofNatTrans f) = f.app (op ⦋0⦌) x := by
  change f.app (op ⦋0⦌) (P.map (⦋0⦌.const ⦋0⦌ 0).op x) = f.app (op ⦋0⦌) x
  have e : ⦋0⦌.const ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  rw [e, op_id, Functor.map_id_apply]

/-- Precomposition with a map `f : P' ⟶ P`, as a map of internal homs. -/
def ihomPrecomp {P P' : SSet.{u}} (f : P' ⟶ P) (Y : SSet.{u}) :
    (ihom P).obj Y ⟶ (ihom P').obj Y where
  app n := ↾fun a => (Functor.HomObj.ofNatTrans f).comp a
  naturality n m θ := by
    ext a
    rfl

/-- The map from `Y` to the internal hom from `P` to `Y` that sends a simplex to the constant
map at it. -/
def ihomConstMap : Y ⟶ (ihom P).obj Y where
  app n := ↾fun y =>
    { app := fun c b => ↾fun _ => Y.map b y
      naturality := fun {c d} θ b => by
        ext p
        exact Functor.map_comp_apply Y b θ y }
  naturality n m θ := by
    ext y
    refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
    ext p
    exact (Functor.map_comp_apply Y θ b y).symm

/-- The constant map at a vertex, as a vertex of the internal hom. -/
theorem ihomConstMap_app_vertex (y : Y _⦋0⦌) :
    (ihomConstMap P Y).app (op ⦋0⦌) y = Functor.HomObj.ofNatTrans (SSet.const y) := by
  refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
  ext p
  have hb : b = (c.unop.const ⦋0⦌ 0).op :=
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  subst hb
  rfl

end Maps

section Equivariant

variable (G : SSet.{u}) [MonObj G] {P P' Y : SSet.{u}} [ModObj G P] [ModObj G P'] [ModObj G Y]

/-- Precomposition with an equivariant map sends equivariant maps to equivariant maps. -/
theorem ihomPrecomp_mem_equivariantHom (f : P' ⟶ P) [IsModHom G f] {n : SimplexCategoryᵒᵖ}
    {a : ((ihom P).obj Y).obj n} (ha : a ∈ (equivariantHom G P Y).obj n) :
    (ihomPrecomp f Y).app n a ∈ (equivariantHom G P' Y).obj n := by
  intro c b g p
  change a.app c b (f.app c (smulApp G P' g p)) = smulApp G Y g (a.app c b (f.app c p))
  rw [(isModHom_iff_smulApp G P' P f).1 inferInstance c g p]
  exact ha c b g (f.app c p)

/-- For a trivial action on `Y` the constant maps are equivariant. -/
theorem ihomConstMap_mem_equivariantHom
    (hY : ∀ (c : SimplexCategoryᵒᵖ) (g : G.obj c) (y : Y.obj c), smulApp G Y g y = y)
    {n : SimplexCategoryᵒᵖ} (y : Y.obj n) :
    (ihomConstMap P Y).app n y ∈ (equivariantHom G P Y).obj n :=
  fun c b g _ => (hY c g (Y.map b y)).symm

/-- The first projection of a product with the diagonal action is equivariant. -/
theorem isModHom_fst_tensorModObj (P Q : SSet.{u}) [ModObj G P] [ModObj G Q] :
    letI := tensorModObj G P Q
    IsModHom G (fst P Q) := by
  let _ := tensorModObj G P Q
  exact (isModHom_iff_smulApp G _ _ _).2 fun _ _ _ => rfl

/-- The second projection of a product with the diagonal action is equivariant. -/
theorem isModHom_snd_tensorModObj (P Q : SSet.{u}) [ModObj G P] [ModObj G Q] :
    letI := tensorModObj G P Q
    IsModHom G (snd P Q) := by
  let _ := tensorModObj G P Q
  exact (isModHom_iff_smulApp G _ _ _).2 fun _ _ _ => rfl

end Equivariant

section Homotopic

variable (G : SSet.{u}) [MonObj G] {W U K : SSet.{u}} [ModObj G W] [ModObj G U] [ModObj G K]

/-- An equivariant map is equivariantly homotopic to itself. -/
theorem IsEquivariantlyHomotopic.refl {a : ((ihom W).obj K) _⦋0⦌}
    (ha : a ∈ (equivariantHom G W K).obj (op ⦋0⦌)) : IsEquivariantlyHomotopic G W K a a :=
  ⟨ha, ha, rfl⟩

variable {G}

/-- Equivariant homotopy is symmetric. -/
theorem IsEquivariantlyHomotopic.symm {a b : ((ihom W).obj K) _⦋0⦌}
    (h : IsEquivariantlyHomotopic G W K a b) : IsEquivariantlyHomotopic G W K b a :=
  let ⟨ha, hb, e⟩ := h
  ⟨hb, ha, e.symm⟩

/-- Equivariant homotopy is transitive. -/
theorem IsEquivariantlyHomotopic.trans {a b c : ((ihom W).obj K) _⦋0⦌}
    (h : IsEquivariantlyHomotopic G W K a b) (h' : IsEquivariantlyHomotopic G W K b c) :
    IsEquivariantlyHomotopic G W K a c :=
  let ⟨ha, _, e⟩ := h
  let ⟨_, hc, e'⟩ := h'
  ⟨ha, hc, e.trans e'⟩

/-- Equivariant maps in one path component of the equivariant maps are equivariantly
homotopic. -/
theorem isEquivariantlyHomotopic_of_π₀_mk_eq {x y : (equivariantHom G W K).toSSet _⦋0⦌}
    (e : SSet.π₀.mk x = SSet.π₀.mk y) : IsEquivariantlyHomotopic G W K x.1 y.1 :=
  ⟨x.2, y.2, e⟩

/-- Equivariantly homotopic maps have, at every vertex, values in one path component. -/
theorem IsEquivariantlyHomotopic.π₀_mk_eq {a b : ((ihom W).obj K) _⦋0⦌}
    (h : IsEquivariantlyHomotopic G W K a b) (w : W _⦋0⦌) :
    SSet.π₀.mk ((ihomEvalAt W K w).app (op ⦋0⦌) a) =
      SSet.π₀.mk ((ihomEvalAt W K w).app (op ⦋0⦌) b) := by
  obtain ⟨ha, hb, e⟩ := h
  exact (SSet.mapπ₀_mk ((equivariantHom G W K).ι ≫ ihomEvalAt W K w) _).symm.trans
    ((congrArg (SSet.mapπ₀ ((equivariantHom G W K).ι ≫ ihomEvalAt W K w)) e).trans
      (SSet.mapπ₀_mk _ _))

/-- Equivariantly homotopic maps stay so after precomposition with an equivariant map. -/
theorem IsEquivariantlyHomotopic.precomp (f : W ⟶ U) [IsModHom G f]
    {a b : ((ihom U).obj K) _⦋0⦌} (h : IsEquivariantlyHomotopic G U K a b) :
    IsEquivariantlyHomotopic G W K ((Functor.HomObj.ofNatTrans f).comp a)
      ((Functor.HomObj.ofNatTrans f).comp b) := by
  obtain ⟨ha, hb, e⟩ := h
  have hr : SSet.Subcomplex.range ((equivariantHom G U K).ι ≫ ihomPrecomp f K) ≤
      equivariantHom G W K := by
    rintro n _ ⟨x, rfl⟩
    exact ihomPrecomp_mem_equivariantHom G f x.2
  exact ⟨ihomPrecomp_mem_equivariantHom G f ha, ihomPrecomp_mem_equivariantHom G f hb,
    (SSet.mapπ₀_mk (SSet.Subcomplex.lift _ hr) _).symm.trans
      ((congrArg (SSet.mapπ₀ (SSet.Subcomplex.lift _ hr)) e).trans (SSet.mapπ₀_mk _ _))⟩

/-- For a trivial action on the target, the constant maps at two vertices in one path
component are equivariantly homotopic. -/
theorem isEquivariantlyHomotopic_const
    (hK : ∀ (c : SimplexCategoryᵒᵖ) (g : G.obj c) (y : K.obj c), smulApp G K g y = y)
    {y y' : K _⦋0⦌} (e : SSet.π₀.mk y = SSet.π₀.mk y') :
    IsEquivariantlyHomotopic G W K (Functor.HomObj.ofNatTrans (SSet.const y))
      (Functor.HomObj.ofNatTrans (SSet.const y')) := by
  have hr : SSet.Subcomplex.range (ihomConstMap W K) ≤ equivariantHom G W K := by
    rintro n _ ⟨x, rfl⟩
    exact ihomConstMap_mem_equivariantHom G hK x
  have h1 := (SSet.mapπ₀_mk (SSet.Subcomplex.lift _ hr) _).symm.trans
    ((congrArg (SSet.mapπ₀ (SSet.Subcomplex.lift _ hr)) e).trans (SSet.mapπ₀_mk _ _))
  have h2 := isEquivariantlyHomotopic_of_π₀_mk_eq h1
  rwa [SSet.Subcomplex.lift_app_coe, SSet.Subcomplex.lift_app_coe, ihomConstMap_app_vertex,
    ihomConstMap_app_vertex] at h2

/-- Any two maps to a simplicial set with one simplex in each dimension are equivariantly
homotopic: they are equal and equivariant. -/
theorem isEquivariantlyHomotopic_of_subsingleton (G : SSet.{u}) [MonObj G] {W K : SSet.{u}}
    [ModObj G W] [ModObj G K] (hK : ∀ c : SimplexCategoryᵒᵖ, Subsingleton (K.obj c))
    (x y : ((ihom W).obj K) _⦋0⦌) : IsEquivariantlyHomotopic G W K x y := by
  have hxy : x = y := Functor.HomObj.ext (funext fun c => funext fun b =>
    ConcreteCategory.hom_ext _ _ fun w => (hK c).elim _ _)
  subst hxy
  exact IsEquivariantlyHomotopic.refl G fun c b g p => (hK c).elim _ _

end Homotopic

end HigherCat
