import Canon.CategoryTheory.Linear.DGSymmetricMonoidal.Module
import Canon.Lemmas.ChainFactorization.OnePointModules
import Canon.Other.Proofs.Category.RightModule
import Mathlib.CategoryTheory.Monoidal.Internal.Module

/-!
# Right modules over an algebra, and right modules of a dg symmetric monoidal category

Two notions bear the name of right module. `Canon.RightModule` is a right module over an algebra
object of a monoidal category. `CategoryTheory.DGSymmetricMonoidalCategory.RightModule` is a lax
symmetric monoidal functor from the opposite of a dg symmetric monoidal category to complexes. They
are compared here for an algebra `E` over a commutative ring `R`, that is for an algebra object of
the category of `R`-modules.

* The category with a point, whose endomorphism algebra is `E`, and a zero object is a dg symmetric
  monoidal category in degree zero, with all tensor products zero. Its right modules that are
  concentrated in degree zero are the right `E`-modules, with the same morphisms.
* In general a right module of a dg symmetric monoidal category has at each object a value that is
  a right module over the endomorphism algebra. A morphism has to respect more than these actions.

## Main results

* `Published.Links.RightModule.dgFunctor`: the functor from right `E`-modules to right modules of
  the dg category.
* `Published.Links.RightModule.dgHomEquiv`: `Canon.RightModule.Hom` agrees with
  `CategoryTheory.DGSymmetricMonoidalCategory.RightModule.Hom` on its values.
* `Published.Links.RightModule.essImage_dgFunctor_iff`: its values are the right modules in degree
  zero.
* `Published.Links.RightModule.exists_forall_map_atObject_ne`: an example where the two notions of
  morphism differ.
-/

universe u u₁

noncomputable section

open CategoryTheory ChainDGCategory MonoidalCategory
open scoped TensorProduct

namespace Published.Links.RightModule

open ModuleCat.MonModuleEquivalenceAlgebra

/-- An algebra over a commutative ring, as an algebra object of the category of modules. -/
local instance algebraObject (R E : Type u) [CommRing R] [Ring E] [Algebra R E] :
    MonObj (ModuleCat.of R E) :=
  inverseObj (AlgCat.of R E)

section Restriction

variable {R : Type u} [CommRing R] {A : Type u₁} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]

/-- The value at `a` of a right module of a dg symmetric monoidal category is a right module over
the endomorphism algebra of `a`. -/
def atObject (a : A) :
    DGSymmetricMonoidalCategory.RightModule.{u, u, u₁, u} R A ⥤
      Canon.RightModule (ModuleCat.of R (End a)) where
  obj P :=
    { X := P.obj a
      act := ModuleCat.ofHom (TensorProduct.lift (P.act (a := a) (a' := a)).flip)
      act_one := by
        refine ModuleCat.MonoidalCategory.tensor_ext fun x r => ?_
        change P.act (r • 𝟙 a) x = r • x
        rw [map_smul, LinearMap.smul_apply, P.act_id]
      act_mul := by
        refine ModuleCat.MonoidalCategory.tensor_ext₃' fun x f g => ?_
        exact P.act_comp g f x }
  map φ :=
    { hom := ModuleCat.ofHom (φ.app a)
      act_hom := by
        refine ModuleCat.MonoidalCategory.tensor_ext fun x f => ?_
        exact φ.app_act f x }

end Restriction

section DegreeZero

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

variable (R M) in
/-- The grading of a module with everything in degree zero. -/
def degZero (n : ℤ) : Submodule R M :=
  if n = 0 then ⊤ else ⊥

/-- An element has degree `n` exactly when `n = 0` or the element is zero. -/
theorem mem_degZero {n : ℤ} {x : M} : x ∈ degZero R M n ↔ n = 0 ∨ x = 0 := by
  unfold degZero
  split_ifs with h <;> simp [h]

/-- Every element has degree zero. -/
theorem mem_degZero_zero (x : M) : x ∈ degZero R M 0 :=
  mem_degZero.2 (.inl rfl)

/-- Linear maps keep degrees. -/
theorem map_mem_degZero {N : Type u} [AddCommGroup N] [Module R N] {n : ℤ} {x : M}
    (f : M →ₗ[R] N) (hx : x ∈ degZero R M n) : f x ∈ degZero R N n :=
  mem_degZero.2 ((mem_degZero.1 hx).imp_right fun h => by rw [h, map_zero])

/-- Bilinear maps add degrees. -/
theorem map₂_mem_degZero {N L : Type u} [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]
    {p q : ℤ} {x : M} {y : N} (f : M →ₗ[R] N →ₗ[R] L) (hx : x ∈ degZero R M p)
    (hy : y ∈ degZero R N q) : f x y ∈ degZero R L (p + q) := by
  rcases mem_degZero.1 hx with rfl | rfl
  · rw [zero_add]
    exact map_mem_degZero (f x) hy
  · rw [map_zero]
    exact zero_mem _

variable (R M) in
/-- A module is the direct sum of its homogeneous parts when all of it has degree zero. -/
@[instance_reducible]
def degZeroDecomposition : DirectSum.Decomposition (degZero R M) :=
  DirectSum.Decomposition.ofLinearMap _
    (DirectSum.lof R ℤ (fun n => degZero R M n) 0 ∘ₗ
      LinearMap.id.codRestrict (degZero R M 0) fun _ => mem_degZero.2 (.inl rfl))
    (by ext; simp)
    (by
      refine DirectSum.linearMap_ext R fun i => LinearMap.ext fun x => ?_
      obtain ⟨x, hx⟩ := x
      rcases mem_degZero.1 hx with rfl | rfl
      · simp; rfl
      · rw [show (⟨0, hx⟩ : degZero R M i) = 0 from rfl, map_zero, map_zero])

end DegreeZero

/-- The objects of an `R`-linear category that consists of a point, whose endomorphism algebra is
`E`, and of a zero object. -/
inductive PointZero (R E : Type u) : Type u
  /-- The point. -/
  | point
  /-- The zero object. -/
  | zero

variable {R E : Type u} [CommRing R] [Ring E] [Algebra R E]

namespace PointZero

/-- The morphisms between two objects: all of `E` at the point, and zero elsewhere. -/
def homs : PointZero R E → PointZero R E → Submodule R E
  | point, point => ⊤
  | _, _ => ⊥

/-- There are no morphisms out of the zero object but zero. -/
theorem eq_zero_of_mem_left {X : PointZero R E} {f : E} (hf : f ∈ homs zero X) : f = 0 := by
  cases X <;> exact (Submodule.mem_bot R).1 hf

/-- There are no morphisms to the zero object but zero. -/
theorem eq_zero_of_mem_right {X : PointZero R E} {f : E} (hf : f ∈ homs X zero) : f = 0 := by
  cases X <;> exact (Submodule.mem_bot R).1 hf

/-- The identity of an object, as an element of `E`. -/
def unit : PointZero R E → E
  | point => 1
  | zero => 0

/-- The identity of an object is a morphism. -/
theorem unit_mem (X : PointZero R E) : unit X ∈ homs X X := by
  cases X
  · exact Submodule.mem_top
  · exact Submodule.zero_mem _

/-- The product of two morphisms is a morphism. -/
theorem mul_mem {X Y Z : PointZero R E} {f g : E} (hf : f ∈ homs X Y) (hg : g ∈ homs Y Z) :
    g * f ∈ homs X Z := by
  cases X
  · cases Z
    · exact Submodule.mem_top
    · simp [eq_zero_of_mem_right hg]
  · simp [eq_zero_of_mem_left hf]

/-- The identity of the source is neutral on the right. -/
theorem mul_unit {X Y : PointZero R E} {f : E} (hf : f ∈ homs X Y) : f * unit X = f := by
  cases X
  · exact mul_one f
  · simp [eq_zero_of_mem_left hf]

/-- The identity of the target is neutral on the left. -/
theorem unit_mul {X Y : PointZero R E} {f : E} (hf : f ∈ homs X Y) : unit Y * f = f := by
  cases Y
  · exact one_mul f
  · simp [eq_zero_of_mem_right hf]

/-- Morphisms are composed as elements of `E`, the later factor on the left. -/
instance : Category (PointZero R E) where
  Hom X Y := homs X Y
  id X := ⟨unit X, unit_mem X⟩
  comp f g := ⟨g.1 * f.1, mul_mem f.2 g.2⟩
  id_comp f := Subtype.ext (mul_unit f.2)
  comp_id f := Subtype.ext (unit_mul f.2)
  assoc f g h := Subtype.ext (mul_assoc h.1 g.1 f.1).symm

/-- Morphisms are added as elements of `E`. -/
instance : Preadditive (PointZero R E) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homs X Y))
  add_comp _ _ _ f f' g := Subtype.ext (mul_add g.1 f.1 f'.1)
  comp_add _ _ _ f g g' := Subtype.ext (add_mul g.1 g'.1 f.1)

/-- Scalars multiply morphisms as elements of `E`. -/
instance : Linear R (PointZero R E) where
  homModule X Y := inferInstanceAs (Module R (homs X Y))
  smul_comp _ _ _ r f g := Subtype.ext (mul_smul_comm r g.1 f.1)
  comp_smul _ _ _ f r g := Subtype.ext (smul_mul_assoc r g.1 f.1)

/-- The zero object is initial. -/
theorem hom_eq (X : PointZero R E) (f g : zero ⟶ X) : f = g :=
  Subtype.ext ((eq_zero_of_mem_left f.2).trans (eq_zero_of_mem_left g.2).symm)

/-- The differential graded structure: everything has degree zero. -/
instance : ChainDGCategory R (PointZero R E) where
  homDeg X Y := degZero R (homs X Y)
  decomposition X Y := degZeroDecomposition R (homs X Y)
  d _ _ := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  id_mem _ := mem_degZero.2 (.inl rfl)
  comp_mem {X Y Z _ _ _ _} hf hg := map₂_mem_degZero (Linear.comp (S := R) X Y Z) hf hg
  d_comp f g := fun _ => by simp

/-- The tensor product of any two objects is the zero object. -/
instance : DGSymmetricMonoidalCategory R (PointZero R E) where
  tensorObj _ _ := zero
  tensorHom := 0
  tensorHom_mem _ _ := zero_mem _
  d_tensorHom _ _ := hom_eq _ _ _
  tensorHom_id _ _ := hom_eq _ _ _
  tensorHom_comp _ _ := fun _ _ => hom_eq _ _ _
  associator _ _ _ := Iso.refl _
  associator_mem _ _ _ := ⟨mem_degZero.2 (.inl rfl), rfl⟩
  associator_naturality _ _ _ := hom_eq _ _ _
  braiding _ _ := Iso.refl _
  braiding_mem _ _ := ⟨mem_degZero.2 (.inl rfl), rfl⟩
  braiding_naturality _ _ := hom_eq _ _ _
  pentagon _ _ _ _ := hom_eq _ _ _
  hexagon _ _ _ := hom_eq _ _ _
  symmetry _ _ := hom_eq _ _ _

end PointZero

section OfModule

variable (M : Canon.RightModule (ModuleCat.of R E))

/-- The part of a module at an object: everything at the point, and zero at the zero object. -/
def part : PointZero R E → Submodule R M.X
  | .point => ⊤
  | .zero => ⊥

/-- The action of an algebra on a right module, as a bilinear map. -/
def action : E →ₗ[R] M.X →ₗ[R] M.X := (TensorProduct.curry M.act.hom).flip

/-- The unit of the algebra acts as the identity. -/
theorem action_one (x : M.X) : action M 1 x = x := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom M.act_one) (x ⊗ₜ[R] (1 : R))
  have h' : action M (algebraMap R E 1) x = (1 : R) • x := h
  rwa [map_one, one_smul] at h'

/-- Acting by a product is acting by the left factor and then by the right one. -/
theorem action_mul (f g : E) (x : M.X) : action M (g * f) x = action M f (action M g x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom M.act_mul) (x ⊗ₜ[R] g ⊗ₜ[R] f)

/-- Morphisms act from the part of their target to the part of their source. -/
theorem action_mem {a a' : PointZero R E} (φ : PointZero.homs a a') (x : part M a') :
    action M φ.1 x.1 ∈ part M a := by
  cases a
  · exact Submodule.mem_top
  · rw [PointZero.eq_zero_of_mem_left φ.2, map_zero]
    exact zero_mem _

/-- The action on the parts of a module. -/
def partAction (a a' : PointZero R E) :
    PointZero.homs a a' →ₗ[R] part M a' →ₗ[R] part M a :=
  LinearMap.mk₂ R (fun φ x => ⟨action M φ.1 x.1, action_mem M φ x⟩)
    (fun φ ψ x => Subtype.ext (by simp)) (fun r φ x => Subtype.ext (by simp))
    (fun φ x y => Subtype.ext (by simp)) (fun r φ x => Subtype.ext (by simp))

/-- The part of a module at the zero object is zero. -/
theorem eq_zero_of_part_zero (x : part M .zero) : x = 0 :=
  Subtype.ext ((Submodule.mem_bot R).1 x.2)

/-- A right module over an algebra, as a right module of the dg category of a point and a zero
object. -/
def ofModule : DGSymmetricMonoidalCategory.RightModule.{u, u, u, u} R (PointZero R E) where
  obj a := ModuleCat.of R (part M a)
  deg a := degZero R (part M a)
  decomposition a := degZeroDecomposition R _
  d _ := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  act {a a'} := partAction M a a'
  act_mem {a a' p q φ x} hφ hx := map₂_mem_degZero (partAction M a a') hφ hx
  d_act {a a' q} φ x := fun _ => by
    change 0 = partAction M a a' φ 0 + q.negOnePow • partAction M a a' 0 x
    simp
  act_id {a} x := by
    cases a
    · exact Subtype.ext (action_one M x.1)
    · exact (eq_zero_of_part_zero M _).trans (eq_zero_of_part_zero M _).symm
  act_comp φ ψ x := Subtype.ext (action_mul M φ.1 ψ.1 x.1)
  μ _ _ := 0
  μ_mem _ _ := zero_mem _
  d_μ _ _ := by simp
  μ_act _ _ _ _ := by simp
  μ_assoc _ _ _ := by simp
  μ_braiding _ _ := by simp

end OfModule

/-- A morphism of right modules on the parts of the modules. -/
def partMap {M N : Canon.RightModule (ModuleCat.of R E)} (f : M ⟶ N) (a : PointZero R E) :
    part M a →ₗ[R] part N a :=
  f.hom.hom.restrict fun x hx => by
    cases a
    · exact Submodule.mem_top
    · rw [(Submodule.mem_bot R).1 hx, map_zero]
      exact zero_mem _

/-- A morphism of right modules commutes with the action of each element. -/
theorem map_action {M N : Canon.RightModule (ModuleCat.of R E)} (f : M ⟶ N) (r : E) (x : M.X) :
    f.hom (action M r x) = action N r (f.hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom f.act_hom) (x ⊗ₜ[R] r)

/-- Right modules over an algebra are right modules of the dg category of a point and a zero
object. -/
def dgFunctor : Canon.RightModule (ModuleCat.of R E) ⥤
    DGSymmetricMonoidalCategory.RightModule.{u, u, u, u} R (PointZero R E) where
  obj := ofModule
  map f :=
    { app := partMap f
      app_mem := map_mem_degZero _
      d_app _ := map_zero _
      app_act φ x := Subtype.ext (map_action f φ.1 x.1)
      app_μ _ _ := map_zero _ }

/-- A morphism of right `E`-modules is determined by its value on the point. -/
instance : (dgFunctor (R := R) (E := E)).Faithful where
  map_injective {M _ f g} h := Canon.RightModule.hom_ext f g <| ModuleCat.hom_ext <|
    LinearMap.ext fun x =>
      congrArg Subtype.val (LinearMap.congr_fun (congrFun (congrArg
        DGSymmetricMonoidalCategory.RightModule.Hom.app h) .point)
          (⟨x, Submodule.mem_top⟩ : part M .point))

/-- Every morphism of the right modules of the dg category comes from one of right `E`-modules. -/
instance : (dgFunctor (R := R) (E := E)).Full where
  map_surjective {M N} φ := by
    let f : M.X ⟶ N.X := ModuleCat.ofHom <| (part N .point).subtype ∘ₗ φ.app .point ∘ₗ
      LinearMap.id.codRestrict (part M .point) fun _ => Submodule.mem_top
    refine ⟨⟨f, ?_⟩, ?_⟩
    · refine ModuleCat.MonoidalCategory.tensor_ext fun x r => ?_
      exact congrArg Subtype.val (φ.app_act (a := .point) (a' := .point)
        (⟨r, Submodule.mem_top⟩ : PointZero.homs (R := R) .point .point)
        (⟨x, Submodule.mem_top⟩ : part M .point))
    · refine DGSymmetricMonoidalCategory.RightModule.Hom.ext
        (funext fun a => LinearMap.ext fun x => ?_)
      cases a
      · rfl
      · exact (eq_zero_of_part_zero N _).trans (eq_zero_of_part_zero N _).symm

/-- **The two notions of morphism agree for an algebra**: `Canon.RightModule.Hom` is
`CategoryTheory.DGSymmetricMonoidalCategory.RightModule.Hom` for the right modules that `dgFunctor`
assigns to two right `E`-modules. -/
def dgHomEquiv (M N : Canon.RightModule (ModuleCat.of R E)) : Canon.RightModule.Hom M N ≃
    DGSymmetricMonoidalCategory.RightModule.Hom (dgFunctor.obj M) (dgFunctor.obj N) :=
  (Functor.FullyFaithful.ofFullyFaithful dgFunctor).homEquiv

section EssImage

open PointZero

variable (R) in
/-- Elements of the algebra as endomorphisms of the point. -/
def ofAlgebra : E →ₗ[R] ((point : PointZero R E) ⟶ point) :=
  LinearMap.id.codRestrict (homs point point) fun _ => Submodule.mem_top

variable (P : DGSymmetricMonoidalCategory.RightModule.{u, u, u, u} R (PointZero R E))

/-- The value at the point of a right module, as a right module over the algebra. -/
def atPoint : Canon.RightModule (ModuleCat.of R E) where
  X := P.obj point
  act := ModuleCat.ofHom <| TensorProduct.lift (P.act ∘ₗ ofAlgebra R).flip
  act_one := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun x r => ?_
    change P.act (ofAlgebra R (algebraMap R E r)) x = r • x
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, LinearMap.smul_apply]
    exact congrArg (r • ·) (P.act_id x)
  act_mul := ModuleCat.MonoidalCategory.tensor_ext₃' fun x g f =>
    P.act_comp (ofAlgebra R f) (ofAlgebra R g) x

/-- The value of a right module at the zero object is zero. -/
theorem eq_zero_of_zero (x : P.obj zero) : x = 0 := by
  rw [← P.act_id x, PointZero.hom_eq _ (𝟙 zero) 0, map_zero, LinearMap.zero_apply]

/-- A right module in degree zero is determined by its value at the point. -/
def toModule (a : PointZero R E) : part (atPoint P) a →ₗ[R] P.obj a :=
  match a with
  | point => (part (atPoint P) point).subtype
  | zero => 0

/-- A right module in degree zero is determined by its value at the point. -/
def fromModule (a : PointZero R E) : P.obj a →ₗ[R] part (atPoint P) a :=
  match a with
  | point => LinearMap.id.codRestrict (part (atPoint P) point) fun _ => Submodule.mem_top
  | zero => 0

variable {P} in
/-- A right module that is isomorphic to one in degree zero is in degree zero. -/
theorem mem_deg_of_iso {Q : DGSymmetricMonoidalCategory.RightModule.{u, u, u, u} R (PointZero R E)}
    (e : Q ≅ P) (h : ∀ y : Q.obj point, y ∈ Q.deg point 0) (x : P.obj point) :
    x ∈ P.deg point 0 := by
  have hx : e.hom.app point (e.inv.app point x) = x :=
    LinearMap.congr_fun (congrFun (congrArg DGSymmetricMonoidalCategory.RightModule.Hom.app
      e.inv_hom_id) point) x
  rw [← hx]
  exact e.hom.app_mem (h _)

variable {P}

/-- In a right module with everything in degree zero, only zero has another degree. -/
theorem eq_zero_of_mem_deg (h : ∀ x : P.obj point, x ∈ P.deg point 0) {n : ℤ} (hn : n ≠ 0)
    {x : P.obj point} (hx : x ∈ P.deg point n) : x = 0 := by
  let _ := P.decomposition point
  rw [← DirectSum.decompose_of_mem_same (P.deg point) (h x)]
  exact DirectSum.decompose_of_mem_ne (P.deg point) hx hn

/-- A right module in degree zero has zero differential. -/
theorem d_eq_zero (h : ∀ x : P.obj point, x ∈ P.deg point 0) (x : P.obj point) :
    P.d point x = 0 :=
  eq_zero_of_mem_deg h (by decide) (P.d_mem (h x))

/-- The right module that comes from the value at the point, for a right module in degree zero. -/
def toModuleHom (h : ∀ x : P.obj point, x ∈ P.deg point 0) : ofModule (atPoint P) ⟶ P where
  app := toModule P
  app_mem {a n x} hx := by
    rcases mem_degZero.1 hx with rfl | rfl
    · cases a
      · exact h _
      · exact zero_mem _
    · exact (map_zero (toModule P a)).symm ▸ zero_mem _
  d_app {a} x := by
    refine (map_zero (toModule P a)).trans ?_
    cases a
    · exact (d_eq_zero h _).symm
    · exact (eq_zero_of_zero P _).symm
  app_act {a a'} φ x := by
    cases a
    · cases a'
      · rfl
      · rw [eq_zero_of_part_zero _ x]
        exact ((congrArg _ (map_zero _)).trans (map_zero _)).trans (map_zero _).symm
    · exact (eq_zero_of_zero P _).trans (eq_zero_of_zero P _).symm
  app_μ _ _ := (eq_zero_of_zero P _).trans (eq_zero_of_zero P _).symm

/-- The inverse of `toModuleHom`. -/
def fromModuleHom (h : ∀ x : P.obj point, x ∈ P.deg point 0) : P ⟶ ofModule (atPoint P) where
  app := fromModule P
  app_mem {a n x} hx := by
    cases a
    · rcases eq_or_ne n 0 with rfl | hn
      · exact mem_degZero_zero (M := part (atPoint P) point) _
      · rw [eq_zero_of_mem_deg h hn hx]
        exact zero_mem _
    · exact zero_mem _
  d_app {a} x := by
    cases a
    · exact (congrArg _ (d_eq_zero h _)).trans (map_zero _)
    · rfl
  app_act {a a'} φ x := by
    cases a
    · cases a'
      · rfl
      · rw [eq_zero_of_zero P x]
        exact ((congrArg _ (map_zero _)).trans (map_zero _)).trans (map_zero _).symm
    · exact (eq_zero_of_part_zero _ _).trans (eq_zero_of_part_zero _ _).symm
  app_μ _ _ := (eq_zero_of_part_zero _ _).trans (eq_zero_of_part_zero _ _).symm

/-- **Exactly the right modules in degree zero come from right modules over the algebra.** -/
theorem essImage_dgFunctor_iff :
    dgFunctor.essImage P ↔ ∀ x : P.obj point, x ∈ P.deg point 0 := by
  constructor
  · rintro ⟨M, ⟨e⟩⟩
    exact mem_deg_of_iso e (mem_degZero_zero (M := part M point))
  · intro h
    refine ⟨atPoint P, ⟨⟨toModuleHom h, fromModuleHom h, ?_, ?_⟩⟩⟩ <;>
      refine DGSymmetricMonoidalCategory.RightModule.Hom.ext
        (funext fun a => LinearMap.ext fun x => ?_) <;>
      cases a
    · rfl
    · exact (eq_zero_of_part_zero _ _).trans (eq_zero_of_part_zero _ _).symm
    · rfl
    · exact (eq_zero_of_zero P _).trans (eq_zero_of_zero P _).symm

end EssImage

section Example

open ChainFactorization.OnePoint

/-- The rational numbers as a right module of the dg category with one object and endomorphisms
`ℚ`, paired by multiplication. -/
def regularRight :
    DGSymmetricMonoidalCategory.RightModule.{0, 0, 0, 0} ℚ ChainFactorization.OnePoint where
  obj _ := ModuleCat.of ℚ ℚ
  deg _ := deg
  decomposition _ := decomposition
  d _ := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  act := mul
  act_mem hf hm := mul_mem hf hm
  d_act {_ _ q} f m := fun _ =>
    (show ∀ f g : ℚ, (0 : ℚ) = f * 0 + q.negOnePow • (0 * g) from fun f g => by simp) f m
  act_id m := one_mul (m : ℚ)
  act_comp f g m := (show ∀ a b c : ℚ, a * b * c = a * (b * c) from mul_assoc) f g m
  μ _ _ := TensorProduct.lift mul
  μ_mem hm hm' := mul_mem hm hm'
  d_μ _ _ := by simp
  μ_act := by
    intro _ _ _ _ p q f g m m' hf _
    exact (show ∀ f g m m' : ℚ, f ∈ deg p → f * m * (g * m') =
      (p * q).negOnePow • (f * g * (m * m')) from fun f g m m' h => by
        rw [show f * g * (m * m') = f * (g * m * m') by ring, sign_smul h]; ring) f g m m' hf
  μ_assoc m m' m'' :=
    (show ∀ a b c : ℚ, 1 * (a * (b * c)) = a * b * c from fun a b c => by ring) m m' m''
  μ_braiding := by
    intro _ _ p q m m' hm _
    exact (show ∀ a b : ℚ, a ∈ deg p → 1 * (b * a) = (p * q).negOnePow • (a * b) from
      fun a b h => by rw [one_mul, mul_comm b, sign_smul h]) m m' hm

/-- **The two notions of morphism differ where there is a pairing.** Multiplication by two is a
morphism of right modules over the endomorphism algebra `ℚ`, but it does not respect the product of
`ℚ`, so it is not a morphism of right modules of the dg symmetric monoidal category. -/
theorem exists_forall_map_atObject_ne :
    ∃ f : (atObject .pt).obj regularRight ⟶ (atObject .pt).obj regularRight,
      ∀ φ : regularRight ⟶ regularRight, (atObject .pt).map φ ≠ f := by
  refine ⟨⟨ModuleCat.ofHom (LinearMap.mulLeft ℚ (2 : ℚ)), ?_⟩, fun φ h => ?_⟩
  · refine ModuleCat.MonoidalCategory.tensor_ext fun x f => ?_
    exact (show ∀ a b : ℚ, 2 * (a * b) = a * (2 * b) from fun a b => by ring) f x
  · let g : ℚ → ℚ := φ.app .pt
    have h₁ (x : ℚ) : g x = 2 * x :=
      LinearMap.congr_fun (congrArg (fun g => ModuleCat.Hom.hom (Canon.RightModule.Hom.hom g)) h) x
    have h₂ : g (1 * 1) = g 1 * g 1 := φ.app_μ (a := .pt) (a' := .pt) (1 : ℚ) (1 : ℚ)
    rw [h₁, h₁] at h₂
    norm_num at h₂

end Example

end Published.Links.RightModule
