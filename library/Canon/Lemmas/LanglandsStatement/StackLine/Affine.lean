import Canon.LanglandsStatement.StackLine.Tensor

/-!
# Lines on affine schemes

A line on the affine scheme of an algebra `A` is an invertible `A`-module `M`: its value at a point
over an algebra `R` is `R ⊗_A M`.  The inverse image along a map of affine schemes is the extension
of scalars.

* `LanglandsStatement.StackLine.bijective_compare`: the values of a line along a morphism of points.
* `LanglandsStatement.StackLine.affineLine`: the line of an invertible module.
* `LanglandsStatement.StackLine.nonempty_affineLine_iso`: every line on an affine scheme is one.
* `LanglandsStatement.StackLine.nonempty_pullback_affineLine_iso`: its inverse images.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct Opposite ChangeOfRings

namespace LanglandsStatement.StackLine

open DerivedGeometry

/-- An extension of scalars of an invertible module is invertible. -/
instance invertible_extendScalars {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (M : ModuleCat.{u} R) [Module.Invertible R M] :
    Module.Invertible S ((ModuleCat.extendScalars f).obj M) :=
  letI := f.toAlgebra
  inferInstanceAs (Module.Invertible S (S ⊗[R] M))

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}

/-- The map of a line along a morphism of points, from the extension of scalars. -/
def compare (L : StackLine X) {a b : X.obj} (φ : a ⟶ b) :
    (ModuleCat.extendScalars (X.p.map φ).hom.toRingHom).obj (L.module a) ⟶ L.module b :=
  ((ModuleCat.extendRestrictScalarsAdj (X.p.map φ).hom.toRingHom).homEquiv _ _).symm
    (ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (X.p.map φ).hom.toRingHom).obj (L.module b))
      { toFun := L.map φ
        map_add' := map_add _
        map_smul' := L.map_smul φ })

theorem compare_tmul (L : StackLine X) {a b : X.obj} (φ : a ⟶ b) (s : X.p.obj b)
    (x : L.module a) :
    L.compare φ (s ⊗ₜ[X.p.obj a, (X.p.map φ).hom.toRingHom] x) = s • L.map φ x :=
  rfl

/-- **The value of a line at a point pushed forward along a map of algebras** is the extension of
scalars of its value at the point. -/
theorem bijective_compare (L : StackLine X) {a b : X.obj} (φ : a ⟶ b) :
    Function.Bijective (L.compare φ) := by
  refine Module.Invertible.bijective_of_surjective (f := (L.compare φ).hom)
    (LinearMap.range_eq_top.1 (top_unique ((L.span_range_map φ).symm.le.trans
      (Submodule.span_le.2 ?_))))
  rintro _ ⟨x, rfl⟩
  exact ⟨(1 : X.p.obj b) ⊗ₜ[X.p.obj a, (X.p.map φ).hom.toRingHom] x, one_smul _ _⟩

section Affine

variable {A B : CommAlgCat.{u} k}

/-- The affine scheme of an algebra. -/
abbrev affine (A : CommAlgCat.{u} k) : ClassicalPrestack k :=
  .ofFunctor (coyoneda.obj (op A))

/-- The map of affine schemes of a map of algebras. -/
abbrev affineMap (f : A ⟶ B) : (affine B).toBasedCategory ⥤ᵇ (affine A).toBasedCategory :=
  ClassicalPrestack.ofFunctorMap (coyoneda.map f.op)

/-- The value of the line of a module at a map of algebras. -/
abbrev affineValue {R : CommAlgCat.{u} k} (M : ModuleCat.{u} A) (f : A ⟶ R) : ModuleCat.{u} R :=
  (ModuleCat.extendScalars f.hom.toRingHom).obj M

/-- A pure tensor in such a value. -/
abbrev affineTmul {R : CommAlgCat.{u} k} {M : ModuleCat.{u} A} (f : A ⟶ R) (r : R) (m : M) :
    affineValue M f :=
  r ⊗ₜ[A, f.hom.toRingHom] m

/-- The induction on tensors in an extension of scalars. -/
theorem affineValue_induction {R : CommAlgCat.{u} k} {M : ModuleCat.{u} A} {f : A ⟶ R}
    {p : affineValue M f → Prop} (h0 : p 0) (h1 : ∀ (s : R) (m : M), p (affineTmul f s m))
    (h2 : ∀ x y, p x → p y → p (x + y)) (z : affineValue M f) : p z :=
  letI := f.hom.toRingHom.toAlgebra
  TensorProduct.induction_on (motive := p) z h0 h1 h2

section Map

variable (M : ModuleCat.{u} A) {R S T : CommAlgCat.{u} k} {f : A ⟶ R} {g : A ⟶ S} {h : A ⟶ T}
  (φ : R ⟶ S) (hφ : f ≫ φ = g)

/-- The map of the values of the line of a module. -/
def affineLineMap : affineValue M f →+ affineValue M g :=
  semilinearTensor (R := A) (S := A) (σ := RingHom.id A)
    (M := (ModuleCat.restrictScalars f.hom.toRingHom).obj (ModuleCat.of R R))
    (N := (ModuleCat.restrictScalars g.hom.toRingHom).obj (ModuleCat.of S S))
    (φ.hom : R →+ S)
    (fun r x => (map_mul φ.hom (f.hom r) (show R from x)).trans
      (congrArg (· * φ.hom (show R from x)) (DFunLike.congr_fun
        (congrArg CommAlgCat.Hom.hom hφ) r)))
    (AddMonoidHom.id M) (fun _ _ => rfl)

theorem affineLineMap_tmul (r : R) (m : M) :
    affineLineMap M φ hφ (affineTmul f r m) = affineTmul g (φ.hom r) m :=
  rfl

theorem affineLineMap_smul (r : R) (x : affineValue M f) :
    affineLineMap M φ hφ (r • x) = φ.hom r • affineLineMap M φ hφ x := by
  induction x using affineValue_induction with
  | h0 => simp only [smul_zero, map_zero]
  | h1 s m => exact congrArg (affineTmul g · m) (map_mul φ.hom r s)
  | h2 x y hx hy => simp only [smul_add, map_add, hx, hy]

theorem span_range_affineLineMap :
    Submodule.span S (Set.range (affineLineMap M φ hφ)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun y => ?_
  induction y using affineValue_induction with
  | h0 => exact Submodule.zero_mem _
  | h1 s m =>
    have h : affineTmul g s m = s • affineLineMap M φ hφ (affineTmul f 1 m) :=
      congrArg (affineTmul g · m) ((mul_one s).symm.trans (congrArg (s * ·) (map_one φ.hom).symm))
    exact h ▸ Submodule.smul_mem _ s (Submodule.subset_span ⟨_, rfl⟩)
  | h2 x y hx hy => exact Submodule.add_mem _ hx hy

theorem affineLineMap_id (x : affineValue M f) :
    affineLineMap M (𝟙 R) (Category.comp_id f) x = x := by
  induction x using affineValue_induction with
  | h0 => simp only [map_zero]
  | h1 s m => rfl
  | h2 x y hx hy => simp only [map_add, hx, hy]

theorem affineLineMap_comp (ψ : S ⟶ T) (hψ : g ≫ ψ = h) (hφψ : f ≫ φ ≫ ψ = h)
    (x : affineValue M f) :
    affineLineMap M (φ ≫ ψ) hφψ x = affineLineMap M ψ hψ (affineLineMap M φ hφ x) := by
  induction x using affineValue_induction with
  | h0 => simp only [map_zero]
  | h1 s m => rfl
  | h2 x y hx hy => simp only [map_add, hx, hy]

end Map

/-- The line of an invertible module on an affine scheme: `R ⊗_A M` at a point over `R`. -/
def affineLine (M : ModuleCat.{u} A) [Module.Invertible A M] : StackLine (affine A) where
  module a := affineValue M a.2
  invertible _ := inferInstance
  map ψ := affineLineMap M ψ.val ψ.2
  map_smul ψ := affineLineMap_smul M ψ.val ψ.2
  span_range_map ψ := span_range_affineLineMap M ψ.val ψ.2
  map_id _ := affineLineMap_id M
  map_comp φ ψ := affineLineMap_comp M φ.val φ.2 ψ.val ψ.2 (φ ≫ ψ).2

/-- The value of a line on an affine scheme at a map of algebras. -/
abbrev value (L : StackLine (affine A)) {R : CommAlgCat.{u} k} (f : A ⟶ R) : ModuleCat.{u} R :=
  L.module ⟨R, f⟩

instance (L : StackLine (affine A)) {R : CommAlgCat.{u} k} (f : A ⟶ R) :
    Module.Invertible R (L.value f) :=
  L.invertible ⟨R, f⟩

section Value

variable (L : StackLine (affine A)) {R S : CommAlgCat.{u} k} {f : A ⟶ R} {g : A ⟶ S} (φ : R ⟶ S)
  (hφ : f ≫ φ = g)

/-- The map of the values of a line on an affine scheme. -/
abbrev valueMap : L.value f →+ L.value g :=
  L.map (a := ⟨R, f⟩) (b := ⟨S, g⟩) ⟨φ, hφ⟩

variable (f) in
/-- The values of a line on an affine scheme are extensions of its module of sections. -/
def valueEquiv : affineValue (L.value (𝟙 A)) f ≃ₗ[R] L.value f :=
  .ofBijective (L.compare (a := ⟨A, 𝟙 A⟩) (b := ⟨R, f⟩) ⟨f, Category.id_comp f⟩).hom
    (L.bijective_compare _)

theorem valueEquiv_affineLineMap (x : affineValue (L.value (𝟙 A)) f) :
    L.valueEquiv g (affineLineMap _ φ hφ x) = L.valueMap φ hφ (L.valueEquiv f x) := by
  induction x using affineValue_induction with
  | h0 => simp only [map_zero]
  | h1 s m =>
    have h : L.valueMap g (Category.id_comp g) m =
        L.valueMap φ hφ (L.valueMap f (Category.id_comp f) m) := by
      subst hφ
      exact L.map_comp (a := ⟨A, 𝟙 A⟩) (b := ⟨R, f⟩) (c := ⟨S, f ≫ φ⟩) ⟨f, Category.id_comp f⟩
        ⟨φ, rfl⟩ m
    exact (congrArg (φ.hom s • ·) h).trans (L.map_smul (a := ⟨R, f⟩) (b := ⟨S, g⟩) ⟨φ, hφ⟩ s _).symm
  | h2 x y hx hy => simp only [map_add, hx, hy]

end Value

/-- **A line on an affine scheme is that of a module**, its value over the algebra itself. -/
theorem nonempty_affineLine_iso (L : StackLine (affine A)) :
    Nonempty ((affineLine (L.value (𝟙 A))).Iso L) :=
  ⟨{ app := fun a => L.valueEquiv a.2
     naturality := fun ψ => L.valueEquiv_affineLineMap ψ.val ψ.2 }⟩

/-- Extension of scalars in two steps. -/
def affineValueComp (M : ModuleCat.{u} A) {R : CommAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ R) :
    affineValue M (f ≫ g) ≃ₗ[R] affineValue (affineValue M f) g :=
  ((ModuleCat.extendScalarsComp f.hom.toRingHom g.hom.toRingHom).app M).toLinearEquiv

theorem affineValueComp_tmul (M : ModuleCat.{u} A) {R : CommAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ R)
    (r : R) (m : M) : affineValueComp M f g (affineTmul (f ≫ g) r m) =
      affineTmul g r (affineTmul f 1 m) := by
  have h : affineTmul (f ≫ g) r m = r • affineTmul (f ≫ g) 1 m :=
    congrArg (affineTmul (f ≫ g) · m) (mul_one r).symm
  refine (congrArg (affineValueComp M f g) h).trans ?_
  refine ((affineValueComp M f g).map_smul r _).trans ?_
  refine (congrArg (r • ·) (ModuleCat.extendScalarsComp_hom_app_one_tmul f.hom.toRingHom
    g.hom.toRingHom M m)).trans ?_
  exact congrArg (affineTmul g · (affineTmul f 1 m)) (mul_one r)

theorem affineValueComp_affineLineMap (M : ModuleCat.{u} A) {R S : CommAlgCat.{u} k} (f : A ⟶ B)
    {g : B ⟶ R} {h : B ⟶ S} (φ : R ⟶ S) (hφ : g ≫ φ = h) (hφ' : (f ≫ g) ≫ φ = f ≫ h)
    (x : affineValue M (f ≫ g)) :
    affineValueComp M f h (affineLineMap M φ hφ' x) =
      affineLineMap (affineValue M f) φ hφ (affineValueComp M f g x) := by
  induction x using affineValue_induction with
  | h0 => simp only [map_zero]
  | h1 s m =>
    exact (affineValueComp_tmul M f h (φ.hom s) m).trans
      (congrArg (affineLineMap (affineValue M f) φ hφ) (affineValueComp_tmul M f g s m)).symm
  | h2 x y hx hy => simp only [map_add, hx, hy]

/-- **The inverse image of the line of a module** along a map of affine schemes is the line of the
extension of scalars. -/
theorem nonempty_pullback_affineLine_iso (f : A ⟶ B) (M : ModuleCat.{u} A)
    [Module.Invertible A M] :
    Nonempty (((affineLine M).pullback (affineMap f)).Iso (affineLine (affineValue M f))) :=
  ⟨{ app := fun a => affineValueComp M f a.2
     naturality := fun ψ x => affineValueComp_affineLineMap M f ψ.val ψ.2
       ((affineMap f).map ψ).2 x }⟩

end Affine

end LanglandsStatement.StackLine

end
