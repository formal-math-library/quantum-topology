import Canon.Lemmas.GeometricCanonicalBasis.Generation.Basis
import Canon.Lemmas.GeometricCanonicalBasis.Linear
import Canon.Lemmas.GeometricCanonicalBasis.PullbackExact

/-!
# Coordinates with respect to a local basis

Let `F` be a sheaf of `ℚ̄_ℓ`-modules on a scheme `X` and `e` a local basis of `F` over a weakly
étale scheme `V₀` over `X`. A section of `F` over a weakly étale scheme `V` with a morphism to `V₀`
is determined by the values of its coordinates at the points of `V`.

## Main definitions

* `IsLocalBasis.coord`: the coordinates of a section with respect to a local basis.
* `IsLocalBasis.value`: the values of the coordinates at a point.
-/

universe v u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

section

variable {C : Type (v + 1)} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{v + 1}} {M : SheafOfModules.{v + 1} R} {I : Type*} [Fintype I] {V₀ : C}
  {e : I → M.val.obj (op V₀)}

/-- The coordinates of a section with respect to a local basis. -/
noncomputable def IsLocalBasis.coord (he : IsLocalBasis e) {V : C} (g : V ⟶ V₀)
    (s : M.val.obj (op V)) : I → R.obj.obj (op V) :=
  ((isLocalBasis_iff.1 he g).2 s).choose

variable (he : IsLocalBasis e) {V W : C} (g : V ⟶ V₀)

/-- A section is the combination of the basis with its coordinates. -/
theorem IsLocalBasis.sum_coord (s : M.val.obj (op V)) :
    ∑ i, he.coord g s i • restrictHom M g (e i) = s :=
  ((isLocalBasis_iff.1 he g).2 s).choose_spec

/-- The coordinates are the only coefficients of a section. -/
theorem IsLocalBasis.coord_eq {s : M.val.obj (op V)} {a : I → R.obj.obj (op V)}
    (h : ∑ i, a i • restrictHom M g (e i) = s) : he.coord g s = a :=
  (isLocalBasis_iff.1 he g).1 ((he.sum_coord g s).trans h.symm)

/-- The coordinates of a sum. -/
theorem IsLocalBasis.coord_add (s t : M.val.obj (op V)) :
    he.coord g (s + t) = he.coord g s + he.coord g t :=
  he.coord_eq g (by simp [add_smul, Finset.sum_add_distrib, he.sum_coord])

/-- The coordinates of a multiple. -/
theorem IsLocalBasis.coord_smul (r : R.obj.obj (op V)) (s : M.val.obj (op V)) :
    he.coord g (r • s) = r • he.coord g s :=
  he.coord_eq g (by simp [mul_smul, ← Finset.smul_sum, he.sum_coord])

/-- The coordinates of a restriction are the restrictions of the coordinates. -/
theorem IsLocalBasis.coord_restrict (k : W ⟶ V) (s : M.val.obj (op V)) (i : I) :
    he.coord (k ≫ g) (restrictHom M k s) i = R.obj.map k.op (he.coord g s i) := by
  refine congrFun (he.coord_eq (k ≫ g) (a := fun i ↦ R.obj.map k.op (he.coord g s i)) ?_) i
  rw [← he.sum_coord g s, restrictHom_sum_smul]
  simp [he.sum_coord]

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

/-- The constant functions, as sections of the constant sheaf of rings. -/
noncomputable abbrev coefficientConst (V : X.ProEt) (a : PadicAlgCl ℓ) :
    (coefficientSheaf ℓ X).obj.obj (op V) :=
  constantSection ℓ (op V) a

/-- The values of a section of the constant sheaf of rings depend continuously on the point. -/
theorem continuous_coefficientValue {V : X.ProEt} (s : (coefficientSheaf ℓ X).obj.obj (op V)) :
    Continuous (coefficientValue s) :=
  s.down.1.continuous

/-- The structure morphism of a weakly étale scheme, as a morphism of the pro-étale site. -/
noncomputable def proEtToTop (V : X.ProEt) : V ⟶ .mk (𝟙 X) :=
  MorphismProperty.Over.homMk V.hom (Category.comp_id _)

/-- There is only one morphism to the scheme itself on its pro-étale site. -/
theorem proEtToTop_unique {V : X.ProEt} (f g : V ⟶ .mk (𝟙 X)) : f = g :=
  MorphismProperty.Over.Hom.ext
    ((Category.comp_id _).symm.trans ((Over.w f.hom).trans ((Over.w g.hom).symm.trans
      (Category.comp_id _))))

variable {F : AdicSheaf ℓ X} {I : Type*} [Fintype I] {V₀ : X.ProEt} {e : I → F.val.obj (op V₀)}
  (he : IsLocalBasis e)

/-- The values at a point of the coordinates of a section. -/
noncomputable def IsLocalBasis.value {V : X.ProEt} (g : V ⟶ V₀) (x : V.left)
    (s : F.val.obj (op V)) : I → PadicAlgCl ℓ :=
  fun i ↦ coefficientValue (he.coord g s i) x

section

variable {V W : X.ProEt} (g : V ⟶ V₀) (x : V.left)

/-- The values of the coordinates of a sum. -/
theorem IsLocalBasis.value_add (s t : F.val.obj (op V)) :
    he.value g x (s + t) = he.value g x s + he.value g x t :=
  funext fun i ↦ congrArg (fun a : I → (coefficientSheaf ℓ X).obj.obj (op V) ↦
    coefficientValue (a i) x) (he.coord_add g s t)

/-- The values of the coordinates of a difference. -/
theorem IsLocalBasis.value_sub (s t : F.val.obj (op V)) :
    he.value g x (s - t) = he.value g x s - he.value g x t :=
  eq_sub_of_add_eq ((he.value_add g x _ t).symm.trans (congrArg _ (sub_add_cancel s t)))

/-- The coordinates of the zero section have the value zero. -/
theorem IsLocalBasis.value_zero : he.value g x (0 : F.val.obj (op V)) = 0 := by
  simpa using he.value_add g x (0 : F.val.obj (op V)) 0

/-- The values of the coordinates of a multiple. -/
theorem IsLocalBasis.value_smul (r : (coefficientSheaf ℓ X).obj.obj (op V))
    (s : F.val.obj (op V)) : he.value g x (r • s) = coefficientValue r x • he.value g x s :=
  funext fun i ↦ congrArg (fun a : I → (coefficientSheaf ℓ X).obj.obj (op V) ↦
    coefficientValue (a i) x) (he.coord_smul g r s)

/-- The coordinates of a restriction take the values of the coordinates at the image of the point.
-/
theorem IsLocalBasis.value_restrict (k : W ⟶ V) (x : W.left) (s : F.val.obj (op V)) :
    he.value (k ≫ g) x (restrictHom F k s) = he.value g (k.left x) s :=
  funext fun i ↦ by
    rw [IsLocalBasis.value, he.coord_restrict]
    rfl

/-- The coordinates of the members of the basis. -/
theorem IsLocalBasis.value_basis [DecidableEq I] (i : I) :
    he.value g x (restrictHom F g (e i)) = Pi.single i 1 := by
  have h : he.coord g (restrictHom F g (e i)) = Pi.single i 1 :=
    he.coord_eq _ (by simp [Pi.single_apply, ite_smul])
  refine funext fun j ↦ (congrArg (fun a : I → (coefficientSheaf ℓ X).obj.obj (op V) ↦
    coefficientValue (a j) x) h).trans ?_
  obtain rfl | hij := eq_or_ne j i
  · rw [Pi.single_eq_same, Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij]
    rfl

variable {x} in
/-- The coordinates take the same values at a point and at its specialisations. -/
theorem IsLocalBasis.value_eq_of_specializes {y : V.left} (h : x ⤳ y) (s : F.val.obj (op V)) :
    he.value g x s = he.value g y s :=
  funext fun _ ↦ (h.map (continuous_coefficientValue _)).eq

/-- A section is determined by the values of its coordinates. -/
theorem IsLocalBasis.eq_of_value {s t : F.val.obj (op V)}
    (h : ∀ x, he.value g x s = he.value g x t) : s = t := by
  have h' : he.coord g s = he.coord g t :=
    funext fun i ↦ coefficientSection_ext fun x ↦ congrFun (h x) i
  rw [← he.sum_coord g s, h', he.sum_coord]

end

/-- The values of a restriction, for a basis on the whole scheme. -/
theorem IsLocalBasis.value_proEtToTop_restrict {e : I → F.val.obj (op (.mk (𝟙 X)))}
    (he : IsLocalBasis e) {V W : X.ProEt} (k : W ⟶ V) (x : W.left) (s : F.val.obj (op V)) :
    he.value (proEtToTop W) x (restrictHom F k s) = he.value (proEtToTop V) (k.left x) s := by
  rw [proEtToTop_unique (proEtToTop W) (k ≫ proEtToTop V), he.value_restrict]

end ComparisonTheorems.GeometricCanonicalBasis
