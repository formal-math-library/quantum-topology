/-
A composite of derived tensor products through a cut resolution of the first bimodule.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.ProjectiveTensorExact
import Canon.Lemmas.FloerLinks.Webster.Moves.ResolutionExt
import Canon.Lemmas.FloerLinks.Webster.Moves.ResolutionFunctors
import Canon.Lemmas.FloerLinks.Webster.Moves.ResolvedComposite
import Canon.Lemmas.FloerLinks.Webster.Moves.TiltingTensor

/-!
# Derived tensor products through a resolution of the first bimodule

Let `X` and `Y` be bimodules of blocks and `W → X` an exact complex of bimodules in homological
degrees `0` to `t` whose terms have no higher `Tor` against `Y`, as a resolution cut at `t`. If
`W ⊗ Y` is exact outside degree `t` and its cycles there are a bimodule `P` shifted by `a`, then
the derived tensor product with `X` followed by that with `Y` is the one with `P` followed by the
shift `(a)[t]`.

## Main definitions

* `FloerLinks.Webster.shiftedTensorMap`: the transformation of tensor products of a map of
  bimodules that lowers degrees.

## Main results

* `FloerLinks.Webster.nonempty_derivedTensor_comp_shift_iso_of_resolution`
-/

universe u v

open CategoryTheory Limits ComplexShape MulOpposite
open RightGradedModuleCat RightGradedModuleCat.GradedBimodule

noncomputable section

namespace FloerLinks.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

set_option backward.isDefEq.respectTransparency false

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' l'' : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}
  {ls'' : Fin l'' → I → ℕ} {ν'' : Multiset I}

section Maps

variable {P P' : GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}

/-- A map of bimodules as a linear map of left modules. -/
def leftLinearOf (f : P ⟶ P') : P.carrier →ₗ[TensorProductAlgebra Q ls ν] P'.carrier :=
  { f.1 with map_smul' := f.2.1 }

variable [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
  [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P'.carrier)]

/-- A map of bimodules tensored with a module is the map of balanced tensor products. -/
theorem bimoduleTensorMap_apply (f : P ⟶ P') (M : Mod C Q D ls ν)
    (x : BalancedTensorProduct (TensorProductAlgebra Q ls ν) (asRightModule M).carrier P.carrier) :
    ((bimoduleTensorMap (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D)
      (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D) f).app M).hom.1 x =
      BalancedTensorProduct.map LinearMap.id (leftLinearOf f) x := by
  show tensorMapFun (asRightModule M) f x = _
  exact DFunLike.congr_fun (BalancedTensorProduct.addHom_ext
    (φ := tensorMapFun (asRightModule M) f)
    (ψ := BalancedTensorProduct.map LinearMap.id (leftLinearOf f)) fun _ _ => rfl) x

variable (Y : GradedBimodule (grading C Q D ls' ν') (grading C Q D ls'' ν'') ℤ)
  [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls' ν') Y.carrier)]

omit [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
  [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P'.carrier)]
  [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls' ν') Y.carrier)] in
/-- The map `f ⊗ Y` of bimodules is the map of balanced tensor products. -/
theorem leftLinearOf_tensorOver_apply (f : P ⟶ P')
    (x : BalancedTensorProduct (TensorProductAlgebra Q ls' ν') P.carrier Y.carrier) :
    leftLinearOf (((tensorOver (grading C Q D ls ν) (grading C Q D ls' ν')
        (grading C Q D ls'' ν'') ℤ).map f).app Y) x =
      BalancedTensorProduct.map (toRightHom f).1 LinearMap.id x :=
  DFunLike.congr_fun (BalancedTensorProduct.addHom_ext
    (φ := tensorOverFun f (𝟙 Y))
    (ψ := BalancedTensorProduct.map (toRightHom f).1 LinearMap.id) fun _ _ => rfl) x

variable [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν)
    (prodBimodule P Y).carrier)]
  [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) (prodBimodule P' Y).carrier)]

/-- The associativity of tensor products is natural in the first bimodule. -/
theorem tensorWithCompIso_naturality_left (f : P ⟶ P') (M : Mod C Q D ls ν) :
    (tensorWith Y).map ((bimoduleTensorMap (TensorProductAlgebra.flipHom Q ls)
        (unop_flipHom_mem C Q D) (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D)
          f).app M) ≫ (tensorWithCompIso P' Y).hom.app M =
      (tensorWithCompIso P Y).hom.app M ≫
        (bimoduleTensorMap (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D)
          (TensorProductAlgebra.flipHom Q ls'') (unop_flipHom_mem C Q D)
            (((tensorOver (grading C Q D ls ν) (grading C Q D ls' ν')
              (grading C Q D ls'' ν'') ℤ).map f).app Y)).app M :=
  tensor_hom_ext (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D)
    (TensorProductAlgebra.flipHom Q ls'') (unop_flipHom_mem C Q D) Y fun z y => by
      induction (show BalancedTensorProduct (TensorProductAlgebra Q ls ν)
          (asRightModule M).carrier P.carrier from z) using tmulHom_induction with
      | zero => simp only [map_zero, AddMonoidHom.zero_apply]
      | tmul m p => rfl
      | add a b ha hb => simp only [map_add, AddMonoidHom.add_apply, ha, hb]

end Maps

section Shifted

variable {P P' : GradedBimodule (grading C Q D ls ν) (grading C Q D ls'' ν'') ℤ}
  (a : ℤ) (ζ : P.carrier →ₗ[TensorProductAlgebra Q ls ν] P'.carrier)
  (hζ : ∀ (c : (TensorProductAlgebra Q ls'' ν'')ᵐᵒᵖ) x, ζ (c • x) = c • ζ x)
  (hdeg : ∀ n, ∀ x ∈ P.deg n, ζ x ∈ P'.deg (n - a))

include hζ in
/-- The map `M ⊗ ζ` commutes with the right action. -/
theorem map_id_rightAct (M : Mod C Q D ls ν) (c : (TensorProductAlgebra Q ls'' ν'')ᵐᵒᵖ)
    (x : BalancedTensorProduct (TensorProductAlgebra Q ls ν) (asRightModule M).carrier P.carrier) :
    BalancedTensorProduct.map LinearMap.id ζ (rightAct c x) =
      rightAct c (BalancedTensorProduct.map LinearMap.id ζ x) :=
  DFunLike.congr_fun (balanced_ext
    (f := (BalancedTensorProduct.map LinearMap.id ζ).comp (rightAct c))
    (g := (rightAct c).comp (BalancedTensorProduct.map LinearMap.id ζ))
    fun m p => congrArg (tmulHom m) (hζ c p)) x

include hdeg in
/-- The map `M ⊗ ζ` lowers degrees by `a`. -/
theorem map_id_mem_tensorDeg (M : Mod C Q D ls ν) {n : ℤ}
    {x : BalancedTensorProduct (TensorProductAlgebra Q ls ν) (asRightModule M).carrier P.carrier}
    (hx : x ∈ tensorDeg P (asRightModule M) (n - -a)) :
    BalancedTensorProduct.map LinearMap.id ζ x ∈ tensorDeg P' (asRightModule M) n := by
  let F := BalancedTensorProduct.map (LinearMap.id : (asRightModule M).carrier →ₗ[_] _) ζ
  induction hx using AddSubgroup.closure_induction with
  | mem x hmem =>
    obtain ⟨i, j, m, hm, p, hp, he, rfl⟩ := hmem
    exact AddSubgroup.subset_closure ⟨i, j - a, m, hm, ζ p, hdeg j p hp, by omega, rfl⟩
  | zero => exact (map_zero F).symm ▸ zero_mem _
  | add x y _ _ hx hy => exact (map_add F x y).symm ▸ add_mem hx hy
  | neg x _ hx => exact (map_neg F x).symm ▸ neg_mem hx

variable [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
  [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P'.carrier)]

/-- The transformation `M ⊗ P → M ⊗ P'` of a map of bimodules that lowers degrees by `a`, from
the shifted tensor product. -/
def shiftedTensorMap :
    tensorWith P ⋙ gradingShift C Q D ls'' ν'' (-a) ⟶ tensorWith P' where
  app M := ObjectProperty.homMk (GradedModuleCatB.ofLinearMap
    { toFun := fun x => BalancedTensorProduct.map LinearMap.id ζ x
      map_add' := fun x y => map_add _ x y
      map_smul' := fun c x => map_id_rightAct ζ hζ M _ x }
    fun _ _ hx => map_id_mem_tensorDeg a ζ hdeg M hx)
  naturality M N g := ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun x => by
    induction (show BalancedTensorProduct (TensorProductAlgebra Q ls ν)
        (asRightModule M).carrier P.carrier from x) using tmulHom_induction with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul m p => rfl
    | add y z hy hz => exact (map_add _ y z).trans ((congrArg₂ (· + ·) hy hz).trans
        (map_add _ y z).symm))

end Shifted

section Concentrated

variable {R : Type*} [Ring R] {K L : CochainComplex (ModuleCat R) ℤ}

/-- A map from a complex in degree `p` that identifies its module with the homology there, into a
complex exact elsewhere, is a quasi-isomorphism. -/
theorem quasiIso_of_concentrated (φ : K ⟶ L) (p : ℤ) (hK : ∀ i, i ≠ p → Subsingleton (K.X i))
    (hinj : ∀ i x y, i + 1 = p → φ.f p x = L.d i p y → x = 0)
    (hker : ∀ i q y, i + 1 = p → p + 1 = q → L.d p q y = 0 → ∃ x z, φ.f p x + L.d i p z = y)
    (hex : ∀ i n q y, n ≠ p → i + 1 = n → n + 1 = q → L.d n q y = 0 → ∃ z, L.d i n z = y) :
    QuasiIso φ := by
  rw [CochainComplex.quasiIso_iff_relativeBoundary]
  intro i n m o hi hn hm x y hx hxy
  have hd : ∀ z, K.d n m z = 0 := fun z => by
    by_cases h : n = p
    · have := hK m (by omega)
      exact Subsingleton.elim _ _
    · have := hK n h
      rw [Subsingleton.elim z 0, map_zero]
  have hx0 : x = 0 := by
    by_cases hmp : m = p
    · subst hmp
      exact hinj n x (-y) hn ((eq_neg_of_add_eq_zero_left hxy).trans (map_neg _ _).symm)
    · have := hK m hmp
      exact Subsingleton.elim _ _
  subst hx0
  rw [map_zero, zero_add] at hxy
  by_cases hnp : n = p
  · subst hnp
    obtain ⟨x', z, h⟩ := hker i m y hi hn hxy
    exact ⟨x', z, (hd x').trans neg_zero.symm, h⟩
  · obtain ⟨z, h⟩ := hex i n m y hnp hi hn hxy
    exact ⟨0, z, by rw [map_zero, neg_zero], by rw [map_zero, zero_add, h]⟩

end Concentrated

variable {X : GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
  {P : GradedBimodule (grading C Q D ls ν) (grading C Q D ls'' ν'') ℤ}
  (W : ChainComplex (GradedModuleCatB
    (Submodule.tensorGrading (grading C Q D ls ν) (grading C Q D ls' ν'))) ℤ)

/-- A term of a complex of bimodules of blocks. -/
abbrev termBimodule (q : ℤ) : GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ :=
  resBimodule (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D) W q

/-- A differential of a complex of bimodules of blocks. -/
abbrev termMap (i j : ℤ) : termBimodule W i ⟶ termBimodule W j :=
  resMap (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D) W i j

section Tensor

variable (Y : GradedBimodule (grading C Q D ls' ν') (grading C Q D ls'' ν'') ℤ)

/-- A differential of `W ⊗ Y`, as a linear map of left modules. -/
def tensorTermMap (i j : ℤ) : (prodBimodule (termBimodule W i) Y).carrier
    →ₗ[TensorProductAlgebra Q ls ν] (prodBimodule (termBimodule W j) Y).carrier :=
  leftLinearOf (((tensorOver (grading C Q D ls ν) (grading C Q D ls' ν')
    (grading C Q D ls'' ν'') ℤ).map (termMap W i j)).app Y)

/-- The differential of `W ⊗ Y` is the map of balanced tensor products. -/
theorem tensorTermMap_apply (i j : ℤ)
    (x : BalancedTensorProduct (TensorProductAlgebra Q ls' ν') (termBimodule W i).carrier
      Y.carrier) :
    tensorTermMap W Y i j x =
      BalancedTensorProduct.map (toRightHom (termMap W i j)).1 LinearMap.id x :=
  leftLinearOf_tensorOver_apply Y (termMap W i j) x

variable [∀ q, Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν)
    (termBimodule W q).carrier)]
  [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls' ν') Y.carrier)]
  [∀ q, Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν)
    (prodBimodule (termBimodule W q) Y).carrier)]

/-- The complex `(M ⊗ W) ⊗ Y`. -/
abbrev tensorTermComplex (M : Mod C Q D ls ν) : CochainComplex (Mod C Q D ls'' ν'') ℤ :=
  ((tensorWith Y).mapHomologicalComplex (up ℤ)).obj
    ((tensorComplexFunctor (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D)
      (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D) W).obj M)

/-- The elements of `(M ⊗ W) ⊗ Y` as elements of `M ⊗ (W ⊗ Y)`. -/
def assocTerm (M : Mod C Q D ls ν) (q : ℤ) (x : ((tensorTermComplex W Y M).X q).obj) :
    BalancedTensorProduct (TensorProductAlgebra Q ls ν) (asRightModule M).carrier
      (prodBimodule (termBimodule W (-q)) Y).carrier :=
  ((tensorWithCompIso (termBimodule W (-q)) Y).hom.app M).hom.1 x

/-- The reassociation is injective. -/
theorem assocTerm_injective (M : Mod C Q D ls ν) (q : ℤ) :
    Function.Injective (assocTerm W Y M q) := fun x x' h => by
  have e := fun z : ((tensorTermComplex W Y M).X q).obj =>
    congrArg (fun g : (tensorTermComplex W Y M).X q ⟶ _ => g.hom.1 z)
      ((tensorWithCompIso (termBimodule W (-q)) Y).hom_inv_id_app M)
  exact (e x).symm.trans
    ((congrArg ((tensorWithCompIso (termBimodule W (-q)) Y).inv.app M).hom.1 h).trans (e x'))

/-- The reassociation inverts the associativity. -/
theorem assocTerm_inv_apply (M : Mod C Q D ls ν) (q : ℤ)
    (z : BalancedTensorProduct (TensorProductAlgebra Q ls ν) (asRightModule M).carrier
      (prodBimodule (termBimodule W (-q)) Y).carrier) :
    assocTerm W Y M q (((tensorWithCompIso (termBimodule W (-q)) Y).inv.app M).hom.1 z) = z :=
  congrArg (fun g : (tensorWith (prodBimodule (termBimodule W (-q)) Y)).obj M ⟶ _ => g.hom.1 z)
    ((tensorWithCompIso (termBimodule W (-q)) Y).inv_hom_id_app M)

/-- The differential after reassociation. -/
theorem assocTerm_d (M : Mod C Q D ls ν) (i j : ℤ) (x : ((tensorTermComplex W Y M).X i).obj) :
    assocTerm W Y M j (((tensorTermComplex W Y M).d i j).hom.1 x) =
      BalancedTensorProduct.map LinearMap.id (tensorTermMap W Y (-i) (-j))
        (assocTerm W Y M i x) :=
  (congrArg (fun g : (tensorTermComplex W Y M).X i ⟶
      (tensorWith (prodBimodule (termBimodule W (-j)) Y)).obj M => g.hom.1 x)
    (tensorWithCompIso_naturality_left Y (termMap W (-i) (-j)) M)).trans
      (bimoduleTensorMap_apply
        (((tensorOver _ _ _ ℤ).map (termMap W (-i) (-j))).app Y) M _)

variable [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
  (t a : ℤ) (ζ : P.carrier →ₗ[TensorProductAlgebra Q ls ν]
    (prodBimodule (termBimodule W (- -t)) Y).carrier)
  (hζ : ∀ (c : (TensorProductAlgebra Q ls'' ν'')ᵐᵒᵖ) x, ζ (c • x) = c • ζ x)
  (hdeg : ∀ n, ∀ x ∈ P.deg n, ζ x ∈ (prodBimodule (termBimodule W (- -t)) Y).deg (n - a))
  (hcyc : ∀ j, - -t = j + 1 → ∀ x, tensorTermMap W Y (- -t) j (ζ x) = 0)

/-- The map of the shifted `M ⊗ P` to `(M ⊗ W) ⊗ Y` through the cycles. -/
def cyclesMap : tensorWith P ⋙ gradingShift C Q D ls'' ν'' (-a) ⟶
    tensorWith (termBimodule W (- -t)) ⋙ tensorWith Y :=
  shiftedTensorMap a ζ hζ hdeg ≫ (tensorWithCompIso (termBimodule W (- -t)) Y).inv

include hcyc in
/-- The map lands in the cycles. -/
theorem cyclesMap_comp_d (M : Mod C Q D ls ν) (j : ℤ) (hj : -t + 1 = j) :
    (cyclesMap W Y t a ζ hζ hdeg).app M ≫ (tensorTermComplex W Y M).d (-t) j = 0 := by
  refine ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun x =>
    assocTerm_injective W Y M j ?_)
  refine (assocTerm_d W Y M (-t) j _).trans ?_
  refine Eq.trans (congrArg (BalancedTensorProduct.map LinearMap.id _)
    (assocTerm_inv_apply W Y M (-t) _)) ?_
  show BalancedTensorProduct.map LinearMap.id (tensorTermMap W Y (- -t) (-j))
    (BalancedTensorProduct.map LinearMap.id ζ x) = _
  rw [BalancedTensorProduct.map_map, show tensorTermMap W Y (- -t) (-j) ∘ₗ ζ = 0 from
    LinearMap.ext fun e => hcyc (-j) (by omega) e]
  refine (DFunLike.congr_fun (BalancedTensorProduct.addHom_ext
    (φ := BalancedTensorProduct.map LinearMap.id (0 : P.carrier →ₗ[_] _)) (ψ := 0)
    fun m e => map_zero (BalancedTensorProduct.tmulHom _ _ _ m)) _).trans ?_
  exact (map_zero ((tensorWithCompIso (termBimodule W (-j)) Y).hom.app M).hom.1).symm

/-- The inclusion of the shifted `M ⊗ P` into `(M ⊗ W) ⊗ Y` through the cycles. -/
def cyclesInclusion : placedAt (tensorWith P ⋙ gradingShift C Q D ls'' ν'' (-a)) t ⟶
    tensorComplexFunctor (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D)
      (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D) W ⋙
        (tensorWith Y).mapHomologicalComplex (up ℤ) :=
  placedHom (cyclesMap W Y t a ζ hζ hdeg).app (cyclesMap_comp_d W Y t a ζ hζ hdeg hcyc)
    fun _ _ g => (cyclesMap W Y t a ζ hζ hdeg).naturality g

/-- The inclusion in degree `-t`. -/
theorem cyclesInclusion_app_f (M : Mod C Q D ls ν) :
    ((cyclesInclusion W Y t a ζ hζ hdeg hcyc).app M).f (-t) =
      (HomologicalComplex.singleObjXSelf (up ℤ) (-t)
        ((tensorWith P ⋙ gradingShift C Q D ls'' ν'' (-a)).obj M)).hom ≫
          (cyclesMap W Y t a ζ hζ hdeg).app M :=
  placedHom_app_f _ _ _ M

/-- For projective modules the inclusion is a quasi-isomorphism. -/
theorem quasiIso_cyclesInclusion (M : Mod C Q D ls ν) (hM : Projective M)
    (hinj : ∀ i, i = - -t + 1 → ∀ e r, ζ e = tensorTermMap W Y i (- -t) r → e = 0)
    (hker : ∀ i j, i = - -t + 1 → - -t = j + 1 → ∀ y, tensorTermMap W Y (- -t) j y = 0 →
      ∃ r e, tensorTermMap W Y i (- -t) r + ζ e = y)
    (hex : ∀ i n j, n ≠ - -t → i = n + 1 → n = j + 1 → ∀ y, tensorTermMap W Y n j y = 0 →
      ∃ r, tensorTermMap W Y i n r = y) :
    QuasiIso ((cyclesInclusion W Y t a ζ hζ hdeg hcyc).app M) := by
  have : Module.Projective (TensorProductAlgebra Q ls ν)ᵐᵒᵖ (asRightModule M).carrier :=
    (finite_projective_toRight M hM).2
  have := preservesHomology_forget C Q D ls'' ν''
  let U := TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls'' ν''
  let Z := (tensorWith P ⋙ gradingShift C Q D ls'' ν'' (-a)).obj M
  let e := HomologicalComplex.singleObjXSelf (up ℤ) (-t) Z
  have hf : ∀ x, assocTerm W Y M (-t)
      (((cyclesInclusion W Y t a ζ hζ hdeg hcyc).app M).f (-t) |>.hom.1 x) =
        BalancedTensorProduct.map LinearMap.id ζ (e.hom.hom.1 x) := fun x =>
    (congrArg (fun f : ((placedAt _ t).obj M).X (-t) ⟶ (tensorTermComplex W Y M).X (-t) =>
      assocTerm W Y M (-t) (f.hom.1 x))
        (cyclesInclusion_app_f W Y t a ζ hζ hdeg hcyc M)).trans (assocTerm_inv_apply W Y M (-t) _)
  have hadd : ∀ q z z', assocTerm W Y M q (z + z') =
      assocTerm W Y M q z + assocTerm W Y M q z' := fun q z z' =>
    map_add ((tensorWithCompIso (termBimodule W (-q)) Y).hom.app M).hom.1 z z'
  have hzero : ∀ q, assocTerm W Y M q 0 = 0 := fun q =>
    map_zero ((tensorWithCompIso (termBimodule W (-q)) Y).hom.app M).hom.1
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ U]
  refine quasiIso_of_concentrated _ (-t) (fun i hi => ModuleCat.subsingleton_of_isZero
    (Functor.map_isZero U (HomologicalComplex.isZero_single_obj_X (up ℤ) (-t) Z i hi)))
    (fun i x y hi hxy => ?_) (fun i q y hi hq hy => ?_) fun i n q y hn hi hq hy => ?_
  · have h := (hf x).symm.trans ((congrArg (assocTerm W Y M (-t)) hxy).trans
      (assocTerm_d W Y M i (-t) y))
    have h' := eq_zero_of_map_eq_map (M := (asRightModule M).carrier) (hinj (-i) (by omega)) h
    exact (congrArg (fun g => g.hom.1 x) e.hom_inv_id).symm.trans
      ((congrArg e.inv.hom.1 h').trans (map_zero e.inv.hom.1))
  · have h := (assocTerm_d W Y M (-t) q y).symm.trans
      ((congrArg (assocTerm W Y M q) hy).trans (hzero q))
    obtain ⟨r, x, hx⟩ := exists_map_add_map_eq (hker (-i) (-q) (by omega) (by omega)) h
    refine ⟨e.inv.hom.1 x, ((tensorWithCompIso (termBimodule W (-i)) Y).inv.app M).hom.1 r,
      assocTerm_injective W Y M (-t) ?_⟩
    refine (hadd _ _ _).trans ((congrArg₂ (· + ·) ((hf _).trans (congrArg _
      (congrArg (fun g => g.hom.1 x) e.inv_hom_id))) ((assocTerm_d W Y M i (-t) _).trans
        (congrArg _ (assocTerm_inv_apply W Y M i r)))).trans ((add_comm _ _).trans hx))
  · have h := (assocTerm_d W Y M n q y).symm.trans
      ((congrArg (assocTerm W Y M q) hy).trans (hzero q))
    obtain ⟨r, r', hr⟩ := exists_map_add_map_eq (w := tensorTermMap W Y (-i) (-n))
      (z := tensorTermMap W Y (-i) (-n)) (fun z hz =>
        (hex (-i) (-n) (-q) (by omega) (by omega) (by omega) z hz).elim fun r hr =>
          ⟨r, 0, by rw [map_zero, add_zero, hr]⟩) h
    refine ⟨((tensorWithCompIso (termBimodule W (-i)) Y).inv.app M).hom.1 (r + r'),
      assocTerm_injective W Y M n ((assocTerm_d W Y M i n _).trans ?_)⟩
    rw [assocTerm_inv_apply, map_add, hr]

end Tensor

variable {Y : GradedBimodule (grading C Q D ls' ν') (grading C Q D ls'' ν'') ℤ}
  [∀ q, Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν)
    (termBimodule W q).carrier)]

/-- **A composite of derived tensor products concentrated in one degree**: let `W` in homological
degrees `0` to `t` resolve `X` by bimodules without higher `Tor` against `Y`, let `W ⊗ Y` be
exact outside degree `t`, and let the bimodule map `ζ`, lowering degrees by `a`, identify `P`
with the cycles in degree `t`. Then `(- ⊗ᴸ X) ⊗ᴸ Y` is `- ⊗ᴸ P` shifted by `(a)[t]`. -/
theorem nonempty_derivedTensor_comp_shift_iso_of_resolution (t : ℕ) (a : ℤ)
    (hres : HasUpperResolutions C Q D ls ν) (hres' : HasUpperResolutions C Q D ls' ν')
    (hsupp : ∀ q, q < 0 ∨ (t : ℤ) < q → Subsingleton (W.X q))
    (u : termBimodule W 0 ⟶ X) (hu : ∀ x, u.1 ((W.d 1 0).1 x) = 0)
    (hsurj : Function.Surjective u.1) (h₀ : ∀ x, u.1 x = 0 → ∃ y, (W.d 1 0).1 y = x)
    (hpos : ∀ i j m : ℤ, 1 ≤ j → j + 1 = i → m + 1 = j → ∀ x, (W.d j m).1 x = 0 →
      ∃ y, (W.d i j).1 y = x)
    (hacyc : ∀ q, 0 ≤ q → q ≤ (t : ℤ) → IsTorAcyclic (TensorProductAlgebra Q ls' ν')
      (termBimodule W q).carrier Y.carrier)
    (hex : ∀ i j m : ℤ, j + 1 = i → m + 1 = j → j ≠ t → ∀ y,
      BalancedTensorProduct.map (toRightHom (termMap W j m)).1
        (LinearMap.id (M := Y.carrier)) y = 0 →
      ∃ x, BalancedTensorProduct.map (toRightHom (termMap W i j)).1
        (LinearMap.id (M := Y.carrier)) x = y)
    (ζ : P.carrier →+ (prodBimodule (termBimodule W t) Y).carrier)
    (hζleft : ∀ (b : TensorProductAlgebra Q ls ν) x, ζ (b • x) = b • ζ x)
    (hζright : ∀ (c : (TensorProductAlgebra Q ls'' ν'')ᵐᵒᵖ) x, ζ (c • x) = c • ζ x)
    (hζdeg : ∀ n, ∀ x ∈ P.deg n, ζ x ∈ (prodBimodule (termBimodule W t) Y).deg (n - a))
    (hζinj : Function.Injective ζ)
    (hζker : ∀ m : ℤ, m + 1 = t → ∀ y, BalancedTensorProduct.map (toRightHom (termMap W t m)).1
      (LinearMap.id (M := Y.carrier)) y = 0 ↔ ∃ x, ζ x = y)
    {KX : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    {KY : ScaledDerivedCategory C Q D ls' ν' ⥤ ScaledDerivedCategory C Q D ls'' ν''}
    {KP : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls'' ν''}
    (hKX : IsDerivedTensor X KX) (hKY : IsDerivedTensor Y KY) (hKP : IsDerivedTensor P KP) :
    Nonempty (KX ⋙ KY ≅ KP ⋙ shift C Q D ls'' ν'' a t) := by
  classical
  obtain ⟨_, hKX⟩ := hKX
  have := hKY.1
  obtain ⟨_, hKP⟩ := hKP
  suffices H : ∀ (q : ℤ) (ζ : P.carrier →ₗ[TensorProductAlgebra Q ls ν]
      (prodBimodule (termBimodule W q) Y).carrier),
      q = t → (∀ (c : (TensorProductAlgebra Q ls'' ν'')ᵐᵒᵖ) x, ζ (c • x) = c • ζ x) →
      (∀ n, ∀ x ∈ P.deg n, ζ x ∈ (prodBimodule (termBimodule W q) Y).deg (n - a)) →
      Function.Injective ζ →
      (∀ m : ℤ, m + 1 = q → ∀ y, BalancedTensorProduct.map (toRightHom (termMap W q m)).1
        (LinearMap.id (M := Y.carrier)) y = 0 ↔ ∃ x, ζ x = y) →
      Nonempty (KX ⋙ KY ≅ KP ⋙ shift C Q D ls'' ν'' a t) by
    exact H t { ζ with map_smul' := hζleft } rfl hζright hζdeg hζinj hζker
  clear hζleft hζright hζdeg hζinj hζker ζ
  intro p ζ hp hζright hζdeg hζinj hζker
  obtain rfl : p = - -(t : ℤ) := by omega
  clear hp
  have : ∀ q, Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν)
      (prodBimodule (termBimodule W q) Y).carrier) :=
    fun q => finite_tensorOver (termBimodule W q) Y
  let Ψ : Mod C Q D ls ν ⥤ CochainComplex (Mod C Q D ls' ν') ℤ :=
    tensorComplexFunctor (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D)
      (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D) W
  have hΨ : ∀ (M : Mod C Q D ls ν) (q : ℤ), q ∉ Finset.Icc (-(t : ℤ)) 0 →
      IsZero ((Ψ.obj M).X q) := fun M q hq => by
    have : Subsingleton (termBimodule W (-q)).carrier :=
      hsupp (-q) (by simp only [Finset.mem_Icc] at hq; omega)
    exact isZero_finiteBimoduleFunctor_obj (TensorProductAlgebra.flipHom Q ls)
      (unop_flipHom_mem C Q D) (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D)
      (termBimodule W (-q)) M
  have : HasFiniteBiproducts (Mod C Q D ls' ν') := Abelian.hasFiniteBiproducts
  have hT : HasTotals Ψ := ⟨fun K => hasTotal_of_finite _
    (finite_of_secondSupport (Finset.Icc (-(t : ℤ)) 0) fun i q hq => hΨ (K.X i) q hq)⟩
  refine nonempty_derivedTensor_comp_shift_iso Y (G := tensorWith X) (E := tensorWith P) (Ψ := Ψ)
    (tensorAugmentation (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D)
      (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D) W X u hu)
    (Finset.Icc (-(t : ℤ)) 0) a t
    (cyclesInclusion W Y t a ζ hζright hζdeg fun j hj x =>
      (tensorTermMap_apply W Y _ j _).trans ((hζker j hj.symm _).2 ⟨x, rfl⟩))
    hres hres' (by simp) hΨ (fun q => isDegreeBounded_tensorWith C Q D (termBimodule W (-q)))
    (fun M hM => quasiIso_tensorAugmentation hu hsurj h₀ hpos (fun q hq => hsupp q (Or.inl hq))
      M hM) (fun M hM q hq => ?_) (fun M hM => ?_) hKX (by exact ⟨_, hKY.2⟩) hKP
  · simp only [Finset.mem_Icc] at hq
    exact torAcyclicModules_tensorWith_obj Y (termBimodule W (-q))
      (hacyc (-q) (by omega) (by omega)) M
  refine quasiIso_cyclesInclusion W Y t a ζ hζright hζdeg _ M hM (fun i hi e r h => ?_)
    (fun i j hi hj y hy => ?_) fun i n j hn hi hj y hy => ?_
  · have : Subsingleton (termBimodule W i).carrier := hsupp i (Or.inr (by omega))
    have hr : r = 0 := by
      clear h
      induction r using tmulHom_induction with
      | zero => rfl
      | tmul w y => rw [Subsingleton.elim w 0, map_zero, AddMonoidHom.zero_apply]
      | add r r' h h' => exact (congrArg₂ (· + ·) h h').trans (add_zero _)
    exact hζinj (h.trans (by rw [hr, map_zero, map_zero]))
  · obtain ⟨x, hx⟩ := (hζker j hj.symm y).1 ((tensorTermMap_apply W Y _ j y).symm.trans hy)
    exact ⟨0, x, by rw [map_zero, zero_add, hx]⟩
  · obtain ⟨r, hr⟩ := hex i n j hi.symm hj.symm (fun h => hn (h.trans (neg_neg _).symm)) y
      ((tensorTermMap_apply W Y n j y).symm.trans hy)
    exact ⟨r, (tensorTermMap_apply W Y i n r).trans hr⟩

end FloerLinks.Webster

end
