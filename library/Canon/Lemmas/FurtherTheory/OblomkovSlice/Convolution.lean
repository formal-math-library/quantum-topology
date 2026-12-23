import Canon.Lemmas.FurtherTheory.OblomkovSlice.BaseChange

/-!
# The convolution on the slice

The factorizations of the potential of `𝒳_2°` have a convolution, written with the projections
`π₁₂°, π₂₃°, π₁₃° : 𝒳_3° → 𝒳_2°`.  The pullback along `p_o` carries it to the convolution of the
factorizations of the potential of `𝒳_2`.

## Main definitions

* `FurtherTheory.GSlice.sliceConvolution n`: the convolution on the slice.

## Main results

* `FurtherTheory.GSlice.sliceConvolutionIso`: the pullback along `p_o` respects the convolutions.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky

namespace FurtherTheory.GSlice

variable {n ℓ ℓ' : ℕ}

/-! ### The projections -/

/-- The projection `π₁₂° : 𝒳_3° → 𝒳_2°`. -/
abbrev slicePi12 (n : ℕ) : BorelSpace.Morphism (sliceSpace n 2) (sliceSpace n 1) :=
  sliceMorphism (proj12 n)

/-- The projection `π₂₃° : 𝒳_3° → 𝒳_2°`. -/
abbrev slicePi23 (n : ℕ) : BorelSpace.Morphism (sliceSpace n 2) (sliceSpace n 1) :=
  sliceMorphism (proj23 n)

/-- The projection `π₁₃° : 𝒳_3° → 𝒳_2°`. -/
abbrev slicePi13 (n : ℕ) : (sliceSpace n 2).Projection (sliceSpace n 1) :=
  sliceProjection (proj13 n) fun _ => rfl

/-- `π₁₂°` carries `(X, g₁₂, g₂₃, Y₁, Y₂, Y₃)` to `(X, g₁₂, Y₁, Y₂)`. -/
theorem slicePi12_apply (p : SlicePoint n 2) : (slicePi12 n).toFun p =
    (⟨p.X, fun _ => p.g 0, fun k => p.Y k.castSucc, fun _ => p.Y_strict _⟩ : SlicePoint n 1) := by
  refine SlicePoint.ext ?_ (funext fun k => ?_) (funext fun k => ?_)
  · show ((Fin.partialProd p.g 0)⁻¹).val * p.X * (Fin.partialProd p.g 0).val = p.X
    simp
  · show (Fin.partialProd p.g ((2 : Fin 3).succAbove k.castSucc))⁻¹ *
      Fin.partialProd p.g ((2 : Fin 3).succAbove k.succ) = p.g 0
    rw [Subsingleton.elim k 0]
    exact Fin.partialProd_right_inv p.g 0
  · fin_cases k <;> rfl

/-- `π₂₃°` carries `(X, g₁₂, g₂₃, Y₁, Y₂, Y₃)` to `(Ad g₁₂⁻¹ X, g₂₃, Y₂, Y₃)`. -/
theorem slicePi23_apply (p : SlicePoint n 2) : (slicePi23 n).toFun p =
    (⟨((p.g 0)⁻¹).val * p.X * (p.g 0).val, fun _ => p.g 1, fun k => p.Y k.succ,
      fun _ => p.Y_strict _⟩ : SlicePoint n 1) := by
  have h : Fin.partialProd p.g 1 = p.g 0 := by
    simpa using Fin.partialProd_succ p.g 0
  refine SlicePoint.ext ?_ (funext fun k => ?_) (funext fun k => ?_)
  · show ((Fin.partialProd p.g 1)⁻¹).val * p.X * (Fin.partialProd p.g 1).val = _
    rw [h]
  · show (Fin.partialProd p.g ((0 : Fin 3).succAbove k.castSucc))⁻¹ *
      Fin.partialProd p.g ((0 : Fin 3).succAbove k.succ) = p.g 1
    rw [Subsingleton.elim k 0]
    exact Fin.partialProd_right_inv p.g 1
  · fin_cases k <;> rfl

/-- `π₁₃°` carries `(X, g₁₂, g₂₃, Y₁, Y₂, Y₃)` to `(X, g₁₂ g₂₃, Y₁, Y₃)`. -/
theorem slicePi13_apply (p : SlicePoint n 2) : (slicePi13 n).toMorphism.toFun p =
    (⟨p.X, fun _ => p.g 0 * p.g 1, fun k => p.Y ((1 : Fin 3).succAbove k),
      fun _ => p.Y_strict _⟩ : SlicePoint n 1) := by
  have h : Fin.partialProd p.g 2 = p.g 0 * p.g 1 := by
    rw [show (2 : Fin 3) = Fin.succ 1 from rfl, Fin.partialProd_succ,
      show Fin.castSucc (1 : Fin 2) = Fin.succ 0 from rfl, Fin.partialProd_succ]
    simp
  refine SlicePoint.ext ?_ (funext fun k => ?_) rfl
  · show ((Fin.partialProd p.g 0)⁻¹).val * p.X * (Fin.partialProd p.g 0).val = p.X
    simp
  · rw [← h, ← one_mul (Fin.partialProd p.g 2), ← inv_one, ← Fin.partialProd_zero p.g,
      Subsingleton.elim k 0]
    rfl

/-- The potentials pulled back along `π₁₂°` and `π₂₃°` add up to that pulled back along `π₁₃°`. -/
theorem slicePotential_add (p : (sliceSpace n 2).Point) :
    slicePotential n ((slicePi12 n).toFun p) + slicePotential n ((slicePi23 n).toFun p) =
      slicePotential n ((slicePi13 n).toMorphism.toFun p) := by
  show slicePotential n (toSlice _) + slicePotential n (toSlice _) = slicePotential n (toSlice _)
  rw [slicePotential_toSlice, slicePotential_toSlice, slicePotential_toSlice]
  exact potential_proj_add n (ofSlice p)

/-! ### The convolution -/

variable (X Y : MixedFactorization (sliceSpace n 1) (slicePotential n))

/-- The tensor product of the pullbacks along `π₁₂°` and `π₂₃°`. -/
def sliceConvolutionKernel : MixedFactorization (sliceSpace n 2)
    fun p => slicePotential n ((slicePi13 n).toMorphism.toFun p) :=
  EquivariantFactorization.ofPotentialEqObj slicePotential_add
    (EquivariantFactorization.tensorObj ((slicePi12 n).pullbackObj X) ((slicePi23 n).pullbackObj Y))

/-- The convolution of two factorizations of the potential of `𝒳_2°`. -/
def sliceConvolutionObj : MixedFactorization (sliceSpace n 1) (slicePotential n) :=
  (slicePi13 n).pushObj (sliceConvolutionKernel X Y)

/-- The convolution on the homotopy category of factorizations of the potential of `𝒳_2°`. -/
def sliceConvolution (n : ℕ) :
    LargeHomotopyCategory (sliceSpace n 1) (slicePotential n) (split := false) ×
        LargeHomotopyCategory (sliceSpace n 1) (slicePotential n) (split := false) ⥤
      LargeHomotopyCategory (sliceSpace n 1) (slicePotential n) (split := false) :=
  (slicePi12 n).pullbackHomotopy.prod (slicePi23 n).pullbackHomotopy ⋙
    EquivariantHomotopyCategory.tensor _ _ _ ⋙
    EquivariantHomotopyCategory.ofPotentialEq slicePotential_add ⋙
    (slicePi13 n).pushHomotopy

/-- A field pulled back to the slice and then along `p_o`. -/
theorem comap_inflateField {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
    [Module ℂ W']
    (φ : BorelSpace.Morphism (configurationSpace n (ℓ' + 1)) (configurationSpace n (ℓ + 1)))
    (f : (sliceSpace n ℓ).Field W W') :
    φ.comap (inflateField f) = inflateField ((sliceMorphism φ).comap f) := by
  funext T z
  by_cases h : ∃ U : Finset (Root n (ℓ + 1)), T = U.map (Root.mapCopy φ.copies)
  · obtain ⟨U, rfl⟩ := h
    exact (congrFun (Forms.comap_apply_map φ.toFun (inflateField f) U) z).trans
      ((congrArg (f U) (sliceMorphism_toSlice φ z).symm).trans
        (congrFun (Forms.comap_apply_map (sliceMorphism φ).toFun f U) (toSlice z)).symm)
  · push Not at h
    exact (congrFun (Forms.comap_apply_of_forall_ne φ.toFun (inflateField f) h) z).trans
      (congrFun (Forms.comap_apply_of_forall_ne (sliceMorphism φ).toFun f h) (toSlice z)).symm

/-- The differential of a pulled back kernel is that of the kernel of the pullbacks. -/
theorem inflateField_kernel :
    inflateField (sliceConvolutionKernel X Y).diff =
      (convolutionKernel (inflateObj X slicePotential_toSlice)
        (inflateObj Y slicePotential_toSlice)).diff :=
  (congrArg₂ (fun a b => (configurationSpace n 3).leftField Y.carrier a +
    (configurationSpace n 3).rightField X.sign 1 b) (comap_inflateField (proj12 n) X.diff)
      (comap_inflateField (proj23 n) Y.diff)).symm

/-- The potential of `𝒳_2`, pulled back along `π₁₃`, is pulled back from `𝒳_3°`. -/
theorem potential_slicePi13 (z : (configurationSpace n 3).Point) :
    slicePotential n ((slicePi13 n).toMorphism.toFun (toSlice z)) =
      potential n ((proj13 n).toMorphism.toFun z) :=
  potential_sliceProjection (proj13 n) (fun _ => rfl) slicePotential_toSlice z

/-- The representation of a pulled back kernel is that of the kernel of the pullbacks. -/
theorem inflateRep_kernel :
    inflateRep (sliceConvolutionKernel X Y).rep =
      (convolutionKernel (inflateObj X slicePotential_toSlice)
        (inflateObj Y slicePotential_toSlice)).rep :=
  MonoidHom.ext fun h => congrArg₂ TensorProduct.map
    (rfl : X.rep (restrictHom _ n (proj12 n).copies (forgetG n 3 h)) =
      X.rep (forgetG n 2 (restrictHom _ n (proj12 n).copies h)))
    (rfl : Y.rep (restrictHom _ n (proj23 n).copies (forgetG n 3 h)) =
      Y.rep (forgetG n 2 (restrictHom _ n (proj23 n).copies h)))

/-- The total operator of a pulled back kernel is that of the kernel of the pullbacks. -/
theorem total_kernel :
    (inflateObj (sliceConvolutionKernel X Y) potential_slicePi13).total =
      (convolutionKernel (inflateObj X slicePotential_toSlice)
        (inflateObj Y slicePotential_toSlice)).total :=
  congrArg₂ (fun ρ d => (configurationSpace n 3).totalOp ρ (sliceConvolutionKernel X Y).sign d)
    (inflateRep_kernel X Y) (inflateField_kernel X Y)

/-- The pullback of a kernel along `p_o` is the kernel of the pullbacks. -/
def sliceKernelIso : inflateObj (sliceConvolutionKernel X Y) potential_slicePi13 ≅
    convolutionKernel (inflateObj X slicePotential_toSlice) (inflateObj Y slicePotential_toSlice) :=
  pointwiseIso (fun _ => LinearEquiv.refl ℂ (sliceConvolutionKernel X Y).carrier)
    (fun (w : (sliceConvolutionKernel X Y).carrier) => const_mem_regularMaps w)
    (fun (w : (sliceConvolutionKernel X Y).carrier) => const_mem_regularMaps w) (fun _ _ => rfl)
    (fun s _ w => LinearMap.congr_fun (DFunLike.congr_fun (inflateRep_kernel X Y)
      (strongIncl _ n 3 s)) w)
    fun w => congrFun (total_kernel X Y) (Forms.single ∅ fun _ => w)

/-- The pullback along `p_o` of a convolution is the convolution of the pullbacks. -/
def sliceConvolutionObjIso : inflateObj (sliceConvolutionObj X Y) slicePotential_toSlice ≅
    convolutionObj (inflateObj X slicePotential_toSlice) (inflateObj Y slicePotential_toSlice) :=
  slicePullbackPushIso (proj13 n) (fun _ => rfl) (one_ne_zero (α := Fin 3)) slicePotential_toSlice
    (sliceConvolutionKernel X Y) ≪≫ (proj13 n).push.mapIso (sliceKernelIso X Y)

variable {X Y} {X' Y' : MixedFactorization (sliceSpace n 1) (slicePotential n)}
  (f : X ⟶ X') (g : Y ⟶ Y')

/-- The map of kernels on the slice of two maps. -/
def sliceKernelMap : sliceConvolutionKernel X Y ⟶ sliceConvolutionKernel X' Y' :=
  (EquivariantFactorization.ofPotentialEq slicePotential_add).map
    (EquivariantFactorization.tensorHom ((slicePi12 n).pullbackMap f) ((slicePi23 n).pullbackMap g))

/-- The map of kernels of two maps. -/
def kernelMap {X Y X' Y' : MixedFactorization (configurationSpace n 2) (potential n)}
    (f : X ⟶ X') (g : Y ⟶ Y') : convolutionKernel X Y ⟶ convolutionKernel X' Y' :=
  (EquivariantFactorization.ofPotentialEq (potential_proj_add n)).map
    (EquivariantFactorization.tensorHom ((proj12 n).pullbackMap f) ((proj23 n).pullbackMap g))

/-- The field of a pulled back map of kernels is that of the map of the pullbacks. -/
theorem inflateField_kernelMap : inflateField (sliceKernelMap f g).field =
    (kernelMap (inflateMap slicePotential_toSlice f) (inflateMap slicePotential_toSlice g)).field :=
  (congrArg₂ (fun a b => (configurationSpace n 3).compField
    (TensorProduct.map X'.sign Y.sign) (TensorProduct.map X'.sign Y'.sign)
      ((configurationSpace n 3).rightField X'.sign 0 b)
      ((configurationSpace n 3).leftField Y.carrier a)) (comap_inflateField (proj12 n) f.field)
        (comap_inflateField (proj23 n) g.field)).symm

/-- The isomorphism of kernels is natural. -/
theorem sliceKernelIso_naturality :
    inflateMap (X := sliceConvolutionKernel X Y) potential_slicePi13 (sliceKernelMap f g) ≫
        (sliceKernelIso X' Y').hom =
      (sliceKernelIso X Y).hom ≫
        kernelMap (inflateMap slicePotential_toSlice f) (inflateMap slicePotential_toSlice g) := by
  let K := convolutionKernel (inflateObj X slicePotential_toSlice)
    (inflateObj Y slicePotential_toSlice)
  let K' := convolutionKernel (inflateObj X' slicePotential_toSlice)
    (inflateObj Y' slicePotential_toSlice)
  let k : K ⟶ K' :=
    kernelMap (inflateMap slicePotential_toSlice f) (inflateMap slicePotential_toSlice g)
  exact EquivariantFactorization.Hom.ext
    ((BorelSpace.id_compField (sliceConvolutionKernel X' Y').sign_sign _).trans
      ((inflateField_kernelMap f g).trans
        (BorelSpace.compField_id (σ := K.sign) (σ' := K'.sign) k.field).symm))

/-- The isomorphism of convolutions is natural. -/
theorem sliceConvolutionObjIso_naturality :
    inflateMap (X := sliceConvolutionObj X Y) (Y := sliceConvolutionObj X' Y')
        slicePotential_toSlice ((slicePi13 n).pushMap (sliceKernelMap f g)) ≫
          (sliceConvolutionObjIso X' Y').hom =
      (sliceConvolutionObjIso X Y).hom ≫ (proj13 n).pushMap
        (kernelMap (inflateMap slicePotential_toSlice f)
          (inflateMap slicePotential_toSlice g)) := by
  have h := slicePullbackPushIso_naturality (proj13 n) (fun _ => rfl) (one_ne_zero (α := Fin 3))
    slicePotential_toSlice (sliceKernelMap f g)
  have h' := congrArg (proj13 n).push.map (sliceKernelIso_naturality f g)
  rw [Functor.map_comp, Functor.map_comp] at h'
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans (Category.assoc _ _ _).symm)

/-- **The pullback along the projection to the slice respects the convolutions.** -/
def sliceConvolutionIso (n : ℕ) :
    sliceConvolution n ⋙ slicePullbackHomotopy slicePotential_toSlice ≅
      (slicePullbackHomotopy slicePotential_toSlice).prod
        (slicePullbackHomotopy slicePotential_toSlice) ⋙ convolution n :=
  NatIso.ofComponents (fun p => (CategoryTheory.Quotient.functor _).mapIso
    (sliceConvolutionObjIso p.1.as p.2.as)) (by
      rintro ⟨X, Y⟩ ⟨X', Y'⟩ ⟨f, g⟩
      induction f using Quot.ind with | _ f
      induction g using Quot.ind with | _ g
      exact congrArg (CategoryTheory.Quotient.functor _).map
        (sliceConvolutionObjIso_naturality f g))

end FurtherTheory.GSlice
