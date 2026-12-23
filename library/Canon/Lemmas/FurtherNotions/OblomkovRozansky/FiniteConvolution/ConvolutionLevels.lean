import Canon.Lemmas.FurtherTheory.EquivariantSplitting.Object
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.GradedContraction
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.InnerField
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.Levels
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.Unipotent

/-!
# Levels of the convolution with a unipotent factorization

The differentials of a convolution are the sum of those of the two factors.  If the second factor is
unipotent, then its differentials raise the level where `X` vanishes.

## Main definitions

* `FurtherNotions.OblomkovRozansky.convolutionField`: the differentials of a convolution.
* `FurtherNotions.OblomkovRozansky.leadingField`: those of the first factor.
* `FurtherNotions.OblomkovRozansky.fibreProj`: the projections to the characters of the second factor.

## Main results

* `FurtherNotions.OblomkovRozansky.convolutionField_sub_mem`: the differences raise the level.
-/

noncomputable section

open Matrix MatrixFactorization OblomkovRozansky MatrixFactorization.BorelSpace
open MatrixFactorization.BorelSpace.Projection
open FurtherTheory FurtherTheory.EquivariantSplitting
open LinearAlgebraicGroup (regularFunctions)
open scoped TensorProduct

namespace FurtherNotions.OblomkovRozansky

/-! ### The levels of a unipotent factorization -/

section Unipotent

variable {n : ℕ} {F K : MixedFactorization (configurationSpace n 2) (potential n)}

/-- The projections to the lines of a basis of eigenvectors. -/
theorem IsUnipotent.exists_projections (hK : IsUnipotent K) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → Module.End ℂ K.carrier) (level : ι → ℕ),
      CompleteOrthogonalIdempotents p ∧ (∀ i h v, p i (K.rep h v) = K.rep h (p i v)) ∧
        (∀ i v, p i (K.sign v) = K.sign (p i v)) ∧ ∀ T (z : ConfigPoint n 2), z.X = 0 →
          ∀ i j, level j ≤ level i → ∀ v, p j (K.diff T z (p i v)) = 0 := by
  classical
  obtain ⟨-, -, ι, _, e, level, hrep, hsign, hdiff⟩ := hK
  have := Fintype.ofFinite ι
  let p (i : ι) : Module.End ℂ K.carrier := (e.coord i).smulRight (e i)
  have hp : ∀ i v, p i v = e.repr v i • e i := fun i v => rfl
  have hcomm : ∀ (A : Module.End ℂ K.carrier), (∀ i, ∃ c : ℂ, A (e i) = c • e i) →
      ∀ i v, p i (A v) = A (p i v) := fun A hA i v => by
    refine LinearMap.congr_fun (e.ext fun j => ?_ : p i ∘ₗ A = A ∘ₗ p i) v
    obtain ⟨c, hc⟩ := hA j
    obtain rfl | h := eq_or_ne i j
    · simp [hp, hc]
    · simp [hp, hc, h.symm]
  refine ⟨ι, ‹_›, p, level, ⟨⟨fun i => ?_, fun i j h => ?_⟩, ?_⟩, fun i h => hcomm _ (hrep h) i,
    hcomm _ hsign, fun T z hz i j hij v => ?_⟩
  · exact LinearMap.ext fun v => by simp [hp]
  · exact LinearMap.ext fun v => by simp [hp, h.symm]
  · exact LinearMap.ext fun v => by simp [hp, e.sum_repr]
  · have h : e.repr (K.diff T z (e i)) j = 0 := by
      by_contra h
      exact (hdiff T z hz i j h).not_ge hij
    simp [hp, h]

end Unipotent

/-! ### The differentials of a convolution -/

section Convolution

variable {n : ℕ} (F K : MixedFactorization (configurationSpace n 2) (potential n))

/-- The representation of the kernel of the convolution. -/
abbrev kernelRep : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 3) (F.carrier ⊗[ℂ] K.carrier) :=
  ((proj12 n).pullRep F.rep).tprod ((proj23 n).pullRep K.rep)

/-- The parity of the kernel of the convolution. -/
abbrev kernelSign : F.carrier ⊗[ℂ] K.carrier →ₗ[ℂ] F.carrier ⊗[ℂ] K.carrier :=
  TensorProduct.map F.sign K.sign

/-- The differentials of the kernel that come from the first factor. -/
abbrev firstField : (configurationSpace n 3).Field (F.carrier ⊗[ℂ] K.carrier)
    (F.carrier ⊗[ℂ] K.carrier) :=
  (configurationSpace n 3).leftField K.carrier ((proj12 n).comap F.diff)

/-- The differentials of the kernel that come from the second factor. -/
abbrev secondField : (configurationSpace n 3).Field (F.carrier ⊗[ℂ] K.carrier)
    (F.carrier ⊗[ℂ] K.carrier) :=
  (configurationSpace n 3).rightField F.sign 1 ((proj23 n).comap K.diff)

theorem isParityRep_kernel :
    IsParityRep (regularFunctions (Fin n) ℂ) (kernelRep F K) (kernelSign F K) :=
  isParityRep_rep (convolutionKernel F K)

theorem isHomogeneous_firstField : (configurationSpace n 3).IsHomogeneous (kernelRep F K)
    (kernelSign F K) (kernelRep F K) (kernelSign F K) 1 (firstField F K) :=
  ((proj12 n).isHomogeneous_comap F.homogeneous).leftField

theorem isHomogeneous_secondField : (configurationSpace n 3).IsHomogeneous (kernelRep F K)
    (kernelSign F K) (kernelRep F K) (kernelSign F K) 1 (secondField F K) :=
  ((proj23 n).isHomogeneous_comap K.homogeneous).rightField fun _ => F.sign_rep _

/-- The operators of the first factor on the forms on the middle copy. -/
abbrev leadingField : (configurationSpace n 2).Field
    ((forgetCopy n 2 1).fibreModule (kernelRep F K))
    ((forgetCopy n 2 1).fibreModule (kernelRep F K)) :=
  innerField 1 (isParityRep_kernel F K) (isHomogeneous_firstField F K)

/-- The differentials of the convolution. -/
abbrev convolutionField : (configurationSpace n 2).Field
    ((forgetCopy n 2 1).fibreModule (kernelRep F K))
    ((forgetCopy n 2 1).fibreModule (kernelRep F K)) :=
  innerField 1 (isParityRep_kernel F K)
    ((isHomogeneous_firstField F K).add (isHomogeneous_secondField F K))

variable {F K}

theorem leadingField_congr {x x' : (configurationSpace n 2).Point} (hX : x.X = x'.X)
    (hg : x.g 0 = x'.g 0) (hY : x.Y 0 = x'.Y 0) (U : Finset (Root n 2)) :
    leadingField F K U x = leadingField F K U x' := by
  refine innerField_congr _ _ (fun T y => ?_) U
  have h : (proj12 n).toFun (flagPoint 1 x y) = (proj12 n).toFun (flagPoint 1 x' y) := by
    refine ConfigPoint.ext hX (funext fun j => ?_) (funext fun j => ?_) <;> fin_cases j
    exacts [hg, rfl, hY, rfl]
  have h' : (proj12 n).comap F.diff T (flagPoint 1 x y) =
      (proj12 n).comap F.diff T (flagPoint 1 x' y) := by
    simp only [Morphism.comap, Forms.comap, Finset.sum_apply, Forms.single]
    refine Finset.sum_congr rfl fun A _ => ?_
    split_ifs
    · exact congrArg (F.diff A) h
    · rfl
  exact congrArg (LinearMap.rTensor K.carrier) h'

theorem lTensor_kernelRep {A : Module.End ℂ K.carrier} (hA : ∀ h v, A (K.rep h v) = K.rep h (A v))
    (h : EquivGroup (GL (Fin n) ℂ) n 3) (w : F.carrier ⊗[ℂ] K.carrier) :
    A.lTensor F.carrier (kernelRep F K h w) = kernelRep F K h (A.lTensor F.carrier w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul f k => simp [Representation.tprod_apply, hA]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem lTensor_firstField (A : Module.End ℂ K.carrier) (T : Finset (Root n 3))
    (z : (configurationSpace n 3).Point) (w : F.carrier ⊗[ℂ] K.carrier) :
    A.lTensor F.carrier (firstField F K T z w) = firstField F K T z (A.lTensor F.carrier w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul f k => simp [leftField]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The differentials of the convolution are those of the first factor up to those of the second. -/
theorem toFlag_convolutionField_sub (U : Finset (Root n 2)) (x : (configurationSpace n 2).Point)
    (v : (forgetCopy n 2 1).fibreModule (kernelRep F K)) (V : Finset (Root n 1))
    (y : (flagSpace n).Point) :
    (toFlag (convolutionField F K U x v - leadingField F K U x v)).1 V y = Root.joinSign 1 U V •
      (configurationSpace n 3).act (kernelSign F K) (kernelSign F K) (secondField F K)
        ((forgetCopy n 2 1).fibreConst (kernelRep F K) v) (Root.join 1 U V) (flagPoint 1 x y) := by
  rw [map_sub]
  show (toFlag (convolutionField F K U x v)).1 V y - (toFlag (leadingField F K U x v)).1 V y = _
  rw [toFlag_innerField, toFlag_innerField, ← smul_sub, add_sub_add_left_eq_sub, add_act,
    Pi.add_apply, Pi.add_apply, add_sub_cancel_left]

/-! ### The levels on the convolution -/

variable {ι : Type} {p : ι → Module.End ℂ K.carrier}
  (hrep : ∀ i h v, p i (K.rep h v) = K.rep h (p i v))

variable (F) in
/-- The projections of the second factor on the representation of the convolution. -/
def fibreProj (i : ι) : Module.End ℂ ((forgetCopy n 2 1).fibreModule (kernelRep F K)) :=
  (forgetCopy n 2 1).fibreMap ((p i).lTensor F.carrier) (lTensor_kernelRep (hrep i))

theorem toFlag_fibreProj (i : ι) (v : (forgetCopy n 2 1).fibreModule (kernelRep F K))
    (V : Finset (Root n 1)) (y : (flagSpace n).Point) : (toFlag (fibreProj F hrep i v)).1 V y =
      (p i).lTensor F.carrier ((toFlag v).1 V y) :=
  rfl

theorem fibreProj_fibreRep (i : ι) (h : EquivGroup (GL (Fin n) ℂ) n 2)
    (v : (forgetCopy n 2 1).fibreModule (kernelRep F K)) :
    fibreProj F hrep i ((forgetCopy n 2 1).fibreRep (kernelRep F K) h v) =
      (forgetCopy n 2 1).fibreRep (kernelRep F K) h (fibreProj F hrep i v) :=
  Subtype.ext (funext fun _ => funext fun _ => (map_smul _ _ _).trans
    (congrArg (_ • ·) (lTensor_kernelRep (hrep i) _ _)))

theorem fibreProj_fibreSign (hsign : ∀ i v, p i (K.sign v) = K.sign (p i v)) (i : ι)
    (v : (forgetCopy n 2 1).fibreModule (kernelRep F K)) :
    fibreProj F hrep i ((forgetCopy n 2 1).fibreSign (kernelRep F K) (kernelSign F K)
      (isParityRep_kernel F K).sign_rep v) = (forgetCopy n 2 1).fibreSign (kernelRep F K)
        (kernelSign F K) (isParityRep_kernel F K).sign_rep (fibreProj F hrep i v) := by
  have h : (p i).lTensor F.carrier ∘ₗ kernelSign F K =
      kernelSign F K ∘ₗ (p i).lTensor F.carrier :=
    TensorProduct.ext' fun f k => congrArg (TensorProduct.mk ℂ _ _ (F.sign f)) (hsign i k)
  exact Subtype.ext (funext fun V => funext fun y => (map_smul ((p i).lTensor F.carrier) _ _).trans
    (congrArg ((-1 : ℂ) ^ V.card • ·) (LinearMap.congr_fun h (v.1 V y))))

variable [Fintype ι]

omit hrep in
theorem sum_lTensor (hp : CompleteOrthogonalIdempotents p) :
    ∑ i, (p i).lTensor F.carrier = LinearMap.id :=
  (map_sum (LinearMap.lTensorHom (R := ℂ) F.carrier) p Finset.univ).symm.trans
    ((congrArg (LinearMap.lTensor F.carrier) hp.complete).trans (LinearMap.lTensor_id _ _))

theorem completeOrthogonalIdempotents_fibreProj (hp : CompleteOrthogonalIdempotents p) :
    CompleteOrthogonalIdempotents (fibreProj F hrep) := by
  have h : ∀ i j (v : (forgetCopy n 2 1).fibreModule (kernelRep F K)) V y,
      (toFlag (fibreProj F hrep i (fibreProj F hrep j v))).1 V y =
        (p i * p j).lTensor F.carrier ((toFlag v).1 V y) := fun i j v V y => by
    rw [toFlag_fibreProj, toFlag_fibreProj, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    rfl
  refine ⟨⟨fun i => LinearMap.ext fun v => toFlag_injective (Subtype.ext (funext fun V =>
    funext fun y => (h i i v V y).trans ?_)), fun i j hij => LinearMap.ext fun v =>
      toFlag_injective (Subtype.ext (funext fun V => funext fun y => (h i j v V y).trans ?_))⟩,
        LinearMap.ext fun v => toFlag_injective (Subtype.ext (funext fun V => funext fun y => ?_))⟩
  · rw [(hp.idem i).eq]
    rfl
  · rw [hp.ortho hij, LinearMap.lTensor_zero]
    rfl
  · rw [LinearMap.sum_apply, map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
      Finset.sum_apply]
    simp only [toFlag_fibreProj]
    rw [← LinearMap.sum_apply, sum_lTensor hp]
    rfl

omit [Fintype ι] in
theorem fibreProj_leadingField (i : ι) (U : Finset (Root n 2)) (x : (configurationSpace n 2).Point)
    (v : (forgetCopy n 2 1).fibreModule (kernelRep F K)) :
    fibreProj F hrep i (leadingField F K U x v) = leadingField F K U x (fibreProj F hrep i v) :=
  (innerField_fibreMap _ _ _ (lTensor_firstField (p i)) U v).symm

omit hrep [Fintype ι] in
theorem comap_diff_proj {level : ι → ℕ} (hdiff : ∀ T (z : ConfigPoint n 2), z.X = 0 →
      ∀ i j, level j ≤ level i → ∀ v, p j (K.diff T z (p i v)) = 0) {i j : ι}
    (hij : level j ≤ level i) (T : Finset (Root n 3)) {z : ConfigPoint n 3} (hz : z.X = 0)
    (v : K.carrier) : p j ((proj23 n).comap K.diff T z (p i v)) = 0 := by
  by_cases h : ∃ U : Finset (Root n 2), T = U.map (Root.mapCopy (proj23 n).copies)
  · obtain ⟨U, rfl⟩ := h
    refine Eq.trans ?_ (hdiff U ((proj23 n).toFun z) hz i j hij v)
    exact congrArg (fun A : Module.End ℂ K.carrier => p j (A (p i v)))
      (congrFun (Forms.comap_apply_map (proj23 n).toFun K.diff U) z)
  · push Not at h
    have := congrFun (Forms.comap_apply_of_forall_ne (e := Root.mapCopy (proj23 n).copies)
      (proj23 n).toFun K.diff h) z
    refine (congrArg (fun A : Module.End ℂ K.carrier => p j (A (p i v))) this).trans ?_
    exact map_zero (p j)

/-- **Levels.**  Where `X` vanishes, the differentials of the convolution are those of the first
factor up to operators that raise the level. -/
theorem convolutionField_sub_mem (hp : CompleteOrthogonalIdempotents p) {level : ι → ℕ}
    (hdiff : ∀ T (z : ConfigPoint n 2), z.X = 0 → ∀ i j, level j ≤ level i → ∀ v,
      p j (K.diff T z (p i v)) = 0) (U : Finset (Root n 2)) {x : (configurationSpace n 2).Point}
    (hx : x.X = 0) {m : ℕ} {v : (forgetCopy n 2 1).fibreModule (kernelRep F K)}
    (hv : v ∈ levelSpace (fibreProj F hrep) level m) :
    convolutionField F K U x v - leadingField F K U x v ∈
      levelSpace (fibreProj F hrep) level (m + 1) := by
  refine mem_levelSpace.2 fun j hj => toFlag_injective (Subtype.ext (funext fun V => funext fun y =>
    ?_))
  have hc : ∀ i, level i < m → ∀ T y, (p i).lTensor F.carrier
      ((forgetCopy n 2 1).fibreConst (kernelRep F K) v T (flagPoint 1 x y)) = 0 := by
    intro i hi T y
    obtain ⟨U, V, rfl⟩ : ∃ U V, Root.join 1 U V = T := ⟨_, _, Root.join_parts 1 T⟩
    rw [fibreConst_flagPoint]
    split_ifs
    · rw [← toFlag_fibreProj hrep, mem_levelSpace.1 hv i hi]
      rfl
    · exact map_zero _
  rw [toFlag_fibreProj, toFlag_convolutionField_sub, map_smul]
  refine (congrArg (_ • ·) ?_).trans (smul_zero _)
  refine act_apply_mem (Q := LinearMap.ker ((p j).lTensor F.carrier))
    (isHomogeneous_secondField F K).parity (isParityRep_kernel F K).sign_sign fun T _ => ?_
  rw [← LinearMap.id_apply (R := ℂ) ((forgetCopy n 2 1).fibreConst (kernelRep F K) v _ _),
    ← sum_lTensor hp, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain h | h := lt_or_ge (level i) (level j)
  · rw [hc i (by omega), map_zero]
    exact Submodule.zero_mem _
  · generalize (forgetCopy n 2 1).fibreConst (kernelRep F K) v _ _ = w
    rw [LinearMap.mem_ker]
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul f u =>
      refine (congrArg (TensorProduct.mk ℂ F.carrier K.carrier _)
        (comap_diff_proj hdiff h T hx u)).trans (map_zero _)
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]

end Convolution

end FurtherNotions.OblomkovRozansky
