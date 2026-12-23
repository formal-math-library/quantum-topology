import Canon.KLR.Duality
import Canon.KLR.GrothendieckRing
import Canon.Lemmas.KLR.Examples
import Canon.Lemmas.GradedModule.Basic
import Canon.Lemmas.GradedModule.Shift
import Canon.Lemmas.KTheory.IdemOperations

/-!
# Lemmas on the duality of graded modules

The dual `GradedModuleCatB.dual φ hφ P` of a graded module over a graded ring with a
degree-preserving antiinvolution: its functoriality for isomorphisms, the dual of a shifted
module, the dual of the module cut out by a homogeneous idempotent matrix, which is cut out by
the twisted transpose with the opposite shifts, the dual of the regular module, the double
dual, and the class of the dual in the Grothendieck group. For the algebras `R(ν)`: the modules
`R(ν)` and `R(ν) 1_i` are self-dual, the bar involution of `K₀(R(ν))` sends the class of a
module to the class of its dual, and `R(i){s}` is self-dual only for `s = 0`.
-/

universe u v w

open CategoryTheory MulOpposite

namespace GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

section Basic

variable (φ : A →+* Aᵐᵒᵖ) (hφ : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → (φ a).unop ∈ 𝒜 m)
  {P P' : GradedModuleCatB 𝒜}

/-- The underlying linear map of an element of the dual. -/
def dualVal (f : dual φ hφ P) : P →ₗ[A] A := Subtype.val f

theorem dualVal_mem (f : dual φ hφ P) : dualVal φ hφ f ∈ ⨆ d, homDeg P d := Subtype.property f

theorem dualVal_injective : Function.Injective (dualVal φ hφ (P := P)) := Subtype.val_injective

@[simp]
theorem dualVal_add (f g : dual φ hφ P) :
    dualVal φ hφ (f + g) = dualVal φ hφ f + dualVal φ hφ g := rfl

@[simp]
theorem dualVal_zero : dualVal φ hφ (0 : dual φ hφ P) = 0 := rfl

theorem dualVal_smul_apply (a : A) (f : dual φ hφ P) (p : P) :
    dualVal φ hφ (a • f) p = dualVal φ hφ f p * (φ a).unop :=
  dualSMul_apply φ a _ p

theorem mem_dual_deg {f : dual φ hφ P} {d : ℤ} :
    f ∈ (dual φ hφ P).deg d ↔ dualVal φ hφ f ∈ homDeg P d := Iff.rfl

/-- An element of the dual from a sum of homogeneous maps. -/
def dualMk (f : P →ₗ[A] A) (hf : f ∈ ⨆ d, homDeg P d) : dual φ hφ P := ⟨f, hf⟩

@[simp]
theorem dualVal_dualMk (f : P →ₗ[A] A) (hf : f ∈ ⨆ d, homDeg P d) :
    dualVal φ hφ (dualMk φ hφ f hf) = f := rfl

end Basic

section Functorial

variable (φ : A →+* Aᵐᵒᵖ) (hφ : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → (φ a).unop ∈ 𝒜 m)
  {P P' P'' : GradedModuleCatB 𝒜}

theorem comp_mem_homDeg (g : P ⟶ P') {d : ℤ} {f : P' →ₗ[A] A} (hf : f ∈ homDeg P' d) :
    f.comp g.1 ∈ homDeg P d :=
  fun n x hx => hf n _ (g.2 n x hx)

theorem comp_mem_iSup_homDeg (g : P ⟶ P') {f : P' →ₗ[A] A} (hf : f ∈ ⨆ d, homDeg P' d) :
    f.comp g.1 ∈ ⨆ d, homDeg P d := by
  refine AddSubgroup.iSup_induction (homDeg P')
    (C := fun f => f.comp g.1 ∈ ⨆ d, homDeg P d) hf ?_ ?_ ?_
  · intro d f hf
    exact AddSubgroup.mem_iSup_of_mem d (comp_mem_homDeg g hf)
  · rw [LinearMap.zero_comp]
    exact zero_mem _
  · intro x y hx hy
    rw [LinearMap.add_comp]
    exact add_mem hx hy

/-- The dual of a morphism of graded modules: composition with it. -/
def dualMap (g : P ⟶ P') : dual φ hφ P' ⟶ dual φ hφ P :=
  ofLinearMap
    { toFun := fun f => dualMk φ hφ ((dualVal φ hφ f).comp g.1)
        (comp_mem_iSup_homDeg g (dualVal_mem φ hφ f))
      map_add' := fun _ _ => rfl
      map_smul' := fun a f => dualVal_injective φ hφ (LinearMap.ext fun p => by
        rw [RingHom.id_apply, dualVal_smul_apply]
        change dualVal φ hφ (a • f) (g.1 p) = _
        rw [dualVal_smul_apply]
        rfl) }
    (fun _ _ hf => comp_mem_homDeg g hf)

theorem dualVal_dualMap (g : P ⟶ P') (f : dual φ hφ P') :
    dualVal φ hφ ((dualMap φ hφ g).1 f) = (dualVal φ hφ f).comp g.1 := rfl

/-- Isomorphic graded modules have isomorphic duals. -/
def dualIso (e : P ≅ P') : dual φ hφ P' ≅ dual φ hφ P where
  hom := dualMap φ hφ e.hom
  inv := dualMap φ hφ e.inv
  hom_inv_id := hom_ext_apply fun f => dualVal_injective φ hφ (LinearMap.ext fun p => by
    rw [comp_apply, dualVal_dualMap, dualVal_dualMap, id_val]
    change dualVal φ hφ f (e.hom.1 (e.inv.1 p)) = dualVal φ hφ f p
    rw [← comp_apply, e.inv_hom_id, id_val]
    rfl)
  inv_hom_id := hom_ext_apply fun f => dualVal_injective φ hφ (LinearMap.ext fun p => by
    rw [comp_apply, dualVal_dualMap, dualVal_dualMap, id_val]
    change dualVal φ hφ f (e.inv.1 (e.hom.1 p)) = dualVal φ hφ f p
    rw [← comp_apply, e.hom_inv_id, id_val]
    rfl)

end Functorial

section Shift

variable (φ : A →+* Aᵐᵒᵖ) (hφ : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → (φ a).unop ∈ 𝒜 m)
  (P : GradedModuleCatB 𝒜) (a : ℤ)

/-- A linear map raises the degrees of `P{a}` by `d` exactly when it raises the degrees of `P`
by `d + a`. -/
theorem homDeg_shift (d : ℤ) : homDeg (P.shift a) d = homDeg P (d + a) := by
  ext f
  constructor
  · intro hf n x hx
    have hx' : x ∈ (P.shift a).deg (n + a) := by
      rw [mem_shift_deg, add_sub_cancel_right]; exact hx
    have h := hf (n + a) x hx'
    have e : n + a + d = n + (d + a) := by ring
    exact e ▸ h
  · intro hf n x hx
    have h := hf (n - a) x hx
    have e : n - a + (d + a) = n + d := by ring
    exact e ▸ h

/-- The sums of homogeneous linear maps on `P{a}` and on `P` are the same. -/
theorem iSup_homDeg_shift : ⨆ d, homDeg (P.shift a) d = ⨆ d, homDeg P d := by
  refine le_antisymm (iSup_le fun d => ?_) (iSup_le fun d => ?_)
  · rw [homDeg_shift]
    exact le_iSup (homDeg P) (d + a)
  · have h := homDeg_shift P a (d - a)
    rw [sub_add_cancel] at h
    rw [← h]
    exact le_iSup (homDeg (P.shift a)) (d - a)

theorem mem_iSup_homDeg_shift (f : P →ₗ[A] A) :
    (show P.shift a →ₗ[A] A from f) ∈ ⨆ d, homDeg (P.shift a) d ↔ f ∈ ⨆ d, homDeg P d := by
  rw [iSup_homDeg_shift]
  exact Iff.rfl

/-- An element of the dual of `P{a}` as an element of the dual of `P`, the same linear map. -/
def dualShiftFun (f : dual φ hφ (P.shift a)) : (dual φ hφ P).shift (-a) :=
  show dual φ hφ P from dualMk φ hφ (P := P)
    (show P →ₗ[A] A from dualVal φ hφ (P := P.shift a) f)
    ((mem_iSup_homDeg_shift P a _).1 (dualVal_mem φ hφ (P := P.shift a) f))

/-- An element of the dual of `P` as an element of the dual of `P{a}`, the same linear map. -/
def dualShiftInv (f : (dual φ hφ P).shift (-a)) : dual φ hφ (P.shift a) :=
  dualMk φ hφ (P := P.shift a)
    (show P.shift a →ₗ[A] A from dualVal φ hφ (P := P) (show dual φ hφ P from f))
    ((mem_iSup_homDeg_shift P a _).2 (dualVal_mem φ hφ (P := P) (show dual φ hφ P from f)))

theorem dualVal_dualShiftFun (f : dual φ hφ (P.shift a)) :
    dualVal φ hφ (P := P) (dualShiftFun φ hφ P a f) = dualVal φ hφ (P := P.shift a) f :=
  dualVal_dualMk φ hφ (P := P) _ _

theorem dualVal_dualShiftInv (f : (dual φ hφ P).shift (-a)) :
    dualVal φ hφ (P := P.shift a) (dualShiftInv φ hφ P a f) =
      dualVal φ hφ (P := P) (show dual φ hφ P from f) :=
  dualVal_dualMk φ hφ (P := P.shift a) _ _

theorem dualShiftFun_add (f g : dual φ hφ (P.shift a)) :
    dualShiftFun φ hφ P a (f + g) = dualShiftFun φ hφ P a f + dualShiftFun φ hφ P a g := by
  refine dualVal_injective φ hφ (P := P) ?_
  rw [dualVal_dualShiftFun]
  refine (dualVal_add φ hφ (P := P.shift a) f g).trans ?_
  refine Eq.trans ?_ (dualVal_add φ hφ (P := P) (dualShiftFun φ hφ P a f)
    (dualShiftFun φ hφ P a g)).symm
  rw [dualVal_dualShiftFun, dualVal_dualShiftFun]
  exact LinearMap.ext fun _ => rfl

theorem dualShiftFun_smul (c : A) (f : dual φ hφ (P.shift a)) :
    dualShiftFun φ hφ P a (c • f) = c • dualShiftFun φ hφ P a f := by
  refine dualVal_injective φ hφ (P := P) ?_
  rw [dualVal_dualShiftFun]
  refine LinearMap.ext fun p => ?_
  refine (dualVal_smul_apply φ hφ (P := P.shift a) c f p).trans ?_
  refine Eq.trans ?_ (dualVal_smul_apply φ hφ (P := P) c (dualShiftFun φ hφ P a f) p).symm
  rw [dualVal_dualShiftFun]
  rfl

theorem dualShiftInv_dualShiftFun (f : dual φ hφ (P.shift a)) :
    dualShiftInv φ hφ P a (dualShiftFun φ hφ P a f) = f := by
  refine dualVal_injective φ hφ (P := P.shift a) ?_
  rw [dualVal_dualShiftInv]
  exact dualVal_dualShiftFun φ hφ P a f

theorem dualShiftFun_dualShiftInv (f : (dual φ hφ P).shift (-a)) :
    dualShiftFun φ hφ P a (dualShiftInv φ hφ P a f) = f := by
  refine dualVal_injective φ hφ (P := P) ?_
  rw [dualVal_dualShiftFun]
  exact dualVal_dualShiftInv φ hφ P a f

/-- The dual of `P{a}` and the shift by `-a` of the dual of `P` have the same elements. -/
def dualShiftEquiv : dual φ hφ (P.shift a) ≃ₗ[A] (dual φ hφ P).shift (-a) where
  toFun := dualShiftFun φ hφ P a
  map_add' := dualShiftFun_add φ hφ P a
  map_smul' := dualShiftFun_smul φ hφ P a
  invFun := dualShiftInv φ hφ P a
  left_inv := dualShiftInv_dualShiftFun φ hφ P a
  right_inv := dualShiftFun_dualShiftInv φ hφ P a

theorem dualShiftEquiv_mem_deg (n : ℤ) (f : dual φ hφ (P.shift a)) :
    f ∈ (dual φ hφ (P.shift a)).deg n ↔
      dualShiftEquiv φ hφ P a f ∈ ((dual φ hφ P).shift (-a)).deg n := by
  have h : dualVal φ hφ (P := P) (dualShiftEquiv φ hφ P a f) =
      dualVal φ hφ (P := P.shift a) f := dualVal_dualShiftFun φ hφ P a f
  have h1 : f ∈ (dual φ hφ (P.shift a)).deg n ↔
      dualVal φ hφ (P := P.shift a) f ∈ homDeg P (n + a) := by
    rw [mem_dual_deg, homDeg_shift]
    exact Iff.rfl
  have h2 : dualShiftEquiv φ hφ P a f ∈ ((dual φ hφ P).shift (-a)).deg n ↔
      dualVal φ hφ (P := P) (dualShiftEquiv φ hφ P a f) ∈ homDeg P (n + a) := by
    refine (mem_shift_deg (-a) n (dual φ hφ P) _).trans ?_
    rw [sub_neg_eq_add]
    exact mem_dual_deg φ hφ (P := P)
  rw [h1, h2, h]
  exact Iff.rfl

/-- The dual of the shifted module `P{a}` is the dual of `P` shifted by `-a`. -/
theorem nonempty_dual_shift_iso :
    Nonempty (dual φ hφ (P.shift a) ≅ (dual φ hφ P).shift (-a)) :=
  ⟨isoOfLinearEquiv (dualShiftEquiv φ hφ P a) (dualShiftEquiv_mem_deg φ hφ P a)⟩

end Shift

section Regular

/-- An isomorphism of graded modules gives an isomorphism of their shifts. -/
theorem nonempty_shift_iso {M N : GradedModuleCatB 𝒜} (a : ℤ) (e : M ≅ N) :
    Nonempty (M.shift a ≅ N.shift a) :=
  ⟨(shiftFunctor 𝒜 a).mapIso e⟩

/-- Shifts of a graded module by equal integers are isomorphic. -/
theorem nonempty_shift_iso_of_eq (M : GradedModuleCatB 𝒜) {a b : ℤ} (h : a = b) :
    Nonempty (M.shift a ≅ M.shift b) := by
  subst h
  exact ⟨Iso.refl _⟩

/-- Over a nonzero graded ring without elements of negative degree, two shifts of the regular
module are isomorphic only if the shifts are equal. -/
theorem eq_of_regular_shift_iso (hneg : ∀ n : ℤ, n < 0 → ∀ x ∈ 𝒜 n, x = 0) (h1 : (1 : A) ≠ 0)
    {a b : ℤ} (e : (regular 𝒜).shift a ≅ (regular 𝒜).shift b) : a = b := by
  have key : ∀ {a b : ℤ}, ((regular 𝒜).shift a ≅ (regular 𝒜).shift b) → ¬ a < b := by
    intro a b e hab
    have hone : (show (regular 𝒜).shift a from (1 : A)) ∈ ((regular 𝒜).shift a).deg a := by
      change (1 : A) ∈ 𝒜 (a - a)
      rw [sub_self]
      exact SetLike.GradedOne.one_mem
    have h : (show A from e.hom.1 (show (regular 𝒜).shift a from (1 : A))) ∈ 𝒜 (a - b) :=
      e.hom.2 a _ hone
    have h0 : e.hom.1 (show (regular 𝒜).shift a from (1 : A)) = 0 :=
      hneg (a - b) (by omega) _ h
    have h2 : e.inv.1 (e.hom.1 (show (regular 𝒜).shift a from (1 : A))) = (1 : A) :=
      congrArg (fun f : (regular 𝒜).shift a ⟶ (regular 𝒜).shift a =>
        f.1 (show (regular 𝒜).shift a from (1 : A))) e.hom_inv_id
    rw [h0, map_zero] at h2
    exact h1 h2.symm
  rcases lt_trichotomy a b with h | h | h
  · exact absurd h (key e)
  · exact h
  · exact absurd h (key e.symm)

/-- Every linear map from a finitely generated graded module to the ring is a sum of homogeneous
linear maps. -/
theorem mem_iSup_homDeg_of_finite (P : GradedModuleCatB 𝒜) [Module.Finite A P] (f : P →ₗ[A] A) :
    f ∈ ⨆ d, homDeg P d := by
  obtain ⟨s, g, hg, h⟩ := exists_linearMap_sum_eq P (regular 𝒜) f
  have h' : f = ∑ a ∈ s, (show P →ₗ[A] A from g a) := h
  rw [h']
  refine sum_mem fun a _ => AddSubgroup.mem_iSup_of_mem (-a) fun n x hx => ?_
  have h1 : (show A from g a x) ∈ 𝒜 (n - a) := hg a n x hx
  rw [← sub_eq_add_neg]
  exact h1

end Regular

end GradedModuleCatB

namespace IdemModule

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

section Datum

open GradedModuleCatB (homDeg dualVal dualMk dualVal_smul_apply dualVal_injective iSup_deg)

variable (φ : A →+* Aᵐᵒᵖ) (hφ : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → (φ a).unop ∈ 𝒜 m)
  (ψ : A →+ A) (hψ : ∀ a b, ψ (a * b) = ψ b * ψ a)
  (hdeg : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → ψ a ∈ 𝒜 m) (hφψ : ∀ a, (φ a).unop = ψ a)
  (hinv : ∀ a, ψ (ψ a) = a) {ι : Type} [Fintype ι] [DecidableEq ι] (P : Datum 𝒜 ι)

/-- The vector of a linear form `f` on the module cut out by `p`: its entries are the
`ψ (f (row i))`. -/
def dualVec (f : carrier P.matrix →ₗ[A] A) : ι → A := fun i => ψ (f (row P.idem i))

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
theorem row_eq_sum (j : ι) : row P.idem j = ∑ i, P.matrix j i • row P.idem i := by
  have h := sum_smul_row P.idem (row P.idem j)
  simp only [coe_row] at h
  exact h.symm

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
include hψ in
theorem dualVec_mem (f : carrier P.matrix →ₗ[A] A) :
    dualVec ψ P f ∈ carrier (IdemModule.dual ψ P.matrix) := by
  rw [mem_carrier]
  funext j
  have h1 : f (row P.idem j) = ∑ i, P.matrix j i * f (row P.idem i) := by
    conv_lhs => rw [row_eq_sum P j]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  simp only [Matrix.vecMul, dotProduct, dual_apply, dualVec]
  rw [h1, map_sum]
  exact Finset.sum_congr rfl fun i _ => (hψ _ _).symm

/-- The linear form on the module cut out by `p` with the vector `w`:
`v ↦ ∑ i, v i * ψ (w i)`. -/
def formOf (w : ι → A) : carrier P.matrix →ₗ[A] A :=
  ∑ i, (LinearMap.toSpanSingleton A A (ψ (w i))).comp
    ((LinearMap.proj i).comp (carrier P.matrix).subtype)

omit [AddSubgroupClass σ A] [GradedRing 𝒜] [DecidableEq ι] in
theorem formOf_apply (w : ι → A) (v : carrier P.matrix) :
    formOf ψ P w v = ∑ i, (v : ι → A) i * ψ (w i) := by
  simp [formOf, LinearMap.toSpanSingleton_apply]

omit [AddSubgroupClass σ A] [GradedRing 𝒜] [DecidableEq ι] in
theorem formOf_add (w w' : ι → A) : formOf ψ P (w + w') = formOf ψ P w + formOf ψ P w' :=
  LinearMap.ext fun v => by
    rw [LinearMap.add_apply, formOf_apply, formOf_apply, formOf_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, map_add, mul_add]

omit [AddSubgroupClass σ A] [GradedRing 𝒜] [DecidableEq ι] in
theorem formOf_zero : formOf ψ P (0 : ι → A) = 0 :=
  LinearMap.ext fun v => by
    rw [formOf_apply]
    simp

omit [DecidableEq ι] in
include hdeg in
theorem formOf_apply_mem {m n : ℤ} {w : ι → A} (hw : ∀ i, w i ∈ 𝒜 (m - (-P.shift) i))
    (v : carrier P.matrix) (hv : ∀ i, (v : ι → A) i ∈ 𝒜 (n - P.shift i)) :
    formOf ψ P w v ∈ 𝒜 (n + m) := by
  rw [formOf_apply]
  refine sum_mem fun i _ => ?_
  have h2 := SetLike.mul_mem_graded (hv i) (hdeg _ _ (hw i))
  have e : n - P.shift i + (m - (-P.shift) i) = n + m := by
    simp only [Pi.neg_apply]; ring
  exact e ▸ h2

omit [DecidableEq ι] in
include hdeg in
theorem formOf_mem_homDeg {m : ℤ} {w : ι → A} (hw : ∀ i, w i ∈ 𝒜 (m - (-P.shift) i)) :
    (show P.module →ₗ[A] A from formOf ψ P w) ∈ homDeg P.module m :=
  fun _ v hv => formOf_apply_mem ψ hdeg P hw v hv

omit [DecidableEq ι] in
include hψ hdeg in
theorem formOf_mem (w : carrier (IdemModule.dual ψ P.matrix)) :
    (show P.module →ₗ[A] A from formOf ψ P (w : ι → A)) ∈ ⨆ d, homDeg P.module d := by
  have hw : (show (P.dual ψ hψ hdeg).module from w) ∈
      ⨆ n, (P.dual ψ hψ hdeg).module.deg n := by
    rw [iSup_deg]; exact AddSubgroup.mem_top _
  refine AddSubgroup.iSup_induction (P.dual ψ hψ hdeg).module.deg
    (C := fun x => (show P.module →ₗ[A] A from
      formOf ψ P ((show carrier (IdemModule.dual ψ P.matrix) from x) : ι → A)) ∈
        ⨆ d, homDeg P.module d) hw ?_ ?_ ?_
  · intro m x hx
    exact AddSubgroup.mem_iSup_of_mem m (formOf_mem_homDeg ψ hdeg P hx)
  · have h0 : formOf ψ P (0 : ι → A) = 0 := formOf_zero ψ P
    have h1 : (show P.module →ₗ[A] A from formOf ψ P (0 : ι → A)) = 0 := h0
    change (show P.module →ₗ[A] A from formOf ψ P (0 : ι → A)) ∈ _
    rw [h1]
    exact zero_mem _
  · intro x y hx hy
    have h1 : (show P.module →ₗ[A] A from formOf ψ P
        (((show carrier (IdemModule.dual ψ P.matrix) from x) : ι → A) +
          ((show carrier (IdemModule.dual ψ P.matrix) from y) : ι → A))) =
        (show P.module →ₗ[A] A from formOf ψ P
          ((show carrier (IdemModule.dual ψ P.matrix) from x) : ι → A)) +
        (show P.module →ₗ[A] A from formOf ψ P
          ((show carrier (IdemModule.dual ψ P.matrix) from y) : ι → A)) :=
      formOf_add ψ P _ _
    change (show P.module →ₗ[A] A from formOf ψ P
        (((show carrier (IdemModule.dual ψ P.matrix) from x) : ι → A) +
          ((show carrier (IdemModule.dual ψ P.matrix) from y) : ι → A))) ∈ _
    rw [h1]
    exact add_mem hx hy

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
include hinv in
theorem formOf_dualVec (f : carrier P.matrix →ₗ[A] A) : formOf ψ P (dualVec ψ P f) = f :=
  LinearMap.ext fun v => by
    rw [formOf_apply]
    simp only [dualVec, hinv]
    conv_rhs => rw [← sum_smul_row P.idem v, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
include hψ hinv in
theorem dualVec_formOf (w : carrier (IdemModule.dual ψ P.matrix)) :
    dualVec ψ P (formOf ψ P (w : ι → A)) = (w : ι → A) := by
  funext i
  have hw : Matrix.vecMul (w : ι → A) (IdemModule.dual ψ P.matrix) = (w : ι → A) :=
    mem_carrier.1 w.2
  rw [dualVec, formOf_apply, map_sum]
  conv_rhs => rw [← hw]
  simp only [Matrix.vecMul, dotProduct, dual_apply, coe_row]
  exact Finset.sum_congr rfl fun j _ => by rw [hψ, hinv]

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
theorem dualVec_add (f g : carrier P.matrix →ₗ[A] A) :
    dualVec ψ P (f + g) = dualVec ψ P f + dualVec ψ P g :=
  funext fun i => by
    simp only [dualVec, LinearMap.add_apply, map_add, Pi.add_apply]

/-- The vector in the module cut out by the transposed matrix of an element of the dual. -/
def dualDatumFun (f : GradedModuleCatB.dual φ hφ P.module) : carrier (IdemModule.dual ψ P.matrix) :=
  ⟨dualVec ψ P (show carrier P.matrix →ₗ[A] A from dualVal φ hφ f), dualVec_mem ψ hψ P _⟩

include hψ hdeg in
/-- The element of the dual with a given vector in the module cut out by the transposed
matrix. -/
def dualDatumInv (w : carrier (IdemModule.dual ψ P.matrix)) :
    GradedModuleCatB.dual φ hφ P.module :=
  dualMk φ hφ (show P.module →ₗ[A] A from formOf ψ P (w : ι → A)) (formOf_mem ψ hψ hdeg P w)

include hφψ hinv in
/-- The dual of the module cut out by a homogeneous idempotent matrix `p` with shifts `d` is the
module cut out by the transpose of `ψ(p)` with the shifts `-d`. -/
def dualDatumEquiv :
    GradedModuleCatB.dual φ hφ P.module ≃ₗ[A] (P.dual ψ hψ hdeg).module where
  toFun f := show carrier (IdemModule.dual ψ P.matrix) from dualDatumFun φ hφ ψ hψ P f
  map_add' f g := Subtype.ext (dualVec_add ψ P _ _)
  map_smul' a f := Subtype.ext (funext fun i => by
    have h := dualVal_smul_apply φ hφ a f (show P.module from row P.idem i)
    change ψ (dualVal φ hφ (a • f) (show P.module from row P.idem i)) =
      a * ψ (dualVal φ hφ f (show P.module from row P.idem i))
    rw [h, hφψ, hψ, hinv])
  invFun w := dualDatumInv φ hφ ψ hψ hdeg P (show carrier (IdemModule.dual ψ P.matrix) from w)
  left_inv f := dualVal_injective φ hφ (formOf_dualVec ψ hinv P _)
  right_inv w := Subtype.ext (dualVec_formOf ψ hψ hinv P _)

include hφψ hinv in
theorem dualDatumEquiv_mem_deg (n : ℤ) (f : GradedModuleCatB.dual φ hφ P.module) :
    f ∈ (GradedModuleCatB.dual φ hφ P.module).deg n ↔
      dualDatumEquiv φ hφ ψ hψ hdeg hφψ hinv P f ∈ (P.dual ψ hψ hdeg).module.deg n := by
  constructor
  · intro hf i
    have h1 := hf (P.shift i) (show P.module from row P.idem i) (row_mem_piece 𝒜 P.idem P.homog i)
    have e : P.shift i + n = n - (-P.shift) i := by simp only [Pi.neg_apply]; ring
    exact hdeg _ _ (e ▸ h1)
  · intro hf
    have h1 := formOf_mem_homDeg ψ hdeg P (w := dualVec ψ P
      (show carrier P.matrix →ₗ[A] A from dualVal φ hφ f)) hf
    have h2 : formOf ψ P (dualVec ψ P (show carrier P.matrix →ₗ[A] A from dualVal φ hφ f)) =
        (show carrier P.matrix →ₗ[A] A from dualVal φ hφ f) := formOf_dualVec ψ hinv P _
    rw [h2] at h1
    exact h1

include hφψ hinv in
/-- The dual of the module cut out by a homogeneous idempotent matrix `p` with shifts `d` is
isomorphic, as a graded module, to the module cut out by the transpose of `ψ(p)` with the
shifts `-d`. -/
theorem nonempty_dual_module_iso :
    Nonempty (GradedModuleCatB.dual φ hφ P.module ≅ (P.dual ψ hψ hdeg).module) :=
  ⟨GradedModuleCatB.isoOfLinearEquiv (dualDatumEquiv φ hφ ψ hψ hdeg hφψ hinv P)
    (dualDatumEquiv_mem_deg φ hφ ψ hψ hdeg hφψ hinv P)⟩

end Datum

end IdemModule

namespace IdemModule

namespace Datum

open GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜] {ι : Type} [Fintype ι]

/-- The dual of the datum of `A e {a}` is the datum of `A ψ(e) {-a}`. -/
theorem dual_single (ψ : A →+ A) (hψ : ∀ a b, ψ (a * b) = ψ b * ψ a)
    (hdeg : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → ψ a ∈ 𝒜 m) (e : A) (he : e * e = e) (he0 : e ∈ 𝒜 0)
    (a : ℤ) :
    (single e he he0 a).dual ψ hψ hdeg =
      single (ψ e) (by rw [← hψ, he]) (hdeg 0 e he0) (-a) :=
  ext' rfl rfl

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
/-- Dualizing a homogeneous idempotent matrix twice along an involution gives it back. -/
theorem dual_dual (ψ : A →+ A) (hψ : ∀ a b, ψ (a * b) = ψ b * ψ a)
    (hdeg : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → ψ a ∈ 𝒜 m) (hinv : ∀ a, ψ (ψ a) = a)
    (P : Datum 𝒜 ι) : (P.dual ψ hψ hdeg).dual ψ hψ hdeg = P :=
  ext' (neg_neg P.shift) (Matrix.ext fun i j => by
    change ψ (ψ (P.matrix i j)) = P.matrix i j
    exact hinv _)

/-- The regular module is the module cut out by the matrix of size one with entry `1` and
shift `0`. -/
theorem nonempty_regular_iso_single :
    Nonempty (regular 𝒜 ≅ (single (1 : A) (one_mul 1) SetLike.GradedOne.one_mem 0).module) := by
  let e : A ≃ₗ[A] carrier (Matrix.of fun _ _ : Unit => (1 : A)) :=
    { toFun := fun a => ⟨fun _ => a, by
        rw [mem_carrier]
        funext j
        simp [Matrix.vecMul, dotProduct]⟩
      map_add' := fun a b => rfl
      map_smul' := fun r a => rfl
      invFun := fun v => v.1 ()
      left_inv := fun a => rfl
      right_inv := fun v => Subtype.ext (funext fun _ => rfl) }
  refine ⟨isoOfLinearEquiv (M := regular 𝒜)
    (N := (single (1 : A) (one_mul 1) SetLike.GradedOne.one_mem 0).module) e
    fun n x => ⟨fun hx i => ?_, fun hx => ?_⟩⟩
  · change x ∈ 𝒜 (n - 0)
    rw [sub_zero]
    exact hx
  · have h : x ∈ 𝒜 (n - 0) := hx ()
    rw [sub_zero] at h
    exact h

end Datum

end IdemModule

namespace GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

section Projective

open IdemModule KTheory

variable (φ : A →+* Aᵐᵒᵖ) (hφ : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → (φ a).unop ∈ 𝒜 m)
  (ψ : A →+ A) (hψ : ∀ a b, ψ (a * b) = ψ b * ψ a)
  (hdeg : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → ψ a ∈ 𝒜 m) (hφψ : ∀ a, (φ a).unop = ψ a)
  (hinv : ∀ a, ψ (ψ a) = a)

include ψ hψ hdeg hφψ hinv in
/-- The dual of a finitely generated graded projective module is finitely generated
projective. -/
theorem isFGProjective_dual {M : GradedModuleCatB 𝒜} (hM : isFGProjective 𝒜 M) :
    isFGProjective 𝒜 (dual φ hφ M) := by
  classical
  obtain ⟨n, P, ⟨e⟩⟩ := Datum.exists_iso_module ⟨M, hM⟩
  obtain ⟨e'⟩ := nonempty_dual_module_iso φ hφ ψ hψ hdeg hφψ hinv P
  exact isFGProjective_of_iso ((dualIso φ hφ e).symm ≪≫ e').symm
    (P.dual ψ hψ hdeg).isFGProjective_module

include hφψ hinv in
/-- The class of the dual of a finitely generated graded projective module is the image of its
class under the homomorphism `dualHom` given on idempotent matrices by the twisted transpose. -/
theorem of_dual {M : GradedModuleCatB 𝒜} (hM : isFGProjective 𝒜 M)
    (hM' : isFGProjective 𝒜 (dual φ hφ M)) :
    GradedK0.of (dual φ hφ M) hM' = GradedK0.dualHom ψ hψ hdeg (GradedK0.of M hM) := by
  classical
  obtain ⟨n, P, ⟨e⟩⟩ := Datum.exists_iso_module ⟨M, hM⟩
  obtain ⟨e'⟩ := nonempty_dual_module_iso φ hφ ψ hψ hdeg hφψ hinv P
  have h1 : GradedK0.of M hM = GradedK0.ofIdem P :=
    GradedK0.of_eq_of_iso e hM P.isFGProjective_module
  have h2 : GradedK0.of (dual φ hφ M) hM' = GradedK0.ofIdem (P.dual ψ hψ hdeg) :=
    GradedK0.of_eq_of_iso ((dualIso φ hφ e).symm ≪≫ e') hM'
      (P.dual ψ hψ hdeg).isFGProjective_module
  rw [h1, h2, GradedK0.dualHom_ofIdem]

end Projective

section Involution

open IdemModule KTheory

variable (φ : A →+* Aᵐᵒᵖ) (hφ : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → (φ a).unop ∈ 𝒜 m)
  (ψ : A →+ A) (hψ : ∀ a b, ψ (a * b) = ψ b * ψ a)
  (hdeg : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → ψ a ∈ 𝒜 m) (hφψ : ∀ a, (φ a).unop = ψ a)
  (hinv : ∀ a, ψ (ψ a) = a)

include hφψ hinv in
/-- The dual of `A e {a}` is `A ψ(e) {-a}`. -/
theorem nonempty_dual_single_iso (e : A) (he : e * e = e) (he0 : e ∈ 𝒜 0) (a : ℤ) :
    Nonempty (dual φ hφ (Datum.single e he he0 a).module ≅
      (Datum.single (ψ e) (by rw [← hψ, he]) (hdeg 0 e he0) (-a)).module) := by
  classical
  have h := nonempty_dual_module_iso φ hφ ψ hψ hdeg hφψ hinv (Datum.single e he he0 a)
  rw [Datum.dual_single] at h
  exact h

include ψ hψ hdeg hφψ hinv in
/-- The dual of the regular module is the regular module, when `ψ(1) = 1`. -/
theorem nonempty_dual_regular_iso (h1 : ψ 1 = 1) :
    Nonempty (dual φ hφ (regular 𝒜) ≅ regular 𝒜) := by
  obtain ⟨e⟩ := Datum.nonempty_regular_iso_single (𝒜 := 𝒜)
  obtain ⟨e'⟩ := nonempty_dual_single_iso φ hφ ψ hψ hdeg hφψ hinv (1 : A) (one_mul 1)
    SetLike.GradedOne.one_mem 0
  have h2 : Datum.single (ψ 1) (by rw [← hψ, one_mul]) (hdeg 0 1 SetLike.GradedOne.one_mem)
      (-0) = Datum.single (1 : A) (one_mul 1) SetLike.GradedOne.one_mem 0 :=
    Datum.ext' (funext fun _ => neg_zero) (Matrix.ext fun _ _ => h1)
  rw [h2] at e'
  exact ⟨(dualIso φ hφ e).symm ≪≫ e' ≪≫ e.symm⟩

include ψ hψ hdeg hφψ hinv in
/-- A finitely generated graded projective module is isomorphic to its double dual. -/
theorem nonempty_dual_dual_iso {M : GradedModuleCatB 𝒜} (hM : isFGProjective 𝒜 M) :
    Nonempty (dual φ hφ (dual φ hφ M) ≅ M) := by
  classical
  obtain ⟨n, P, ⟨e⟩⟩ := Datum.exists_iso_module ⟨M, hM⟩
  obtain ⟨e'⟩ := nonempty_dual_module_iso φ hφ ψ hψ hdeg hφψ hinv P
  obtain ⟨e''⟩ := nonempty_dual_module_iso φ hφ ψ hψ hdeg hφψ hinv (P.dual ψ hψ hdeg)
  rw [Datum.dual_dual ψ hψ hdeg hinv] at e''
  exact ⟨(dualIso φ hφ ((dualIso φ hφ e).symm ≪≫ e')).symm ≪≫ e'' ≪≫ e.symm⟩

end Involution

end GradedModuleCatB

namespace KLRAlgebra

open GradedModuleCatB KTheory IdemModule

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]
  [hc : Fact (∀ i j, c i j = c j i)] (ν : Multiset I)

/-- Isomorphic graded modules have isomorphic duals. -/
theorem nonempty_dual_iso {P P' : GradedModuleCatB (grading c Q ν)} (e : P ≅ P') :
    Nonempty (projectiveDual c Q ν P ≅ projectiveDual c Q ν P') :=
  ⟨dualIso (psiOp Q ν) (psiOp_mem_grading c Q ν) e.symm⟩

/-- A graded module isomorphic to a self-dual one is self-dual. -/
theorem IsSelfDual.of_iso {P P' : GradedModuleCatB (grading c Q ν)} (h : IsSelfDual c Q ν P)
    (e : P ≅ P') : IsSelfDual c Q ν P' := by
  obtain ⟨f⟩ := h
  obtain ⟨g⟩ := nonempty_dual_iso c Q ν e
  exact ⟨e.symm ≪≫ f ≪≫ g⟩

/-- The dual of `P{a}` is the dual of `P` shifted by `-a`. -/
theorem nonempty_dual_shift_iso (P : GradedModuleCatB (grading c Q ν)) (a : ℤ) :
    Nonempty (projectiveDual c Q ν (P.shift a) ≅ (projectiveDual c Q ν P).shift (-a)) :=
  GradedModuleCatB.nonempty_dual_shift_iso (psiOp Q ν) (psiOp_mem_grading c Q ν) P a

/-- The dual of a finitely generated graded projective module is finitely generated
projective. -/
theorem isFGProjective_dual {P : GradedModuleCatB (grading c Q ν)}
    (hP : isFGProjective (grading c Q ν) P) :
    isFGProjective (grading c Q ν) (projectiveDual c Q ν P) :=
  GradedModuleCatB.isFGProjective_dual (psiOp Q ν) (psiOp_mem_grading c Q ν)
    (psi Q ν).toAddMonoidHom (psi_mul Q) (fun _ _ hx => psi_mem_grading Q c hc.out hx)
    (fun _ => rfl) (psi_psi Q) hP

/-- A finitely generated graded projective module is isomorphic to its double dual. -/
theorem nonempty_dual_dual_iso {P : GradedModuleCatB (grading c Q ν)}
    (hP : isFGProjective (grading c Q ν) P) :
    Nonempty (projectiveDual c Q ν (projectiveDual c Q ν P) ≅ P) :=
  GradedModuleCatB.nonempty_dual_dual_iso (psiOp Q ν) (psiOp_mem_grading c Q ν)
    (psi Q ν).toAddMonoidHom (psi_mul Q) (fun _ _ hx => psi_mem_grading Q c hc.out hx)
    (fun _ => rfl) (psi_psi Q) hP

/-- The dual of `R(ν)` as a module over itself is `R(ν)`. -/
theorem nonempty_dual_regular_iso :
    Nonempty (projectiveDual c Q ν (regular (grading c Q ν)) ≅ regular (grading c Q ν)) :=
  GradedModuleCatB.nonempty_dual_regular_iso (psiOp Q ν) (psiOp_mem_grading c Q ν)
    (psi Q ν).toAddMonoidHom (psi_mul Q) (fun _ _ hx => psi_mem_grading Q c hc.out hx)
    (fun _ => rfl) (psi_psi Q) (psi_one Q)

/-- The module `R(ν)` is self-dual. -/
theorem isSelfDual_regular : IsSelfDual c Q ν (regular (grading c Q ν)) := by
  obtain ⟨e⟩ := nonempty_dual_regular_iso c Q ν
  exact ⟨e.symm⟩

/-- The dual of `R(ν) e {a}`, for an idempotent `e` of degree `0`, is `R(ν) ψ(e) {-a}`. -/
theorem nonempty_dual_single_iso (e : KLRAlgebra Q ν) (he : e * e = e)
    (he0 : e ∈ grading c Q ν 0) (a : ℤ) :
    Nonempty (projectiveDual c Q ν (Datum.single e he he0 a).module ≅
      (Datum.single (psi Q ν e) (by rw [← psi_mul, he]) (psi_mem_grading Q c hc.out he0)
        (-a)).module) :=
  GradedModuleCatB.nonempty_dual_single_iso (psiOp Q ν) (psiOp_mem_grading c Q ν)
    (psi Q ν).toAddMonoidHom (psi_mul Q) (fun _ _ hx => psi_mem_grading Q c hc.out hx)
    (fun _ => rfl) (psi_psi Q) e he he0 a

/-- The dual of `P_i{a} = R(ν) 1_i {a}` is `P_i{-a}`. -/
theorem nonempty_dual_single_idem_iso (i : Seq ν) (a : ℤ) :
    Nonempty (projectiveDual c Q ν (Datum.single (idem Q i) (idem_mul_idem Q i)
        (idem_mem_grading c Q ν i) a).module ≅
      (Datum.single (idem Q i) (idem_mul_idem Q i) (idem_mem_grading c Q ν i) (-a)).module) := by
  obtain ⟨e⟩ := nonempty_dual_single_iso c Q ν (idem Q i) (idem_mul_idem Q i)
    (idem_mem_grading c Q ν i) a
  have h : Datum.single (𝒜 := grading c Q ν) (psi Q ν (idem Q i))
      (by rw [← psi_mul, idem_mul_idem])
      (psi_mem_grading Q c hc.out (idem_mem_grading c Q ν i)) (-a) =
      Datum.single (idem Q i) (idem_mul_idem Q i) (idem_mem_grading c Q ν i) (-a) :=
    Datum.ext' (𝒜 := grading c Q ν) rfl (Matrix.ext fun _ _ => psi_idem Q i)
  rw [h] at e
  exact ⟨e⟩

/-- A map induced by the duality sends the class of a finitely generated graded projective
module to the class of its dual. -/
theorem K0.IsBar.apply_of {β : K₀ c Q ν →+ K₀ c Q ν} (h : K0.IsBar c Q ν β)
    {P : GradedModuleCatB (grading c Q ν)} (hP : isFGProjective (grading c Q ν) P) :
    β (GradedK0.of P hP) = GradedK0.of (projectiveDual c Q ν P) (isFGProjective_dual c Q ν hP) := by
  have hβ : β = GradedK0.dualHom (𝒜 := grading c Q ν) (psi Q ν).toAddMonoidHom (psi_mul Q)
      (fun _ _ hx => psi_mem_grading Q c hc.out hx) := by
    refine GradedK0.hom_ext_ofMatrix fun n d p hp hd => ?_
    have h1 := h (Fin n) d p hp hd (IdemModule.dual (psi Q ν).toAddMonoidHom p)
      (Datum.dual (psi Q ν).toAddMonoidHom (psi_mul Q)
        (fun _ _ hx => psi_mem_grading Q c hc.out hx) ⟨d, p, hp, hd⟩).idem
      (Datum.dual (psi Q ν).toAddMonoidHom (psi_mul Q)
        (fun _ _ hx => psi_mem_grading Q c hc.out hx) ⟨d, p, hp, hd⟩).homog (fun _ _ => rfl)
    rw [h1]
    exact (GradedK0.dualHom_ofIdem (psi Q ν).toAddMonoidHom (psi_mul Q)
      (fun _ _ hx => psi_mem_grading Q c hc.out hx) (P := ⟨d, p, hp, hd⟩)).symm
  rw [hβ]
  exact (GradedModuleCatB.of_dual (psiOp Q ν) (psiOp_mem_grading c Q ν)
    (psi Q ν).toAddMonoidHom (psi_mul Q) (fun _ _ hx => psi_mem_grading Q c hc.out hx)
    (fun _ => rfl) (psi_psi Q) hP _).symm

/-- The bar involution sends the class of a finitely generated graded projective module to the
class of its dual. -/
theorem K0.bar_of_of [DecidableEq I] {P : GradedModuleCatB (grading c Q ν)}
    (hP : isFGProjective (grading c Q ν) P) :
    K0.bar c Q (DirectSum.of (K₀ c Q) ν (GradedK0.of P hP)) =
      DirectSum.of (K₀ c Q) ν
        (GradedK0.of (projectiveDual c Q ν P) (isFGProjective_dual c Q ν hP)) :=
  (DirectSum.map_of _ ν _).trans (congrArg (DirectSum.of (K₀ c Q) ν)
    (K0.IsBar.apply_of c Q ν (K0.exists_isBar c Q ν).choose_spec hP))

/-- The bar involution fixes the class of a self-dual finitely generated graded projective
module. -/
theorem IsSelfDual.bar_of [DecidableEq I] {P : GradedModuleCatB (grading c Q ν)}
    (h : IsSelfDual c Q ν P) (hP : isFGProjective (grading c Q ν) P) :
    K0.bar c Q (DirectSum.of (K₀ c Q) ν (GradedK0.of P hP)) =
      DirectSum.of (K₀ c Q) ν (GradedK0.of P hP) := by
  obtain ⟨e⟩ := h
  rw [K0.bar_of_of]
  exact congrArg (DirectSum.of (K₀ c Q) ν) (GradedK0.of_eq_of_iso e.symm _ hP)

/-- For a finitely generated graded module `P`, every `R(ν)`-linear map `P → R(ν)` is an
element of the dual. -/
theorem exists_dual_eq (P : GradedModuleCatB (grading c Q ν)) [Module.Finite (KLRAlgebra Q ν) P]
    (g : P →ₗ[KLRAlgebra Q ν] KLRAlgebra Q ν) : ∃ f : projectiveDual c Q ν P, f.1 = g :=
  ⟨⟨g, mem_iSup_homDeg_of_finite P g⟩, rfl⟩

omit [Fact (IsHomogeneous c Q)] hc in
/-- The algebra `R(i) = k[x]` has no elements of negative degree when `i · i ≥ 0`. -/
theorem eq_zero_of_mem_grading_singleton_of_neg (i : I) (hi : 0 ≤ c i i) {d : ℤ} (hd : d < 0)
    {x : KLRAlgebra Q ({i} : Multiset I)} (hx : x ∈ grading c Q ({i} : Multiset I) d) :
    x = 0 := by
  have hempty : {y : KLRAlgebra Q ({i} : Multiset I) | ∃ l : List (Gen ({i} : Multiset I)),
      (l.map (genDegree c)).sum = d ∧
      y = (l.map fun g => mk Q (FreeAlgebra.ι k g)).prod} = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro y ⟨l, hl, -⟩
    have hnonneg : 0 ≤ (l.map (genDegree c)).sum := by
      refine List.sum_nonneg fun z hz => ?_
      obtain ⟨g, -, rfl⟩ := List.mem_map.1 hz
      rcases g with s | ⟨a, s⟩ | ⟨a, s⟩
      · exact le_rfl
      · have hs : s a = i := Multiset.mem_singleton.1 (Seq.mem s a)
        change 0 ≤ c (s a) (s a)
        rw [hs]
        exact hi
      · exact (not_fin_singleton i a).elim
    omega
  rw [grading, hempty, Submodule.span_empty] at hx
  exact hx

omit [Fact (IsHomogeneous c Q)] hc in
/-- The algebra `R(i)` over a nonzero ring is not zero. -/
theorem one_ne_zero_singleton [Nontrivial k] (i : I) :
    (1 : KLRAlgebra Q ({i} : Multiset I)) ≠ 0 := fun h => by
  have h1 := congrArg (toPolynomial Q i) h
  rw [map_one, map_zero] at h1
  exact one_ne_zero h1

/-- Over an algebra `R(ν)` that is not zero and has no elements of negative degree, the shifted
module `R(ν){s}` is self-dual only for `s = 0`. -/
theorem isSelfDual_regular_shift_iff_of_nonneg
    (hneg : ∀ n : ℤ, n < 0 → ∀ x ∈ grading c Q ν n, x = 0) (h1 : (1 : KLRAlgebra Q ν) ≠ 0)
    (s : ℤ) : IsSelfDual c Q ν ((regular (grading c Q ν)).shift s) ↔ s = 0 := by
  obtain ⟨e1⟩ := nonempty_dual_shift_iso c Q ν (regular (grading c Q ν)) s
  obtain ⟨e2⟩ := nonempty_dual_regular_iso c Q ν
  obtain ⟨e3⟩ := nonempty_shift_iso (-s) e2
  constructor
  · rintro ⟨e⟩
    have h := eq_of_regular_shift_iso hneg h1 (e ≪≫ e1 ≪≫ e3)
    omega
  · rintro rfl
    obtain ⟨e4⟩ := nonempty_shift_iso (-0) e2
    obtain ⟨e5⟩ := nonempty_shift_iso_of_eq (regular (grading c Q ν)) (neg_zero (G := ℤ))
    exact ⟨(e5.symm ≪≫ e4.symm ≪≫ e1.symm : _ ≅ _)⟩

/-- Over `R(i) = k[x]`, the shifted module `R(i){s}` is self-dual only for `s = 0`. -/
theorem isSelfDual_regular_shift_iff [Nontrivial k] (i : I) (hi : 0 ≤ c i i) (s : ℤ) :
    IsSelfDual c Q {i} ((regular (grading c Q ({i} : Multiset I))).shift s) ↔ s = 0 :=
  isSelfDual_regular_shift_iff_of_nonneg c Q {i}
    (fun _ hn _ hx => eq_zero_of_mem_grading_singleton_of_neg c Q i hi hn hx)
    (one_ne_zero_singleton Q i) s

omit [Fact (IsHomogeneous c Q)] hc in
/-- Over a nonzero ring, the algebra `R(0) = k` is not zero. -/
theorem one_ne_zero_zero [Nontrivial k] : (1 : KLRAlgebra Q (0 : Multiset I)) ≠ 0 := fun h =>
  one_ne_zero (α := k) ((algebraMap_zero_bijective Q (I := I)).1 (by rw [map_one, map_zero, h]))

omit hc in
/-- The algebra `R(0) = k` has no elements of degree other than `0`. -/
theorem eq_zero_of_mem_grading_zero_of_ne {d : ℤ} (hd : d ≠ 0)
    {x : KLRAlgebra Q (0 : Multiset I)} (hx : x ∈ grading c Q (0 : Multiset I) d) : x = 0 := by
  have h0 : x ∈ grading c Q (0 : Multiset I) 0 := by
    obtain ⟨r, rfl⟩ := (algebraMap_zero_bijective Q).2 x
    exact SetLike.algebraMap_mem_graded (grading c Q 0) r
  exact eq_zero_of_mem_deg_of_mem_deg (regular (grading c Q (0 : Multiset I))) hd hx h0

/-- Over `R(0) = k`, the shifted module `R(0){s}` is self-dual only for `s = 0`. -/
theorem isSelfDual_regular_zero_shift_iff [Nontrivial k] (s : ℤ) :
    IsSelfDual c Q 0 ((regular (grading c Q (0 : Multiset I))).shift s) ↔ s = 0 :=
  isSelfDual_regular_shift_iff_of_nonneg c Q 0
    (fun _ hn _ hx => eq_zero_of_mem_grading_zero_of_ne c Q hn.ne hx) (one_ne_zero_zero Q) s

/-- The shifted module `P{s}` is self-dual exactly when the dual of `P` is `P{2s}`. -/
theorem isSelfDual_shift_iff (P : GradedModuleCatB (grading c Q ν)) (s : ℤ) :
    IsSelfDual c Q ν (P.shift s) ↔ Nonempty (P.shift (2 * s) ≅ projectiveDual c Q ν P) := by
  obtain ⟨e1⟩ := nonempty_dual_shift_iso c Q ν P s
  constructor
  · rintro ⟨e⟩
    obtain ⟨e2⟩ := nonempty_shift_iso s (e ≪≫ e1)
    obtain ⟨e3⟩ := nonempty_shift_iso_of_eq P (two_mul s)
    obtain ⟨e4⟩ := nonempty_shift_iso_of_eq (projectiveDual c Q ν P) (neg_add_cancel s)
    exact ⟨e3 ≪≫ shiftAddIso P s s ≪≫ e2 ≪≫
      (shiftAddIso (projectiveDual c Q ν P) (-s) s).symm ≪≫ e4 ≪≫
      shiftZeroIso (projectiveDual c Q ν P)⟩
  · rintro ⟨f⟩
    obtain ⟨e2⟩ := nonempty_shift_iso (-s) f
    obtain ⟨e3⟩ := nonempty_shift_iso_of_eq P (show s = 2 * s + -s by ring)
    exact ⟨e3 ≪≫ shiftAddIso P (2 * s) (-s) ≪≫ e2 ≪≫ e1.symm⟩

end KLRAlgebra
