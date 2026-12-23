/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Extension
import Canon.Lemmas.KTheory.Banach.Suspension

/-!
# The boundary homomorphism and the long exact sequence of equivariant `K_0`

For an extension `I → A → B` the ideal is carried isomorphically on `K_0` into the mapping cone
of the projection, and the loops in `B` map to the cone.  This gives the boundary homomorphism
from the suspension of `B` to `I`, and the sequence
`K_0(SA) → K_0(SB) → K_0(I) → K_0(A) → K_0(B)` is exact.

## Main results

* `KTheory.AlgAction.IsExtension.bijective_k0Map_coneInl`: the ideal and the cone.
* `KTheory.AlgAction.IsExtension.boundary`: the boundary homomorphism.
* `KTheory.AlgAction.IsExtension.k0Map_eq_zero_iff_exists_boundary`: exactness at the ideal.
* `KTheory.AlgAction.IsExtension.boundary_eq_zero_iff`: exactness at the suspension.
* `KTheory.AlgAction.IsExtension.boundary_natural`: naturality.
-/

open scoped ZeroAtInfty Topology
open ZeroAtInftyContinuousMap

namespace KTheory.AlgAction

variable {G : Type*} [Group G] [TopologicalSpace G] {I A B C : Type*}
  [NonUnitalNormedRing I] [NormedSpace ℂ I] [IsScalarTower ℂ I I] [SMulCommClass ℂ I I]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [NonUnitalNormedRing C] [NormedSpace ℂ C]
  {η : AlgAction G I} {α : AlgAction G A} {β : AlgAction G B}
  {i : I →ₙₐ[ℂ] A} {p : A →ₙₐ[ℂ] B}

section ConeMaps

variable (p)

/-- The first component of the mapping cone. -/
noncomputable def coneFst : NormedSubalgebra (mappingCone p) →ₙₐ[ℂ] A :=
  (NonUnitalAlgHom.fst ℂ A C₀(unitInterval, B)).comp (NormedSubalgebra.incl (mappingCone p))

/-- The path component of the mapping cone. -/
noncomputable def conePath : NormedSubalgebra (mappingCone p) →ₙₐ[ℂ] C₀(unitInterval, B) :=
  (NonUnitalAlgHom.snd ℂ A C₀(unitInterval, B)).comp (NormedSubalgebra.incl (mappingCone p))

variable {p}

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- Elements of the cone with the same components agree. -/
theorem cone_ext {q q' : NormedSubalgebra (mappingCone p)} (h₁ : coneFst p q = coneFst p q')
    (h₂ : ∀ s, conePath p q s = conePath p q' s) : q = q' :=
  NormedSubalgebra.ext (Prod.ext h₁ (ZeroAtInftyContinuousMap.ext h₂))

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- The path starts at the image of the first component. -/
theorem conePath_zero (q : NormedSubalgebra (mappingCone p)) :
    conePath p q 0 = p (coneFst p q) :=
  (mem_mappingCone.1 q.incl_mem).1.symm

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- The path ends at zero. -/
theorem conePath_one (q : NormedSubalgebra (mappingCone p)) : conePath p q 1 = 0 :=
  (mem_mappingCone.1 q.incl_mem).2

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- The components of the cone are continuous. -/
theorem continuous_coneFst : Continuous (coneFst p) :=
  continuous_fst.comp NormedSubalgebra.continuous_incl

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- The path component is continuous. -/
theorem continuous_conePath : Continuous (conePath p) :=
  continuous_snd.comp NormedSubalgebra.continuous_incl

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- A family in the cone is continuous when its components are. -/
theorem continuous_of_components {X : Type*} [TopologicalSpace X]
    {F : X → NormedSubalgebra (mappingCone p)} (h₁ : Continuous fun t => coneFst p (F t))
    (h₂ : Continuous fun t => conePath p (F t)) : Continuous F :=
  NormedSubalgebra.continuous_of_incl (h₁.prodMk h₂)

variable (p) in
/-- A map to the mapping cone from its two components. -/
noncomputable def coneLift (f : C →ₙₐ[ℂ] A) (γ : C →ₙₐ[ℂ] C₀(unitInterval, B))
    (h₀ : ∀ x, p (f x) = γ x 0) (h₁ : ∀ x, γ x 1 = 0) :
    C →ₙₐ[ℂ] NormedSubalgebra (mappingCone p) :=
  NormedSubalgebra.lift (mappingCone p) (f.prod γ) fun x => mem_mappingCone.2 ⟨h₀ x, h₁ x⟩

variable (p) in
/-- The loops in the target inside the mapping cone. -/
noncomputable def coneInr : C₀(ℝ, B) →ₙₐ[ℂ] NormedSubalgebra (mappingCone p) :=
  coneLift p 0 loopPath (fun φ => by simp) loopPath_one

variable (p) in
/-- The path of an element of the mapping cone, among the paths that end at zero. -/
noncomputable def coneSnd :
    NormedSubalgebra (mappingCone p) →ₙₐ[ℂ] NormedSubalgebra (vanishingAt B 1) :=
  NormedSubalgebra.lift (vanishingAt B 1) (conePath p) conePath_one

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- The loops in the cone commute with the actions. -/
theorem isEquivariant_coneInr (hp : α.IsEquivariant β p) :
    (β.zeroAtInfty ℝ).IsEquivariant (coneAction hp) (coneInr p) := fun g φ =>
  cone_ext (map_zero (α.toFun g)).symm fun s =>
    congrArg (fun f : C₀(unitInterval, B) => f s) (isEquivariant_loopPath g φ)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- The mapping cone is an extension of the source by the loops in the target. -/
theorem isExtension_coneInr (hp : α.IsEquivariant β p) :
    IsExtension (β.zeroAtInfty ℝ) (coneAction hp) α (coneInr p) (coneFst p) where
  left_equivariant := isEquivariant_coneInr hp
  right_equivariant _ _ := rfl
  injective φ ψ h := extendByZero_injective isOpenEmbedding_sigmoid
    (congrArg (conePath p) h)
  continuous_left := continuous_of_components continuous_const
    (continuous_extendByZero isOpenEmbedding_sigmoid)
  continuous_right := continuous_coneFst
  surjective a := by
    let γ : C₀(unitInterval, B) := ⟨⟨fun s => ((1 - (s : ℝ) : ℝ) : ℂ) • p a, by fun_prop⟩, by
      rw [Filter.cocompact_eq_bot]
      exact Filter.tendsto_bot⟩
    exact ⟨⟨(a, γ), by simp [γ], by simp [γ]⟩, rfl⟩
  exact q := by
    refine ⟨fun hq => ?_, fun ⟨φ, hφ⟩ => by rw [← hφ]; rfl⟩
    obtain ⟨φ, hφ⟩ := exists_loopPath_eq (f := conePath p q)
      (by rw [conePath_zero, hq, map_zero]) (conePath_one q)
    exact ⟨φ, cone_ext hq.symm fun s => congrArg (fun f : C₀(unitInterval, B) => f s) hφ⟩

end ConeMaps

namespace IsExtension

/-- The ideal of an extension inside the mapping cone of the projection. -/
noncomputable def coneInl (h : IsExtension η α β i p) :
    I →ₙₐ[ℂ] NormedSubalgebra (mappingCone p) :=
  coneLift p i 0 (fun x => by simp [h.apply_left_eq_zero]) fun _ => rfl

omit [IsScalarTower ℂ I I] [SMulCommClass ℂ I I] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- The cone is an extension of the paths that end at zero by the ideal. -/
theorem isExtension_coneInl (h : IsExtension η α β i p) :
    IsExtension η (coneAction h.right_equivariant) (β.vanishingAtAction 1) h.coneInl
      (coneSnd p) where
  left_equivariant g x := cone_ext (h.left_equivariant g x) fun _ => (map_zero (β.toFun g)).symm
  right_equivariant _ _ := rfl
  injective x y hxy := h.injective (congrArg (coneFst p) hxy)
  continuous_left := continuous_of_components h.continuous_left continuous_const
  continuous_right := NormedSubalgebra.continuous_of_incl continuous_conePath
  surjective γ := by
    obtain ⟨a, ha⟩ := h.surjective (NormedSubalgebra.incl _ γ 0)
    exact ⟨⟨(a, NormedSubalgebra.incl _ γ), ha, mem_vanishingAt.1 γ.incl_mem⟩, rfl⟩
  exact q := by
    refine ⟨fun hq => ?_, fun ⟨x, hx⟩ => by rw [← hx]; rfl⟩
    have hs : conePath p q = 0 := congrArg (NormedSubalgebra.incl (vanishingAt B 1)) hq
    obtain ⟨x, hx⟩ := (h.exact (coneFst p q)).1 (by rw [← conePath_zero, hs]; rfl)
    exact ⟨x, cone_ext hx fun s => congrArg (fun f : C₀(unitInterval, B) => f s) hs.symm⟩

/-- The paths in the middle algebra that end in the kernel. -/
noncomputable def endingInKernel (_ : IsExtension η α β i p) :
    NonUnitalSubalgebra ℂ C₀(unitInterval, A) where
  carrier := {f | p (f 1) = 0}
  add_mem' {f f'} hf hf' := by
    simp only [Set.mem_ofPred_eq] at *
    simp [hf, hf']
  zero_mem' := by simp
  mul_mem' {f f'} hf hf' := by
    simp only [Set.mem_ofPred_eq] at *
    simp [hf]
  smul_mem' c _ hf := by
    simp only [Set.mem_ofPred_eq] at *
    simp [hf]

/-- The action on the paths that end in the kernel. -/
noncomputable def endingInKernelAction (h : IsExtension η α β i p) :
    AlgAction G (NormedSubalgebra h.endingInKernel) :=
  (α.zeroAtInfty unitInterval).restrict _ fun g f hf => by
    change p (f 1) = 0 at hf
    show p (α.toFun g (f 1)) = 0
    rw [h.right_equivariant, hf, map_zero]

/-- The constant paths in the ideal. -/
noncomputable def constPath (h : IsExtension η α β i p) :
    I →ₙₐ[ℂ] NormedSubalgebra h.endingInKernel :=
  NormedSubalgebra.lift _ ((constHom unitInterval).comp i) h.apply_left_eq_zero

omit [IsScalarTower ℂ I I] [SMulCommClass ℂ I I] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- The end of a path that ends in the kernel comes from the ideal. -/
theorem exists_eq_end (h : IsExtension η α β i p) (f : NormedSubalgebra h.endingInKernel) :
    ∃ x, i x = NormedSubalgebra.incl _ f 1 :=
  (h.exact _).1 f.incl_mem

/-- The end of a path that ends in the kernel, as an element of the ideal. -/
noncomputable def endValue (h : IsExtension η α β i p) :
    NormedSubalgebra h.endingInKernel →ₙₐ[ℂ] I :=
  have hs : ∀ f, i (h.exists_eq_end f).choose = NormedSubalgebra.incl _ f 1 := fun f =>
    (h.exists_eq_end f).choose_spec
  { toFun := fun f => (h.exists_eq_end f).choose
    map_smul' := fun c f => h.injective ((hs _).trans (by simp [hs]))
    map_zero' := h.injective ((hs _).trans (by simp))
    map_add' := fun f f' => h.injective ((hs _).trans (by simp [hs]))
    map_mul' := fun f f' => h.injective ((hs _).trans (by simp [hs])) }

omit [IsScalarTower ℂ I I] [SMulCommClass ℂ I I] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- The inclusion of the end is the value at the end. -/
theorem apply_endValue (h : IsExtension η α β i p) (f : NormedSubalgebra h.endingInKernel) :
    i (h.endValue f) = NormedSubalgebra.incl _ f 1 := (h.exists_eq_end f).choose_spec

/-- The mapping cone from the paths that end in the kernel. -/
noncomputable def pathsToCone (h : IsExtension η α β i p) :
    NormedSubalgebra h.endingInKernel →ₙₐ[ℂ] NormedSubalgebra (mappingCone p) :=
  coneLift p ((evalHom (0 : unitInterval)).comp (NormedSubalgebra.incl _))
    ((mapValues unitInterval p h.continuous_right).comp (NormedSubalgebra.incl _))
    (fun _ => rfl) fun f => f.incl_mem

/-- The paths in the ideal that start at zero, among the paths that end in the kernel. -/
noncomputable def startingAtZero (h : IsExtension η α β i p) :
    NormedSubalgebra (vanishingAt I 0) →ₙₐ[ℂ] NormedSubalgebra h.endingInKernel :=
  NormedSubalgebra.lift _
    ((mapValues unitInterval i h.continuous_left).comp (NormedSubalgebra.incl _))
    fun _ => h.apply_left_eq_zero _

variable [CompleteSpace I] [CompleteSpace A] [CompleteSpace B]

omit [IsScalarTower ℂ I I] [SMulCommClass ℂ I I] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- The paths that end in the kernel are an extension of the cone by the paths in the ideal that
start at zero. -/
theorem isExtension_pathsToCone (h : IsExtension η α β i p) :
    IsExtension (η.vanishingAtAction 0) h.endingInKernelAction (coneAction h.right_equivariant)
      h.startingAtZero h.pathsToCone where
  left_equivariant g _ := NormedSubalgebra.ext (ZeroAtInftyContinuousMap.ext fun _ =>
    h.left_equivariant g _)
  right_equivariant g _ := cone_ext rfl fun _ => h.right_equivariant g _
  injective f f' hf := NormedSubalgebra.ext (ZeroAtInftyContinuousMap.ext fun s => h.injective
    (congrArg (fun F => NormedSubalgebra.incl h.endingInKernel F s) hf))
  continuous_left := NormedSubalgebra.continuous_of_incl
    ((continuous_mapValues unitInterval i h.continuous_left).comp
      NormedSubalgebra.continuous_incl)
  continuous_right := continuous_of_components
    ((continuous_evalHom (A := A) (0 : unitInterval)).comp NormedSubalgebra.continuous_incl)
    ((continuous_mapValues unitInterval p h.continuous_right).comp
      NormedSubalgebra.continuous_incl)
  surjective q := by
    obtain ⟨f, hf⟩ := (h.zeroAtInfty (X := unitInterval)).surjective (conePath p q)
    have hv : ∀ s, p (f s) = conePath p q s := fun s =>
      congrArg (fun F : C₀(unitInterval, B) => F s) hf
    refine ⟨⟨f - constHom unitInterval (f 0 - coneFst p q), ?_⟩, cone_ext ?_ fun s => ?_⟩
    · show p (f 1 - (f 0 - coneFst p q)) = 0
      rw [map_sub, map_sub, hv, hv, conePath_zero, conePath_one, sub_self, sub_zero]
    · show f 0 - (f 0 - coneFst p q) = coneFst p q
      abel
    · show p (f s - (f 0 - coneFst p q)) = conePath p q s
      rw [map_sub, map_sub, hv, hv, conePath_zero, sub_self, sub_zero]
  exact f := by
    refine ⟨fun hf => ?_, fun ⟨φ, hφ⟩ => ?_⟩
    · have h₁ : NormedSubalgebra.incl _ f 0 = 0 := congrArg (coneFst p) hf
      obtain ⟨φ, hφ⟩ := h.exists_mapValues_eq (NormedSubalgebra.incl _ f) fun s =>
        congrArg (fun q => conePath p q s) hf
      refine ⟨⟨φ, h.injective ?_⟩, NormedSubalgebra.ext hφ⟩
      exact ((congrArg (fun F : C₀(unitInterval, A) => F 0) hφ).trans h₁).trans (map_zero i).symm
    · subst hφ
      refine cone_ext ?_ fun s => h.apply_left_eq_zero _
      show i (NormedSubalgebra.incl _ φ 0) = 0
      rw [mem_vanishingAt.1 φ.incl_mem, map_zero]

variable [IsTopologicalGroup G] [CompactSpace G]

omit [IsScalarTower ℂ I I] [SMulCommClass ℂ I I] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [CompleteSpace I] [CompleteSpace A]
  [CompleteSpace B] [IsTopologicalGroup G] [CompactSpace G] in
/-- The inclusion of the constant paths is equivariant. -/
theorem isEquivariant_constPath (h : IsExtension η α β i p) :
    η.IsEquivariant h.endingInKernelAction h.constPath := fun g x =>
  NormedSubalgebra.ext (ZeroAtInftyContinuousMap.ext fun _ => h.left_equivariant g x)

omit [IsScalarTower ℂ I I] [SMulCommClass ℂ I I] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [CompleteSpace I] [CompleteSpace A]
  [CompleteSpace B] [IsTopologicalGroup G] [CompactSpace G] in
/-- The end of a path commutes with the actions. -/
theorem isEquivariant_endValue (h : IsExtension η α β i p) :
    h.endingInKernelAction.IsEquivariant η h.endValue := fun g f => h.injective (by
  rw [apply_endValue, h.left_equivariant, apply_endValue]
  rfl)

omit [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [CompleteSpace I] [CompleteSpace A]
  [CompleteSpace B] [IsTopologicalGroup G] [CompactSpace G] in
/-- The constant paths induce an injection on `K_0`. -/
theorem k0Map_constPath_injective (h : IsExtension η α β i p) :
    Function.Injective (k0Map h.constPath h.isEquivariant_constPath) :=
  Function.LeftInverse.injective (g := k0Map h.endValue h.isEquivariant_endValue) fun y =>
    (k0Map_k0Map h.isEquivariant_constPath h.isEquivariant_endValue y).trans
      (k0Map_eq_id _ (fun _ => h.injective (h.apply_endValue _)) y)

/-- The projection of the paths to the cone induces an injection on `K_0`. -/
theorem k0Map_pathsToCone_injective (h : IsExtension η α β i p) :
    Function.Injective (k0Map h.pathsToCone h.isExtension_pathsToCone.right_equivariant) := by
  have : CompleteSpace (NormedSubalgebra (mappingCone p)) :=
    NormedSubalgebra.completeSpace_of_isClosed (isClosed_mappingCone h.continuous_right)
  have : CompleteSpace (NormedSubalgebra h.endingInKernel) :=
    NormedSubalgebra.completeSpace_of_isClosed
      (isClosed_eq (h.continuous_right.comp (continuous_evalHom (A := A) (1 : unitInterval)))
        continuous_const)
  exact h.isExtension_pathsToCone.k0Map_injective_of_forall_eq_zero (k0_vanishingAt_eq_zero 0)

omit [IsScalarTower ℂ I I] [SMulCommClass ℂ I I] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [CompleteSpace I] [CompleteSpace A]
  [CompleteSpace B] [IsTopologicalGroup G] [CompactSpace G] in
/-- The constant paths followed by the projection to the cone give the ideal in the cone. -/
theorem pathsToCone_constPath (h : IsExtension η α β i p) (x : I) :
    h.pathsToCone (h.constPath x) = h.coneInl x :=
  cone_ext rfl fun _ => h.apply_left_eq_zero x

/-- The ideal and the mapping cone have the same equivariant `K_0`. -/
theorem bijective_k0Map_coneInl (h : IsExtension η α β i p) :
    Function.Bijective (k0Map h.coneInl h.isExtension_coneInl.left_equivariant) := by
  have : CompleteSpace (NormedSubalgebra (mappingCone p)) :=
    NormedSubalgebra.completeSpace_of_isClosed (isClosed_mappingCone h.continuous_right)
  have : CompleteSpace (NormedSubalgebra (vanishingAt B (1 : unitInterval))) :=
    NormedSubalgebra.completeSpace_of_isClosed (isClosed_vanishingAt 1)
  refine ⟨fun y y' hy => h.k0Map_constPath_injective (h.k0Map_pathsToCone_injective ?_),
    h.isExtension_coneInl.k0Map_surjective_of_forall_eq_zero (k0_vanishingAt_eq_zero 1)⟩
  rw [k0Map_k0Map, k0Map_k0Map]
  have e := fun z => k0Map_congr
    (h.isExtension_pathsToCone.right_equivariant.comp h.isEquivariant_constPath)
    h.isExtension_coneInl.left_equivariant (fun x => h.pathsToCone_constPath x) z
  exact ((e y).trans hy).trans (e y').symm

/-- The boundary homomorphism from the suspension of the quotient to the ideal. -/
noncomputable def boundary (h : IsExtension η α β i p) : (β.zeroAtInfty ℝ).k0 →+ η.k0 :=
  (AddEquiv.ofBijective _ h.bijective_k0Map_coneInl).symm.toAddMonoidHom.comp
    (k0Map (coneInr p) (isEquivariant_coneInr h.right_equivariant))

/-- The boundary of a class is determined by its image in the cone. -/
theorem k0Map_coneInl_boundary (h : IsExtension η α β i p) (x : (β.zeroAtInfty ℝ).k0) :
    k0Map h.coneInl h.isExtension_coneInl.left_equivariant (h.boundary x) =
      k0Map (coneInr p) (isEquivariant_coneInr h.right_equivariant) x :=
  (AddEquiv.ofBijective _ h.bijective_k0Map_coneInl).apply_symm_apply _

/-- Exactness at the ideal: the kernel of the map to the middle algebra is the image of the
boundary. -/
theorem k0Map_eq_zero_iff_exists_boundary (h : IsExtension η α β i p) (y : η.k0) :
    k0Map i h.left_equivariant y = 0 ↔ ∃ x, h.boundary x = y := by
  have : CompleteSpace (NormedSubalgebra (mappingCone p)) :=
    NormedSubalgebra.completeSpace_of_isClosed (isClosed_mappingCone h.continuous_right)
  have hc := isExtension_coneInr h.right_equivariant
  have hy : ∀ z, k0Map (coneFst p) hc.right_equivariant
      (k0Map h.coneInl h.isExtension_coneInl.left_equivariant z) =
        k0Map i h.left_equivariant z := fun z =>
    (k0Map_k0Map _ _ z).trans (k0Map_congr _ _ (fun _ => rfl) z)
  constructor
  · intro h0
    obtain ⟨x, hx⟩ := hc.exists_k0Map_eq ((hy y).trans h0)
    exact ⟨x, h.bijective_k0Map_coneInl.1 ((h.k0Map_coneInl_boundary x).trans hx)⟩
  · rintro ⟨x, rfl⟩
    rw [← hy, h.k0Map_coneInl_boundary, hc.k0Map_k0Map_eq_zero]

/-- The loops in the middle algebra, moved towards the loops in the quotient inside the second
mapping cone. -/
noncomputable def secondConeHomotopy (h : IsExtension η α β i p) (u : unitInterval) :
    C₀(ℝ, A) →ₙₐ[ℂ] NormedSubalgebra (mappingCone (coneFst p)) :=
  coneLift (coneFst p)
    (coneLift p ((evalHom u).comp loopPath)
      ((mapValues unitInterval p h.continuous_right).comp
        ((precomp (⟨fun s => min u (unitInterval.symm s), by fun_prop⟩ :
          C(unitInterval, unitInterval))).comp loopPath))
      (fun φ => by
        show p (loopPath φ u) = p (loopPath φ (min u (unitInterval.symm 0)))
        rw [unitInterval.symm_zero, min_eq_left unitInterval.le_one'])
      (fun φ => by
        show p (loopPath φ (min u (unitInterval.symm 1))) = 0
        rw [unitInterval.symm_one, min_eq_right unitInterval.nonneg', loopPath_zero, map_zero]))
    ((precomp (⟨fun s => max s u, by fun_prop⟩ : C(unitInterval, unitInterval))).comp loopPath)
    (fun φ => by
      show loopPath φ u = loopPath φ (max 0 u)
      rw [max_eq_right unitInterval.nonneg'])
    fun φ => by
      show loopPath φ (max 1 u) = 0
      rw [max_eq_left unitInterval.le_one', loopPath_one]

omit [IsScalarTower ℂ I I] [SMulCommClass ℂ I I] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [CompleteSpace I] [CompleteSpace A]
  [CompleteSpace B] [IsTopologicalGroup G] [CompactSpace G] in
/-- The homotopy of loops is continuous in the time. -/
theorem continuous_secondConeHomotopy (h : IsExtension η α β i p) (φ : C₀(ℝ, A)) :
    Continuous fun u => h.secondConeHomotopy u φ := by
  refine continuous_of_components (continuous_of_components (map_continuous (loopPath φ)) ?_) ?_
  · refine continuous_of_uncurry _ ?_
    show Continuous fun q : unitInterval × unitInterval =>
      p (loopPath φ (min q.1 (unitInterval.symm q.2)))
    exact h.continuous_right.comp ((map_continuous (loopPath φ)).comp
      (continuous_fst.min (unitInterval.continuous_symm.comp continuous_snd)))
  · refine continuous_of_uncurry _ ?_
    show Continuous fun q : unitInterval × unitInterval => loopPath φ (max q.2 q.1)
    exact (map_continuous (loopPath φ)).comp (continuous_snd.max continuous_fst)

omit [IsScalarTower ℂ I I] [SMulCommClass ℂ I I] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [CompleteSpace I] [CompleteSpace A]
  [CompleteSpace B] [IsTopologicalGroup G] [CompactSpace G] in
/-- The homotopy of loops commutes with the actions. -/
theorem isEquivariant_secondConeHomotopy (h : IsExtension η α β i p) (u : unitInterval) :
    (α.zeroAtInfty ℝ).IsEquivariant
      (coneAction (isExtension_coneInr h.right_equivariant).right_equivariant)
      (h.secondConeHomotopy u) := fun g φ => by
  have e : ∀ s, loopPath ((α.zeroAtInfty ℝ).toFun g φ) s = α.toFun g (loopPath φ s) :=
    fun s => congrArg (fun f : C₀(unitInterval, A) => f s) (isEquivariant_loopPath g φ)
  refine cone_ext (cone_ext (e u) fun s => ?_) fun s => e _
  show p (loopPath ((α.zeroAtInfty ℝ).toFun g φ) (min u (unitInterval.symm s))) = _
  rw [e, h.right_equivariant]
  rfl

omit [IsScalarTower ℂ I I] [SMulCommClass ℂ I I] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [CompleteSpace I] [CompleteSpace A]
  [CompleteSpace B] [IsTopologicalGroup G] [CompactSpace G] in
/-- The homotopy starts at the loops of the middle algebra. -/
theorem secondConeHomotopy_zero (h : IsExtension η α β i p) (φ : C₀(ℝ, A)) :
    coneInr (coneFst p) φ = h.secondConeHomotopy 0 φ := by
  refine cone_ext (cone_ext (loopPath_zero φ).symm fun s => ?_) fun s => ?_
  · show (0 : B) = p (loopPath φ (min 0 (unitInterval.symm s)))
    rw [min_eq_left unitInterval.nonneg', loopPath_zero, map_zero]
  · show loopPath φ s = loopPath φ (max s 0)
    rw [max_eq_left unitInterval.nonneg']

omit [IsScalarTower ℂ I I] [SMulCommClass ℂ I I] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [CompleteSpace I] [CompleteSpace A]
  [CompleteSpace B] [IsTopologicalGroup G] [CompactSpace G] in
/-- The homotopy ends at the loops of the quotient, reversed. -/
theorem secondConeHomotopy_one (h : IsExtension η α β i p) (φ : C₀(ℝ, A)) :
    h.secondConeHomotopy 1 φ = (isExtension_coneInr h.right_equivariant).coneInl
      (mapValues ℝ p h.continuous_right (reverseLine φ)) := by
  refine cone_ext (cone_ext (loopPath_one φ) fun s => ?_) fun s => ?_
  · show p (loopPath φ (min 1 (unitInterval.symm s))) =
      loopPath (mapValues ℝ p h.continuous_right (reverseLine φ)) s
    rw [loopPath_mapValues, loopPath_reverseLine, min_eq_right unitInterval.le_one']
  · show loopPath φ (max s 1) = 0
    rw [max_eq_right unitInterval.le_one', loopPath_one]

omit [IsScalarTower ℂ I I] [SMulCommClass ℂ I I] [CompleteSpace I] [IsTopologicalGroup G]
  [CompactSpace G] in
/-- The loops of the middle algebra and the reversed loops of the quotient have one image in the
`K_0` of the second cone. -/
theorem k0Map_coneInr_coneFst (h : IsExtension η α β i p) (y : (α.zeroAtInfty ℝ).k0) :
    k0Map (coneInr (coneFst p))
        (isEquivariant_coneInr (isExtension_coneInr h.right_equivariant).right_equivariant) y =
      k0Map (isExtension_coneInr h.right_equivariant).coneInl
        (isExtension_coneInr h.right_equivariant).isExtension_coneInl.left_equivariant
        (k0Map (mapValues ℝ p h.continuous_right)
          (h.right_equivariant.mapValues h.continuous_right)
          (k0Map reverseLine isEquivariant_reverseLine y)) := by
  have : CompleteSpace (NormedSubalgebra (mappingCone p)) :=
    NormedSubalgebra.completeSpace_of_isClosed (isClosed_mappingCone h.continuous_right)
  have : CompleteSpace (NormedSubalgebra (mappingCone (coneFst p))) :=
    NormedSubalgebra.completeSpace_of_isClosed (isClosed_mappingCone continuous_coneFst)
  have h₀ := k0Map_congr
    (isEquivariant_coneInr (isExtension_coneInr h.right_equivariant).right_equivariant)
    (h.isEquivariant_secondConeHomotopy 0) h.secondConeHomotopy_zero y
  have h₁ : k0Map (h.secondConeHomotopy 0) (h.isEquivariant_secondConeHomotopy 0) y =
      k0Map (h.secondConeHomotopy 1) (h.isEquivariant_secondConeHomotopy 1) y :=
    DFunLike.congr_fun (k0Map_eq_of_homotopy h.secondConeHomotopy h.continuous_secondConeHomotopy
      h.isEquivariant_secondConeHomotopy 0 1) y
  have h₂ := k0Map_congr (h.isEquivariant_secondConeHomotopy 1)
    ((isExtension_coneInr h.right_equivariant).isExtension_coneInl.left_equivariant.comp
      ((h.right_equivariant.mapValues h.continuous_right).comp isEquivariant_reverseLine))
    h.secondConeHomotopy_one y
  exact (h₀.trans h₁).trans (h₂.trans
    ((k0Map_k0Map _ _ y).symm.trans (congrArg _ (k0Map_k0Map _ _ y).symm)))

omit [IsScalarTower ℂ I I] [SMulCommClass ℂ I I] [CompleteSpace I] in
/-- The boundary of the extension given by the mapping cone is the map of the projection on the
suspensions, after the line is reversed. -/
theorem boundary_isExtension_coneInr (h : IsExtension η α β i p)
    [CompleteSpace (NormedSubalgebra (mappingCone p))] (y : (α.zeroAtInfty ℝ).k0) :
    (isExtension_coneInr h.right_equivariant).boundary y =
      k0Map (mapValues ℝ p h.continuous_right)
        (h.right_equivariant.mapValues h.continuous_right)
        (k0Map reverseLine isEquivariant_reverseLine y) :=
  (isExtension_coneInr h.right_equivariant).bijective_k0Map_coneInl.1
    (((isExtension_coneInr h.right_equivariant).k0Map_coneInl_boundary y).trans
      (h.k0Map_coneInr_coneFst y))

/-- Exactness at the suspension of the quotient: the kernel of the boundary is the image of the
suspension of the projection. -/
theorem boundary_eq_zero_iff (h : IsExtension η α β i p) (x : (β.zeroAtInfty ℝ).k0) :
    h.boundary x = 0 ↔ ∃ y, k0Map (mapValues ℝ p h.continuous_right)
      (h.right_equivariant.mapValues h.continuous_right) y = x := by
  have : CompleteSpace (NormedSubalgebra (mappingCone p)) :=
    NormedSubalgebra.completeSpace_of_isClosed (isClosed_mappingCone h.continuous_right)
  have hc := isExtension_coneInr h.right_equivariant
  have h₁ : h.boundary x = 0 ↔ k0Map (coneInr p) hc.left_equivariant x = 0 := by
    rw [← h.k0Map_coneInl_boundary, map_eq_zero_iff _ h.bijective_k0Map_coneInl.1]
  rw [h₁, hc.k0Map_eq_zero_iff_exists_boundary]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (h.boundary_isExtension_coneInr y).symm⟩
  · rintro ⟨y, rfl⟩
    refine ⟨k0Map reverseLine isEquivariant_reverseLine y, ?_⟩
    rw [h.boundary_isExtension_coneInr]
    congr 1
    rw [k0Map_k0Map]
    exact k0Map_eq_id _ reverseLine_reverseLine y

section Natural

variable {I' A' B' : Type*}
  [NonUnitalNormedRing I'] [NormedSpace ℂ I'] [IsScalarTower ℂ I' I'] [SMulCommClass ℂ I' I']
  [NonUnitalNormedRing A'] [NormedSpace ℂ A'] [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A']
  [NonUnitalNormedRing B'] [NormedSpace ℂ B'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B']
  [CompleteSpace I'] [CompleteSpace A'] [CompleteSpace B']
  {η' : AlgAction G I'} {α' : AlgAction G A'} {β' : AlgAction G B'}
  {i' : I' →ₙₐ[ℂ] A'} {p' : A' →ₙₐ[ℂ] B'}

/-- The map of mapping cones of a commuting square. -/
noncomputable def coneMap {p : A →ₙₐ[ℂ] B} {p' : A' →ₙₐ[ℂ] B'} (fA : A →ₙₐ[ℂ] A')
    (fB : B →ₙₐ[ℂ] B') (hBc : Continuous fB) (hp : ∀ a, fB (p a) = p' (fA a)) :
    NormedSubalgebra (mappingCone p) →ₙₐ[ℂ] NormedSubalgebra (mappingCone p') :=
  coneLift p' (fA.comp (coneFst p)) ((mapValues unitInterval fB hBc).comp (conePath p))
    (fun q => by
      show p' (fA (coneFst p q)) = fB (conePath p q 0)
      rw [← hp, conePath_zero])
    fun q => by
      show fB (conePath p q 1) = 0
      rw [conePath_one, map_zero]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B']
  [CompleteSpace A] [CompleteSpace B] [CompleteSpace A'] [CompleteSpace B']
  [IsTopologicalGroup G] [CompactSpace G] in
/-- The map of mapping cones commutes with the actions. -/
theorem isEquivariant_coneMap (hpe : α.IsEquivariant β p) (hpe' : α'.IsEquivariant β' p')
    {fA : A →ₙₐ[ℂ] A'} {fB : B →ₙₐ[ℂ] B'} (hA : α.IsEquivariant α' fA)
    (hB : β.IsEquivariant β' fB) (hBc : Continuous fB) (hp : ∀ a, fB (p a) = p' (fA a)) :
    (coneAction hpe).IsEquivariant (coneAction hpe') (coneMap fA fB hBc hp) :=
  fun g _ => cone_ext (hA g _) fun _ => hB g _

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B']
  [CompleteSpace A] [CompleteSpace B] [CompleteSpace A'] [CompleteSpace B']
  [IsTopologicalGroup G] [CompactSpace G] in
/-- The map of mapping cones on the loops. -/
theorem coneMap_coneInr {fA : A →ₙₐ[ℂ] A'} {fB : B →ₙₐ[ℂ] B'} (hBc : Continuous fB)
    (hp : ∀ a, fB (p a) = p' (fA a)) (φ : C₀(ℝ, B)) :
    coneMap fA fB hBc hp (coneInr p φ) = coneInr p' (mapValues ℝ fB hBc φ) :=
  cone_ext (map_zero fA) fun s => (loopPath_mapValues fB hBc φ s).symm

omit [IsScalarTower ℂ I I] [SMulCommClass ℂ I I] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [IsScalarTower ℂ I' I'] [SMulCommClass ℂ I' I']
  [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B']
  [CompleteSpace I] [CompleteSpace A] [CompleteSpace B] [CompleteSpace I'] [CompleteSpace A']
  [CompleteSpace B'] [IsTopologicalGroup G] [CompactSpace G] in
/-- The map of mapping cones on the ideal. -/
theorem coneMap_coneInl (h : IsExtension η α β i p) (h' : IsExtension η' α' β' i' p')
    {fI : I →ₙₐ[ℂ] I'} {fA : A →ₙₐ[ℂ] A'} {fB : B →ₙₐ[ℂ] B'} (hBc : Continuous fB)
    (hi : ∀ x, fA (i x) = i' (fI x)) (hp : ∀ a, fB (p a) = p' (fA a)) (a : I) :
    h'.coneInl (fI a) = coneMap fA fB hBc hp (h.coneInl a) :=
  cone_ext (hi a).symm fun _ => (map_zero fB).symm

/-- Maps of extensions commute with the boundaries. -/
theorem boundary_natural (h : IsExtension η α β i p) (h' : IsExtension η' α' β' i' p')
    {fI : I →ₙₐ[ℂ] I'} {fA : A →ₙₐ[ℂ] A'} {fB : B →ₙₐ[ℂ] B'} (hI : η.IsEquivariant η' fI)
    (hA : α.IsEquivariant α' fA) (hB : β.IsEquivariant β' fB) (hBc : Continuous fB)
    (hi : ∀ x, fA (i x) = i' (fI x)) (hp : ∀ a, fB (p a) = p' (fA a))
    (x : (β.zeroAtInfty ℝ).k0) :
    k0Map fI hI (h.boundary x) =
      h'.boundary (k0Map (mapValues ℝ fB hBc) (hB.mapValues hBc) x) := by
  have hc := isEquivariant_coneMap h.right_equivariant h'.right_equivariant hA hB hBc hp
  have e₁ := k0Map_congr (h'.isExtension_coneInl.left_equivariant.comp hI)
    (hc.comp h.isExtension_coneInl.left_equivariant)
    (h.coneMap_coneInl h' hBc hi hp) (h.boundary x)
  have e₂ := k0Map_congr (hc.comp (isEquivariant_coneInr h.right_equivariant))
    ((isEquivariant_coneInr h'.right_equivariant).comp (hB.mapValues hBc))
    (coneMap_coneInr hBc hp) x
  have s₁ := (k0Map_k0Map hI h'.isExtension_coneInl.left_equivariant (h.boundary x)).trans
    (e₁.trans (k0Map_k0Map h.isExtension_coneInl.left_equivariant hc (h.boundary x)).symm)
  have s₂ := (k0Map_k0Map (isEquivariant_coneInr h.right_equivariant) hc x).trans
    (e₂.trans (k0Map_k0Map (hB.mapValues hBc) (isEquivariant_coneInr h'.right_equivariant) x).symm)
  have s₃ := congrArg (k0Map (coneMap fA fB hBc hp) hc) (h.k0Map_coneInl_boundary x)
  exact h'.bijective_k0Map_coneInl.1
    ((s₁.trans (s₃.trans s₂)).trans (h'.k0Map_coneInl_boundary _).symm)

end Natural

end IsExtension

end KTheory.AlgAction
