/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Cone
import Canon.Lemmas.KTheory.Banach.CurryZeroAtInfty
import Canon.Lemmas.KTheory.Banach.HalfExact
import Canon.Lemmas.KTheory.Banach.Near

/-!
# Extensions of Banach algebras with actions, and contractible algebras

An extension is a short exact sequence of equivariant continuous maps.  Functions vanishing at
infinity on a space turn an extension into an extension.  The paths that vanish at a given time
form an algebra with zero equivariant `K_0`, so an extension by such an algebra gives an
injection on `K_0`.

## Main results

* `KTheory.AlgAction.IsExtension`: short exact sequences.
* `KTheory.AlgAction.IsExtension.zeroAtInfty`: functions with values in an extension.
* `KTheory.AlgAction.k0_vanishingAt_eq_zero`: paths vanishing at a time have zero `K_0`.
-/

open scoped ZeroAtInfty Topology
open ZeroAtInftyContinuousMap

namespace KTheory.AlgAction

variable {G : Type*} [Group G] [TopologicalSpace G] {I A B : Type*}
  [NonUnitalNormedRing I] [NormedSpace ℂ I] [IsScalarTower ℂ I I] [SMulCommClass ℂ I I]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]

section Basic

variable {α : AlgAction G A} {β : AlgAction G B}

/-- Maps with the same values induce the same homomorphism. -/
theorem k0Map_congr {f f' : A →ₙₐ[ℂ] B} (hf : α.IsEquivariant β f) (hf' : α.IsEquivariant β f')
    (h : ∀ a, f a = f' a) (x : α.k0) : k0Map f hf x = k0Map f' hf' x := by
  obtain rfl : f = f' := NonUnitalAlgHom.ext h
  rfl

/-- A map with value zero induces zero. -/
theorem k0Map_eq_zero {f : A →ₙₐ[ℂ] B} (hf : α.IsEquivariant β f) (h : ∀ a, f a = 0)
    (x : α.k0) : k0Map f hf x = 0 := by
  obtain ⟨n, ρ, hρ, e, he, heq, rfl⟩ := exists_eq_relClass x
  rw [k0Map_relClass]
  refine relClass_eq_zero_of_scalarPart_eq _ _ _ (Matrix.ext fun i k => ?_)
  ext <;> simp [scalarPart, Algebra.ofId_apply, Unitization.algebraMap_eq_inl, h]

/-- An algebra whose identity is homotopic to zero has zero equivariant `K_0`. -/
theorem k0_eq_zero_of_homotopy [CompleteSpace A] {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (F : X → A →ₙₐ[ℂ] A) (hF : ∀ a, Continuous fun t => F t a)
    (hFq : ∀ t, α.IsEquivariant α (F t)) {s t : X} (hs : ∀ a, F s a = a) (ht : ∀ a, F t a = 0)
    (x : α.k0) : x = 0 := by
  have hid : α.IsEquivariant α (NonUnitalAlgHom.id ℂ A) := fun _ _ => rfl
  have h₁ : k0Map (F s) (hFq s) x = k0Map (NonUnitalAlgHom.id ℂ A) hid x :=
    k0Map_congr _ _ hs x
  have h₂ : k0Map (NonUnitalAlgHom.id ℂ A) hid x = x := k0Map_eq_id hid (fun _ => rfl) x
  rw [← h₂, ← h₁, k0Map_eq_of_homotopy F hF hFq s t]
  exact k0Map_eq_zero _ ht x

end Basic

/-- A short exact sequence of equivariant continuous maps of algebras. -/
structure IsExtension (η : AlgAction G I) (α : AlgAction G A) (β : AlgAction G B)
    (i : I →ₙₐ[ℂ] A) (p : A →ₙₐ[ℂ] B) : Prop where
  /-- The inclusion commutes with the actions. -/
  left_equivariant : η.IsEquivariant α i
  /-- The projection commutes with the actions. -/
  right_equivariant : α.IsEquivariant β p
  /-- The inclusion is injective. -/
  injective : Function.Injective i
  /-- The inclusion is continuous. -/
  continuous_left : Continuous i
  /-- The projection is continuous. -/
  continuous_right : Continuous p
  /-- The projection is surjective. -/
  surjective : Function.Surjective p
  /-- The kernel of the projection is the image of the inclusion. -/
  exact : ∀ a, p a = 0 ↔ ∃ x, i x = a

variable {η : AlgAction G I} {α : AlgAction G A} {β : AlgAction G B}
  {i : I →ₙₐ[ℂ] A} {p : A →ₙₐ[ℂ] B}

namespace IsExtension

omit [IsScalarTower ℂ I I] [SMulCommClass ℂ I I] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- The composite of the two maps is zero. -/
theorem apply_left_eq_zero (h : IsExtension η α β i p) (x : I) : p (i x) = 0 :=
  (h.exact _).2 ⟨x, rfl⟩

/-- The composite of the two homomorphisms on `K_0` is zero. -/
theorem k0Map_k0Map_eq_zero (h : IsExtension η α β i p) (y : η.k0) :
    k0Map p h.right_equivariant (k0Map i h.left_equivariant y) = 0 :=
  k0Map_comp_eq_zero h.left_equivariant h.right_equivariant h.apply_left_eq_zero y

variable [IsTopologicalGroup G] [CompactSpace G] [CompleteSpace A] [CompleteSpace B]

/-- Half exactness of an extension. -/
theorem exists_k0Map_eq (h : IsExtension η α β i p) {x : α.k0}
    (hx : k0Map p h.right_equivariant x = 0) : ∃ y, k0Map i h.left_equivariant y = x :=
  exists_k0Map_eq_of_k0Map_eq_zero h.left_equivariant h.right_equivariant h.injective
    h.continuous_right h.surjective (fun a => (h.exact a).1) hx

/-- An extension by an algebra with zero `K_0` gives an injection on `K_0`. -/
theorem k0Map_injective_of_forall_eq_zero (h : IsExtension η α β i p)
    (hI : ∀ y : η.k0, y = 0) : Function.Injective (k0Map p h.right_equivariant) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := h.exists_k0Map_eq hx
  rw [hI y, map_zero]

/-- An extension of an algebra with zero `K_0` gives a surjection on `K_0`. -/
theorem k0Map_surjective_of_forall_eq_zero (h : IsExtension η α β i p)
    (hB : ∀ y : β.k0, y = 0) : Function.Surjective (k0Map i h.left_equivariant) :=
  fun _ => h.exists_k0Map_eq (hB _)

end IsExtension

section Values

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [ParacompactSpace X] [CompleteSpace I] [CompleteSpace A] [CompleteSpace B]

omit [IsScalarTower ℂ I I] [SMulCommClass ℂ I I] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [CompleteSpace B] in
/-- A function with values in the kernel of an extension comes from the ideal. -/
theorem IsExtension.exists_mapValues_eq (h : IsExtension η α β i p) (f : C₀(X, A))
    (hf : ∀ x, p (f x) = 0) : ∃ φ, mapValues X i h.continuous_left φ = f := by
  let p' : A →L[ℂ] B :=
    { toFun := p
      map_add' := map_add p
      map_smul' := map_smul p
      cont := h.continuous_right }
  let S := p'.toLinearMap.ker
  have : CompleteSpace S :=
    (p'.isClosed_ker : IsClosed (S : Set A)).completeSpace_coe
  let i' : I →L[ℂ] S :=
    { toFun := fun x => ⟨i x, h.apply_left_eq_zero x⟩
      map_add' := fun x y => Subtype.ext (map_add i x y)
      map_smul' := fun c x => Subtype.ext (map_smul i c x)
      cont := h.continuous_left.subtype_mk _ }
  have hi' : Function.Surjective i' := fun a => by
    obtain ⟨x, hx⟩ := (h.exact a).1 a.2
    exact ⟨x, Subtype.ext hx⟩
  let g : C₀(X, S) := ⟨⟨fun x => ⟨f x, hf x⟩, (map_continuous f).subtype_mk _⟩,
    tendsto_subtype_rng.2 (zero_at_infty f)⟩
  obtain ⟨φ, hφ⟩ := exists_forall_apply_eq_of_surjective i' hi' g
  exact ⟨φ, ZeroAtInftyContinuousMap.ext fun x => congrArg Subtype.val (hφ x)⟩

omit [IsScalarTower ℂ I I] [SMulCommClass ℂ I I] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- The functions vanishing at infinity with values in an extension form an extension. -/
theorem IsExtension.zeroAtInfty (h : IsExtension η α β i p) :
    IsExtension (η.zeroAtInfty X) (α.zeroAtInfty X) (β.zeroAtInfty X)
      (mapValues X i h.continuous_left) (mapValues X p h.continuous_right) where
  left_equivariant := h.left_equivariant.mapValues h.continuous_left
  right_equivariant := h.right_equivariant.mapValues h.continuous_right
  injective φ ψ he := ZeroAtInftyContinuousMap.ext fun x => h.injective (by
    simpa using congrArg (fun f : C₀(X, A) => f x) he)
  continuous_left := continuous_mapValues X i h.continuous_left
  continuous_right := continuous_mapValues X p h.continuous_right
  surjective g := by
    obtain ⟨f, hf⟩ := exists_forall_apply_eq_of_surjective
      ({ toFun := p, map_add' := map_add p, map_smul' := map_smul p,
         cont := h.continuous_right } : A →L[ℂ] B) h.surjective g
    exact ⟨f, ZeroAtInftyContinuousMap.ext hf⟩
  exact f := ⟨fun hf => h.exists_mapValues_eq f fun x => by
      simpa using congrArg (fun φ : C₀(X, B) => φ x) hf,
    fun ⟨φ, hφ⟩ => ZeroAtInftyContinuousMap.ext fun x => by
      simp [← hφ, h.apply_left_eq_zero]⟩

end Values

section Contractible

variable (A) in
/-- The paths that vanish at a given time. -/
noncomputable def vanishingAt (t₀ : unitInterval) :
    NonUnitalSubalgebra ℂ C₀(unitInterval, A) where
  carrier := {f | f t₀ = 0}
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq] at *
    simp [hf, hg]
  zero_mem' := rfl
  mul_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq] at *
    simp [hf]
  smul_mem' c f hf := by
    simp only [Set.mem_ofPred_eq] at *
    simp [hf]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The condition to vanish at a given time. -/
@[simp]
theorem mem_vanishingAt {t₀ : unitInterval} {f : C₀(unitInterval, A)} :
    f ∈ vanishingAt A t₀ ↔ f t₀ = 0 := Iff.rfl

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The paths that vanish at a given time form a closed set. -/
theorem isClosed_vanishingAt (t₀ : unitInterval) :
    IsClosed (vanishingAt A t₀ : Set C₀(unitInterval, A)) :=
  isClosed_eq (continuous_evalHom t₀) continuous_const

variable (α) in
/-- The action on the paths that vanish at a given time. -/
noncomputable def vanishingAtAction (t₀ : unitInterval) :
    AlgAction G (NormedSubalgebra (vanishingAt A t₀)) :=
  (α.zeroAtInfty unitInterval).restrict (vanishingAt A t₀) fun g f hf => by
    simp only [mem_vanishingAt] at *
    simp [AlgAction.zeroAtInfty, hf]

/-- The affine map of the interval that contracts it to `t₀`. -/
noncomputable def contract (t₀ : unitInterval) (u : unitInterval) :
    C(unitInterval, unitInterval) where
  toFun s := ⟨(1 - (u : ℝ)) * t₀ + u * s,
    (convex_Icc (0 : ℝ) 1) t₀.2 s.2 (sub_nonneg.2 u.2.2) u.2.1 (by ring)⟩
  continuous_toFun := by fun_prop

open NormedSubalgebra in
/-- The paths that vanish at a given time have zero equivariant `K_0`. -/
theorem k0_vanishingAt_eq_zero [CompleteSpace A] (t₀ : unitInterval)
    (x : (α.vanishingAtAction t₀).k0) : x = 0 := by
  have : CompleteSpace (NormedSubalgebra (vanishingAt A t₀)) :=
    completeSpace_of_isClosed (isClosed_vanishingAt t₀)
  let F : unitInterval → NormedSubalgebra (vanishingAt A t₀) →ₙₐ[ℂ]
      NormedSubalgebra (vanishingAt A t₀) := fun u =>
    lift _ ((precomp (contract t₀ u)).comp (incl _)) fun f => by
      have he : contract t₀ u t₀ = t₀ := Subtype.ext (by simp [contract]; ring)
      simpa [he] using mem_vanishingAt.1 f.incl_mem
  refine k0_eq_zero_of_homotopy F (fun f => continuous_of_incl ?_)
    (fun u g f => NormedSubalgebra.ext ?_) (s := 1) (t := 0) (fun f => NormedSubalgebra.ext ?_)
    (fun f => NormedSubalgebra.ext ?_) x
  · refine continuous_of_uncurry _ ?_
    show Continuous fun q : unitInterval × unitInterval => incl _ f (contract t₀ q.1 q.2)
    refine (map_continuous (incl _ f)).comp ?_
    exact Continuous.subtype_mk (by fun_prop) _
  · refine ZeroAtInftyContinuousMap.ext fun s => ?_
    simp [F, vanishingAtAction, AlgAction.zeroAtInfty]
  · refine ZeroAtInftyContinuousMap.ext fun s => ?_
    show incl _ f (contract t₀ 1 s) = incl _ f s
    congr 1
    exact Subtype.ext (by simp [contract])
  · refine ZeroAtInftyContinuousMap.ext fun s => ?_
    show incl _ f (contract t₀ 0 s) = 0
    have he : contract t₀ 0 s = t₀ := Subtype.ext (by simp [contract])
    simpa [he] using mem_vanishingAt.1 f.incl_mem

end Contractible

end KTheory.AlgAction
