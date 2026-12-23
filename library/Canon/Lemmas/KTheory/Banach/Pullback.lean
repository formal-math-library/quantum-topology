/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Continuity
import Canon.Lemmas.KTheory.Banach.LongExact

/-!
# Pullback squares of Banach algebras

A pullback square with surjections to the common quotient gives the Mayer–Vietoris facts on
equivariant `K_0`: classes over the two corners with one image in the quotient come from the
pullback, and a class over the pullback that dies in both corners vanishes when the suspension
of a corner maps onto that of the quotient.  Functions vanishing at infinity keep such squares.

## Main results

* `KTheory.AlgAction.IsPullbackSquare`: the squares.
* `KTheory.AlgAction.IsPullbackSquare.exists_k0Map_eq`: gluing of classes.
* `KTheory.AlgAction.IsPullbackSquare.eq_zero_of_k0Map_eq_zero`: vanishing of classes.
* `KTheory.AlgAction.IsPullbackSquare.zeroAtInfty`: squares of functions.
-/

open Matrix
open scoped ZeroAtInfty

namespace KTheory

section Stable

variable {G : Type*} [Group G] [TopologicalSpace G] {R : Type*} [Ring R] [Algebra ℂ R]
  {σ : G →* (R →ₐ[ℂ] R)} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Idempotents with one representation and one class become conjugate after adding a free
module and a zero block. -/
theorem exists_conj_of_idemClass_eq {ρ : G →* Matrix ι ι ℂ} (hρ : Continuous ρ)
    {e d : Matrix ι ι R} (he : IsIdempotentElem e) (hd : IsIdempotentElem d)
    (heq : Intertwines σ ρ ρ e) (hdq : Intertwines σ ρ ρ d)
    (h : idemClass σ ρ hρ e he heq = idemClass σ ρ hρ d hd hdq) :
    ∃ (m : ℕ) (θ : G →* Matrix (Fin m) (Fin m) ℂ) (_ : Continuous θ)
      (w w' : Matrix ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)) ((ι ⊕ Fin m) ⊕ (ι ⊕ Fin m)) R),
      Intertwines σ (blockRep (blockRep ρ θ) (blockRep ρ θ))
        (blockRep (blockRep ρ θ) (blockRep ρ θ)) w ∧
      Intertwines σ (blockRep (blockRep ρ θ) (blockRep ρ θ))
        (blockRep (blockRep ρ θ) (blockRep ρ θ)) w' ∧
      w' * w = 1 ∧ w * w' = 1 ∧
      w * fromBlocks (fromBlocks e 0 0 1) 0 0 0 =
        fromBlocks (fromBlocks d 0 0 1) 0 0 0 * w := by
  obtain ⟨S, hS⟩ := exists_sum_equivalent_of_eq h
  refine ⟨S.rank, S.rep, S.continuous_rep, ?_⟩
  have hN : ∀ {d : Matrix ι ι R} (hd : IsIdempotentElem d) (hdq : Intertwines σ ρ ρ d),
      IdemEquiv σ (blockRep ρ S.rep) (fromBlocks d 0 0 S.matrix)
        (blockRep (numbered σ ρ hρ d hd hdq).rep S.rep)
        (fromBlocks (numbered σ ρ hρ d hd hdq).matrix 0 0 S.matrix) := fun hd hdq =>
    (idemEquiv_numbered σ hρ hd hdq).fromBlocks
      (IdemEquiv.refl S.isIdempotentElem S.equivariant)
  have hst : IdemEquiv σ (blockRep ρ S.rep) (fromBlocks e 0 0 S.matrix)
      (blockRep ρ S.rep) (fromBlocks d 0 0 S.matrix) :=
    ((hN he heq).trans (isIdempotentElem_fromBlocks he S.isIdempotentElem)
      (isIdempotentElem_fromBlocks (numbered σ ρ hρ d hd hdq).isIdempotentElem
        S.isIdempotentElem) hS).trans (isIdempotentElem_fromBlocks he S.isIdempotentElem)
      (isIdempotentElem_fromBlocks hd S.isIdempotentElem) (hN hd hdq).symm
  exact exists_conj_of_idemEquiv
    (isIdempotentElem_fromBlocks he IsIdempotentElem.one)
    (isIdempotentElem_fromBlocks hd IsIdempotentElem.one)
    (heq.fromBlocks intertwines_zero intertwines_zero intertwines_one)
    (hdq.fromBlocks intertwines_zero intertwines_zero intertwines_one)
    (idemEquiv_free_of_sum he hd S.isIdempotentElem heq hdq S.equivariant hst)

end Stable

namespace AlgAction

open ZeroAtInftyContinuousMap

variable {G : Type*} [Group G] [TopologicalSpace G] {A A₁ A₂ B : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [NonUnitalNormedRing A₁] [NormedSpace ℂ A₁] [IsScalarTower ℂ A₁ A₁] [SMulCommClass ℂ A₁ A₁]
  [NonUnitalNormedRing A₂] [NormedSpace ℂ A₂] [IsScalarTower ℂ A₂ A₂] [SMulCommClass ℂ A₂ A₂]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]

/-- A commuting square of equivariant continuous maps in which the first algebra is the pullback
of two surjections. -/
structure IsPullbackSquare (α : AlgAction G A) (α₁ : AlgAction G A₁) (α₂ : AlgAction G A₂)
    (β : AlgAction G B) (q₁ : A →ₙₐ[ℂ] A₁) (q₂ : A →ₙₐ[ℂ] A₂) (p₁ : A₁ →ₙₐ[ℂ] B)
    (p₂ : A₂ →ₙₐ[ℂ] B) : Prop where
  /-- The first projection commutes with the actions. -/
  equivariant_fst : α.IsEquivariant α₁ q₁
  /-- The second projection commutes with the actions. -/
  equivariant_snd : α.IsEquivariant α₂ q₂
  /-- The first map to the quotient commutes with the actions. -/
  equivariant_left : α₁.IsEquivariant β p₁
  /-- The second map to the quotient commutes with the actions. -/
  equivariant_right : α₂.IsEquivariant β p₂
  /-- The first projection is continuous. -/
  continuous_fst : Continuous q₁
  /-- The second projection is continuous. -/
  continuous_snd : Continuous q₂
  /-- The first map to the quotient is continuous. -/
  continuous_left : Continuous p₁
  /-- The second map to the quotient is continuous. -/
  continuous_right : Continuous p₂
  /-- The square commutes. -/
  comm : ∀ a, p₁ (q₁ a) = p₂ (q₂ a)
  /-- An element is determined by its two projections. -/
  ext : ∀ a a', q₁ a = q₁ a' → q₂ a = q₂ a' → a = a'
  /-- Two elements with one image in the quotient come from the pullback. -/
  exists_eq : ∀ a₁ a₂, p₁ a₁ = p₂ a₂ → ∃ a, q₁ a = a₁ ∧ q₂ a = a₂
  /-- The first map to the quotient is surjective. -/
  surjective_left : Function.Surjective p₁
  /-- The second map to the quotient is surjective. -/
  surjective_right : Function.Surjective p₂

/-- The kernel of a map of algebras, as a subalgebra. -/
def kerSubalgebra (q : A →ₙₐ[ℂ] B) : NonUnitalSubalgebra ℂ A where
  carrier := {a | q a = 0}
  add_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; simp [ha, hb]
  zero_mem' := map_zero q
  mul_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; simp [ha, hb]
  smul_mem' c a ha := by simp only [Set.mem_ofPred_eq] at *; simp [ha]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- The condition to lie in the kernel. -/
@[simp]
theorem mem_kerSubalgebra {q : A →ₙₐ[ℂ] B} {a : A} : a ∈ kerSubalgebra q ↔ q a = 0 := Iff.rfl

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- The kernel of a continuous map is closed. -/
theorem isClosed_kerSubalgebra {q : A →ₙₐ[ℂ] B} (hq : Continuous q) :
    IsClosed (kerSubalgebra q : Set A) :=
  isClosed_eq hq continuous_const

variable {α : AlgAction G A} {α₁ : AlgAction G A₁} {α₂ : AlgAction G A₂} {β : AlgAction G B}
  {q₁ : A →ₙₐ[ℂ] A₁} {q₂ : A →ₙₐ[ℂ] A₂} {p₁ : A₁ →ₙₐ[ℂ] B} {p₂ : A₂ →ₙₐ[ℂ] B}

/-- The action on the kernel of an equivariant map. -/
noncomputable def kerAction (hq : α.IsEquivariant α₁ q₁) :
    AlgAction G (NormedSubalgebra (kerSubalgebra q₁)) :=
  α.restrict (kerSubalgebra q₁) fun g a ha => by
    rw [mem_kerSubalgebra] at *
    rw [hq, ha, map_zero]

namespace IsPullbackSquare

variable (h : IsPullbackSquare α α₁ α₂ β q₁ q₂ p₁ p₂)

include h

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A₁ A₁] [SMulCommClass ℂ A₁ A₁]
  [IsScalarTower ℂ A₂ A₂] [SMulCommClass ℂ A₂ A₂] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- The first projection is surjective. -/
theorem surjective_fst : Function.Surjective q₁ := fun a₁ => by
  obtain ⟨a₂, ha₂⟩ := h.surjective_right (p₁ a₁)
  obtain ⟨a, ha, -⟩ := h.exists_eq a₁ a₂ ha₂.symm
  exact ⟨a, ha⟩

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A₁ A₁] [SMulCommClass ℂ A₁ A₁]
  [IsScalarTower ℂ A₂ A₂] [SMulCommClass ℂ A₂ A₂] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- The kernel of the first projection is an ideal of the first algebra. -/
theorem isExtension_fst : IsExtension (kerAction h.equivariant_fst) α α₁
    (NormedSubalgebra.incl (kerSubalgebra q₁)) q₁ where
  left_equivariant _ _ := rfl
  right_equivariant := h.equivariant_fst
  injective := fun _ _ he => NormedSubalgebra.ext he
  continuous_left := NormedSubalgebra.continuous_incl
  continuous_right := h.continuous_fst
  surjective := h.surjective_fst
  exact a := ⟨fun ha => ⟨⟨a, ha⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.incl_mem⟩

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A₁ A₁] [SMulCommClass ℂ A₁ A₁]
  [IsScalarTower ℂ A₂ A₂] [SMulCommClass ℂ A₂ A₂] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- The kernel of the first projection is the ideal of the second corner. -/
theorem isExtension_snd : IsExtension (kerAction h.equivariant_fst) α₂ β
    (q₂.comp (NormedSubalgebra.incl (kerSubalgebra q₁))) p₂ where
  left_equivariant g x := h.equivariant_snd g _
  right_equivariant := h.equivariant_right
  injective x y he := NormedSubalgebra.ext
    (h.ext _ _ ((mem_kerSubalgebra.1 x.incl_mem).trans (mem_kerSubalgebra.1 y.incl_mem).symm) he)
  continuous_left := h.continuous_snd.comp NormedSubalgebra.continuous_incl
  continuous_right := h.continuous_right
  surjective := h.surjective_right
  exact a₂ := ⟨fun ha => by
      obtain ⟨a, ha₁, ha₂⟩ := h.exists_eq 0 a₂ (by rw [map_zero, ha])
      exact ⟨⟨a, ha₁⟩, ha₂⟩,
    fun ⟨x, hx⟩ => by
      rw [← hx]
      show p₂ (q₂ (NormedSubalgebra.incl _ x)) = 0
      rw [← h.comm, mem_kerSubalgebra.1 x.incl_mem, map_zero]⟩

variable [IsTopologicalGroup G] [CompactSpace G] [CompleteSpace A] [CompleteSpace A₁]
  [CompleteSpace A₂] [CompleteSpace B]

/-- **A class that dies on both corners vanishes, when the suspension of the first corner maps
onto that of the quotient.** -/
theorem eq_zero_of_k0Map_eq_zero
    (hs : Function.Surjective (k0Map (mapValues ℝ p₁ h.continuous_left)
      (h.equivariant_left.mapValues h.continuous_left)))
    {x : α.k0} (h₁ : k0Map q₁ h.equivariant_fst x = 0)
    (h₂ : k0Map q₂ h.equivariant_snd x = 0) : x = 0 := by
  have : CompleteSpace (NormedSubalgebra (kerSubalgebra q₁)) :=
    NormedSubalgebra.completeSpace_of_isClosed (isClosed_kerSubalgebra h.continuous_fst)
  obtain ⟨z, rfl⟩ := h.isExtension_fst.exists_k0Map_eq h₁
  rw [k0Map_k0Map] at h₂
  obtain ⟨w, hw⟩ := (h.isExtension_snd.k0Map_eq_zero_iff_exists_boundary z).1 h₂
  obtain ⟨w₁, rfl⟩ := hs w
  have hid : (kerAction h.equivariant_fst).IsEquivariant (kerAction h.equivariant_fst)
      (NonUnitalAlgHom.id ℂ _) := fun _ _ => rfl
  have hnat := h.isExtension_fst.boundary_natural h.isExtension_snd
    (fI := NonUnitalAlgHom.id ℂ _) hid h.equivariant_snd h.equivariant_left h.continuous_left
    (fun _ => rfl) h.comm w₁
  rw [k0Map_eq_id hid (fun _ => rfl), hw] at hnat
  exact (h.isExtension_fst.k0Map_eq_zero_iff_exists_boundary z).2 ⟨w₁, hnat⟩

omit [CompleteSpace A] [CompleteSpace A₂] in
/-- **Classes on the corners with one image in the quotient come from the pullback.** -/
theorem exists_k0Map_eq {y₁ : α₁.k0} {y₂ : α₂.k0}
    (hy : k0Map p₁ h.equivariant_left y₁ = k0Map p₂ h.equivariant_right y₂) :
    ∃ x, k0Map q₁ h.equivariant_fst x = y₁ ∧ k0Map q₂ h.equivariant_snd x = y₂ := by
  borelize G
  obtain ⟨n₁, ρ, hρ, e₁, he₁, he₁q, rfl⟩ := exists_eq_relClass y₁
  obtain ⟨n₂, π, hπ, e₂, he₂, he₂q, rfl⟩ := exists_eq_relClass y₂
  -- the two idempotents, padded by the scalar part of the other one
  let s₁ : Matrix (Fin n₁) (Fin n₁) (Unitization ℂ A₂) :=
    (e₁.map (Unitization.fstHom ℂ A₁)).map (Algebra.ofId ℂ (Unitization ℂ A₂))
  let s₂ : Matrix (Fin n₂) (Fin n₂) (Unitization ℂ A₁) :=
    (e₂.map (Unitization.fstHom ℂ A₂)).map (Algebra.ofId ℂ (Unitization ℂ A₁))
  have hs₁ : IsIdempotentElem s₁ :=
    isIdempotentElem_map_algHom (isIdempotentElem_map_algHom he₁ _) _
  have hs₂ : IsIdempotentElem s₂ :=
    isIdempotentElem_map_algHom (isIdempotentElem_map_algHom he₂ _) _
  have hs₁q : Intertwines α₂.unitAction ρ ρ s₁ :=
    (he₁q.map_algHom (τ := (1 : G →* (ℂ →ₐ[ℂ] ℂ))) _ α₁.fstHom_unitAction).map_algHom _
      fun g r => α₂.ofId_unitAction g r
  have hs₂q : Intertwines α₁.unitAction π π s₂ :=
    (he₂q.map_algHom (τ := (1 : G →* (ℂ →ₐ[ℂ] ℂ))) _ α₂.fstHom_unitAction).map_algHom _
      fun g r => α₁.ofId_unitAction g r
  have hsc₁ : scalarPart s₁ = s₁ := by
    ext i j <;> simp [s₁, scalarPart, Algebra.ofId_apply, Unitization.algebraMap_eq_inl]
  have hsc₂ : scalarPart s₂ = s₂ := by
    ext i j <;> simp [s₂, scalarPart, Algebra.ofId_apply, Unitization.algebraMap_eq_inl]
  let E₁ := fromBlocks e₁ 0 0 s₂
  let E₂ := fromBlocks s₁ 0 0 e₂
  have hE₁ : IsIdempotentElem E₁ := isIdempotentElem_fromBlocks he₁ hs₂
  have hE₂ : IsIdempotentElem E₂ := isIdempotentElem_fromBlocks hs₁ he₂
  have hE₁q : Intertwines α₁.unitAction (blockRep ρ π) (blockRep ρ π) E₁ :=
    he₁q.fromBlocks intertwines_zero intertwines_zero hs₂q
  have hE₂q : Intertwines α₂.unitAction (blockRep ρ π) (blockRep ρ π) E₂ :=
    hs₁q.fromBlocks intertwines_zero intertwines_zero he₂q
  have hR := continuous_blockRep hρ hπ
  have hc₁ : relClass hR hE₁ hE₁q = relClass hρ he₁ he₁q := by
    rw [relClass_fromBlocks hρ hπ he₁ hs₂ he₁q hs₂q,
      relClass_eq_zero_of_scalarPart_eq hπ hs₂ hs₂q hsc₂, add_zero]
  have hc₂ : relClass hR hE₂ hE₂q = relClass hπ he₂ he₂q := by
    rw [relClass_fromBlocks hρ hπ hs₁ he₂ hs₁q he₂q,
      relClass_eq_zero_of_scalarPart_eq hρ hs₁ hs₁q hsc₁, zero_add]
  -- their images have one scalar part, so one class
  have hsp : scalarPart (E₁.map (unitMap p₁)) = scalarPart (E₂.map (unitMap p₂)) := by
    ext (i | i) (j | j) <;>
      simp [E₁, E₂, s₁, s₂, scalarPart, Algebra.ofId_apply, Unitization.algebraMap_eq_inl]
  rw [← hc₁, ← hc₂, k0Map_relClass, k0Map_relClass] at hy
  have hy' := congrArg Subtype.val hy
  rw [coe_relClass, coe_relClass, idemClass_of_eq hR
    (isIdempotentElem_scalarPart (isIdempotentElem_map_algHom hE₁ (unitMap p₁)))
    (isIdempotentElem_scalarPart (isIdempotentElem_map_algHom hE₂ (unitMap p₂)))
    (intertwines_scalarPart (hE₁q.map_algHom _ h.equivariant_left.unitMap))
    (intertwines_scalarPart (hE₂q.map_algHom _ h.equivariant_right.unitMap)) hsp,
    sub_left_inj] at hy'
  obtain ⟨m, θ, hθ, w, w', hw, hw', k₁, k₂, hconj⟩ := exists_conj_of_idemClass_eq hR _ _ _ _ hy'
  let Q := blockRep (blockRep (blockRep ρ π) θ) (blockRep (blockRep ρ π) θ)
  have hQ : Continuous Q :=
    continuous_blockRep (continuous_blockRep hR hθ) (continuous_blockRep hR hθ)
  -- the conjugation, added to its inverse, lifts to the first corner
  obtain ⟨U, hU, hUp⟩ := exists_intertwiner_map_eq h.equivariant_left h.continuous_left hQ hQ hw
    fun i k => h.surjective_left _
  obtain ⟨V, hV, hVp⟩ := exists_intertwiner_map_eq h.equivariant_left h.continuous_left hQ hQ hw'
    fun i k => h.surjective_left _
  let F₁ := fromBlocks (fromBlocks E₁ 0 0 (1 : Matrix (Fin m) (Fin m) (Unitization ℂ A₁))) 0 0
    (0 : Matrix ((Fin n₁ ⊕ Fin n₂) ⊕ Fin m) ((Fin n₁ ⊕ Fin n₂) ⊕ Fin m) (Unitization ℂ A₁))
  let F₂ := fromBlocks (fromBlocks E₂ 0 0 (1 : Matrix (Fin m) (Fin m) (Unitization ℂ A₂))) 0 0
    (0 : Matrix ((Fin n₁ ⊕ Fin n₂) ⊕ Fin m) ((Fin n₁ ⊕ Fin n₂) ⊕ Fin m) (Unitization ℂ A₂))
  have hF₁ : IsIdempotentElem F₁ :=
    isIdempotentElem_fromBlocks (isIdempotentElem_fromBlocks hE₁ .one) .zero
  have hF₂ : IsIdempotentElem F₂ :=
    isIdempotentElem_fromBlocks (isIdempotentElem_fromBlocks hE₂ .one) .zero
  have hF₁q : Intertwines α₁.unitAction Q Q F₁ :=
    (hE₁q.fromBlocks intertwines_zero intertwines_zero intertwines_one).fromBlocks
      intertwines_zero intertwines_zero intertwines_zero
  have hF₂q : Intertwines α₂.unitAction Q Q F₂ :=
    (hE₂q.fromBlocks intertwines_zero intertwines_zero intertwines_one).fromBlocks
      intertwines_zero intertwines_zero intertwines_zero
  let O₁ : Matrix (((Fin n₁ ⊕ Fin n₂) ⊕ Fin m) ⊕ ((Fin n₁ ⊕ Fin n₂) ⊕ Fin m))
    (((Fin n₁ ⊕ Fin n₂) ⊕ Fin m) ⊕ ((Fin n₁ ⊕ Fin n₂) ⊕ Fin m)) (Unitization ℂ A₁) := 0
  let Z₁ := diagLift U V * fromBlocks F₁ 0 0 O₁ * diagLiftInv U V
  let Z₂ := fromBlocks F₂ 0 0 (0 : Matrix (((Fin n₁ ⊕ Fin n₂) ⊕ Fin m) ⊕
    ((Fin n₁ ⊕ Fin n₂) ⊕ Fin m)) (((Fin n₁ ⊕ Fin n₂) ⊕ Fin m) ⊕
    ((Fin n₁ ⊕ Fin n₂) ⊕ Fin m)) (Unitization ℂ A₂))
  have hP₁ : IsIdempotentElem (fromBlocks F₁ 0 0 O₁) := isIdempotentElem_fromBlocks hF₁ .zero
  have hP₁q : Intertwines α₁.unitAction (blockRep Q Q) (blockRep Q Q) (fromBlocks F₁ 0 0 O₁) :=
    hF₁q.fromBlocks intertwines_zero intertwines_zero intertwines_zero
  have hW₁ := diagLiftInv_mul_diagLift U V
  have hW₂ := diagLift_mul_diagLiftInv U V
  have hZ₁ : IsIdempotentElem Z₁ := by
    show Z₁ * Z₁ = Z₁
    simp only [Z₁, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagLiftInv U V) (diagLift U V), hW₁, Matrix.one_mul,
      ← Matrix.mul_assoc (fromBlocks F₁ 0 0 O₁) (fromBlocks F₁ 0 0 O₁), hP₁.eq]
  have hZ₁q : Intertwines α₁.unitAction (blockRep Q Q) (blockRep Q Q) Z₁ :=
    ((intertwines_diagLift hU hV).mul hP₁q).mul (intertwines_diagLiftInv hU hV)
  have hZ₂ : IsIdempotentElem Z₂ := isIdempotentElem_fromBlocks hF₂ .zero
  have hZ₂q : Intertwines α₂.unitAction (blockRep Q Q) (blockRep Q Q) Z₂ :=
    hF₂q.fromBlocks intertwines_zero intertwines_zero intertwines_zero
  have hZ : Z₁.map (unitMap p₁) = Z₂.map (unitMap p₂) := by
    simp only [Z₁, Z₂, F₁, F₂, O₁, Matrix.map_mul, map_diagLift, map_diagLiftInv, hUp, hVp,
      diagLift_eq k₁ k₂, diagLiftInv_eq k₁ k₂, fromBlocks_map,
      Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _),
      fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    rw [hconj, Matrix.mul_assoc, k₂, Matrix.mul_one]
  -- the idempotent over the pullback
  have hlift : ∀ i k, ∃ z : Unitization ℂ A, unitMap q₁ z = Z₁ i k ∧ unitMap q₂ z = Z₂ i k := by
    intro i k
    have hik := congrFun (congrFun hZ i) k
    obtain ⟨a, ha₁, ha₂⟩ := h.exists_eq (Z₁ i k).snd (Z₂ i k).snd (by
      simpa using congrArg (fun u : Unitization ℂ _ => u.snd) hik)
    exact ⟨Unitization.inl (Z₁ i k).fst + (a : Unitization ℂ A),
      Unitization.ext (by simp) (by simp [ha₁]),
      Unitization.ext (by simpa using congrArg (fun u : Unitization ℂ _ => u.fst) hik) (by simp [ha₂])⟩
  choose z hz₁ hz₂ using hlift
  let Z : Matrix _ _ (Unitization ℂ A) := Matrix.of z
  have hZm₁ : Z.map (unitMap q₁) = Z₁ := Matrix.ext hz₁
  have hZm₂ : Z.map (unitMap q₂) = Z₂ := Matrix.ext hz₂
  have hinj : ∀ u v : Unitization ℂ A, unitMap q₁ u = unitMap q₁ v →
      unitMap q₂ u = unitMap q₂ v → u = v := fun u v e₁ e₂ =>
    Unitization.ext (by simpa using congrArg (fun u : Unitization ℂ _ => u.fst) e₁)
      (h.ext _ _ (by simpa using congrArg (fun u : Unitization ℂ _ => u.snd) e₁)
        (by simpa using congrArg (fun u : Unitization ℂ _ => u.snd) e₂))
  let κ := (((Fin n₁ ⊕ Fin n₂) ⊕ Fin m) ⊕ ((Fin n₁ ⊕ Fin n₂) ⊕ Fin m)) ⊕
    (((Fin n₁ ⊕ Fin n₂) ⊕ Fin m) ⊕ ((Fin n₁ ⊕ Fin n₂) ⊕ Fin m))
  have hext : ∀ {M N : Matrix κ κ (Unitization ℂ A)}, M.map (unitMap q₁) = N.map (unitMap q₁) →
      M.map (unitMap q₂) = N.map (unitMap q₂) → M = N := fun {M N} e₁ e₂ =>
    Matrix.ext fun i k => hinj _ _ (congrFun (congrFun e₁ i) k) (congrFun (congrFun e₂ i) k)
  have hZi : IsIdempotentElem Z := hext
    (by rw [Matrix.map_mul, hZm₁, hZ₁.eq]) (by rw [Matrix.map_mul, hZm₂, hZ₂.eq])
  have hZq : Intertwines α.unitAction (blockRep Q Q) (blockRep Q Q) Z := fun g => by
    refine hext ?_ ?_
    · have hσ : (Z.map (α.unitAction g)).map (unitMap q₁) = Z₁.map (α₁.unitAction g) := by
        rw [← hZm₁]
        ext i k : 1
        simpa using h.equivariant_fst.unitMap g (Z i k)
      have hc : ∀ M : Matrix κ κ ℂ, (M.map (algebraMap ℂ (Unitization ℂ A))).map (unitMap q₁) =
          M.map (algebraMap ℂ (Unitization ℂ A₁)) := fun M => Matrix.ext fun i k => by simp
      simp only [Matrix.map_mul, hZm₁, hσ, hc]
      exact hZ₁q g
    · have hσ : (Z.map (α.unitAction g)).map (unitMap q₂) = Z₂.map (α₂.unitAction g) := by
        rw [← hZm₂]
        ext i k : 1
        simpa using h.equivariant_snd.unitMap g (Z i k)
      have hc : ∀ M : Matrix κ κ ℂ, (M.map (algebraMap ℂ (Unitization ℂ A))).map (unitMap q₂) =
          M.map (algebraMap ℂ (Unitization ℂ A₂)) := fun M => Matrix.ext fun i k => by simp
      simp only [Matrix.map_mul, hZm₂, hσ, hc]
      exact hZ₂q g
  have hQQ := continuous_blockRep hQ hQ
  refine ⟨relClass hQQ hZi hZq, ?_, ?_⟩
  · rw [k0Map_relClass, ← hc₁, ← relClass_pad hR hθ hE₁ hE₁q,
      relClass_of_eq hQQ _ hZ₁ _ hZ₁q hZm₁]
    exact (relClass_congr hQQ hQQ hP₁ hZ₁ hP₁q hZ₁q (IdemEquiv.of_conj
      (intertwines_diagLift hU hV) (intertwines_diagLiftInv hU hV) hW₁ hW₂ hP₁ hP₁q
      (by rw [Matrix.mul_assoc _ (diagLiftInv U V) (diagLift U V), hW₁, Matrix.mul_one]))).symm.trans
      (relClass_congr _ _ _ _ _ _ (idemEquiv_fromBlocks_zero hF₁ hF₁q))
  · rw [k0Map_relClass, ← hc₂, ← relClass_pad hR hθ hE₂ hE₂q,
      relClass_of_eq hQQ _ hZ₂ _ hZ₂q hZm₂]
    exact relClass_congr _ _ _ _ _ _ (idemEquiv_fromBlocks_zero hF₂ hF₂q)

omit [IsTopologicalGroup G] [CompactSpace G] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [IsScalarTower ℂ A₁ A₁] [SMulCommClass ℂ A₁ A₁] [IsScalarTower ℂ A₂ A₂] [SMulCommClass ℂ A₂ A₂]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- **Functions vanishing at infinity with values in a pullback square form one.** -/
theorem zeroAtInfty (X : Type*) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [ParacompactSpace X] : IsPullbackSquare (α.zeroAtInfty X) (α₁.zeroAtInfty X)
      (α₂.zeroAtInfty X) (β.zeroAtInfty X) (mapValues X q₁ h.continuous_fst)
      (mapValues X q₂ h.continuous_snd) (mapValues X p₁ h.continuous_left)
      (mapValues X p₂ h.continuous_right) where
  equivariant_fst := h.equivariant_fst.mapValues _
  equivariant_snd := h.equivariant_snd.mapValues _
  equivariant_left := h.equivariant_left.mapValues _
  equivariant_right := h.equivariant_right.mapValues _
  continuous_fst := continuous_mapValues X q₁ _
  continuous_snd := continuous_mapValues X q₂ _
  continuous_left := continuous_mapValues X p₁ _
  continuous_right := continuous_mapValues X p₂ _
  comm f := ZeroAtInftyContinuousMap.ext fun x => h.comm (f x)
  ext f f' e₁ e₂ := ZeroAtInftyContinuousMap.ext fun x =>
    h.ext _ _ (congrArg (fun φ : C₀(X, A₁) => φ x) e₁) (congrArg (fun φ : C₀(X, A₂) => φ x) e₂)
  exists_eq f₁ f₂ hf := by
    let P₁ : A₁ →L[ℂ] B :=
      { toFun := p₁, map_add' := map_add p₁, map_smul' := map_smul p₁, cont := h.continuous_left }
    let P₂ : A₂ →L[ℂ] B :=
      { toFun := p₂, map_add' := map_add p₂, map_smul' := map_smul p₂, cont := h.continuous_right }
    let Δ : A₁ × A₂ →L[ℂ] B := P₁.comp (ContinuousLinearMap.fst ℂ A₁ A₂) -
      P₂.comp (ContinuousLinearMap.snd ℂ A₁ A₂)
    let S := Δ.toLinearMap.ker
    have : CompleteSpace S := (Δ.isClosed_ker : IsClosed (S : Set (A₁ × A₂))).completeSpace_coe
    let q : A →L[ℂ] S :=
      { toFun := fun a => ⟨(q₁ a, q₂ a), show p₁ (q₁ a) - p₂ (q₂ a) = 0 by rw [h.comm, sub_self]⟩
        map_add' := fun a b => Subtype.ext (by simp)
        map_smul' := fun c a => Subtype.ext (by simp)
        cont := (h.continuous_fst.prodMk h.continuous_snd).subtype_mk _ }
    have hq : Function.Surjective q := fun a => by
      obtain ⟨x, hx₁, hx₂⟩ := h.exists_eq a.1.1 a.1.2 (sub_eq_zero.1 a.2)
      exact ⟨x, Subtype.ext (Prod.ext hx₁ hx₂)⟩
    let g : C₀(X, S) := ⟨⟨fun x => ⟨(f₁ x, f₂ x), show p₁ (f₁ x) - p₂ (f₂ x) = 0 from
        sub_eq_zero.2 (congrArg (fun φ : C₀(X, B) => φ x) hf)⟩,
        ((map_continuous f₁).prodMk (map_continuous f₂)).subtype_mk _⟩,
      tendsto_subtype_rng.2 ((zero_at_infty f₁).prodMk_nhds (zero_at_infty f₂))⟩
    obtain ⟨φ, hφ⟩ := exists_forall_apply_eq_of_surjective q hq g
    exact ⟨φ, ZeroAtInftyContinuousMap.ext fun x => congrArg (fun a : S => a.1.1) (hφ x),
      ZeroAtInftyContinuousMap.ext fun x => congrArg (fun a : S => a.1.2) (hφ x)⟩
  surjective_left g := by
    obtain ⟨f, hf⟩ := exists_forall_apply_eq_of_surjective
      ({ toFun := p₁, map_add' := map_add p₁, map_smul' := map_smul p₁,
         cont := h.continuous_left } : A₁ →L[ℂ] B) h.surjective_left g
    exact ⟨f, ZeroAtInftyContinuousMap.ext hf⟩
  surjective_right g := by
    obtain ⟨f, hf⟩ := exists_forall_apply_eq_of_surjective
      ({ toFun := p₂, map_add' := map_add p₂, map_smul' := map_smul p₂,
         cont := h.continuous_right } : A₂ →L[ℂ] B) h.surjective_right g
    exact ⟨f, ZeroAtInftyContinuousMap.ext hf⟩

end IsPullbackSquare

end AlgAction

end KTheory
