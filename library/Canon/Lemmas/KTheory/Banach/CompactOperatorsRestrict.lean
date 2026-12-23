/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.CompactOperators
import Canon.Lemmas.KTheory.Banach.PeriodicityRestrict

/-!
# Compact operators with a projective action under a change of group

Two projective actions on the compact operators of one Hilbert space that are related by
homomorphisms of the groups and of the extensions, compatible with the representations, have the
invariant subspaces of the larger group among those of the smaller one.  So the isomorphisms of
the equivariant `K_0` with the twisted parts of the representation rings take the change of group
to the restriction of representations.

## Main results

* `KTheory.IsCompactOperatorModel.k0Equiv`: the isomorphism with the twisted classes.
* `KTheory.IsCompactOperatorModel.k0Equiv_k0Map_k0Restrict`: it is natural in the group.
-/

open Matrix

namespace KTheory

variable {H H' E E' : Type*} [Group H] [TopologicalSpace H] [Group H'] [TopologicalSpace H']
  [Group E] [TopologicalSpace E] [Group E'] [TopologicalSpace E']
  {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
  {A A' : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [NonUnitalNormedRing A'] [NormedSpace ℂ A'] [IsScalarTower ℂ A' A']
  [SMulCommClass ℂ A' A'] {α : AlgAction H A} {α' : AlgAction H' A'} {q : E →* H} {q' : E' →* H'}
  {χ : E → ℂ} {χ' : E' → ℂ} {W : E →* (𝓗 →L[ℂ] 𝓗)} {W' : E' →* (𝓗 →L[ℂ] 𝓗)}
  {ev : A →ₙₐ[ℂ] (𝓗 →L[ℂ] 𝓗)} {ev' : A' →ₙₐ[ℂ] (𝓗 →L[ℂ] 𝓗)}

omit [TopologicalSpace E] [TopologicalSpace E'] in
/-- A subspace invariant under a representation, as one invariant under its restriction. -/
def FiniteInvariant.comap (Ψ : E' →* E) (hW : ∀ e, W (Ψ e) = W' e) (V : FiniteInvariant W) :
    FiniteInvariant W' :=
  ⟨V.1, V.2.1, fun e v hv => hW e ▸ V.2.2 (Ψ e) v hv⟩

namespace IsCompactOperatorModel

variable [IsTopologicalGroup E] [CompactSpace E] [CompleteSpace 𝓗] [T2Space H]
  (hM : IsCompactOperatorModel α q χ W ev)

/-- The isomorphism of the equivariant `K_0` of the compact operators with the twisted part of
the representation ring of the extension. -/
noncomputable def k0Equiv [Nontrivial 𝓗] [IsTopologicalGroup H] [CompactSpace H]
    [CompleteSpace A] : α.k0 ≃+ twistedClasses q χ :=
  hM.exists_addEquiv.choose

/-- On the classes of a corner the isomorphism flattens idempotents. -/
theorem k0Equiv_k0Map [Nontrivial 𝓗] [IsTopologicalGroup H] [CompactSpace H] [CompleteSpace A]
    (V : NonzeroInvariant W) (y : (hM.cornerAction V.1).k0) :
    (hM.k0Equiv (AlgAction.k0Map (NonUnitalSubalgebraClass.subtype _)
      (hM.isLimitCone.equivariant_cone V) y) : equivariantK0 (1 : E →* (ℂ →ₐ[ℂ] ℂ))) =
      hM.cornerHom V y :=
  hM.exists_addEquiv.choose_spec V y

variable [IsTopologicalGroup E'] [CompactSpace E'] (hM' : IsCompactOperatorModel α' q' χ' W' ev')
  {ψ : H' →* H} (hψ : Continuous ψ) {Ψ : E' →* E} (hΨ : Continuous Ψ)
  (hq : ∀ e, q (Ψ e) = ψ (q' e)) (hW : ∀ e, W (Ψ e) = W' e) {f : A →ₙₐ[ℂ] A'}
  (hev : ∀ a, ev' (f a) = ev a) (hf : (α.comap ψ hψ).IsEquivariant α' f)

omit [IsTopologicalGroup E] [CompactSpace E] [IsTopologicalGroup E'] [CompactSpace E']
  [CompleteSpace 𝓗] [T2Space H] [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace E]
  [TopologicalSpace E'] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A' A']
  [SMulCommClass ℂ A' A'] in
include hev in
/-- The map takes a corner into the corner of the same subspace. -/
theorem apply_mem_corner_comap (V : FiniteInvariant W) {a : A} (ha : a ∈ corner ev V) :
    f a ∈ corner ev' (V.comap Ψ hW) :=
  mem_corner.2 (by rw [hev]; exact mem_corner.1 ha)

/-- The map of the corners. -/
noncomputable def cornerComap (V : FiniteInvariant W) :
    corner ev V →ₙₐ[ℂ] corner ev' (V.comap Ψ hW) :=
  NonUnitalAlgHom.codRestrict (f.comp (NonUnitalSubalgebraClass.subtype _)) _
    fun a => apply_mem_corner_comap hW hev V a.2

omit [IsTopologicalGroup E] [CompactSpace E] [IsTopologicalGroup E'] [CompactSpace E']
  [CompleteSpace 𝓗] [T2Space H] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] in
include hf in
/-- The map of the corners is equivariant along the homomorphism. -/
theorem isEquivariant_cornerComap (V : FiniteInvariant W) :
    ((hM.cornerAction V).comap ψ hψ).IsEquivariant (hM'.cornerAction (V.comap Ψ hW))
      (cornerComap hW hev V) := fun h a => Subtype.ext (hf h (a : A))

omit [IsTopologicalGroup E] [CompactSpace E] [IsTopologicalGroup E'] [CompactSpace E']
  [CompleteSpace 𝓗] [T2Space H] in
include hq in
/-- **Flattening commutes with the change of group.** -/
theorem cornerHom_cornerComap (V : NonzeroInvariant W) (y : (hM.cornerAction V.1).k0) :
    hM'.cornerHom ⟨V.1.comap Ψ hW, V.2⟩
        (AlgAction.k0Map (cornerComap hW hev V.1)
          (hM.isEquivariant_cornerComap hM' hψ hW hev hf V.1)
          ((hM.cornerAction V.1).k0Restrict ψ hψ y)) =
      restrictMap (σ := (1 : E →* (ℂ →ₐ[ℂ] ℂ))) (σ' := (1 : E' →* (ℂ →ₐ[ℂ] ℂ)))
        (f := AlgHom.id ℂ ℂ) (fun _ _ => rfl) hΨ (hM.cornerHom V y) := by
  let V' : NonzeroInvariant W' := ⟨V.1.comap Ψ hW, V.2⟩
  have hg := hM.isEquivariant_cornerComap hM' hψ hW hev hf V.1
  have hl := (hM'.cornerAction V'.1).lift_unitAction _ (hM'.compressHom_equivariant V'.1)
  have hc : ∀ k r, (Unitization.lift (compressHom ev' V'.1)).comp
        (AlgAction.unitMap (cornerComap hW hev V.1))
        ((hM.cornerAction V.1).unitAction (ψ k) r) =
      hM'.matrixAction V'.1 k ((Unitization.lift (compressHom ev' V'.1)).comp
        (AlgAction.unitMap (cornerComap hW hev V.1)) r) := fun k r =>
    (congrArg _ (hg.unitMap k r)).trans (hl k _)
  refine (congrArg (collapseHom (hM'.matrixAction_proj V'.1) hM'.surjective_proj
    (hM'.isTwistedExtension_matrixRep V'.1))
    ((congrArg (equivariantK0.map _ hl) (AlgAction.coe_k0Map_k0Restrict hψ hg y)).trans
      (map_restrictMap hψ _ _ hl hc _))).trans ?_
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (collapseHom (hM'.matrixAction_proj V'.1) hM'.surjective_proj
      (hM'.isTwistedExtension_matrixRep V'.1)).comp (restrictMap hc hψ))
    (ψ := (restrictMap (σ := (1 : E →* (ℂ →ₐ[ℂ] ℂ))) (σ' := (1 : E' →* (ℂ →ₐ[ℂ] ℂ)))
        (f := AlgHom.id ℂ ℂ) (fun _ _ => rfl) hΨ).comp
      ((collapseHom (hM.matrixAction_proj V.1) hM.surjective_proj
        (hM.isTwistedExtension_matrixRep V.1)).comp
        (equivariantK0.map (Unitization.lift (compressHom ev V.1))
          ((hM.cornerAction V.1).lift_unitAction _ (hM.compressHom_equivariant V.1)))))
      fun P => ?_) (y : equivariantK0 (hM.cornerAction V.1).unitAction)
  simp only [AddMonoidHom.comp_apply, restrictMap_of, equivariantK0.map, equivariantK0.lift_of,
    collapseHom_of, restrictMap_idemClass]
  have hrep : (tensorRep (P.rep.comp q) V.1.matrixRep).comp Ψ =
      tensorRep ((P.rep.comp ψ).comp q') V'.1.matrixRep := MonoidHom.ext fun e => by
    simp only [MonoidHom.comp_apply, tensorRep_apply, hq]
    exact congrArg _ (congrArg V.1.coeff (hW e))
  have key : ∀ {ρ ρ' : E' →* Matrix (Fin P.rank × Fin V'.1.dim) (Fin P.rank × Fin V'.1.dim) ℂ}
      (hρ : Continuous ρ) (hρ' : Continuous ρ')
      {e e' : Matrix (Fin P.rank × Fin V'.1.dim) (Fin P.rank × Fin V'.1.dim) ℂ}
      (he : IsIdempotentElem e) (he' : IsIdempotentElem e')
      (heq : Intertwines (1 : E' →* (ℂ →ₐ[ℂ] ℂ)) ρ ρ e)
      (heq' : Intertwines (1 : E' →* (ℂ →ₐ[ℂ] ℂ)) ρ' ρ' e'), ρ = ρ' → e = e' →
      idemClass _ ρ hρ e he heq = idemClass _ ρ' hρ' e' he' heq' := by
    intros
    subst_vars
    rfl
  refine key _ _ _ _ _ _ hrep.symm (Matrix.ext fun i j => ?_)
  show Unitization.lift (compressHom ev' V'.1)
      (AlgAction.unitMap (cornerComap hW hev V.1) (P.matrix i.1 j.1)) i.2 j.2 =
    Unitization.lift (compressHom ev V.1) (P.matrix i.1 j.1) i.2 j.2
  generalize P.matrix i.1 j.1 = r
  refine congrFun (congrFun ?_ i.2) j.2
  show algebraMap ℂ (Matrix (Fin V'.1.dim) (Fin V'.1.dim) ℂ)
        (AlgAction.unitMap (cornerComap hW hev V.1) r).fst +
      compressHom ev' V'.1 (AlgAction.unitMap (cornerComap hW hev V.1) r).snd =
    algebraMap ℂ (Matrix (Fin V.1.dim) (Fin V.1.dim) ℂ) r.fst + compressHom ev V.1 r.snd
  rw [AlgAction.fst_unitMap, AlgAction.snd_unitMap]
  exact congrArg (_ + ·) (congrArg V.1.coeff (hev r.snd.1))

variable [Nontrivial 𝓗] [IsTopologicalGroup H] [CompactSpace H] [CompleteSpace A]
  [IsTopologicalGroup H'] [CompactSpace H'] [T2Space H'] [CompleteSpace A']

include hq hW hev in
/-- **The isomorphisms with the twisted classes take the change of group to the restriction of
representations.** -/
theorem k0Equiv_k0Map_k0Restrict (x : α.k0) :
    (hM'.k0Equiv (AlgAction.k0Map f hf (α.k0Restrict ψ hψ x)) :
        equivariantK0 (1 : E' →* (ℂ →ₐ[ℂ] ℂ))) =
      restrictMap (σ := (1 : E →* (ℂ →ₐ[ℂ] ℂ))) (σ' := (1 : E' →* (ℂ →ₐ[ℂ] ℂ)))
        (f := AlgHom.id ℂ ℂ) (fun _ _ => rfl) hΨ (hM.k0Equiv x) := by
  have := hM.nonempty_nonzeroInvariant
  have : ∀ V : NonzeroInvariant W, CompleteSpace (corner ev V.1) :=
    fun V => hM.completeSpace_corner V.1
  obtain ⟨V, y, rfl⟩ := hM.isLimitCone.exists_k0Map_eq x
  have hg := hM.isEquivariant_cornerComap hM' hψ hW hev hf V.1
  have h₁ : AlgAction.k0Map f hf (α.k0Restrict ψ hψ (AlgAction.k0Map
        (NonUnitalSubalgebraClass.subtype _) (hM.isLimitCone.equivariant_cone V) y)) =
      AlgAction.k0Map (NonUnitalSubalgebraClass.subtype _)
        (hM'.isLimitCone.equivariant_cone ⟨V.1.comap Ψ hW, V.2⟩)
        (AlgAction.k0Map (cornerComap hW hev V.1) hg
          ((hM.cornerAction V.1).k0Restrict ψ hψ y)) := by
    have hc : (hM.cornerAction V.1).IsEquivariant α (NonUnitalSubalgebraClass.subtype _) :=
      hM.coe_cornerAction V.1
    refine (congrArg (AlgAction.k0Map f hf)
      (AlgAction.k0Restrict_k0Map ψ hψ hc y)).trans ?_
    have hc' : (hM'.cornerAction (V.1.comap Ψ hW)).IsEquivariant α'
        (NonUnitalSubalgebraClass.subtype _) := hM'.coe_cornerAction _
    have hcomp : ∀ a, f.comp (NonUnitalSubalgebraClass.subtype (corner ev V.1)) a =
        (NonUnitalSubalgebraClass.subtype (corner ev' (V.1.comap Ψ hW))).comp
          (cornerComap hW hev V.1) a := fun _ => rfl
    refine (AlgAction.k0Map_k0Map (hc.comap ψ hψ) hf _).trans ?_
    refine Eq.trans ?_ (AlgAction.k0Map_k0Map hg hc' _).symm
    exact AlgAction.k0Map_congr _ _ hcomp _
  refine (congrArg (fun z => ((hM'.k0Equiv z : twistedClasses q' χ') :
    equivariantK0 (1 : E' →* (ℂ →ₐ[ℂ] ℂ)))) h₁).trans ?_
  refine (hM'.k0Equiv_k0Map ⟨V.1.comap Ψ hW, V.2⟩ _).trans ?_
  refine (hM.cornerHom_cornerComap hM' hψ hΨ hq hW hev hf V y).trans ?_
  exact congrArg _ (hM.k0Equiv_k0Map V y).symm

end IsCompactOperatorModel

end KTheory
