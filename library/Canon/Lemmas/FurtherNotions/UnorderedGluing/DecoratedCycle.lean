/-
Cycles of decorated tetrahedra with the same local class have the same value.
-/
import Canon.Lemmas.ExtendedBloch.DecoratedCycle
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.ValueLocal

/-!
# Cycles of decorated tetrahedra

Decorated tetrahedra of the completed space whose sides cancel in pairs up to the group give a
cycle in the compactification. If two such cycles have one class at a point of the manifold, then
the signed sums of the values of their tetrahedra agree, for every function that satisfies the
lifted five-term relation.

## Main definitions and results

* `FurtherNotions.UnorderedGluing.IsDecoratedCycle`
* `FurtherNotions.UnorderedGluing.IsDecoratedCycle.sum_eq`
-/

noncomputable section

open Set Topology TopManifold AlgebraicTopology FiniteTypeFoundations.LocalDegree CuspChains
  SingularSubdivision Finsupp Hyperbolic Hyperbolic.CompleteStructure DecoratedSimplex
open scoped MatrixGroups

namespace FurtherNotions.UnorderedGluing

/-- The singular tetrahedra `σ` with decorations `D` and signs `ε` are cells whose sides cancel in
pairs up to the group. -/
structure IsDecoratedCycle {G H P : Type*} [Group G] [TopologicalSpace H] [MulAction G H]
    [MulAction G P] [ContinuousConstSMul G H] (B : BallSystem G H P) (ρ : ProjectiveLift G)
    (v : P → SignedVec) {ι : Type} (σ : ι → C(Splx 3, B.Hat)) (D : ι → DecoratedSimplex.Simplex 4)
    (ε : ι → ℤ) : Prop where
  /-- They are cells. -/
  cell : ∀ j, B.IsCell v (σ j) (D j)
  /-- The sides are paired. -/
  pair : ∃ pair : ι × Fin 4 → ι × Fin 4, Function.Involutive pair ∧
    (∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ))) ∧
    ∀ f, ∃ g : G, g • (σ f.1).comp (SingularSubdivision.face 2 f.2) =
        (σ (pair f).1).comp (SingularSubdivision.face 2 (pair f).2) ∧
      ρ.toFun g • (D f.1).face f.2 = (D (pair f).1).face (pair f).2

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ} {hΓ : S.IsOriented} {h : S.IsCuspCoordinates m l g a b}
  {v : S.Cusp → SignedVec} {ι ι' : Type} [Fintype ι] [Fintype ι']
  {σ : letI := cuspAction hΓ; ι → C(Splx 3, (h.ballSystem hΓ).Hat)}
  {σ' : letI := cuspAction hΓ; ι' → C(Splx 3, (h.ballSystem hΓ).Hat)}
  {D : ι → DecoratedSimplex.Simplex 4} {D' : ι' → DecoratedSimplex.Simplex 4} {ε : ι → ℤ}
  {ε' : ι' → ℤ}

/-- The chain in the compactification is a cycle. -/
theorem IsDecoratedCycle.sbdry_eq_zero
    (hc : letI := cuspAction hΓ; IsDecoratedCycle (h.ballSystem hΓ) (lift hΓ) v σ D ε) :
    letI := cuspAction hΓ
    sbdry (CuspCompactification S.Γ) 2
      (push (h.hatProj hΓ) 3 (∑ j, single (σ j) (ε j))) = 0 := by
  let _ := cuspAction hΓ
  obtain ⟨pair, hpair, hsign, hglue⟩ := hc.pair
  have e : ∀ j, sbdry (CuspCompactification S.Γ) 2 (single ((h.hatProj hΓ).comp (σ j)) (ε j)) =
      ∑ i : Fin 4, single ((h.hatProj hΓ).comp ((σ j).comp (SingularSubdivision.face 2 i)))
        (ε j * (-1) ^ (i : ℕ)) := fun j => by
    rw [← smul_single_one, map_smul, sbdry_single, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, smul_single_one]
    rfl
  simp only [map_sum, push_single, e]
  rw [← Fintype.sum_prod_type' (f := fun j (i : Fin 4) =>
    single ((h.hatProj hΓ).comp ((σ j).comp (SingularSubdivision.face 2 i)))
      (ε j * (-1) ^ (i : ℕ)))]
  refine Finset.sum_involution (fun f _ => pair f) (fun f _ => ?_) (fun f _ hne he => hne ?_)
    (fun _ _ => Finset.mem_univ _) fun f _ => hpair f
  · obtain ⟨γ, hγ, -⟩ := hglue f
    rw [hsign f, ← hγ, show (h.hatProj hΓ).comp
        (γ • (σ f.1).comp (SingularSubdivision.face 2 f.2)) =
      (h.hatProj hΓ).comp ((σ f.1).comp (SingularSubdivision.face 2 f.2)) from
        ContinuousMap.ext fun x => h.hatProj_smul hΓ γ _, ← single_add, add_neg_cancel, single_zero]
  · have := hsign f
    rw [he] at this
    rw [show ε f.1 * (-1) ^ (f.2 : ℕ) = 0 by omega, single_zero]

/-- **Cycles of decorated tetrahedra with one class at a point of the manifold have one value.** -/
theorem IsDecoratedCycle.sum_eq
    (hv : letI := cuspAction hΓ; ∀ (γ : S.Γ) p, v (γ • p) = (lift hΓ).toFun γ • v p)
    (hc : letI := cuspAction hΓ; IsDecoratedCycle (h.ballSystem hΓ) (lift hΓ) v σ D ε)
    (hc' : letI := cuspAction hΓ; IsDecoratedCycle (h.ballSystem hΓ) (lift hΓ) v σ' D' ε')
    {A : Type*} [AddCommGroup A] (Φ : ℂ → ℤ → ℤ → A)
    (hΦ : ∀ x p q, IsFiveTerm x p q → ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Φ (x i) (p i) (q i) = 0) :
    letI := cuspAction hΓ
    ∀ {p : UpperHalfSpace}, S.proj p ∉ (h.ballSystem hΓ).ends (IsCuspCoordinates.projMap S) →
    relativeClass ({CuspCompactification.mk (CuspidalHalfSpace.ofPoint p)}ᶜ : Set _)
        (push (h.hatProj hΓ) 3 (∑ j, single (σ j) (ε j))) =
      relativeClass ({CuspCompactification.mk (CuspidalHalfSpace.ofPoint p)}ᶜ : Set _)
        (push (h.hatProj hΓ) 3 (∑ j, single (σ' j) (ε' j))) →
    ∑ j, ε j • Φ (D j).shape (D j).flatP (D j).flatQ =
      ∑ j, ε' j • Φ (D' j).shape (D' j).flatP (D' j).flatQ := by
  let _ := cuspAction hΓ
  intro p hp hcl
  obtain ⟨W, hWe, hWb, hW⟩ := (h.ballSystem hΓ).exists_cycle_value (IsCuspCoordinates.projMap S)
    (fun γ x hx => Subtype.ext (S.free γ.1 γ.2 x hx)) S.proj_isCoveringMap S.proj_surj
    (fun x y => S.proj_eq_iff_exists_mem.trans
      ⟨fun ⟨γ, hγ, e⟩ => ⟨⟨γ, hγ⟩, e⟩, fun ⟨γ, e⟩ => ⟨γ.1, γ.2, e⟩⟩) (lift hΓ) v hv Φ hΦ
  obtain ⟨pair, hpair, hsign, hglue⟩ := hc.pair
  obtain ⟨pair', hpair', hsign', hglue'⟩ := hc'.pair
  obtain ⟨hval, hcyc⟩ := hW ι σ D ε pair hc.cell hpair hsign hglue
  obtain ⟨hval', hcyc'⟩ := hW ι' σ' D' ε' pair' hc'.cell hpair' hsign' hglue'
  rw [hval, hval']
  exact h.value_eq_of_relativeClass_eq hΓ W hWe hWb _ _ hcyc hcyc' hp
    (fun τ hτ => by rw [hc.sbdry_eq_zero] at hτ; simp at hτ)
    (fun τ hτ => by rw [hc'.sbdry_eq_zero] at hτ; simp at hτ) hcl

end FurtherNotions.UnorderedGluing
