/-
Nilpotent sections of the adjoint bundle in families.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.NilpotentRow
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ComatrixRows

/-!
# Nilpotent sections of the adjoint bundle in families

A nilpotent section of the adjoint bundle of a torsor acts on an associated bundle of rank `m` by an
operator that is zero in the power `m`. So to be nilpotent is a closed condition on the parameters
of a family.

## Main results

* `HopfAlgebra.AffineTorsor.IsNilpotentRow.pow_adjointAction_eq_zero`: the power.
* `HopfAlgebra.AffineTorsor.isNilpotentRow_of_forall`: a section is nilpotent if it is at enough
  points.
-/

noncomputable section

open TensorProduct Module

universe u

/-- A locally nilpotent endomorphism of a torsion-free module over a domain is zero in the power `n`
if the module embeds into a free module of rank `n` after a flat change of base. -/
theorem Module.End.pow_eq_zero_of_injective {R A E : Type*} [CommRing R] [IsDomain R] [CommRing A]
    [Nontrivial A] [Algebra R A] [Module.Flat R A] [AddCommGroup E] [Module R E]
    [Module.IsTorsionFree R E] {n : ℕ} {g : A ⊗[R] E →ₗ[A] Fin n → A} (hg : Function.Injective g)
    {φ : Module.End R E} (hφ : ∀ x, ∃ N : ℕ, (φ ^ N) x = 0) : φ ^ n = 0 := by
  classical
  by_contra h
  obtain ⟨x, hx⟩ : ∃ x, (φ ^ n) x ≠ 0 := by
    by_contra! h'
    exact h (LinearMap.ext h')
  have hN := Nat.find_spec (hφ x)
  set N := Nat.find (hφ x) with hN'
  have hn : n < N := by
    by_contra! h'
    refine hx ?_
    rw [← Nat.sub_add_cancel h', pow_add, Module.End.mul_apply, hN, map_zero]
  let y := (φ ^ (N - 1 - n)) x
  have hy : (φ ^ n) y ≠ 0 := by
    have h1 := Nat.find_min (hφ x) (m := N - 1) (by omega)
    rwa [← Module.End.mul_apply, ← pow_add, show n + (N - 1 - n) = N - 1 by omega]
  have hy' (i : ℕ) (hi : n < i) : (φ ^ i) y = 0 := by
    rw [← Module.End.mul_apply, ← pow_add, show i + (N - 1 - n) = (i - n - 1) + N by omega, pow_add,
      Module.End.mul_apply, hN, map_zero]
  have hli : LinearIndependent R fun i : Fin (n + 1) ↦ (φ ^ (i : ℕ)) y := by
    refine Fintype.linearIndependent_iff.2 fun r hr ↦ ?_
    by_contra! h'
    obtain ⟨i, hi, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin (n + 1)))
      {i | r i ≠ 0} h'
    have h1 := congrArg (φ ^ (n - i)) hr
    rw [map_zero, map_sum, Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)] at h1
    · rw [map_smul, ← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)] at h1
      exact hy ((smul_eq_zero.1 h1).resolve_left hi)
    · rcases lt_or_gt_of_ne hj with hj | hj
      · rw [not_not.1 fun h2 ↦ hmin j h2 hj, zero_smul, map_zero]
      · rw [map_smul, ← Module.End.mul_apply, ← pow_add, hy' _ (by omega), smul_zero]
  let f : (Fin (n + 1) → R) →ₗ[R] E := Fintype.linearCombination R fun i : Fin (n + 1) ↦
    (φ ^ (i : ℕ)) y
  have hf : Function.Injective f := hli.fintypeLinearCombination_injective
  have h1 := Module.Flat.lTensor_preserves_injective_linearMap (M := A) f hf
  have h2 : Function.Injective (g ∘ₗ f.baseChange A ∘ₗ
      (TensorProduct.piScalarRight R A A (Fin (n + 1))).symm.toLinearMap) :=
    hg.comp (h1.comp (LinearEquiv.injective _))
  have := le_of_fin_injective A _ h2
  omega

/-- A projective module over an algebra that is free as a module is projective over the ground
ring. -/
theorem Module.Projective.trans_of_free {R : Type*} (S M : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [Module.Free R S]
    [h : Module.Projective S M] : Module.Projective R M := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 h
  exact .of_split (s.restrictScalars R) ((Finsupp.linearCombination S id).restrictScalars R)
    (LinearMap.ext fun x ↦ LinearMap.congr_fun hs x)

namespace HopfAlgebra.AffineTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing B] [Algebra k B] {n : ℕ} {b : Basis (Fin n) k (PointDerivation k H)}

section Action

variable {P : AffineTorsor k H B} {v : P.rows (adjointCoeff b)} {m : ℕ} {c : Fin m → Fin m → H}
  {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ FDComod.coeff (adjointComodule k H) b i j}

variable (v hb) in
/-- The powers of the action of the adjoint bundle are those of the derivation. -/
private theorem pow_adjointAction_apply (hc : FDComod.IsComatrix (k := k) c) (N : ℕ) (w : P.rows c)
    (j : Fin m) : (((P.adjointAction b hc v) ^ N) w : Fin m → P.A) j =
      (P.rowDerivation hb v)^[N] ((w : Fin m → P.A) j) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply', ← ih,
      P.rowDerivation_apply_row hb hc]

/-- **A nilpotent section acts on a bundle of rank `m`** by an operator that is zero in the power
`m`. -/
theorem IsNilpotentRow.pow_adjointAction_eq_zero [IsDomain B] (h : P.IsNilpotentRow hb v)
    (hc : FDComod.IsComatrix (k := k) c) : P.adjointAction b hc v ^ m = 0 := by
  have := P.isTorsor.faithfullyFlat
  have : Nontrivial P.A := (TensorProduct.rid B P.A).injective.nontrivial
  have : Module.Projective B (P.rows c) := P.isTorsor.projective_equivariantRows hc
  let g : P.A ⊗[B] P.rows c →ₗ[P.A] Fin m → P.A := P.isTorsor.rowsMap c
  have hg : Function.Injective g := (P.isTorsor.bijective_rowsMap hc).1
  refine Module.End.pow_eq_zero_of_injective hg fun w ↦ ?_
  choose N hN using fun j ↦ h ((w : Fin m → P.A) j)
  obtain ⟨N', hN'⟩ := Finite.exists_le N
  refine ⟨N', Subtype.ext (funext fun j ↦ ?_)⟩
  rw [pow_adjointAction_apply v hb hc, ← Nat.sub_add_cancel (hN' j), Function.iterate_add_apply,
    hN j, iterate_map_zero]
  rfl

/-- It is enough to look at the action on associated bundles. -/
private theorem isNilpotentRow_of_forall_adjointAction
    (h : ∀ {m : ℕ} {c : Fin m → Fin m → H} (hc : FDComod.IsComatrix (k := k) c),
      P.adjointAction b hc v ^ m = 0) : P.IsNilpotentRow hb v := fun a ↦ by
  obtain ⟨m, c, w, hc, hw, -, ha⟩ := P.coaction.exists_equivariant_row (S := ⊤)
    (fun x _ ↦ LinearMap.rTensor_surjective H (fun x ↦ ⟨⟨x, Submodule.mem_top⟩, rfl⟩) _) (x := a)
    Submodule.mem_top
  let D : Module.End k P.A := (P.rowDerivation hb v).toLinearMap
  refine ⟨m, (Module.End.pow_apply D m a).symm.trans ?_⟩
  refine (Submodule.span_le (p := LinearMap.ker (D ^ m))).2 ?_ ha
  rintro _ ⟨j, rfl⟩
  let w' : P.rows c := ⟨w, (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 hw⟩
  have h1 := congrFun (congrArg Subtype.val (LinearMap.congr_fun (h hc) w')) j
  rw [pow_adjointAction_apply v hb hc] at h1
  exact (Module.End.pow_apply D m _).trans h1

end Action

/-- **To be nilpotent is a closed condition**: a section of the adjoint bundle of a family is
nilpotent if its values are, at enough points of the family. -/
theorem isNilpotentRow_of_forall {d : Fin n → Fin n → H}
    {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j} {R A : Type u} [CommRing R] [Algebra k R]
    [CommRing A] [Algebra k A] {P : AffineTorsor k H (R ⊗[k] A)}
    {v : P.rows fun i l ↦ antipode k (d l i)}
    (h : ∀ r : R, (∀ {L : Type u} [Field L] [Algebra k L] {x : R →ₐ[k] L}
      {Q : AffineTorsor k H (L ⊗[k] A)}
      (f : Hom (Algebra.TensorProduct.map x (AlgHom.id k A)) P Q), IsDomain (L ⊗[k] A) →
        Q.IsNilpotentRow hb (f.mapRows v) → x r = 0) → r = 0) : P.IsNilpotentRow hb v := by
  obtain rfl := SatakeTheory.CoarseFunctor.Lambda.coeff_adjointComodule_eq b hb
  refine isNilpotentRow_of_forall_adjointAction fun {m c} hc ↦ LinearMap.ext fun w ↦ ?_
  have : IsScalarTower R (R ⊗[k] A) (P.rows c) := P.isScalarTower_rows
  have : Module.Projective (R ⊗[k] A) (P.rows c) := P.isTorsor.projective_equivariantRows hc
  have : Module.Projective R (P.rows c) := Module.Projective.trans_of_free (R ⊗[k] A) _
  refine (Module.forall_dual_apply_eq_zero_iff R _).1 fun F ↦ h _ ?_
  intro L _ _ x Q f hL hv
  let : Algebra R L := x.toRingHom.toAlgebra
  have : IsScalarTower k R L := .of_algHom x
  obtain ⟨e, he⟩ := AffineTorsor.Hom.exists_rowsEquiv (R := R) (R' := L) f hc
  set y := (P.adjointAction b hc v ^ m) w
  have hy : f.mapRows y = 0 := by
    have h1 (N : ℕ) : f.mapRows ((P.adjointAction b hc v ^ N) w) =
        (Q.adjointAction b hc (f.mapRows v) ^ N) (f.mapRows w) := by
      induction N with
      | zero => rfl
      | succ N ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
        exact f.mapRows_adjointAction b hc _ _
    exact (h1 m).trans (LinearMap.congr_fun (hv.pow_adjointAction_eq_zero hc) (f.mapRows w))
  have h1 : (1 : L) ⊗ₜ[R] y = 0 := e.injective ((he 1 y).trans
    ((congrArg ((1 : L) ⊗ₜ[k] (1 : A) • ·) hy).trans ((smul_zero _).trans (map_zero e).symm)))
  have h2 : algebraMap R L (F y) = 0 := by
    simpa [Algebra.smul_def] using congrArg (fun z ↦ TensorProduct.rid R L (F.lTensor L z)) h1
  exact h2

end HopfAlgebra.AffineTorsor
