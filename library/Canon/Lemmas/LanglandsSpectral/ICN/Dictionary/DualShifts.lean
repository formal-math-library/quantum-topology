import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.PolarLegs

/-!
# Vertical automorphisms of a trivial deformation over the dual numbers

Let `s : E ≃ A[ε]` with `g : A → E` the inclusion, and let a torsor over `R ⊗ E` receive a map
`G` from one over `R ⊗ A` along `g`.  Its automorphisms over the identity that reduce to the
identity are the shifts by adjoint rows `v`: `G a ↦ G a + ε G (δ_v a)`.  They add up as rows do and
are natural, a scaling of `ε` scaling the row.

## Main definitions

* `LanglandsSpectral.DualShift.IsShift`: the shift by a row.

## Main results

* `LanglandsSpectral.DualShift.exists_isShift`, `exists_isShift_of_retract`: shifts and rows.
* `LanglandsSpectral.DualShift.IsShift.natural`: naturality.
-/

noncomputable section

universe u

open TrivSqZeroExt HopfAlgebra
open HopfAlgebra.AffineTorsor (Hom)
open scoped TensorProduct

namespace LanglandsSpectral.DualShift

attribute [local instance] AffineTorsor.rowsModule

variable {k : Type u} [Field k] {R A E : Type u} [CommRing R] [Algebra k R] [CommRing A]
  [Algebra k A] [CommRing E] [Algebra k E] {s : E ≃ₐ[k] DualNumber A} {g : A →ₐ[k] E}
  (hg : ∀ a, s (g a) = inl a)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {T : AffineTorsor k H (R ⊗[k] A)} {Tz : AffineTorsor k H (R ⊗[k] E)}
  {n : ℕ} {d : Fin n → Fin n → H} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
  (G : Hom (Algebra.TensorProduct.map (AlgHom.id k R) g) T Tz)

variable (s) in
/-- The shift of the trivial deformation by a row. -/
def IsShift (v : T.rows (fun i l ↦ antipode k (d l i)))
    (γ : Hom (AlgHom.id k (R ⊗[k] E)) Tz Tz) : Prop :=
  ∀ a, γ.toAlgHom (G.toAlgHom a) =
    G.toAlgHom a + algebraMap _ Tz.A (dualEps R s) * G.toAlgHom (T.rowDerivation hb v a)

omit [Algebra.FiniteType k H] in
/-- An automorphism over the identity fixes the base. -/
theorem apply_algebraMap (γ : Hom (AlgHom.id k (R ⊗[k] E)) Tz Tz) (x : R ⊗[k] E) :
    γ.toAlgHom (algebraMap _ Tz.A x) = algebraMap _ Tz.A x :=
  γ.map_algebraMap x

omit [Algebra.FiniteType k H] in
/-- Automorphisms are determined along the inclusion. -/
theorem hom_ext {γ γ' : Hom (AlgHom.id k (R ⊗[k] E)) Tz Tz}
    (h : ∀ a, γ.toAlgHom (G.toAlgHom a) = γ'.toAlgHom (G.toAlgHom a)) : γ = γ' :=
  Hom.ext (G.algHom_ext h fun x ↦ (apply_algebraMap γ x).trans (apply_algebraMap γ' x).symm)

variable {hb G}

/-- A row has only one shift. -/
theorem IsShift.unique {v : T.rows (fun i l ↦ antipode k (d l i))}
    {γ γ' : Hom (AlgHom.id k (R ⊗[k] E)) Tz Tz} (h : IsShift s hb G v γ)
    (h' : IsShift s hb G v γ') : γ = γ' :=
  hom_ext G fun a ↦ (h a).trans (h' a).symm

/-- Shifts add up. -/
theorem IsShift.comp {v w : T.rows (fun i l ↦ antipode k (d l i))}
    {γ γ' : Hom (AlgHom.id k (R ⊗[k] E)) Tz Tz} (h : IsShift s hb G v γ)
    (h' : IsShift s hb G w γ') : IsShift s hb G (v + w) (γ.comp γ' fun _ ↦ rfl) := by
  intro a
  show γ.toAlgHom (γ'.toAlgHom (G.toAlgHom a)) = _
  have hsq : algebraMap _ Tz.A (dualEps R s) * algebraMap _ Tz.A (dualEps R s) = 0 := by
    rw [← map_mul, dualEps_mul_self, map_zero]
  rw [h' a, map_add, map_mul, apply_algebraMap, h a, h, map_add (T.rowDerivation hb),
    Derivation.add_apply, map_add]
  linear_combination (G.toAlgHom (T.rowDerivation hb v (T.rowDerivation hb w a))) * hsq

variable (hb G)

omit [Algebra.FiniteType k H] in
include hg in
/-- The derivations of two shifts agree when the shifts do. -/
theorem eq_of_eps_mul_eq {x y : T.A}
    (h : algebraMap _ Tz.A (dualEps R s) * G.toAlgHom x =
      algebraMap _ Tz.A (dualEps R s) * G.toAlgHom y) : x = y := by
  obtain ⟨q, hq, -⟩ := exists_toDualTarget hg G
  have := congrArg (T.dualPart ∘ q.toAlgHom) h
  simpa only [Function.comp_apply, map_mul q.toAlgHom, q.map_algebraMap, dualSplit_dualEps, hq,
    T.dualPart_eps_mul] using this

include hg in
/-- **Every row has a shift.** -/
theorem exists_isShift (v : T.rows (fun i l ↦ antipode k (d l i))) :
    ∃ γ, IsShift s hb G v γ := by
  obtain ⟨f, hf⟩ := AffineTorsor.exists_dualHom_of_derivation (T := T) (d := fun _ ↦ 0)
    (v := inlAlgHom k (R ⊗[k] A) (R ⊗[k] A)) (fun x ↦ by simp)
    (T.rowDerivation hb v) (AffineTorsor.isEquivariant_formDerivation (T := T)
      (T.isTorsor.adjointFormsEquivEquivariantRows b hb v))
    fun x ↦ (AffineTorsor.formDerivation_algebraMap _ x).trans (map_zero _).symm
  obtain ⟨p, hp, -⟩ := T.dualHom.existsUnique_extend (χ := dualJoin R s g)
    (χ' := Algebra.TensorProduct.map (AlgHom.id k R) g) (fun x ↦ (dualJoin_inl hg x).symm) G
  have hε : dualJoin R s g (inr 1) = dualEps R s := by
    simp [dualJoin, DualNumber.lift_apply_apply, -DualNumber.inr_eq_smul_eps]
  obtain ⟨γ, hγ, -⟩ := G.existsUnique_extend (χ := AlgHom.id k (R ⊗[k] E))
    (χ' := Algebra.TensorProduct.map (AlgHom.id k R) g) (fun _ ↦ rfl)
    (p.comp f fun x ↦ (dualJoin_inl hg x).symm)
  refine ⟨γ, fun a ↦ ?_⟩
  refine (DFunLike.congr_fun hγ a).trans ((congrArg p.toAlgHom (hf a)).trans ?_)
  rw [map_add, map_mul, p.map_algebraMap, hε]
  exact congrArg₂ (fun x y ↦ x + algebraMap _ Tz.A (dualEps R s) * y) (DFunLike.congr_fun hp a)
    (DFunLike.congr_fun hp _)

include hg in
/-- **An automorphism that reduces to the identity is the shift by a row.** -/
theorem exists_isShift_of_retract {ρ : R ⊗[k] E →ₐ[k] R ⊗[k] A}
    (hρ : ∀ x, ρ (Algebra.TensorProduct.map (AlgHom.id k R) g x) = x)
    (hρε : ρ (dualEps R s) = 0) (Q : Hom ρ Tz T) (hQ : ∀ a, Q.toAlgHom (G.toAlgHom a) = a)
    (γ : Hom (AlgHom.id k (R ⊗[k] E)) Tz Tz)
    (hγ : ∀ z, Q.toAlgHom (γ.toAlgHom z) = Q.toAlgHom z) :
    ∃ v, IsShift s hb G v γ := by
  obtain ⟨q, hq, hinj⟩ := exists_toDualTarget hg G
  have hret : ∀ z, T.dualRetract.toAlgHom (q.toAlgHom z) = Q.toAlgHom z := by
    refine DFunLike.congr_fun (G.algHom_ext (h := T.dualRetract.toAlgHom.comp q.toAlgHom)
      (h' := Q.toAlgHom) (fun a ↦ ?_) fun y ↦ ?_)
    · rw [AlgHom.comp_apply, hq, T.dualRetract_dualHom, hQ]
    · rw [AlgHom.comp_apply, q.map_algebraMap, T.dualRetract.map_algebraMap, Q.map_algebraMap]
      refine congrArg _ ?_
      conv_rhs => rw [← dualJoin_dualSplit hg y]
      have e : ∀ w, dualJoin R s g w = Algebra.TensorProduct.map (AlgHom.id k R) g w.fst +
          Algebra.TensorProduct.map (AlgHom.id k R) g w.snd * dualEps R s := fun w ↦
        DualNumber.lift_apply_apply _ w
      rw [e, map_add, map_mul, hρ, hρ, hρε, mul_zero, add_zero]
      rfl
  let f : Hom (inlAlgHom k (R ⊗[k] A) (R ⊗[k] A)) T T.dualTarget :=
    q.comp (γ.comp G fun _ ↦ rfl) fun x ↦ (dualSplit_map hg x).symm
  have hf : ∀ a, T.dualRetract.toAlgHom (f.toAlgHom a) = a := fun a ↦
    (hret _).trans ((hγ _).trans (hQ a))
  obtain ⟨δ, hδ, hd, hδf⟩ := AffineTorsor.exists_derivation_of_dualHom (d := fun _ ↦ 0)
    (fun x ↦ by simp) f hf
  obtain ⟨v, hv, -⟩ := (PolarLeg.isConnectionOver_zero T).existsUnique_row hb
    (δ' := δ) ⟨hδ, fun x ↦ by simpa using hd x⟩
  refine ⟨v, fun a ↦ hinj ?_⟩
  rw [map_add, map_mul, q.map_algebraMap, dualSplit_dualEps, hq, hq]
  refine (T.dual_decomp (f.toAlgHom a)).trans ?_
  rw [hf, ← hδf, hv]
  simp

include hg in
/-- A row is determined by its shift. -/
theorem IsShift.eq_row {v w : T.rows (fun i l ↦ antipode k (d l i))}
    {γ : Hom (AlgHom.id k (R ⊗[k] E)) Tz Tz} (h : IsShift s hb G v γ) (h' : IsShift s hb G w γ) :
    v = w := by
  have e : T.rowDerivation hb v = T.rowDerivation hb w := Derivation.ext fun a ↦
    eq_of_eps_mul_eq hg G (add_left_cancel ((h a).symm.trans (h' a)))
  exact PolarLeg.rowDerivation_injective e

variable {hb G} {R' A' E' : Type u} [CommRing R'] [Algebra k R'] [CommRing A'] [Algebra k A']
  [CommRing E'] [Algebra k E'] {s' : E' ≃ₐ[k] DualNumber A'} {g' : A' →ₐ[k] E'}
  {T' : AffineTorsor k H (R' ⊗[k] A')} {Tz' : AffineTorsor k H (R' ⊗[k] E')}
  {G' : Hom (Algebra.TensorProduct.map (AlgHom.id k R') g') T' Tz'}

/-- **Shifts are natural**: a map that scales the infinitesimal by `c` scales the row by `c`. -/
theorem IsShift.natural {ψ : R ⊗[k] A →ₐ[k] R' ⊗[k] A'} (i : Hom ψ T T')
    {χ : R ⊗[k] E →ₐ[k] R' ⊗[k] E'} (σ : Hom χ Tz Tz') (c : R' ⊗[k] A')
    (hχ : χ (dualEps R s) = Algebra.TensorProduct.map (AlgHom.id k R') g' c * dualEps R' s')
    (hσ : ∀ a, σ.toAlgHom (G.toAlgHom a) = G'.toAlgHom (i.toAlgHom a))
    {v : T.rows (fun i l ↦ antipode k (d l i))} {γ : Hom (AlgHom.id k (R ⊗[k] E)) Tz Tz}
    (hv : IsShift s hb G v γ) {γ' : Hom (AlgHom.id k (R' ⊗[k] E')) Tz' Tz'}
    (hv' : IsShift s' hb G' (c • i.mapRows v) γ') :
    σ.toAlgHom.comp γ.toAlgHom = γ'.toAlgHom.comp σ.toAlgHom := by
  refine G.algHom_ext (fun a ↦ ?_) fun x ↦ ?_
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, hσ, hv' _, hv, map_add, map_mul,
      σ.map_algebraMap, hχ, hσ, hσ, i.apply_rowDerivation hb, AffineTorsor.rowDerivation_smul,
      map_mul G'.toAlgHom, G'.map_algebraMap, map_mul (algebraMap (R' ⊗[k] E') Tz'.A)]
    ring
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, apply_algebraMap, σ.map_algebraMap,
      apply_algebraMap]

end LanglandsSpectral.DualShift

end
