import Canon.Lemmas.FurtherTheory.StolzTeichner.CorePairing
import Canon.Lemmas.FurtherTheory.StolzTeichner.PfaffianLine

/-!
# The vacua of closed surfaces that are cut

A closed surface over the point is glued from two bordisms without closed components.  Gluing sends
their vacua to a generator of its line if it has no harmonic spinors, and to zero if it has an odd
number of them.  If it has one, then spinors that are inserted along the cut are paired with it.

## Main results

* `FurtherTheory.Fermion.isDeterminant_iff`: the pairing of one inserted spinor.
* `FurtherTheory.Fermion.isFreeOn_glue`: surfaces without harmonic spinors.
* `FurtherTheory.Fermion.glue_eq_zero`: surfaces with an odd number of harmonic spinors.
-/

open TopologicalSpace Set Module
open scoped Manifold

noncomputable section

universe u

namespace FurtherTheory

open CSManifold ModuleSheaf Bordism.Over

/-- Pullbacks along germs are linear. -/
theorem CSManifold.Germ.IsPullback.smul {M N : CSManifold.{u}} {A : Set M.space} {B : Set N.space}
    {U : Opens N.space} {V : Opens M.space} {φ : Germ A B} {b : N.functions U} {a : M.functions V}
    (h : φ.IsPullback b a) (c : ℂ) : φ.IsPullback (c • b) (c • a) := by
  obtain ⟨κ, e, W, h₁, hV, hU, hA, h₂⟩ := h
  exact ⟨κ, e, W, h₁, hV, hU, hA,
    (map_smul _ _ _).trans ((congrArg (c • ·) h₂).trans (map_smul _ _ _).symm)⟩

variable {S : CSManifold.{0}} (hS : S.IsPoint) {A₀ A₁ A₂ : Collar.OverPoint S}
  {B₁ : Bordism.Over A₀ A₁} {B₂ : Bordism.Over A₁ A₂} {B : Bordism.Over A₀ A₂} (g : Gluing B₁ B₂ B)

include hS in
/-- If a glued surface has one harmonic spinor up to factors, then the determinant of its pairing
with one spinor along the cut is their integral. -/
theorem Fermion.isDeterminant_iff (e : Basis (Fin 1) ℂ B.closedSpinors)
    {a b : A₁.1.core.oddFunctions ⊤} {w : ℂ}
    (ha : (g.first.comp (B₁.outgoing.comp A₁.1.inclGerm)).IsPullback (e 0).1 a.1)
    (hw : A₁.1.IsPairing b a w) {d : B.closedSpinors [⋀^Fin 1]→ₗ[ℂ] ℂ} :
    Fermion.IsDeterminant g ![b] d ↔ d = w • e.det := by
  constructor
  · intro h
    have h₁ := h e ![a] (.of fun _ _ => w) (fun i => Subsingleton.elim 0 i ▸ ha)
      fun i j => Subsingleton.elim 0 i ▸ Subsingleton.elim 0 j ▸ hw
    rw [Matrix.det_fin_one] at h₁
    exact (d.eq_smul_basis_det e).trans (congrArg (· • e.det) h₁)
  · rintro rfl v a' M h hM
    obtain ⟨P, -, -, hP⟩ := A₁.1.exists_pairingForm hS
    have h₃ : v 0 = e.repr (v 0) 0 • e 0 := by
      simpa using (e.sum_repr (v 0)).symm
    have h₄ : a' 0 = e.repr (v 0) 0 • a := Subtype.ext <| by
      have h₅ := h 0
      rw [h₃] at h₅
      exact h₅.unique (ha.smul _)
    have h₅ : P b (a' 0) = M 0 0 := (hP _ _ _).1 (hM 0 0)
    rw [h₄, map_smul, (hP _ _ _).1 hw] at h₅
    rw [M.det_fin_one, ← h₅, AlternatingMap.smul_apply, e.det_apply, Matrix.det_fin_one,
      e.toMatrix_apply, smul_eq_mul, smul_eq_mul, mul_comm]

namespace Fermion

variable {T : Twist.{0} 𝓘(ℝ, Unit) Unit} (F : Fermion T) (h₁ : finrank ℂ B₁.closedSpinors = 0)
  (h₂ : finrank ℂ B₂.closedSpinors = 0)

variable [IsEmpty A₀.1.core.space] [IsEmpty A₂.1.core.space]

/-- Gluing sends vacua to a generator if the closed surface has no harmonic spinors. -/
theorem isFreeOn_glue (h : B.closedSpinors = ⊥) : (T.obj B).IsFreeOn ((T.glue g).app ⊤
    (F.vacuum hS B₂ 0 h₂ (.constOfIsEmpty ℂ _ _ 1))
    (F.vacuum hS B₁ 0 h₁ (.constOfIsEmpty ℂ _ _ 1))) := by
  have : Subsingleton B.closedSpinors := h ▸ inferInstance
  have hk : finrank ℂ B.closedSpinors = 0 := h ▸ finrank_bot ℂ _
  have h := F.isFreeOn_vacuum hS B (Basis.empty (ι := Fin 0) _) hk
  rw [Basis.det_isEmpty] at h
  exact (F.glue_vacuum hS g (.reflRight _) rfl 0 h₁ h₂ hk ![] (.constOfIsEmpty ℂ _ _ 1)
    fun _ _ _ _ _ => Matrix.det_isEmpty.symm) ▸ h

/-- Gluing sends vacua to zero if the closed surface has an odd number of harmonic spinors. -/
theorem glue_eq_zero {k : ℕ} (hk : finrank ℂ B.closedSpinors = k) (hk' : Odd k) :
    (T.glue g).app ⊤ (F.vacuum hS B₂ 0 h₂ (.constOfIsEmpty ℂ _ _ 1))
      (F.vacuum hS B₁ 0 h₁ (.constOfIsEmpty ℂ _ _ 1)) = 0 := by
  obtain ⟨d, hd⟩ := (F.bijective_vacuum hS B ‹_› ‹_› k hk).2 ((T.glue g).app ⊤
    (F.vacuum hS B₂ 0 h₂ (.constOfIsEmpty ℂ _ _ 1))
    (F.vacuum hS B₁ 0 h₁ (.constOfIsEmpty ℂ _ _ 1)))
  have e : ∀ {C₀ C₁ : Collar.OverPoint S} {C : Bordism.Over C₀ C₁} {k} (hk) (d),
      (T.obj C).HasDegree (F.vacuum hS C k hk d) k := fun hk d =>
    ((F.isFockModule_vacuum hS hk).2.2.2.2.1 d).1
  have h₃ := e hk d
  have h₄ := ((T.glue g).app_parity ⊤ (F.vacuum hS B₂ 0 h₂ (.constOfIsEmpty ℂ _ _ 1))
    (F.vacuum hS B₁ 0 h₁ (.constOfIsEmpty ℂ _ _ 1))).trans (congrArg₂ (fun x y =>
      (T.glue g).app ⊤ x y) ((e h₂ _).trans (one_smul _ _)) ((e h₁ _).trans (one_smul _ _)))
  rw [HasDegree, hd, h₄, hk'.neg_one_pow] at h₃
  have := IsAddTorsionFree.of_isTorsionFree ℂ ((T.obj B).sections ⊤)
  exact self_eq_neg.1 (h₃.trans (neg_one_smul ℤ _))

end Fermion

end FurtherTheory

end
