/-
Renumberings of the marked points act on vector bundles over the moduli spaces of stable curves.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.VectorLimit
import Canon.Lemmas.GromovWitten.Hodge.Relabel

/-!
# Renumberings of curve bundles

A permutation of the labels of the marked points acts on the total space of a curve bundle when it
identifies the fibres of a curve and of the curve with other labels, compatibly with isomorphisms
and limits.  Then it acts also on the dual bundle and on direct sums.

## Main definitions

* `GromovWitten.CurveBundle.Renumbering`: the identifications of the fibres.
* `GromovWitten.CurveBundle.Renumbering.total`: the map of the total space.
* `GromovWitten.CurveBundle.Renumbering.dual`, `GromovWitten.CurveBundle.Renumbering.pi`.
-/

open Filter Set Topology RiemannSurface StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.CurveBundle

variable {g n : ℕ} {ι : Type} {w : ι → ℕ}

/-- A **renumbering of a curve bundle** over a permutation `σ` of the labels of the marked points:
it identifies the fibre of each curve with that of the curve with other labels. -/
structure Renumbering (V : CurveBundle g n w) (σ : Equiv.Perm (Fin n)) where
  /-- The isomorphism of the fibres. -/
  equiv (C : StableNodalCurve g n) : V.fibre C ≃ₗ[ℂ] V.fibre (relabelMarks σ C)
  map_equiv {C D : StableNodalCurve g n} (e : Biholomorph C.carrier D.carrier)
    (he : IsNodalIso C D e) (x : V.fibre C) :
    V.map (C := relabelMarks σ C) (C' := relabelMarks σ D) e he.relabelMarks (equiv C x) =
      equiv D (V.map e he x)
  tendsToVector_iff {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
    {h : ∀ k, C.carrier → (D k).carrier} (H : IsNearLimit C D h) {x : ∀ k, V.fibre (D k)}
    {x₀ : V.fibre C} :
    V.TendsToVector (C := relabelMarks σ C) (D := fun k => relabelMarks σ (D k)) h
      (fun k => equiv (D k) (x k)) (equiv C x₀) ↔ V.TendsToVector h x x₀

namespace Renumbering

variable {V : CurveBundle g n w} {σ : Equiv.Perm (Fin n)} (R : V.Renumbering σ)

/-- The renumbering of the total space. -/
def total : V.Total → V.Total :=
  Quotient.map (fun x => ⟨relabelMarks σ x.1, R.equiv x.1 x.2⟩) fun x y ⟨e, he, h⟩ =>
    ⟨e, he.relabelMarks, (R.map_equiv e he x.2).trans (congrArg (R.equiv y.1) h)⟩

theorem total_mk {C : StableNodalCurve g n} (x : V.fibre C) :
    R.total (.mk x) = .mk (R.equiv C x) :=
  rfl

theorem proj_total (x : V.Total) : (R.total x).proj = relabelMap g σ x.proj := by
  obtain ⟨C, v, rfl⟩ := Total.exists_mk x
  exact (relabelMap_mk C).symm

/-- The renumbering is linear on the fibres of the total space. -/
theorem exists_equiv {C D : StableNodalCurve g n}
    (h : relabelMap g σ (StableNodalCurve.Moduli.mk C) = StableNodalCurve.Moduli.mk D) :
    ∃ L : V.fibre C ≃ₗ[ℂ] V.fibre D, ∀ x, R.total (.mk x) = .mk (L x) := by
  rw [relabelMap_mk] at h
  obtain ⟨e, he⟩ := mk_eq_mk_iff.1 h
  exact ⟨(R.equiv C).trans (V.map e he), fun x => Total.mk_eq_mk_iff.2 ⟨e, he, rfl⟩⟩

theorem continuous_total [Fintype ι] : Continuous R.total :=
  Total.continuous_of_tendsToVector fun H hx =>
    ((R.tendsToVector_iff H).2 hx).tendsto_mk H.relabelMarks

/-- The renumbering of linear forms. -/
def dual [Fintype ι] : V.dual.Renumbering σ where
  equiv C := (R.equiv C).symm.dualMap
  map_equiv {C D} e he (x : Module.Dual ℂ (V.fibre C)) := LinearMap.ext fun y => congrArg x <| by
    rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq,
      LinearEquiv.symm_apply_eq]
    refine .trans ?_ (R.map_equiv e he _).symm
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  tendsToVector_iff {C D h} H x x₀ := by
    have H' : IsNearLimit (relabelMarks σ C) (fun k => relabelMarks σ (D k)) h := H.relabelMarks
    refine (tendsToVector_dual_iff H').trans (.trans ?_ (tendsToVector_dual_iff H).symm)
    refine forall₂_congr fun φ hφ => ⟨fun hx y y₀ hy => ?_, fun hx y y₀ hy => ?_⟩
    · have h1 := hx (fun k => R.equiv _ (y k)) (R.equiv _ y₀)
        ((R.tendsToVector_iff (H.comp hφ)).2 hy)
      have h2 {E : StableNodalCurve g n} (ν : Module.Dual ℂ (V.fibre E)) (u : V.fibre E) :
          (R.equiv E).symm.dualMap ν (R.equiv E u) = ν u :=
        congrArg ν ((R.equiv E).symm_apply_apply u)
      exact h2 x₀ y₀ ▸ h1.congr fun k => h2 _ _
    · refine hx (fun k => (R.equiv _).symm (y k)) ((R.equiv _).symm y₀)
        ((R.tendsToVector_iff (H.comp hφ)).1 ?_)
      simpa only [LinearEquiv.apply_symm_apply] using hy

/-- The renumbering of families of vectors. -/
def pi {κ : Type} [Finite κ] {ι : κ → Type} [∀ j, Fintype (ι j)] {w : ∀ j, ι j → ℕ}
    {V : ∀ j, CurveBundle g n (w j)} (R : ∀ j, (V j).Renumbering σ) :
    (CurveBundle.pi V).Renumbering σ where
  equiv C := .piCongrRight fun j => (R j).equiv C
  map_equiv e he x := funext fun j => (R j).map_equiv e he (x j)
  tendsToVector_iff {C D h} H x x₀ := by
    have H' : IsNearLimit (relabelMarks σ C) (fun k => relabelMarks σ (D k)) h := H.relabelMarks
    exact (tendsToVector_pi_iff H').trans ((forall_congr' fun j =>
      (R j).tendsToVector_iff H).trans (tendsToVector_pi_iff H).symm)

end Renumbering

end GromovWitten.CurveBundle
