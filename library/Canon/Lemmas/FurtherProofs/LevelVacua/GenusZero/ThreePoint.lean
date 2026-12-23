/-
The vacua of a simple Lie algebra at three points of a surface of genus zero.
-/
import Canon.Lemmas.ConformalBlock.GenusZero.TwoPoint
import Canon.Lemmas.FurtherProofs.AffineModules.ThreePoint
import Canon.Lemmas.FurtherProofs.LevelVacua.Coordinates
import Canon.Lemmas.FurtherProofs.LevelVacua.GenusZero.ThirdPoint
import Canon.Lemmas.FurtherProofs.LevelVacua.Lowest
import Canon.Lemmas.FurtherProofs.LevelVacua.TopForms

/-!
# Three points in genus zero

On a compact connected Riemann surface without holomorphic forms the functions holomorphic off two
points are spanned by the powers of a global coordinate.  So the vacua at three points are the
invariant forms on two integrable modules, at zero and infinity, and the top level of the third
module at another point, and their number is that of the fusion forms.

## Main results

* `LevelVacua.exists_dual_equiv_pairing`: forms at two points as pairings.
* `LevelVacua.exists_topForms_equiv_tripleForms`: the global coordinate.
* `LevelVacua.finrank_conformalBlocks_three`: the dimension of the vacua at three points.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent Module FarTopology.ConformalBlocks

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [Unique κ]

/-- **Forms at two points are pairings of the modules**, and a tuple acts on both sides. -/
theorem exists_dual_equiv_pairing {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    {B : LinearMap.BilinForm ℂ g} {hB : B.lieInvariant g} {hBs : B.IsSymm} {ℓ : ℂ}
    {H : Option κ → Type*} [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]
    (ρ : ∀ j, LevelModule hB hBs ℓ (H j)) {σ τ : LaurentSeries ℂ → LaurentSeries ℂ}
    {G : H none ≃ₗ[ℂ] H none} {G' : H (some default) ≃ₗ[ℂ] H (some default)}
    (hG : ∀ f x w, G (op (ρ none) f x w) = op (ρ none) (σ f) x (G w))
    (hG' : ∀ f x w, G' (op (ρ (some default)) f x w) = op (ρ (some default)) (τ f) x (G' w)) :
    ∃ L : Dual ℂ (⨂[ℂ] j, H j) ≃ₗ[ℂ] (H (some default) →ₗ[ℂ] Dual ℂ (H none)),
      ∀ ψ f f' x u u', L (ψ ∘ₗ tupleAction ρ (fun j => j.elim (σ f) fun _ => τ f') x) u u' =
        L ψ (op (ρ (some default)) f' x u) u' + L ψ u (op (ρ none) f x u') := by
  set S := PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun i : κ => H (some i)) default
  let D : Dual ℂ (⨂[ℂ] j, H j) ≃ₗ[ℂ] (H none →ₗ[ℂ] Dual ℂ (⨂[ℂ] i, H (some i))) :=
    { toFun := fun ψ => insertNone.compr₂ ψ
      map_add' := fun ψ ψ' => rfl
      map_smul' := fun r ψ => rfl
      invFun := ofPartial
      left_inv := fun ψ => ext_insertNone fun m t =>
        LinearMap.congr_fun (LinearMap.congr_fun (ofPartial_insertNone _) m) t
      right_inv := ofPartial_insertNone }
  refine ⟨(D.trans (G.symm.arrowCongr (G'.trans S.symm).dualMap)).trans LinearMap.lflip,
    fun ψ f f' x u u' => ?_⟩
  change ψ (tupleAction ρ _ x (insertNone (G u') (S.symm (G' u)))) =
    ψ (insertNone (G u') (S.symm (G' (op (ρ (some default)) f' x u)))) +
      ψ (insertNone (G (op (ρ none) f x u')) (S.symm (G' u)))
  rw [tupleAction_insertNone, map_add, add_comm, hG, hG']
  congr 3
  rw [LinearEquiv.eq_symm_apply, subsingletonEquiv_tupleAction, LinearEquiv.apply_symm_apply]
  rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X]

/-- In genus zero the invariant forms on the top level of one module and two other modules are the
invariant forms on a representation at one point, and modules at zero and infinity. -/
theorem exists_topForms_equiv_tripleForms (D : LevelData)
    (hX : RiemannSurface.holomorphicOneForms X = ⊥) (Q : InsertionData X (Option (Option κ)))
    (v : D.Label) (lab : Option κ → D.Label) : ∃ α : ℂ, α ≠ 0 ∧
      Nonempty (topForms D lab v Q.expansions ≃ₗ[ℂ] AffineDatum.tripleForms (topAction (D.rep v))
        (D.rep (lab (some default))) (D.rep (lab none)) α) := by
  obtain ⟨σ, τ, α, d, hσ, hσ1, hτ, hτ1, hα, hd, hspan⟩ := Q.exists_expansions_three hX
  obtain ⟨G, hG⟩ := exists_intertwiner D (lab none) σ hσ hσ1
  obtain ⟨G', hG'⟩ := exists_intertwiner D (lab (some default)) τ hτ hτ1
  obtain ⟨L, hL⟩ := exists_dual_equiv_pairing (fun j => D.rep (lab j)) hG hG'
  let E : (topSpace (D.rep v) →ₗ[ℂ] Dual ℂ (⨂[ℂ] j, D.module (lab j))) ≃ₗ[ℂ]
      (D.module (lab (some default)) →ₗ[ℂ] D.module (lab none) →ₗ[ℂ]
        Dual ℂ (topSpace (D.rep v))) :=
    ((LinearEquiv.refl ℂ _).arrowCongr L).trans
      (LinearMap.lflip.trans ((LinearEquiv.refl ℂ _).arrowCongr LinearMap.lflip))
  refine ⟨α, hα, ⟨(LinearEquiv.ofEq _ _ (Submodule.ext fun Φ => ?_)).trans (E.ofSubmodule' _)⟩⟩
  have key : ∀ m a z u u', L ((d m none).coeff 0 • Φ (topAction (D.rep v) a z) +
      Φ z ∘ₗ tupleAction (fun j => D.rep (lab j)) (fun j => d m (some j)) a) u u' =
      E Φ ((D.rep (lab (some default))).toLieHom (D.datum.mono m a) u) u' z +
        E Φ u ((D.rep (lab none)).toLieHom (D.datum.mono (-m) a) u') z +
          α ^ m * E Φ u u' (topAction (D.rep v) a z) := fun m a z u u' => by
    rw [funext (hd m).2.2.2, (hd m).2.2.1, map_add, map_smul, LinearMap.add_apply,
      LinearMap.add_apply, hL, add_comm]
    rfl
  constructor
  · intro h m a u u' z
    exact (key m a z u u').symm.trans
      (LinearMap.congr_fun₂ (L.map_eq_zero_iff.2 (h ⟨d m, (hd m).1⟩ (hd m).2.1 a z)) u u')
  · rintro h ⟨c, hc⟩ hc0 a z
    change (c none).coeff 0 • Φ (topAction (D.rep v) a z) +
      Φ z ∘ₗ tupleAction (fun j => D.rep (lab j)) (fun j => c (some j)) a = 0
    have hc' := hspan c hc hc0
    clear hc hc0
    induction hc' using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨m, rfl⟩ := hc
      exact L.map_eq_zero_iff.1 (LinearMap.ext₂ fun u u' => (key m a z u u').trans (h m a u u' z))
    | zero =>
      change (0 : ℂ) • _ + _ ∘ₗ tupleAction (fun j => D.rep (lab j)) 0 a = 0
      simp
    | add b c _ _ hb hc =>
      change ((b none).coeff 0 + (c none).coeff 0) • _ + _ ∘ₗ tupleAction
        (fun j => D.rep (lab j)) ((fun j => b (some j)) + fun j => c (some j)) a = 0
      rw [map_add, add_smul, LinearMap.add_apply, LinearMap.comp_add, add_add_add_comm, hb, hc,
        add_zero]
    | smul r c _ hc =>
      change (r * (c none).coeff 0) • _ + _ ∘ₗ tupleAction
        (fun j => D.rep (lab j)) (r • fun j => c (some j)) a = 0
      rw [map_smul, mul_smul, LinearMap.smul_apply, LinearMap.comp_smul, ← smul_add, hc, smul_zero]

/-- **Three points in genus zero**: the vacua have the dimension of the fusion forms on the top
level of the module at one of them. -/
theorem finrank_conformalBlocks_three (D : LevelData)
    (hX : RiemannSurface.holomorphicOneForms X = ⊥) (Q : InsertionData X (Option (Option κ)))
    (x v y : D.Label) :
    Module.finrank ℂ (conformalBlocks Q
        fun j => D.rep (j.elim v fun j => j.elim (D.dual y) fun _ => x)) =
      Module.finrank ℂ (AffineDatum.fusionForms (topAction (D.rep v)) x y) := by
  obtain ⟨e, -⟩ := exists_equiv_topForms D Q fun j =>
    j.elim v fun j => j.elim (D.dual y) fun _ => x
  obtain ⟨α, hα, ⟨e'⟩⟩ := exists_topForms_equiv_tripleForms D hX Q v
    fun j => j.elim (D.dual y) fun _ => x
  obtain ⟨l, hl⟩ := D.exists_lowest y
  have := LevelData.finite_topSpace v
  obtain ⟨e'', -⟩ := AffineDatum.exists_tripleForms_equiv (R := topAction (D.rep v))
    (D.isIntegrable x) hl hα
  exact ((e.trans e').trans e'').finrank_eq

end LevelVacua

end
