/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CellValues
import Canon.Lemmas.KTheory.FHT.PontryaginUnique
import Canon.Lemmas.KTheory.Spinors.BottPrimitive

/-!
# The class of a cell over the Bott class

Over a base fixed by the group exactly one class of the suspended cell has the Bott class on the
one-point compactification.  For the trivial group it generates, when the group of the cell is
infinite cyclic, and for every group it comes from the trivial group.  So it is plus or minus the
pull-back of every generator for the trivial group.

## Main results

* `KTheory.CompactOperatorBundle.existsUnique_cellK_eq_bottClass`: the class over the Bott class.
* `KTheory.CompactOperatorBundle.IsBundleMapAlong.eq_pullK_or_eq_neg_pullK_of_cellK_eq_bottClass`:
  it is the pull-back of a generator up to sign.
-/

open Topology
open scoped ZeroAtInfty OnePoint

noncomputable section

namespace KTheory

/-- The Bott class has rank zero at infinity. -/
theorem map_evalHom_infty_bottClass (G : Type*) [Group G] [TopologicalSpace G] {W : Type*}
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W] {k : ℕ}
    (e : W ≃L[ℝ] (Fin (2 * k) → ℝ))
    (h : ∀ (g : G) F, evalHom (∞ : OnePoint (WithTrivialAction G W))
      (onePointAction (WithTrivialAction G W) (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) g F) =
        (1 : G →* (ℂ →ₐ[ℂ] ℂ)) g (evalHom (∞ : OnePoint (WithTrivialAction G W)) F)) :
    equivariantK0.map (evalHom (∞ : OnePoint (WithTrivialAction G W))) h (bottClass G e) = 0 := by
  set S := standardSpinors G e
  rw [show bottClass G e = equivariantK0.map (scalarValues G (WithTrivialAction G W))
    scalarValues_action S.thomClass from S.map_thomClass.symm]
  exact (k0_map_map_eq _ _ _ _ (Unitization.fstHom ℂ _)
    (trivialTwisting G (WithTrivialAction G W) ℂ).fstHom_action
    (fun a => scalarValues_infty a) _).trans S.augmentation_thomClass_eq_zero

namespace CompactOperatorBundle

section Unique

variable (G : Type*) {Y Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [T2Space Y]
  [TopologicalSpace Q] [MulAction G Q]
  (σ : CompactOperatorBundle G (WithTrivialAction G Y) ℂ Q)
  (S : SubMulAction G (WithTrivialAction G Y)) (hS : ∀ y, y ∈ S) (j : ℕ)

/-- **Exactly one class of the cell has the Bott class on the compactification.** -/
theorem existsUnique_cellK_eq_bottClass {k : ℕ}
    (e : (Y × EuclideanSpace ℝ (Fin j)) ≃L[ℝ] (Fin (2 * k) → ℝ)) :
    ∃! w, cellK G σ S hS j w = bottClass G e := by
  let E := AlgEquiv.ofBijective (cellValues G σ S hS j) (bijective_cellValues G σ S hS j)
  let e' : C(OnePoint (WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))), ℂ) →ₐ[ℂ]
      Unitization ℂ C₀(EuclideanSpace ℝ (Fin j), (σ.restrict S).Sections) := E.symm.toAlgHom
  let α := (σ.restrict S).sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))
  have hE : ∀ F, cellValues G σ S hS j (e' F) = F := E.apply_symm_apply
  have he : ∀ g F, e' (onePointAction _ (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) g F) =
      α.unitAction g (e' F) := fun g F => (bijective_cellValues G σ S hS j).1 <| by
    rw [hE, cellValues_action, hE]
  have hinf : ∀ (g : G) F,
      evalHom (∞ : OnePoint (WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))))
      (onePointAction _ (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) g F) =
        (1 : G →* (ℂ →ₐ[ℂ] ℂ)) g (evalHom (∞ : OnePoint _) F) := fun g F => rfl
  have hmem : equivariantK0.map e' he (bottClass G e) ∈ α.k0 := by
    show α.augmentation _ = 0
    refine (k0_map_map_eq _ _ _ _ (evalHom (∞ : OnePoint _)) hinf (fun F => ?_) _).trans
      (map_evalHom_infty_bottClass G e hinf)
    rw [Unitization.fstHom_apply, ← cellValues_infty G σ S hS j (e' F), hE]
    rfl
  have hmap : ∀ b, equivariantK0.map (cellValues G σ S hS j) (cellValues_action G σ S hS j)
      (equivariantK0.map e' he b) = b := fun b =>
    (k0_map_map_eq e' he (cellValues G σ S hS j) (cellValues_action G σ S hS j)
      (AlgHom.id ℂ _) (fun _ _ => rfl) hE b).trans (k0_map_id (fun _ _ => rfl) b)
  let w₀ : σ.PartK S j := ⟨_, hmem⟩
  have hw₀ : cellK G σ S hS j w₀ = bottClass G e := hmap (bottClass G e)
  exact ⟨w₀, hw₀, fun w hw => injective_cellK G σ S hS j (hw.trans hw₀.symm)⟩

end Unique

section Restrict

variable {G K W : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W] {φ : K →* G}

/-- The Bott class restricts to the Bott class. -/
theorem restrictMap_bottClass (hφ : Continuous φ) {k : ℕ} (e : W ≃L[ℝ] (Fin (2 * k) → ℝ)) :
    restrictMap (pullCompactification_action φ) hφ (bottClass G e) = bottClass K e := by
  simp only [bottClass, IsProperSymbol.symbolClass, map_sub, restrictMap_idemClass]
  refine congrArg₂ (· - ·) ?_ ?_
  · congr 1
    refine Matrix.ext fun a b => ContinuousMap.ext fun z => ?_
    induction z using OnePoint.rec <;> rfl
  · congr 1
    exact Matrix.map_one _ (map_zero _) (map_one _)

end Restrict

section Generator

variable {G K Y Q Q' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Subsingleton G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [T2Space Y]
  [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace Q'] [MulAction K Q']
  {σ : CompactOperatorBundle G (WithTrivialAction G Y) ℂ Q}
  {σ' : CompactOperatorBundle K (WithTrivialAction K Y) ℂ Q'} {φ : K →* G} {F : Q' → Q}
  {S : SubMulAction G (WithTrivialAction G Y)} {S' : SubMulAction K (WithTrivialAction K Y)}

/-- **The class over the Bott class is the pull-back of a generator up to sign.** -/
theorem IsBundleMapAlong.eq_pullK_or_eq_neg_pullK_of_cellK_eq_bottClass
    (hb : IsBundleMapAlong φ σ' σ (fun y => WithTrivialAction.mk y.out) F) (hφ : Continuous φ)
    (hS : ∀ y, y ∈ S) (hS' : ∀ y, y ∈ S')
    (h : Set.MapsTo (fun y : WithTrivialAction K Y => (WithTrivialAction.mk y.out :
      WithTrivialAction G Y)) S' S)
    (hp : IsProperMap (h.restrict (fun y : WithTrivialAction K Y =>
      (WithTrivialAction.mk y.out : WithTrivialAction G Y)) S' S)) (j : ℕ) {k : ℕ}
    (e : (Y × EuclideanSpace ℝ (Fin j)) ≃L[ℝ] (Fin (2 * k) → ℝ)) (ψ : σ.PartK S j ≃+ ℤ)
    {w : σ'.PartK S' j} (hw : cellK K σ' S' hS' j w = bottClass K e) :
    w = hb.pullK hφ h hp j (ψ.symm 1) ∨ w = -hb.pullK hφ h hp j (ψ.symm 1) := by
  obtain ⟨w₁, hw₁, -⟩ := existsUnique_cellK_eq_bottClass G σ S hS j e
  have hw' : w = hb.pullK hφ h hp j w₁ := injective_cellK K σ' S' hS' j <| by
    rw [hw, hb.cellK_pullK hφ hS hS' h hp j, hw₁, restrictMap_bottClass hφ]
  rcases eq_or_eq_neg_of_map_eq_bottClass e ψ hw₁ with h₁ | h₁
  · exact Or.inl (by rw [hw', h₁])
  · exact Or.inr (by rw [hw', h₁, map_neg])

end Generator

end CompactOperatorBundle

end KTheory
