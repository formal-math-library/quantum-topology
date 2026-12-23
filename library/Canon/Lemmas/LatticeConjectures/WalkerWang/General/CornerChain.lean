/-
The value of two chains folded over a corner.
-/
import Canon.Lemmas.LatticeConjectures.Modular.CornerFlip
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetFamily

/-!
# Chains folded over a corner

A chain on the points of a corner in the bottom sheet and one on their partners in the top sheet,
folded over the rim with the gaps at their right ends, leave the product of the couplings of
their junctions times the cap of the gaps at their left ends.

## Main definitions and results

* `LatticeConjectures.Modular.chainCoupling`: the product of the couplings along a corner.
* `LatticeConjectures.Modular.chainVec_comp_rimCap`: two chains under the fold.
* `LatticeConjectures.Modular.chainCoupling_eq_prod`: the product read point by point.
-/

open CategoryTheory MonoidalCategory FusionTheory Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)
  {α : Type*} {pt : α → M × Bool} (σ : α → α)

/-- The product of the couplings of the junctions of two chains along a corner. -/
noncomputable def chainCoupling : ∀ {w : List α} {g' h' g h : M},
    Chain T pt w g' h' → Chain T pt (w.map σ) g h → ℂ
  | [], _, _, _, _, _, _ => 1
  | a :: _, g', _, g, _, ⟨k', φb, cb⟩, ⟨k, φt, ct⟩ =>
    junctionCoupling B ⟨pt a, g', k', φb⟩ ⟨pt (σ a), g, k, φt⟩ * chainCoupling cb ct

variable {σ} (hσ : ∀ a, pt (σ a) = opposite (pt a))

/-- The empty word beside a cap is that cap. -/
theorem map_leftUnitor_inv_pairCap_empty {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] {X Y : C} (ω : X ⊗ Y ⟶ 𝟙_ C) :
    ((λ_ X).inv ⊗ₘ (λ_ Y).inv) ≫
        pairCap (k' := (𝟙_ C, 𝟙_ C)) (k := (X, Y)) (λ_ (𝟙_ C)).hom ω = ω := by
  simp only [pairCap, tensor_δ, tensorδ, tensor_obj, braiding_inv_tensorUnit_left,
    tensorHom_def]
  monoidal

/-- **Two chains folded over a corner.** -/
theorem chainVec_comp_rimCap : ∀ {w : List α} {g' h' g h : M} (cb : Chain T pt w g' h')
    (ct : Chain T pt (w.map σ) g h),
    letI := B.braidedCategory
    (chainVec cb ⊗ₘ chainVec ct) ≫ pairCap (k' := (pointsObj T pt w, pointsObj T pt (w.map σ)))
        (k := (simpleObj T h', simpleObj T h)) (rimCap hσ B w) (gapCap h' h) =
      chainCoupling B σ cb ct • gapCap g' g
  | [], g', h', g, h, cb, ct => by
    let _ : BraidedCategory T.Obj := B.braidedCategory
    obtain rfl : g' = h' := cb.2
    obtain rfl : g = h := ct.2
    simp only [chainVec, eqToHom_refl, Category.id_comp, chainCoupling, one_smul, rimCap]
    exact map_leftUnitor_inv_pairCap_empty (gapCap g' g)
  | a :: w, g', h', g, h, ⟨k', φb, cb⟩, ⟨k, φt, ct⟩ => by
    let _ : BraidedCategory T.Obj := B.braidedCategory
    set κ : (tensor T.Obj).obj (pointObj T (pt a), pointObj T (pt (σ a))) ⟶ 𝟙_ T.Obj :=
      foldCap hσ B a
    set κ' : (tensor T.Obj).obj (pointsObj T pt w, pointsObj T pt (w.map σ)) ⟶ 𝟙_ T.Obj :=
      rimCap hσ B w
    set ω : (tensor T.Obj).obj (simpleObj T h', simpleObj T h) ⟶ 𝟙_ T.Obj := gapCap h' h
    have h1 : (chainVec (T := T) (pt := pt) (l := a :: w) ⟨k', φb, cb⟩ ⊗ₘ
          chainVec (T := T) (pt := pt) (l := σ a :: w.map σ) ⟨k, φt, ct⟩) ≫
        pairCap (pairCap κ κ') ω =
        (stepVec φb ⊗ₘ stepVec φt) ≫ (tensor T.Obj).map
            ((pointObj T (pt a), pointObj T (pt (σ a))) ◁
              ((chainVec cb, chainVec ct) : (simpleObj T k', simpleObj T k) ⟶
                (pointsObj T pt w, pointsObj T pt (w.map σ)) ⊗ (simpleObj T h', simpleObj T h))) ≫
          pairCap κ (pairCap κ' ω) := by
      rw [← pairCap_assoc κ κ' ω]
      change ((stepVec φb ≫ pointObj T (pt a) ◁ chainVec cb ≫ (α_ _ _ _).inv) ⊗ₘ
        (stepVec φt ≫ pointObj T (pt (σ a)) ◁ chainVec ct ≫ (α_ _ _ _).inv)) ≫
          ((α_ _ _ _).hom ⊗ₘ (α_ _ _ _).hom) ≫ _ = (stepVec φb ⊗ₘ stepVec φt) ≫
            ((pointObj T (pt a) ◁ chainVec cb) ⊗ₘ (pointObj T (pt (σ a)) ◁ chainVec ct)) ≫ _
      rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [map_whiskerLeft_pairCap] at h1
    refine h1.trans ((congrArg (fun f => (stepVec φb ⊗ₘ stepVec φt) ≫
      pairCap κ (k := (simpleObj T k', simpleObj T k)) f)
        (chainVec_comp_rimCap cb ct)).trans ?_)
    rw [chainCoupling, junctionCoupling_mk B (hσ a), mul_right_comm, ← smul_smul,
      ← cornerCap_eq B (hσ a) φb φt]
    simp only [κ, foldCap, capAt, pairCap, cornerCap, pointCap, cupAt, foldPhase, tensorHom_smul,
      smul_tensorHom, Linear.smul_comp, Linear.comp_smul, smul_smul]
    congr 1
    ring

variable [DecidableEq α]

/-- The coupling along a corner is the product of the couplings at its points. -/
theorem chainCoupling_eq_prod (hinj : Function.Injective σ) : ∀ {w : List α}, w.Nodup →
    ∀ {g' h' g h : M} (cb : Chain T pt w g' h') (ct : Chain T pt (w.map σ) g h),
    chainCoupling B σ cb ct = (w.map fun x => (junctionAt cb x).elim 0 fun Jb =>
      (junctionAt ct (σ x)).elim 0 (junctionCoupling B Jb)).prod
  | [], _, _, _, _, _, _, _ => rfl
  | a :: w, hw, g', h', g, h, ⟨k', φb, cb⟩, ⟨k, φt, ct⟩ => by
    obtain ⟨ha, hw⟩ := List.nodup_cons.1 hw
    rw [chainCoupling, chainCoupling_eq_prod hinj hw cb ct, List.map_cons, List.prod_cons]
    congr 1
    · simp [junctionAt]
    · congr 1
      refine List.map_congr_left fun x hx => ?_
      have hxa : x ≠ a := fun e => ha (e ▸ hx)
      simp [junctionAt, hxa, hinj.ne hxa]

end LatticeConjectures.Modular
