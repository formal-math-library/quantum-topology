/-
Rings round an edge are orthogonal.
-/
import Canon.Lemmas.LatticeConjectures.Modular.RingBend
import Canon.Lemmas.LatticeConjectures.Modular.RingKink

/-!
# Killing between two rims of an edge

Two sheeted strands of labels `h` and `k` turn round the rim behind a leg `a` from either side.
When the leg is closed with the weights of the quantum dimensions, nothing passes between them
unless `h = k`, and then they are joined straight, with the factor `D² / d_h`.

## Main results

* `LatticeConjectures.Modular.sum_qdim_smul_closeLabel_rim_self`
* `LatticeConjectures.Modular.sum_qdim_smul_closeLabel_rim_of_ne`
-/

open CategoryTheory MonoidalCategory FusionTheory Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The pairing of the dual of a label with the label, by the adjoints. -/
@[implicit_reducible]
noncomputable def labelPairingReverse (a : M) :
    ExactPairing (simpleObj T (T.dual a)) (simpleObj T a) where
  coevaluation' := adjointHom (labelEvaluation a)
  evaluation' := adjointHom (labelCoevaluation a)
  coevaluation_evaluation' := by
    have h := congrArg adjointHom (label_evaluation_coevaluation (T := T) a)
    simpa [adjointHom_comp, adjointHom_whiskerLeft, adjointHom_whiskerRight,
      adjointHom_associator_hom, adjointHom_leftUnitor, adjointHom_rightUnitor_inv] using h
  evaluation_coevaluation' := by
    have h := congrArg adjointHom (label_coevaluation_evaluation (T := T) a)
    simpa [adjointHom_comp, adjointHom_whiskerLeft, adjointHom_whiskerRight,
      adjointHom_associator_inv, adjointHom_rightUnitor, adjointHom_leftUnitor_inv] using h

/-- The vacuum channel of a dual label and its label, by the annihilation of the pair. -/
theorem vacuumProjection_dual_pair (a : M) :
    vacuumProjection (simpleObj T (T.dual a) ⊗ simpleObj T a) =
      (T.qdim a : ℂ)⁻¹ • (labelEvaluation a ≫ adjointHom (labelEvaluation a)) := by
  have := T.subsingleton_V_one (T.dual a) a
  have hd : (T.qdim a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T.qdim_pos a).ne'
  have h := adjointHom_labelEvaluation_comp (T := T) a
  rw [vacuumProjection_tensor_simpleObj, Fintype.sum_subsingleton _ (T.cupRev a)]
  simp only [labelEvaluation, adjointHom_smul, adjointHom_adjointHom, Linear.smul_comp,
    Linear.comp_smul, smul_smul] at h ⊢
  erw [FusionTheory.splitting_comp_adjointHom] at h
  rw [if_pos rfl, one_smul] at h
  have h' := congrFun (congrFun (congrFun h T.one) (gen T T.one)) (gen T T.one)
  simp only [Obj.smul_apply, Matrix.smul_apply, smul_eq_mul] at h'
  have h'' := mul_right_cancel₀ (by simp) h'
  generalize ((√(T.qdim a) : ℂ) * zigzagAmplitude T a)⁻¹ = z at h'' ⊢
  have hk : (T.qdim a : ℂ)⁻¹ * (z * star z) = 1 := by rw [h'', inv_mul_cancel₀ hd]
  match_scalars
  linear_combination -hk

variable (B : T.Braiding)

/-- The adjoint of a cap behind an object is a cup behind it. -/
theorem adjointHom_passCap (p : T.Obj × T.Obj) (κ : p.1 ⊗ p.2 ⟶ 𝟙_ T.Obj) (a : T.Obj) :
    letI := B.braidedCategory
    adjointHom (passCap κ a) = passCup (p := p) (adjointHom κ) a := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  simp [passCap, passCup, adjointHom_comp, adjointHom_whiskerLeft, adjointHom_half B,
    adjointHom_rightUnitor]

/-- Rims of different labels on either side of a closed leg do not connect. -/
theorem sum_qdim_smul_closeLabel_rim_of_ne (hB : B.IsNondegenerate) {h k : M} (hhk : h ≠ k) :
    letI := B.braidedCategory
    ∑ a, (T.qdim a : ℂ) • closeLabel a (passCap (labelEvaluation h) (simpleObj T a) ≫
        adjointHom (passCap (labelEvaluation k) (simpleObj T a))) = 0 := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  let p : T.Obj × T.Obj := (simpleObj T (T.dual h), simpleObj T h)
  let p' : T.Obj × T.Obj := (simpleObj T (T.dual k), simpleObj T k)
  let q : T.Obj × T.Obj := (simpleObj T k, simpleObj T (T.dual k))
  let _ : ExactPairing p' q := prodPairing p' q (labelPairingReverse k) (labelPairing k)
  let κ : (tensor T.Obj).obj p ⟶ 𝟙_ T.Obj := labelEvaluation h
  let g : 𝟙_ T.Obj ⟶ (tensor T.Obj).obj p' := adjointHom (labelEvaluation k)
  have hcup : ∀ a : M, adjointHom (passCap (labelEvaluation k) (simpleObj T a)) =
      passCup g (simpleObj T a) := fun a => adjointHom_passCap B p' (labelEvaluation k) _
  have key : ∀ a : M, passCap (labelEvaluation h) (simpleObj T a) ≫
      adjointHom (passCap (labelEvaluation k) (simpleObj T a)) = _ := fun a =>
    (congrArg (passCap (labelEvaluation h) (simpleObj T a) ≫ ·) (hcup a)).trans
      (passCap_comp_passCup p q κ g (simpleObj T a))
  simp only [key]
  refine (sum_qdim_smul_closeLabel_comp_passCap B hB _ _).trans ?_
  rw [show vacuumProjection (q ⊗ p).2 = 0 from
    vacuumProjection_pair_of_ne fun e => hhk (e.trans (T.dual_dual k))]
  simp

/-- Rims of one label on either side of a closed leg are joined straight. -/
theorem sum_qdim_smul_closeLabel_rim_self (hB : B.IsNondegenerate) (h : M) :
    letI := B.braidedCategory
    ∑ a, (T.qdim a : ℂ) • closeLabel a (passCap (labelEvaluation h) (simpleObj T a) ≫
        adjointHom (passCap (labelEvaluation h) (simpleObj T a))) =
      (((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ) / T.qdim h) •
        𝟙 (simpleObj T (T.dual h) ⊗ simpleObj T h) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  let p : T.Obj × T.Obj := (simpleObj T (T.dual h), simpleObj T h)
  let q : T.Obj × T.Obj := (simpleObj T h, simpleObj T (T.dual h))
  let _ : ExactPairing p q := prodPairing p q (labelPairingReverse h) (labelPairing h)
  let κ : (tensor T.Obj).obj p ⟶ 𝟙_ T.Obj := labelEvaluation h
  let g : 𝟙_ T.Obj ⟶ (tensor T.Obj).obj p := adjointHom (labelEvaluation h)
  have hcup : ∀ a : M, adjointHom (passCap (labelEvaluation h) (simpleObj T a)) =
      passCup g (simpleObj T a) := fun a => adjointHom_passCap B p (labelEvaluation h) _
  have key : ∀ a : M, passCap (labelEvaluation h) (simpleObj T a) ≫
      adjointHom (passCap (labelEvaluation h) (simpleObj T a)) = _ := fun a =>
    (congrArg (passCap (labelEvaluation h) (simpleObj T a) ≫ ·) (hcup a)).trans
      (passCap_comp_passCup p q κ g (simpleObj T a))
  simp only [key]
  refine (sum_qdim_smul_closeLabel_comp_passCap B hB _ _).trans ?_
  have hw : adjointHom (labelEvaluation h) ≫ adjointHom (adjointHom (labelEvaluation h)) =
      (T.qdim (T.dual h) : ℂ) • 𝟙 (𝟙_ T.Obj) := by
    rw [adjointHom_adjointHom, adjointHom_labelEvaluation_comp, qdim_dual]
  have hc := (T.dual_dual h).symm
  have hs : (ρ_ _).inv ≫ ((simpleObj T h ⊗ simpleObj T (T.dual h)) ◁
        adjointHom (labelEvaluation h)) ≫ δ (tensor T.Obj) q p ≫
          ((tensor T.Obj).obj q ◁ labelEvaluation h) ≫ (ρ_ _).hom =
      star (T.topologicalSpin B (T.dual h)) • 𝟙 (simpleObj T h ⊗ simpleObj T (T.dual h)) := by
    calc _ = simpleObj T h ◁ curl (adjointHom (labelEvaluation h))
          (β_ (simpleObj T (T.dual h)) (simpleObj T (T.dual h))).inv := by
          simp only [tensor_δ, tensor_obj, tensorδ, curl, adjointHom_adjointHom, p, q]
          monoidal
      _ = _ := by
          rw [curl_braiding_inv B hc _ hw, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]
  have ht : ((ρ_ _).inv ≫ ((tensor T.Obj).obj q ◁ adjointHom (labelEvaluation h))) ≫
        mapCap (tensor T.Obj) (ε_ p q) =
      T.topologicalSpin B (T.dual h) • adjointHom (labelCoevaluation h) := by
    calc _ = (simpleObj T h ◁ curl (adjointHom (labelEvaluation h))
          (β_ (simpleObj T (T.dual h)) (simpleObj T (T.dual h))).hom) ≫
            adjointHom (labelCoevaluation h) := by
          rw [mapCap, show ε_ p q =
            (adjointHom (labelCoevaluation h), labelEvaluation h) from rfl]
          simp only [tensor_μ, tensor_map, tensor_η, tensor_obj, tensorμ, curl,
            adjointHom_adjointHom, tensorHom_def', p, q]
          monoidal
      _ = _ := by
          rw [curl_braiding B hc _ hw, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
            Linear.smul_comp]
          exact congrArg _ (Category.id_comp _)
  have hΦ : ((q ⊗ p).1 ◁ vacuumProjection (q ⊗ p).2) ≫ δ (tensor T.Obj) q p ≫
        ((tensor T.Obj).obj q ◁ labelEvaluation h) ≫ (ρ_ _).hom ≫
          ((ρ_ _).inv ≫ ((tensor T.Obj).obj q ◁ adjointHom (labelEvaluation h))) ≫
            mapCap (tensor T.Obj) (ε_ p q) =
      (T.qdim h : ℂ)⁻¹ • ((tensor T.Obj).map (ε_ p q) ≫ η (tensor T.Obj)) := by
    calc _ = (T.qdim h : ℂ)⁻¹ • ((((simpleObj T h ⊗ simpleObj T (T.dual h)) ◁ labelEvaluation h) ≫
          (ρ_ _).hom) ≫
        ((ρ_ _).inv ≫ ((simpleObj T h ⊗ simpleObj T (T.dual h)) ◁
          adjointHom (labelEvaluation h)) ≫ δ (tensor T.Obj) q p ≫
            ((tensor T.Obj).obj q ◁ labelEvaluation h) ≫ (ρ_ _).hom) ≫
        (((ρ_ _).inv ≫ ((tensor T.Obj).obj q ◁ adjointHom (labelEvaluation h))) ≫
          mapCap (tensor T.Obj) (ε_ p q))) := by
          rw [show vacuumProjection (q ⊗ p).2 = _ from vacuumProjection_dual_pair h]
          simp [p, q]
      _ = _ := by
          rw [hs, ht]
          simp only [Linear.smul_comp, Linear.comp_smul, smul_smul,
              mul_comm (T.topologicalSpin B _),
            FusionTheory.Braiding.star_topologicalSpin_mul, mul_one, Category.id_comp]
          rw [show ε_ p q = (adjointHom (labelCoevaluation h), labelEvaluation h) from rfl]
          simp only [tensor_map, tensor_η, tensorHom_def', p, q]
          congr 1
          monoidal
  calc _ = (((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ) * (T.qdim h : ℂ)⁻¹) •
      ((λ_ _).inv ≫ ((mapCup (tensor T.Obj) (η_ p q) ▷ (tensor T.Obj).obj p) ≫
        (α_ _ _ _).hom ≫ ((tensor T.Obj).obj p ◁ mapCap (tensor T.Obj) (ε_ p q))) ≫
          (ρ_ _).hom) := by
        rw [hΦ, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
        simp [mapCap, p]
    _ = _ := by
        rw [mapCup_mapCap, div_eq_mul_inv]
        simp [p]

end LatticeConjectures.Modular
