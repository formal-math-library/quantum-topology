/-
The caps that the ends of mirrored rings leave at a vertex.
-/
import Canon.Lemmas.LatticeConjectures.Modular.Ring
import Canon.Lemmas.LatticeConjectures.Modular.RingVertex

/-!
# The ends of mirrored rings

A ring on a leg of a vertex enters mirrored. Bent, it is a cap of its chains next to the rim of
its left gap `g`, times the spin of `g`, and a cap of the rim of its right gap `h`, times the spin
of `h`. Two rims of one label capped beside each other give the dimension times the conjugate
spin, so on every edge and at every corner the spins of the rims cancel.

## Main definitions and results

* `LatticeConjectures.Modular.rimPairing`: the dual of the pair of a rim.
* `LatticeConjectures.Modular.mirrorCap_ringWord`: the left end of a mirrored ring.
* `LatticeConjectures.Modular.bentCap_rim`: the right end of a mirrored ring.
* `LatticeConjectures.Modular.qtrace_pairCap_rims`: two rims capped beside each other.
-/

open CategoryTheory MonoidalCategory FusionTheory Functor.LaxMonoidal Functor.OplaxMonoidal

universe u w

namespace LatticeConjectures.Modular

/-- Two caps side by side are the first beside the second word, then the second. -/
theorem pairCap_eq {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {k' k : C × C} (κ' : (tensor C).obj k' ⟶ 𝟙_ C) (κ : (tensor C).obj k ⟶ 𝟙_ C) :
    pairCap κ' κ = δ (tensor C) k' k ≫ κ' ▷ _ ≫ (λ_ _).hom ≫ κ := by
  rw [pairCap, tensorHom_def, Category.assoc, leftUnitor_naturality]

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type w}
  {pb pt : α → M × Bool} {lb lt : List α}

/-- The pair of a rim and its dual, label by label. -/
@[implicit_reducible]
noncomputable def rimPairing (h : M) : ExactPairing (rimPair T h) (leftRim T h) :=
  prodPairing _ _ (labelPairing (T.dual h)) (labelPairing h)

variable (B : T.Braiding) {L p E q : T.Obj × T.Obj}

/-- The adjoint of the left end of a mirrored edge is the word beside a capped rim. -/
theorem adjointHom_mirrorCap (m : L ⊗ p ⟶ 𝟙_ (T.Obj × T.Obj))
    (γ : letI := B.braidedCategory; 𝟙_ T.Obj ⟶ (tensor T.Obj).obj L) :
    letI := B.braidedCategory
    adjointHom (mirrorCap m γ) = ε (tensor T.Obj) ≫ (tensor T.Obj).map (pairAdjoint m) ≫
      δ (tensor T.Obj) L p ≫ adjointHom γ ▷ _ ≫ (λ_ _).hom := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  rw [mirrorCap, adjointHom_comp, adjointHom_comp, adjointHom_comp, adjointHom_comp,
    adjointHom_η B, adjointHom_μ B, adjointHom_tensor_map, adjointHom_whiskerRight,
    adjointHom_leftUnitor_inv]
  simp only [Category.assoc]
  rfl

/-- The adjoint of a bent cup is the bending word capped by the adjoint cup. -/
theorem adjointHom_bentCap [ExactPairing E q]
    (γ : letI := B.braidedCategory; 𝟙_ T.Obj ⟶ (tensor T.Obj).obj E) :
    letI := B.braidedCategory
    adjointHom (bentCap E q γ) = ε (tensor T.Obj) ≫
      (tensor T.Obj).map (pairAdjoint (ExactPairing.evaluation E q)) ≫
        δ (tensor T.Obj) q E ≫ _ ◁ adjointHom γ ≫ (ρ_ _).hom := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  rw [bentCap, mapCap, adjointHom_comp, adjointHom_comp, adjointHom_comp, adjointHom_comp,
    adjointHom_η B, adjointHom_μ B, adjointHom_tensor_map, adjointHom_whiskerLeft,
    adjointHom_rightUnitor_inv]
  simp only [Category.assoc]
  rfl

/-- The left end of a mirrored ring is the cap of its chains beside the rim of its left gap,
times the spin of that gap. -/
theorem mirrorCap_ringWord (g h : M) (cb : Chain T pb lb (T.dual g) (T.dual h))
    (ct : Chain T pt lt g h) :
    letI := B.braidedCategory
    mirrorCap (L := leftRim T g) (p := ringBundle T pb pt lb lt ⊗ rimPair T h)
        (pairAdjoint (ringWord g h cb ct)) (adjointHom (labelEvaluation (T.dual g))) =
      T.topologicalSpin B g •
        ((tensor T.Obj).map (pairAdjoint (ringChains g h cb ct)) ≫ labelEvaluation g) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have h₁ : adjointHom (mirrorCap (L := leftRim T g) (p := ringBundle T pb pt lb lt ⊗ rimPair T h)
      (pairAdjoint (ringWord g h cb ct)) (adjointHom (labelEvaluation (T.dual g)))) =
      ringCreation B ⟨g, h, cb, ct⟩ ≫
        μ (tensor T.Obj) (ringBundle T pb pt lb lt) (rimPair T h) := by
    rw [adjointHom_mirrorCap, pairAdjoint_pairAdjoint, adjointHom_adjointHom, ringCreation]
    simp only [Category.assoc]
    erw [Functor.Monoidal.δ_μ, Category.comp_id]
  rw [← adjointHom_adjointHom (mirrorCap _ _), h₁, ringCreation_eq_smul, Linear.smul_comp,
    adjointHom_smul, star_star, Category.assoc, Category.assoc, Functor.Monoidal.δ_μ,
    Category.comp_id, adjointHom_comp, adjointHom_adjointHom, adjointHom_tensor_map]
  rfl

/-- The rims of one label with the right one capped leave the conjugate spin times the left
one. -/
theorem rimKink_right_eq_smul (h : M) :
    letI := B.braidedCategory
    ε (tensor T.Obj) ≫ (tensor T.Obj).map
        ((adjointHom (labelEvaluation (T.dual h)), adjointHom (labelEvaluation h)) :
          𝟙_ (T.Obj × T.Obj) ⟶ leftRim T h ⊗ rimPair T h) ≫
      δ (tensor T.Obj) (leftRim T h) (rimPair T h) ≫
        _ ◁ labelEvaluation h ≫ (ρ_ _).hom =
      star (T.topologicalSpin B h) • adjointHom (labelEvaluation (T.dual h)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hw : adjointHom (labelEvaluation h) ≫ adjointHom (adjointHom (labelEvaluation (T := T) h)) =
      (T.qdim (T.dual h) : ℂ) • 𝟙 (𝟙_ T.Obj) := by
    rw [adjointHom_adjointHom, adjointHom_labelEvaluation_comp, T.qdim_dual]
  have hc := curl_braiding_inv B (b := T.dual h) (c := h) (T.dual_dual h).symm
    (adjointHom (labelEvaluation h)) hw
  rw [B.topologicalSpin_dual, curl, adjointHom_adjointHom] at hc
  calc _ = adjointHom (labelEvaluation (T.dual h)) ≫
        simpleObj T (T.dual (T.dual h)) ◁ ((ρ_ (simpleObj T (T.dual h))).inv ≫
          (simpleObj T (T.dual h) ◁ adjointHom (labelEvaluation h)) ≫ (α_ _ _ _).inv ≫
          ((β_ (simpleObj T (T.dual h)) (simpleObj T (T.dual h))).inv ▷ simpleObj T h) ≫
          (α_ _ _ _).hom ≫ (simpleObj T (T.dual h) ◁ labelEvaluation h) ≫
          (ρ_ (simpleObj T (T.dual h))).hom) := by
        simp only [tensor_ε, tensor_map, tensor_δ, tensorδ, tensor_obj, leftRim, rimPair,
          tensorHom_def]
        monoidal
    _ = _ := by
        rw [hc, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.comp_smul]
        exact congrArg _ (Category.comp_id _)

/-- The right end of a mirrored ring is the cap of the dual rim of its right gap, times the spin of
that gap. -/
theorem bentCap_rim (h : M) :
    letI := B.braidedCategory
    letI := rimPairing (T := T) h
    bentCap (rimPair T h) (leftRim T h) (adjointHom (labelEvaluation h)) =
      T.topologicalSpin B h • labelEvaluation (T.dual h) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  let _ := rimPairing (T := T) h
  have h₁ : adjointHom (bentCap (rimPair T h) (leftRim T h) (adjointHom (labelEvaluation h))) =
      ε (tensor T.Obj) ≫ (tensor T.Obj).map
          ((adjointHom (labelEvaluation (T.dual h)), adjointHom (labelEvaluation h)) :
            𝟙_ (T.Obj × T.Obj) ⟶ leftRim T h ⊗ rimPair T h) ≫
        δ (tensor T.Obj) (leftRim T h) (rimPair T h) ≫
          _ ◁ labelEvaluation h ≫ (ρ_ _).hom := by
    rw [adjointHom_bentCap, adjointHom_adjointHom]
    rfl
  rw [← adjointHom_adjointHom (bentCap _ _ _), h₁, rimKink_right_eq_smul, adjointHom_smul,
    star_star, adjointHom_adjointHom]

/-- The two rims of a label, capped beside each other, give the dimension times the conjugate
spin. -/
theorem qtrace_pairCap_rims (g : M) :
    letI := B.braidedCategory
    qtrace (ε (tensor T.Obj) ≫ (tensor T.Obj).map
        ((adjointHom (labelEvaluation (T.dual g)), adjointHom (labelEvaluation g)) :
          𝟙_ (T.Obj × T.Obj) ⟶ leftRim T g ⊗ rimPair T g) ≫
      pairCap (k' := leftRim T g) (k := rimPair T g) (labelEvaluation (T.dual g))
        (labelEvaluation g)) =
      star (T.topologicalSpin B g) * (T.qdim g : ℂ) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have h := congrArg (fun f => qtrace (f ≫ labelEvaluation g)) (rimKink_eq_smul B g)
  simp only [Category.assoc, Linear.smul_comp, qtrace_smul, adjointHom_labelEvaluation_comp,
    qtrace_unit, mul_one] at h
  rw [← h, pairCap_eq]

end LatticeConjectures.Modular
