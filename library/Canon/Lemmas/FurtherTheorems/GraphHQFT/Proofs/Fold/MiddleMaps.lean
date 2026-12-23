/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.DualBases
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.DualPairing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.RowMate
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.SlitCells
import Canon.Lemmas.TensorCat.GCentre.InductionMate

/-!
# The states at the middle of an arc

The morphisms between the colour of an arc and the colour of a slit are the vectors and covectors of
a triangle at the middle of the arc.

## Main results

* `FurtherTheorems.GraphHQFT.bijective_slitCovector`, `FurtherTheorems.GraphHQFT.bijective_slitVector`:
  the morphisms from and to the colour of a slit.
* `FurtherTheorems.GraphHQFT.scalarTraceForm_comp_slit`: traces of composites through a slit.
* `FurtherTheorems.GraphHQFT.exists_middleMaps`, `FurtherTheorems.GraphHQFT.exists_middleMaps_label`: dual
  bases.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction Pivotal CategoryTheory.Semisimple
open FurtherProofs.HQFTComparison
open FurtherTheory.GraphHQFT (vec covec)
open CategoryTheory.PivotalCategoryB (scalarDim categoryDim)
open _root_.StateSum (scalarTraceForm traceDualOfIso sphericalTrace)

universe w w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R R' : Reps k γ} (D : R.Dual R')
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)] (hγ : γ.IsGFusion k)

section Slit

variable {V : γ.GCentre} {h l : R.Label} (N : C) [ExactPairing V.1 N]

/-- Every covector at the middle of an arc comes from one morphism from the colour of a slit. -/
theorem bijective_slitCovector :
    Function.Bijective fun q : slitObj R h l ⟶ V => slitCovector R q N :=
  letI := slitPairing R h l
  ((tensorRightHomEquiv N (R.obj l) ((R.obj l)ᘁ : C) (R.obj h)).symm.bijective.comp
    (rightMateEquiv (R.obj l ⊗ ((R.obj h)ᘁ : C)) (R.obj h ⊗ ((R.obj l)ᘁ : C)) V.1 N).bijective).comp
      (inducedHomEquiv (R.isRepresentative 1) _ V).bijective

/-- Every vector at the middle of an arc comes from one morphism to the colour of a slit. -/
theorem bijective_slitVector :
    Function.Bijective fun p : V ⟶ slitObj R h l => slitVector R hγ p N :=
  letI := slitPairing R h l
  (tensorRightHomEquiv (R.obj h) ((R.obj l)ᘁ : C) (R.obj l) N).bijective.comp
    (bijective_indUnit_rightMate (R.isRepresentative 1) (R.obj l ⊗ ((R.obj h)ᘁ : C))
      (R.obj h ⊗ ((R.obj l)ᘁ : C)) N
      (fun _ => PivotalCategoryB.rightTrace_leftDualPairing_id_of_isSpherical k hγ.unit_end _)
      (scalarDim_reps_ne_zero hγ R 1))

theorem slitVector_add (p p' : V ⟶ slitObj R h l) :
    slitVector R hγ (p + p') N = slitVector R hγ p N + slitVector R hγ p' N := by
  let _ := indSlitPairing R hγ h l
  have e (f f' : V.1 ⟶ indObj (R.S 1) (duals (R.S 1)) (R.obj l ⊗ ((R.obj h)ᘁ : C))) :=
    rightMate_add (X' := N)
      (Y' := indObj (R.S 1) (duals (R.S 1)) (R.obj h ⊗ ((R.obj l)ᘁ : C))) f f'
  refine (congrArg (fun t => (ρ_ _).inv ≫ _ ◁ η_ _ _ ≫ (α_ _ _ _).inv ≫
    (indUnit _ _ ≫ t) ▷ _) (e p.f p'.f)).trans ?_
  simp [slitVector]

theorem slitVector_smul (c : k) (p : V ⟶ slitObj R h l) :
    slitVector R hγ (c • p) N = c • slitVector R hγ p N := by
  let _ := indSlitPairing R hγ h l
  have e (f : V.1 ⟶ indObj (R.S 1) (duals (R.S 1)) (R.obj l ⊗ ((R.obj h)ᘁ : C))) :=
    rightMate_smul (X' := N)
      (Y' := indObj (R.S 1) (duals (R.S 1)) (R.obj h ⊗ ((R.obj l)ᘁ : C))) c f
  refine (congrArg (fun t => (ρ_ _).inv ≫ _ ◁ η_ _ _ ≫ (α_ _ _ _).inv ≫
    (indUnit _ _ ≫ t) ▷ _) (e p.f)).trans ?_
  simp [slitVector]

/-- **Traces through slits** are traces of the composites at the middle of the arc. -/
theorem scalarTraceForm_comp_slit (p : V ⟶ slitObj R h l) (q : slitObj R h l ⟶ V) :
    scalarTraceForm k V.1 (p ≫ q).f = categoryDim k (R.S 1) *
      scalarTraceForm k (R.obj h) (slitVector R hγ p N ≫ slitCovector R q N) := by
  let _ := slitPairing R h l
  have hdim : categoryDim k (R.S 1) = ∑ i, scalarDim k (R.S 1 i) * scalarDim k (R.S 1 i) := by
    rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun i _ => pow_two _
  refine (scalarTraceForm_comp_induced (R.isRepresentative 1) (R.obj l ⊗ ((R.obj h)ᘁ : C))
    (R.obj h ⊗ ((R.obj l)ᘁ : C)) N
    (fun _ => PivotalCategoryB.rightTrace_leftDualPairing_id_of_isSpherical k hγ.unit_end _)
    (scalarDim_reps_ne_zero hγ R 1) p q).trans ?_
  rw [← hdim]
  refine congrArg (_ * ·) (((traceDualOfIso k (Iso.refl ((R.obj l)ᘁ : C))).trace_right'
    (R.obj h) _).symm.trans (congrArg (scalarTraceForm k (R.obj h)) ?_))
  have hε : (traceDualOfIso k (Iso.refl ((R.obj l)ᘁ : C))).ε =
      ε_ (R.obj l) ((R.obj l)ᘁ : C) := by simp
  have hη : (traceDualOfIso k (Iso.refl ((R.obj l)ᘁ : C))).η' =
      η_ ((R.obj l)ᘁ : C) (R.obj l) := by
    change _ ≫ (𝟙 _) ▷ _ = _
    simp
  rw [hε, hη]
  dsimp only [slitVector, slitCovector]
  simp only [comp_whiskerRight, Category.assoc]

end Slit

/-- **The states at the middle of an arc** are dual bases of the morphisms between its colour and
the colour of the slit. -/
theorem exists_middleMaps (V : γ.GCentre) {hi lo : R.Label} {h l : R'.Label}
    (hh : D.label h = hi) (hl : D.label l = lo) (hl₁ : γ.component 1 (R'.obj l)) :
    letI := D.pairingOf hh
    letI := D.pairingOf hl
    ∃ (p : ℕ → (V ⟶ slitObj R hi lo)) (q : ℕ → (slitObj R hi lo ⟶ V)),
      (∀ n, rightMate (R'.obj h) (R.obj hi) (R'.obj l ⊗ V.1) ((V.1ᘁ : C) ⊗ R.obj lo)
        (vec k (R'.obj h) (V.1 ⊗ R'.obj l) n ≫ (V.2.β (R'.obj l) hl₁).hom) =
          slitCovector R (q n) (V.1ᘁ : C)) ∧
      (∀ n, rightMate (R'.obj l ⊗ V.1) ((V.1ᘁ : C) ⊗ R.obj lo) (R'.obj h) (R.obj hi)
        ((V.2.β (R'.obj l) hl₁).inv ≫ covec k (R'.obj h) (V.1 ⊗ R'.obj l) n) =
          slitVector R hγ (p n) (V.1ᘁ : C)) ∧
      Submodule.span k (Set.range fun n : Fin (Module.finrank k (R'.obj h ⟶ V.1 ⊗ R'.obj l)) =>
        p n) = ⊤ ∧
      ∀ m n, m < Module.finrank k (R'.obj h ⟶ V.1 ⊗ R'.obj l) →
        n < Module.finrank k (R'.obj h ⟶ V.1 ⊗ R'.obj l) →
          sphericalTrace k V.1 (p m ≫ q n).f = if m = n then categoryDim k (R.S 1) else 0 := by
  let _ := D.pairingOf hh
  let _ := D.pairingOf hl
  set β := V.2.β (R'.obj l) hl₁
  choose q hq using fun n => (bijective_slitCovector (R := R) (V := V) (h := hi) (l := lo)
    (V.1ᘁ : C)).2 (rightMate (R'.obj h) (R.obj hi) (R'.obj l ⊗ V.1) ((V.1ᘁ : C) ⊗ R.obj lo)
      (vec k (R'.obj h) (V.1 ⊗ R'.obj l) n ≫ β.hom))
  choose p hp using fun n => (bijective_slitVector (R := R) hγ (V := V) (h := hi) (l := lo)
    (V.1ᘁ : C)).2 (rightMate (R'.obj l ⊗ V.1) ((V.1ᘁ : C) ⊗ R.obj lo) (R'.obj h) (R.obj hi)
      (β.inv ≫ covec k (R'.obj h) (V.1 ⊗ R'.obj l) n))
  refine ⟨p, q, fun n => (hq n).symm, fun n => (hp n).symm, eq_top_iff.2 fun P _ => ?_,
    fun m n hm hn => ?_⟩
  · let L : (V ⟶ slitObj R hi lo) →ₗ[k] (R.obj hi ⟶ (V.1ᘁ : C) ⊗ R.obj lo) :=
      { toFun p := slitVector R hγ p (V.1ᘁ : C)
        map_add' := slitVector_add hγ (V.1ᘁ : C)
        map_smul' := slitVector_smul hγ (V.1ᘁ : C) }
    let M : (V.1 ⊗ R'.obj l ⟶ R'.obj h) →ₗ[k] (R.obj hi ⟶ (V.1ᘁ : C) ⊗ R.obj lo) :=
      { toFun g := rightMate (R'.obj l ⊗ V.1) ((V.1ᘁ : C) ⊗ R.obj lo) (R'.obj h) (R.obj hi)
          (β.inv ≫ g)
        map_add' g g' := by rw [Preadditive.comp_add, rightMate_add]
        map_smul' c g := by rw [Linear.comp_smul, rightMate_smul]; rfl }
    let e := rightMateEquiv (R'.obj l ⊗ V.1) ((V.1ᘁ : C) ⊗ R.obj lo) (R'.obj h) (R.obj hi)
    obtain ⟨g, hg⟩ : ∃ g, M g = L P := ⟨β.hom ≫ e.symm (L P),
      (congrArg e (Iso.inv_hom_id_assoc β _)).trans (e.apply_symm_apply (L P))⟩
    have hL : ∀ n, L (p n) = M (covec k (R'.obj h) (V.1 ⊗ R'.obj l) n) := hp
    have hP : P = ∑ n : Fin (Module.finrank k (R'.obj h ⟶ V.1 ⊗ R'.obj l)),
        sphericalTrace k (R'.obj h) (vec k (R'.obj h) (V.1 ⊗ R'.obj l) n ≫ g) • p n := by
      refine (bijective_slitVector hγ (V.1ᘁ : C)).1 (show L P = L _ from ?_)
      rw [← hg, map_sum]
      conv_lhs => rw [← FurtherTheory.GraphHQFT.sum_trace_vec (k := k) hγ.isNonDegenerate g,
        map_sum]
      simp only [map_smul, hL]
    rw [hP]
    exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  · rw [_root_.StateSum.sphericalTrace_eq_scalarTraceForm]
    refine (scalarTraceForm_comp_slit hγ (V.1ᘁ : C) (p m) (q n)).trans ?_
    have h₁ : slitVector R hγ (p m) (V.1ᘁ : C) ≫ slitCovector R (q n) (V.1ᘁ : C) =
        rightMate (R'.obj h) (R.obj hi) (R'.obj h) (R.obj hi)
          (vec k (R'.obj h) (V.1 ⊗ R'.obj l) n ≫ covec k (R'.obj h) (V.1 ⊗ R'.obj l) m) := by
      refine (congrArg₂ (· ≫ ·) (hp m) (hq n)).trans ((rightMate_comp _ _).symm.trans ?_)
      rw [Category.assoc, Iso.hom_inv_id_assoc]
    rw [h₁, scalarTraceForm_rightMate, ← _root_.StateSum.sphericalTrace_eq_scalarTraceForm,
      FurtherTheory.GraphHQFT.sphericalTrace_vec_covec hγ.isNonDegenerate _ _ hn hm]
    simp [eq_comm]

/-- The states at the middle of an arc, for all labels there. -/
theorem exists_middleMaps_label (V : γ.GCentre) (hi lo : R.Label) :
    ∃ (p : ℕ → (V ⟶ slitObj R hi lo)) (q : ℕ → (slitObj R hi lo ⟶ V)),
      (∀ {a b : R'.Label} (ha : D.label a = hi) (hb : D.label b = lo)
        (hb₁ : γ.component 1 (R'.obj b)) n, letI := D.pairingOf ha; letI := D.pairingOf hb
        rightMate (R'.obj a) (R.obj hi) (R'.obj b ⊗ V.1) ((V.1ᘁ : C) ⊗ R.obj lo)
          (vec k (R'.obj a) (V.1 ⊗ R'.obj b) n ≫ (V.2.β (R'.obj b) hb₁).hom) =
            slitCovector R (q n) (V.1ᘁ : C)) ∧
      (∀ {a b : R'.Label} (ha : D.label a = hi) (hb : D.label b = lo)
        (hb₁ : γ.component 1 (R'.obj b)) n, letI := D.pairingOf ha; letI := D.pairingOf hb
        rightMate (R'.obj b ⊗ V.1) ((V.1ᘁ : C) ⊗ R.obj lo) (R'.obj a) (R.obj hi)
          ((V.2.β (R'.obj b) hb₁).inv ≫ covec k (R'.obj a) (V.1 ⊗ R'.obj b) n) =
            slitVector R hγ (p n) (V.1ᘁ : C)) ∧
      (lo.1 = 1 → Submodule.span k (Set.range fun n : Fin (Module.finrank k
        (R'.obj (D.label.symm hi) ⟶ V.1 ⊗ R'.obj (D.label.symm lo))) => p n) = ⊤) ∧
      (lo.1 = 1 → ∀ m n, m < Module.finrank k
        (R'.obj (D.label.symm hi) ⟶ V.1 ⊗ R'.obj (D.label.symm lo)) → n < Module.finrank k
          (R'.obj (D.label.symm hi) ⟶ V.1 ⊗ R'.obj (D.label.symm lo)) →
            sphericalTrace k V.1 (p m ≫ q n).f = if m = n then categoryDim k (R.S 1) else 0) := by
  obtain ⟨a, rfl⟩ := D.label.surjective hi
  obtain ⟨b, rfl⟩ := D.label.surjective lo
  have hb₀ : (D.label b).1 = 1 ↔ γ.component 1 (R'.obj b) := by
    rw [D.label_fst, inv_eq_one, R'.component_obj_iff]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  by_cases hb₁ : γ.component 1 (R'.obj b)
  · obtain ⟨p, q, h₁, h₂, h₃, h₄⟩ := exists_middleMaps D hγ V rfl rfl hb₁ (h := a)
    refine ⟨p, q, fun {a' b'} ha hb _ n => ?_, fun {a' b'} ha hb _ n => ?_, fun _ => h₃, fun _ => h₄⟩
    · obtain rfl := D.label.injective ha
      obtain rfl := D.label.injective hb
      exact h₁ n
    · obtain rfl := D.label.injective ha
      obtain rfl := D.label.injective hb
      exact h₂ n
  · refine ⟨0, 0, fun {a' b'} _ hb h => ?_, fun {a' b'} _ hb h => ?_, fun h => ?_, fun h => ?_⟩
    · exact (hb₁ (D.label.injective hb ▸ h)).elim
    · exact (hb₁ (D.label.injective hb ▸ h)).elim
    · exact (hb₁ (hb₀.1 h)).elim
    · exact (hb₁ (hb₀.1 h)).elim

end FurtherTheorems.GraphHQFT

end
