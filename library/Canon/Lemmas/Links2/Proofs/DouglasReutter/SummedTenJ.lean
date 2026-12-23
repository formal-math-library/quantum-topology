import Canon.Lemmas.Links2.DouglasReutter.TenJ
import Canon.Published2.DouglasReutter.SummedTenJ

/-!
# The long sum and the summed normalized 10j symbols

The proof that the state sum of Douglas and Reutter is an invariant contracts the positive and the
negative 10j symbol of a 4-simplex along the long side of the pentagon, with the weights of the
state sum.  For labels in a simplicial skeleton these sums are the coefficients of the official
negative summed normalized 10j symbol followed by the positive one.

## Main results

* `Published2.Links.DouglasReutter.longSum_eq`: the sums as coefficients.
* `Published2.Links.DouglasReutter.summedPos_comp_summedNeg_eq_id_iff`: the cancellation in the
  proof says that the official composite is the identity. -/

open CategoryTheory Bicategory SemistrictMonoidal
open _root_.DouglasReutter _root_.DouglasReutter.SimplexLabel
open Published2.DouglasReutter (summedPos summedNeg)
open Published2.DouglasReutter.TenJ
open scoped DirectSum TensorProduct

universe w' w v u

namespace Published2.Links.DouglasReutter

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  {M : SemistrictMonoidal B} {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P) {ω : Skeleton M}
  {σ : SimplexLabel M 4} (hσ : σ.IsIn ω)

set_option maxHeartbeats 800000 in
-- the unifier compares nested tensor spaces of the two factors
open scoped Classical in
/-- **The long sum.**  For labels in a simplicial skeleton, the sum `DouglasReutter.Moves.longSum`
of the proof is a coefficient of the official map `summedNeg` followed by `summedPos`, divided by
the dimension of the label `[024]`. -/
theorem longSum_eq (g g' : σ.ShortLabel ω)
    (a₁ : SignHom true (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4)) (assocRight M (σ.tri 2 3 4) g.1))
    (a₃ : SignHom true (assocLeft M (σ.tri 0 1 2) g.1) (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4)))
    (b₁ : SignHom false (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4))
      (assocRight M (σ.tri 2 3 4) g'.1))
    (b₃ : SignHom false (assocLeft M (σ.tri 0 1 2) g'.1)
      (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4))) :
    Moves.longSum h S (σ.tri 0 1 2) (σ.tri 0 2 3) (σ.tri 0 3 4) (σ.tri 0 1 4)
        (σ.tri 1 2 4) (σ.tri 2 3 4) g'.1 g.1 (objFamily ω h)
        (family₀₁₃ h hσ) (family₁₂₃ h hσ) (family₁₃₄ h hσ) b₃ b₁ a₃ a₁ =
      (h.dim S g'.1)⁻¹ * shortPairing σ ω h S false g' (DirectSum.component k _ _ g'
        (summedPos h S hσ (summedNeg h S hσ
          (DirectSum.lof k _ (σ.ShortSpace ω k true) g (a₁ ⊗ₜ[k] a₃))))) (b₁ ⊗ₜ[k] b₃) := by
  have : Finite ω.obj := (ω.finite_obj h).to_subtype
  have := fun A X Y => (ω.finite_hom h A X Y).to_subtype
  have := ω.simple_of_mem g'.2
  have hc := component_toModule_comp (A := σ.LongSpace ω k true) (C := σ.ShortSpace ω k true)
    (fun _ g => h.dim S g.1) (σ.zPos ω h S hσ)
    (fun _ l => h.dim S l.2.1.1 * h.dim S l.2.2.1.1 * h.dim S l.2.2.2.1 /
      h.simpleDim S ⟨l.1.1, ω.isSimple_of_mem l.1.2⟩) (σ.zNeg ω h S hσ) g g' (a₁ ⊗ₜ[k] a₃)
  exact ((congrArg ((h.dim S g'.1)⁻¹ * ·) ((congrArg (fun x =>
    shortPairing σ ω h S false g' x (b₁ ⊗ₜ[k] b₃)) hc).trans
      (shortPairing_finsum_zPos_zNeg h S hσ g g' a₁ a₃ b₁ b₃))).trans
        (inv_mul_cancel_left₀ (h.dim_ne_zero S g'.1) _)).symm

set_option maxHeartbeats 800000 in
-- the unifier compares nested tensor spaces of the two factors
open scoped Classical in
/-- **Cancellation.**  The official map `summedNeg` is a section of `summedPos` exactly when the
equations of `DouglasReutter.Moves.IsCancelling` hold for the labels of the skeleton. -/
theorem summedPos_comp_summedNeg_eq_id_iff :
    summedPos h S hσ ∘ₗ summedNeg h S hσ = LinearMap.id ↔
      ∀ (g' : σ.ShortLabel ω)
        (b₃ : assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4) ⟶ assocLeft M (σ.tri 0 1 2) g'.1)
        (b₁ : assocRight M (σ.tri 2 3 4) g'.1 ⟶ assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4)),
      (∀ (a₃ : assocLeft M (σ.tri 0 1 2) g'.1 ⟶ assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4))
          (a₁ : assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4) ⟶ assocRight M (σ.tri 2 3 4) g'.1),
        Moves.longSum h S (σ.tri 0 1 2) (σ.tri 0 2 3) (σ.tri 0 3 4) (σ.tri 0 1 4)
            (σ.tri 1 2 4) (σ.tri 2 3 4) g'.1 g'.1 (objFamily ω h)
            (family₀₁₃ h hσ) (family₁₂₃ h hσ) (family₁₃₄ h hσ) b₃ b₁ a₃ a₁ =
          (h.dim S g'.1)⁻¹ *
            (h.tracePairing S (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4))
                (assocLeft M (σ.tri 0 1 2) g'.1) b₃ a₃ *
              h.tracePairing S (assocRight M (σ.tri 2 3 4) g'.1)
                (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4)) b₁ a₁)) ∧
      ∀ g : σ.ShortLabel ω, g ≠ g' →
        ∀ (a₃ : assocLeft M (σ.tri 0 1 2) g.1 ⟶ assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4))
          (a₁ : assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4) ⟶ assocRight M (σ.tri 2 3 4) g.1),
        Moves.longSum h S (σ.tri 0 1 2) (σ.tri 0 2 3) (σ.tri 0 3 4) (σ.tri 0 1 4)
            (σ.tri 1 2 4) (σ.tri 2 3 4) g'.1 g.1 (objFamily ω h)
            (family₀₁₃ h hσ) (family₁₂₃ h hσ) (family₁₃₄ h hσ) b₃ b₁ a₃ a₁ = 0 := by
  have hself (g : σ.ShortLabel ω)
      (a₁ : SignHom true (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4)) (assocRight M (σ.tri 2 3 4) g.1))
      (a₃ : SignHom true (assocLeft M (σ.tri 0 1 2) g.1) (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4)))
      (b₁ : SignHom false (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4))
        (assocRight M (σ.tri 2 3 4) g.1))
      (b₃ : SignHom false (assocLeft M (σ.tri 0 1 2) g.1)
        (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4))) :=
    (congrArg (fun x => shortPairing σ ω h S false g x (b₁ ⊗ₜ[k] b₃))
      (DirectSum.component.lof_self (M := σ.ShortSpace ω k true) k g (a₁ ⊗ₜ[k] a₃))).trans
        ((shortPairing_tmul h S g a₁ a₃ b₁ b₃).trans (mul_comm _ _))
  have hne (g g' : σ.ShortLabel ω) (hg : g ≠ g') (x : σ.ShortSpace ω k true g)
      (y : σ.ShortSpace ω k false g') : shortPairing σ ω h S false g' (DirectSum.component k _ _ g'
        (DirectSum.lof k _ (σ.ShortSpace ω k true) g x)) y = 0 :=
    (congrArg (fun x => shortPairing σ ω h S false g' x y)
      ((DirectSum.component.of (M := σ.ShortSpace ω k true) k g' g x).trans (dif_neg hg))).trans
        (LinearMap.congr_fun (map_zero (shortPairing σ ω h S false g')) y)
  constructor
  · intro H g' b₃ b₁
    have hid (g : σ.ShortLabel ω) (x : σ.ShortSpace ω k true g) (y : σ.ShortSpace ω k false g') :=
      congrArg (fun z => (h.dim S g'.1)⁻¹ * shortPairing σ ω h S false g'
        (DirectSum.component k _ _ g' z) y)
        (LinearMap.congr_fun H (DirectSum.lof k _ (σ.ShortSpace ω k true) g x))
    refine ⟨fun a₃ a₁ => ?_, fun g hg a₃ a₁ => ?_⟩
    · exact (longSum_eq h S hσ g' g' a₁ a₃ b₁ b₃).trans ((hid g' _ _).trans
        (congrArg ((h.dim S g'.1)⁻¹ * ·) (hself g' a₁ a₃ b₁ b₃)))
    · exact (longSum_eq h S hσ g g' a₁ a₃ b₁ b₃).trans ((hid g _ _).trans
        ((congrArg ((h.dim S g'.1)⁻¹ * ·) (hne g g' hg _ _)).trans (mul_zero _)))
  · intro H
    refine DirectSum.linearMap_ext _ fun g => TensorProduct.ext' fun a₁ a₃ =>
      DirectSum.ext_component k fun g' => ext_shortPairing h S g' fun b₁ b₃ => ?_
    have := ω.simple_of_mem g'.2
    refine mul_left_cancel₀ (inv_ne_zero (h.dim_ne_zero S g'.1))
      ((longSum_eq h S hσ g g' a₁ a₃ b₁ b₃).symm.trans ?_)
    by_cases hg : g = g'
    · subst hg
      exact ((H g b₃ b₁).1 a₃ a₁).trans
        (congrArg ((h.dim S g.1)⁻¹ * ·) (hself g a₁ a₃ b₁ b₃)).symm
    · exact ((H g' b₃ b₁).2 g hg a₃ a₁).trans
        ((congrArg ((h.dim S g'.1)⁻¹ * ·) (hne g g' hg _ _)).trans (mul_zero _)).symm

open scoped Classical in
/-- In particular the cancellation of the proof, which is about all simple labels, gives the
official statement for every labelled 4-simplex. -/
theorem summedPos_comp_summedNeg_of_isCancelling (H : Moves.IsCancelling h S) :
    summedPos h S hσ ∘ₗ summedNeg h S hσ = LinearMap.id :=
  (summedPos_comp_summedNeg_eq_id_iff h S hσ).2 fun g' b₃ b₁ => by
    have hc := H (σ.obj 0 1 _).2 (σ.obj 1 2 _).2 (σ.obj 2 3 _).2 (σ.obj 3 4 _).2 (σ.obj 0 2 _).2
      (σ.obj 2 4 _).2 (σ.obj 0 3 _).2 (σ.obj 1 4 _).2 (σ.obj 0 4 _).2 (σ.tri 0 1 2)
      (σ.hom 0 1 2 _ _).2 (σ.tri 0 2 3) (σ.hom 0 2 3 _ _).2 (σ.tri 0 3 4) (σ.hom 0 3 4 _ _).2
      (σ.tri 0 1 4) (σ.hom 0 1 4 _ _).2 (σ.tri 1 2 4) (σ.hom 1 2 4 _ _).2 (σ.tri 2 3 4)
      (σ.hom 2 3 4 _ _).2 g'.1 (ω.simple_of_mem g'.2) (objFamily ω h) (family₀₁₃ h hσ)
      (family₁₂₃ h hσ) (family₁₃₄ h hσ) b₃ b₁
    exact ⟨hc.1, fun g hg => hc.2 g.1 (ω.simple_of_mem g.2) ⟨fun e => hg (Subtype.ext
      ((ω.existsUnique_hom g.1 (hσ.1 0 2 _) (hσ.1 2 4 _) (hσ.1 0 4 _) (ω.simple_of_mem g.2)).unique
        ⟨g.2, ⟨Iso.refl _⟩⟩ ⟨g'.2, ⟨e.symm⟩⟩))⟩⟩

end Published2.Links.DouglasReutter
