/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Complete
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Multilinear
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Strand
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Behind
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.StandardBasis

/-!
# The sum over a cone in front of an arc

The triangles in front of an arc have a common vertex.  The sum over a cone on them brings a new
face in front of the arc, behind which the colour of the arc may be another one.

## Main results

* `FurtherTheory.GraphHQFT.sum_covec_comp_vec`: an object is the sum of its simple parts.
* `FurtherTheory.GraphHQFT.sum_vec_comp_covec`: the bubble identity.
* `FurtherTheory.GraphHQFT.coneSum_arc`: the sum over the cone.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT TensorNetwork HQFT.StateSum
open FurtherTheorems.GraphHQFT (coneSum coneSum_multilinear coneWeight spokeDegree spokeRank cornerRank
  isLower)
open _root_.StateSum (tracePairing sphericalTrace scalarTraceForm exists_isDualPair_tracePairing
  scalarTraceForm_comp_comm scalarTraceForm_id)

universe w w' v v'' u u'

noncomputable section

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ)

/-- A sum over pairs of values. -/
theorem Fintype.sum_piFinset_bool [DecidableEq Bool] {N A : Type*} [AddCommMonoid A]
    (T : Bool → Finset N) (f : (Bool → N) → A) : ∑ r ∈ Fintype.piFinset T, f r =
      ∑ q ∈ T false, ∑ p ∈ T true, f fun e => bif e then p else q := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun r => (r false, r true)) (fun q e => bif e then q.2 else q.1)
    ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Fintype.mem_piFinset] at hr
    exact Finset.mem_product.2 ⟨hr _, hr _⟩
  · intro q hq
    simp only [Finset.mem_product] at hq
    simp only [Fintype.mem_piFinset]
    rintro (_ | _)
    exacts [hq.1, hq.2]
  · intro r _
    funext e
    cases e <;> rfl
  · intro q _
    rfl
  · intro r _
    refine congrArg f (funext fun e => ?_)
    cases e <;> rfl

section Bilinear

variable {k : Type*} [CommSemiring k] {M : Bool → Type*}

/-- A family with two members. -/
def boolPair (a : M true) (b : M false) : ∀ e, M e
  | true => a
  | false => b

theorem update_boolPair_true (a a' : M true) (b : M false) :
    Function.update (boolPair a b) true a' = boolPair a' b := by
  funext e
  cases e <;> simp [boolPair]

theorem update_boolPair_false (a : M true) (b b' : M false) :
    Function.update (boolPair a b) false b' = boolPair a b' := by
  funext e
  cases e <;> simp [boolPair]

/-- A multilinear function of two variables. -/
def MultilinearMap.toBilinear [∀ e, AddCommMonoid (M e)] [∀ e, Module k (M e)]
    (Θ : MultilinearMap k M k) : M true →ₗ[k] M false →ₗ[k] k :=
  LinearMap.mk₂ k (fun a b => Θ (boolPair a b))
    (fun a a' b => by simpa only [update_boolPair_true] using
      Θ.map_update_add (boolPair a b) true a a')
    (fun c a b => by simpa only [update_boolPair_true] using
      Θ.map_update_smul (boolPair a b) true c a)
    (fun a b b' => by simpa only [update_boolPair_false] using
      Θ.map_update_add (boolPair a b) false b b')
    (fun c a b => by simpa only [update_boolPair_false] using
      Θ.map_update_smul (boolPair a b) false c b)

theorem MultilinearMap.toBilinear_apply [∀ e, AddCommMonoid (M e)] [∀ e, Module k (M e)]
    (Θ : MultilinearMap k M k) (f : ∀ e, M e) : Θ.toBilinear (f true) (f false) = Θ f := by
  refine congrArg Θ (funext fun e => ?_)
  cases e <;> rfl

end Bilinear

namespace FurtherTheory.GraphHQFT

/-- The standard vectors and covectors are dual. -/
theorem isDualPair_vec (hγ : γ.IsGFusion k) (X Y : C) :
    IsDualPair (tracePairing (sphericalTrace k) X Y)
    (fun n : Fin (Module.finrank k (X ⟶ Y)) => vec k X Y n) fun n => covec k X Y n :=
  ⟨sum_trace_covec hγ.isNonDegenerate, sum_trace_vec hγ.isNonDegenerate⟩

/-- **An object is the sum of its simple parts**, in the standard vectors. -/
theorem sum_covec_comp_vec (hγ : γ.IsGFusion k) {a : G} {Y : C} (hY : γ.component a Y) :
    ∑ j ∈ R.labelsOfDegree a, R.weight j • ∑ n ∈ Finset.range (Module.finrank k (R.obj j ⟶ Y)),
      covec k (R.obj j) Y n ≫ vec k (R.obj j) Y n = 𝟙 Y := by
  obtain ⟨n, c, hc⟩ := R.covers a Y hY
  have key := _root_.StateSum.sum_tr_id_smul_sum_comp_of_cover (sphericalTrace k)
    (S := R.obj) (R.labelsOfDegree a) (fun j _ => R.isLabelFamily.exists_smul_id_eq j)
    (fun i _ j _ hij => R.isLabelFamily.eq_zero i j hij) Y
    ⟨n, fun m => ⟨⟨(c m).1.1, R.mem_labelsOfDegree.2 (c m).1.2⟩, (c m).2⟩, hc⟩
    (fun b (i : Fin (Module.finrank k (R.obj b ⟶ Y))) => vec k (R.obj b) Y i)
    (fun b i => covec k (R.obj b) Y i) fun b _ => isDualPair_vec hγ _ _
  simp only [Finset.sum_range]
  exact key

theorem weight_ne_zero (hγ : γ.IsGFusion k) (j : R.Label) : R.weight j ≠ 0 := by
  rw [R.weight_eq_scalarTraceForm]
  exact _root_.StateSum.Graded.tr_id_ne_zero R.isLabelFamily hγ j

/-- The dimension of an object is the sum of those of its simple parts. -/
theorem trace_id_eq_sum (hγ : γ.IsGFusion k) {a : G} {Y : C} (hY : γ.component a Y) :
    sphericalTrace k Y (𝟙 Y) =
      ∑ j ∈ R.labelsOfDegree a, R.weight j * (Module.finrank k (Y ⟶ R.obj j) : k) := by
  conv_lhs => rw [← sum_covec_comp_vec R hγ hY]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  have h := isDualPair_vec hγ (R.obj j) Y
  have h' : IsDualPair (tracePairing (sphericalTrace k) (R.obj j) Y).flip
      (fun i : Fin (Module.finrank k (R.obj j ⟶ Y)) => covec k (R.obj j) Y i)
      fun i => vec k (R.obj j) Y i := ⟨h.2, h.1⟩
  rw [← h'.sum_pairing_eq_finrank, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.StateSum.sphericalTrace_eq_scalarTraceForm]
  exact scalarTraceForm_comp_comm k _ _

/-- **The bubble identity.** -/
theorem sum_vec_comp_covec (hγ : γ.IsGFusion k) (i l : R.Label) :
    ∑ j ∈ R.labelsOfDegree (i.1⁻¹ * l.1), R.weight j • ∑ n ∈ Finset.range (R.rank i l j),
      vec k (R.obj l) (R.obj i ⊗ R.obj j) n ≫ covec k (R.obj l) (R.obj i ⊗ R.obj j) n =
        R.weight i • 𝟙 (R.obj l) := by
  have hY : γ.component (i.1⁻¹ * l.1) (((R.obj i)ᘁ : C) ⊗ R.obj l) :=
    γ.tensor_mem (γ.of_exactPairing_right (R.obj i) _ (R.isLabelFamily.mem i))
      (R.isLabelFamily.mem l)
  have h₁ : ∀ j, ∑ n ∈ Finset.range (R.rank i l j),
      vec k (R.obj l) (R.obj i ⊗ R.obj j) n ≫ covec k (R.obj l) (R.obj i ⊗ R.obj j) n =
      ((R.weight l)⁻¹ * (R.rank i l j : k)) • 𝟙 (R.obj l) := fun j => by
    obtain ⟨c, hc⟩ := R.isLabelFamily.exists_smul_id_eq l (∑ n ∈ Finset.range (R.rank i l j),
      vec k (R.obj l) (R.obj i ⊗ R.obj j) n ≫ covec k (R.obj l) (R.obj i ⊗ R.obj j) n)
    have h₀ : ∀ n ∈ Finset.range (R.rank i l j), sphericalTrace k (R.obj l) (vec k (R.obj l)
        (R.obj i ⊗ R.obj j) n ≫ covec k (R.obj l) (R.obj i ⊗ R.obj j) n) = 1 := fun n hn =>
      (sphericalTrace_vec_covec hγ.isNonDegenerate _ _ (Finset.mem_range.1 hn)
        (Finset.mem_range.1 hn)).trans (if_pos rfl)
    have h' := congrArg (sphericalTrace k (R.obj l)) hc
    rw [map_smul, map_sum, smul_eq_mul, Finset.sum_congr rfl h₀, Finset.sum_const,
      Finset.card_range, nsmul_one] at h'
    have h'' : c * R.weight l = (R.rank i l j : k) := h'
    rw [← hc, ← h'', mul_comm, mul_assoc, mul_inv_cancel₀ (weight_ne_zero R hγ l), mul_one]
  have h₂ := trace_id_eq_sum R hγ hY
  have h₃ : ∀ j, Module.finrank k (((R.obj i)ᘁ : C) ⊗ R.obj l ⟶ R.obj j) = R.rank i l j := fun j =>
    (Semisimple.tensorLeftHomLinearEquiv (k := k) (R.obj l) (R.obj i)
      ((R.obj i)ᘁ : C) (R.obj j)).finrank_eq
  simp only [h₃] at h₂
  simp only [h₁, smul_smul, ← Finset.sum_smul]
  refine congrArg (· • 𝟙 (R.obj l)) ?_
  trans (R.weight l)⁻¹ * ∑ j ∈ R.labelsOfDegree (i.1⁻¹ * l.1), R.weight j * (R.rank i l j : k)
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [← h₂, _root_.StateSum.sphericalTrace_eq_scalarTraceForm,
      scalarTraceForm_id k hγ.unit_end, PivotalCategoryB.scalarDim_tensor k hγ.unit_end,
      PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hγ.unit_end,
      ← scalarTraceForm_id k hγ.unit_end, ← scalarTraceForm_id k hγ.unit_end,
      ← R.weight_eq_scalarTraceForm, ← R.weight_eq_scalarTraceForm, mul_comm, mul_assoc,
      mul_inv_cancel₀ (weight_ne_zero R hγ l), mul_one]

variable {R} (hγ : γ.IsGFusion k)
  (hB : ∀ a b c n, R.B a b c n = vec k (R.obj b) (R.obj a ⊗ R.obj c) n)
  (hB' : ∀ a b c n, R.B' a b c n = covec k (R.obj b) (R.obj a ⊗ R.obj c) n)

include hγ hB hB' in
/-- **The sum over the label of an edge in front of a strand**, and over the states of the triangles
at this edge. -/
theorem sum_edge {A J D E L L' M M' : R.Label} {U V V' : C} (κ' : ∀ j, R.obj j ⊗ V' ⟶ U ⊗ R.obj j)
    (θ : R.obj J ⊗ V' ⟶ V ⊗ R.obj J) (κ : R.obj A ⊗ V ⟶ U ⊗ R.obj A)
    (hκ : ∀ j ∈ R.labelsOfDegree (A.1 * J.1), ∀ b : R.obj j ⟶ R.obj A ⊗ R.obj J,
      κ' j ≫ U ◁ b = b ▷ V' ≫ (α_ _ _ V').hom ≫ R.obj A ◁ θ ≫
      (α_ _ V _).inv ≫ κ ▷ R.obj J ≫ (α_ U _ _).hom) (y : R.obj L' ⟶ V' ⊗ R.obj M')
    (s s' u u' : ℕ) :
    ∑ j ∈ R.labelsOfDegree (A.1 * J.1), R.weight j • ∑ t ∈ Finset.range (R.rank A j J),
      ∑ p ∈ Finset.range (R.rank j D L'), ∑ q ∈ Finset.range (R.rank j E M'),
        (R.gp L' L J A j D t s p u * R.gn M' M J A j E t s' q u') •
          passBetween (vec k (R.obj D) (R.obj j ⊗ R.obj L') p) y (κ' j)
            (covec k (R.obj E) (R.obj j ⊗ R.obj M') q) =
      passBetween (vec k (R.obj D) (R.obj A ⊗ R.obj L) s)
        (passBetween (vec k (R.obj L) (R.obj J ⊗ R.obj L') u) y θ
          (covec k (R.obj M) (R.obj J ⊗ R.obj M') u')) κ
        (covec k (R.obj E) (R.obj A ⊗ R.obj M) s') := by
  have h := sum_passBetween (sphericalTrace k) (R.labelsOfDegree (A.1 * J.1)) (S := R.obj)
    (fun j (i : Fin (R.rank A j J)) => vec k (R.obj j) (R.obj A ⊗ R.obj J) i)
    (fun j i => covec k (R.obj j) (R.obj A ⊗ R.obj J) i) (by
      have := sum_covec_comp_vec R hγ (γ.tensor_mem (R.isLabelFamily.mem A) (R.isLabelFamily.mem J))
      simp only [Finset.sum_range] at this
      exact this)
    (fun j (i : Fin (R.rank j D L')) => vec k (R.obj D) (R.obj j ⊗ R.obj L') i)
    (fun j i => covec k (R.obj D) (R.obj j ⊗ R.obj L') i) (fun j _ => isDualPair_vec hγ _ _)
    (fun j (i : Fin (R.rank j E M')) => vec k (R.obj E) (R.obj j ⊗ R.obj M') i)
    (fun j i => covec k (R.obj E) (R.obj j ⊗ R.obj M') i) (fun j _ => isDualPair_vec hγ _ _)
    κ' θ κ (fun j hj i => hκ j hj _)
    (vec k (R.obj D) (R.obj A ⊗ R.obj L) s) (vec k (R.obj L) (R.obj J ⊗ R.obj L') u) y
    (covec k (R.obj M) (R.obj J ⊗ R.obj M') u') (covec k (R.obj E) (R.obj A ⊗ R.obj M) s')
  simp only [Finset.sum_range]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun j _ => congrArg _ (Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => congrArg (· • _) ?_)
  simp only [Reps.gp, Reps.gn, hB, hB']
  rfl

omit [IsAdditiveSpherical k C] in
/-- The contraction of vectors and dual vectors with a morphism. -/
def contract (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k) {X Y : C} (x : Y ⟶ X) :
    TensorProduct k (X ⟶ Y) (Y ⟶ X) →ₗ[k] (Y ⟶ X) :=
  TensorProduct.lift ((LinearMap.lsmul k (Y ⟶ X)).comp ((tracePairing tr X Y).flip x))

include hγ in
/-- A bilinear function of vectors that are dual to each other up to a factor. -/
theorem lift_eq_of_contract {X Y : C} {z : TensorProduct k (X ⟶ Y) (Y ⟶ X)} {c : k}
    (h : ∀ x, contract (sphericalTrace k) x z = c • x) (B : (X ⟶ Y) →ₗ[k] (Y ⟶ X) →ₗ[k] k) :
    TensorProduct.lift B z =
      c * ∑ n ∈ Finset.range (Module.finrank k (X ⟶ Y)), B (vec k X Y n) (covec k X Y n) := by
  have key : ∀ z, TensorProduct.lift B z = ∑ n ∈ Finset.range (Module.finrank k (X ⟶ Y)),
      B (vec k X Y n) (contract (sphericalTrace k) (covec k X Y n) z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul v w =>
      conv_lhs => rw [← sum_vec (k := k) (C := C) hγ.isNonDegenerate v]
      simp [contract, _root_.StateSum.tracePairing_apply]
    | add z z' hz hz' => simp only [map_add, hz, hz', Finset.sum_add_distrib]
  rw [key, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [h, map_smul, smul_eq_mul]

section Sides

variable {D : Type u'} [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D]
  [PivotalCategoryB D] {F : D ⥤ C} [F.Monoidal] {V W : D}

include hγ in
/-- **The sum over the labels at both sides of an arc** in its middle. -/
theorem sum_sides {J L M : R.Label} {d : G} (hW : γ.component d (F.obj W))
    (hL : J.1⁻¹ * L.1 = d * (J.1⁻¹ * M.1)) (θ : R.obj J ⊗ F.obj W ≅ F.obj V ⊗ R.obj J)
    (θ' : R.obj J ⊗ F.obj (Wᘁ : D) ⟶ F.obj (Vᘁ : D) ⊗ R.obj J)
    (hθ : R.obj J ◁ cup F W ≫ (α_ _ _ _).inv ≫ θ' ▷ F.obj W ≫ (α_ _ _ _).hom ≫
      F.obj (Vᘁ : D) ◁ θ.hom = (ρ_ _).hom ≫ (λ_ _).inv ≫ cup F V ▷ R.obj J ≫ (α_ _ _ _).hom)
    (B : (R.obj L ⟶ F.obj V ⊗ R.obj M) →ₗ[k] (R.obj M ⟶ F.obj (Vᘁ : D) ⊗ R.obj L) →ₗ[k] k) :
    ∑ M' ∈ R.labelsOfDegree (J.1⁻¹ * M.1), R.weight M' * ∑ n ∈ Finset.range (R.rank J M M'),
      ∑ L' ∈ R.labelsOfDegree (J.1⁻¹ * L.1), R.weight L' * ∑ a ∈ Finset.range (R.rank J L L'),
        ∑ m ∈ Finset.range (Module.finrank k (R.obj L' ⟶ F.obj W ⊗ R.obj M')),
          B (passBetween (vec k (R.obj L) (R.obj J ⊗ R.obj L') a)
              (fromMiddle k F W m (R.obj L') (R.obj M') true) θ.hom
              (covec k (R.obj M) (R.obj J ⊗ R.obj M') n))
            (passBetween (vec k (R.obj M) (R.obj J ⊗ R.obj M') n)
              (fromMiddle k F W m (R.obj M') (R.obj L') false) θ'
              (covec k (R.obj L) (R.obj J ⊗ R.obj L') a)) =
      R.weight J * ∑ m ∈ Finset.range (Module.finrank k (R.obj L ⟶ F.obj V ⊗ R.obj M)),
        B (fromMiddle k F V m (R.obj L) (R.obj M) true)
          (fromMiddle k F V m (R.obj M) (R.obj L) false) := by
  let T : (F.obj V ⊗ R.obj M ⟶ R.obj L) →ₗ[k] (R.obj M ⟶ F.obj (Vᘁ : D) ⊗ R.obj L) :=
    { toFun := turnRound (cup F V)
      map_add' := fun _ _ => by simp [turnRound]
      map_smul' := fun _ _ => by simp [turnRound] }
  have h₁ := fun (M' L' : R.Label) n a m => turnRound_passBetween (cup F V) (cup F W) θ θ' hθ
    (vec k (R.obj M) (R.obj J ⊗ R.obj M') n) (covec k (R.obj L') (F.obj W ⊗ R.obj M') m)
    (covec k (R.obj L) (R.obj J ⊗ R.obj L') a)
  have h₂ := sum_middle (sphericalTrace k) (R.labelsOfDegree (J.1⁻¹ * L.1))
    (R.labelsOfDegree (J.1⁻¹ * M.1)) (S := R.obj) θ
    (fun i (a : Fin (R.rank J L i)) => vec k (R.obj L) (R.obj J ⊗ R.obj i) a)
    (fun i a => covec k (R.obj L) (R.obj J ⊗ R.obj i) a) (fun i _ => isDualPair_vec hγ _ _)
    (fun j (n : Fin (R.rank J M j)) => vec k (R.obj M) (R.obj J ⊗ R.obj j) n)
    (fun j n => covec k (R.obj M) (R.obj J ⊗ R.obj j) n) (R.weight J) (by
      have := sum_vec_comp_covec R hγ J M
      simp only [Finset.sum_range] at this
      exact this)
    (fun i j (m : Fin (Module.finrank k (R.obj i ⟶ F.obj W ⊗ R.obj j))) =>
      vec k (R.obj i) (F.obj W ⊗ R.obj j) m)
    (fun i j m => covec k (R.obj i) (F.obj W ⊗ R.obj j) m) (fun j hj => by
      have := sum_covec_comp_vec R hγ (γ.tensor_mem hW (R.isLabelFamily.mem j))
      rw [← R.mem_labelsOfDegree.1 hj] at hL
      simp only [Finset.sum_range] at this
      rw [hL]
      exact this)
  have h₃ := lift_eq_of_contract hγ (X := R.obj L) (Y := F.obj V ⊗ R.obj M) (c := R.weight J)
    (z := ∑ j ∈ R.labelsOfDegree (J.1⁻¹ * M.1), R.weight j • ∑ n : Fin (R.rank J M j),
      ∑ i ∈ R.labelsOfDegree (J.1⁻¹ * L.1), R.weight i • ∑ a : Fin (R.rank J L i),
        ∑ m : Fin (Module.finrank k (R.obj i ⟶ F.obj W ⊗ R.obj j)), TensorProduct.tmul k
          (passBetween (vec k (R.obj L) (R.obj J ⊗ R.obj i) a)
            (vec k (R.obj i) (F.obj W ⊗ R.obj j) m) θ.hom (covec k (R.obj M) (R.obj J ⊗ R.obj j) n))
          (F.obj V ◁ vec k (R.obj M) (R.obj J ⊗ R.obj j) n ≫ (α_ _ _ _).inv ≫ θ.inv ▷ R.obj j ≫
            (α_ _ _ _).hom ≫ R.obj J ◁ covec k (R.obj i) (F.obj W ⊗ R.obj j) m ≫
              covec k (R.obj L) (R.obj J ⊗ R.obj i) a)) (fun x => by
      refine Eq.trans ?_ (h₂ x)
      simp only [map_sum, map_smul, contract, TensorProduct.lift.tmul]
      rfl) (B.compl₂ T)
  refine Eq.trans ?_ h₃
  simp only [map_sum, map_smul, TensorProduct.lift.tmul, smul_eq_mul, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => congrArg _ (Finset.sum_congr rfl fun n _ =>
    Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun m _ => congrArg (B _) ?_))
  exact h₁ j i n a m

include hγ hB hB' in
/-- **The sum over a cone in front of an arc.** -/
theorem coneSum_arc {g dV dW : G} {A N : Bool → R.Label} {y : Bool × Bool → R.Label}
    (s : Bool × Bool → ℕ) {U : Bool → C} (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hV : γ.component dV (F.obj V))
    (hW : γ.component dW (F.obj W)) (hd : g * dW = dV * g)
    (θ : ∀ J ∈ R.labelsOfDegree g, ∀ e, R.obj J ⊗ F.obj (signed (e != false) W) ≅
      F.obj (signed (e != false) V) ⊗ R.obj J)
    (hθ : ∀ J hJ, R.obj J ◁ cup F W ≫ (α_ _ _ _).inv ≫ (θ J hJ false).hom ▷ F.obj W ≫
      (α_ _ _ _).hom ≫ F.obj (Vᘁ : D) ◁ (θ J hJ true).hom =
        (ρ_ _).hom ≫ (λ_ _).inv ≫ cup F V ▷ R.obj J ≫ (α_ _ _ _).hom)
    (κ : ∀ e, R.obj (A e) ⊗ F.obj (signed (e != false) V) ⟶ U e ⊗ R.obj (A e))
    (κ' : ∀ e j, R.obj j ⊗ F.obj (signed (e != false) W) ⟶ U e ⊗ R.obj j)
    (hκ : ∀ e, ∀ J hJ, ∀ j ∈ R.labelsOfDegree ((A e).1 * J.1),
      ∀ b : R.obj j ⟶ R.obj (A e) ⊗ R.obj J, κ' e j ≫ U e ◁ b = b ▷ _ ≫ (α_ _ _ _).hom ≫
        R.obj (A e) ◁ (θ J hJ e).hom ≫ (α_ _ _ _).inv ≫ κ e ▷ R.obj J ≫ (α_ _ _ _).hom)
    (Θ : MultilinearMap k (fun e => R.obj (y (e, true)) ⟶ U e ⊗ R.obj (y (e, false))) k) :
    coneSum R 1 false Prod.snd Prod.fst (fun i => i.2 == i.1) g y A N s (fun μ ν r =>
        ∑ m ∈ Finset.range (Module.finrank k (R.obj (ν true) ⟶ F.obj W ⊗ R.obj (ν false))),
          Θ fun e => passBetween
            (vec k (R.obj (y (e, true))) (R.obj (μ e) ⊗ R.obj (ν e)) (r (e, true)))
            (fromMiddle k F W m (R.obj (ν e)) (R.obj (ν !e)) e) (κ' e (μ e))
            (covec k (R.obj (y (e, false))) (R.obj (μ e) ⊗ R.obj (ν !e)) (r (e, false)))) =
      ∑ m ∈ Finset.range (Module.finrank k (R.obj (N true) ⟶ F.obj V ⊗ R.obj (N false))),
        Θ fun e => passBetween
          (vec k (R.obj (y (e, true))) (R.obj (A e) ⊗ R.obj (N e)) (s (e, true)))
          (fromMiddle k F V m (R.obj (N e)) (R.obj (N !e)) e) (κ e)
          (covec k (R.obj (y (e, false))) (R.obj (A e) ⊗ R.obj (N !e)) (s (e, false))) := by
  have h₁ := coneSum_multilinear R 1 false (fun i : Bool × Bool => i.2 == i.1) g y A N s
    (M := fun _ e => ℕ → (R.obj (y (e, true)) ⟶ U e ⊗ R.obj (y (e, false))))
    (fun ν => ∑ m ∈ Finset.range (Module.finrank k (R.obj (ν true) ⟶ F.obj W ⊗ R.obj (ν false))),
      Θ.compLinearMap fun e => LinearMap.proj m)
    fun ν e j p q m => passBetween (vec k (R.obj (y (e, true))) (R.obj j ⊗ R.obj (ν e)) p)
      (fromMiddle k F W m (R.obj (ν e)) (R.obj (ν !e)) e) (κ' e j)
      (covec k (R.obj (y (e, false))) (R.obj j ⊗ R.obj (ν !e)) q)
  simp only [_root_.sum_apply, MultilinearMap.compLinearMap_apply, LinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply] at h₁
  have h₂ : ∀ J hJ (ν : Bool → R.Label) (u : Bool → ℕ) (m : ℕ) (e : Bool),
      ∑ j ∈ R.labelsOfDegree (spokeDegree (isLower 1).1 false J.1 (A e).1), R.weight j •
        ∑ t ∈ Finset.range (spokeRank R (isLower 1).1 false J (A e) j),
        ∑ p ∈ Finset.range (cornerRank R 1 (y (e, true)) j (ν (true == e))),
        ∑ q ∈ Finset.range (cornerRank R 1 (y (e, false)) j (ν (false == e))),
          (coneWeight R.gp 1 false J (y (e, true)) (A e) (N (true == e)) j (ν (true == e)) t
            (u (true == e)) (s (e, true)) p *
          coneWeight R.gn 1 false J (y (e, false)) (A e) (N (false == e)) j (ν (false == e)) t
            (u (false == e)) (s (e, false)) q) •
          passBetween (vec k (R.obj (y (e, true))) (R.obj j ⊗ R.obj (ν e)) p)
            (fromMiddle k F W m (R.obj (ν e)) (R.obj (ν !e)) e) (κ' e j)
            (covec k (R.obj (y (e, false))) (R.obj j ⊗ R.obj (ν !e)) q) =
      passBetween (vec k (R.obj (y (e, true))) (R.obj (A e) ⊗ R.obj (N e)) (s (e, true)))
        (passBetween (vec k (R.obj (N e)) (R.obj J ⊗ R.obj (ν e)) (u e))
          (fromMiddle k F W m (R.obj (ν e)) (R.obj (ν !e)) e) (θ J hJ e).hom
          (covec k (R.obj (N !e)) (R.obj J ⊗ R.obj (ν !e)) (u !e))) (κ e)
        (covec k (R.obj (y (e, false))) (R.obj (A e) ⊗ R.obj (N !e)) (s (e, false))) := by
    intro J hJ ν u m e
    cases e
    · exact sum_edge hγ hB hB' (κ' _) (θ J hJ _).hom (κ _) (hκ _ J hJ) _ _ _ _ _
    · exact sum_edge hγ hB hB' (κ' _) (θ J hJ _).hom (κ _) (hκ _ J hJ) _ _ _ _ _
  -- the function of the vectors of the arc in its middle
  let P (e : Bool) : (R.obj (N e) ⟶ F.obj (signed (e != false) V) ⊗ R.obj (N !e)) →ₗ[k]
      (R.obj (y (e, true)) ⟶ U e ⊗ R.obj (y (e, false))) :=
    { toFun v := passBetween (vec k (R.obj (y (e, true))) (R.obj (A e) ⊗ R.obj (N e)) (s (e, true)))
        v (κ e) (covec k (R.obj (y (e, false))) (R.obj (A e) ⊗ R.obj (N !e)) (s (e, false)))
      map_add' _ _ := by simp [passBetween]
      map_smul' _ _ := by simp [passBetween] }
  let B := (Θ.compLinearMap P).toBilinear
  have hP : ∀ Y : ∀ e, R.obj (N e) ⟶ F.obj (signed (e != false) V) ⊗ R.obj (N !e),
      (Θ fun e => passBetween
        (vec k (R.obj (y (e, true))) (R.obj (A e) ⊗ R.obj (N e)) (s (e, true))) (Y e) (κ e)
        (covec k (R.obj (y (e, false))) (R.obj (A e) ⊗ R.obj (N !e)) (s (e, false)))) =
      B (Y true) (Y false) := fun Y => ((Θ.compLinearMap P).toBilinear_apply Y).symm
  have h₄ : ∀ J hJ, ∑ M' ∈ R.labelsOfDegree (spokeDegree (isLower 1).2 false J.1 (N false).1),
      ∑ L' ∈ R.labelsOfDegree (spokeDegree (isLower 1).2 false J.1 (N true).1),
        R.weight L' * R.weight M' *
        ∑ n ∈ Finset.range (spokeRank R (isLower 1).2 false J (N false) M'),
        ∑ a ∈ Finset.range (spokeRank R (isLower 1).2 false J (N true) L'),
        ∑ m ∈ Finset.range (Module.finrank k (R.obj L' ⟶ F.obj W ⊗ R.obj M')),
          B (passBetween (vec k (R.obj (N true)) (R.obj J ⊗ R.obj L') a)
              (fromMiddle k F W m (R.obj L') (R.obj M') true) (θ J hJ true).hom
              (covec k (R.obj (N false)) (R.obj J ⊗ R.obj M') n))
            (passBetween (vec k (R.obj (N false)) (R.obj J ⊗ R.obj M') n)
              (fromMiddle k F W m (R.obj M') (R.obj L') false) (θ J hJ false).hom
              (covec k (R.obj (N true)) (R.obj J ⊗ R.obj L') a)) =
      R.weight J * ∑ m ∈ Finset.range (Module.finrank k
        (R.obj (N true) ⟶ F.obj V ⊗ R.obj (N false))),
          B (fromMiddle k F V m (R.obj (N true)) (R.obj (N !true)) true)
            (fromMiddle k F V m (R.obj (N false)) (R.obj (N !false)) false) := by
    intro J hJ
    by_cases hN : J.1⁻¹ * (N true).1 = dW * (J.1⁻¹ * (N false).1)
    · refine Eq.trans (Finset.sum_congr rfl fun M' _ => ?_)
        (sum_sides hγ hW hN (θ J hJ true) (θ J hJ false).hom (hθ J hJ) B)
      simp only [Finset.mul_sum]
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun L' _ =>
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_)
      rw [mul_comm (R.weight L')]
      exact mul_assoc _ _ _
    · have h₀ : ∀ {a b : G} {X Y : C}, γ.component a X → γ.component b Y → a ≠ b →
          Finset.range (Module.finrank k (X ⟶ Y)) = ∅ := fun hX hY hab => by
        have : Subsingleton (_ ⟶ _) := ⟨fun f f' =>
          (γ.eq_zero_of_ne hab hX hY f).trans (γ.eq_zero_of_ne hab hX hY f').symm⟩
        rw [Module.finrank_zero_of_subsingleton, Finset.range_zero]
      rw [h₀ (R.isLabelFamily.mem (N true)) (γ.tensor_mem hV (R.isLabelFamily.mem (N false)))
        fun h => hN ?_, Finset.sum_empty, mul_zero]
      · refine Finset.sum_eq_zero fun M' hM => Finset.sum_eq_zero fun L' hL => ?_
        rw [h₀ (R.isLabelFamily.mem L') (γ.tensor_mem hW (R.isLabelFamily.mem M')) fun h => hN ?_]
        · simp
        · rw [R.mem_labelsOfDegree] at hM hL
          exact hL.symm.trans (h.trans (congrArg _ hM))
      · have hdW : dW = g⁻¹ * (dV * g) := by rw [← hd, inv_mul_cancel_left]
        rw [h, R.mem_labelsOfDegree.1 hJ, hdW]
        simp [mul_assoc]
  let Z : k := ∑ m ∈ Finset.range (Module.finrank k (R.obj (N true) ⟶ F.obj V ⊗ R.obj (N false))),
    B (fromMiddle k F V m (R.obj (N true)) (R.obj (N !true)) true)
      (fromMiddle k F V m (R.obj (N false)) (R.obj (N !false)) false)
  refine h₁.trans ((congrArg _ (Finset.sum_congr rfl fun J hJ => congrArg (R.weight J * ·)
    ((Finset.sum_congr rfl fun ν _ => congrArg _ (Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun m _ => (congrArg Θ (funext (h₂ J hJ ν u m))).trans (hP _))).trans
        (?_ : _ = R.weight J * Z)))).trans ?_)
  · simp only [Fintype.sum_piFinset_bool, Fintype.prod_bool, cond_true, cond_false]
    exact h₄ J hJ
  · simp only [hP, ← mul_assoc, ← Finset.sum_mul, ← pow_two]
    rw [R.sum_weight_sq hγ, inv_mul_cancel₀ hdim, one_mul]

end Sides

end FurtherTheory.GraphHQFT

end
