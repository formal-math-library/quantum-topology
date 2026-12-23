import Canon.HigherFusion.Ribbon.Picture
import Canon.Lemmas.InstantonFloer.KleinSection
import Canon.Lemmas.Manifold3.ProjectiveSpace
import Canon.Lemmas.Quaternion.AdPair
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts of families of rotations to unit quaternions

A rotation of three-space is the conjugation by two opposite unit quaternions, and a family of
rotations over an extended simplex lifts to unit quaternions, uniquely up to a global sign.  The
signs by which the chosen lifts fail to commute with restriction along maps of vertices and with
products of rotations are cocycles.

## Main definitions

* `HigherFusion.RotationLift.lift h`: a lift of a family of rotations.
* `HigherFusion.RotationLift.shift e h`: the sign of restriction.
* `HigherFusion.RotationLift.turn e r h`: the sign of restriction followed by a product.

## Main results

* `HigherFusion.RotationLift.shift_comp`, `exists_turn_comp`: they are cocycles.
-/

open Metric HigherBord Manifold3
open scoped Quaternion Matrix

noncomputable section

namespace HigherFusion.RotationLift

/-- Conjugation by a unit quaternion is multiplicative. -/
private theorem conj_mul_conj (p : sphere (0 : ℍ[ℝ]) 1) (a b : ℍ[ℝ]) :
    (p : ℍ[ℝ]) * a * star (p : ℍ[ℝ]) * ((p : ℍ[ℝ]) * b * star (p : ℍ[ℝ])) =
      (p : ℍ[ℝ]) * (a * b) * star (p : ℍ[ℝ]) := by
  have h : star (p : ℍ[ℝ]) * (p : ℍ[ℝ]) = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]
    simp
  calc _ = (p : ℍ[ℝ]) * a * (star (p : ℍ[ℝ]) * (p : ℍ[ℝ])) * b * star (p : ℍ[ℝ]) := by
        simp only [mul_assoc]
    _ = _ := by
        rw [h, mul_one]
        simp only [mul_assoc]

/-- Conjugation by a product of two quaternions is the composition of the conjugations. -/
private theorem mul_conj (p q c : ℍ[ℝ]) :
    p * q * c * star (p * q) = p * (q * c * star q) * star p := by
  rw [star_mul]
  simp only [mul_assoc]

/-- A vector of three-space as an imaginary quaternion. -/
@[simps] def imaginary (v : Fin 3 → ℝ) : ℍ[ℝ] :=
  ⟨0, v 0, v 1, v 2⟩

/-- A unit quaternion lifts a rotation when its conjugation carries the three imaginary units to
the columns of the rotation. -/
def Lifts (a : sphere (0 : ℍ[ℝ]) 1) (g : Matrix.rotationGroup 3) : Prop :=
  ∀ v : Fin 3 → ℝ, (a : ℍ[ℝ]) * imaginary v * star (a : ℍ[ℝ]) = imaginary (rotationMatrix g *ᵥ v)

/-- The images of the first two imaginary units, as a point of the quotient of the quaternions. -/
def columns (g : Matrix.rotationGroup 3) : SphereQuotient Quaternion.signSubgroup :=
  Quaternion.adPairHomeomorph.symm
    ⟨(imaginary fun i => rotationMatrix g i 0, imaginary fun i => rotationMatrix g i 1), by
      have h : ∀ k l : Fin 3, rotationMatrix g 0 k * rotationMatrix g 0 l +
          rotationMatrix g 1 k * rotationMatrix g 1 l +
          rotationMatrix g 2 k * rotationMatrix g 2 l = if k = l then 1 else 0 := fun k l => by
        have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).1 g.1.2) k) l
        simpa [rotationMatrix, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using h
      exact ⟨InstantonFloer.imaginary_mul_self ((h 0 0).trans (if_pos rfl)),
        InstantonFloer.imaginary_mul_self ((h 1 1).trans (if_pos rfl)),
        InstantonFloer.imaginary_mul_anticomm ((h 0 1).trans (if_neg (by decide)))⟩⟩

/-- The columns depend continuously on the rotation. -/
theorem continuous_columns : Continuous columns := by
  have hm : Continuous rotationMatrix := continuous_subtype_val.comp continuous_subtype_val
  have h : ∀ i j : Fin 3, Continuous fun g : Matrix.rotationGroup 3 => rotationMatrix g i j :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp hm)
  refine Quaternion.adPairHomeomorph.symm.continuous.comp (Continuous.subtype_mk ?_ _)
  exact (InstantonFloer.continuous_imaginary (h 0 0) (h 1 0) (h 2 0)).prodMk
    (InstantonFloer.continuous_imaginary (h 0 1) (h 1 1) (h 2 1))

/-- The third column of a rotation is the product of the first two as imaginary quaternions. -/
theorem column_mul_column (g : Matrix.rotationGroup 3) :
    imaginary (fun i => rotationMatrix g i 0) * imaginary (fun i => rotationMatrix g i 1) =
      imaginary (fun i => rotationMatrix g i 2) := by
  set M := rotationMatrix g
  have h : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 g.1.2
  have hd : M.det = 1 := g.2
  have ht : Mᵀ = M.adjugate := by
    calc Mᵀ = Mᵀ * (M * M.adjugate) := by rw [Matrix.mul_adjugate, hd, one_smul, mul_one]
      _ = M.adjugate := by rw [← mul_assoc, h, one_mul]
  have h0 := congrFun (congrFun ht 2) 0
  have h1 := congrFun (congrFun ht 2) 1
  have h2 := congrFun (congrFun ht 2) 2
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.adjugate_fin_three] at h0 h1 h2
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h01
  change (⟨0, M 0 0, M 1 0, M 2 0⟩ : ℍ[ℝ]) * ⟨0, M 0 1, M 1 1, M 2 1⟩ =
    (⟨0, M 0 2, M 1 2, M 2 2⟩ : ℍ[ℝ])
  ext <;> simp [QuaternionAlgebra.mk_mul_mk] <;> linarith

/-- The columns are the class of a quaternion exactly when it lifts the rotation. -/
theorem lifts_iff {a : sphere (0 : ℍ[ℝ]) 1} {g : Matrix.rotationGroup 3} :
    Lifts a g ↔ SphereQuotient.mk Quaternion.signSubgroup a = columns g := by
  rw [columns, Homeomorph.eq_symm_apply]
  let K : ℍ[ℝ] → ℍ[ℝ] := fun w => (a : ℍ[ℝ]) * w * star (a : ℍ[ℝ])
  have hcol : ∀ j : Fin 3, (fun i => rotationMatrix g i j) =
      rotationMatrix g *ᵥ (Pi.single j 1) := fun j => (Matrix.mulVec_single_one _ _).symm
  constructor
  · intro h
    refine Subtype.ext (Prod.ext ?_ ?_)
    · refine Eq.trans ?_ ((h (Pi.single 0 1)).trans (congrArg imaginary (hcol 0).symm))
      exact congrArg K (QuaternionAlgebra.ext (by simp [imaginary]) (by simp [imaginary])
        (by simp [imaginary]) (by simp [imaginary]))
    · refine Eq.trans ?_ ((h (Pi.single 1 1)).trans (congrArg imaginary (hcol 1).symm))
      exact congrArg K (QuaternionAlgebra.ext (by simp [imaginary]) (by simp [imaginary])
        (by simp [imaginary]) (by simp [imaginary]))
  · intro h v
    have e := congrArg Subtype.val h
    have hi : K ⟨0, 1, 0, 0⟩ = imaginary (fun i => rotationMatrix g i 0) := congrArg Prod.fst e
    have hj : K ⟨0, 0, 1, 0⟩ = imaginary (fun i => rotationMatrix g i 1) := congrArg Prod.snd e
    have hij : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 1⟩ := by
      ext <;> simp [QuaternionAlgebra.mk_mul_mk]
    have hk : K ⟨0, 0, 0, 1⟩ = imaginary (fun i => rotationMatrix g i 2) :=
      ((congrArg K hij).symm.trans (conj_mul_conj a _ _).symm).trans
        ((congrArg₂ (fun x y => x * y) hi hj).trans (column_mul_column g))
    have hK : ∀ (x y z : ℝ) (p q r : ℍ[ℝ]), K (x • p + y • q + z • r) =
        x • K p + y • K q + z • K r := fun x y z p q r => by
      simp only [K, mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    refine (congrArg K (InstantonFloer.imaginary_eq_smul_add (v 0) (v 1) (v 2))).trans ?_
    refine (hK _ _ _ _ _ _).trans (((congrArg₂ (fun x y => x + y) (congrArg₂ (fun x y => x + y)
      (congrArg (v 0 • ·) hi) (congrArg (v 1 • ·) hj)) (congrArg (v 2 • ·) hk))).trans ?_)
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Lifts multiply. -/
theorem Lifts.mul {a b : sphere (0 : ℍ[ℝ]) 1} {g g' : Matrix.rotationGroup 3} (h : Lifts a g)
    (h' : Lifts b g') : Lifts (a * b) (g * g') := fun v => by
  have e : ((a * b : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = (a : ℍ[ℝ]) * (b : ℍ[ℝ]) := rfl
  rw [e, mul_conj, h' v, h]
  exact congrArg imaginary (Matrix.mulVec_mulVec _ _ _)

/-- Two lifts of a rotation are equal or opposite. -/
theorem Lifts.eq_or_eq_neg {a b : sphere (0 : ℍ[ℝ]) 1} {g : Matrix.rotationGroup 3}
    (h : Lifts a g) (h' : Lifts b g) : b = a ∨ b = -a :=
  SphereQuotient.mk_signSubgroup_eq_mk_iff.1 ((lifts_iff.1 h).trans (lifts_iff.1 h').symm)

/-- An extended simplex is simply connected and locally path connected. -/
theorem simplyConnected_extSimplex (n : ℕ) :
    SimplyConnectedSpace (ExtSimplex n) ∧ LocallyPathConnectedSpace (ExtSimplex n) := by
  have hc : Convex ℝ {t : Fin (n + 1) → ℝ | ∑ i, t i = 1} := fun x hx y hy a b _ _ hab => by
    change ∑ i, (a • x + b • y) i = 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show ∑ i, x i = 1 from hx, show ∑ i, y i = 1 from hy, mul_one, mul_one, hab]
  have : ContractibleSpace (ExtSimplex n) :=
    hc.contractibleSpace ⟨_, ExtSimplex.single_mem 0⟩
  exact ⟨inferInstance, hc.locallyPathConnectedSpace⟩

/-- Every family of rotations over a simplex has a lift. -/
theorem exists_lift {n : ℕ} (h : C(ExtSimplex n, Matrix.rotationGroup 3)) :
    ∃ u : C(ExtSimplex n, sphere (0 : ℍ[ℝ]) 1), ∀ s, Lifts (u s) (h s) := by
  obtain ⟨hs, hl⟩ := simplyConnected_extSimplex n
  let f : C(ExtSimplex n, SphereQuotient Quaternion.signSubgroup) :=
    (⟨columns, continuous_columns⟩ : C(_, _)).comp h
  obtain ⟨a, ha⟩ := SphereQuotient.mk_surjective Quaternion.signSubgroup (f (ExtSimplex.vertex 0))
  obtain ⟨u, ⟨-, hu⟩, -⟩ := (SphereQuotient.isCoveringMap_mk
    Quaternion.signSubgroup).existsUnique_continuousMap_lifts f (ExtSimplex.vertex 0) a ha
  exact ⟨u, fun s => lifts_iff.2 (congrFun hu s)⟩

/-- A lift of a family of rotations over a simplex. -/
def lift {n : ℕ} (h : C(ExtSimplex n, Matrix.rotationGroup 3)) :
    C(ExtSimplex n, sphere (0 : ℍ[ℝ]) 1) :=
  (exists_lift h).choose

/-- The lift lifts. -/
theorem lift_spec {n : ℕ} (h : C(ExtSimplex n, Matrix.rotationGroup 3)) (s : ExtSimplex n) :
    Lifts (lift h s) (h s) :=
  (exists_lift h).choose_spec s

/-- The sign between two unit quaternions: `0` when they are equal, `1` otherwise. -/
def sign (a b : sphere (0 : ℍ[ℝ]) 1) : ZMod 2 :=
  open Classical in if b = a then 0 else 1

/-- An opposite quaternion is not equal. -/
theorem neg_ne (a : sphere (0 : ℍ[ℝ]) 1) : -a ≠ a := fun h =>
  ne_neg_of_mem_unit_sphere ℝ a h.symm

/-- The signs of three lifts of one rotation add up. -/
theorem sign_add {a b c : sphere (0 : ℍ[ℝ]) 1} (hb : b = a ∨ b = -a) (hc : c = a ∨ c = -a) :
    sign a c = sign a b + sign b c := by
  have hn := neg_ne a
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp [sign, hn, hn.symm, CharTwo.add_self_eq_zero]

/-- The sign is kept by multiplication on the right. -/
theorem sign_mul_right (a b c : sphere (0 : ℍ[ℝ]) 1) : sign (a * c) (b * c) = sign a b := by
  unfold sign
  split_ifs with h h' h' <;> first
    | rfl
    | exact absurd (mul_right_cancel h) h'
    | exact absurd (by rw [h']) h

/-- The sign is kept by multiplication on the left. -/
theorem sign_mul_left (a b c : sphere (0 : ℍ[ℝ]) 1) : sign (a * b) (a * c) = sign b c := by
  unfold sign
  split_ifs with h h' h' <;> first
    | rfl
    | exact absurd (mul_left_cancel h) h'
    | exact absurd (by rw [h']) h

/-- Two lifts of a family differ by one sign everywhere. -/
theorem sign_eq_of_lifts {n : ℕ} {h : C(ExtSimplex n, Matrix.rotationGroup 3)}
    (u v : C(ExtSimplex n, sphere (0 : ℍ[ℝ]) 1)) (hu : ∀ s, Lifts (u s) (h s))
    (hv : ∀ s, Lifts (v s) (h s)) (s t : ExtSimplex n) : sign (u s) (v s) = sign (u t) (v t) := by
  obtain ⟨hs, hl⟩ := simplyConnected_extSimplex n
  have cov := SphereQuotient.isCoveringMap_mk Quaternion.signSubgroup
  have key : ∀ w : C(ExtSimplex n, sphere (0 : ℍ[ℝ]) 1), (∀ s, Lifts (w s) (h s)) →
      v s = w s → v = w := fun w hw e => by
    refine ((cov.existsUnique_continuousMap_lifts
      ((⟨columns, continuous_columns⟩ : C(_, _)).comp h) s (v s) (lifts_iff.1 (hv s))).unique
      ⟨rfl, funext fun r => lifts_iff.1 (hv r)⟩ ⟨e.symm, funext fun r => lifts_iff.1 (hw r)⟩)
  rcases (hu s).eq_or_eq_neg (hv s) with e | e
  · rw [key u hu e]
    simp [sign]
  · let w : C(ExtSimplex n, sphere (0 : ℍ[ℝ]) 1) :=
      ⟨fun r => -u r, continuous_neg.comp u.continuous⟩
    have hw : ∀ r, Lifts (w r) (h r) := fun r v => by
      refine Eq.trans ?_ (hu r v)
      exact Quaternion.neg_conj _ _
    rw [key w hw e]
    simp [sign, w, neg_ne]

/-- Restriction of families along a map of vertices. -/
def carry {m n : ℕ} (e : Fin (m + 1) → Fin (n + 1))
    (h : C(ExtSimplex n, Matrix.rotationGroup 3)) : C(ExtSimplex m, Matrix.rotationGroup 3) :=
  h.comp ⟨ExtSimplex.map e, ExtSimplex.continuous_map e⟩

/-- The lift restricted along a map of vertices lifts the restricted family. -/
theorem lifts_lift_map {m n : ℕ} (e : Fin (m + 1) → Fin (n + 1))
    (h : C(ExtSimplex n, Matrix.rotationGroup 3)) (s : ExtSimplex m) :
    Lifts (lift h (ExtSimplex.map e s)) (carry e h s) :=
  lift_spec h _

/-- The lift restricted along a map of vertices, as a family. -/
def liftCarry {m n : ℕ} (e : Fin (m + 1) → Fin (n + 1))
    (h : C(ExtSimplex n, Matrix.rotationGroup 3)) : C(ExtSimplex m, sphere (0 : ℍ[ℝ]) 1) :=
  (lift h).comp ⟨ExtSimplex.map e, ExtSimplex.continuous_map e⟩

/-- The sign between the restricted lift and the lift of the restriction. -/
def shift {m n : ℕ} (e : Fin (m + 1) → Fin (n + 1))
    (h : C(ExtSimplex n, Matrix.rotationGroup 3)) : ZMod 2 :=
  sign (lift h (ExtSimplex.map e (ExtSimplex.vertex 0))) (lift (carry e h) (ExtSimplex.vertex 0))

/-- The sign between the product of the restricted lift with that of `r` and the lift of the
product. -/
def turn {m n : ℕ} (e : Fin (m + 1) → Fin (n + 1)) (r : C(ExtSimplex m, Matrix.rotationGroup 3))
    (h : C(ExtSimplex n, Matrix.rotationGroup 3)) : ZMod 2 :=
  sign (lift h (ExtSimplex.map e (ExtSimplex.vertex 0)) * lift r (ExtSimplex.vertex 0))
    (lift (carry e h * r) (ExtSimplex.vertex 0))

/-- Restricting twice. -/
theorem carry_comp {k m n : ℕ} (e : Fin (m + 1) → Fin (n + 1)) (d : Fin (k + 1) → Fin (m + 1))
    (h : C(ExtSimplex n, Matrix.rotationGroup 3)) : carry (e ∘ d) h = carry d (carry e h) :=
  ContinuousMap.ext fun s => congrArg h (ExtSimplex.map_comp d e s)

/-- The signs of restriction are a cocycle. -/
theorem shift_comp {k m n : ℕ} (e : Fin (m + 1) → Fin (n + 1)) (d : Fin (k + 1) → Fin (m + 1))
    (h : C(ExtSimplex n, Matrix.rotationGroup 3)) :
    shift (e ∘ d) h = shift e h + shift d (carry e h) := by
  have hp : ExtSimplex.map (e ∘ d) (ExtSimplex.vertex 0) =
      ExtSimplex.map e (ExtSimplex.map d (ExtSimplex.vertex 0)) := ExtSimplex.map_comp d e _
  have hs : shift e h = sign (lift h (ExtSimplex.map (e ∘ d) (ExtSimplex.vertex 0)))
      (lift (carry e h) (ExtSimplex.map d (ExtSimplex.vertex 0))) := by
    rw [hp]
    exact sign_eq_of_lifts (liftCarry e h) (lift (carry e h)) (lifts_lift_map e h) (lift_spec _) _ _
  rw [hs, shift, shift, ← carry_comp]
  have h₀ : Lifts (lift h (ExtSimplex.map (e ∘ d) (ExtSimplex.vertex 0)))
    (carry (e ∘ d) h (ExtSimplex.vertex 0)) := lifts_lift_map _ h _
  refine sign_add (h₀.eq_or_eq_neg ?_) (h₀.eq_or_eq_neg (lift_spec _ _))
  rw [carry_comp]
  exact lift_spec (carry e h) _

/-- The signs of restriction followed by a product are a cocycle up to a constant. -/
theorem exists_turn_comp {k m n : ℕ} (e : Fin (m + 1) → Fin (n + 1))
    (d : Fin (k + 1) → Fin (m + 1)) (r : C(ExtSimplex m, Matrix.rotationGroup 3))
    (r' : C(ExtSimplex k, Matrix.rotationGroup 3)) :
    ∃ c : ZMod 2, ∀ h, turn (e ∘ d) (carry d r * r') h =
      turn e r h + turn d r' (carry e h * r) + c := by
  refine ⟨sign (lift (carry d r * r') (ExtSimplex.vertex 0))
    (lift r (ExtSimplex.map d (ExtSimplex.vertex 0)) * lift r' (ExtSimplex.vertex 0)), fun h => ?_⟩
  let v := ExtSimplex.vertex (l := k) 0
  let a := lift h (ExtSimplex.map (e ∘ d) v)
  let H := carry e h * r
  let A : C(ExtSimplex m, sphere (0 : ℍ[ℝ]) 1) := liftCarry e h * lift r
  have hA : ∀ s, Lifts (A s) (H s) := fun s => (lifts_lift_map e h s).mul (lift_spec r s)
  have hp : ExtSimplex.map (e ∘ d) v = ExtSimplex.map e (ExtSimplex.map d v) :=
    ExtSimplex.map_comp d e _
  have hH : carry (e ∘ d) h * (carry d r * r') = carry d H * r' := by
    rw [carry_comp, ← mul_assoc]
    rfl
  have hA' : A (ExtSimplex.map d v) = a * lift r (ExtSimplex.map d v) := by
    simp only [A, a, hp, ContinuousMap.mul_apply]
    rfl
  have e₁ : turn e r h = sign (A (ExtSimplex.map d v) * lift r' v)
      (lift H (ExtSimplex.map d v) * lift r' v) := by
    rw [sign_mul_right]
    exact sign_eq_of_lifts A (lift H) hA (lift_spec _) _ _
  have h₁ : Lifts (a * lift (carry d r * r') v) ((carry d H * r') v) :=
    hH ▸ (lifts_lift_map (e ∘ d) h v).mul (lift_spec _ _)
  have h₂ : Lifts (A (ExtSimplex.map d v) * lift r' v) ((carry d H * r') v) :=
    (hA _).mul (lift_spec r' v)
  have h₃ : Lifts (lift H (ExtSimplex.map d v) * lift r' v) ((carry d H * r') v) :=
    (lift_spec H _).mul (lift_spec r' v)
  have h₄ : Lifts (lift (carry d H * r') v) ((carry d H * r') v) := lift_spec _ _
  have e₂ : sign (lift (carry d r * r') v) (lift r (ExtSimplex.map d v) * lift r' v) =
      sign (a * lift (carry d r * r') v) (A (ExtSimplex.map d v) * lift r' v) := by
    rw [hA', mul_assoc, sign_mul_left]
  rw [e₁, e₂, turn, hH]
  change sign _ _ = _ + sign (lift H _ * _) _ + _
  rw [sign_add (h₁.eq_or_eq_neg h₂) (h₁.eq_or_eq_neg h₄),
    sign_add (h₂.eq_or_eq_neg h₃) (h₂.eq_or_eq_neg h₄)]
  abel

/-- Without rotations the sign of the product is that of restriction up to a constant. -/
theorem exists_turn_one {m n : ℕ} (e : Fin (m + 1) → Fin (n + 1)) :
    ∃ c : ZMod 2, ∀ h : C(ExtSimplex n, Matrix.rotationGroup 3),
      turn e 1 h = shift e h + c := by
  refine ⟨sign (lift (1 : C(ExtSimplex m, Matrix.rotationGroup 3)) (ExtSimplex.vertex 0)) 1,
    fun h => ?_⟩
  let v := ExtSimplex.vertex (l := m) 0
  have h₁ : Lifts (lift h (ExtSimplex.map e v) * lift (1 : C(ExtSimplex m, _)) v)
      ((carry e h) v) := by
    have := (lifts_lift_map e h v).mul (lift_spec (1 : C(ExtSimplex m, _)) v)
    simpa using this
  have h₂ := lifts_lift_map e h v
  have h₃ : Lifts (lift (carry e h) v) ((carry e h) v) := lift_spec _ _
  have e₂ : sign (lift (1 : C(ExtSimplex m, Matrix.rotationGroup 3)) v) 1 =
      sign (lift h (ExtSimplex.map e v) * lift (1 : C(ExtSimplex m, _)) v)
        (lift h (ExtSimplex.map e v)) := by
    conv_rhs => arg 2; rw [← mul_one (lift h _)]
    rw [sign_mul_left]
  rw [turn, mul_one, shift, e₂]
  rw [sign_add (h₁.eq_or_eq_neg h₂) (h₁.eq_or_eq_neg h₃), add_comm]

end HigherFusion.RotationLift

end
