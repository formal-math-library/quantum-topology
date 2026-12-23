/-
Four lines at four marked points on the boundary of the closed disc.
-/
import Canon.Lemmas.FockGoncharov.Atlas.BaseChange
import Canon.Lemmas.FockGoncharov.MarkedDisc
import Mathlib.Tactic.LinearCombination

/-!
# The closed disc with four marked points

On the closed disc with the marked points `1, i, -1, -i` on its boundary a framed system for `PGL₂`
is four lines in the plane up to projective transformations.  Those of one cross-ratio are one
class, without automorphisms and with a rational representative.

## Main definitions and results

* `FockGoncharov.FourLineModel.punctures`: the four marked points.
* `FockGoncharov.FourLineModel.HasLines x L`: the lines of `L` are a transform of `∞, -1, 0, x`.
* `FockGoncharov.FourLineModel.HasLines.isIsomorphic`, `HasLines.eq_one`, `HasLines.eq`: such
  systems are isomorphic, have no automorphisms and determine `x`.
-/

open Filter Topology Matrix FurtherNotions.MarkedDisc
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov.FourLineModel

/-- The numbers `1, i, -1, -i`. -/
def direction : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

theorem norm_direction (i : Fin 4) : ‖direction i‖ = 1 := by
  fin_cases i <;> simp [direction]

/-- The marked point with index `i` on the boundary of the closed disc. -/
def pointOf : Fin 4 ↪ Disc where
  toFun := Disc.tip direction norm_direction
  inj' i j h := by
    have h : direction i = direction j := congrArg Subtype.val h
    rw [Complex.ext_iff] at h
    fin_cases i <;> fin_cases j <;> simp [direction] at h ⊢ <;> norm_num at h

/-- The four marked points. -/
def punctures : Finset Disc := Finset.univ.map pointOf

instance : Fact (∀ p ∈ punctures, ‖(p : ℂ)‖ = 1) := ⟨fun p hp => by
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hp
  exact norm_direction i⟩

/-- The index of a marked point. -/
def index (p : punctures) : Fin 4 := (Finset.mem_map.1 p.2).choose

theorem pointOf_index (p : punctures) : pointOf (index p) = p.1 :=
  (Finset.mem_map.1 p.2).choose_spec.2

/-- The marked point with index `i`, among the marked points. -/
def puncture (i : Fin 4) : punctures := ⟨pointOf i, Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩⟩

@[simp]
theorem index_puncture (i : Fin 4) : index (puncture i) = i :=
  pointOf.injective (pointOf_index (puncture i))

@[simp]
theorem puncture_index (p : punctures) : puncture (index p) = p :=
  Subtype.ext (pointOf_index p)

variable {K : Type} [Field K]

/-- The lines `∞, -1, 0, x`, as first columns. -/
def frames (x : K) : Fin 4 → GL (Fin 2) K :=
  ![GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, 1] (by simp [det_fin_two]),
    GeneralLinearGroup.mkOfDetNeZero !![-1, 0; 1, 1] (by simp [det_fin_two]),
    GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [det_fin_two]),
    GeneralLinearGroup.mkOfDetNeZero !![x, 1; 1, 0] (by simp [det_fin_two])]

/-- The lines `∞, -1, 0` do not depend on the last one. -/
theorem frames_castSucc (x y : K) (i : Fin 3) : frames x i.castSucc = frames y i.castSucc := by
  fin_cases i <;> simp [frames]

/-- The four lines of `L`, seen from the centre, are a projective transform of `∞, -1, 0, x`. -/
def HasLines (x : K) (L : FramedLocalSystem K 2 punctures) : Prop :=
  ∃ a : PGL(2, K), ∀ p, centreFlag L p = a • (frames x (index p) : Flag K 2)

/-- The four lines of `L` are a projective transform of `∞, -1, 0, 2`. -/
abbrev IsStandard (L : FramedLocalSystem K 2 punctures) : Prop := HasLines (2 : K) L

/-- The system with trivial transport and the lines `∞, -1, 0, x`. -/
def system (x : K) : FramedLocalSystem K 2 punctures :=
  constantSystem fun p => (frames x (index p) : Flag K 2)

theorem hasLines_system (x : K) : HasLines x (system x) :=
  ⟨1, fun p => (centreFlag_constantSystem _ p).trans (one_smul _ _).symm⟩

theorem isStandard_system : IsStandard (system (2 : K)) := hasLines_system 2

theorem HasLines.isIsomorphic {x : K} {L L' : FramedLocalSystem K 2 punctures} (h : HasLines x L)
    (h' : HasLines x L') : L.IsIsomorphic L' := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  exact isIsomorphic_iff.2
    ⟨b * a⁻¹, fun p => by rw [hb, ha, smul_smul, inv_mul_cancel_right]⟩

theorem HasLines.of_isIsomorphic {x : K} {L L' : FramedLocalSystem K 2 punctures}
    (h : HasLines x L) (h' : L.IsIsomorphic L') : HasLines x L' := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := isIsomorphic_iff.1 h'
  exact ⟨b * a, fun p => by rw [hb, ha, smul_smul]⟩

/-- The first column of a product with an upper triangular matrix. -/
theorem first_column {g h : GL (Fin 2) K} (e : (g : Flag K 2) = (h : Flag K 2)) :
    ∃ c : K, ∀ i, (h : Matrix (Fin 2) (Fin 2) K) i 0 = c * (g : Matrix (Fin 2) (Fin 2) K) i 0 := by
  have hb : (g⁻¹ * h : GL (Fin 2) K) ∈ HigherTeichmuller.borelUpper 2 K := QuotientGroup.eq.1 e
  refine ⟨((g⁻¹ * h : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 0, fun i => ?_⟩
  have h10 : ((g⁻¹ * h : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := hb (by decide)
  conv_lhs => rw [← mul_inv_cancel_left g h, Units.val_mul, mul_apply, Fin.sum_univ_two, h10]
  ring

/-- Only scalars fix `∞`, `-1` and `0`. -/
theorem eq_one_of_smul_frames {x y : K} {a : PGL(2, K)}
    (ha : ∀ i : Fin 4, i ≠ 3 → a • (frames x i : Flag K 2) = (frames y i : Flag K 2)) : a = 1 := by
  obtain ⟨u, rfl⟩ := ProjGenLinGroup.mk_surjective a
  have key : ∀ i : Fin 4, i ≠ 3 → ∃ c : K, ∀ r, (frames y i : Matrix (Fin 2) (Fin 2) K) r 0 =
      c * ((u * frames x i : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) r 0 :=
    fun i hi => first_column (ha i hi)
  obtain ⟨c0, h0⟩ := key 0 (by decide)
  obtain ⟨c1, h1⟩ := key 1 (by decide)
  obtain ⟨c2, h2⟩ := key 2 (by decide)
  have h00 := h0 0
  have h01 := h0 1
  have h10 := h1 0
  have h11 := h1 1
  have h20 := h2 0
  have h21 := h2 1
  simp [frames, GeneralLinearGroup.mkOfDetNeZero, mul_apply, Fin.sum_univ_two]
    at h00 h01 h10 h11 h20 h21
  set p := (u : Matrix (Fin 2) (Fin 2) K) 0 0
  set q := (u : Matrix (Fin 2) (Fin 2) K) 0 1
  set r := (u : Matrix (Fin 2) (Fin 2) K) 1 0
  set s := (u : Matrix (Fin 2) (Fin 2) K) 1 1
  have hc1 : c1 ≠ 0 := fun h => by simp [h] at h11
  have hr : r = 0 := h01.resolve_left fun h => by simp [h] at h00
  have hq : q = 0 := h20.resolve_left fun h => by simp [h] at h21
  rw [hq, add_zero] at h10
  rw [hr, neg_zero, zero_add] at h11
  have hps : p = s := mul_left_cancel₀ hc1 (by linear_combination h10 + h11)
  have hp : p ≠ 0 := fun h => by simp [h] at h00
  refine ProjGenLinGroup.mk_eq_one.2
    (GeneralLinearGroup.center_eq_range_scalar (n := Fin 2) (R := K) ▸ ⟨Units.mk0 p hp, ?_⟩)
  ext i j
  fin_cases i <;> fin_cases j
  · simp [p]
  · simpa using hq.symm
  · simpa using hr.symm
  · simpa using hps

theorem HasLines.eq_one {x : K} {L : FramedLocalSystem K 2 punctures} (h : HasLines x L)
    {η : ↥((punctures : Set Disc)ᶜ) → PGL(2, K)} (hη : L.IsIsomorphism L η) : η = 1 := by
  obtain ⟨a, ha⟩ := h
  refine eq_one_of_isIsomorphism hη ?_
  have h1 : a⁻¹ * η (centre punctures) * a = 1 :=
    eq_one_of_smul_frames (x := x) (y := x) fun i _ => by
      have e := (centreFlag_of_isIsomorphism hη (puncture i)).symm
      rw [ha, index_puncture, smul_smul] at e
      rw [mul_assoc, mul_smul, e, inv_smul_smul]
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, mul_one] at h1
  exact mul_eq_right.1 h1

/-- Lines with one coordinate are lines with no other. -/
theorem HasLines.eq {x y : K} {L : FramedLocalSystem K 2 punctures} (h : HasLines x L)
    (h' : HasLines y L) : x = y := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  have e : ∀ i, (b⁻¹ * a) • (frames x i : Flag K 2) = (frames y i : Flag K 2) := fun i => by
    have e := (ha (puncture i)).symm.trans (hb (puncture i))
    rw [index_puncture] at e
    rw [mul_smul, e, inv_smul_smul]
  have e3 := e 3
  rw [eq_one_of_smul_frames fun i _ => e i, one_smul] at e3
  obtain ⟨c, hc⟩ := first_column e3
  have h0 := hc 0
  have h1 := hc 1
  simp [frames, GeneralLinearGroup.mkOfDetNeZero] at h0 h1
  simpa [← h1] using h0.symm

/-- The standard system is given by matrices over the prime field. -/
theorem isGivenByMatrices_system (x : K) : (system x).IsGivenByMatrices (fun _ _ _ => 1)
    fun p _ => (frames x (index p) : Matrix (Fin 2) (Fin 2) K) :=
  ⟨fun a b γ => ⟨1, by simp, by simp [system]⟩, fun p z => ⟨_, rfl, rfl⟩⟩

/-- The lines of the image under a homomorphism of fields are the images of the lines. -/
theorem HasLines.map {x : K} {K' : Type} [Field K'] (φ : K →+* K')
    {L : FramedLocalSystem K 2 punctures}
    {L' : FramedLocalSystem K' 2 punctures}
    {A : ∀ ⦃a b : ↥((punctures : Set Disc)ᶜ)⦄, Path a b → Matrix (Fin 2) (Fin 2) K}
    {B : punctures → ↥((punctures : Set Disc)ᶜ) → Matrix (Fin 2) (Fin 2) K}
    (hL : L.IsGivenByMatrices A B)
    (hL' : L'.IsGivenByMatrices (fun _ _ γ => (A γ).map φ) fun p z => (B p z).map φ)
    (h : HasLines x L) : HasLines (φ x) L' := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨w, rfl⟩ := ProjGenLinGroup.mk_surjective a
  refine ⟨ProjGenLinGroup.mk (GeneralLinearGroup.map φ w), fun p => ?_⟩
  obtain ⟨u, hu, hu'⟩ := exists_frame_centreFlag φ hL hL' p
  have hf : GeneralLinearGroup.map φ (frames x (index p)) = frames (φ x) (index p) :=
    Units.ext <| by
      ext i j
      generalize index p = k
      fin_cases k <;> fin_cases i <;> fin_cases j <;>
        simp [frames, GeneralLinearGroup.mkOfDetNeZero, GeneralLinearGroup.map]
  rw [hu', flag_map_congr φ (g' := w * frames x (index p)) (hu.symm.trans (ha p)), map_mul, hf]
  rfl

end FockGoncharov.FourLineModel

end
