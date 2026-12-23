/-
Idempotent foams that split through a web by homogeneous foams.
-/
import Canon.Lemmas.FoamCategories.Foam.Homogeneous
import Canon.Lemmas.FoamCategories.FoamCalculus.Adjoint

/-!
# Retracts by homogeneous foams

* `FoamCat.HasRetractOfDeg`: an idempotent foam split through a web by foams of degrees `d` and
  `-d`.
* `FoamCat.HasRetract`: the same in some degree.
* `FoamCat.HasRetractOfDeg.of_isDeg_right`: one homogeneous foam suffices.
* `FoamCat.HasRetractOfDeg.mate`: mates of retracts along adjunctions with homogeneous foams.
* `FoamCat.HasRetractOfDeg.absorb`: an idempotent absorbing a split one and absorbed by it
  splits.
-/

universe u

open PresentedBicategory

namespace FoamCat

open FoamHomogeneous

variable (k : Type u) [CommRing k] (n : ℕ)

/-- The foam `e` on `T` is the idempotent of a retract `W` by foams of degree `d` from `T` and
`-d` back. -/
def HasRetractOfDeg (o : Option (List ℕ)) (T W : List WebStep) (e : FoamCell k) (d : ℤ) : Prop :=
  ∃ u v : FoamCell k, u ∈ foamCells k n o W T ∧ v ∈ foamCells k n o T W ∧
    IsDeg u (-d) ∧ IsDeg v d ∧ FoamEq k n o W W (u * v) 1 ∧ FoamEq k n o T T (v * u) e

/-- The foam `e` on `T` is the idempotent of a retract `W` by foams of opposite degrees. -/
def HasRetract (o : Option (List ℕ)) (T W : List WebStep) (e : FoamCell k) : Prop :=
  ∃ d, HasRetractOfDeg k n o T W e d

variable {k n} {o o' : Option (List ℕ)} {T W X Y W' : List WebStep} {e e' u v : FoamCell k}

/-- A component of a product with a homogeneous factor on the right. -/
theorem proj_mul_of_isDeg (hu : u ∈ foamCells k n o W T) {d : ℤ} (hv : IsDeg v d) (q : ℤ) :
    proj k FoamGen.degree (q + d) (u * v) = proj k FoamGen.degree q u * v := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l, -, rfl⟩ := hu
    rw [proj_of_mem (mul_mem_homogeneousPart (prod_mem_homogeneousPart l) hv.mem),
      proj_of_mem (prod_mem_homogeneousPart l)]
    split_ifs <;> first | rfl | omega | simp
  | zero => simp
  | add u u' _ _ ih ih' => rw [add_mul, map_add, map_add, add_mul, ih, ih']
  | smul c u _ ih => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, ih]

/-- A component of a product with a homogeneous factor on the left. -/
theorem proj_isDeg_mul (hu : u ∈ foamCells k n o W T) {d : ℤ} (hv : IsDeg v d) (q : ℤ) :
    proj k FoamGen.degree (d + q) (v * u) = v * proj k FoamGen.degree q u := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l, -, rfl⟩ := hu
    rw [proj_of_mem (mul_mem_homogeneousPart hv.mem (prod_mem_homogeneousPart l)),
      proj_of_mem (prod_mem_homogeneousPart l)]
    split_ifs <;> first | rfl | omega | simp
  | zero => simp
  | add u u' _ _ ih ih' => rw [mul_add, map_add, map_add, mul_add, ih, ih']
  | smul c u _ ih => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, ih]

/-- Components of equal foams are equal. -/
theorem FoamEq.proj {x y : List WebStep} {m m' : FoamCell k} (h : FoamEq k n o x y m m')
    (d : ℤ) : FoamEq k n o x y (PresentedBicategory.proj k FoamGen.degree d m)
      (PresentedBicategory.proj k FoamGen.degree d m') := by
  have e := proj_mem_ideal FoamGen.degree (fun o x y τ hτ _ =>
    (foamRel_homogeneous o x y τ hτ).imp fun _ hd => hd.mem) h d
  rwa [map_sub] at e

namespace HasRetractOfDeg

/-- If the foam from `T` and the idempotent are homogeneous, the other foam can be taken to be. -/
theorem of_isDeg_right {d : ℤ} (hu : u ∈ foamCells k n o W T) (hv : v ∈ foamCells k n o T W)
    (hd : IsDeg v d) (he : IsDeg e 0) (h₁ : FoamEq k n o W W (u * v) 1)
    (h₂ : FoamEq k n o T T (v * u) e) : HasRetractOfDeg k n o T W e d := by
  refine ⟨PresentedBicategory.proj k FoamGen.degree (-d) u, v, proj_mem_cells _ hu _, hv,
    ⟨?_⟩, hd, ?_, ?_⟩
  · clear h₁ h₂
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨l, -, rfl⟩ := hu
      rw [proj_of_mem (prod_mem_homogeneousPart l)]
      split_ifs with h
      · exact h ▸ prod_mem_homogeneousPart l
      · exact zero_mem _
    | zero => simp
    | add u u' _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
    | smul c u _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih
  · have e₁ := h₁.proj 0
    rw [proj_of_mem one_mem_homogeneousPart, if_pos rfl, ← neg_add_cancel d,
      proj_mul_of_isDeg hu hd] at e₁
    exact e₁
  · have e₂ := h₂.proj 0
    rw [proj_of_mem he.mem, if_pos rfl, ← add_neg_cancel d, proj_isDeg_mul hu hd] at e₂
    exact e₂

/-- The degree of a mate. -/
theorem isDeg_foamMate {M₁ M₂ : List WebStep} {η ε σ : FoamCell k} {p q d : ℤ} (hη : IsDeg η p)
    (hε : IsDeg ε q) (hσ : IsDeg σ d) : IsDeg (foamMate M₁ M₂ η ε σ) (p + d + q) :=
  isDeg_mul (isDeg_mul (isDeg_whisk _ _ hη) (isDeg_whisk _ _ hσ)) (isDeg_whisk _ _ hε)

/-- **The mate of a retract is a retract.** -/
theorem mate {d : ℤ} (h : HasRetractOfDeg k n o X W e d) {ηX εX ηW εW : FoamCell k} {p q : ℤ}
    (hX : IsWebAdjoint k n o o' X Y ηX εX) (hW : IsWebAdjoint k n o o' W W' ηW εW)
    (dηX : IsDeg ηX p) (dεX : IsDeg εX (-p)) (dηW : IsDeg ηW q) (dεW : IsDeg εW (-q)) :
    HasRetractOfDeg k n o' Y W' (foamMate Y Y ηX εX e) (q - d - p) := by
  obtain ⟨u, v, hu, hv, du, dv, h₁, h₂⟩ := h
  refine ⟨foamMate Y W' ηX εW v, foamMate W' Y ηW εX u, foamMate_mem hX hW hv,
    foamMate_mem hW hX hu, of_eq (isDeg_foamMate dηX dεW dv) (by ring),
    of_eq (isDeg_foamMate dηW dεX du) (by ring), ?_, ?_⟩
  · exact (foamMate_mul hW hX hW hu hv).trans
      ((foamMate_congr hW hW h₁).trans (foamMate_one hW))
  · exact (foamMate_mul hX hW hX hv hu).trans (foamMate_congr hX hX h₂)

/-- **An idempotent absorbing a split one and absorbed by it splits.** -/
theorem absorb {m : FoamCell k} {d : ℤ} (h : HasRetractOfDeg k n o T W m d)
    (he : e ∈ foamCells k n o T T)
    (de : IsDeg e 0) (hem : FoamEq k n o T T (e * m) m) (hme : FoamEq k n o T T (m * e) e) :
    HasRetractOfDeg k n o T W e d := by
  obtain ⟨u, v, hu, hv, du, dv, h₁, h₂⟩ := h
  have hvm : FoamEq k n o T W (m * v) v := by
    have e₁ := FoamEq.mul_left hv h₁
    rw [mul_one, ← mul_assoc] at e₁
    exact (h₂.symm.mul_right hv).trans e₁
  refine ⟨u * e, v, mul_mem_cells hu he, hv, of_eq (isDeg_mul du de) (add_zero _), dv, ?_, ?_⟩
  · rw [mul_assoc]
    have e₁ := FoamEq.mul_left he hvm
    have e₂ := (hem.mul_right hv)
    rw [mul_assoc] at e₂
    exact (FoamEq.mul_left hu ((e₁.symm.trans e₂).trans hvm)).trans h₁
  · rw [← mul_assoc]
    exact (h₂.mul_right he).trans hme

end HasRetractOfDeg

end FoamCat
