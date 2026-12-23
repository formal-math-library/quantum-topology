/-
Stereographic charts of the four-sphere at the ends of an axis in the central surface.
-/
import Canon.Lemmas.Trisection.SphereTrisection
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Skein.MirrorArc
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Two charts of the 4-sphere at points of the surface of the three sectors

* `HandleCalculus.SphereExample.pole`: the stereographic chart centred at `(s, 0, 0, 0, 0)`; the
  three sectors are sector blocks in it, and the charts for `s = 1` and `s = -1` are matched by
  the inversion.
-/

open Set Metric Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.SphereExample

open Trisection.SphereTrisection

/-- The inverse stereographic projection onto the sphere less the point `(-s, 0, 0, 0, 0)`. -/
def poleVal (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 5) :=
  (capDen x)⁻¹ • !₂[s * (1 - x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2),
    2 * x 0, 2 * x 1, 2 * x 2, 2 * x 3]

theorem poleVal_mem {s : ℝ} (hs : s ^ 2 = 1) (x : EuclideanSpace ℝ (Fin 4)) :
    poleVal s x ∈ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 := by
  apply mk_mem_sphere
  have h := capDen_pos x
  simp [poleVal]
  field_simp
  unfold capDen
  linear_combination (1 - x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2) ^ 2 * hs

/-- The stereographic chart centred at `(s, 0, 0, 0, 0)`. -/
def pole (s : ℝ) (hs : s ^ 2 = 1) (x : EuclideanSpace ℝ (Fin 4)) : S4 :=
  ⟨poleVal s x, poleVal_mem hs x⟩

/-- The inverse of the chart `pole s`. -/
def poleInv (s : ℝ) (p : S4) : EuclideanSpace ℝ (Fin 4) :=
  (1 + s * (p : EuclideanSpace ℝ (Fin 5)) 0)⁻¹ •
    !₂[(p : EuclideanSpace ℝ (Fin 5)) 1, (p : EuclideanSpace ℝ (Fin 5)) 2,
      (p : EuclideanSpace ℝ (Fin 5)) 3, (p : EuclideanSpace ℝ (Fin 5)) 4]

theorem one_add_pole {s : ℝ} (hs : s ^ 2 = 1) (x : EuclideanSpace ℝ (Fin 4)) :
    1 + s * (pole s hs x : EuclideanSpace ℝ (Fin 5)) 0 = 2 / capDen x := by
  have h := capDen_pos x
  simp [pole, poleVal]
  field_simp
  unfold capDen
  linear_combination (1 - x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2) * hs

theorem poleInv_pole {s : ℝ} (hs : s ^ 2 = 1) (x : EuclideanSpace ℝ (Fin 4)) :
    poleInv s (pole s hs x) = x := by
  have h := capDen_pos x
  rw [poleInv, one_add_pole, inv_div]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [pole, poleVal] <;> field_simp

theorem pole_poleInv {s : ℝ} (hs : s ^ 2 = 1) {p : S4}
    (hp : 0 < 1 + s * (p : EuclideanSpace ℝ (Fin 5)) 0) : pole s hs (poleInv s p) = p := by
  have h := norm_eq_one p
  have hden : capDen (poleInv s p) = 2 / (1 + s * (p : EuclideanSpace ℝ (Fin 5)) 0) := by
    simp [capDen, poleInv]
    field_simp
    linear_combination h + (p : EuclideanSpace ℝ (Fin 5)) 0 ^ 2 * hs
  refine Subtype.ext ?_
  change poleVal s _ = _
  rw [poleVal, hden, inv_div]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [poleInv] <;> field_simp
  linear_combination (-s) * h +
    (2 * (p : EuclideanSpace ℝ (Fin 5)) 0 + s * (p : EuclideanSpace ℝ (Fin 5)) 0 ^ 2) * hs

theorem contMDiff_pole {s : ℝ} (hs : s ^ 2 = 1) : ContMDiff (𝓡 4) (𝓡 4) ∞ (pole s hs) := by
  have h : ContDiff ℝ ∞ (poleVal s) := by
    have hd : ContDiff ℝ ∞ capDen := by unfold capDen; fun_prop
    refine (hd.inv fun q => (capDen_pos q).ne').smul (contDiff_piLp' 2 fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  exact h.contMDiff.codRestrict_sphere (poleVal_mem hs)

/-- The chart `pole s` as a partial diffeomorphism. -/
def poleDiffeo (s : ℝ) (hs : s ^ 2 = 1) :
    PartialDiffeomorph (𝓡 4) (𝓡 4) (EuclideanSpace ℝ (Fin 4)) S4 ∞ where
  toFun := pole s hs
  invFun := poleInv s
  source := univ
  target := {p | 0 < 1 + s * (p : EuclideanSpace ℝ (Fin 5)) 0}
  map_source' q _ := by
    rw [mem_ofPred_eq, one_add_pole]
    exact div_pos two_pos (capDen_pos q)
  map_target' _ _ := mem_univ _
  left_inv' q _ := poleInv_pole hs q
  right_inv' _ hp := pole_poleInv hs hp
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const (by fun_prop)
  contMDiffOn_toFun := (contMDiff_pole hs).contMDiffOn
  contMDiffOn_invFun := fun p hp => by
    rw [mem_ofPred_eq] at hp
    have hd : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 5) => 1 + s * v 0)
        (p : EuclideanSpace ℝ (Fin 5)) := by fun_prop
    have hn : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 5) =>
        (!₂[v 1, v 2, v 3, v 4] : EuclideanSpace ℝ (Fin 4)) :=
      contDiff_piLp' 2 fun i => by fin_cases i <;> simp <;> fun_prop
    exact (((hd.inv hp.ne').smul hn.contDiffAt).contMDiffAt.comp p
      (contMDiff_coe_sphere p)).contMDiffWithinAt

theorem isLocalDiffeomorph_pole {s : ℝ} (hs : s ^ 2 = 1) :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (pole s hs) :=
  fun _ => ⟨poleDiffeo s hs, mem_univ _, fun _ _ => rfl⟩

theorem injective_pole {s : ℝ} (hs : s ^ 2 = 1) : Function.Injective (pole s hs) :=
  fun x y h => by rw [← poleInv_pole hs x, h, poleInv_pole hs y]

theorem isOpenEmbedding_pole {s : ℝ} (hs : s ^ 2 = 1) : IsOpenEmbedding (pole s hs) :=
  (isLocalDiffeomorph_pole hs).isLocalHomeomorph.isOpenEmbedding_of_injective (injective_pole hs)

theorem pole_preimage_piece {s : ℝ} (hs : s ^ 2 = 1) (c : Fin 3) :
    pole s hs ⁻¹' piece c = {x | !₂[x 2, x 3] ∈ Trisection.sector c} := by
  ext x
  have e : planePoint (pole s hs x) = (2 * (capDen x)⁻¹) • !₂[x 2, x 3] := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [planePoint, plane, planePart, pole, poleVal] <;> ring
  simp only [mem_preimage, piece, e, mem_ofPred_eq]
  exact smul_mem_sector (by have := capDen_pos x; positivity) c _

theorem range_pole {s : ℝ} (hs : s ^ 2 = 1) :
    range (pole s hs) = {pole (-s) (by simpa using hs) 0}ᶜ := by
  ext p
  have key : p = pole (-s) (by simpa using hs) 0 ↔
      1 + s * (p : EuclideanSpace ℝ (Fin 5)) 0 = 0 := by
    constructor
    · rintro rfl
      simp [pole, poleVal, capDen]
      linear_combination -hs
    · intro h
      have h0 : (p : EuclideanSpace ℝ (Fin 5)) 0 = -s := by
        linear_combination s * h - (p : EuclideanSpace ℝ (Fin 5)) 0 * hs
      have hn := norm_eq_one p
      rw [h0, neg_sq, hs] at hn
      refine Subtype.ext (PiLp.ext fun i => ?_)
      fin_cases i <;> simp [pole, poleVal, capDen, h0] <;>
        nlinarith [sq_nonneg ((p : EuclideanSpace ℝ (Fin 5)) 1),
          sq_nonneg ((p : EuclideanSpace ℝ (Fin 5)) 2),
          sq_nonneg ((p : EuclideanSpace ℝ (Fin 5)) 3),
          sq_nonneg ((p : EuclideanSpace ℝ (Fin 5)) 4)]
  rw [mem_compl_singleton_iff, Ne, key]
  constructor
  · rintro ⟨x, rfl⟩
    rw [one_add_pole]
    exact (div_pos two_pos (capDen_pos x)).ne'
  · intro h
    have hb : 0 < 1 + s * (p : EuclideanSpace ℝ (Fin 5)) 0 := by
      refine lt_of_le_of_ne ?_ (Ne.symm h)
      nlinarith [norm_eq_one p, sq_nonneg (1 + s * (p : EuclideanSpace ℝ (Fin 5)) 0),
        sq_nonneg ((p : EuclideanSpace ℝ (Fin 5)) 1), sq_nonneg ((p : EuclideanSpace ℝ (Fin 5)) 2),
        sq_nonneg ((p : EuclideanSpace ℝ (Fin 5)) 3), sq_nonneg ((p : EuclideanSpace ℝ (Fin 5)) 4)]
    exact ⟨poleInv s p, pole_poleInv hs hb⟩

theorem pole_one_eq_inversion {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) :
    pole 1 (one_pow 2) x = pole (-1) (by norm_num) (EuclideanGeometry.inversion 0 1 x) := by
  have hn : (0 : ℝ) < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    have : 0 < ‖x‖ ^ 2 := by positivity
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four] at this
  have e : EuclideanGeometry.inversion 0 1 x =
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)⁻¹ • x := by
    rw [Manifold.inversion_zero_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  refine Subtype.ext (PiLp.ext fun i => ?_)
  rw [e]
  fin_cases i <;> simp [pole, poleVal, capDen] <;> field_simp <;> ring

end HandleCalculus.SphereExample
