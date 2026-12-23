/-
The birth of a diamond acts as its cup.
-/
import Canon.Lemmas.FoamCategories.Lasagna.BirthFoam
import Canon.Lemmas.FoamCategories.Lasagna.DiamondSteps
import Canon.Lemmas.FoamCategories.Lasagna.FoamMapMoved

/-!
# The birth foam and the cup

The birth foam of the diamond and the polygon step round it are one triangulation in two places:
the membrane of the step is the cone of the birth pushed flat.  So they have the same map.

* `FoamCat.foamMap_birthBetween`: the statement.
-/

open GlFoam GlFoam.Triangulation Set

namespace FoamCat

open Classical in
/-- The heights over a point of the plane moved: over the corners `3/4` to `1/2`, over the middles
of the sides `7/8` to `3/4`. -/
noncomputable def flattenLevel (x : ℝ × ℝ) : ℝ ≃ ℝ :=
  if x = 0 then Equiv.refl _ else
    if x.1 = 0 ∨ x.2 = 0 then Equiv.swap (3 / 4) (1 / 2) else Equiv.swap (7 / 8) (3 / 4)

/-- The bijection of space that pushes the cone of the birth flat. -/
noncomputable def flatten : (ℝ × ℝ) × ℝ ≃ (ℝ × ℝ) × ℝ :=
  Equiv.prodShear (Equiv.refl _) flattenLevel

/-- It fixes the planes and all beyond. -/
theorem flatten_of_outside (v : (ℝ × ℝ) × ℝ) (hv : v.2 ≤ 0 ∨ 1 ≤ v.2) : flatten v = v := by
  refine Prod.ext rfl ?_
  show flattenLevel v.1 v.2 = v.2
  unfold flattenLevel
  split_ifs
  · rfl
  all_goals
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> rcases hv with h | h <;> intro e <;>
      rw [e] at h <;> norm_num at h

/-- It pushes the wall over a side down to the middle plane. -/
theorem flatten_wall (j i : Fin 4) (k : Fin 3) :
    flatten (collarFan (diamondCorner j) (diamondCorner (j + 1)) 1 (1 - 1 / 4) i k) =
      collarFan (diamondCorner j) (diamondCorner (j + 1)) 1 (1 / 2) i k := by
  fin_cases j <;> fin_cases i <;> fin_cases k <;>
    simp [flatten, flattenLevel, collarFan, diamondCorner, Prod.ext_iff, Equiv.swap_apply_def] <;>
    norm_num

/-- It pushes the cone over a side into the membrane. -/
theorem flatten_cone (j : Fin 4) (k : Fin 3) :
    flatten (birthVertex ⟨16 + j, by omega⟩ k) =
      ![(diamondCorner j, 1 / 2), (diamondCorner (j + 1), 1 / 2), ((0 : ℝ × ℝ), 1 / 2)] k := by
  fin_cases j <;> fin_cases k <;>
    simp [flatten, flattenLevel, birthVertex, birthTriangle, birthPoint, birthGrid, diamondCorner,
      Prod.ext_iff, Equiv.swap_apply_def] <;>
    norm_num

/-- **The birth foam of the diamond has the map of the cup round it.** -/
theorem foamMap_birthBetween (N : ℕ) {Γ : PlaneWeb} (hΓ : IsDiamondWeb Γ) :
    StateSpace.foamMap N ℤ (birthBetween hΓ) = StateSpace.foamMap N ℤ
      (FoamBetween.polygonStep (hΓ.isPolygonStep (Γ₀ := PlaneWeb.empty) Fin.isEmpty) 1) := by
  classical
  set h := hΓ.isPolygonStep (Γ₀ := PlaneWeb.empty) Fin.isEmpty
  set U := FoamBetween.polygonStep h 1
  obtain ⟨σ, hσ⟩ := hΓ.exists_sideEquiv
  let f : Fin 20 → Fin (polygonSize PlaneWeb.empty Γ 4) := fun t =>
    if ht : (t : ℕ) < 16 then
      polygonUpper PlaneWeb.empty Γ 4 (σ.symm ⟨(t : ℕ) / 4, by omega⟩, ⟨(t : ℕ) % 4, by omega⟩)
    else polygonMembrane PlaneWeb.empty Γ ⟨(t : ℕ) - 16, by omega⟩
  have hf : ∀ t k, U.vertex (f t) k = flatten (birthVertex t k) := fun t k => by
    show polygonVertex PlaneWeb.empty Γ diamondCorner 0 (f t) k = _
    simp only [f]
    split_ifs with ht
    · obtain ⟨j, i, rfl⟩ : ∃ j i : Fin 4, t = ⟨4 * j + i, by clear ht; omega⟩ :=
        ⟨⟨(t : ℕ) / 4, by omega⟩, ⟨(t : ℕ) % 4, by omega⟩,
          Fin.ext (Nat.div_add_mod (t : ℕ) 4).symm⟩
      have hj : (⟨(4 * (j : ℕ) + i) / 4, by omega⟩ : Fin 4) = j := Fin.ext (by simp; omega)
      have hi : (⟨(4 * (j : ℕ) + i) % 4, by omega⟩ : Fin 4) = i := Fin.ext (by simp)
      rw [hj, hi, polygonVertex_upper, (hσ _).1, (hσ _).2, Equiv.apply_symm_apply,
        birthVertex_wall, flatten_wall]
    · obtain ⟨j, rfl⟩ : ∃ j : Fin 4, t = ⟨16 + j, by clear ht; omega⟩ :=
        ⟨⟨(t : ℕ) - 16, by omega⟩, Fin.ext (by simp; omega)⟩
      rw [polygonVertex_membrane, flatten_cone]
      simp only [Nat.add_sub_cancel_left, Fin.eta]
  have hinj : Function.Injective f := fun t t' e =>
    birthFoam.triangle_injective (congrArg (Finset.image · Finset.univ) (funext fun k =>
      flatten.injective ((hf t k).symm.trans ((congrArg (U.vertex · k) e).trans (hf t' k)))))
  have hcard : Fintype.card (Fin 20) = Fintype.card (Fin (polygonSize PlaneWeb.empty Γ 4)) := by
    have h4 : Γ.numEdges = 4 := by simpa using Fintype.card_congr σ
    simp [polygonSize, h4, PlaneWeb.empty]
  let tri := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩)
  have htr : IsTransport birthVertex id U.vertex id tri flatten :=
    ⟨tri.injective, flatten.injective, hf, fun _ => rfl⟩
  have hbind : ∀ s : Fin 20 × Fin 3, ¬IsBinding U.vertex (tri s.1, s.2) := fun s => by
    rw [IsBinding, htr.card_sidesAlong_map (w := tail birthVertex s) (Sym2.mem_mk_left _ _)
      fun t _ => ⟨tri.symm t, tri.apply_symm_apply t⟩]
    exact not_isBinding_birth s
  let e : (birthBetween hΓ).toFoam.Relabelling U.toFoam :=
    { tri := tri
      point := flatten
      shift := fun _ => 0
      injOn := flatten.injective.injOn
      vertex_eq := fun t k => by rw [add_zero]; exact hf t k
      next_eq := fun s => by
        simp only [add_zero]
        exact U.prev_of_not_binding _ (hbind s)
      thickness_eq := fun t => by
        show polygonLabel PlaneWeb.empty Γ 4 1 (f t) = 1
        simp only [f]
        split_ifs with ht
        · rw [polygonLabel_upper]
          exact (hΓ.1 _).1
        · exact polygonLabel_membrane _ }
  refine foamMap_eq_of_relabelling flatten flatten_of_outside e (fun _ _ => rfl)
    fun c => ?_
  refine (h.numerator_polygonStep 1 (e.colouringEquiv N c)).trans ?_
  rw [OneMemClass.coe_one, map_one]
  exact (Finset.prod_eq_one fun _ _ => map_one _).symm

end FoamCat
