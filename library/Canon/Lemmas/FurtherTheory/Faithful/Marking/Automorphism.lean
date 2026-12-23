/-
The automorphisms of the extended surface group act on Teichmüller space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Points

/-!
# The relator area under automorphisms

The areas of geodesic triangles give a central extension of `SL(2, ℝ)` by the real numbers.  A
homomorphism from the extended surface group to `SL(2, ℝ)` that is trivial on the central generator
lifts to it and sends the generator to the area of the relator polygon.  So automorphisms that fix
the central generator keep the area, and they act on Teichmüller space.

## Main definition

* `FurtherTheory.Faithful.Marking.AreaLift`: the central extension.

## Main results

* `FurtherTheory.Faithful.Marking.relatorArea_comp`
* `FurtherTheory.Faithful.Marking.isTeichmullerPoint_comp`
* `FurtherTheory.Faithful.Marking.isSmoothMarkingCurve_comp`
-/

open FlatConnection QuantumRep.SUn Surface.PunctureMarking UpperHalfPlane
open scoped MatrixGroups ContDiff

noncomputable section

namespace FurtherTheory.Faithful.Marking

/-- The signed area of the geodesic triangle with corners `i`, `a • i`, `ab • i`. -/
def triangleArea (a b : SL(2, ℝ)) : ℝ :=
  geodesicAreaIntegral I (a • I) + geodesicAreaIntegral (a • I) ((a * b) • I) -
    geodesicAreaIntegral I ((a * b) • I)

theorem geodesicAreaIntegral_self (z : ℍ) : geodesicAreaIntegral z z = 0 :=
  geodesicAreaIntegral_of_re_eq rfl

/-- The signed areas satisfy the cocycle identity. -/
theorem triangleArea_add (a b c : SL(2, ℝ)) :
    triangleArea a b + triangleArea (a * b) c = triangleArea b c + triangleArea a (b * c) := by
  have h1 := geodesicAreaIntegral_smul a I (b • I)
  have h2 := geodesicAreaIntegral_smul a (b • I) ((b * c) • I)
  have h3 := geodesicAreaIntegral_smul a I ((b * c) • I)
  simp only [← mul_smul] at h1 h2 h3
  simp only [triangleArea, mul_assoc]
  linarith

@[simp]
theorem triangleArea_one_left (b : SL(2, ℝ)) : triangleArea 1 b = 0 := by
  simp [triangleArea, geodesicAreaIntegral_self]

@[simp]
theorem triangleArea_one_right (a : SL(2, ℝ)) : triangleArea a 1 = 0 := by
  simp [triangleArea, geodesicAreaIntegral_self]

@[simp]
theorem triangleArea_mul_inv (a : SL(2, ℝ)) : triangleArea a a⁻¹ = 0 := by
  simp [triangleArea, geodesicAreaIntegral_self, geodesicAreaIntegral_swap I (a • I)]

@[simp]
theorem triangleArea_inv_mul (a : SL(2, ℝ)) : triangleArea a⁻¹ a = 0 := by
  simpa using triangleArea_mul_inv a⁻¹

/-- The central extension of `SL(2, ℝ)` by `ℝ` given by the areas of triangles. -/
@[ext]
structure AreaLift where
  /-- The matrix underneath. -/
  mat : SL(2, ℝ)
  /-- The real coordinate. -/
  area : ℝ

instance : Mul AreaLift := ⟨fun x y => ⟨x.mat * y.mat, x.area + y.area + triangleArea x.mat y.mat⟩⟩

instance : One AreaLift := ⟨⟨1, 0⟩⟩

instance : Inv AreaLift := ⟨fun x => ⟨x.mat⁻¹, -x.area⟩⟩

@[simp] theorem mul_mat (x y : AreaLift) : (x * y).mat = x.mat * y.mat := rfl

@[simp] theorem mul_area (x y : AreaLift) :
    (x * y).area = x.area + y.area + triangleArea x.mat y.mat := rfl

@[simp] theorem one_mat : (1 : AreaLift).mat = 1 := rfl

@[simp] theorem one_area : (1 : AreaLift).area = 0 := rfl

@[simp] theorem inv_mat (x : AreaLift) : x⁻¹.mat = x.mat⁻¹ := rfl

@[simp] theorem inv_area (x : AreaLift) : x⁻¹.area = -x.area := rfl

instance : Group AreaLift where
  mul_assoc x y z := AreaLift.ext (mul_assoc _ _ _) (by
    have := triangleArea_add x.mat y.mat z.mat
    simp only [mul_area, mul_mat]
    linarith)
  one_mul x := AreaLift.ext (one_mul _) (by simp)
  mul_one x := AreaLift.ext (mul_one _) (by simp)
  inv_mul_cancel x := AreaLift.ext (inv_mul_cancel _) (by simp)

/-- The lift of an element with real coordinate zero. -/
def flatLift (a : SL(2, ℝ)) : AreaLift := ⟨a, 0⟩

/-- The central copy of `ℝ`. -/
def centralHom : Multiplicative ℝ →* AreaLift where
  toFun t := ⟨1, t.toAdd⟩
  map_one' := rfl
  map_mul' s t := AreaLift.ext (one_mul 1).symm (by simp)

theorem centralHom_comm (t : Multiplicative ℝ) (x : AreaLift) :
    centralHom t * x = x * centralHom t :=
  AreaLift.ext (by simp [centralHom]) (by simp [centralHom, add_comm])

/-- The product of a list of lifts with coordinate zero carries the area of the polygon of the
prefixes. -/
theorem area_prod (L : List SL(2, ℝ)) :
    (L.map flatLift).prod.mat = L.prod ∧
    (L.map flatLift).prod.area =
      ∑ j ∈ Finset.range L.length, geodesicAreaIntegral ((L.take j).prod • I)
        ((L.take (j + 1)).prod • I) - geodesicAreaIntegral I (L.prod • I) := by
  induction L using List.reverseRecOn with
  | nil => simp [geodesicAreaIntegral_self]
  | append_singleton L l ih =>
    have htake : ∀ j ≤ L.length, (L ++ [l]).take j = L.take j := fun j hj =>
      List.take_append_of_le_length hj
    have hm : ((L ++ [l]).map flatLift).prod = (L.map flatLift).prod * flatLift l := by simp
    refine ⟨by simp [ih.1, flatLift], ?_⟩
    rw [hm, List.length_append, List.length_singleton, Finset.sum_range_succ,
      Finset.sum_congr rfl (g := fun j => geodesicAreaIntegral ((L.take j).prod • I)
        ((L.take (j + 1)).prod • I)) fun j hj => by
          rw [htake j (Finset.mem_range.1 hj).le, htake (j + 1) (Finset.mem_range.1 hj)],
      htake _ le_rfl, List.take_length, List.take_of_length_le (by simp), List.prod_append,
      List.prod_singleton]
    simp only [mul_area, ih.1, ih.2, flatLift, triangleArea]
    ring

variable {g : ℕ}

/-- The relator, read in the lifts with coordinate zero of the generators, is the area. -/
theorem lift_flatLift_surfaceWord {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : h (SurfaceGroupExtension.centre g) = 1) :
    FreeGroup.lift (fun x => flatLift (markedGenerator h x)) (FreeGroup.mk (surfaceWord g)) =
      centralHom (Multiplicative.ofAdd (relatorArea h I)) := by
  have hL : ((surfaceWord g).map fun y =>
      cond y.2 (flatLift (markedGenerator h y.1)) (flatLift (markedGenerator h y.1))⁻¹) =
      ((surfaceWord g).map fun y =>
        cond y.2 (markedGenerator h y.1) (markedGenerator h y.1)⁻¹).map flatLift := by
    rw [List.map_map]
    exact List.map_congr_left fun y _ => by
      rcases y with ⟨x, b⟩
      cases b
      · exact AreaLift.ext rfl (by simp [flatLift])
      · rfl
  rw [FreeGroup.lift_mk, hL]
  have hp := area_prod ((surfaceWord g).map fun y =>
    cond y.2 (markedGenerator h y.1) (markedGenerator h y.1)⁻¹)
  rw [prod_relator, hc, List.length_map] at hp
  refine AreaLift.ext hp.1 (hp.2.trans ?_)
  simp only [one_smul, geodesicAreaIntegral_self, sub_zero, centralHom, MonoidHom.coe_mk,
    OneHom.coe_mk, toAdd_ofAdd, relatorArea, relatorVertex_eq]

/-- The lift of `h` to the extension, sending the central generator to the area. -/
def areaLiftHom (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hc : h (SurfaceGroupExtension.centre g) = 1) : SurfaceGroupExtension g →* AreaLift :=
  PresentedGroup.toGroup (f := fun o => o.elim
      (centralHom (Multiplicative.ofAdd (relatorArea h I)))
      fun x => flatLift (markedGenerator h x)) <| by
    rintro r (rfl | ⟨x, rfl⟩)
    · rw [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one, Option.elim_none,
        ← MonoidHom.comp_apply]
      refine Eq.trans ?_ (lift_flatLift_surfaceWord hc)
      congr 1
      exact FreeGroup.ext_hom _ _ fun x => by simp
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Option.elim_none, Option.elim_some,
        centralHom_comm, mul_inv_cancel_right, mul_inv_cancel]

theorem mat_areaLiftHom (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hc : h (SurfaceGroupExtension.centre g) = 1) (y : SurfaceGroupExtension g) :
    (areaLiftHom h hc y).mat = h y := by
  let π : AreaLift →* SL(2, ℝ) := ⟨⟨AreaLift.mat, rfl⟩, fun _ _ => rfl⟩
  refine DFunLike.congr_fun (f := π.comp (areaLiftHom h hc)) (g := h) ?_ y
  refine PresentedGroup.ext fun o => ?_
  rw [MonoidHom.comp_apply, areaLiftHom, PresentedGroup.toGroup.of]
  rcases o with - | x
  · exact hc.symm
  · rfl

/-- **An automorphism that fixes the central generator keeps the area of the relator polygon.** -/
theorem relatorArea_comp {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : h (SurfaceGroupExtension.centre g) = 1) (α : SurfaceGroupExtension.centreAut g) :
    relatorArea (h.comp α.1.toMonoidHom) I = relatorArea h I := by
  set h' := h.comp α.1.toMonoidHom with hh'
  have hα : α.1 (SurfaceGroupExtension.centre g) = SurfaceGroupExtension.centre g := α.2
  have hc' : h' (SurfaceGroupExtension.centre g) = 1 := by
    rw [hh', MonoidHom.comp_apply]
    exact (congrArg h hα).trans hc
  let ψ := (areaLiftHom h hc).comp α.1.toMonoidHom
  let F : FreeGroup (Fin g × Fin 2) →* AreaLift :=
    FreeGroup.lift fun x => flatLift (markedGenerator h' x)
  let χ : FreeGroup (Fin g × Fin 2) →* Multiplicative ℝ :=
    FreeGroup.lift fun x => Multiplicative.ofAdd (ψ (PresentedGroup.of (some x))).area
  let F' : FreeGroup (Fin g × Fin 2) →* AreaLift :=
    { toFun := fun w => F w * centralHom (χ w)
      map_one' := by simp
      map_mul' := fun v w => by
        rw [map_mul F, map_mul χ, map_mul centralHom, mul_assoc (F v), ← mul_assoc (F w),
          ← centralHom_comm (χ v) (F w)]
        simp only [mul_assoc] }
  have hF' : F' = ψ.comp (freeToExtension g) := by
    refine FreeGroup.ext_hom _ _ fun x => ?_
    show F (FreeGroup.of x) * centralHom (χ (FreeGroup.of x)) =
      ψ (freeToExtension g (FreeGroup.of x))
    simp only [F, χ, FreeGroup.lift_apply_of, freeToExtension]
    refine AreaLift.ext ?_ ?_
    · exact (mul_one _).trans (mat_areaLiftHom h hc _).symm
    · simp [flatLift, centralHom, PresentedGroup.of]
  have hχ : χ (FreeGroup.mk (surfaceWord g)) = 1 := by
    simp only [χ, FreeGroup.lift_mk, surfaceWord]
    induction List.finRange g with
    | nil => rfl
    | cons i L ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ih, mul_one]
      simp [mul_comm]
  have hrel : F' (FreeGroup.mk (surfaceWord g)) = ψ (SurfaceGroupExtension.centre g) := by
    rw [hF', ← freeToExtension_word]
    rfl
  have hψ : ψ (SurfaceGroupExtension.centre g) =
      centralHom (Multiplicative.ofAdd (relatorArea h I)) := by
    show areaLiftHom h hc (α.1 (SurfaceGroupExtension.centre g)) = _
    rw [hα]
    exact PresentedGroup.toGroup.of _
  have e : F (FreeGroup.mk (surfaceWord g)) * centralHom (χ (FreeGroup.mk (surfaceWord g))) =
      centralHom (Multiplicative.ofAdd (relatorArea h I)) := hrel.trans hψ
  rw [hχ, map_one, mul_one] at e
  exact congrArg AreaLift.area ((lift_flatLift_surfaceWord hc').symm.trans e)

/-- **The automorphisms of the extension that fix the central generator act on Teichmüller
space.** -/
theorem isTeichmullerPoint_comp {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (α : SurfaceGroupExtension.centreAut g) :
    IsTeichmullerPoint (h.comp α.1.toMonoidHom) := by
  have hα : α.1 (SurfaceGroupExtension.centre g) = SurfaceGroupExtension.centre g := α.2
  refine ⟨(congrArg h hα).trans hh.1, ?_, ?_, (relatorArea_comp hh.1 α).symm ▸ hh.2.2.2⟩
  · rw [← Subgroup.comap_comap, hh.2.1]
    ext x
    simp only [Subgroup.mem_comap, Subgroup.mem_zpowers_iff]
    refine exists_congr fun k => ?_
    conv_rhs => rw [← α.1.injective.eq_iff, map_zpow, hα]
    rfl
  · rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 α.1.surjective, ← MonoidHom.range_eq_map]
    exact hh.2.2.1

/-- Along a smooth path of marked representations the value at every element is smooth. -/
theorem contDiff_apply {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (y : SurfaceGroupExtension g) :
    ∀ i j, ContDiff ℝ ∞ fun t => ((c t) y).1 i j := by
  let F (t : ℝ) : FreeGroup (Option (Fin g × Fin 2)) →* SL(2, ℝ) :=
    (c t).comp (PresentedGroup.mk (surfaceExtensionRels g))
  suffices h : ∀ w i j, ContDiff ℝ ∞ fun t => (F t w).1 i j by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective (surfaceExtensionRels g) y
    exact h w
  intro w
  induction w using FreeGroup.induction_on with
  | C1 =>
    intro i j
    simp only [map_one]
    exact contDiff_const (c := (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
  | of o =>
    intro i j
    rcases o with - | x
    · have hJ : ∀ t, F t (FreeGroup.of none) = 1 := fun t => (hc.1 t).1
      simp only [hJ]
      exact contDiff_const (c := (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
    · exact hc.2 x i j
  | inv_of o ih =>
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [map_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue, Fin.mk_one, Fin.zero_eta]
    · exact ih 1 1
    · exact (ih 0 1).neg
    · exact (ih 1 0).neg
    · exact ih 0 0
  | mul v w hv hw =>
    intro i j
    simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    exact ContDiff.sum fun l _ => (hv i l).mul (hw l j)

/-- The automorphisms that fix the central generator carry smooth paths in Teichmüller space to
smooth paths. -/
theorem isSmoothMarkingCurve_comp {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (α : SurfaceGroupExtension.centreAut g) :
    IsSmoothMarkingCurve fun t => (c t).comp α.1.toMonoidHom :=
  ⟨fun t => isTeichmullerPoint_comp (hc.1 t) α, fun _ i j => contDiff_apply hc _ i j⟩

end FurtherTheory.Faithful.Marking

end
