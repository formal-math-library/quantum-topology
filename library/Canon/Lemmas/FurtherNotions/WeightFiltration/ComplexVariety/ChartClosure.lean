/-
The Zariski closure of the points of a complex variety in a product of projective spaces.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.CoordinateRatio
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Basic

/-!
# Projective closures of affine charts

The coordinates of an affine chart embed it in a projective space.  The points that lie in all of
finitely many charts, and outside of one more Zariski open set, go to the product of the projective
spaces.  A point of the Zariski closure of their images that is not at infinity in some chart is the
image of one point of the variety, and is not at infinity in any chart that contains this point.

## Main definitions

* `FurtherNotions.WeightFiltration.AffineChart X`: an affine chart of the variety `X`.
* `FurtherNotions.WeightFiltration.AffineChart.IsImage H p`: `H` is the image of the point `p` in the
  projective closure of the chart.
* `FurtherNotions.WeightFiltration.chartImages O F`, `FurtherNotions.WeightFiltration.chartClosure O F`: the
  images of points of all the charts outside of `O`, and their Zariski closure.

## Main results

* `FurtherNotions.WeightFiltration.exists_isImage_of_mem_chartClosure`,
  `FurtherNotions.WeightFiltration.eq_of_isImage`: members of the closure are images of one point.
* `FurtherNotions.WeightFiltration.isImage_of_mem`: this point has its image in every chart around it.
-/

open FurtherTheory Module MvPolynomial Module.Grassmannian Set

namespace FurtherNotions.WeightFiltration

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M}

/-- The affine coordinates of a point of a projective space; they are `0` at infinity. -/
noncomputable def affineCoord {n : ℕ} (H : Grassmannian ℂ (Fin (n + 1) → ℂ) 1) (i : Fin n) : ℂ :=
  coordRatio H 0 i.succ

/-- An affine chart of a variety. -/
structure AffineChart (X : ComplexVariety M) where
  /-- The points of the chart. -/
  domain : Set M
  /-- The number of coordinates. -/
  rank : ℕ
  /-- The coordinates. -/
  coord : M → Fin rank → ℂ
  isAffineChart : IsRegularChart X.IsRegularAt domain coord

namespace AffineChart

variable {c : AffineChart X} {H : Grassmannian ℂ (Fin (c.rank + 1) → ℂ) 1} {p : M}

variable (c) in
/-- The point `p` lies in the chart and `H` is its image in the projective closure. -/
def IsImage (H : Grassmannian ℂ (Fin (c.rank + 1) → ℂ) 1) (p : M) : Prop :=
  coordRatio H 0 0 ≠ 0 ∧ p ∈ c.domain ∧ c.coord p = affineCoord H

/-- A point with an image in the projective closure of a chart lies in the chart. -/
theorem IsImage.mem (h : c.IsImage H p) : p ∈ c.domain := h.2.1

/-- Every point of the chart has an image. -/
theorem exists_image (h : p ∈ c.domain) : ∃ H, c.IsImage H p := by
  obtain ⟨W, hW⟩ := exists_homogeneousCoord_eq
    (x := (Fin.cons 1 (c.coord p) : Fin (c.rank + 1) → ℂ)) fun h0 => one_ne_zero (congrFun h0 0)
  refine ⟨W.1, ?_, h, funext fun i => ?_⟩
  · simp [coordRatio_eq hW, homogeneousCoord_rowForm]
  · simp [affineCoord, coordRatio_eq hW, homogeneousCoord_rowForm]

variable (c) in
/-- The polynomials whose values are the homogeneous coordinates of the image of a point. -/
noncomputable def polynomial : Fin (c.rank + 1) → MvPolynomial (Fin c.rank) ℂ :=
  Fin.cons 1 MvPolynomial.X

/-- The homogeneous coordinates of the image of a point are proportional to the values of
polynomials. -/
theorem IsImage.coordRatio_eq (h : c.IsImage H p) (i l : Fin (c.rank + 1)) :
    coordRatio H i l = coordRatio H i 0 * eval (c.coord p) (c.polynomial l) := by
  rw [← coordRatio_mul_coordRatio h.1 i l]
  congr 1
  refine Fin.cases ?_ (fun s => ?_) l
  · rw [coordRatio_self h.1]
    exact (map_one _).symm
  · exact (congrFun h.2.2 s).symm.trans (eval_X _).symm

/-- A point whose values are proportional to the homogeneous coordinates of `H` has the image
`H`. -/
theorem isImage_of_coordRatio_eq (hp : p ∈ c.domain) {i : Fin (c.rank + 1)}
    (hi : coordRatio H i i ≠ 0)
    (h : ∀ l, coordRatio H i l = coordRatio H i 0 * eval (c.coord p) (c.polynomial l)) :
    c.IsImage H p := by
  have hi0 : coordRatio H i 0 ≠ 0 := left_ne_zero_of_mul (h i ▸ hi)
  have h0 := coordRatio_self_ne_zero hi0
  refine ⟨h0, hp, funext fun s => mul_left_cancel₀ hi0 ?_⟩
  rw [affineCoord, coordRatio_mul_coordRatio h0, h s.succ]
  exact congrArg _ (eval_X _).symm

end AffineChart

section Closure

variable {ι : Type*} {c : ι → AffineChart X} {O : Set M} {V : Type*} [AddCommGroup V]
  [Module ℂ V] {a b : ℕ} {T : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}
  {F : ∀ j, T → Grassmannian ℂ (Fin ((c j).rank + 1) → ℂ) 1}

/-- The members of `T` that are images of a point of all the charts outside of `O`. -/
def chartImages (O : Set M) (F : ∀ j, T → Grassmannian ℂ (Fin ((c j).rank + 1) → ℂ) 1) :
    Set T :=
  {W | ∃ p ∉ O, ∀ j, (c j).IsImage (F j W) p}

/-- The Zariski closure of the images. -/
def chartClosure (O : Set M) (F : ∀ j, T → Grassmannian ℂ (Fin ((c j).rank + 1) → ℂ) 1) :
    Set T :=
  {W | ∀ C, IsZariskiClosedPair C → Subtype.val '' chartImages O F ⊆ C → W.1 ∈ C}

/-- The closure of the images is Zariski closed. -/
theorem isZariskiClosedPair_chartClosure (hT : IsZariskiClosedPair T) :
    IsZariskiClosedPair (Subtype.val '' chartClosure O F) := by
  convert isZariskiClosedPair_iInter (S := fun C : {C // IsZariskiClosedPair C ∧
    Subtype.val '' chartImages O F ⊆ C} => C.1) fun C => C.2.1 using 1
  ext W
  rw [mem_iInter]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨W, hW, rfl⟩ C
    exact hW C.1 C.2.1 C.2.2
  · exact ⟨⟨W, h ⟨T, hT, by rintro _ ⟨W, -, rfl⟩; exact W.2⟩⟩, fun C hC hA => h ⟨C, hC, hA⟩, rfl⟩

variable (hF : ∀ j, IsRegularMap (F j)) {W : T} (hW : W ∈ chartClosure O F) {j k : ι} {p q : M}

include hF

/-- Off infinity, a polynomial in the coordinates is locally a quotient of polynomials. -/
theorem isQuotientAt_coord (h : coordRatio (F j W) 0 0 ≠ 0) (G : MvPolynomial (Fin (c j).rank) ℂ) :
    IsQuotientAt Subtype.val (fun W => eval (affineCoord (F j W)) G) W.1 :=
  isQuotientAt_eval (fun _ => isQuotientAt_coordRatio (hF j) h _) G

include hW

/-- A member of the closure that is not at infinity in a chart is the image of a point. -/
theorem exists_isImage_of_mem_chartClosure (h : coordRatio (F j W) 0 0 ≠ 0) :
    ∃ p, (c j).IsImage (F j W) p := by
  obtain ⟨S, hS⟩ := (c j).isAffineChart.2.2.1
  obtain ⟨p, hp, hpW⟩ : affineCoord (F j W) ∈ (c j).coord '' (c j).domain := by
    refine hS ▸ fun G hG => (isQuotientAt_coord hF h G).eq_of_eqOn isQuotientAt_zero ?_ hW
    rintro W' ⟨p, -, hp⟩
    show eval (affineCoord (F j W')) G = 0
    rw [← (hp j).2.2]
    exact (hS ▸ mem_image_of_mem _ (hp j).mem) G hG
  exact ⟨p, h, hp, hpW⟩

/-- This point lies outside of `O`. -/
theorem notMem_of_isImage (hO : ∀ x ∈ O, X.IsRegularAt (O.indicator 1) x)
    (hp : (c j).IsImage (F j W) p) : p ∉ O := by
  intro hpO
  obtain ⟨_, G, hG, hGO⟩ := (c j).isAffineChart.exists_fraction hp.mem (hO p hpO) hpO (hO p hpO)
  refine hG ?_
  rw [hp.2.2]
  refine (isQuotientAt_coord hF hp.1 G).eq_of_eqOn isQuotientAt_zero ?_ hW
  rintro W' ⟨q, hq, hqW⟩
  show eval (affineCoord (F j W')) G = 0
  rw [← (hqW j).2.2]
  exact (hGO q (hqW j).mem).2 hq

/-- A point of a further chart has its image there. -/
theorem isImage_of_mem (hp : (c j).IsImage (F j W) p) (hk : p ∈ (c k).domain) :
    (c k).IsImage (F k W) p := by
  obtain ⟨i, hi⟩ := exists_coordRatio_ne_zero (F k W)
  refine AffineChart.isImage_of_coordRatio_eq hk hi fun l => ?_
  obtain ⟨R, G, hG, hGR⟩ := (c j).isAffineChart.exists_fraction hp.mem
    ((c k).isAffineChart.isRegularAt_eval hk ((c k).polynomial l)) hk
    ((c k).isAffineChart.isRegularAt_indicator hk subset_rfl)
  have h := ((isQuotientAt_coord hF hp.1 G).mul (isQuotientAt_coordRatio (hF k) hi l)).eq_of_eqOn
    ((isQuotientAt_coord hF hp.1 R).mul (isQuotientAt_coordRatio (hF k) hi 0)) ?_ hW
  · simp only [← hp.2.2, ← (hGR p hp.mem).1] at h
    refine mul_left_cancel₀ hG ?_
    linear_combination h
  · rintro W' ⟨q, -, hq⟩
    show eval (affineCoord (F j W')) G * coordRatio (F k W') i l =
      eval (affineCoord (F j W')) R * coordRatio (F k W') i 0
    rw [← (hq j).2.2, ← (hGR q (hq j).mem).1, (hq k).coordRatio_eq i l]
    ring

/-- The images in two charts come from one point, as the variety is Hausdorff. -/
theorem eq_of_isImage (hp : (c j).IsImage (F j W) p) (hq : (c k).IsImage (F k W) q) : p = q := by
  by_contra hpq
  have := X.t2Space
  obtain ⟨P, hP, hP0⟩ :=
    (c j).isAffineChart.exists_eval_ne_zero (c k).isAffineChart hp.mem hq.mem hpq
  refine hP ?_
  have hf : IsQuotientAt Subtype.val
      (fun W => eval (Sum.elim (affineCoord (F j W)) (affineCoord (F k W))) P) W.1 :=
    isQuotientAt_eval (fun s => by
      rcases s with s | s
      · exact isQuotientAt_coordRatio (hF j) hp.1 _
      · exact isQuotientAt_coordRatio (hF k) hq.1 _) P
  rw [hp.2.2, hq.2.2]
  refine hf.eq_of_eqOn isQuotientAt_zero ?_ hW
  rintro W' ⟨r, -, hr⟩
  show eval (Sum.elim (affineCoord (F j W')) (affineCoord (F k W'))) P = 0
  rw [← (hr j).2.2, ← (hr k).2.2]
  exact hP0 r ⟨(hr j).mem, (hr k).mem⟩

end Closure

end FurtherNotions.WeightFiltration
