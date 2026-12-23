import Canon.Lemmas.InfinityCat.CoherentTriangle
import Canon.Lemmas.FactorizationHomology.CubeFamilies
import Canon.Lemmas.FactorizationHomology.Properties.Exact
import Canon.Lemmas.FactorizationHomology.RectilinearFamilies

/-!
# A half interval that slides through the interval

The half `(-1, 0)` of the interval slides to the other half `(0, 1)`.  This path of rectilinear
embeddings is the homotopy of a triangle of the families of unions of intervals, the simplest one
whose homotopy is not constant.

## Main definitions and results

* `FurtherNotions.triangle_mem_cubeFamilies`: triangles of families of unions of cubes from a path of
  rectilinear morphisms.
* `FurtherNotions.slide t`: the half interval at the point `t` of the path.
* `FurtherNotions.slideTriangle`: the triangle with this path.
-/

universe w

open CategoryTheory FactorizationHomology Opposite
open scoped Simplicial

noncomputable section

namespace FurtherNotions

variable {n : ℕ} {X Y Z : FrFam.{w} n}

/-- At a point where two simplices of morphisms are rectilinear, so is their composite. -/
theorem isRectilinear_sHomComp {d : SimplexCategoryᵒᵖ} (x : (SimplicialCategory.sHom X Y).obj d)
    (y : (SimplicialCategory.sHom Y Z).obj d) (t : stdSimplex ℝ (Fin (d.unop.len + 1)))
    (hx : FrFam.Hom.IsRectilinear (FrFam.simplexMap x t))
    (hy : FrFam.Hom.IsRectilinear (FrFam.simplexMap y t)) :
    FrFam.Hom.IsRectilinear
      (FrFam.simplexMap ((SimplicialCategory.sHomComp X Y Z).app d (x, y)) t) :=
  (FrFam.simplexMap_sComp x y t).symm ▸ hx.comp hy

/-- A triangle of rectilinear morphisms between families of unions of cubes whose homotopy is
rectilinear at every point lies in the families of unions of cubes. -/
theorem triangle_mem_cubeFamilies (f : X ⟶ Y) (hf : FrFam.Hom.IsRectilinear f) (g : Y ⟶ Z)
    (hg : FrFam.Hom.IsRectilinear g) (hX : FrFam.Hom.IsRectilinear (𝟙 X))
    (hY : FrFam.Hom.IsRectilinear (𝟙 Y)) (hZ : FrFam.Hom.IsRectilinear (𝟙 Z))
    (e : (SimplicialCategory.sHom X Z) _⦋1⦌)
    (he : (SimplicialCategory.sHom X Z).δ 0 e = SimplicialCategory.homEquiv' X Z (f ≫ g))
    (hr : ∀ t, FrFam.Hom.IsRectilinear (FrFam.simplexMap e t)) :
    (CoherentNerve.triangle f g e he : (FrOp.{w} n) _⦋2⦌) ∈
      (cubeFamilies.{w} n).obj (op ⦋2⦌) := by
  have hx : ∀ (a b : ULift (Fin 3)) (h : a ≤ b), FrFam.Hom.IsRectilinear
      ((CoherentNerve.triangleChain f g).map (homOfLE h)) := by
    rintro ⟨a⟩ ⟨b⟩ h
    fin_cases a <;> fin_cases b
    · exact hX
    · exact hf
    · exact hf.comp hg
    · exact absurd h (by decide)
    · exact hY
    · exact hg
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact hZ
  have hc : ∀ (a b : ULift (Fin 3)) (h : a ≤ b) (d : SimplexCategoryᵒᵖ) t,
      FrFam.Hom.IsRectilinear (FrFam.simplexMap
        (CoherentNerve.constSimplex ((CoherentNerve.triangleChain f g).map (homOfLE h)) d) t) :=
    fun a b h d t => (FrFam.simplexMap_constSimplex _ d t).symm ▸ hx a b h
  intro i j d σ t
  change FrFam.Hom.IsRectilinear (FrFam.simplexMap
    ((CoherentNerve.triangleMap (a := (⟨0⟩ : ULift (Fin 3))) (b := ⟨2⟩)
      (CoherentNerve.triangleChain f g) ⟨1⟩ e i j).app d σ) t)
  by_cases h : i.as ≤ (⟨0⟩ : ULift (Fin 3)) ∧ (⟨2⟩ : ULift (Fin 3)) ≤ j.as
  · rw [CoherentNerve.triangleMap_app_of (a := (⟨0⟩ : ULift (Fin 3))) (b := ⟨2⟩)
      (CoherentNerve.triangleChain f g) ⟨1⟩ e h d σ]
    exact isRectilinear_sHomComp _ _ t (hc _ _ h.1 d t)
      (isRectilinear_sHomComp _ _ t (hr _) (hc _ _ h.2 d t))
  · rw [CoherentNerve.triangleMap_app_of_not (a := (⟨0⟩ : ULift (Fin 3))) (b := ⟨2⟩)
      (CoherentNerve.triangleChain f g) ⟨1⟩ e h (SimplicialThickening.Path.le
        ((σ : ComposableArrows (i ⟶ j) d.unop.len).obj 0)) d σ]
    exact hc _ _ _ d t

/-- The half of the interval `(-1, 1)` with the centre `t 1 - 1 / 2`, for a point `t` of the edge:
it slides from `(-1, 0)` to `(0, 1)`. -/
def slide (t : stdSimplex ℝ (Fin 2)) : RectMap 1 :=
  ⟨(fun _ => 1 / 2, fun _ => t.1 1 - 1 / 2), fun _ => ⟨by norm_num, by
    have h₀ := t.2.1 1
    have h₁ := t.2.1 0
    have h₂ := t.2.2
    rw [Fin.sum_univ_two] at h₂
    have : abs (t.1 1 - 1 / 2) ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith⟩⟩

/-- The half interval moves continuously. -/
theorem continuous_slide : Continuous slide :=
  Continuous.subtype_mk (continuous_const.prodMk
    (continuous_pi fun _ => ((continuous_apply 1).comp continuous_subtype_val).sub
      continuous_const)) _

/-- The path of the sliding half interval, an edge of the space of morphisms. -/
def slideEdge : (SimplicialCategory.sHom (FrFam.single.{w} (Sum.inl 1 : Piece 1))
    (FrFam.single (Sum.inl 1))) _⦋1⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of (FrFam.single.{w} (Sum.inl 1 : Piece 1) ⟶
    FrFam.single (Sum.inl 1))) (op ⦋1⦌)).symm
      ⟨fun t => FrFam.singleHom (Emb1.ofRect (slide t)),
        FrFam.continuous_singleHom.comp (Emb1.continuous_ofRect.comp continuous_slide)⟩

/-- The right half of the interval. -/
def rightHalf : RectMap 1 :=
  ⟨(fun _ => 1 / 2, fun _ => 1 / 2), fun _ => by norm_num⟩

/-- The path ends at the right half of the interval. -/
theorem δ_zero_slideEdge :
    (SimplicialCategory.sHom _ _).δ 0 slideEdge.{w} = SimplicialCategory.homEquiv' _ _
      (FrFam.singleHom (Emb1.ofRect rightHalf) ≫ 𝟙 (FrFam.single.{w} (Sum.inl 1 : Piece 1))) := by
  refine (TopCat.toSSetObjEquiv (TopCat.of (FrFam.single.{w} (Sum.inl 1 : Piece 1) ⟶
    FrFam.single (Sum.inl 1))) (op ⦋0⦌)).injective (ContinuousMap.ext fun t => ?_)
  refine Eq.trans ?_ (FrFam.simplexMap_homEquiv' _ t).symm
  rw [Category.comp_id]
  obtain rfl : t = stdSimplex.vertex (0 : Fin 1) := Subsingleton.elim _ _
  refine congrArg (fun σ => FrFam.singleHom (Emb1.ofRect σ)) (RectMap.ext rfl (funext fun _ => ?_))
  have h := congrArg (fun t : stdSimplex ℝ (Fin 2) => t.1 1 - 1 / 2)
    (stdSimplex.map_vertex (S := ℝ) (SimplexCategory.δ (n := 0) 0) 0)
  refine h.trans ?_
  change (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 - 1 / 2 = 1 / 2
  norm_num

/-- The triangle of the path of the sliding half interval is one of families of unions of
intervals. -/
theorem triangle_slideEdge_mem :
    (CoherentNerve.triangle (FrFam.singleHom (Emb1.ofRect rightHalf)) (𝟙 _) slideEdge.{w}
      δ_zero_slideEdge : (FrOp.{w} 1) _⦋2⦌) ∈ (cubeFamilies.{w} 1).obj (op ⦋2⦌) := by
  have h : FrFam.Hom.IsRectilinear (𝟙 (FrFam.single.{w} (Sum.inl 1 : Piece 1))) :=
    fun _ => IsRectPair.id 1
  exact triangle_mem_cubeFamilies (FrFam.singleHom (Emb1.ofRect rightHalf))
    (fun _ => Emb1.isRect_ofRect _) (𝟙 _) h h h h _ _ fun t _ => Emb1.isRect_ofRect (slide t)

/-- The triangle of the families of unions of intervals in which the left half of the interval
slides to the right half. -/
def slideTriangle : (cubeFamilies.{w} 1 : SSet.{w}) _⦋2⦌ :=
  ⟨_, triangle_slideEdge_mem⟩

/-- The homotopy of the triangle is the sliding half interval. -/
theorem simplexMap_twoCell_slideTriangle (t : stdSimplex ℝ (Fin 2)) :
    FrFam.simplexMap (CoherentNerve.twoCell slideTriangle.{w}.1) t =
      FrFam.singleHom (Emb1.ofRect (slide t)) :=
  congrArg (fun e => FrFam.simplexMap e t) (CoherentNerve.twoCell_triangle
    (FrFam.singleHom.{w} (Emb1.ofRect rightHalf)) (𝟙 _) slideEdge δ_zero_slideEdge)

end FurtherNotions
