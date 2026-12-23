/-
Faces of simplices given by cubes of morphisms, and triangles as such simplices.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveCube.Simplex
import Canon.Lemmas.InfinityCat.OperadicNerveCells

/-!
# Faces of cubes and triangles

Cubes of morphisms restrict along injective monotone maps, compatibly with the simplices that
they give, and the triangle of two morphisms and a path is the simplex of a cube.

* `FactorizationHomology.Bridge.CubeData.comap`, `CubeData.toFunctor_comap`.
* `FactorizationHomology.Bridge.triangleCube`, `toFunctor_triangleCube`.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory InfinityCat

open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

universe u

variable {J J' : Type u} [LinearOrder J] [LinearOrder J']

/-- A point of a cube with the coordinate zero outside the image of a map. -/
def extendZero (f : J' → J) (t : J' → I) : J → I :=
  Function.extend f t fun _ => 0

omit [LinearOrder J] [LinearOrder J'] in
theorem continuous_extendZero (f : J' → J) (hf : Function.Injective f) :
    Continuous (extendZero f) := by
  refine continuous_pi fun v => ?_
  by_cases h : ∃ v', f v' = v
  · obtain ⟨v', rfl⟩ := h
    simp only [extendZero, hf.extend_apply]
    exact continuous_apply v'
  · simp only [extendZero, Function.extend_apply' _ _ _ h]
    exact continuous_const

/-- The weights of the image of a chain are the extended weights. -/
theorem chainWeight_functor (f : J' →o J) (hf : Function.Injective f)
    {i j : SimplicialThickening J'} (d : SimplexCategoryᵒᵖ) (p : (i ⟶[SSet] j).obj d)
    (s : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    chainWeight (i := ((SimplicialThickening.functor f).obj i : SimplicialThickening J))
        (j := ((SimplicialThickening.functor f).obj j : SimplicialThickening J))
        (show ComposableArrows (((SimplicialThickening.functor f).obj i : SimplicialThickening J) ⟶
          (SimplicialThickening.functor f).obj j) d.unop.len from
            ((SimplicialThickening.functor f).map i j).app d p) s =
      extendZero f (chainWeight (show ComposableArrows (i ⟶ j) d.unop.len from p) s) := by
  funext v
  by_cases h : ∃ v', f v' = v
  · obtain ⟨v', rfl⟩ := h
    rw [extendZero, hf.extend_apply]
    classical
    refine Subtype.ext ?_
    change chainWeightAt _ s (f v') = chainWeightAt _ s v'
    refine Finset.sum_congr rfl fun l _ => if_congr ?_ rfl rfl
    change f v' ∈ f '' _ ↔ _
    exact hf.mem_set_image
  · rw [extendZero, Function.extend_apply' _ _ _ h]
    refine chainWeight_of_forall_notMem _ (fun l hl => h ?_) s
    change v ∈ f '' _ at hl
    obtain ⟨w, -, e⟩ := hl
    exact ⟨w, e⟩

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- Simplicial functors on a thickening into families with the same objects and the same values
on all simplices are equal. -/
theorem functor_ext_simplexMap
    {S T : EnrichedFunctor SSet.{u} (SimplicialThickening J) (OperadicNerve.Fam U hC)}
    (hobj : ∀ i, S.obj i = T.obj i)
    (hmap : ∀ (i j : SimplicialThickening J) (d : SimplexCategoryᵒᵖ) (p : (i ⟶[SSet] j).obj d) s,
      OperadicNerve.Fam.simplexMap ((S.map i j).app d p) s =
        eqToHom (hobj i) ≫ OperadicNerve.Fam.simplexMap ((T.map i j).app d p) s ≫
          eqToHom (hobj j).symm) : S = T := by
  obtain ⟨So, Sm, _, _⟩ := S
  obtain ⟨To, Tm, _, _⟩ := T
  obtain rfl : So = To := funext hobj
  obtain rfl : Sm = Tm := by
    funext i j
    ext d p
    refine OperadicNerve.Fam.simplexMap_injective (ContinuousMap.ext fun s => ?_)
    simpa using hmap i j d p s
  rfl

namespace CubeData

variable (H : CubeData J U hC)

/-- The restriction of the data along an injective monotone map. -/
def comap (f : J' →o J) (hf : Function.Injective f) : CubeData J' U hC where
  obj i := H.obj (f i)
  map i j h := (H.map (f i) (f j) (f.monotone h)).comp
    ⟨extendZero f, continuous_extendZero f hf⟩
  map_congr {i j} h {t t'} e := H.map_congr _ fun v hv hv' => by
    change extendZero f t v = extendZero f t' v
    by_cases hw : ∃ v', f v' = v
    · obtain ⟨v', rfl⟩ := hw
      rw [extendZero, extendZero, hf.extend_apply, hf.extend_apply]
      exact e v' (lt_of_not_ge fun hle => (f.monotone hle).not_gt hv)
        (lt_of_not_ge fun hle => (f.monotone hle).not_gt hv')
    · rw [extendZero, extendZero, Function.extend_apply' _ _ _ hw,
        Function.extend_apply' _ _ _ hw]
  map_self i t := H.map_self (f i) _
  map_comp {i j l} h h' {t} e := H.map_comp _ _
    (show extendZero f t (f j) = 1 from (hf.extend_apply _ _ _).trans e)

/-- The simplex of restricted data is the restricted simplex. -/
theorem toFunctor_comap (f : J' →o J) (hf : Function.Injective f) :
    (SimplicialThickening.functor f).comp SSet H.toFunctor = (H.comap f hf).toFunctor := by
  refine functor_ext_simplexMap (fun _ => rfl) fun i j d p s => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine (H.simplexMap_toFunctor d _ s).trans ?_
  refine Eq.trans ?_ ((H.comap f hf).simplexMap_toFunctor d p s).symm
  exact congrArg (H.map (f i.as) (f j.as) _) (chainWeight_functor f hf d p s)

end CubeData

section Triangle

variable (x : J ⥤ OperadicNerve.Fam U hC) {a c b : J} (hac : a < c) (hcb : c < b)
  (gap : ∀ v : J, v = a ∨ v = c ∨ v = b)
  {h : x.obj a ⟶ x.obj b} (γ : Path h (x.map (homOfLE (hac.le.trans hcb.le))))

open Classical in
/-- The morphisms of a triangle: the functor except between the outer vertices, where the path
is run by the middle coordinate. -/
def triangleCubeMap (i j : J) (hij : i ≤ j) (t : J → I) : x.obj i ⟶ x.obj j :=
  if e : i = a ∧ j = b then
    eqToHom (congrArg x.obj e.1) ≫ γ (t c) ≫ eqToHom (congrArg x.obj e.2.symm)
  else x.map (homOfLE hij)

theorem triangleCubeMap_of (t : J → I) (hab : a ≤ b) :
    triangleCubeMap x hac hcb γ a b hab t = γ (t c) := by
  unfold triangleCubeMap
  rw [dif_pos ⟨rfl, rfl⟩]
  simp

theorem triangleCubeMap_of_not {i j : J} (hij : i ≤ j) (e : ¬ (i = a ∧ j = b)) (t : J → I) :
    triangleCubeMap x hac hcb γ i j hij t = x.map (homOfLE hij) := by
  unfold triangleCubeMap
  rw [dif_neg e]

/-- The cube of a triangle. -/
def triangleCube : CubeData J U hC where
  obj := x.obj
  map i j hij := ⟨triangleCubeMap x hac hcb γ i j hij, by
    by_cases e : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := e
      exact (γ.continuous.comp (continuous_apply c)).congr fun t =>
        (triangleCubeMap_of x hac hcb γ t hij).symm
    · exact (continuous_const (y := x.map (homOfLE hij))).congr fun t =>
        (triangleCubeMap_of_not x hac hcb γ hij e t).symm⟩
  map_congr {i j} hij {t t'} e := by
    change triangleCubeMap x hac hcb γ i j hij t = triangleCubeMap x hac hcb γ i j hij t'
    by_cases he : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := he
      rw [triangleCubeMap_of, triangleCubeMap_of, e c hac hcb]
    · rw [triangleCubeMap_of_not x hac hcb γ hij he, triangleCubeMap_of_not x hac hcb γ hij he]
  map_self i t := by
    change triangleCubeMap x hac hcb γ i i le_rfl t = _
    rw [triangleCubeMap_of_not x hac hcb γ le_rfl
      fun e => (hac.trans hcb).ne (e.1.symm.trans e.2)]
    exact x.map_id i
  map_comp {i j l} hij hjl {t} e := by
    change triangleCubeMap x hac hcb γ i l _ t =
      triangleCubeMap x hac hcb γ i j hij t ≫ triangleCubeMap x hac hcb γ j l hjl t
    by_cases he : i = a ∧ l = b
    · obtain ⟨rfl, rfl⟩ := he
      rcases gap j with rfl | rfl | rfl
      · rw [triangleCubeMap_of_not x hac hcb γ hij fun e' => (hac.trans hcb).ne e'.2]
        exact ((congrArg (· ≫ _) (x.map_id j)).trans (Category.id_comp _)).symm
      · rw [triangleCubeMap_of, e, γ.target,
          triangleCubeMap_of_not x hac hcb γ hij fun e' => hcb.ne e'.2,
          triangleCubeMap_of_not x hac hcb γ hjl fun e' => hac.ne' e'.1]
        exact x.map_comp (homOfLE hij) (homOfLE hjl)
      · rw [triangleCubeMap_of_not x hac hcb γ hjl fun e' => (hac.trans hcb).ne' e'.1]
        exact ((congrArg (_ ≫ ·) (x.map_id j)).trans (Category.comp_id _)).symm
    · rw [triangleCubeMap_of_not x hac hcb γ (hij.trans hjl) he,
        triangleCubeMap_of_not x hac hcb γ hij, triangleCubeMap_of_not x hac hcb γ hjl]
      · exact x.map_comp (homOfLE hij) (homOfLE hjl)
      · rintro ⟨rfl, rfl⟩
        rcases gap i with rfl | rfl | rfl
        · exact he ⟨rfl, rfl⟩
        · exact hij.not_gt hac
        · exact hij.not_gt (hac.trans hcb)
      · rintro ⟨rfl, rfl⟩
        rcases gap l with rfl | rfl | rfl
        · exact hjl.not_gt (hac.trans hcb)
        · exact hjl.not_gt hcb
        · exact he ⟨rfl, rfl⟩

theorem triangleCube_map (i j : J) (hij : i ≤ j) (t : J → I) :
    (triangleCube x hac hcb gap γ).map i j hij t = triangleCubeMap x hac hcb γ i j hij t :=
  rfl

/-- The simplex of the cube of a triangle is the functor of the triangle. -/
theorem toFunctor_triangleCube (gap' : ∀ v : J, v ≤ a ∨ v = c ∨ b ≤ v) :
    (triangleCube x hac hcb gap γ).toFunctor =
      CoherentNerve.triangleFunctor x (OperadicNerve.Fam.pathEdge γ) hac hcb gap'
        (OperadicNerve.Fam.δ_zero_pathEdge γ) := by
  refine functor_ext_simplexMap (fun _ => rfl) fun i j d p s => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ((triangleCube x hac hcb gap γ).simplexMap_toFunctor d p s).trans ?_
  let p' : ComposableArrows (i ⟶ j) d.unop.len := p
  have hij : i.as ≤ j.as := SimplicialThickening.Path.le (p'.obj 0)
  change _ = OperadicNerve.Fam.simplexMap
    ((CoherentNerve.triangleMap x c (OperadicNerve.Fam.pathEdge γ) i j).app d p) s
  rw [triangleCube_map]
  by_cases he : i.as ≤ a ∧ b ≤ j.as
  · obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    obtain rfl : i = a := by
      rcases gap i with h | h | h
      · exact h
      · exact absurd (h ▸ he.1) (not_le.2 hac)
      · exact absurd (h ▸ he.1) (not_le.2 (hac.trans hcb))
    obtain rfl : j = b := by
      rcases gap j with h | h | h
      · exact absurd (h ▸ he.2) (not_le.2 (hac.trans hcb))
      · exact absurd (h ▸ he.2) (not_le.2 hcb)
      · exact h
    rw [triangleCubeMap_of, CoherentNerve.triangleMap_app_of x c _ he]
    refine Eq.trans ?_ (OperadicNerve.Fam.simplexMap_sComp _ _ s).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (OperadicNerve.Fam.simplexMap_sComp _ _ s)).symm
    rw [OperadicNerve.Fam.simplexMap_constSimplex, OperadicNerve.Fam.simplexMap_constSimplex]
    refine Eq.trans ?_ (congrArg₂ (fun u v => u ≫ _ ≫ v) (x.map_id i).symm (x.map_id j).symm)
    rw [Category.id_comp, Category.comp_id]
    change γ _ = γ _
    refine congrArg γ (Subtype.ext ?_)
    classical
    change chainWeightAt p' s c = _
    change chainWeightAt p' s c = stdSimplex.map (CoherentNerve.pathIndicator c p') s (1 : Fin 2)
    simp only [chainWeightAt]
    refine Eq.trans ?_ (FunOnFinite.linearMap_apply_apply ..).symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : c ∈ (p'.obj l).I
    · rw [if_pos hl, if_pos]
      exact if_pos hl
    · rw [if_neg hl, if_neg]
      change ¬ (if c ∈ (p'.obj l).I then (1 : Fin 2) else 0) = 1
      rw [if_neg hl]
      decide
  · rw [triangleCubeMap_of_not x hac hcb γ _ fun e => he ⟨e.1.le, e.2.ge⟩,
      CoherentNerve.triangleMap_app_of_not x c _ he hij,
      OperadicNerve.Fam.simplexMap_constSimplex]

end Triangle

end FactorizationHomology.Bridge

end
