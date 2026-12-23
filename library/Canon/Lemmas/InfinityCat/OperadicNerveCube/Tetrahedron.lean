/-
Three-simplices of an operadic nerve with given faces.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveCube.Faces
import Canon.Lemmas.InfinityCat.OperadicNerveCube.SquareFilling

/-!
# Tetrahedra of an operadic nerve

Four triangles on four composable families whose homotopies agree up to homotopy are the faces
of a 3-simplex.

* `FactorizationHomology.Bridge.toFunctor_eq_triangle`: cubes on three elements are triangles.
* `FactorizationHomology.Bridge.exists_tetrahedron`, `exists_tetrahedron_of_square`.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory InfinityCat

open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

universe u

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- Cubes with the same objects and morphisms give the same simplex. -/
theorem CubeData.toFunctor_ext {J : Type u} [LinearOrder J] (H H' : CubeData J U hC)
    (hobj : ∀ i, H.obj i = H'.obj i)
    (hmap : ∀ i j hij t, H.map i j hij t =
      eqToHom (hobj i) ≫ H'.map i j hij t ≫ eqToHom (hobj j).symm) :
    H.toFunctor = H'.toFunctor := by
  refine functor_ext_simplexMap (fun i => hobj i.as) fun i j d s v => ?_
  rw [H.simplexMap_toFunctor, H'.simplexMap_toFunctor]
  exact hmap _ _ _ _

variable {X₀ X₁ X₂ X₃ : OperadicNerve.Fam U hC} {f₀₁ : X₀ ⟶ X₁} {f₁₂ : X₁ ⟶ X₂}
  {f₂₃ : X₂ ⟶ X₃} {f₀₂ : X₀ ⟶ X₂} {f₁₃ : X₁ ⟶ X₃} {f₀₃ : X₀ ⟶ X₃}
  (α : Path f₀₂ (f₀₁ ≫ f₁₂)) (β : Path f₁₃ (f₁₂ ≫ f₂₃)) (γ : Path f₀₃ (f₀₁ ≫ f₁₃))
  (δ : Path f₀₃ (f₀₂ ≫ f₂₃)) (K : C(I × I, X₀ ⟶ X₃))

/-- The vertices of a tetrahedron. -/
def tetObj (X₀ X₁ X₂ X₃ : OperadicNerve.Fam U hC) :
    ULift.{u} (Fin 4) → OperadicNerve.Fam U hC := fun i =>
  match i with
  | ⟨0⟩ => X₀
  | ⟨1⟩ => X₁
  | ⟨2⟩ => X₂
  | ⟨3⟩ => X₃

/-- The morphisms of the cube of a tetrahedron. -/
def tetMap : ∀ i j : ULift.{u} (Fin 4), i ≤ j →
    C((ULift.{u} (Fin 4) → I), tetObj X₀ X₁ X₂ X₃ i ⟶ tetObj X₀ X₁ X₂ X₃ j) := fun i j h =>
  match i, j, h with
  | ⟨0⟩, ⟨0⟩, _ => .const _ (𝟙 X₀)
  | ⟨0⟩, ⟨1⟩, _ => .const _ f₀₁
  | ⟨0⟩, ⟨2⟩, _ => α.toContinuousMap.comp ⟨fun t => t ⟨1⟩, continuous_apply _⟩
  | ⟨0⟩, ⟨3⟩, _ => K.comp ⟨fun t => (t ⟨1⟩, t ⟨2⟩),
      (continuous_apply _).prodMk (continuous_apply _)⟩
  | ⟨1⟩, ⟨1⟩, _ => .const _ (𝟙 X₁)
  | ⟨1⟩, ⟨2⟩, _ => .const _ f₁₂
  | ⟨1⟩, ⟨3⟩, _ => β.toContinuousMap.comp ⟨fun t => t ⟨2⟩, continuous_apply _⟩
  | ⟨2⟩, ⟨2⟩, _ => .const _ (𝟙 X₂)
  | ⟨2⟩, ⟨3⟩, _ => .const _ f₂₃
  | ⟨3⟩, ⟨3⟩, _ => .const _ (𝟙 X₃)
  | ⟨1⟩, ⟨0⟩, h => absurd (show (1 : Fin 4) ≤ 0 from h) (by decide)
  | ⟨2⟩, ⟨0⟩, h => absurd (show (2 : Fin 4) ≤ 0 from h) (by decide)
  | ⟨2⟩, ⟨1⟩, h => absurd (show (2 : Fin 4) ≤ 1 from h) (by decide)
  | ⟨3⟩, ⟨0⟩, h => absurd (show (3 : Fin 4) ≤ 0 from h) (by decide)
  | ⟨3⟩, ⟨1⟩, h => absurd (show (3 : Fin 4) ≤ 1 from h) (by decide)
  | ⟨3⟩, ⟨2⟩, h => absurd (show (3 : Fin 4) ≤ 2 from h) (by decide)

/-- The cube of a tetrahedron. -/
def tetCube (hr : ∀ t, K (1, t) = f₀₁ ≫ β t) (ht : ∀ t, K (t, 1) = α t ≫ f₂₃) :
    CubeData (ULift.{u} (Fin 4)) U hC where
  obj := tetObj X₀ X₁ X₂ X₃
  map := tetMap α β K
  map_congr {i j} h {t t'} e := by
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    have h' : i ≤ j := h
    fin_cases i <;> fin_cases j <;> first | (exact absurd h' (by decide)) | skip
    all_goals first
      | (exact rfl)
      | (exact congrArg α (e ⟨1⟩ (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2)))
      | (exact congrArg K (Prod.ext
          (e ⟨1⟩ (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3))
          (e ⟨2⟩ (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3))))
      | (exact congrArg β (e ⟨2⟩ (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3)))
  map_self i t := by
    obtain ⟨i⟩ := i
    fin_cases i <;> rfl
  map_comp {i j l} h h' {t} e := by
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    obtain ⟨l⟩ := l
    have hij : i ≤ j := h
    have hjl : j ≤ l := h'
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      first | (exact absurd hij (by decide)) | (exact absurd hjl (by decide)) | skip
    all_goals first
      | (exact (Category.id_comp _).symm)
      | (exact (Category.comp_id _).symm)
      | (exact (congrArg α e).trans α.target)
      | (exact (congrArg β e).trans β.target)
      | (exact (congrArg (fun v => K (v, t ⟨2⟩)) e).trans (hr _))
      | (exact (congrArg (fun v => K (t ⟨1⟩, v)) e).trans (ht _))

theorem extend_down {n m : ℕ} {f : ULift.{u} (Fin n) → ULift.{u} (Fin m)}
    (hf : Function.Injective f) (t : ULift.{u} (Fin n) → I) (a : ULift.{u} (Fin n))
    {b : ULift.{u} (Fin m)} (h : f a = b) : extendZero f t b = t a :=
  h ▸ hf.extend_apply t _ a

theorem extend_none {n m : ℕ} {f : ULift.{u} (Fin n) → ULift.{u} (Fin m)}
    (t : ULift.{u} (Fin n) → I) {b : ULift.{u} (Fin m)} (h : ∀ a, f a ≠ b) :
    extendZero f t b = 0 :=
  Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => h a ha

theorem uliftMap_injective {n m : ℕ} {f : Fin n →o Fin m} (hf : Function.Injective f) :
    Function.Injective (f.uliftMap : ULift.{u} (Fin n) →o ULift.{u} (Fin m)) := fun _ _ h =>
  ULift.ext _ _ (hf (congrArg ULift.down h))

theorem gap_three (v : ULift.{u} (Fin 3)) : v = ⟨0⟩ ∨ v = ⟨1⟩ ∨ v = ⟨2⟩ := by
  obtain ⟨v⟩ := v
  fin_cases v <;> simp

theorem triangleChain_obj_eq (H : CubeData (ULift.{u} (Fin 3)) U hC) (f : H.obj ⟨0⟩ ⟶ H.obj ⟨1⟩)
    (g : H.obj ⟨1⟩ ⟶ H.obj ⟨2⟩) :
    ∀ i, H.obj i = (CoherentNerve.triangleChain f g).obj i := by
  rintro ⟨i⟩
  fin_cases i <;> rfl

/-- The simplex of a cube on three elements is the triangle with its values. -/
theorem toFunctor_eq_triangle (H : CubeData (ULift.{u} (Fin 3)) U hC)
    (f : H.obj ⟨0⟩ ⟶ H.obj ⟨1⟩) (g : H.obj ⟨1⟩ ⟶ H.obj ⟨2⟩) {h : H.obj ⟨0⟩ ⟶ H.obj ⟨2⟩}
    (p : Path h (f ≫ g))
    (h₀₁ : ∀ t, H.map ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 3)) t = f)
    (h₁₂ : ∀ t, H.map ⟨1⟩ ⟨2⟩ (by decide : (1 : Fin 3) ≤ 2) t = g)
    (h₀₂ : ∀ t, H.map ⟨0⟩ ⟨2⟩ (Fin.zero_le (2 : Fin 3)) t = p (t ⟨1⟩)) :
    (show (OperadicNerve U hC) _⦋2⦌ from H.toFunctor) = OperadicNerve.triangle f g p := by
  suffices key : H.toFunctor = (triangleCube (CoherentNerve.triangleChain f g)
      CoherentNerve.up_zero_lt_one.{u} CoherentNerve.up_one_lt_two.{u} gap_three p).toFunctor by
    unfold OperadicNerve.triangle CoherentNerve.triangle
    exact key.trans (toFunctor_triangleCube (CoherentNerve.triangleChain f g)
      CoherentNerve.up_zero_lt_one.{u} CoherentNerve.up_one_lt_two.{u} gap_three p
      CoherentNerve.up_le_zero_or_eq_one_or_two_le.{u})
  refine CubeData.toFunctor_ext _ _ (triangleChain_obj_eq H f g) fun i j hij' t => ?_
  have hij : i.down ≤ j.down := hij'
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  fin_cases i <;> fin_cases j <;> first | (exact absurd hij (by decide)) | skip
  all_goals refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact (H.map_self ⟨0⟩ t).trans ((triangleCube (CoherentNerve.triangleChain f g)
      CoherentNerve.up_zero_lt_one.{u} CoherentNerve.up_one_lt_two.{u}
      gap_three p).map_self ⟨0⟩ t).symm
  · exact (h₀₁ _).trans (triangleCubeMap_of_not (CoherentNerve.triangleChain f g)
      CoherentNerve.up_zero_lt_one.{u} CoherentNerve.up_one_lt_two.{u} p
      (i := ⟨0⟩) (j := ⟨1⟩) (Fin.zero_le (1 : Fin 3))
      (fun e => absurd (congrArg ULift.down e.2) (by decide : ¬ (1 : Fin 3) = 2)) t).symm
  · exact (h₀₂ t).trans (triangleCubeMap_of (CoherentNerve.triangleChain f g)
      CoherentNerve.up_zero_lt_one.{u} CoherentNerve.up_one_lt_two.{u} p t
      (Fin.zero_le (2 : Fin 3))).symm
  · exact (H.map_self ⟨1⟩ t).trans ((triangleCube (CoherentNerve.triangleChain f g)
      CoherentNerve.up_zero_lt_one.{u} CoherentNerve.up_one_lt_two.{u}
      gap_three p).map_self ⟨1⟩ t).symm
  · exact (h₁₂ _).trans (triangleCubeMap_of_not (CoherentNerve.triangleChain f g)
      CoherentNerve.up_zero_lt_one.{u} CoherentNerve.up_one_lt_two.{u} p
      (i := ⟨1⟩) (j := ⟨2⟩) (by decide : (1 : Fin 3) ≤ 2)
      (fun e => absurd (congrArg ULift.down e.1) (by decide : ¬ (1 : Fin 3) = 0)) t).symm
  · exact (H.map_self ⟨2⟩ t).trans ((triangleCube (CoherentNerve.triangleChain f g)
      CoherentNerve.up_zero_lt_one.{u} CoherentNerve.up_one_lt_two.{u}
      gap_three p).map_self ⟨2⟩ t).symm

/-- The inclusion of a face. -/
abbrev faceMap (l : Fin 4) : ULift.{u} (Fin 3) →o ULift.{u} (Fin 4) :=
  (SimplexCategory.δ l).toOrderHom.uliftMap

theorem faceMap_injective (l : Fin 4) : Function.Injective (faceMap.{u} l) :=
  uliftMap_injective Fin.succAbove_right_injective

/-- A face of the simplex of a cube is the triangle with the values of the restriction. -/
theorem face_eq_triangle (H : CubeData (ULift.{u} (Fin 4)) U hC) (l : Fin 4)
    (f : H.obj (faceMap l ⟨0⟩) ⟶ H.obj (faceMap l ⟨1⟩))
    (g : H.obj (faceMap l ⟨1⟩) ⟶ H.obj (faceMap l ⟨2⟩))
    {h : H.obj (faceMap l ⟨0⟩) ⟶ H.obj (faceMap l ⟨2⟩)} (p : Path h (f ≫ g))
    (h₀₁ : ∀ t, H.map (faceMap l ⟨0⟩) (faceMap l ⟨1⟩)
      ((faceMap l).monotone (Fin.zero_le (1 : Fin 3))) (extendZero (faceMap l) t) = f)
    (h₁₂ : ∀ t, H.map (faceMap l ⟨1⟩) (faceMap l ⟨2⟩)
      ((faceMap l).monotone (by decide : (1 : Fin 3) ≤ 2)) (extendZero (faceMap l) t) = g)
    (h₀₂ : ∀ t, H.map (faceMap l ⟨0⟩) (faceMap l ⟨2⟩)
      ((faceMap l).monotone (Fin.zero_le (2 : Fin 3))) (extendZero (faceMap l) t) = p (t ⟨1⟩)) :
    (OperadicNerve U hC).δ l (show (OperadicNerve U hC) _⦋3⦌ from H.toFunctor) =
      OperadicNerve.triangle f g p :=
  (H.toFunctor_comap (faceMap l) (faceMap_injective l)).trans
    (toFunctor_eq_triangle (H.comap (faceMap l) (faceMap_injective l)) f g p h₀₁ h₁₂ h₀₂)

include K in
/-- A square with the given sides gives a 3-simplex with the four triangles as faces. -/
theorem exists_tetrahedron_of_square (hb : ∀ t, K (t, 0) = γ t)
    (hr : ∀ t, K (1, t) = f₀₁ ≫ β t) (hl : ∀ t, K (0, t) = δ t)
    (ht : ∀ t, K (t, 1) = α t ≫ f₂₃) :
    ∃ s : (OperadicNerve U hC) _⦋3⦌,
      (OperadicNerve U hC).δ 3 s = OperadicNerve.triangle f₀₁ f₁₂ α ∧
      (OperadicNerve U hC).δ 0 s = OperadicNerve.triangle f₁₂ f₂₃ β ∧
      (OperadicNerve U hC).δ 2 s = OperadicNerve.triangle f₀₁ f₁₃ γ ∧
      (OperadicNerve U hC).δ 1 s = OperadicNerve.triangle f₀₂ f₂₃ δ := by
  let H := tetCube α β K hr ht
  have e : ∀ (l : Fin 4) (t : ULift.{u} (Fin 3) → I) (a : ULift.{u} (Fin 3))
      {b : ULift.{u} (Fin 4)}, faceMap l a = b → extendZero (faceMap l) t b = t a :=
    fun l t a _ h => extend_down (faceMap_injective l) t a h
  refine ⟨H.toFunctor,
    face_eq_triangle H 3 f₀₁ f₁₂ α (fun _ => rfl) (fun _ => rfl)
      (fun t => congrArg α (e 3 t ⟨1⟩ rfl)),
    face_eq_triangle H 0 f₁₂ f₂₃ β (fun _ => rfl) (fun _ => rfl)
      (fun t => congrArg β (e 0 t ⟨1⟩ rfl)),
    face_eq_triangle H 2 f₀₁ f₁₃ γ (fun _ => rfl)
      (fun t => (congrArg β (extend_none t (b := ⟨2⟩) (by decide))).trans β.source)
      (fun t => (congrArg K (Prod.ext (e 2 t ⟨1⟩ rfl)
        (extend_none t (b := ⟨2⟩) (by decide)))).trans (hb _)),
    face_eq_triangle H 1 f₀₂ f₂₃ δ
      (fun t => (congrArg α (extend_none t (b := ⟨1⟩) (by decide))).trans α.source)
      (fun _ => rfl)
      (fun t => (congrArg K (Prod.ext (extend_none t (b := ⟨1⟩) (by decide))
        (e 1 t ⟨1⟩ rfl))).trans (hl _))⟩

/-- The composition of a path of morphisms with a morphism on the left. -/
def pathWhiskerLeft {A B D : OperadicNerve.Fam U hC} (f : A ⟶ B) {g g' : B ⟶ D}
    (p : Path g g') : Path (f ≫ g) (f ≫ g') :=
  p.map (f := fun q => f ≫ q)
    ((OperadicNerve.Fam.continuous_comp_hom A B D).comp (continuous_const.prodMk continuous_id))

/-- The composition of a path of morphisms with a morphism on the right. -/
def pathWhiskerRight {A B D : OperadicNerve.Fam U hC} {f f' : A ⟶ B} (p : Path f f')
    (g : B ⟶ D) : Path (f ≫ g) (f' ≫ g) :=
  p.map (f := fun q => q ≫ g)
    ((OperadicNerve.Fam.continuous_comp_hom A B D).comp (continuous_id.prodMk continuous_const))

/-- Four triangles whose two composite homotopies are homotopic are the faces of a 3-simplex. -/
theorem exists_tetrahedron
    (h : (γ.trans (pathWhiskerLeft f₀₁ β)).Homotopic
      ((δ.trans (pathWhiskerRight α f₂₃)).cast rfl (Category.assoc f₀₁ f₁₂ f₂₃).symm)) :
    ∃ s : (OperadicNerve U hC) _⦋3⦌,
      (OperadicNerve U hC).δ 3 s = OperadicNerve.triangle f₀₁ f₁₂ α ∧
      (OperadicNerve U hC).δ 0 s = OperadicNerve.triangle f₁₂ f₂₃ β ∧
      (OperadicNerve U hC).δ 2 s = OperadicNerve.triangle f₀₁ f₁₃ γ ∧
      (OperadicNerve U hC).δ 1 s = OperadicNerve.triangle f₀₂ f₂₃ δ := by
  have h' : (γ.trans (pathWhiskerLeft f₀₁ β)).Homotopic
      (δ.trans ((pathWhiskerRight α f₂₃).cast rfl (Category.assoc f₀₁ f₁₂ f₂₃).symm)) := h
  obtain ⟨K, hb, hr, hl, ht⟩ := exists_square h'
  exact exists_tetrahedron_of_square α β γ δ K hb hr hl ht

end FactorizationHomology.Bridge

end
