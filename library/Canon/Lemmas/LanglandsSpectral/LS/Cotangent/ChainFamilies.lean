import Canon.Lemmas.DerivedGeometry.AnimatedDG.KanAddCommGrp
import Canon.Lemmas.HigherCat.KanEdge
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# The families of chains in a complex on the simplices

For a chain complex `C` of abelian groups a family on the simplex `⦋n⦌` gives to each simplex
`⦋m⦌ ⟶ ⦋n⦌` an element of degree `m`, zero on the degenerate ones, whose differential is the
alternating sum of the values on the faces.  These families form a simplicial abelian group,
functorially in `C`.  It is the Dold–Kan group of `C` in non-negative degrees, written in the form
in which the arrows of a differential graded nerve appear.

## Main definitions and results

* `LanglandsSpectral.chainFamilies`: the functor.
* `LanglandsSpectral.chainFamilies.topFamily`, `LanglandsSpectral.chainFamilies.eq_topFamily`:
  the families with one face.
* `LanglandsSpectral.chainFamilies.map_topFamily`: maps lift families with one face, the step
  by which maps surjective in positive degrees give Kan fibrations.
* `LanglandsSpectral.chainFamilies.π₀_mk_eq_iff`: the components are the homology in degree zero.
* `LanglandsSpectral.chainFamilies.existsUnique_of_pullback`: degreewise pullbacks give pullbacks.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite

namespace LanglandsSpectral

variable (C : ChainComplex (ModuleCat.{u} ℤ) ℤ)

/-- The values on the simplices of `⦋n⦌`, one degree for each dimension. -/
abbrev SimplexValues (n : SimplexCategory) : Type u :=
  ∀ m : ℕ, (⦋m⦌ ⟶ n) → C.X (m : ℤ)

/-- The sign of a face in the differential of a family. -/
abbrev faceSign (m t : ℕ) : ℤ :=
  (((m + 1 - t : ℕ) : ℤ).negOnePow : ℤ)

/-- The sign of a face squares to one. -/
theorem faceSign_mul_self (m t : ℕ) : faceSign m t * faceSign m t = 1 := by
  rw [faceSign, ← Units.val_mul, ← sq, Int.units_sq, Units.val_one]

/-- The alternating sum of the values on the faces of a simplex. -/
def facesSum {n : SimplexCategory} (φ : SimplexValues C n) (m : ℕ) (g : ⦋m + 1⦌ ⟶ n) :
    C.X (m : ℤ) :=
  ∑ t : Fin (m + 2), faceSign m t • φ m (SimplexCategory.δ t ≫ g)

/-- The families: values vanishing on degenerate simplices, with differential the faces. -/
def familySubgroup (n : SimplexCategory) : AddSubgroup (SimplexValues C n) where
  carrier := {φ | (∀ m g, ¬ Function.Injective (SimplexCategory.Hom.toOrderHom g) → φ m g = 0) ∧
    (∀ g, (C.d ((0 : ℕ) : ℤ) (-1)).hom (φ 0 g) = 0) ∧
      ∀ m g, (C.d ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom (φ (m + 1) g) = facesSum C φ m g}
  zero_mem' := by
    refine ⟨fun _ _ _ => rfl, fun _ => map_zero _, fun m g => ?_⟩
    exact (map_zero _).trans (by simp [facesSum, zsmul_zero])
  add_mem' := by
    rintro φ ψ ⟨h₁, h₂, h₃⟩ ⟨k₁, k₂, k₃⟩
    refine ⟨fun m g hg => ?_, fun g => ?_, fun m g => ?_⟩
    · simp only [Pi.add_apply, h₁ m g hg, k₁ m g hg, add_zero]
    · simp only [Pi.add_apply, map_add, h₂, k₂, add_zero]
    · simp only [Pi.add_apply, map_add, h₃, k₃]
      simp [facesSum, zsmul_add, Finset.sum_add_distrib]
  neg_mem' := by
    rintro φ ⟨h₁, h₂, h₃⟩
    refine ⟨fun m g hg => ?_, fun g => ?_, fun m g => ?_⟩
    · simp only [Pi.neg_apply, h₁ m g hg, neg_zero]
    · simp only [Pi.neg_apply, map_neg, h₂, neg_zero]
    · simp only [Pi.neg_apply, map_neg, h₃]
      simp [facesSum, Finset.sum_neg_distrib]

variable {C}

/-- Restriction of a family along a map of simplices. -/
def restrictFamily {n n' : SimplexCategory} (θ : n' ⟶ n) :
    familySubgroup C n →+ familySubgroup C n' where
  toFun φ := ⟨fun m g => φ.1 m (g ≫ θ), fun m g hg => φ.2.1 m (g ≫ θ)
      fun h => hg fun a b e => h (congrArg (SimplexCategory.Hom.toOrderHom θ) e),
    fun g => φ.2.2.1 (g ≫ θ), fun m g => by
      simp only [φ.2.2.2 m (g ≫ θ), facesSum, Category.assoc]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The values of a restriction. -/
@[simp]
theorem restrictFamily_apply {n n' : SimplexCategory} (θ : n' ⟶ n) (φ : familySubgroup C n)
    (m : ℕ) (g : ⦋m⦌ ⟶ n') : (restrictFamily θ φ).1 m g = φ.1 m (g ≫ θ) :=
  rfl

variable {C' : ChainComplex (ModuleCat.{u} ℤ) ℤ}

/-- The image of a family under a chain map. -/
def mapFamily (f : C ⟶ C') (n : SimplexCategory) :
    familySubgroup C n →+ familySubgroup C' n where
  toFun φ := ⟨fun m g => (f.f _).hom (φ.1 m g), fun m g hg => by
      simp only [φ.2.1 m g hg, map_zero],
    fun g => by
      have e := ConcreteCategory.congr_hom (f.comm ((0 : ℕ) : ℤ) (-1)) (φ.1 0 g)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, φ.2.2.1 g, map_zero] at e
      simpa using e,
    fun m g => by
      have e := ConcreteCategory.congr_hom (f.comm ((m + 1 : ℕ) : ℤ) (m : ℤ)) (φ.1 (m + 1) g)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, φ.2.2.2 m g] at e
      simpa [facesSum, map_zsmul] using e⟩
  map_zero' := Subtype.ext (funext fun _ => funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => funext fun _ => map_add _ _ _)

/-- The values of an image. -/
@[simp]
theorem mapFamily_apply (f : C ⟶ C') {n : SimplexCategory} (φ : familySubgroup C n) (m : ℕ)
    (g : ⦋m⦌ ⟶ n) : (mapFamily f n φ).1 m g = (f.f _).hom (φ.1 m g) :=
  rfl

/-- **The simplicial groups of families of chains.** -/
def chainFamilies : ChainComplex (ModuleCat.{u} ℤ) ℤ ⥤ SimplicialObject AddCommGrpCat.{u} where
  obj C :=
    { obj := fun n => AddCommGrpCat.of (familySubgroup C n.unop)
      map := fun θ => AddCommGrpCat.ofHom (restrictFamily θ.unop)
      map_id := fun _ => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun φ => Subtype.ext
        (funext fun m => funext fun g => congrArg (φ.1 m) (Category.comp_id g)))
      map_comp := fun θ θ' => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun φ => Subtype.ext
        (funext fun m => funext fun g =>
          congrArg (φ.1 m) (Category.assoc g θ'.unop θ.unop).symm)) }
  map f :=
    { app := fun n => AddCommGrpCat.ofHom (mapFamily f n.unop)
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

namespace chainFamilies

variable {n : ℕ}

/-- A simplex of `⦋n + 1⦌` that is not the whole of it factors through a face. -/
theorem exists_comp_δ {m : ℕ} (g : ⦋m⦌ ⟶ ⦋n + 1⦌) (hg : Function.Injective g.toOrderHom)
    (hm : m ≠ n + 1) : ∃ (j : Fin (n + 2)) (g' : ⦋m⦌ ⟶ ⦋n⦌), g' ≫ SimplexCategory.δ j = g := by
  have hlt : ¬ Function.Surjective g.toOrderHom := fun hs => hm (by
    have := Fintype.card_congr (Equiv.ofBijective _ ⟨hg, hs⟩)
    simpa using this)
  obtain ⟨j, g', hg'⟩ := SimplexCategory.eq_comp_δ_of_not_surjective g hlt
  exact ⟨j, g', hg'.symm⟩

/-- An injective self-map of a simplex is the identity. -/
theorem eq_id_of_injective (g : ⦋n⦌ ⟶ ⦋n⦌) (hg : Function.Injective g.toOrderHom) : g = 𝟙 _ := by
  have : Mono g := SimplexCategory.mono_iff_injective.2 hg
  exact SimplexCategory.eq_id_of_mono g

/-- Two families agree when their values on the whole simplex and all their faces do. -/
theorem ext_of_faces {x y : ((chainFamilies.obj C) _⦋n + 1⦌ : Type u)}
    (htop : x.1 (n + 1) (𝟙 _) = y.1 (n + 1) (𝟙 _))
    (hfaces : ∀ j, (chainFamilies.obj C).δ j x = (chainFamilies.obj C).δ j y) : x = y := by
  refine Subtype.ext (funext fun m => funext fun g => ?_)
  by_cases hg : Function.Injective g.toOrderHom
  · by_cases hm : m = n + 1
    · subst hm
      rw [eq_id_of_injective g hg]
      exact htop
    · obtain ⟨j, g', rfl⟩ := exists_comp_δ g hg hm
      exact congrFun (congrFun (congrArg Subtype.val (hfaces j)) m) g'
  · rw [x.2.1 m g hg, y.2.1 m g hg]

variable (v : Fin (n + 2)) (Y : C.X ((n + 1 : ℕ) : ℤ))

open Classical in
/-- The values of the family with one face and a given value on the whole simplex. -/
def topValue (m : ℕ) (g : ⦋m⦌ ⟶ ⦋n + 1⦌) : C.X (m : ℤ) :=
  if h : m = n + 1 then
    if Function.Injective g.toOrderHom then h ▸ Y else 0
  else if h' : m = n then
    if (h' ▸ g : ⦋n⦌ ⟶ ⦋n + 1⦌) = SimplexCategory.δ v then
      h' ▸ (faceSign n v • (C.d ((n + 1 : ℕ) : ℤ) (n : ℤ)).hom Y)
    else 0
  else 0

/-- The value on the whole simplex. -/
theorem topValue_top : topValue v Y (n + 1) (𝟙 _) = Y := by
  rw [topValue, dif_pos rfl, if_pos]
  exact fun a b e => e

/-- The value on a facet. -/
theorem topValue_face (g : ⦋n⦌ ⟶ ⦋n + 1⦌) [Decidable (g = SimplexCategory.δ v)] :
    topValue v Y n g = if g = SimplexCategory.δ v then
      faceSign n v • (C.d ((n + 1 : ℕ) : ℤ) (n : ℤ)).hom Y else 0 := by
  rw [topValue, dif_neg (by omega), dif_pos rfl]
  congr

/-- The other values vanish. -/
theorem topValue_eq_zero {m : ℕ} (g : ⦋m⦌ ⟶ ⦋n + 1⦌) (h₁ : m ≠ n + 1) (h₂ : m ≠ n) :
    topValue v Y m g = 0 := by
  rw [topValue, dif_neg h₁, dif_neg h₂]

/-- Degenerate simplices get zero. -/
theorem topValue_degenerate {m : ℕ} (g : ⦋m⦌ ⟶ ⦋n + 1⦌)
    (hg : ¬ Function.Injective g.toOrderHom) : topValue v Y m g = 0 := by
  classical
  by_cases h₁ : m = n + 1
  · subst h₁
    rw [topValue, dif_pos rfl, if_neg hg]
  by_cases h₂ : m = n
  · subst h₂
    rw [topValue_face, if_neg]
    rintro rfl
    exact hg Fin.succAbove_right_injective
  exact topValue_eq_zero v Y g h₁ h₂

/-- The faces of a degenerate simplex cancel in the alternating sum. -/
theorem facesSum_eq_zero_of_not_injective {l : SimplexCategory} (φ : SimplexValues C l)
    (hφ : ∀ m g, ¬ Function.Injective (SimplexCategory.Hom.toOrderHom g) → φ m g = 0) {m : ℕ}
    (g : ⦋m + 1⦌ ⟶ l) (hg : ¬ Function.Injective g.toOrderHom) : facesSum C φ m g = 0 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin (m + 1), g.toOrderHom i.castSucc = g.toOrderHom i.succ := by
    by_contra h
    push Not at h
    exact hg (Fin.strictMono_iff_lt_succ.2 fun i =>
      lt_of_le_of_ne (g.toOrderHom.monotone (Fin.castSucc_le_succ i)) (h i)).injective
  have hsame : SimplexCategory.δ i.castSucc ≫ g = SimplexCategory.δ i.succ ≫ g := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    change g.toOrderHom (i.castSucc.succAbove a) = g.toOrderHom (i.succ.succAbove a)
    by_cases ha : a = i
    · subst ha
      rw [Fin.succAbove_castSucc_self, Fin.succAbove_succ_self]
      exact hi.symm
    · refine congrArg g.toOrderHom ?_
      rcases lt_or_gt_of_ne ha with h | h
      · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 h),
          Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 h.le)]
      · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 h.le),
          Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.2 h)]
  rw [facesSum, Fintype.sum_eq_add i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)).ne]
  · rw [hsame]
    have hsign : faceSign m (i.succ : ℕ) = -faceSign m (i.castSucc : ℕ) := by
      have : ((m + 1 - (i.castSucc : ℕ) : ℕ) : ℤ) = ((m + 1 - (i.succ : ℕ) : ℕ) : ℤ) + 1 := by
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      rw [faceSign, faceSign, this, Int.negOnePow_succ, Units.val_neg, neg_neg]
    rw [hsign, neg_zsmul, add_neg_cancel]
  · rintro t ⟨ht₁, ht₂⟩
    rw [hφ, zsmul_zero]
    intro h
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq ht₁.symm
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq ht₂.symm
    have e : g.toOrderHom (t.succAbove a) = g.toOrderHom (t.succAbove b) := by rw [ha, hb, hi]
    exact (Fin.castSucc_lt_succ (i := i)).ne (ha.symm.trans ((congrArg _ (h e)).trans hb))

/-- The family with one face and a given value on the whole simplex. -/
def topFamily : ((chainFamilies.obj C) _⦋n + 1⦌ : Type u) :=
  ⟨topValue v Y, fun _ g hg => topValue_degenerate v Y g hg, fun g => by
    classical
    by_cases h₂ : n = 0
    · subst h₂
      rw [topValue_face]
      split_ifs
      · rw [map_zsmul]
        exact (congrArg _ (ConcreteCategory.congr_hom
          (C.d_comp_d ((0 + 1 : ℕ) : ℤ) ((0 : ℕ) : ℤ) (-1)) Y)).trans (zsmul_zero _)
      · exact map_zero _
    · rw [topValue_eq_zero v Y g (by omega) (by omega), map_zero],
    fun m g => by
    classical
    by_cases hg : Function.Injective g.toOrderHom
    swap
    · rw [topValue_degenerate v Y g hg, map_zero, facesSum_eq_zero_of_not_injective _
        (fun _ g hg => topValue_degenerate v Y g hg) g hg]
    have hle : m + 1 ≤ n + 1 := by
      simpa using Fintype.card_le_of_injective _ hg
    by_cases h₁ : m = n
    · subst h₁
      obtain rfl := eq_id_of_injective g hg
      rw [topValue_top, facesSum, Finset.sum_eq_single v]
      · rw [Category.comp_id, topValue_face, if_pos rfl, ← mul_zsmul, faceSign_mul_self, one_zsmul]
      · intro t _ ht
        rw [Category.comp_id, topValue_face, if_neg, zsmul_zero]
        exact fun e => ht (Fin.succAbove_left_injective (congrArg
          (fun f : ⦋m⦌ ⟶ ⦋m + 1⦌ => (f.toOrderHom : Fin (m + 1) → Fin (m + 2))) e))
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [facesSum, Finset.sum_eq_zero fun t _ => by
        rw [topValue_eq_zero v Y _ (by omega) h₁, zsmul_zero]]
      by_cases h₂ : m + 1 = n
      · subst h₂
        rw [topValue_face]
        split_ifs
        · rw [map_zsmul]
          exact (congrArg _ (ConcreteCategory.congr_hom
            (C.d_comp_d ((m + 1 + 1 : ℕ) : ℤ) ((m + 1 : ℕ) : ℤ) (m : ℤ)) Y)).trans (zsmul_zero _)
        · exact map_zero _
      · rw [topValue_eq_zero v Y _ (by omega) h₂, map_zero]⟩

/-- The value of the family with one face on the whole simplex. -/
theorem topFamily_top : (topFamily v Y).1 (n + 1) (𝟙 _) = Y :=
  topValue_top v Y

/-- The other faces of the family with one face are zero. -/
theorem δ_topFamily {j : Fin (n + 2)} (hj : j ≠ v) :
    (chainFamilies.obj C).δ j (topFamily v Y) = 0 := by
  classical
  refine Subtype.ext (funext fun m => funext fun g => ?_)
  change topValue v Y m (g ≫ SimplexCategory.δ j) = 0
  by_cases hg : Function.Injective (g ≫ SimplexCategory.δ j).toOrderHom
  swap
  · exact topValue_degenerate v Y _ hg
  have hg' : Function.Injective g.toOrderHom := fun a b e => hg (congrArg j.succAbove e)
  have hle : m ≤ n := by simpa using Fintype.card_le_of_injective _ hg'
  by_cases h₂ : m = n
  · subst h₂
    obtain rfl := eq_id_of_injective g hg'
    rw [Category.id_comp, topValue_face, if_neg]
    exact fun e => hj (Fin.succAbove_left_injective (congrArg
      (fun f : ⦋m⦌ ⟶ ⦋m + 1⦌ => (f.toOrderHom : Fin (m + 1) → Fin (m + 2))) e))
  exact topValue_eq_zero v Y _ (by omega) h₂

/-- A family with one face is the one given by its value on the whole simplex. -/
theorem eq_topFamily {x : ((chainFamilies.obj C) _⦋n + 1⦌ : Type u)}
    (hx : ∀ j, j ≠ v → (chainFamilies.obj C).δ j x = 0) :
    x = topFamily v (x.1 (n + 1) (𝟙 _)) := by
  classical
  let y := topFamily v (x.1 (n + 1) (𝟙 _))
  have htop : x.1 (n + 1) (𝟙 _) = y.1 (n + 1) (𝟙 _) := (topFamily_top v _).symm
  refine ext_of_faces htop fun j => ?_
  by_cases hj : j = v
  swap
  · rw [hx j hj, δ_topFamily v _ hj]
  subst hj
  have hzero : ∀ z : ((chainFamilies.obj C) _⦋n + 1⦌ : Type u),
      (∀ i, i ≠ j → (chainFamilies.obj C).δ i z = 0) → ∀ t : Fin (n + 2), t ≠ j →
        z.1 n (SimplexCategory.δ t ≫ 𝟙 _) = 0 := fun z hz t ht => by
    have := congrFun (congrFun (congrArg Subtype.val (hz t ht)) n) (𝟙 _)
    change z.1 n (𝟙 _ ≫ SimplexCategory.δ t) = 0 at this
    simpa using this
  refine Subtype.ext (funext fun m => funext fun g => ?_)
  change x.1 m (g ≫ SimplexCategory.δ j) = y.1 m (g ≫ SimplexCategory.δ j)
  by_cases hg : Function.Injective (g ≫ SimplexCategory.δ j).toOrderHom
  swap
  · rw [x.2.1 _ _ hg, y.2.1 _ _ hg]
  have hg' : Function.Injective g.toOrderHom := fun a b e => hg (congrArg j.succAbove e)
  by_cases hm : m = n
  · subst hm
    obtain rfl := eq_id_of_injective g hg'
    rw [Category.id_comp]
    have hsum : ∀ z : ((chainFamilies.obj C) _⦋m + 1⦌ : Type u),
        (∀ i, i ≠ j → (chainFamilies.obj C).δ i z = 0) →
          faceSign m j • z.1 m (SimplexCategory.δ j) =
            (C.d ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom (z.1 (m + 1) (𝟙 _)) := fun z hz => by
      rw [z.2.2.2 m (𝟙 _), facesSum, Finset.sum_eq_single j]
      · rw [Category.comp_id]
      · exact fun t _ ht => by rw [hzero z hz t ht, zsmul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    have e := congrArg (faceSign m j • ·) ((hsum x hx).trans ((congrArg _ htop).trans
      (hsum y fun i hi => δ_topFamily j _ hi).symm))
    simpa [← mul_zsmul, faceSign_mul_self, one_zsmul] using e
  obtain ⟨i, hi⟩ : ∃ i, i ∉ Set.range g.toOrderHom := by
    by_contra h
    push Not at h
    have hb : Function.Bijective g.toOrderHom := ⟨hg', fun a => by simpa using h a⟩
    exact hm (by simpa using Fintype.card_congr (Equiv.ofBijective _ hb))
  have hmiss : ∀ a, (g ≫ SimplexCategory.δ j).toOrderHom a ≠ j.succAbove i := fun a e =>
    hi ⟨a, Fin.succAbove_right_injective e⟩
  obtain ⟨l, hl⟩ : ∃ l, l ≫ SimplexCategory.δ (j.succAbove i) = g ≫ SimplexCategory.δ j :=
    ⟨_, (SimplexCategory.eq_comp_δ_of_not_surjective' _ _ hmiss).choose_spec.symm⟩
  rw [← hl]
  exact (congrFun (congrFun (congrArg Subtype.val (hx _ (Fin.succAbove_ne j i))) m) l).trans
    (congrFun (congrFun (congrArg Subtype.val (δ_topFamily (Y := x.1 (n + 1) (𝟙 _)) j
      (Fin.succAbove_ne j i))) m) l).symm

/-- **A map takes the family with one face to the family with one face over it.** -/
theorem map_topFamily (f : C ⟶ C') {Y : C.X ((n + 1 : ℕ) : ℤ)}
    {b : ((chainFamilies.obj C') _⦋n + 1⦌ : Type u)}
    (hY : (f.f _).hom Y = b.1 (n + 1) (𝟙 _))
    (hb : ∀ j, j ≠ v → (chainFamilies.obj C').δ j b = 0) :
    (chainFamilies.map f).app _ (topFamily v Y) = b := by
  let y : ((chainFamilies.obj C') _⦋n + 1⦌ : Type u) :=
    (chainFamilies.map f).app _ (topFamily v Y)
  have hy : ∀ j, j ≠ v → (chainFamilies.obj C').δ j y = 0 := fun j hj => by
    refine (ConcreteCategory.congr_hom
      ((chainFamilies.map f).naturality (SimplexCategory.δ j).op) (topFamily v Y)).symm.trans ?_
    exact (congrArg ((chainFamilies.map f).app (op ⦋n⦌)).hom (δ_topFamily v Y hj)).trans
      (map_zero _)
  have htop : y.1 (n + 1) (𝟙 _) = b.1 (n + 1) (𝟙 _) := by
    change (f.f _).hom ((topFamily v Y).1 (n + 1) (𝟙 _)) = _
    rw [topFamily_top]
    exact hY
  change y = b
  rw [eq_topFamily v hb, eq_topFamily v hy, htop]

/-- The vertices of the families are the cycles of degree zero. -/
def vertexFamily (z : C.X ((0 : ℕ) : ℤ)) (hz : (C.d ((0 : ℕ) : ℤ) (-1)).hom z = 0) :
    ((chainFamilies.obj C) _⦋0⦌ : Type u) :=
  ⟨fun m _ => if h : m = 0 then h ▸ z else 0, fun m g hg => by
    refine dif_neg ?_
    rintro rfl
    exact hg fun a b _ => Subsingleton.elim (α := Fin 1) _ _,
    fun _ => (congrArg _ (dif_pos rfl)).trans hz,
    fun m g => by
      refine ((congrArg _ (dif_neg (by omega))).trans (map_zero _)).trans ?_
      refine (facesSum_eq_zero_of_not_injective _ (fun m' g' hg' => ?_) g fun h => ?_).symm
      · refine dif_neg ?_
        rintro rfl
        exact hg' fun a b _ => Subsingleton.elim (α := Fin 1) _ _
      · have h' := Fintype.card_le_of_injective _ h
        simp at h'⟩

/-- The value of a vertex. -/
theorem vertexFamily_value (z : C.X ((0 : ℕ) : ℤ)) (hz : (C.d ((0 : ℕ) : ℤ) (-1)).hom z = 0) :
    (vertexFamily z hz).1 0 (𝟙 _) = z := by
  change (if h : 0 = 0 then (h ▸ z : C.X ((0 : ℕ) : ℤ)) else 0) = z
  rw [dif_pos rfl]

/-- Vertices with the same value are equal. -/
theorem vertex_ext {x y : ((chainFamilies.obj C) _⦋0⦌ : Type u)}
    (h : x.1 0 (𝟙 _) = y.1 0 (𝟙 _)) : x = y := by
  refine Subtype.ext (funext fun m => funext fun g => ?_)
  by_cases hg : Function.Injective g.toOrderHom
  · obtain rfl : m = 0 := by
      have := Fintype.card_le_of_injective _ hg
      simp at this
      omega
    rw [eq_id_of_injective g hg]
    exact h
  · rw [x.2.1 m g hg, y.2.1 m g hg]

/-- **The components are the classes of cycles of degree zero up to boundaries.** -/
theorem π₀_mk_eq_iff (x y : (chainFamilies.obj C ⋙ forget AddCommGrpCat.{u} : SSet.{u}) _⦋0⦌) :
    SSet.π₀.mk x = SSet.π₀.mk y ↔ ∃ Y : C.X ((0 + 1 : ℕ) : ℤ),
      (C.d ((0 + 1 : ℕ) : ℤ) ((0 : ℕ) : ℤ)).hom Y =
        (x : ((chainFamilies.obj C) _⦋0⦌ : Type u)).1 0 (𝟙 _) -
          (y : ((chainFamilies.obj C) _⦋0⦌ : Type u)).1 0 (𝟙 _) := by
  have := DerivedGeometry.kanComplex_simplicialAddCommGrp (chainFamilies.obj C)
  let S := chainFamilies.obj C
  constructor
  · intro h
    obtain ⟨e⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ h
    let w : (S _⦋1⦌ : Type u) := e.edge
    refine ⟨w.1 (0 + 1) (𝟙 _), (w.2.2.2 0 (𝟙 _)).trans ?_⟩
    rw [facesSum, Fin.sum_univ_two]
    have h₁ : S.δ 1 w = (x : (S _⦋0⦌ : Type u)) := e.src_eq
    have h₀ : S.δ 0 w = (y : (S _⦋0⦌ : Type u)) := e.tgt_eq
    rw [← h₁, ← h₀]
    change _ = w.1 0 (𝟙 _ ≫ SimplexCategory.δ 1) - w.1 0 (𝟙 _ ≫ SimplexCategory.δ 0)
    simp [faceSign, sub_eq_neg_add]
  · rintro ⟨Y, hY⟩
    let w : (S _⦋1⦌ : Type u) := S.σ 0 (y : (S _⦋0⦌ : Type u)) + topFamily 1 Y
    refine SSet.π₀.sound (SSet.Edge.mk (X := (S ⋙ forget AddCommGrpCat.{u} : SSet.{u})) w ?_ ?_)
    · change S.δ 1 w = (x : (S _⦋0⦌ : Type u))
      refine vertex_ext ?_
      rw [map_add]
      have hσ : S.δ 1 (S.σ 0 (y : (S _⦋0⦌ : Type u))) = y := DerivedGeometry.δ_σ_succ (A := S) 0 _
      rw [hσ]
      change (y : (S _⦋0⦌ : Type u)).1 0 (𝟙 _) +
        topValue 1 Y 0 (𝟙 _ ≫ SimplexCategory.δ 1) = _
      rw [Category.id_comp]
      classical
      rw [topValue_face, if_pos rfl, hY]
      simp [faceSign]
    · change S.δ 0 w = (y : (S _⦋0⦌ : Type u))
      rw [map_add, δ_topFamily 1 Y (by decide), add_zero]
      exact DerivedGeometry.δ_σ_castSucc (A := S) 0 _

variable {A B D : ChainComplex (ModuleCat.{u} ℤ) ℤ}

/-- **Degreewise pullbacks give pullbacks of families.** -/
theorem existsUnique_of_pullback (a : A ⟶ C) (b : A ⟶ B) (f : C ⟶ D) (g : B ⟶ D)
    (hw : a ≫ f = b ≫ g)
    (h : ∀ (m : ℤ) (x : C.X m) (y : B.X m), (f.f m).hom x = (g.f m).hom y →
      ∃! z, (a.f m).hom z = x ∧ (b.f m).hom z = y)
    {n : SimplexCategory} (x : familySubgroup C n) (y : familySubgroup B n)
    (hxy : mapFamily f n x = mapFamily g n y) :
    ∃! z : familySubgroup A n, mapFamily a n z = x ∧ mapFamily b n z = y := by
  have he : ∀ m (k : ⦋m⦌ ⟶ n), (f.f _).hom (x.1 m k) = (g.f _).hom (y.1 m k) := fun m k =>
    congrFun (congrFun (congrArg Subtype.val hxy) m) k
  choose z hz hu using fun (m : ℕ) k => h (m : ℤ) (x.1 m k) (y.1 m k) (he m k)
  have key : ∀ (m : ℤ) (p q : A.X m), (a.f m).hom p = (a.f m).hom q →
      (b.f m).hom p = (b.f m).hom q → p = q := fun m p q h₁ h₂ => by
    obtain ⟨r, -, hr⟩ := h m ((a.f m).hom q) ((b.f m).hom q)
      (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom hw m) q)
    exact (hr p ⟨h₁, h₂⟩).trans (hr q ⟨rfl, rfl⟩).symm
  have commA : ∀ (i j : ℤ) (p : A.X i),
      (a.f j).hom ((A.d i j).hom p) = (C.d i j).hom ((a.f i).hom p) := fun i j p =>
    (ConcreteCategory.congr_hom (a.comm i j) p).symm
  have commB : ∀ (i j : ℤ) (p : A.X i),
      (b.f j).hom ((A.d i j).hom p) = (B.d i j).hom ((b.f i).hom p) := fun i j p =>
    (ConcreteCategory.congr_hom (b.comm i j) p).symm
  refine ⟨⟨z, fun m k hk => key _ _ _ ?_ ?_, fun k => key _ _ _ ?_ ?_,
    fun m k => key _ _ _ ?_ ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [(hz m k).1, x.2.1 m k hk, map_zero]
  · rw [(hz m k).2, y.2.1 m k hk, map_zero]
  · rw [commA, (hz 0 k).1, x.2.2.1, map_zero]
  · rw [commB, (hz 0 k).2, y.2.2.1, map_zero]
  · rw [commA, (hz (m + 1) k).1, x.2.2.2, facesSum, facesSum, map_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [map_zsmul, (hz m _).1]
  · rw [commB, (hz (m + 1) k).2, y.2.2.2, facesSum, facesSum, map_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [map_zsmul, (hz m _).2]
  · exact Subtype.ext (funext fun m => funext fun k => (hz m k).1)
  · exact Subtype.ext (funext fun m => funext fun k => (hz m k).2)
  · rintro w ⟨h₁, h₂⟩
    exact Subtype.ext (funext fun m => funext fun k => hu m k _
      ⟨congrFun (congrFun (congrArg Subtype.val h₁) m) k,
        congrFun (congrFun (congrArg Subtype.val h₂) m) k⟩)

end chainFamilies

end LanglandsSpectral

end
