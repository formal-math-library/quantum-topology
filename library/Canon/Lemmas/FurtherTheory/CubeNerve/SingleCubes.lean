/-
The little cubes inside the operadic nerve of unions of cubes.
-/
import Canon.InfinityCat.LittleCubesAlgebras
import Canon.Lemmas.FactorizationHomology.CubeFamiliesEnvelope

/-!
# The little cubes as the families of single cubes

The category of operators of the little `n`-cubes is, as a topological category, the full
subcategory of the families of unions of cubes spanned by the families all whose members are
single cubes.  On coherent nerves this gives a map from the ∞-operad of little cubes to the
operadic nerve of unions of cubes, over pointed finite sets: it is injective, and its image
consists of the simplices all whose vertices are families of single cubes.

## Main definitions and results

* `FurtherTheory.SingleCubes.homeomorph`: the spaces of morphisms agree.
* `FurtherTheory.SingleCubes.functor`: the inclusion as a simplicial functor.
* `FurtherTheory.SingleCubes.nerveMap`: its map of nerves, with `nerveMap_app_injective`,
  `exists_nerveMap_eq` and `nerveMap_comp_proj`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory InfinityCat FactorizationHomology

noncomputable section

namespace FurtherTheory.SingleCubes

variable {n : ℕ}

/-- The family of `m` single cubes. -/
abbrev obj (n m : ℕ) : CubeObj.Families n :=
  CubeObj.family fun _ : Fin m => 1

/-- The cubes of `m` single cubes are numbered by their members. -/
abbrev numbering (n m : ℕ) : (Σ i : Fin m, Fin ((obj n m).2 i).down) ≃ Fin m :=
  Equiv.sigmaUnique (Fin m) fun _ => Fin 1

/-- The morphism of little cubes of a morphism of families of single cubes. -/
abbrev toLittle {m l : ℕ} (F : obj n m ⟶ obj n l) : CubeFam.Hom n m l :=
  CubeObj.forget (numbering n m) (numbering n l) F

/-- It lies over the same map of pointed sets. -/
theorem index_toLittle {m l : ℕ} (F : obj n m ⟶ obj n l) :
    (toLittle F).index = OperadicNerve.Fam.Hom.index F := by
  funext c
  have h := CubeObj.index_forget (numbering n m) (numbering n l) F c
  simpa using h

/-- Over every map of pointed sets, the morphisms between families of single cubes are the
morphisms of little cubes, as spaces. -/
theorem exists_homeomorph {m l : ℕ} (α : Fin m → Option (Fin l)) :
    ∃ φ : {F : obj n m ⟶ obj n l // OperadicNerve.Fam.Hom.index F = α} ≃ₜ
        {f : CubeFam.Hom n m l // f.index = α},
      ∀ F, (φ F).1 = toLittle F.1 := by
  obtain ⟨φ, hφ⟩ := CubeObj.exists_forget_homeomorph (numbering n m) (numbering n l)
    (X := obj n m) (Y := obj n l) α
  refine ⟨φ.trans (Homeomorph.setCongr (Set.ext fun f => ?_)), fun F => hφ F⟩
  simp only [funext_iff]
  exact forall_congr' fun c => by simp

/-- Every morphism of little cubes comes from exactly one morphism of families of single
cubes. -/
theorem bijective_toLittle (n m l : ℕ) :
    Function.Bijective (toLittle : (obj n m ⟶ obj n l) → CubeFam.Hom n m l) := by
  constructor
  · intro F G h
    obtain ⟨φ, hφ⟩ := exists_homeomorph (n := n) (OperadicNerve.Fam.Hom.index F)
    have hG : OperadicNerve.Fam.Hom.index G = OperadicNerve.Fam.Hom.index F := by
      rw [← index_toLittle, ← h, index_toLittle]
    exact congrArg Subtype.val (φ.injective (a₁ := ⟨F, rfl⟩) (a₂ := ⟨G, hG⟩)
      (Subtype.ext ((hφ ⟨F, rfl⟩).trans (h.trans (hφ ⟨G, hG⟩).symm))))
  · intro f
    obtain ⟨φ, hφ⟩ := exists_homeomorph (n := n) f.index
    exact ⟨(φ.symm ⟨f, rfl⟩).1, (hφ _).symm.trans (by rw [φ.apply_symm_apply])⟩

/-- The space of morphisms between families of single cubes is the space of morphisms of little
cubes. -/
def homeomorph (n m l : ℕ) : (obj n m ⟶ obj n l) ≃ₜ CubeFam.Hom n m l where
  toEquiv := Equiv.ofBijective toLittle (bijective_toLittle n m l)
  continuous_toFun := CubeObj.continuous_forget _ _
  continuous_invFun := by
    refine continuous_iff_continuousAt.2 fun f => ?_
    have hU : IsOpen (Set.ofPred fun g : CubeFam.Hom n m l => g.index = f.index) :=
      (CubeFam.isLocallyConstant_hom_index (k := n) m l).isOpen_fiber _
    refine ContinuousOn.continuousAt ?_ (hU.mem_nhds rfl)
    obtain ⟨φ, hφ⟩ := exists_homeomorph (n := n) f.index
    refine continuousOn_iff_continuous_domRestrict.2 ((continuous_subtype_val.comp
      φ.symm.continuous).congr fun g => ?_)
    refine (Equiv.ofBijective toLittle (bijective_toLittle n m l)).injective ?_
    refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
    change toLittle (φ.symm g).1 = g.1
    rw [← hφ, φ.apply_symm_apply]

/-- The homeomorphism of hom spaces is `toLittle`. -/
theorem homeomorph_apply {m l : ℕ} (F : obj n m ⟶ obj n l) :
    homeomorph n m l F = toLittle F :=
  rfl

/-- The inverse sends the identity to the identity. -/
theorem homeomorph_symm_id (m : ℕ) :
    (homeomorph n m m).symm (CubeFam.Hom.id n m) = 𝟙 (obj n m) :=
  (homeomorph n m m).injective
    (((homeomorph n m m).apply_symm_apply _).trans
      (CubeObj.forget_id (X := obj n m) (numbering n m)).symm)

/-- The inverse sends a composite to the composite. -/
theorem homeomorph_symm_comp {m l p : ℕ} (f : CubeFam.Hom n m l) (g : CubeFam.Hom n l p) :
    (homeomorph n m p).symm (f.comp g) =
      (homeomorph n m l).symm f ≫ (homeomorph n l p).symm g := by
  refine (homeomorph n m p).injective (((homeomorph n m p).apply_symm_apply _).trans ?_)
  refine Eq.trans ?_ (CubeObj.forget_comp (numbering n m) (numbering n l) (numbering n p)
    ((homeomorph n m l).symm f) ((homeomorph n l p).symm g)).symm
  exact congrArg₂ CubeFam.Hom.comp ((homeomorph n m l).apply_symm_apply f).symm
    ((homeomorph n l p).apply_symm_apply g).symm

/-- The inclusion on spaces of morphisms. -/
abbrev inclusion (n m l : ℕ) : CubeFam.Hom n m l ≃ₜ (obj n m ⟶ obj n l) :=
  (homeomorph n m l).symm

/-- The families of single cubes as a simplicial functor from the category of operators of the
little cubes. -/
def functor (n : ℕ) : EnrichedFunctor SSet.{0} (CubeFam n) (CubeObj.Families n) where
  obj m := obj n m
  map m l := TopCat.toSSet.map (TopCat.isoOfHomeo (X := TopCat.of (m ⟶ l))
    (Y := TopCat.of (obj n m ⟶ obj n l)) (inclusion n m l)).hom
  map_id m := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map f) ?_
    ext u
    exact homeomorph_symm_id m
  map_comp m l p := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map f) ?_
    ext q
    exact homeomorph_symm_comp q.1 q.2

instance isIso_functor_map (m l : CubeFam n) : IsIso ((functor n).map m l) :=
  inferInstanceAs (IsIso (TopCat.toSSet.mapIso (TopCat.isoOfHomeo
    (X := TopCat.of (m ⟶ l)) (Y := TopCat.of (obj n m ⟶ obj n l))
    (inclusion n m l))).hom)

/-- The ∞-operad of little cubes mapped to the operadic nerve of unions of cubes, by families of
single cubes. -/
def nerveMap (n : ℕ) : LittleCubesOperad.lift.{1} n ⟶
    OperadicNerve (CubeObj.points n) (CubeObj.continuous_comp (n := n)) where
  app d := ↾fun x => EnrichedFunctor.comp SSet x.down (functor n)
  naturality d d' f := by
    ext x
    rfl

/-- The map of nerves is injective on simplices of every dimension. -/
theorem nerveMap_app_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((nerveMap n).app d) := by
  rintro ⟨⟨o₁, m₁, _, _⟩⟩ ⟨⟨o₂, m₂, _, _⟩⟩ h
  have ho : o₁ = o₂ := funext fun i =>
    congrArg Sigma.fst (congrFun (congrArg EnrichedFunctor.obj h) i)
  subst ho
  have hm : m₁ = m₂ := funext fun i => funext fun j =>
    (cancel_mono ((functor n).map (o₁ i) (o₁ j))).1
      (congrFun (congrFun (eq_of_heq (EnrichedFunctor.mk.inj h).2) i) j)
  subst hm
  rfl

/-- A family all whose members are single cubes is a family of single cubes. -/
theorem exists_obj_eq {X : CubeObj.Families n} (h : ∀ i, (X.2 i).down = 1) :
    ∃ m : CubeFam n, obj n m = X :=
  ⟨X.1, congrArg (Sigma.mk X.1) (funext fun i => ULift.ext _ _ (h i).symm)⟩

/-- Maps into a space of morphisms between families of single cubes lift to the little cubes. -/
theorem exists_comp_functor_map (m l : CubeFam n) {A : SSet.{0}}
    (g : A ⟶ ((functor n).obj m ⟶[SSet] (functor n).obj l)) :
    ∃ g', g' ≫ (functor n).map m l = g :=
  ⟨g ≫ inv ((functor n).map m l), by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩

/-- The image: the simplices all whose vertices are families of single cubes. -/
theorem exists_nerveMap_eq {d : SimplexCategoryᵒᵖ}
    (S : (OperadicNerve (CubeObj.points n) (CubeObj.continuous_comp (n := n))).obj d) :
    (∃ x, (nerveMap n).app d x = S) ↔ ∀ i, ∀ c, ((S.obj i).2 c).down = 1 := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨x, rfl⟩ i c
    rfl
  obtain ⟨a, m, hid, hcomp⟩ := S
  choose o ho using fun i => exists_obj_eq (h i)
  obtain rfl : (fun i => obj n (o i)) = a := funext ho
  choose l hl using fun i j => exists_comp_functor_map (n := n) (o i) (o j) (m i j)
  refine ⟨⟨o, l, fun i => ?_, fun i j k => ?_⟩, ?_⟩
  · refine (cancel_mono ((functor n).map (o i) (o i))).1 ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (eId SSet i ≫ ·) (hl i i)).trans
      ((hid i).trans ((functor n).map_id (o i)).symm)
  · refine (cancel_mono ((functor n).map (o i) (o k))).1 ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (eComp SSet i j k ≫ ·) (hl i k)).trans ((hcomp i j k).trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg ((l i j ⊗ₘ l j k) ≫ ·)
      ((functor n).map_comp (o i) (o j) (o k))).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (· ≫ eComp SSet _ _ _)
      (((tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·) (hl i j) (hl j k))).symm)
  · exact EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans (hl i j)

/-- On the underlying category the functor is the inclusion of the morphisms. -/
theorem underlying_functor_map {m l : CubeFam n} (f : m ⟶ l) :
    (CoherentNerve.underlying (functor n)).map f = inclusion n m l f := by
  rw [CoherentNerve.underlying_map, CubeFam.homEquiv'_eq]
  exact (OperadicNerve.Fam.homEquiv'_symm_eq _).trans rfl

/-- The map of nerves lies over pointed finite sets. -/
theorem nerveMap_comp_proj (n : ℕ) :
    nerveMap n ≫ OperadicNerve.proj (CubeObj.points n) CubeObj.continuous_comp =
      LittleCubesOperad.liftProj.{1} n := by
  ext d x
  change CoherentNerve.toNerveApp
      (OperadicNerve.Fam.isConstantOnEdges_indexFunctor _ _) d.unop.len
      (EnrichedFunctor.comp SSet x.down (functor n)) =
    CoherentNerve.toNerveApp (CubeFam.isConstantOnEdges_indexFunctor n) d.unop.len x.down ⋙
      LittleCubesOperad.liftFinPtd
  unfold CoherentNerve.toNerveApp
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq ?_
  refine (congrArg (OperadicNerve.Fam.indexFunctor (CubeObj.points n)
    (CubeObj.continuous_comp (n := n))).map
    ((CoherentNerve.underlying_comp_map x.down (functor n) _).trans
      (underlying_functor_map _))).trans ?_
  refine Eq.trans (index_toLittle _).symm ?_
  exact congrArg CubeFam.Hom.index ((homeomorph n _ _).apply_symm_apply _)

end FurtherTheory.SingleCubes

end
