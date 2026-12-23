import Canon.Bridge.Proofs.HigherBord.Natural.Tuples
import Canon.Bridge.Proofs.HigherBord.Smoothing.Tuples

/-!
# Continuous and smooth families of ordered closed intervals

The simplices of the simplicial space of ordered closed intervals are, in the source, families
over the extended simplex whose end points are smooth in the parameter.  The proofs about bordisms
use families over the topological simplex whose end points are continuous.  A smooth family
restricts to a continuous one, and this restriction is an equivalence of the two simplicial spaces.

## Main definitions

* `gridSpace n`: the `n`-uple simplicial space of continuous families of intervals.
* `restrictGrid n`, `restrictIntervals`: the restriction, in `n` directions and in one direction.

## Main results

* `isWeakEquivalence_restrictGrid`, `bijective_restrictGrid`: in `n` directions the restriction is
  a weak equivalence at every level, and bijective on vertices.
* `isWeakEquivalence_restrictIntervals`, `bijective_restrictIntervals`: the same in one direction.
-/

noncomputable section

open CategoryTheory Opposite HigherBord HigherCat.Bridge Canon.Bordism
open scoped Simplicial

namespace Published3.Links.ContinuousIntervals

/-- A map of simplicial sets which corresponds to a weak equivalence under bijections of the
simplices is a weak equivalence. -/
theorem isWeakEquivalence_of_bijective {X Y X' Y' : SSet.{0}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (hf : Canon.IsWeakEquivalence f) (a : X ⟶ X') (b : Y ⟶ Y')
    (ha : ∀ L, Function.Bijective (a.app L)) (hb : ∀ L, Function.Bijective (b.app L))
    (h : a ≫ f' = f ≫ b) : HigherCat.IsWeakEquivalence f' := by
  have := fun L => (isIso_iff_bijective (a.app L)).2 (ha L)
  have := fun L => (isIso_iff_bijective (b.app L)).2 (hb L)
  have := NatIso.isIso_of_isIso_app a
  have := NatIso.isIso_of_isIso_app b
  refine (isWeakEquivalence_iff _).1 ?_
  rw [show f' = inv a ≫ f ≫ b from (IsIso.eq_inv_comp a).2 h]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp (hf.comp (Canon.IsWeakEquivalence.of_isIso _))

/-- The `n`-uple simplicial space whose simplices are the grids of continuous families of ordered
closed intervals and whose structure maps reindex them. -/
def gridSpace (n : ℕ) : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj := fun L => IntervalGrid (fun i => (K.unop i).len) L.unop.len
      map := fun f => ↾fun I => I.reindex (fun _ => OrderHom.id) f.unop
      map_id := fun _ => ConcreteCategory.hom_ext _ _ fun I => I.reindex_id
      map_comp := fun f f' => ConcreteCategory.hom_ext _ _ fun I =>
        (I.reindex_reindex (fun _ => OrderHom.id) f.unop (fun _ => OrderHom.id) f'.unop).symm }
  map g :=
    { app := fun L => ↾fun I => I.reindex (fun i => (g.unop i).toOrderHom) (𝟙 L.unop)
      naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun I => by
        refine (I.reindex_reindex (fun _ => OrderHom.id) f.unop
          (fun i => (g.unop i).toOrderHom) (𝟙 _)).trans ?_
        refine Eq.trans ?_ (I.reindex_reindex (fun i => (g.unop i).toOrderHom) (𝟙 _)
          (fun _ => OrderHom.id) f.unop).symm
        rw [Category.id_comp, Category.comp_id]
        rfl }
  map_id _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun I => I.reindex_id)
  map_comp u v := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun I =>
    (I.reindex_reindex (fun i => (u.unop i).toOrderHom) (𝟙 _)
      (fun i => (v.unop i).toOrderHom) (𝟙 _)).symm)

variable {k k' l : ℕ}

/-- Restriction to the topological simplex turns the change of parameters of a smooth family of
intervals and the selection of intervals into the reindexing of the continuous family. -/
theorem toFamily_reindex {a b : SimplexCategory} (f : a ⟶ b) (g : Fin (k' + 1) →o Fin (k + 1))
    (I : IntSimplex k b.len) :
    ((I.reindex g).spatial f.toOrderHom).toFamily (l := a.len) = I.toFamily.reindex g f := by
  refine IntervalFamily.ext ?_ ?_
  · funext j s
    exact congrArg _ (stdToExt_map f s).symm
  · funext j s
    exact congrArg _ (stdToExt_map f s).symm

/-- Restriction to topological simplices, in `n` directions. -/
def restrictGrid (n : ℕ) : IntN n ⟶ gridSpace n where
  app _ :=
    { app := fun _ => ↾fun I => toGrid I
      naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun I =>
        funext fun i => toFamily_reindex f.unop OrderHom.id (I i) }
  naturality _ _ g := SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun I =>
    funext fun i => by
      refine Eq.trans ?_ (toFamily_reindex (𝟙 L.unop) (g.unop i).toOrderHom (I i))
      exact (congrArg IntSimplex.toFamily (IntSimplex.spatial_id _)).symm

/-- In `n` directions the restriction is a weak equivalence at every level. -/
theorem isWeakEquivalence_restrictGrid (n : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((restrictGrid n).app K) := by
  let a : ((PBordGamma 0 n).obj (0 : ℕ)).obj K ⟶ (IntN n).obj K :=
    { app := fun _ => ↾fun p : StablePBordTuple 0 n 0 _ _ => p.1.1
      naturality := fun _ _ _ => rfl }
  let b : (Canon.PBordOfDim 0 n).obj (⟨0⟩, K) ⟶ (gridSpace n).obj K :=
    { app := fun _ => ↾fun σ : BordismFamilyOfDim 0 n 0 _ _ => σ.intervals
      naturality := fun _ _ _ => rfl }
  refine isWeakEquivalence_of_bijective
    (isWeakEquivalence_tupleRestrict K (hasSmoothing 0 n 0 _)) a b (fun _ => ?_) (fun _ => ?_) rfl
  · exact ⟨fun p q h => Subtype.ext (Prod.ext h (Subsingleton.elim _ _)),
      fun I => ⟨⟨(I, fun β => β.elim0), ⟨0, fun β => β.elim0⟩, fun β => β.elim0⟩, rfl⟩⟩
  · exact ⟨fun σ τ h => BordismFamilyOfDim.ext h (Subsingleton.elim _ _),
      fun I => ⟨⟨I, fun β => β.elim0, fun β => β.elim0, fun β => β.elim0⟩, rfl⟩⟩

/-- Over a point a continuous family of intervals is a smooth one. -/
theorem bijective_toFamily :
    Function.Bijective (IntSimplex.toFamily (k := k) (l := 0)) := by
  have hs : ∀ s t : ExtSimplex 0, s = t := fun s t => ExtSimplex.ext (funext fun i => by
    obtain rfl := Fin.fin_one_eq_zero i
    simpa using s.2.trans t.2.symm)
  have ht : ∀ s t : Canon.TopologicalSimplex 0, s = t :=
    (inferInstance : Subsingleton (stdSimplex ℝ (Fin 1))).elim
  let s₀ : Canon.TopologicalSimplex 0 := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  have hsm : ∀ g : ExtSimplex 0 → ℝ, ExtSimplex.IsSmooth g := fun g =>
    ⟨fun _ => g (ExtSimplex.vertex 0), contDiff_const, fun s => congrArg g (hs _ s)⟩
  refine ⟨fun I J h => IntSimplex.ext ?_ ?_, fun F => ⟨⟨fun j _ => F.lo j s₀, fun j _ => F.hi j s₀,
    fun _ => hsm _, fun _ => hsm _, fun j _ => F.lo_lt_hi j s₀, fun _ _ h _ => F.monotone_lo s₀ h,
    fun _ _ h _ => F.monotone_hi s₀ h⟩, IntervalFamily.ext ?_ ?_⟩⟩
  · funext j s
    rw [hs s (stdToExt s₀)]
    exact congrFun (congrFun (congrArg IntervalFamily.lo h) j) s₀
  · funext j s
    rw [hs s (stdToExt s₀)]
    exact congrFun (congrFun (congrArg IntervalFamily.hi h) j) s₀
  · funext j s
    exact congrArg (F.lo j) (ht _ _)
  · funext j s
    exact congrArg (F.hi j) (ht _ _)

/-- In `n` directions the restriction is bijective on vertices. -/
theorem bijective_restrictGrid (n : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    Function.Bijective (((restrictGrid n).app K).app (op ⦋0⦌)) :=
  ⟨fun _ _ h => funext fun i => bijective_toFamily.1 (congrFun h i), fun F =>
    ⟨fun i => (bijective_toFamily.2 (F i)).choose,
      funext fun i => (bijective_toFamily.2 (F i)).choose_spec⟩⟩

/-- Over a point the **grids of continuous families of intervals** are the vertices of the official
`n`-uple simplicial space of ordered closed intervals. -/
theorem bijective_toGrid (n : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    Function.Bijective fun I : ((IntN n).obj K).obj (op ⦋0⦌) =>
      (toGrid I : IntervalGrid (fun i => (K.unop i).len) 0) :=
  bijective_restrictGrid n K

/-- The **structure maps** of the official `n`-uple simplicial space of ordered closed intervals
restrict to the reindexing of the grids of continuous families. -/
theorem toGrid_map (n : ℕ) {K K' : (Fin n → SimplexCategory)ᵒᵖ} {L L' : SimplexCategoryᵒᵖ}
    (g : K ⟶ K') (f : L ⟶ L') (I : ((IntN n).obj K).obj L) :
    toGrid (((IntN n).map g).app L' (((IntN n).obj K).map f I)) =
      (toGrid I).reindex (fun i => (g.unop i).toOrderHom) f.unop :=
  funext fun i => toFamily_reindex f.unop (g.unop i).toOrderHom (I i)

/-- The simplicial space whose simplices are the continuous families of ordered closed intervals
and whose structure maps reindex them. -/
def intervalSpace : SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj := fun L => IntervalFamily K.unop.len L.unop.len
      map := fun f => ↾fun I => I.reindex OrderHom.id f.unop
      map_id := fun _ => ConcreteCategory.hom_ext _ _ fun I =>
        congrFun (IntervalGrid.reindex_id fun _ : Fin 1 => I) 0
      map_comp := fun f f' => ConcreteCategory.hom_ext _ _ fun I =>
        (congrFun (IntervalGrid.reindex_reindex (fun _ : Fin 1 => I) (fun _ => OrderHom.id) f.unop
          (fun _ => OrderHom.id) f'.unop) 0).symm }
  map g :=
    { app := fun L => ↾fun I => I.reindex g.unop.toOrderHom (𝟙 L.unop)
      naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun I =>
        congrFun (ConcreteCategory.congr_hom (((gridSpace 1).map
          (Quiver.Hom.op fun _ => g.unop)).naturality f) fun _ => I) 0 }
  map_id _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun I =>
    congrFun (IntervalGrid.reindex_id fun _ : Fin 1 => I) 0)
  map_comp u v := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun I =>
    (congrFun (IntervalGrid.reindex_reindex (fun _ : Fin 1 => I) (fun _ => u.unop.toOrderHom) (𝟙 _)
      (fun _ => v.unop.toOrderHom) (𝟙 _)) 0).symm)

/-- Restriction to topological simplices, in one direction. -/
def restrictIntervals : HigherBord.Int ⟶ intervalSpace where
  app _ :=
    { app := fun _ => ↾fun I => IntSimplex.toFamily I
      naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun I =>
        toFamily_reindex f.unop OrderHom.id I }
  naturality _ _ g := SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun I =>
    (congrArg IntSimplex.toFamily (IntSimplex.spatial_id _)).symm.trans
      (toFamily_reindex (𝟙 L.unop) g.unop.toOrderHom I)

/-- In one direction the restriction is a weak equivalence at every level. -/
theorem isWeakEquivalence_restrictIntervals (K : SimplexCategoryᵒᵖ) :
    HigherCat.IsWeakEquivalence (restrictIntervals.app K) := by
  let K' : (Fin 1 → SimplexCategory)ᵒᵖ := op fun _ => K.unop
  let a : (IntN 1).obj K' ⟶ HigherBord.Int.obj K :=
    { app := fun _ => ↾fun I => I 0
      naturality := fun _ _ _ => rfl }
  let b : (gridSpace 1).obj K' ⟶ intervalSpace.obj K :=
    { app := fun _ => ↾fun I => I 0
      naturality := fun _ _ _ => rfl }
  exact isWeakEquivalence_of_bijective ((isWeakEquivalence_iff _).2
    (isWeakEquivalence_restrictGrid 1 K')) a b
    (fun _ => (Equiv.funUnique (Fin 1) _).bijective)
    (fun _ => (Equiv.funUnique (Fin 1) _).bijective) rfl

/-- The **structure maps** of the official simplicial space of ordered closed intervals restrict to
the reindexing of the continuous families. -/
theorem toFamily_map {K K' L L' : SimplexCategoryᵒᵖ} (g : K ⟶ K') (f : L ⟶ L')
    (I : (HigherBord.Int.obj K).obj L) :
    IntSimplex.toFamily ((HigherBord.Int.map g).app L' ((HigherBord.Int.obj K).map f I)) =
      (IntSimplex.toFamily I).reindex g.unop.toOrderHom f.unop :=
  toFamily_reindex f.unop g.unop.toOrderHom I

/-- In one direction the restriction is bijective on vertices. -/
theorem bijective_restrictIntervals (K : SimplexCategoryᵒᵖ) :
    Function.Bijective ((restrictIntervals.app K).app (op ⦋0⦌)) :=
  bijective_toFamily

end Published3.Links.ContinuousIntervals
