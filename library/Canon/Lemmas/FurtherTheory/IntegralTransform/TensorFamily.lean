import Canon.InfinityCat.IntegralTransform
import Canon.Lemmas.FurtherTheory.LinearFunctors.UnitValue
import Canon.Lemmas.FurtherTheory.ModuleAlong.ModuleMap
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare

/-!
# Tensor products with a kernel, as a family of linear functors

Let `f : A ⟶ B` and `hB : B ⟶ E` be monoidal functors.  The tensor products `hB b ⊗ K` with the
objects `K` of `E` are a family of functors of `b` that are linear over `A`.  They are equivalent,
over `A` and naturally in `b` and `K`, to the outputs of the squares of an integral transform.

## Main results

* `FurtherTheory.IntegralTransform.exists_tensorFamily`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.SectionKan leftModuleOfFunctor
open InfinityCat.HomInitial (endMap)
open MonoidalClosed (uncurry curry)

namespace FurtherTheory.IntegralTransform

open UnitValue

variable {A B E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {hB : B ⟶ E}

/-- The last two vertices are the last one and the marked one. -/
theorem uncurry_lastIntervalArrow {K : SSet.{u}} (b : K ⟶ NDelta.{u} 1) :
    lift (snd _ _) (fst _ _) ≫ uncurry (b ≫ NDelta.lastIntervalArrow) =
      b ▷ Δ[1] ≫ nerveHomotopy DeltaN.lastVertex.{u} ≫ NDelta.addMarked := by
  have h : nerveHomotopy (NatTrans.op DeltaN.lastInterval.{u} :
        (DeltaN.addMarked ⋙ DeltaN.addMarked).op ⟶ _) =
      nerveHomotopy DeltaN.lastVertex.{u} ≫ NDelta.addMarked := by
    refine Eq.symm ((nerveHomotopy_whiskerRight DeltaN.lastVertex.{u} DeltaN.addMarked.{u}.op).trans
      (nerveHomotopy_congr rfl ?_ fun j => ?_))
    · exact CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f =>
        heq_of_eq (DeltaN.addMarked.{u}.op.map_id _)
    · refine heq_of_eq (Quiver.Hom.unop_inj (funext fun k => ?_))
      ext i : 3
      have h₀ := SimplexCategory.addTop_map_apply_castSucc
        (SimplexCategory.const ⦋0⦌ (SimplexCategory.addTop.obj (j.unop.shape k)) (Fin.last _)) 0
      have h₁ := SimplexCategory.addTop_map_apply_last
        (SimplexCategory.const ⦋0⦌ (SimplexCategory.addTop.obj (j.unop.shape k)) (Fin.last _))
      fin_cases i
      · exact h₀
      · exact h₁
  refine Eq.trans ?_ (congrArg (b ▷ Δ[1] ≫ ·) h)
  have e : lift (snd _ _) (fst _ _) ≫ Δ[1] ◁ b ≫ lift (snd _ _) (fst _ _) = b ▷ Δ[1] := by
    ext d x <;> rfl
  rw [MonoidalClosed.uncurry_natural_left, NDelta.lastIntervalArrow, MonoidalClosed.uncurry_curry]
  exact (reassoc_of% e) _

/-- The object of `B` that an object of `B`, as a module over `A`, is given by. -/
noncomputable def marked (hf : f ≫ qB = p) :
    (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) ⟶ (deltaUnderlying 1 qB : SSet.{u}) :=
  ModuleAlong.fibreSource hf 0

/-- It is the marked source. -/
theorem marked_ι (hf : f ≫ qB = p) : marked hf ≫ (deltaUnderlying 1 qB).ι =
    (tensoredUnderlying p (toAlgebra qB f)).ι ≫ source qB f :=
  ModuleAlong.fibreSource_ι hf 0

/-- The object of `E` of an object of `E` as a module over itself. -/
theorem source₀_ι : source₀ qE ≫ (deltaUnderlying 1 qE).ι =
    (tensoredUnderlying qE (toAlgebra qE (𝟙 E))).ι ≫ source qE (𝟙 E) :=
  ModuleAlong.fibreSource_ι (isMonoidalFunctor_id qE).1 0

/-- **The tensored object.**  An arrow of `E`, as a module over itself, from a family with the last
entry `k` over the marked edge of `a`, ends at `a ⊗ k`, naturally and over `E`. -/
theorem exists_comparison_arrow (hE : IsDeltaMonoidal 1 qE)
    (T : Tensors qE (toAlgebra qE (𝟙 E)))
    {s : (deltaUnderlying 1 qE : SSet.{u}) ⟶
      (tensoredUnderlying qE (toAlgebra qE (𝟙 E)) : SSet.{u})}
    (hs : AreNaturallyEquivalent (source₀ qE ≫ s) (𝟙 _)) {K : SSet.{u}}
    (l : Δ[1] ⊗ K ⟶ leftModuleOfFunctor qE (𝟙 E))
    (hl : ∀ x, IsCoCartesianEdge (toAlgebra qE (𝟙 E) ≫ qE)
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const x) ≫ l)))
    (a : K ⟶ leftModuleOfFunctor qE (𝟙 E)) (k : K ⟶ (deltaUnderlying 1 qE : SSet.{u}))
    (ha : l ≫ toAlgebra qE (𝟙 E) = Δ[1] ◁ a ≫ uncurry (arrow qE (𝟙 E)))
    (c : K ⊗ Δ[1] ⟶ E) (hc : c ≫ qE = (a ≫ toAlgebra qE (𝟙 E) ≫ qE) ▷ Δ[1] ≫
      nerveHomotopy DeltaN.lastVertex.{u} ≫ NDelta.addMarked)
    (hc₀ : ι₀ ≫ c = endMap 0 K ≫ l ≫ source qE (𝟙 E))
    (hc₁ : ι₁ ≫ c = k ≫ (deltaUnderlying 1 qE).ι)
    (hcc : ∀ x, IsCoCartesianEdge qE (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ c))) :
    ∃ η : K ⊗ Δ[1] ⟶ leftModuleOfFunctor qE (𝟙 E),
      ι₀ ≫ η = lift a (k ≫ s) ≫ T.value ∧ ι₁ ≫ η = endMap 1 K ≫ l ∧
      η ≫ toAlgebra qE (𝟙 E) = fst _ _ ≫ a ≫ toAlgebra qE (𝟙 E) ∧
      IsInvertibleTransformation η := by
  have := quasicategory_nDelta_one.{u}
  have hid := isMonoidalFunctor_id qE
  have hM := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hE hE hid
  obtain ⟨_, _, _, -⟩ := id hM.isIsofibration
  have hq := hM.isCoCartesianFibration
  have hqE := hE.isCoCartesianFibration
  have := hq.1
  have := hqE.1
  let r := toAlgebra qE (𝟙 E)
  let M₀ := tensoredUnderlying qE r
  let l₀ : Δ[1] ⊗ K ⟶ leftModuleOfFunctor qE (𝟙 E) := Δ[1] ◁ lift a (k ≫ s) ≫ T.act
  have hl₀ : l₀ ≫ r = l ≫ r := by
    rw [Category.assoc, T.act_comp, ← MonoidalCategory.whiskerLeft_comp_assoc, lift_fst, ha]
  let b₀ : K ⟶ shift qE r := lift a (k ≫ s) ≫ T.start
  have hb₀ : b₀ ≫ pullback.fst _ _ = endMap 0 K ≫ l₀ := by
    rw [Category.assoc, ← T.act_zero, ← reassoc_of% endMap_comp]
  have hb₀s : b₀ ≫ pullback.snd _ _ = a ≫ r ≫ qE := by
    rw [Category.assoc, T.start_snd, lift_fst_assoc]
  let b : K ⟶ shift qE r := pullback.lift (endMap 0 K ≫ l) (a ≫ r ≫ qE) (by
    have h := b₀ ≫= pullback.condition (f := r ≫ qE) (g := NDelta.addMarked.{u})
    rw [reassoc_of% hb₀, reassoc_of% hb₀s, reassoc_of% hl₀] at h
    simpa only [Category.assoc] using h)
  have hb : b ≫ pullback.fst _ _ = endMap 0 K ≫ l := pullback.lift_fst _ _ _
  have hbs : b ≫ pullback.snd _ _ = a ≫ r ≫ qE := pullback.lift_snd _ _ _
  -- the last entries
  have h₀ : AreNaturallyEquivalent (b₀ ≫ T.last) (k ≫ s) := by
    have h := T.start_last.comp_left (lift a (k ≫ s))
    rw [lift_snd] at h
    simpa only [b₀, Category.assoc] using h
  have hsrc : source qE (𝟙 E) ≫ qE = (r ≫ qE) ≫ NDelta.addMarked := ModuleAlong.source_comp hid.1
  have h₁ : AreNaturallyEquivalent ((b ≫ T.last) ≫ source₀ qE) k := by
    have e₁ : ι₁ ≫ b ▷ Δ[1] ≫ T.transport ≫ source qE (𝟙 E) =
        ((b ≫ T.last) ≫ source₀ qE) ≫ (deltaUnderlying 1 qE).ι := by
      rw [ι₁_comp_assoc, reassoc_of% T.transport_one, Category.assoc, Category.assoc, source₀_ι]
    obtain ⟨θ, θ₀, θ₁, θq, hθ⟩ := hqE.exists_invertible_between_ends
      (b ▷ Δ[1] ≫ T.transport ≫ source qE (𝟙 E)) c
      (by
        rw [hc, Category.assoc, Category.assoc, hsrc, Category.assoc,
          reassoc_of% T.transport_comp, ← hbs]
        simp only [comp_whiskerRight, Category.assoc]
        exact congrArg (b ▷ Δ[1] ≫ ·) (Category.assoc _ _ _).symm)
      (by rw [hc₀, ι₀_comp_assoc, reassoc_of% T.transport_zero, reassoc_of% hb])
      (fun x => by
        rw [lift_whiskerRight_assoc, const_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
        exact ((hid.isCoCartesianEdge_module_iff hqE hqE _).1 (T.isCoCartesianEdge _)).2) hcc
    refine areNaturallyEquivalent_lift_fibre θ (θ₀.trans e₁) (θ₁.trans hc₁) ?_ hθ
    rw [θq, ← Category.assoc ι₁, e₁, Category.assoc, fibre_ι_comp, comp_const, comp_const]
  have h₂ : AreNaturallyEquivalent (b ≫ T.last) (k ≫ s) := by
    have h := hs.comp_left (b ≫ T.last)
    rw [Category.comp_id, ← Category.assoc] at h
    exact h.symm.trans (h₁.comp_right s)
  obtain ⟨η, η₀, η₁, hη, hηi⟩ := T.exists_vertical (l := l₀) (l' := l) hl₀.symm
    (fun x => ((hM.isCoCartesianEdge_iff _).1 (by
      rw [lift_whiskerLeft_assoc, const_comp]
      exact T.isCoCartesianEdge_act _)).1)
    (fun x => ((hM.isCoCartesianEdge_iff _).1 (hl x)).1) hb₀ hb (hbs.trans hb₀s.symm)
    (h₀.trans h₂.symm)
  refine ⟨η, η₀.trans ?_, η₁, hη.trans ?_, hηi⟩
  · rw [reassoc_of% endMap_comp]
    rfl
  · rw [hl₀, ha, ← arrow_one, ← InfinityCat.lift_const_uncurry]
    rfl

variable (qE) in
/-- An object of `E` tensored over itself, as one over the identity. -/
noncomputable def overSelf : (selfTensored qE : SSet.{u}) ⟶ leftModuleOfFunctor qE (𝟙 E) :=
  pullback.lift (selfTensored.toOperad qE) (𝟙 _) (by rw [Category.comp_id, Category.id_comp])

/-- It is given by the same object. -/
theorem overSelf_snd : overSelf qE ≫ pullback.snd _ _ = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- It lies over the same object. -/
theorem overSelf_toAlgebra : overSelf qE ≫ toAlgebra qE (𝟙 E) = selfTensored.toOperad qE :=
  pullback.lift_fst _ _ _

/-- It has the same marked source. -/
theorem overSelf_source : overSelf qE ≫ source qE (𝟙 E) = selfTensored.source qE := by
  rw [source, reassoc_of% overSelf_snd]

/-- **The output of a square is the tensor product of its inputs**, naturally and over `E`. -/
theorem exists_comparison_output (hE : IsDeltaMonoidal 1 qE)
    (T : Tensors qE (toAlgebra qE (𝟙 E)))
    {s : (deltaUnderlying 1 qE : SSet.{u}) ⟶
      (tensoredUnderlying qE (toAlgebra qE (𝟙 E)) : SSet.{u})}
    (hs : AreNaturallyEquivalent (source₀ qE ≫ s) (𝟙 _)) {K : SSet.{u}}
    (y : K ⟶ transformSquares qE) (a : K ⟶ leftModuleOfFunctor qE (𝟙 E))
    (k : K ⟶ (deltaUnderlying 1 qE : SSet.{u}))
    (ha : y ≫ transformSquares.inputs qE ≫ fst _ _ = a ≫ arrow qE (𝟙 E))
    (hk : y ≫ transformSquares.inputs qE ≫ snd _ _ = k ≫ (deltaUnderlying 1 qE).ι) :
    ∃ η : K ⊗ Δ[1] ⟶ leftModuleOfFunctor qE (𝟙 E),
      ι₀ ≫ η = lift a (k ≫ s) ≫ T.value ∧
      ι₁ ≫ η = y ≫ transformSquares.output qE ≫ overSelf qE ∧
      η ≫ toAlgebra qE (𝟙 E) = fst _ _ ≫ a ≫ toAlgebra qE (𝟙 E) ∧
      IsInvertibleTransformation η := by
  have hqE := hE.isCoCartesianFibration
  let X := selfTensored (selfTensored.toBase qE)
  obtain ⟨x, hx⟩ : ∃ x : K ⟶ (X : SSet.{u}), x = y ≫ pullback.snd _ _ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : K ⟶ (coCartesianArrows qE : SSet.{u}), z = y ≫ pullback.fst _ _ :=
    ⟨_, rfl⟩
  have hz₀ : z ≫ (coCartesianArrows qE).ι ≫ arrowEnd E 0 =
      x ≫ selfTensored.source (selfTensored.toBase qE) ≫ selfTensored.source qE := by
    have := y ≫= pullback.condition (f := (coCartesianArrows qE).ι ≫
      CartesianMonoidalCategory.lift (arrowEnd E 0) ((ihom (Δ[1] : SSet.{u})).map qE))
      (g := CartesianMonoidalCategory.lift
        (selfTensored.source (selfTensored.toBase qE) ≫ selfTensored.source qE)
        (selfTensored.toBase (selfTensored.toBase qE) ≫ NDelta.lastIntervalArrow)) =≫ fst _ _
    simpa [hx, hz] using this
  have hz₁ : z ≫ (coCartesianArrows qE).ι ≫ (ihom (Δ[1] : SSet.{u})).map qE =
      x ≫ selfTensored.toBase (selfTensored.toBase qE) ≫ NDelta.lastIntervalArrow := by
    have := y ≫= pullback.condition (f := (coCartesianArrows qE).ι ≫
      CartesianMonoidalCategory.lift (arrowEnd E 0) ((ihom (Δ[1] : SSet.{u})).map qE))
      (g := CartesianMonoidalCategory.lift
        (selfTensored.source (selfTensored.toBase qE) ≫ selfTensored.source qE)
        (selfTensored.toBase (selfTensored.toBase qE) ≫ NDelta.lastIntervalArrow)) =≫ snd _ _
    simpa [hx, hz] using this
  have hxa : x ≫ X.ι ≫ (ihom (Δ[1] : SSet.{u})).map (selfTensored.toOperad qE) =
      a ≫ arrow qE (𝟙 E) := by
    rw [← ha, transformSquares.inputs, lift_fst, hx, Category.assoc]
  have hzk : z ≫ (coCartesianArrows qE).ι ≫ arrowEnd E 1 = k ≫ (deltaUnderlying 1 qE).ι := by
    rw [← hk, transformSquares.inputs, lift_snd, hz, Category.assoc]
  have hxb : x ≫ selfTensored.toBase (selfTensored.toBase qE) = a ≫ toAlgebra qE (𝟙 E) ≫ qE := by
    have := hxa =≫ (arrowEnd E 1 ≫ qE)
    simp only [Category.assoc, reassoc_of% map_arrowEnd, reassoc_of% arrow_one] at this
    exact this
  have hsw : ∀ (g : K ⟶ (ihom (Δ[1] : SSet.{u})).obj E) (i : Fin 2) (j : K ⟶ K ⊗ Δ[1]),
      j ≫ fst _ _ = 𝟙 K → j ≫ snd _ _ = SSet.const (stdSimplex.obj₀Equiv.symm i) →
      j ≫ lift (snd _ _) (fst _ _) ≫ uncurry g = g ≫ arrowEnd E i := fun g i j h h' => by
    rw [comp_lift_assoc, h, h', InfinityCat.lift_const_uncurry]
  have hend : ∀ i : Fin 2, endMap i K ≫ uncurry (x ≫ X.ι) = x ≫ X.ι ≫ arrowEnd _ i := fun i =>
    (InfinityCat.lift_const_uncurry _ i).trans (Category.assoc _ _ _)
  obtain ⟨η, η₀, η₁, hη, hηi⟩ := exists_comparison_arrow hE T hs
    (uncurry (x ≫ X.ι) ≫ overSelf qE)
    (fun v => by
      have h := selfTensored.isCoCartesianEdge_vertex (x.app _ v)
      rw [← Category.assoc, SSet.yonedaEquiv_comp, ← ihomEdge_app]
      refine isCoCartesianEdge_of_components hqE ?_ ?_
      · rw [← NatTrans.comp_app_apply, overSelf_toAlgebra]
        exact selfTensored.isCoCartesianEdge_toOperad_of_toBase hqE h
      · rw [← NatTrans.comp_app_apply, overSelf_source]
        exact selfTensored.isCoCartesianEdge_source hqE h)
    a k
    (by
      rw [Category.assoc, overSelf_toAlgebra, ← MonoidalClosed.uncurry_natural_right,
        Category.assoc, hxa, MonoidalClosed.uncurry_natural_left])
    (lift (snd _ _) (fst _ _) ≫ uncurry (z ≫ (coCartesianArrows qE).ι))
    (by
      rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right, Category.assoc, hz₁,
        ← Category.assoc, hxb, uncurry_lastIntervalArrow])
    (by
      rw [hsw _ 0 _ (ι₀_fst _) (ι₀_snd _), Category.assoc, hz₀, Category.assoc, overSelf_source,
        reassoc_of% hend]
      simp only [selfTensored.source, Category.assoc, X])
    (by rw [hsw _ 1 _ (ι₁_fst _) (ι₁_snd _), Category.assoc, hzk])
    (fun v => by
      rw [comp_lift_assoc, lift_snd, lift_fst, ← ihomEdge_app]
      exact (vertex_mem_fullSubcomplex_iff _).1 (z.app _ v).2)
  refine ⟨η, η₀, η₁.trans ?_, hη, hηi⟩
  rw [reassoc_of% hend, transformSquares.output, hx]
  simp only [selfTensored.toOperad, Category.assoc, X]

/-- A functor of modules applies the functor to marked sources. -/
theorem moduleMap_source {A' B' : SSet.{u}} {q : B' ⟶ NDelta.{u} 1} {F : A' ⟶ B'} {h : B ⟶ B'}
    {S : leftModuleOfFunctor qB f ⟶ leftModuleOfFunctor q F}
    (hS : S ≫ arrow q F = arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map h) :
    S ≫ source q F = source qB f ≫ h := by
  have := hS =≫ arrowEnd B' 0
  simp only [Category.assoc, map_arrowEnd, arrow] at this
  simpa only [source, selfTensored.source, Category.assoc] using this

/-- **Tensor products with a kernel.**  Tensoring the image `hB b` with `K` is a family of linear
functors of `b`, indexed by `K`, which is equivalent over `A` to the outputs of the squares. -/
theorem exists_tensorFamily (hp : IsDeltaMonoidal 1 p) (hqB : IsDeltaMonoidal 1 qB)
    (hE : IsDeltaMonoidal 1 qE) (hf : IsMonoidalFunctor p qB f) (hh : IsMonoidalFunctor qB qE hB) :
    ∃ (T : leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
        leftModuleOfFunctor qE (f ≫ hB))
      (η : transformData qB f hB qE ⊗ Δ[1] ⟶ leftModuleOfFunctor qE (f ≫ hB)),
      T ≫ toAlgebra qE (f ≫ hB) = fst _ _ ≫ toAlgebra qB f ∧
      (∀ K, IsLinearFunctor p (toAlgebra qB f) (toAlgebra qE (f ≫ hB))
        (lift (𝟙 _) (SSet.const K) ≫ T)) ∧
      ι₀ ≫ η = pullback.fst _ _ ≫ T ∧
      ι₁ ≫ η ≫ pullback.snd _ _ = pullback.snd _ _ ≫ transformSquares.output qE ∧
      η ≫ toAlgebra qE (f ≫ hB) = fst _ _ ≫ pullback.fst _ _ ≫ fst _ _ ≫ toAlgebra qB f ∧
      IsInvertibleTransformation η ∧
      ∀ (K : (deltaUnderlying 1 qE : SSet.{u}) _⦋0⦌) (hK : IsLinearFunctor p (toAlgebra qB f)
        (toAlgebra qE (f ≫ hB)) (lift (𝟙 _) (SSet.const K) ≫ T)) (hg : (f ≫ hB) ≫ qE = p) (P),
        IsMonoidalProduct qE P → AreNaturallyEquivalent
          (hK.underlying ≫ marked hg) (marked hf.1 ≫
            fibreMap hB hh.1 (NDelta.corolla 1) ≫ lift (𝟙 _) (SSet.const K) ≫ P) := by
  have := quasicategory_nDelta_one.{u}
  have hid := isMonoidalFunctor_id qE
  have hqE := hE.isCoCartesianFibration
  have hM := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hE hE hid
  obtain ⟨_, _, _, -⟩ := id hM.isIsofibration
  obtain ⟨T⟩ := nonempty_tensors hM
  obtain ⟨_, _, s, hs, hs'⟩ := isEquivalence_source₀ hE
  obtain ⟨j, hj, hja⟩ := exists_moduleMap (F := f) (F' := 𝟙 E) (φ := f ≫ hB) hh
    (Category.comp_id _).symm
  obtain ⟨i, hi, hia⟩ := exists_moduleMap (F := f ≫ hB) (F' := 𝟙 E) (φ := f ≫ hB) hid rfl
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at hia
  have sq := isPullback_moduleMap (Category.comp_id _).symm hi hia
  let V : leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
    leftModuleOfFunctor qE (𝟙 E) := (j ⊗ₘ s) ≫ T.value
  have hV : V ≫ toAlgebra qE (𝟙 E) = (fst _ _ ≫ toAlgebra qB f) ≫ f ≫ hB := by
    rw [Category.assoc, T.value_comp, tensorHom_fst_assoc, hj]
    simp only [Category.assoc]
  obtain ⟨d, hd⟩ : ∃ d : transformData qB f hB qE ⟶
      leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u}), d = pullback.fst _ _ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : transformData qB f hB qE ⟶ transformSquares qE, y = pullback.snd _ _ :=
    ⟨_, rfl⟩
  have hdy : d ≫ ((arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map hB) ⊗ₘ (deltaUnderlying 1 qE).ι) =
      y ≫ transformSquares.inputs qE := by rw [hd, hy, pullback.condition]
  rw [← hd, ← hy]
  obtain ⟨η, η₀, η₁, hη, hηi⟩ := exists_comparison_output hE T hs.symm y (d ≫ fst _ _ ≫ j)
    (d ≫ snd _ _)
    (by
      rw [← Category.assoc, ← hdy, Category.assoc, tensorHom_fst]
      simp only [Category.assoc, hja])
    (by
      rw [← Category.assoc, ← hdy, Category.assoc, tensorHom_snd]
      simp only [Category.assoc])
  obtain ⟨V', hV'i, hV'⟩ : ∃ V', V' ≫ i = V ∧
      V' ≫ toAlgebra qE (f ≫ hB) = fst _ _ ≫ toAlgebra qB f :=
    ⟨sq.lift _ _ hV, sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
  obtain ⟨η', hη'i, hη'⟩ : ∃ η', η' ≫ i = η ∧
      η' ≫ toAlgebra qE (f ≫ hB) = fst _ _ ≫ d ≫ fst _ _ ≫ toAlgebra qB f :=
    ⟨sq.lift η _ (by rw [hη]; simp only [Category.assoc, hj]), sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
  have hjs : j ≫ source qE (𝟙 E) = source qB f ≫ hB := moduleMap_source hja
  have his : i ≫ source qE (𝟙 E) = source qE (f ≫ hB) := (moduleMap_source (h := 𝟙 E) (by
    rw [hia, CategoryTheory.Functor.map_id, Category.comp_id])).trans (Category.comp_id _)
  have hi₂ : i ≫ pullback.snd _ _ = pullback.snd _ _ := by
    rw [← cancel_mono (selfTensored qE).ι, Category.assoc]
    exact hia
  have hVs : ∀ K, (lift (𝟙 _) (SSet.const K) ≫ V') ≫ source qE (f ≫ hB) =
      j ≫ (lift (𝟙 _) (SSet.const (s.app _ K)) ≫ T.value) ≫ source qE (𝟙 E) := fun K => by
    rw [← his, Category.assoc, reassoc_of% hV'i]
    simp only [V, ← Category.assoc]
    refine congrArg (fun φ => (φ ≫ T.value) ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      <;> simp
  refine ⟨V', η', hV', fun K => ⟨?_, fun e he => ?_⟩, sq.hom_ext ?_ ?_, ?_, hη', fun x => ?_,
    fun K hK hg P hP => ?_⟩
  · rw [Category.assoc, hV', lift_fst_assoc, Category.id_comp]
  · obtain ⟨hA, hB'⟩ := (hf.isCoCartesianEdge_module_iff hp.isCoCartesianFibration
      hqB.isCoCartesianFibration e).1 he
    refine isCoCartesianEdge_of_components hqE ?_ ?_
    · rwa [← NatTrans.comp_app_apply, Category.assoc, hV', lift_fst_assoc, Category.id_comp]
    · have hje : IsCoCartesianEdge (toAlgebra qE (𝟙 E) ≫ qE) (j.app _ e) := by
        refine isCoCartesianEdge_of_components hqE ?_ ?_
        · rw [← NatTrans.comp_app_apply, hj]
          exact hh.2 _ (hf.2 _ hA)
        · rw [← NatTrans.comp_app_apply, hjs]
          exact hh.2 _ hB'
      have h := ((hid.isCoCartesianEdge_module_iff hqE hqE _).1
        ((T.isLinearFunctor hM (s.app _ K)).2 _ hje)).2
      rw [← NatTrans.comp_app_apply, hVs]
      exact h
  · rw [Category.assoc, Category.assoc, hη'i, hV'i, η₀]
    simp only [V, ← Category.assoc]
    refine congrArg (· ≫ T.value) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  · rw [Category.assoc, Category.assoc, hη', hV', ι₀_fst_assoc]
  · rw [← hi₂, reassoc_of% hη'i, reassoc_of% η₁, overSelf_snd, Category.comp_id]
  · refine isInvertibleEdge_of_isPullback sq _ ?_ (s := (d ≫ fst _ _ ≫ toAlgebra qB f).app _ x) ?_
    · refine isInvertibleEdge_of_edge_eq ?_ (hηi x)
      rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc,
        hη'i]
    · rw [Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc, hη', lift_fst_assoc, const_comp]
      exact SSet.yonedaEquiv_const_one _
  · let U := tensoredUnderlying p (toAlgebra qB f)
    have hjq : j ≫ toAlgebra qE (𝟙 E) ≫ qE = toAlgebra qB f ≫ p := by
      rw [reassoc_of% hj, ← hg, Category.assoc]
    let J : (U : SSet.{u}) ⟶ (tensoredUnderlying qE (toAlgebra qE (𝟙 E)) : SSet.{u}) :=
      Subcomplex.lift (U.ι ≫ j) (range_le_fibre _ _ _ (by rw [Category.assoc, hjq, fibre_ι_comp]))
    have hJ : J ≫ (tensoredUnderlying qE (toAlgebra qE (𝟙 E))).ι = U.ι ≫ j := Subcomplex.lift_ι _ _
    have e₀ : J ≫ source₀ qE =
        marked hf.1 ≫ fibreMap hB hh.1 (NDelta.corolla 1) := by
      have hm : fibreMap hB hh.1 (NDelta.corolla 1) ≫ (deltaUnderlying 1 qE).ι =
        (deltaUnderlying 1 qB).ι ≫ hB := Subcomplex.lift_ι _ _
      rw [← cancel_mono (deltaUnderlying 1 qE).ι, Category.assoc, source₀_ι, reassoc_of% hJ, hjs,
        Category.assoc, hm, reassoc_of% marked_ι]
    have e₁ : hK.underlying ≫ marked hg =
        J ≫ lift (𝟙 _) (SSet.const (s.app _ K)) ≫ T.value₀ ≫ source₀ qE := by
      have hu : hK.underlying ≫ (tensoredUnderlying p (toAlgebra qE (f ≫ hB))).ι =
        U.ι ≫ lift (𝟙 _) (SSet.const K) ≫ V' := rfl
      rw [← cancel_mono (deltaUnderlying 1 qE).ι, Category.assoc, marked_ι, reassoc_of% hu,
        ← Category.assoc (lift _ _), hVs]
      simp only [Category.assoc]
      rw [source₀_ι, reassoc_of% T.value₀_ι, ← reassoc_of% hJ]
      simp only [← Category.assoc]
      refine congrArg (fun φ => (φ ≫ T.value) ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
        <;> simp
    have h := (areNaturallyEquivalent_value₀ T hE hP).comp_left
      (J ≫ lift (𝟙 _) (SSet.const (s.app _ K)))
    have hk := hs'.comp_left (SSet.const K : (U : SSet.{u}) ⟶ _)
    rw [Category.comp_id, ← Category.assoc, const_comp, const_comp] at hk
    have h' := (Operators.areNaturallyEquivalent_lift
      (areNaturallyEquivalent_refl (J ≫ source₀ qE)) hk).comp_right P
    have e₂ : (J ≫ lift (𝟙 _) (SSet.const (s.app _ K))) ≫ (source₀ qE ⊗ₘ source₀ qE) ≫ P =
        lift (J ≫ source₀ qE) (SSet.const ((source₀ qE).app _ (s.app _ K))) ≫ P := by
      simp only [← Category.assoc]
      refine congrArg (· ≫ P) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
    have e₃ : lift (J ≫ source₀ qE) (SSet.const K) ≫ P = marked hf.1 ≫
        fibreMap hB hh.1 (NDelta.corolla 1) ≫ lift (𝟙 _) (SSet.const K) ≫ P := by
      rw [← reassoc_of% e₀]
      simp only [← Category.assoc]
      refine congrArg (· ≫ P) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
    rw [e₂] at h
    rw [e₁, ← e₃]
    simp only [Category.assoc] at h
    exact h.trans h'

end FurtherTheory.IntegralTransform
