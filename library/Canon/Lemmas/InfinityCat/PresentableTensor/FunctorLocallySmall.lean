import Canon.Lemmas.InfinityCat.SmallModel
import Canon.Lemmas.InfinityCat.SmallModelMappingSpaces
import Canon.Lemmas.SSet.CodiscreteHomotopy
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.SSet.HomSpaceNerveCat

/-!
# Mapping spaces of quasicategories of functors are essentially small

Let `J` have small sets of simplices and let `E` be a locally small quasicategory.  Two maps
`F G : J ⟶ E` land in a small model `M` of `E`, onto which the full simplicial subset on its
vertices deforms relative to `M`.  So the mapping space from `F` to `G` in `Fun(J, E)` is homotopy
equivalent to the one in `Fun(J, M)`, which has small sets of simplices.

## Main results

* `InfinityCat.exists_small_homSpace_functors_of_hasSmallFillers`: `Fun(J, E)` is locally small
  as soon as `E` has small fillers.
* `InfinityCat.exists_small_homSpace_functors`: `Fun(J, E)` is locally small.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

variable {J E Z : SSet.{u}}

/-- A constant family of maps, read as a map of two variables. -/
theorem uncurry_const_homOfVertex (f : ((ihom J).obj E) _⦋0⦌) :
    uncurry (SSet.const f : Z ⟶ (ihom J).obj E) = fst J Z ≫ homOfVertex f := by
  rw [show (SSet.const f : Z ⟶ (ihom J).obj E) =
      stdSimplex.isTerminalObj₀.from Z ≫ SSet.yonedaEquiv.symm f by simp,
    uncurry_natural_left, homOfVertex, comp_lift_assoc]
  congr 1

variable {f g : ((ihom J).obj E) _⦋0⦌}

/-- The map of three variables of a family of transformations. -/
noncomputable def transformationMap (k : Z ⟶ homSpace ((ihom J).obj E) f g) :
    J ⊗ (Δ[1] ⊗ Z) ⟶ E :=
  uncurry (homSpaceCylinder k)

theorem transformationMap_comp {Z' : SSet.{u}} (j : Z' ⟶ Z)
    (k : Z ⟶ homSpace ((ihom J).obj E) f g) :
    transformationMap (j ≫ k) = J ◁ Δ[1] ◁ j ≫ transformationMap k := by
  rw [transformationMap, homSpaceCylinder_comp, uncurry_natural_left, transformationMap]

theorem transformationMap_injective :
    Function.Injective (transformationMap :
      (Z ⟶ homSpace ((ihom J).obj E) f g) → (J ⊗ (Δ[1] ⊗ Z) ⟶ E)) := fun _ _ h =>
  homSpaceCylinder_injective (uncurry_injective h)

theorem transformationMap_zero (k : Z ⟶ homSpace ((ihom J).obj E) f g) :
    J ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ transformationMap k =
      fst J Z ≫ homOfVertex f := by
  rw [transformationMap, ← uncurry_natural_left, lift_const_zero_homSpaceCylinder,
    uncurry_const_homOfVertex]

theorem transformationMap_one (k : Z ⟶ homSpace ((ihom J).obj E) f g) :
    J ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Z) ≫ transformationMap k =
      fst J Z ≫ homOfVertex g := by
  rw [transformationMap, ← uncurry_natural_left, lift_const_one_homSpaceCylinder,
    uncurry_const_homOfVertex]

/-- A map of three variables with the prescribed ends is a family of transformations. -/
theorem exists_transformationMap_eq (c : J ⊗ (Δ[1] ⊗ Z) ⟶ E)
    (h₀ : J ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ c =
      fst J Z ≫ homOfVertex f)
    (h₁ : J ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Z) ≫ c =
      fst J Z ≫ homOfVertex g) :
    ∃ k : Z ⟶ homSpace ((ihom J).obj E) f g, transformationMap k = c := by
  obtain ⟨k, hk⟩ := exists_homSpaceCylinder_eq (X := (ihom J).obj E) (x := f) (y := g) (curry c)
    (uncurry_injective (by
      rw [uncurry_natural_left, uncurry_curry, h₀, uncurry_const_homOfVertex]))
    (uncurry_injective (by
      rw [uncurry_natural_left, uncurry_curry, h₁, uncurry_const_homOfVertex]))
  exact ⟨k, by rw [transformationMap, hk, uncurry_curry]⟩

/-- The vertices of a family of transformations are those of its ends. -/
theorem transformationMap_app_vertex (k : Z ⟶ homSpace ((ihom J).obj E) f g)
    (v : (J ⊗ (Δ[1] ⊗ Z) : SSet.{u}) _⦋0⦌) :
    (transformationMap k).app _ v = (homOfVertex f).app _ v.1 ∨
      (transformationMap k).app _ v = (homOfVertex g).app _ v.1 := by
  obtain ⟨j, t, z⟩ := v
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
  · exact .inl (congrArg (fun φ : J ⊗ Z ⟶ E => φ.app _ (j, z)) (transformationMap_zero k))
  · exact .inr (congrArg (fun φ : J ⊗ Z ⟶ E => φ.app _ (j, z)) (transformationMap_one k))

/-- The families of transformations of maps between small simplicial sets form a small type in
every dimension. -/
theorem small_homSpace_functors (hJ : ∀ d, Small.{w} (J.obj d)) (hE : ∀ d, Small.{w} (E.obj d))
    (d : SimplexCategoryᵒᵖ) : Small.{w} ((homSpace ((ihom J).obj E) f g).obj d) := by
  obtain ⟨⟨n⟩⟩ := d
  have : ∀ e, Small.{w} ((J ⊗ (Δ[1] ⊗ Δ[n]) : SSet.{u}).obj e) := fun e => by
    have := hJ e
    obtain ⟨⟨m⟩⟩ := e
    have : Small.{w} ((Δ[1] : SSet.{u}) _⦋m⦌) := Countable.toSmall _
    have : Small.{w} ((Δ[n] : SSet.{u}) _⦋m⦌) := Countable.toSmall _
    exact small_prod (α := J _⦋m⦌) (β := (Δ[1] : SSet.{u}) _⦋m⦌ × (Δ[n] : SSet.{u}) _⦋m⦌)
  have : ∀ m : ℕ, Small.{w} ((J ⊗ (Δ[1] ⊗ Δ[n]) : SSet.{u}) _⦋m⦌ → E _⦋m⦌) := fun m => by
    have := hE (op ⦋m⦌)
    infer_instance
  refine small_of_injective (β := ∀ m : ℕ, (J ⊗ (Δ[1] ⊗ Δ[n]) : SSet.{u}) _⦋m⦌ → E _⦋m⦌)
    (f := fun σ m x => (transformationMap (SSet.yonedaEquiv.symm σ)).app _ x) fun σ τ h => ?_
  refine SSet.yonedaEquiv.symm.injective (transformationMap_injective ?_)
  ext ⟨⟨m⟩⟩ x
  exact congrFun (congrFun h m) x

/-- Quasicategories of functors from a small simplicial set to a quasicategory with small fillers
are locally small. -/
theorem exists_small_homSpace_functors_of_hasSmallFillers [Quasicategory E]
    (hJ : ∀ d, Small.{w} (J.obj d)) (hE : HasSmallFillers.{w} E)
    (f g : ((ihom J).obj E) _⦋0⦌) :
    ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n)) (φ : Y ⟶ homSpace ((ihom J).obj E) f g),
      SSet.IsWeakEquivalence φ := by
  let J₀ : E.Subcomplex := Subcomplex.range (homOfVertex f) ⊔ Subcomplex.range (homOfVertex g)
  have hJ₀ : ∀ d, Small.{w} (J₀.obj d) := fun d => by
    have := hJ d
    exact small_union.{w} (Set.range ((homOfVertex f).app d)) (Set.range ((homOfVertex g).app d))
  obtain ⟨M, hJM, hM, -, hmodel⟩ := hE.exists_smallModel J₀ hJ₀
  let P : E.Subcomplex := InfinityCat.fullSubcomplex E (M.obj (op ⦋0⦌))
  have hMP : M ≤ P := fun d x hx v => M.map v.op hx
  let i : (M : SSet.{u}) ⟶ P := Subcomplex.homOfLE hMP
  let A : (P : SSet.{u}).Subcomplex := M.preimage P.ι
  have hA : ∀ b : (P : SSet.{u}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => by
    have h := b.2 (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at h
  obtain ⟨r₀, hr₀, hrel⟩ := hmodel P A hA P.ι (by rintro d _ ⟨a, rfl⟩; exact a.2)
  let r : (P : SSet.{u}) ⟶ M := Subcomplex.lift r₀ hr₀
  obtain ⟨K, K₀, K₁, KA⟩ := hrel.symm hA
  have hir : i ≫ r = 𝟙 _ := by
    rw [← cancel_mono M.ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    ext d x
    exact congrArg (fun φ : (A : SSet.{u}) ⟶ E => φ.app d ⟨⟨x.1, hMP d x.2⟩, x.2⟩) hrel.comp_eq
  have hiK : i ▷ Δ[1] ≫ K = fst _ _ ≫ M.ι := by
    have h : i ▷ Δ[1] ≫ K = fst _ _ ≫ i ≫ r₀ := by
      ext d ⟨x, t⟩
      exact congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ E =>
        φ.app d (⟨⟨x.1, hMP d x.2⟩, x.2⟩, t)) KA
    rw [h, ← Subcomplex.lift_ι r₀ hr₀, reassoc_of% hir]
  let f₁ := diagramVertex (Subcomplex.lift (homOfVertex f) ((le_sup_left : _ ≤ J₀).trans hJM))
  let g₁ := diagramVertex (Subcomplex.lift (homOfVertex g) ((le_sup_right : _ ≤ J₀).trans hJM))
  have hf : homOfVertex f₁ ≫ M.ι = homOfVertex f := by
    rw [homOfVertex_diagramVertex_eq, Subcomplex.lift_ι]
  have hg : homOfVertex g₁ ≫ M.ι = homOfVertex g := by
    rw [homOfVertex_diagramVertex_eq, Subcomplex.lift_ι]
  let Y : SSet.{u} := homSpace ((ihom J).obj (M : SSet.{u})) f₁ g₁
  let H : SSet.{u} := homSpace ((ihom J).obj E) f g
  obtain ⟨φ, hφ⟩ := exists_transformationMap_eq (f := f) (g := g)
    (transformationMap (𝟙 Y) ≫ M.ι)
    (by rw [← Category.assoc, transformationMap_zero, Category.assoc, hf])
    (by rw [← Category.assoc, transformationMap_one, Category.assoc, hg])
  let c : J ⊗ (Δ[1] ⊗ H) ⟶ (P : SSet.{u}) := Subcomplex.lift (transformationMap (𝟙 H)) (by
    rintro d _ ⟨x, rfl⟩ v
    rw [← NatTrans.naturality_apply (transformationMap (𝟙 H))]
    rcases transformationMap_app_vertex (𝟙 H) ((J ⊗ (Δ[1] ⊗ H) : SSet.{u}).map v.op x) with
      h | h <;> rw [h] <;> refine hJM _ ?_
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩)
  have hc : c ≫ P.ι = transformationMap (𝟙 H) := Subcomplex.lift_ι _ _
  have hc₀ : J ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 H) ≫ c =
      fst J H ≫ homOfVertex f₁ ≫ i := by
    rw [← cancel_mono P.ι, Category.assoc, hc, transformationMap_zero]
    simp only [i, Category.assoc, Subcomplex.homOfLE_ι, hf]
  have hc₁ : J ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 H) ≫ c =
      fst J H ≫ homOfVertex g₁ ≫ i := by
    rw [← cancel_mono P.ι, Category.assoc, hc, transformationMap_one]
    simp only [i, Category.assoc, Subcomplex.homOfLE_ι, hg]
  obtain ⟨s, hs⟩ := exists_transformationMap_eq (f := f₁) (g := g₁) (c ≫ r)
    (by rw [reassoc_of% hc₀, hir, Category.comp_id])
    (by rw [reassoc_of% hc₁, hir, Category.comp_id])
  have hφs : φ ≫ s = 𝟙 Y := by
    have hφc : J ◁ Δ[1] ◁ φ ≫ c = transformationMap (𝟙 Y) ≫ i := by
      rw [← cancel_mono P.ι, Category.assoc, hc, ← transformationMap_comp, Category.comp_id,
        hφ, Category.assoc, Subcomplex.homOfLE_ι]
    refine transformationMap_injective ?_
    rw [transformationMap_comp, hs, reassoc_of% hφc, hir, Category.comp_id]
  let σ : J ⊗ (Δ[1] ⊗ (H ⊗ Δ[1])) ⟶ (J ⊗ (Δ[1] ⊗ H)) ⊗ Δ[1] :=
    lift (J ◁ Δ[1] ◁ fst H Δ[1]) (snd _ _ ≫ snd _ _ ≫ snd _ _)
  let p : J ⊗ (H ⊗ Δ[1]) ⟶ (J ⊗ H) ⊗ Δ[1] := lift (J ◁ fst H Δ[1]) (snd _ _ ≫ snd _ _)
  have hσ : ∀ t : (Δ[1] : SSet.{u}) _⦋0⦌,
      J ◁ lift (SSet.const t) (𝟙 (H ⊗ Δ[1])) ≫ σ =
        p ≫ (J ◁ lift (SSet.const t) (𝟙 H)) ▷ Δ[1] := fun t => rfl
  obtain ⟨h, hh⟩ := exists_transformationMap_eq (f := f) (g := g) (σ ≫ c ▷ Δ[1] ≫ K)
    (by
      rw [← Category.assoc, hσ, Category.assoc, ← comp_whiskerRight_assoc, hc₀]
      simp only [comp_whiskerRight, Category.assoc, hiK, whiskerRight_fst_assoc, hf]
      rfl)
    (by
      rw [← Category.assoc, hσ, Category.assoc, ← comp_whiskerRight_assoc, hc₁]
      simp only [comp_whiskerRight, Category.assoc, hiK, whiskerRight_fst_assoc, hg]
      rfl)
  have h₀ : ι₀ ≫ h = s ≫ φ := by
    refine transformationMap_injective ?_
    rw [transformationMap_comp, hh, transformationMap_comp, hφ, ← Category.assoc (J ◁ Δ[1] ◁ s),
      ← transformationMap_comp, Category.comp_id, hs, Category.assoc, Subcomplex.lift_ι,
      ← Category.assoc (J ◁ Δ[1] ◁ ι₀), show J ◁ Δ[1] ◁ ι₀ ≫ σ = ι₀ from rfl, ι₀_comp_assoc, K₀]
  have h₁ : ι₁ ≫ h = 𝟙 H := by
    refine transformationMap_injective ?_
    rw [transformationMap_comp, hh, ← Category.assoc (J ◁ Δ[1] ◁ ι₁),
      show J ◁ Δ[1] ◁ ι₁ ≫ σ = ι₁ from rfl, ι₁_comp_assoc, K₁,
      hc]
  refine ⟨Y, small_homSpace_functors hJ hM, φ,
    isWeakEquivalence_of_simplicialHomotopyEquiv φ s
      { h := fst Y Δ[1], h₀ := (ι₀_fst _).trans hφs.symm, h₁ := ι₁_fst _,
        rel := by ext _ ⟨⟨_, hx⟩, _⟩; exact hx.elim }
      { h := h, h₀ := h₀, h₁ := h₁, rel := by ext _ ⟨⟨_, hx⟩, _⟩; exact hx.elim }⟩

/-- **Quasicategories of functors from a small simplicial set to a locally small quasicategory
are locally small.** -/
theorem exists_small_homSpace_functors [Quasicategory E] (hJ : ∀ d, Small.{w} (J.obj d))
    (hE : ∀ a b : E _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (φ : Y ⟶ homSpace E a b), SSet.IsWeakEquivalence φ)
    (f g : ((ihom J).obj E) _⦋0⦌) :
    ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n)) (φ : Y ⟶ homSpace ((ihom J).obj E) f g),
      SSet.IsWeakEquivalence φ :=
  exists_small_homSpace_functors_of_hasSmallFillers hJ (hasSmallFillers_of_locallySmall hE) f g

end InfinityCat
