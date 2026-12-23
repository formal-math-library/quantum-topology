/-
Left Kan extensions invert the morphisms through which all maps from the subcategory factor.
-/
import Canon.Lemmas.InfinityCat.CoherentApexNerve
import Canon.Lemmas.InfinityCat.LeftKanExtensionAlong
import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.InfinityCat.OperadicNerveFibreOver
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.OverSliceLifting

/-!
# Left Kan extensions and morphisms through which the maps from the subcategory factor

Let `D` be a simplicial subset of an operadic nerve and let `g : X ⟶ Y` be a morphism of
one-member families that discards nothing, such that composition with `g` is bijective from the
spaces of morphisms `Z ⟶ X` to the spaces `Z ⟶ Y`, simplex by simplex, for the one-member
families `Z` of `D`.  Then composition with `g` is an isomorphism from the part of `D` over `X`
to that over `Y`, and a map to a symmetric monoidal ∞-category that is a left Kan extension of
its restriction to `D` at `X` and at `Y` takes `g` to an equivalence.

* `InfinityCat.OperadicNerve.isInvertibleEdge_map_edge_of_bijective`: this statement.
-/

universe u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
open Opposite CoherentNerve

namespace InfinityCat

namespace altSliceOver

variable {W K : SSet.{u}} {x : W _⦋0⦌}

/-- The map to the fat slice over a vertex given by a cocone with this vertex. -/
noncomputable def liftCocone (c : K ⊗ Δ[1] ⟶ W) (hc : ι₁ ≫ c = SSet.const x) :
    K ⟶ altSliceOver (yonedaEquiv.symm x) :=
  altSliceOver.lift ((fst K Δ[0] ▷ Δ[1]) ≫ c) (ι₀ ≫ c) (by rw [ι₀_comp_assoc])
    (by
      rw [ι₁_comp_assoc, hc, comp_const,
        (Equiv.eq_symm_apply _).2 (yonedaEquiv_const x) |>.symm, comp_const])

theorem liftCocone_cocone (c : K ⊗ Δ[1] ⟶ W) (hc : ι₁ ≫ c = SSet.const x) :
    (liftCocone c hc ▷ Δ[1]) ≫ cocone x = c := by
  have h : (CartesianMonoidalCategory.lift (𝟙 K)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1]) ≫ (fst K Δ[0] ▷ Δ[1]) = 𝟙 _ := by
    rw [← MonoidalCategory.comp_whiskerRight, lift_fst, MonoidalCategory.id_whiskerRight]
  rw [← Category.id_comp ((liftCocone c hc ▷ Δ[1]) ≫ cocone x), ← h, Category.assoc,
    whiskerRight_comp_cocone, liftCocone, altSliceOver.lift_eval, ← Category.assoc, h,
    Category.id_comp]

theorem liftCocone_forget (c : K ⊗ Δ[1] ⟶ W) (hc : ι₁ ≫ c = SSet.const x) :
    liftCocone c hc ≫ forget _ = ι₀ ≫ c :=
  altSliceOver.lift_forget _ _ _ _

end altSliceOver

/-- The infimum on the square `Δ[1] ⊗ Δ[1]`. -/
noncomputable def infSquare : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] where
  app m := ↾fun (x : (Δ[1] : SSet.{u}).obj m × (Δ[1] : SSet.{u}).obj m) =>
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i => (stdSimplex.objEquiv x.1).toOrderHom i ⊓ (stdSimplex.objEquiv x.2).toOrderHom i,
        fun _ _ h => inf_le_inf ((stdSimplex.objEquiv x.1).toOrderHom.monotone h)
          ((stdSimplex.objEquiv x.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := rfl

/-- The infimum with the vertex `1` in the first coordinate is the second coordinate. -/
theorem lift_one_const_infSquare {Y : SSet.{u}} (f : Y ⟶ Δ[1]) :
    CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) f ≫ infSquare =
      f := by
  ext m y
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro i
  change (1 : Fin 2) ⊓ (f.app (op ⦋d⦌) y) i = (f.app (op ⦋d⦌) y) i
  generalize (f.app _ y) i = a
  revert a
  decide

/-- The infimum with the vertex `0` in the first coordinate is the vertex `0`. -/
theorem lift_zero_const_infSquare {Y : SSet.{u}} (f : Y ⟶ Δ[1]) :
    CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) f ≫ infSquare =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  ext m y
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro i
  change 0 ⊓ (f.app _ y) i = 0
  generalize (f.app _ y) i = a
  revert a
  decide

/-- The infimum with the vertex `1` in the second coordinate is the first coordinate. -/
theorem lift_const_one_infSquare {Y : SSet.{u}} (f : Y ⟶ Δ[1]) :
    CartesianMonoidalCategory.lift f (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ infSquare =
      f := by
  ext m y
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro i
  change (f.app (op ⦋d⦌) y) i ⊓ (1 : Fin 2) = (f.app (op ⦋d⦌) y) i
  generalize (f.app _ y) i = a
  revert a
  decide

/-- Restriction of a colimit cocone along an isomorphism of diagrams is a colimit cocone. -/
theorem IsColimitCocone.iso_comp {K K' C : SSet.{u}} (e : K' ≅ K) {h : K ⊗ Δ[1] ⟶ C}
    {x : C _⦋0⦌} (hh : IsColimitCocone h x) : IsColimitCocone ((e.hom ▷ Δ[1]) ≫ h) x := by
  obtain ⟨hx, hi⟩ := hh
  have hp : e.hom ≫ ι₀ ≫ h = ι₀ ≫ (e.hom ▷ Δ[1]) ≫ h := (ι₀_comp_assoc e.hom h).symm
  have hx' : ι₁ ≫ (e.hom ▷ Δ[1]) ≫ h = SSet.const x := by rw [ι₁_comp_assoc, hx, comp_const]
  have hp' : e.inv ≫ ι₀ ≫ (e.hom ▷ Δ[1]) ≫ h = ι₀ ≫ h := by
    rw [← hp, e.inv_hom_id_assoc]
  have : IsIso (altSlice.precompOf e.hom hp) := by
    refine ⟨altSlice.precompOf e.inv hp', ?_, ?_⟩
    · ext n s
      refine Subtype.ext (Prod.ext ?_ rfl)
      change ((e.inv ▷ _) ▷ Δ[1]) ≫ ((e.hom ▷ _) ▷ Δ[1]) ≫ s.1.1 = s.1.1
      simp only [← comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight, e.inv_hom_id,
        MonoidalCategory.id_whiskerRight, Category.id_comp]
    · ext n s
      refine Subtype.ext (Prod.ext ?_ rfl)
      change ((e.hom ▷ _) ▷ Δ[1]) ≫ ((e.inv ▷ _) ▷ Δ[1]) ≫ s.1.1 = s.1.1
      simp only [← comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight, e.hom_inv_id,
        MonoidalCategory.id_whiskerRight, Category.id_comp]
  refine ⟨hx', ?_⟩
  have key : (altSlice.precompOf e.hom hp).app _ (altSlice.coconeVertex h x hx) =
      altSlice.coconeVertex ((e.hom ▷ Δ[1]) ≫ h) x hx' := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    change ((e.hom ▷ Δ[0]) ▷ Δ[1]) ≫ (fst K Δ[0] ▷ Δ[1]) ≫ h =
      (fst K' Δ[0] ▷ Δ[1]) ≫ (e.hom ▷ Δ[1]) ≫ h
    simp only [← comp_whiskerRight_assoc, whiskerRight_fst]
  rw [← key]
  exact (isStronglyInitial_app_iff_of_isIso _ _).2 hi

/-- Two colimit cocones under the same diagram that bound a cylinder have an invertible edge
between their vertices. -/
theorem IsColimitCocone.isInvertibleEdge_of_cylinder {K C : SSet.{u}} {h h' : K ⊗ Δ[1] ⟶ C}
    {x x' : C _⦋0⦌} (hh : IsColimitCocone h x) (hh' : IsColimitCocone h' x')
    (G : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (e : Edge x x')
    (hG₀ : ι₀ ≫ G = fst K Δ[1] ≫ ι₀ ≫ h) (hG₁ : ι₁ ≫ G = snd K Δ[1] ≫ yonedaEquiv.symm e.edge)
    (hl : (CartesianMonoidalCategory.lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ▷
      Δ[1]) ≫ G = h)
    (hr : (CartesianMonoidalCategory.lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ▷
      Δ[1]) ≫ G = h') : IsInvertibleEdge e := by
  obtain ⟨hx, -⟩ := id hh
  obtain ⟨hx', -⟩ := id hh'
  have hp : ι₀ ≫ h' = ι₀ ≫ h := by
    rw [← hr, ι₀_comp_assoc, hG₀, lift_fst_assoc, Category.id_comp]
  let s : (altSlice (ι₀ ≫ h)) _⦋1⦌ := ⟨⟨G, yonedaEquiv.symm e.edge⟩, hG₀, hG₁⟩
  have hend : ∀ (i : Fin 2) (θ : Δ[0] ⟶ (Δ[1] : SSet.{u})) (k : K ⊗ Δ[1] ⟶ C),
      θ = SSet.const (stdSimplex.obj₀Equiv.symm i) →
      (CartesianMonoidalCategory.lift (𝟙 K)
          (SSet.const (stdSimplex.obj₀Equiv.symm i)) ▷ Δ[1]) ≫ G = k →
      ((K ◁ θ) ▷ Δ[1]) ≫ G = (fst K Δ[0] ▷ Δ[1]) ≫ k := by
    intro i θ k hθ hk
    rw [← hk, ← comp_whiskerRight_assoc]
    congr 2
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp
    · simp [hθ]
  let a := altSlice.coconeVertexOf h x rfl hx
  let b := altSlice.coconeVertexOf h' x' hp hx'
  have hs₁ : (altSlice (ι₀ ≫ h)).δ 1 s = a := by
    refine Subtype.ext (Prod.ext (hend 0 _ _ stdSimplex.δ_one_eq_const hl) ?_)
    change stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm e.edge = SSet.const x
    rw [stdSimplex.δ_one_eq_const, const_comp]
    congr 1
    rw [← stdSimplex_δ_one_id, δ_naturality_apply]
    exact (congrArg (C.δ 1) (yonedaEquiv.apply_symm_apply e.edge)).trans e.src_eq
  have hs₀ : (altSlice (ι₀ ≫ h)).δ 0 s = b := by
    refine Subtype.ext (Prod.ext (hend 1 _ _ stdSimplex.δ_zero_eq_const hr) ?_)
    change stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm e.edge = SSet.const x'
    rw [stdSimplex.δ_zero_eq_const, const_comp]
    congr 1
    rw [← stdSimplex_δ_zero_id, δ_naturality_apply]
    exact (congrArg (C.δ 0) (yonedaEquiv.apply_symm_apply e.edge)).trans e.tgt_eq
  have ha := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x rfl hx).1 hh
  have hb := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h' x' hp hx').1 hh'
  refine isInvertibleEdge_of_edge_eq ?_
    ((ha.isInvertibleEdge hb (Edge.mk s hs₁ hs₀)).map (altSlice.forget (ι₀ ≫ h)))
  exact yonedaEquiv.apply_symm_apply e.edge

namespace OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {X Y : Fam U hC}

/-- A transfer keeps the morphisms that discard nothing. -/
def KeepsIndex (T : ApexTransfer X Y) : Prop :=
  ∀ {x : Fam U hC} (hx : T.P x) {d : SimplexCategoryᵒᵖ} (w : (sHom x X).obj d),
    (∀ t i, Fam.Hom.index (Fam.simplexMap w t) i ≠ none) →
      ∀ t i, Fam.Hom.index (Fam.simplexMap (T.map hx w) t) i ≠ none

theorem keepsIndex_postcomp {g : X ⟶ Y} (hg : ∀ i, Fam.Hom.index g i ≠ none) :
    KeepsIndex (ApexTransfer.postcomp g) := by
  intro x hx d w hw t i
  change Fam.Hom.index (Fam.simplexMap (sComp w (constSimplex g d)) t) i ≠ none
  rw [Fam.simplexMap_sComp, Fam.simplexMap_constSimplex, Fam.Hom.index_comp]
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hw t i)
  rw [hj]
  exact hg j

theorem keepsIndex_liftPostcomp {g : X ⟶ Y} {P : Fam U hC → Prop}
    (h : ∀ Z, P Z → ∀ d : SimplexCategoryᵒᵖ,
      Function.Bijective fun w : (sHom Z X).obj d => sComp w (constSimplex g d)) :
    KeepsIndex (ApexTransfer.liftPostcomp g P h) := by
  intro x hx d w hw t i hn
  have e : sComp ((ApexTransfer.liftPostcomp g P h).map hx w) (constSimplex g d) = w :=
    Function.surjInv_eq (h x hx d).2 w
  have h1 := hw t i
  rw [← e, Fam.simplexMap_sComp, Fam.simplexMap_constSimplex, Fam.Hom.index_comp, hn] at h1
  exact h1 rfl

theorem index_apexApp_ne_none (T : ApexTransfer X Y) (hT : KeepsIndex T) :
    ∀ {ε ε' : Fin 2} (hle : ε ≤ ε') {x y : Fam U hC} (hx : ε = 0 → T.P x)
      (hy : ε' = 1 → y = X) {d : SimplexCategoryᵒᵖ} (w : (sHom x y).obj d),
      (∀ t i, Fam.Hom.index (Fam.simplexMap w t) i ≠ none) →
        ∀ t i, Fam.Hom.index (Fam.simplexMap (T.apexApp ε ε' hle hx hy w) t) i ≠ none := by
  intro ε ε' hle x y hx hy d w h
  fin_cases ε <;> fin_cases ε'
  · exact h
  · obtain rfl := hy rfl
    exact hT (hx rfl) w h
  · exact absurd hle (by decide)
  · intro t i
    change Fam.Hom.index (Fam.simplexMap (sId Y d) t) i ≠ none
    rw [← constSimplex_id, Fam.simplexMap_constSimplex]
    exact Option.some_ne_none i

/-- The replacement of the apex keeps the simplices over `⟨1⟩`. -/
theorem isOver_functor {J : Type u} [LinearOrder J]
    {σ : EnrichedFunctor SSet.{u} (SimplicialThickening J) (Fam U hC)} {t : J →o Fin 2}
    {T : ApexTransfer X Y} (hT : KeepsIndex T) (hY : Y.1 = 1) (hσ : T.IsApexed σ t)
    (hov : IsOver 1 σ) : IsOver 1 (T.functor hσ) := by
  have hc : ∀ (ε : Fin 2) (x : Fam U hC), x.1 = 1 → (ApexTransfer.apexObj Y ε x).1 = 1 := by
    intro ε x h
    fin_cases ε
    exacts [h, hY]
  refine ⟨fun a => hc _ _ (hov.card a), fun a b d v s i => ?_⟩
  have h : Fam.Hom.index (Fam.simplexMap (((T.functor hσ).map ⟨a⟩ ⟨b⟩).app d v) s) i ≠ none :=
    index_apexApp_ne_none T hT _ _ _ _ (fun t i => by rw [hov.index a b d v t i]; simp) s i
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 h
  have : Subsingleton (Fin ((T.functor hσ).obj ⟨b⟩).1) := by
    rw [show ((T.functor hσ).obj ⟨b⟩).1 = 1 from hc _ _ (hov.card b)]
    infer_instance
  exact hj.trans (congrArg some (Subsingleton.elim _ _))

/-- The vertex of the underlying ∞-category that a family over `⟨1⟩` is. -/
noncomputable abbrev underlyingVertex {X : Fam U hC}
    (hX : vertex X ∈ (underlying (proj U hC)).obj (op ⦋0⦌)) :
    (underlying (proj U hC) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨vertex X, hX⟩

variable {hX : vertex X ∈ (underlying (proj U hC)).obj (op ⦋0⦌)}

variable {K L : SSet.{u + 1}}

/-- A cocone in the underlying ∞-category with vertex `X` and its vertices with the property of
a transfer is constant at one along every map to `Δ[1]` that is below the cylinder coordinate. -/
theorem isConstantAtOne_of_le {T : ApexTransfer X Y} {c : L ⊗ Δ[1] ⟶ (underlying (proj U hC) : SSet.{u + 1})}
    (hc : ι₁ ≫ c = SSet.const (underlyingVertex hX)) (τ : L ⊗ Δ[1] ⟶ Δ[1])
    (hle : ∀ (d : SimplexCategoryᵒᵖ) (x : (L ⊗ Δ[1]).obj d) a,
      thr.{u, u + 1} τ x a ≤ thr.{u, u + 1} (snd L Δ[1]) x a)
    (hP : ∀ v : (L ⊗ Δ[1]) _⦋0⦌, τ.app _ v = stdSimplex.obj₀Equiv.symm 0 →
      T.P (family (c.app _ v).1)) :
    T.IsConstantAtOne (c ≫ (underlying (proj U hC)).ι) τ := by
  refine ⟨fun v hv => hP v hv, ?_⟩
  rintro ⟨⟨n⟩⟩ ⟨z, e⟩ hx
  have he : e = (SSet.const (stdSimplex.obj₀Equiv.symm 1) : L ⟶ Δ[1]).app _ z := by
    apply SSet.stdSimplex.ext
    intro i
    have h1 := (hx ⟨i⟩).symm.le.trans (hle _ (z, e) ⟨i⟩)
    exact le_antisymm (Fin.le_last _) h1
  subst he
  have h2 := congrArg (fun φ : L ⟶ (underlying (proj U hC) : SSet.{u + 1}) => (φ.app _ z).1) hc
  exact h2

/-- A cocone with a new vertex. -/
noncomputable def pushCocone (T : ApexTransfer X Y) (hT : KeepsIndex T) (hY : Y.1 = 1)
    (c : L ⟶ (underlying (proj U hC) : SSet.{u + 1})) (τ : L ⟶ Δ[1])
    (H : T.IsConstantAtOne (c ≫ (underlying (proj U hC)).ι) τ) : L ⟶ (underlying (proj U hC) : SSet.{u + 1}) :=
  Subcomplex.lift (T.nerveMap (c ≫ (underlying (proj U hC)).ι) τ H) <| by
    rintro d _ ⟨x, rfl⟩
    exact mem_ofSimplex_of_isOver
      (isOver_functor hT hY (H.isApexed x) (isOver_of_mem_ofSimplex (c.app d x).2))

theorem pushCocone_ι (T : ApexTransfer X Y) (hT : KeepsIndex T) (hY : Y.1 = 1)
    (c : L ⟶ (underlying (proj U hC) : SSet.{u + 1})) (τ : L ⟶ Δ[1])
    (H : T.IsConstantAtOne (c ≫ (underlying (proj U hC)).ι) τ) :
    pushCocone T hT hY c τ H ≫ (underlying (proj U hC)).ι =
      T.nerveMap (c ≫ (underlying (proj U hC)).ι) τ H :=
  Subcomplex.lift_ι _ _

theorem nerveMap_congr {T : ApexTransfer X Y} {h h' : L ⟶ OperadicNerve U hC}
    {τ τ' : L ⟶ Δ[1]} (e : h = h') (e' : τ = τ') (H : T.IsConstantAtOne h τ)
    (H' : T.IsConstantAtOne h' τ') : T.nerveMap h τ H = T.nerveMap h' τ' H' := by
  subst e e'
  rfl

theorem thr_const (i : Fin 2) {d : SimplexCategoryᵒᵖ} (x : L.obj d)
    (a : ULift.{u} (Fin (d.unop.len + 1))) :
    thr.{u, u + 1} (SSet.const (stdSimplex.obj₀Equiv.symm i) : L ⟶ Δ[1]) x a = i :=
  rfl

theorem comp_nerveMap_zero {T : ApexTransfer X Y} {h : L ⟶ OperadicNerve U hC}
    {τ : L ⟶ Δ[1]} (H : T.IsConstantAtOne h τ) (f : K ⟶ L)
    (hf : f ≫ τ = SSet.const (stdSimplex.obj₀Equiv.symm 0)) :
    f ≫ T.nerveMap h τ H = f ≫ h := by
  ext d x
  refine ApexTransfer.nerveMap_app_of_zero H (f.app d x) fun a => ?_
  exact (congrArg (fun φ : K ⟶ Δ[1] => thr.{u, u + 1} φ x a) hf).trans (thr_const 0 x a)

theorem comp_nerveMap_one {T : ApexTransfer X Y} {h : L ⟶ OperadicNerve U hC}
    {τ : L ⟶ Δ[1]} (H : T.IsConstantAtOne h τ) (f : K ⟶ L)
    (hf : f ≫ τ = SSet.const (stdSimplex.obj₀Equiv.symm 1)) :
    f ≫ T.nerveMap h τ H = SSet.const (vertex Y) := by
  ext d x
  refine ApexTransfer.nerveMap_app_of_one H (f.app d x) fun a => ?_
  exact (congrArg (fun φ : K ⟶ Δ[1] => thr.{u, u + 1} φ x a) hf).trans (thr_const 1 x a)

theorem sigma_apexApp_of_sigma (g : X ⟶ Y) {ε ε' : Fin 2} (hε : ε = 0) (hε' : ε' = 1)
    (hle : ε ≤ ε') {x y : Fam U hC} (hx : ε = 0 → (ApexTransfer.postcomp g).P x)
    (hy : ε' = 1 → y = X) {d : SimplexCategoryᵒᵖ} (w : (sHom x y).obj d)
    (e : (⟨x, y, w⟩ : Σ A B : Fam U hC, (sHom A B).obj d) = ⟨X, X, sId X d⟩) :
    (⟨_, _, (ApexTransfer.postcomp g).apexApp ε ε' hle hx hy w⟩ :
      Σ A B : Fam U hC, (sHom A B).obj d) = ⟨X, Y, constSimplex g d⟩ := by
  subst hε hε'
  obtain ⟨rfl, e'⟩ := Sigma.mk.inj e
  obtain ⟨rfl, e''⟩ := Sigma.mk.inj (eq_of_heq e')
  obtain rfl := eq_of_heq e''
  exact congrArg (fun z => (⟨_, Y, z⟩ : Σ A B : Fam U hC, (sHom A B).obj d))
    (sId_comp (constSimplex g d))

/-- The edge that composition with `g` gives from the constant cocone at `X` is the edge
of `g`. -/
theorem yonedaEquiv_nerveMap_const (g : X ⟶ Y)
    (H : (ApexTransfer.postcomp g).IsConstantAtOne
      (SSet.const (vertex X) : Δ[1] ⟶ OperadicNerve U hC) (𝟙 _)) :
    SSet.yonedaEquiv ((ApexTransfer.postcomp g).nerveMap
      (SSet.const (vertex X) : Δ[1] ⟶ OperadicNerve U hC) (𝟙 _) H) = edge g := by
  let x : (Δ[1] : SSet.{u + 1}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))
  change (ApexTransfer.postcomp g).functor (H.isApexed x) =
    ofOrderFunctor (CoherentNerve.down _ ⋙ ComposableArrows.mk₁ g)
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d' w => ?_
  have hij : i ≤ j := SimplicialThickening.Path.le ((w : ComposableArrows _ _).obj 0)
  refine (ApexTransfer.functor_sigma (H.isApexed x) i j
    ((thr.{u, u + 1} (𝟙 (Δ[1] : SSet.{u + 1})) x).monotone hij) w).trans ?_
  have hw : (⟨(show EnrichedFunctor SSet.{u} _ (Fam U hC) from
        (SSet.const (vertex X) : Δ[1] ⟶ OperadicNerve U hC).app _ x).obj ⟨i⟩, _,
      ((show EnrichedFunctor SSet.{u} _ (Fam U hC) from
        (SSet.const (vertex X) : Δ[1] ⟶ OperadicNerve U hC).app _ x).map ⟨i⟩ ⟨j⟩).app d' w⟩ :
      Σ A B : Fam U hC, (sHom A B).obj d') = ⟨X, X, sId X d'⟩ :=
    vertexOf_sigma X _ _
      (Chains.push (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap w)
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  fin_cases i <;> fin_cases j
  · refine (ApexTransfer.sigma_apexApp_zero rfl rfl _ _ _ _).trans (hw.trans ?_)
    exact congrArg (fun z => (⟨X, X, z⟩ : Σ A B : Fam U hC, (sHom A B).obj d'))
      (constSimplex_id X d').symm
  · exact sigma_apexApp_of_sigma g rfl rfl _ _ _ _ hw
  · exact absurd hij (by simp [ULift.up_le])
  · refine (ApexTransfer.sigma_apexApp_one rfl _ _ _ _).trans ?_
    exact congrArg (fun z => (⟨Y, Y, z⟩ : Σ A B : Fam U hC, (sHom A B).obj d'))
      (constSimplex_id Y d').symm

section SlicePostcomp

variable {hY : vertex Y ∈ (underlying (proj U hC)).obj (op ⦋0⦌)}

theorem card_eq_one_of_mem {Z : Fam U hC}
    (hZ : vertex Z ∈ (underlying (proj U hC)).obj (op ⦋0⦌)) : Z.1 = 1 :=
  NFin.pt_injective ((proj_app_vertex Z).symm.trans ((vertex_mem_fibre_iff _ _ _).1 hZ))

/-- The vertices at the bottom of the cocone of the part of `D` over an object are in `D`. -/
theorem family_subcomplexOverCocone_mem (D : (OperadicNerve U hC).Subcomplex)
    (m : (underlying (proj U hC) : SSet.{u + 1}) _⦋0⦌) (v : ((subcomplexOver (proj U hC) D m : SSet.{u + 1}) ⊗ Δ[1]) _⦋0⦌)
    (hv : v.2 = stdSimplex.obj₀Equiv.symm 0) :
    vertex (family ((subcomplexOverCocone (proj U hC) D m).app _ v).1) ∈ D.obj (op ⦋0⦌) ∧
      (family ((subcomplexOverCocone (proj U hC) D m).app _ v).1).1 = 1 := by
  obtain ⟨k, e⟩ := v
  dsimp only at hv
  subst hv
  have h1 := congrArg (fun φ => φ.app _ k) (ι₀_subcomplexOverCocone (proj U hC) D m)
  have h2 : (subcomplexOverCocone (proj U hC) D m).app _ (k, stdSimplex.obj₀Equiv.symm 0) =
      (altSliceOver.forget (yonedaEquiv.symm m)).app _ k.1 := h1
  refine ⟨?_, card_eq_one_of_mem ?_⟩
  · rw [vertex_family, h2]
    exact k.2
  · rw [vertex_family]
    exact (((subcomplexOverCocone (proj U hC) D m).app _ (k, stdSimplex.obj₀Equiv.symm 0))).2

variable (D : (OperadicNerve U hC).Subcomplex)

/-- The map of parts over objects given by a transfer. -/
noncomputable def subcomplexOverMap (T : ApexTransfer X Y) (hT : KeepsIndex T)
    (hP : ∀ Z, vertex Z ∈ D.obj (op ⦋0⦌) → Z.1 = 1 → T.P Z)
    (hX : vertex X ∈ (underlying (proj U hC)).obj (op ⦋0⦌))
    (hY : vertex Y ∈ (underlying (proj U hC)).obj (op ⦋0⦌)) :
    (subcomplexOver (proj U hC) D (underlyingVertex hX) : SSet.{u + 1}) ⟶
      (subcomplexOver (proj U hC) D (underlyingVertex hY) : SSet.{u + 1}) :=
  let H := isConstantAtOne_of_le (T := T)
    (ι₁_subcomplexOverCocone (proj U hC) D (underlyingVertex hX)) (snd _ _) (fun _ _ _ => le_rfl)
    fun v hv => (family_subcomplexOverCocone_mem D _ v hv).elim (hP _)
  let c := pushCocone T hT (card_eq_one_of_mem hY)
    (subcomplexOverCocone (proj U hC) D (underlyingVertex hX)) (snd _ _) H
  have hc : ι₁ ≫ c = SSet.const (underlyingVertex hY) := by
    rw [← cancel_mono (underlying (proj U hC)).ι, Category.assoc, pushCocone_ι, const_comp]
    exact comp_nerveMap_one H _ (CartesianMonoidalCategory.lift_snd _ _)
  have hc₀ : ι₀ ≫ c = ι₀ ≫ subcomplexOverCocone (proj U hC) D (underlyingVertex hX) := by
    rw [← cancel_mono (underlying (proj U hC)).ι, Category.assoc, pushCocone_ι, Category.assoc]
    exact comp_nerveMap_zero H _ (CartesianMonoidalCategory.lift_snd _ _)
  Subcomplex.lift (altSliceOver.liftCocone c hc) <| by
    rintro d _ ⟨k, rfl⟩
    have h : altSliceOver.liftCocone c hc ≫ altSliceOver.forget _ =
        (subcomplexOver (proj U hC) D (underlyingVertex hX)).ι ≫ altSliceOver.forget _ := by
      exact (altSliceOver.liftCocone_forget c hc).trans (hc₀.trans (ι₀_subcomplexOverCocone _ _ _))
    have h' : (altSliceOver.forget _).app d ((altSliceOver.liftCocone c hc).app d k) =
        (altSliceOver.forget _).app d k.1 := congrArg (fun φ => φ.app d k) h
    change ((altSliceOver.forget _).app d ((altSliceOver.liftCocone c hc).app d k)).1 ∈ D.obj d
    rw [h']
    exact k.2

theorem subcomplexOverMap_cocone (T : ApexTransfer X Y) (hT : KeepsIndex T)
    (hP : ∀ Z, vertex Z ∈ D.obj (op ⦋0⦌) → Z.1 = 1 → T.P Z) :
    ∃ H, (subcomplexOverMap D T hT hP hX hY ▷ Δ[1]) ≫
        subcomplexOverCocone (proj U hC) D (underlyingVertex hY) ≫ (underlying (proj U hC)).ι =
      T.nerveMap (subcomplexOverCocone (proj U hC) D (underlyingVertex hX) ≫
        (underlying (proj U hC)).ι) (snd _ _) H := by
  refine ⟨isConstantAtOne_of_le (T := T) (ι₁_subcomplexOverCocone (proj U hC) D _) (snd _ _)
    (fun _ _ _ => le_rfl) fun v hv => (family_subcomplexOverCocone_mem D _ v hv).elim (hP _), ?_⟩
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_) (pushCocone_ι T hT
    (card_eq_one_of_mem hY) _ _ _))
  change (subcomplexOverMap D T hT hP hX hY ▷ Δ[1]) ≫
    (((subcomplexOver (proj U hC) D (underlyingVertex hY)).ι ▷ Δ[1]) ≫ altSliceOver.cocone _) = _
  rw [← comp_whiskerRight_assoc]
  refine (congrArg (fun φ => φ ▷ Δ[1] ≫ altSliceOver.cocone _)
    (Subcomplex.lift_ι _ _)).trans ?_
  exact altSliceOver.liftCocone_cocone _ _

/-- Transfers that undo each other give maps of parts over objects that undo each other. -/
theorem subcomplexOverMap_comp (T : ApexTransfer X Y) (T' : ApexTransfer Y X)
    (hT : KeepsIndex T) (hT' : KeepsIndex T')
    (hP : ∀ Z, vertex Z ∈ D.obj (op ⦋0⦌) → Z.1 = 1 → T.P Z)
    (hP' : ∀ Z, vertex Z ∈ D.obj (op ⦋0⦌) → Z.1 = 1 → T'.P Z)
    (hTT : ∀ {x : Fam U hC} (hx : T.P x) (hx' : T'.P x) {d : SimplexCategoryᵒᵖ}
      (w : (sHom x X).obj d), T'.map hx' (T.map hx w) = w) :
    subcomplexOverMap D T hT hP hX hY ≫ subcomplexOverMap D T' hT' hP' hY hX = 𝟙 _ := by
  refine (cancel_mono (subcomplexOver (proj U hC) D (underlyingVertex hX)).ι).1 ?_
  rw [Category.id_comp]
  refine altSliceOver.hom_ext_cocone ?_
  rw [← cancel_mono (underlying (proj U hC)).ι]
  obtain ⟨H, e⟩ := subcomplexOverMap_cocone (hX := hX) (hY := hY) D T hT hP
  obtain ⟨H', e'⟩ := subcomplexOverMap_cocone (hX := hY) (hY := hX) D T' hT' hP'
  have key : ((subcomplexOverMap D T hT hP hX hY ≫ subcomplexOverMap D T' hT' hP' hY hX) ▷
      Δ[1]) ≫ subcomplexOverCocone (proj U hC) D (underlyingVertex hX) ≫ (underlying (proj U hC)).ι =
      subcomplexOverCocone (proj U hC) D (underlyingVertex hX) ≫ (underlying (proj U hC)).ι := by
    rw [comp_whiskerRight_assoc, e']
    refine (ApexTransfer.comp_nerveMap H' _).trans ?_
    have hsnd : (subcomplexOverMap D T hT hP hX hY ▷ Δ[1]) ≫ snd _ _ = snd _ _ :=
      whiskerRight_snd _ _
    have H'' : T'.IsConstantAtOne (T.nerveMap (subcomplexOverCocone (proj U hC) D
        (underlyingVertex hX) ≫ (underlying (proj U hC)).ι) (snd _ _) H) (snd _ _) := by
      exact (congrArg₂ (fun a b => T'.IsConstantAtOne a b) e hsnd).mp
        (H'.comp (subcomplexOverMap D T hT hP hX hY ▷ Δ[1]))
    exact (nerveMap_congr e hsnd _ H'').trans (ApexTransfer.nerveMap_nerveMap hTT H H'')
  simpa only [subcomplexOverCocone, Category.assoc, comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc] using key

/-- The part of `D` over `X` is that over `Y`, by composition with `g`, when this composition is
bijective from the one-member families of `D`. -/
noncomputable def subcomplexOverIso (g : X ⟶ Y) (hg : ∀ i, Fam.Hom.index g i ≠ none)
    (hX : vertex X ∈ (underlying (proj U hC)).obj (op ⦋0⦌))
    (hY : vertex Y ∈ (underlying (proj U hC)).obj (op ⦋0⦌))
    (hbij : ∀ Z : Fam U hC, vertex Z ∈ D.obj (op ⦋0⦌) → Z.1 = 1 → ∀ d : SimplexCategoryᵒᵖ,
      Function.Bijective fun w : (sHom Z X).obj d => sComp w (constSimplex g d)) :
    (subcomplexOver (proj U hC) D (underlyingVertex hX) : SSet.{u + 1}) ≅
      (subcomplexOver (proj U hC) D (underlyingVertex hY) : SSet.{u + 1}) :=
  let T := ApexTransfer.postcomp g
  let T' := ApexTransfer.liftPostcomp g (fun Z => vertex Z ∈ D.obj (op ⦋0⦌) ∧ Z.1 = 1)
    fun Z hZ => hbij Z hZ.1 hZ.2
  let hT : KeepsIndex T := keepsIndex_postcomp hg
  let hT' : KeepsIndex T' := keepsIndex_liftPostcomp _
  { hom := subcomplexOverMap D T hT (fun _ _ _ => trivial) hX hY
    inv := subcomplexOverMap D T' hT' (fun _ h h' => ⟨h, h'⟩) hY hX
    hom_inv_id := subcomplexOverMap_comp D T T' hT hT' _ _ fun _ hx d _ =>
      (hbij _ hx.1 hx.2 d).1 (Function.surjInv_eq (hbij _ hx.1 hx.2 d).2 _)
    inv_hom_id := subcomplexOverMap_comp D T' T hT' hT _ _ fun hx _ d w =>
      Function.surjInv_eq (hbij _ hx.1 hx.2 d).2 w }

end SlicePostcomp

/-- The cylinder between a cocone with vertex `X` and the cocone that composition with `g` makes
of it, and the edge of `g` between their vertices. -/
theorem exists_cylinder {K : SSet.{u + 1}} (g : X ⟶ Y) (hg : ∀ i, Fam.Hom.index g i ≠ none)
    (c : K ⊗ Δ[1] ⟶ (underlying (proj U hC) : SSet.{u + 1}))
    (hc : ι₁ ≫ c = SSet.const (underlyingVertex hX))
    (hY : vertex Y ∈ (underlying (proj U hC)).obj (op ⦋0⦌)) :
    ∃ (G : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ (underlying (proj U hC) : SSet.{u + 1}))
      (e : Edge (underlyingVertex hX) (underlyingVertex hY)), e.edge.1 = edge g ∧
      ι₀ ≫ G = fst K Δ[1] ≫ ι₀ ≫ c ∧
      ι₁ ≫ G = snd K Δ[1] ≫ SSet.yonedaEquiv.symm e.edge ∧
      (CartesianMonoidalCategory.lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ▷
        Δ[1]) ≫ G = c ∧
      ∀ H, ((CartesianMonoidalCategory.lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ▷
        Δ[1]) ≫ G) ≫ (underlying (proj U hC)).ι =
        (ApexTransfer.postcomp g).nerveMap (c ≫ (underlying (proj U hC)).ι) (snd _ _) H := by
  have hT : KeepsIndex (ApexTransfer.postcomp g) := keepsIndex_postcomp hg
  have hY1 := card_eq_one_of_mem hY
  have hc₂ : ι₁ ≫ (fst K Δ[1] ▷ Δ[1]) ≫ c = SSet.const (underlyingVertex hX) := by
    rw [ι₁_comp_assoc, hc, comp_const]
  have H := isConstantAtOne_of_le (T := ApexTransfer.postcomp g) hc₂
    ((snd K Δ[1] ▷ Δ[1]) ≫ infSquare) (fun _ _ _ => inf_le_right) fun _ _ => trivial
  let G := pushCocone (ApexTransfer.postcomp g) hT hY1 _ _ H
  have hfst : ∀ i : Fin 2, (CartesianMonoidalCategory.lift (𝟙 K)
      (SSet.const (stdSimplex.obj₀Equiv.symm i)) ▷ Δ[1]) ≫ (fst K Δ[1] ▷ Δ[1]) ≫ c = c := fun i => by
    rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, lift_fst,
      MonoidalCategory.id_whiskerRight, Category.id_comp]
  have hconst : (ApexTransfer.postcomp g).IsConstantAtOne
      (SSet.const (vertex X) : Δ[1] ⟶ OperadicNerve U hC) (𝟙 _) :=
    ⟨fun _ _ => trivial, fun _ _ _ => rfl⟩
  have hGι : G ≫ (underlying (proj U hC)).ι = _ := pushCocone_ι _ hT hY1 _ _ H
  have hed : edge g ∈ (underlying (proj U hC)).obj (op ⦋1⦌) := by
    rw [← yonedaEquiv_nerveMap_const g hconst]
    exact mem_ofSimplex_of_isOver (isOver_functor hT hY1 
      (hconst.isApexed (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))) (isOver_of_mem_ofSimplex
      ((SSet.const (underlyingVertex hX) :
        Δ[1] ⟶ (underlying (proj U hC) : SSet.{u + 1})).app _
          (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))).2))
  refine ⟨G, Edge.mk ⟨edge g, hed⟩ (Subtype.ext (δ_one_edge g)) (Subtype.ext (δ_zero_edge g)),
    rfl, ?_, ?_, ?_, fun H' => ?_⟩
  · have hτ : (ι₀ : K ⊗ Δ[1] ⟶ _) ≫ (snd K Δ[1] ▷ Δ[1]) ≫ infSquare =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      ext m y
      induction m using Opposite.rec with | op m => ?_
      induction m using SimplexCategory.rec with | _ n => ?_
      apply SSet.stdSimplex.ext
      intro i
      change y.2 i ⊓ (0 : Fin 2) = 0
      generalize y.2 i = a
      revert a
      decide
    refine (cancel_mono (underlying (proj U hC)).ι).1 ?_
    rw [Category.assoc, hGι]
    refine (comp_nerveMap_zero H _ hτ).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (ι₀_comp_assoc (fst K Δ[1]) c))
  · refine (cancel_mono (underlying (proj U hC)).ι).1 ?_
    rw [Category.assoc, hGι, Category.assoc]
    refine (ApexTransfer.comp_nerveMap H _).trans ?_
    have h2 : SSet.yonedaEquiv.symm (⟨edge g, hed⟩ :
        (underlying (proj U hC) : SSet.{u + 1}) _⦋1⦌) ≫ (underlying (proj U hC)).ι =
        (ApexTransfer.postcomp g).nerveMap _ _ hconst := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      exact (congrArg _ (Equiv.apply_symm_apply _ _)).trans
        (yonedaEquiv_nerveMap_const g hconst).symm
    refine Eq.trans ?_ (congrArg (snd K Δ[1] ≫ ·) h2).symm
    refine Eq.trans ?_ (ApexTransfer.comp_nerveMap hconst _).symm
    refine nerveMap_congr ?_ ?_ _ _
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc₂).trans
        ((const_comp _ _).trans (comp_const _ _).symm))
    · rw [ι₁_comp_assoc, Category.comp_id]
      exact (congrArg (snd K Δ[1] ≫ ·) (lift_const_one_infSquare (𝟙 _))).trans (Category.comp_id _)
  · refine (cancel_mono (underlying (proj U hC)).ι).1 ?_
    rw [Category.assoc, hGι]
    refine (comp_nerveMap_zero H _ ?_).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hfst 0)))
    refine Eq.trans ?_ (lift_zero_const_infSquare (snd K Δ[1]))
    rw [← Category.assoc]
    congr 1
  · rw [Category.assoc, hGι]
    refine (ApexTransfer.comp_nerveMap H _).trans ?_
    refine nerveMap_congr ?_ ?_ _ H'
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hfst 1))
    · refine Eq.trans ?_ (lift_one_const_infSquare (snd K Δ[1]))
      rw [← Category.assoc]
      congr 1

/-- **Left Kan extensions invert the morphisms through which the maps from the subcategory
factor.**  Let `g : X ⟶ Y` be a morphism of one-member families that discards nothing, with
composition with `g` bijective from the one-member families of `D`.  If `F` is, at `X` and at
`Y`, a left Kan extension of its restriction to `D`, it takes the edge of `g` to an invertible
edge. -/
theorem isInvertibleEdge_map_edge_of_bijective {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    (F : OperadicNerve U hC ⟶ V) (hF : F ≫ q = proj U hC) (D : (OperadicNerve U hC).Subcomplex)
    (g : X ⟶ Y) (hg : ∀ i, Fam.Hom.index g i ≠ none)
    (hX : vertex X ∈ (underlying (proj U hC)).obj (op ⦋0⦌))
    (hY : vertex Y ∈ (underlying (proj U hC)).obj (op ⦋0⦌))
    (hbij : ∀ Z : Fam U hC, vertex Z ∈ D.obj (op ⦋0⦌) → Z.1 = 1 → ∀ d : SimplexCategoryᵒᵖ,
      Function.Bijective fun w : (sHom Z X).obj d => sComp w (constSimplex g d))
    (hFX : IsLeftKanExtendedAt q (proj U hC) D F (underlyingVertex hX))
    (hFY : IsLeftKanExtendedAt q (proj U hC) D F (underlyingVertex hY)) :
    IsInvertibleEdge ((Edge.mk (edge g) (δ_one_edge g) (δ_zero_edge g)).map F) := by
  have hcX := (isColimitCocone_subcomplexOverCocone_underlyingMap_iff (underlyingVertex hX) F hF).2
    hFX
  have hcY := ((isColimitCocone_subcomplexOverCocone_underlyingMap_iff (underlyingVertex hY) F
    hF).2 hFY).iso_comp (subcomplexOverIso D g hg hX hY hbij)
  obtain ⟨G, e, he, hG₀, hG₁, hl, hr⟩ := exists_cylinder g hg
    (subcomplexOverCocone (proj U hC) D (underlyingVertex hX))
    (ι₁_subcomplexOverCocone (proj U hC) D (underlyingVertex hX)) hY
  obtain ⟨H', e'⟩ := subcomplexOverMap_cocone (hX := hX) (hY := hY) D (ApexTransfer.postcomp g)
    (keepsIndex_postcomp hg) (fun _ _ _ => trivial)
  have hr' : (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ▷
      Δ[1]) ≫ G = ((subcomplexOverIso D g hg hX hY hbij).hom ▷ Δ[1]) ≫
        subcomplexOverCocone (proj U hC) D (underlyingVertex hY) := by
    refine (cancel_mono (underlying (proj U hC)).ι).1 ?_
    rw [Category.assoc, Category.assoc]
    exact (hr H').trans e'.symm
  have := IsColimitCocone.isInvertibleEdge_of_cylinder hcX hcY (G ≫ underlyingMap F hF)
    (e.map (underlyingMap F hF))
    (by rw [← Category.assoc, hG₀, Category.assoc, Category.assoc])
    (by
      rw [← Category.assoc, hG₁, Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl)
    (by rw [← Category.assoc, hl])
    (by rw [← Category.assoc, hr', Category.assoc])
  refine isInvertibleEdge_of_edge_eq ?_ (this.map (underlying q).ι)
  change F.app _ e.edge.1 = F.app _ (edge g)
  rw [he]

end OperadicNerve

end InfinityCat
