import Canon.Lemmas.DerivedGeometry.DGModule.CellPushoutQuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.CylinderQuotient
import Canon.Lemmas.DerivedGeometry.DGModule.FibreModel
import Canon.Lemmas.FurtherTheory.SheafColimits.Modules
import Canon.Lemmas.InfinityCat.CoherentNerveZero
import Canon.Lemmas.InfinityCat.Stable.BiCartesianCriterion
import Canon.Lemmas.InfinityCat.Stable.StableIso
import Canon.Lemmas.FurtherNotions.PerfectStacks.StrictEquivalences

/-!
# The modules over a semifree algebra are stable

Let a semifree module have some of the generators of another one, closed under the differential.
The inclusion and the quotient by these generators form a square with a zero object in the other
corner, which is both a pushout and a pullback in the infinity-category of modules.  Every map of
modules is equivalent to such an inclusion and to such a quotient, so the infinity-category is
stable.

See more: Lurie, *Higher algebra*, Section 7.1.1.

## Main results

* `FurtherNotions.PerfectModules.isPushoutSquare_nullSquare`,
  `FurtherNotions.PerfectModules.isPullbackSquare_nullSquare`: the squares of quotients.
* `FurtherNotions.PerfectModules.isStableCategory_moduleCategory`.
-/

universe u

open CategoryTheory Opposite SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory Limits SSet InfinityCat HomotopicalAlgebra SSet.modelCategoryQuillen
open CoherentNerve (ofNerve strictSquare sComp constSimplex)
open DerivedGeometry DerivedGeometry.SemifreeModule
open DerivedGeometry.DGModule (LevelHom levelHom levelMod quasiIsomorphisms)
open FoundationalLemmas.SigmaInfinity FurtherTheory.StrictSpans

attribute [local instance 2000] Preorder.smallCategory

namespace FurtherNotions.PerfectModules

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Composition of simplices of maps with a strict map. -/
theorem toMapSimplex_postcomp {A B T : (semifreeModules R).Obj}
    (g : toDGModule (A : SemifreeModule R.1.obj) ⟶ toDGModule (B : SemifreeModule R.1.obj))
    {d : SimplexCategoryᵒᵖ} (F : (sHom T A).obj d) :
    toMapSimplex (sComp F (constSimplex (moduleHom g) d)) = toMapSimplex F ≫ levelHom g d :=
  (toMapSimplex_sComp _ _).trans
    (congrArg (toMapSimplex F ≫ ·) (toMapSimplex_constSimplex_moduleHom g))

/-- Composition with a quotient by cells is a Kan fibration of mapping objects. -/
theorem fibration_eHomWhiskerLeft_cellQuotient [Algebra ℚ k] {L K P : (semifreeModules R).Obj}
    {i : toDGModule (L : SemifreeModule R.1.obj) ⟶ toDGModule (K : SemifreeModule R.1.obj)}
    {q : toDGModule (K : SemifreeModule R.1.obj) ⟶ toDGModule (P : SemifreeModule R.1.obj)}
    {h : basis (L : SemifreeModule R.1.obj) → basis (K : SemifreeModule R.1.obj)}
    {e : basis (P : SemifreeModule R.1.obj) → basis (K : SemifreeModule R.1.obj)}
    (hq : IsCellQuotient i q h e) (T : (semifreeModules R).Obj) :
    Fibration (eHomWhiskerLeft SSet T (moduleHom (M := K) (N := P) q)) := by
  have hF := DGModule.fibration_postcompMap_cellQuotient (T := T) hq
  rw [fibration_iff] at hF ⊢
  refine ((HomotopicalAlgebra.fibrations SSet.{u}).arrow_mk_iso_iff
    (Arrow.isoMk (mapSpaceIso T K) (mapSpaceIso T P) ?_)).2 hF
  ext d F
  exact ((congrArg toMapSimplex (CoherentNerve.eHomWhiskerLeft_app T (moduleHom q) d F)).trans
    (toMapSimplex_postcomp q F)).symm

/-- Composition with a composite is a fibration if composition with both maps is. -/
theorem fibration_eHomWhiskerLeft_comp {A B D T : (semifreeModules R).Obj}
    {f : toDGModule (A : SemifreeModule R.1.obj) ⟶ toDGModule (B : SemifreeModule R.1.obj)}
    {g : toDGModule (B : SemifreeModule R.1.obj) ⟶ toDGModule (D : SemifreeModule R.1.obj)}
    (hf : Fibration (eHomWhiskerLeft SSet T (moduleHom f)))
    (hg : Fibration (eHomWhiskerLeft SSet T (moduleHom g))) :
    Fibration (eHomWhiskerLeft SSet T (moduleHom (M := A) (N := D) (f ≫ g))) := by
  rw [moduleHom_comp, eHomWhiskerLeft_comp]
  infer_instance

/-- A commutative square of modules is a pullback square of the coherent nerve if maps into its
corners form a pullback at every level and composition with the last two maps is a fibration. -/
theorem isPullbackSquare_of_levelHom (S : Fin 2 × Fin 2 ⥤ (semifreeModules R).Obj)
    {a : toDGModule (S.obj (0, 0) : SemifreeModule R.1.obj) ⟶
      toDGModule (S.obj (1, 0) : SemifreeModule R.1.obj)}
    {b : toDGModule (S.obj (0, 0) : SemifreeModule R.1.obj) ⟶
      toDGModule (S.obj (0, 1) : SemifreeModule R.1.obj)}
    {p : toDGModule (S.obj (1, 0) : SemifreeModule R.1.obj) ⟶
      toDGModule (S.obj (1, 1) : SemifreeModule R.1.obj)}
    {q : toDGModule (S.obj (0, 1) : SemifreeModule R.1.obj) ⟶
      toDGModule (S.obj (1, 1) : SemifreeModule R.1.obj)}
    (ha : cornerMap S (0, 0) (1, 0) = moduleHom a) (hb : cornerMap S (0, 0) (0, 1) = moduleHom b)
    (hp : cornerMap S (1, 0) (1, 1) = moduleHom p) (hq : cornerMap S (0, 1) (1, 1) = moduleHom q)
    (hfp : ∀ T, Fibration (eHomWhiskerLeft SSet T (moduleHom p)))
    (hfq : ∀ T, Fibration (eHomWhiskerLeft SSet T (moduleHom q)))
    (huniv : ∀ (T : (semifreeModules R).Obj) (d : SimplexCategoryᵒᵖ)
      (x : LevelHom T (S.obj (1, 0)) d) (y : LevelHom T (S.obj (0, 1)) d),
      x ≫ levelHom p d = y ≫ levelHom q d →
        ∃! z : LevelHom T (S.obj (0, 0)) d, z ≫ levelHom a d = x ∧ z ≫ levelHom b d = y) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map (strictSquare S))
      ((unitSquareTriangle 1 0).map (strictSquare S)) := by
  refine isPullbackSquare_strictSquare_of_strictPullback S (fun T => hp ▸ hfp T)
    (fun T => hq ▸ hfq T) fun T d x y hxy => ?_
  rw [hp, hq] at hxy
  obtain ⟨z, ⟨hz₁, hz₂⟩, hu⟩ := huniv T d (toMapSimplex x) (toMapSimplex y)
    ((toMapSimplex_postcomp p x).symm.trans ((congrArg toMapSimplex hxy).trans
      (toMapSimplex_postcomp q y)))
  obtain ⟨F, rfl⟩ := toMapSimplex_surjective z
  rw [ha, hb]
  refine ⟨F, ⟨toMapSimplex_injective ((toMapSimplex_postcomp a F).trans hz₁),
    toMapSimplex_injective ((toMapSimplex_postcomp b F).trans hz₂)⟩, fun G hG =>
      toMapSimplex_injective (hu _ ⟨?_, ?_⟩)⟩
  · exact (toMapSimplex_postcomp a G).symm.trans (congrArg toMapSimplex hG.1)
  · exact (toMapSimplex_postcomp b G).symm.trans (congrArg toMapSimplex hG.2)

/-- A module that is quasi-isomorphic to one without generators is acyclic. -/
theorem cycles_le_boundaries_of_isEmpty {A : DGAlgCat.{u} k} {M Z : SemifreeModule A}
    [IsEmpty Z.basis] {r : M.toDGModule ⟶ Z.toDGModule} (hr : quasiIsomorphisms A r) (n : ℤ) :
    M.toDGModule.cycles n ≤ M.toDGModule.boundaries n := fun x hx => (hr n).2 x hx <| by
  rw [show r.toLinearMap x = 0 from Finsupp.ext fun i => isEmptyElim (α := Z.basis) i]
  exact zero_mem _

/-- A module to which one without generators is quasi-isomorphic is acyclic. -/
theorem cycles_le_boundaries_of_isEmpty_source {A : DGAlgCat.{u} k} {M : DGModule A}
    {Z : SemifreeModule A} [IsEmpty Z.basis] {s : Z.toDGModule ⟶ M} (hs : quasiIsomorphisms A s)
    (n : ℤ) : M.cycles n ≤ M.boundaries n := fun y hy => by
  obtain ⟨x, -, hx⟩ := (hs n).1 y hy
  obtain rfl : x = 0 := Finsupp.ext fun i => isEmptyElim (α := Z.basis) i
  rw [map_zero, zero_sub] at hx
  exact neg_mem_iff.1 hx

/-- An identity is a quasi-isomorphism. -/
theorem quasiIsomorphisms_id {A : DGAlgCat.{u} k} (M : DGModule A) : quasiIsomorphisms A (𝟙 M) :=
  DGModule.quasiIsomorphisms_of_bijective Function.bijective_id fun _ y hy => ⟨y, hy, rfl⟩

/-- Let every map that `q` kills factor uniquely through `i`.  Then the direct sum of the source of
`i` and an object `W` over the target is the pullback of `W` along `q`. -/
theorem existsUnique_of_bicone {D : Type*} [Category* D] [Preadditive D] {L K P W T : D}
    {i : L ⟶ K} {q : K ⟶ P} (l : W ⟶ K) (c : BinaryBicone L W)
    (hc : c.fst ≫ c.inl + c.snd ≫ c.inr = 𝟙 c.pt)
    (hlift : ∀ f : T ⟶ K, f ≫ q = 0 → ∃! g : T ⟶ L, g ≫ i = f)
    (x : T ⟶ K) (y : T ⟶ W) (hxy : x ≫ q = y ≫ l ≫ q) :
    ∃! z : T ⟶ c.pt, z ≫ (c.fst ≫ i + c.snd ≫ l) = x ∧ z ≫ c.snd = y := by
  obtain ⟨g, hg, hu⟩ := hlift (x - y ≫ l) (by
    rw [Preadditive.sub_comp, hxy, Category.assoc, sub_self])
  refine ⟨g ≫ c.inl + y ≫ c.inr, ⟨?_, ?_⟩, fun z hz => ?_⟩
  · simp [Preadditive.add_comp, Preadditive.comp_add, hg]
  · simp [Preadditive.add_comp]
  · have h : z ≫ c.fst = g := hu _ (by
      show (z ≫ c.fst) ≫ i = x - y ≫ l
      rw [← hz.1, ← hz.2, Preadditive.comp_add, Category.assoc, Category.assoc,
        add_sub_cancel_right])
    rw [← Category.comp_id z, ← hc, Preadditive.comp_add, ← Category.assoc, ← Category.assoc, h,
      hz.2]

/-- The direct sum of two semifree modules. -/
noncomputable def sumBicone {A : DGAlgCat.{u} k} (L W : SemifreeModule A) :
    BinaryBicone L.toDGModule W.toDGModule where
  pt := (sigma (cylinderEnds L W)).toDGModule
  fst := sigmaDesc (cylinderEnds L W) fun
    | ⟨true⟩ => 𝟙 _
    | ⟨false⟩ => 0
  snd := sigmaDesc (cylinderEnds L W) fun
    | ⟨true⟩ => 0
    | ⟨false⟩ => 𝟙 _
  inl := sigmaIncl (cylinderEnds L W) ⟨true⟩
  inr := sigmaIncl (cylinderEnds L W) ⟨false⟩
  inl_fst := sigmaIncl_desc (cylinderEnds L W) _ ⟨true⟩
  inl_snd := sigmaIncl_desc (cylinderEnds L W) _ ⟨true⟩
  inr_fst := sigmaIncl_desc (cylinderEnds L W) _ ⟨false⟩
  inr_snd := sigmaIncl_desc (cylinderEnds L W) _ ⟨false⟩

/-- The two summands make up the direct sum. -/
theorem sumBicone_total {A : DGAlgCat.{u} k} (L W : SemifreeModule A) :
    (sumBicone L W).fst ≫ (sumBicone L W).inl + (sumBicone L W).snd ≫ (sumBicone L W).inr =
      𝟙 (sumBicone L W).pt :=
  sigma_hom_ext (cylinderEnds L W) fun
    | ⟨true⟩ => by
      change (sumBicone L W).inl ≫ _ = (sumBicone L W).inl ≫ _
      simp [Preadditive.comp_add]
    | ⟨false⟩ => by
      change (sumBicone L W).inr ≫ _ = (sumBicone L W).inr ≫ _
      simp [Preadditive.comp_add]

/-- The inclusion in the direct sum with an acyclic module is a quasi-isomorphism. -/
theorem quasiIsomorphisms_sumBicone_inl {A : DGAlgCat.{u} k} {L W : SemifreeModule A}
    (hW : ∀ n, W.toDGModule.cycles n ≤ W.toDGModule.boundaries n) :
    quasiIsomorphisms A (sumBicone L W).inl := fun n => by
  refine ⟨fun y hy => ⟨_, DGModule.map_mem_cycles (sumBicone L W).fst hy, ?_⟩, fun x _ hb => ?_⟩
  · have h : (sumBicone L W).inl.toLinearMap ((sumBicone L W).fst.toLinearMap y) +
        (sumBicone L W).inr.toLinearMap ((sumBicone L W).snd.toLinearMap y) = y :=
      congrArg (fun t : (sumBicone L W).pt ⟶ (sumBicone L W).pt => t.toLinearMap y)
        (sumBicone_total L W)
    have h' := neg_mem (DGModule.map_mem_boundaries (sumBicone L W).inr
      (hW n (DGModule.map_mem_cycles (sumBicone L W).snd hy)))
    rwa [← sub_eq_of_eq_add' h.symm, neg_sub] at h'
  · have h : (sumBicone L W).fst.toLinearMap ((sumBicone L W).inl.toLinearMap x) = x :=
      congrArg (fun t : L.toDGModule ⟶ L.toDGModule => t.toLinearMap x) (sumBicone L W).inl_fst
    exact h ▸ DGModule.map_mem_boundaries (sumBicone L W).fst hb

/-- At every level the direct sum of `L` and `W` is the pullback of `W` along a quotient by the
cells of `L`. -/
theorem existsUnique_levelHom_sum {R : CommDGAlgCat.{u} k} {L K P W T : SemifreeModule R.obj}
    {i : L.toDGModule ⟶ K.toDGModule} {q : K.toDGModule ⟶ P.toDGModule} {h : L.basis → K.basis}
    {e : P.basis → K.basis} (hq : IsCellQuotient i q h e) (l : W.toDGModule ⟶ K.toDGModule)
    {d : SimplexCategoryᵒᵖ} (x : LevelHom T K d) (y : LevelHom T W d)
    (hxy : x ≫ levelHom q d = y ≫ levelHom (l ≫ q) d) :
    ∃! z : LevelHom T (sigma (cylinderEnds L W)) d,
      z ≫ levelHom (M := sigma (cylinderEnds L W))
        ((sumBicone L W).fst ≫ i + (sumBicone L W).snd ≫ l) d = x ∧
        z ≫ levelHom (M := sigma (cylinderEnds L W)) (sumBicone L W).snd d = y := by
  let E := sigma (cylinderEnds L W)
  have h0 {A B : SemifreeModule R.obj} : levelHom (0 : A.toDGModule ⟶ B.toDGModule) d = 0 :=
    (AddMonoidHom.mk' (fun f : A.toDGModule ⟶ B.toDGModule => levelHom f d)
      (baseChangeHom_add _)).map_zero
  let c : BinaryBicone (levelMod L d).toDGModule (levelMod W d).toDGModule :=
    { pt := (levelMod E d).toDGModule
      fst := levelHom (M := E) (sumBicone L W).fst d
      snd := levelHom (M := E) (sumBicone L W).snd d
      inl := levelHom (N := E) (sumBicone L W).inl d
      inr := levelHom (N := E) (sumBicone L W).inr d
      inl_fst := (DGModule.levelHom_comp (N := E) _ _).symm.trans
        ((congrArg (levelHom · d) (sumBicone L W).inl_fst).trans DGModule.levelHom_id)
      inl_snd := (DGModule.levelHom_comp (N := E) _ _).symm.trans
        ((congrArg (levelHom · d) (sumBicone L W).inl_snd).trans h0)
      inr_fst := (DGModule.levelHom_comp (N := E) _ _).symm.trans
        ((congrArg (levelHom · d) (sumBicone L W).inr_fst).trans h0)
      inr_snd := (DGModule.levelHom_comp (N := E) _ _).symm.trans
        ((congrArg (levelHom · d) (sumBicone L W).inr_snd).trans DGModule.levelHom_id) }
  have hc : c.fst ≫ c.inl + c.snd ≫ c.inr = 𝟙 c.pt :=
    (congrArg₂ (· + ·) (DGModule.levelHom_comp (M := E) (P := E) _ _)
      (DGModule.levelHom_comp (M := E) (P := E) _ _)).symm.trans
      ((baseChangeHom_add (M := E) (N := E) _ _ _).symm.trans
        ((congrArg (levelHom (M := E) (N := E) · d) (sumBicone_total L W)).trans
          DGModule.levelHom_id))
  have ha : levelHom (M := E) ((sumBicone L W).fst ≫ i + (sumBicone L W).snd ≫ l) d =
      c.fst ≫ levelHom i d + c.snd ≫ levelHom l d :=
    (baseChangeHom_add (M := E) _ _ _).trans (congrArg₂ (· + ·)
      (DGModule.levelHom_comp (M := E) _ _) (DGModule.levelHom_comp (M := E) _ _))
  rw [ha]
  exact existsUnique_of_bicone (levelHom l d) c hc
    (fun f hf => (DGModule.isCellQuotient_levelHom hq d).existsUnique_lift f hf) x y
    (hxy.trans (congrArg (y ≫ ·) (DGModule.levelHom_comp l q)))

section Quotient

variable {L K P : (semifreeModules R).Obj} (Z : (semifreeModules R).Obj)
  {i : toDGModule (L : SemifreeModule R.1.obj) ⟶ toDGModule (K : SemifreeModule R.1.obj)}
  {q : toDGModule (K : SemifreeModule R.1.obj) ⟶ toDGModule (P : SemifreeModule R.1.obj)}

/-- The square of two maps with composite zero, with the module `Z` in the other corner. -/
noncomputable abbrev nullSquare (w : i ≫ q = 0) : Fin 2 × Fin 2 ⥤ (semifreeModules R).Obj :=
  squareOfMaps (moduleHom i) (moduleHom (N := Z) 0) (moduleHom q) (moduleHom (M := Z) 0)
    ((moduleHom_comp _ _).symm.trans ((congrArg moduleHom (zero_comp.trans w.symm)).trans
      (moduleHom_comp _ _)))

/-- A transformation of two such squares. -/
noncomputable def nullSquareHom {L₁ K₁ P₁ : (semifreeModules R).Obj}
    {i₁ : toDGModule (L₁ : SemifreeModule R.1.obj) ⟶ toDGModule (K₁ : SemifreeModule R.1.obj)}
    {q₁ : toDGModule (K₁ : SemifreeModule R.1.obj) ⟶ toDGModule (P₁ : SemifreeModule R.1.obj)}
    (w : i ≫ q = 0) (w₁ : i₁ ≫ q₁ = 0)
    (a : toDGModule (L : SemifreeModule R.1.obj) ⟶ toDGModule (L₁ : SemifreeModule R.1.obj))
    (b : toDGModule (K : SemifreeModule R.1.obj) ⟶ toDGModule (K₁ : SemifreeModule R.1.obj))
    (c : toDGModule (P : SemifreeModule R.1.obj) ⟶ toDGModule (P₁ : SemifreeModule R.1.obj))
    (hi : i ≫ b = a ≫ i₁) (hq : q ≫ c = b ≫ q₁) : nullSquare Z w ⟶ nullSquare Z w₁ :=
  squareHom (moduleHom a) (moduleHom b) (moduleHom (M := Z) (N := Z) 0) (moduleHom c)
    ((moduleHom_comp _ _).symm.trans ((congrArg moduleHom hi).trans (moduleHom_comp _ _)))
    ((moduleHom_comp _ _).symm.trans ((congrArg moduleHom (comp_zero.trans comp_zero.symm)).trans
      (moduleHom_comp _ _)))
    ((moduleHom_comp _ _).symm.trans ((congrArg moduleHom hq).trans (moduleHom_comp _ _)))
    ((moduleHom_comp _ _).symm.trans ((congrArg moduleHom (zero_comp.trans comp_zero.symm)).trans
      (moduleHom_comp _ _)))

variable [Algebra ℚ k]
  {h : basis (L : SemifreeModule R.1.obj) → basis (K : SemifreeModule R.1.obj)}
  {hdeg : ∀ i, degree (K : SemifreeModule R.1.obj) (h i) = degree (L : SemifreeModule R.1.obj) i}
  {hδ : ∀ i, differential (K : SemifreeModule R.1.obj) (h i) =
    Finsupp.mapDomain h (differential (L : SemifreeModule R.1.obj) i)}
  {e : basis (P : SemifreeModule R.1.obj) → basis (K : SemifreeModule R.1.obj)}
  (hq : IsCellQuotient (mapBasis h hdeg hδ) q h e)

include hq

/-- **A quotient by cells is a cofibre**: its square is a pushout. -/
theorem isPushoutSquare_nullSquare [IsEmpty (basis (Z : SemifreeModule R.1.obj))] :
    IsPushoutSquare
      ((unitSquareTriangle 0 1).map (strictSquare (nullSquare Z hq.incl_comp_proj)))
      ((unitSquareTriangle 1 0).map (strictSquare (nullSquare Z hq.incl_comp_proj))) := by
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj) :=
    CoherentNerve.quasicategory_simplicialNerve
  obtain ⟨K', h', hinj', hdeg', hδ', r', har, hr'⟩ := exists_cylinder
    (0 : toDGModule (L : SemifreeModule R.1.obj) ⟶ toDGModule (Z : SemifreeModule R.1.obj))
  have hK' := cycles_le_boundaries_of_isEmpty hr'
  let A' : (semifreeModules R).Obj := K'
  let a := mapBasis h' hdeg' hδ'
  let D : (semifreeModules R).Obj := cellPushout h hq.injective hdeg hδ a
  have w : moduleHom (M := L) (N := A') a ≫
      moduleHom (M := A') (N := D) (cellPushoutInl h hq.injective hdeg hδ a) =
        moduleHom (M := L) (N := K) (mapBasis h hdeg hδ) ≫
          moduleHom (M := K) (N := D) (cellPushoutInr h hq.injective hdeg hδ a) :=
    (moduleHom_comp _ _).symm.trans ((congrArg moduleHom
      (cellPushout_w h hq.injective hdeg hδ a)).trans (moduleHom_comp _ _))
  have hpo := FurtherTheory.SheafColimits.isPushoutSquare_of_levelHom
    (squareOfMaps _ _ _ _ w) (squareOfMaps_left _ _ _ _ w _)
    (squareOfMaps_top _ _ _ _ w _) (squareOfMaps_bottom _ _ _ _ w _)
    (squareOfMaps_right _ _ _ _ w _)
    (FurtherTheory.SheafColimits.fibration_sPrecomp_mapBasis hinj' hdeg' hδ')
    (FurtherTheory.SheafColimits.fibration_sPrecomp_mapBasis hq.injective hdeg hδ)
    fun T d x y e => DGModule.existsUnique_levelHom_cellPushout h hq.injective hdeg hδ a x y e
  obtain ⟨φ, hφ₁, hφ₂⟩ := exists_cellPushout_desc (h := h) (hinj := hq.injective) (hdeg := hdeg)
    (hδ := hδ) (f := a) 0 q (comp_zero.trans hq.incl_comp_proj.symm)
  have hφ : quasiIsomorphisms R.1.obj φ := quasiIsomorphisms_cellPushout hK'
    (quasiIsomorphisms_id _) (quasiIsomorphisms_id _) hq.incl_injective hq.incl_comp_proj
    (fun n z hz => ⟨_, hq.section_mem hz, hq.proj_section z⟩)
    (fun n y hy hy₀ => (hq.exists_eq_incl hy₀ hy).imp fun x hx =>
      ⟨hx.1, (hq.incl_apply x).trans hx.2⟩)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (hφ₂.trans (Category.id_comp q).symm) hφ₁
  refine (areNaturallyEquivalent_of_corners (squareHom (𝟙 L) (𝟙 K)
    (moduleHom (M := A') (N := Z) r') (moduleHom (M := D) (N := P) φ)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (((moduleHom_comp _ _).symm.trans (congrArg moduleHom har)).trans (Category.id_comp _).symm)
    (((moduleHom_comp _ _).symm.trans (congrArg moduleHom hφ₂)).trans (Category.id_comp _).symm)
    ((moduleHom_comp _ _).symm.trans ((congrArg moduleHom (hφ₁.trans comp_zero.symm)).trans
      (moduleHom_comp _ _)))) (invertsEdge_id L) (invertsEdge_id K)
    (FurtherTheory.SheafColimits.invertsEdge_moduleHom hr')
    (FurtherTheory.SheafColimits.invertsEdge_moduleHom hφ)).symm.isPushoutSquare hpo

/-- **The cells are the fibre of the quotient by them**: the square is a pullback. -/
theorem isPullbackSquare_nullSquare [IsEmpty (basis (Z : SemifreeModule R.1.obj))] :
    IsPullbackSquare
      ((unitSquareTriangle 0 1).map (strictSquare (nullSquare Z hq.incl_comp_proj)))
      ((unitSquareTriangle 1 0).map (strictSquare (nullSquare Z hq.incl_comp_proj))) := by
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj) :=
    CoherentNerve.quasicategory_simplicialNerve
  obtain ⟨W', W₀, h', e', hdeg', hδ', l, s, hinj', he', hrange', hlh, hle, hdege', hs, -⟩ :=
    exists_fibreModel
      (0 : toDGModule (Z : SemifreeModule R.1.obj) ⟶ toDGModule (K : SemifreeModule R.1.obj))
  have hl : IsCellQuotient (mapBasis h' hdeg' hδ') l h' e' :=
    ⟨hinj', he', hrange', hdeg', hdege', mapBasis_gen h' hdeg' hδ', hlh, hle⟩
  let W : (semifreeModules R).Obj := W₀
  let E : (semifreeModules R).Obj := sigma (cylinderEnds (L : SemifreeModule R.1.obj) W₀)
  let c := sumBicone (L : SemifreeModule R.1.obj) W₀
  let a : c.pt ⟶ toDGModule (K : SemifreeModule R.1.obj) := c.fst ≫ mapBasis h hdeg hδ + c.snd ≫ l
  have haq : c.snd ≫ l ≫ q = a ≫ q := by
    rw [Preadditive.add_comp, Category.assoc, hq.incl_comp_proj, comp_zero, zero_add,
      Category.assoc]
  have w : moduleHom (M := E) (N := W) c.snd ≫ moduleHom (M := W) (N := P) (l ≫ q) =
      moduleHom (M := E) (N := K) a ≫ moduleHom q :=
    (moduleHom_comp _ _).symm.trans ((congrArg moduleHom haq).trans (moduleHom_comp _ _))
  have hpb := isPullbackSquare_of_levelHom (squareOfMaps _ _ _ _ w) (squareOfMaps_top _ _ _ _ w _)
    (squareOfMaps_left _ _ _ _ w _) (squareOfMaps_right _ _ _ _ w _)
    (squareOfMaps_bottom _ _ _ _ w _) (fibration_eHomWhiskerLeft_cellQuotient hq)
    (fun T => fibration_eHomWhiskerLeft_comp (fibration_eHomWhiskerLeft_cellQuotient (K := W) hl T)
      (fibration_eHomWhiskerLeft_cellQuotient hq T))
    fun T d x y hxy => existsUnique_levelHom_sum hq l x y hxy
  have ht : c.inl ≫ a = mapBasis h hdeg hδ := by
    simp [a, Preadditive.comp_add]
  have hsz : s ≫ l ≫ q = 0 := hom_ext _ fun i => isEmptyElim (α := basis
    (Z : SemifreeModule R.1.obj)) i
  have he : AreNaturallyEquivalent (strictSquare (nullSquare Z hq.incl_comp_proj))
      (strictSquare (squareOfMaps _ _ _ _ w)) := areNaturallyEquivalent_of_corners
    (squareHom (moduleHom (M := L) (N := E) c.inl) (𝟙 K) (moduleHom (M := Z) (N := W) s) (𝟙 P)
    ((Category.comp_id _).trans ((congrArg moduleHom ht).symm.trans (moduleHom_comp _ _)))
    ((moduleHom_comp _ _).symm.trans ((congrArg moduleHom (zero_comp.trans c.inl_snd.symm)).trans
      (moduleHom_comp _ _)))
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans ((congrArg moduleHom hsz).symm.trans (moduleHom_comp _ _))))
    (FurtherTheory.SheafColimits.invertsEdge_moduleHom (quasiIsomorphisms_sumBicone_inl
      (cycles_le_boundaries_of_isEmpty_source hs))) (invertsEdge_id K)
    (FurtherTheory.SheafColimits.invertsEdge_moduleHom hs)
    (invertsEdge_id P)
  obtain ⟨b, hb⟩ := exists_invertibleEdge he
  exact isPullbackSquare_of_invertible b hb hpb

end Quotient

variable (R) in
/-- There is a module without generators. -/
theorem exists_isEmpty_basis :
    ∃ Z : (semifreeModules R).Obj, IsEmpty (basis (Z : SemifreeModule R.1.obj)) :=
  ⟨sigma (J := PEmpty.{u + 1}) fun j => j.elim, ⟨fun x => (x : Σ _ : PEmpty.{u + 1}, _).1.elim⟩⟩

open Simplicial in
/-- A module without generators is a zero object. -/
theorem isZeroVertex_of_isEmpty (Z : (semifreeModules R).Obj)
    [IsEmpty (basis (Z : SemifreeModule R.1.obj))]
    (x : (SimplicialNerve (semifreeModules R).Obj) _⦋0⦌) (hx : EnrichedFunctor.obj x ⟨0⟩ = Z) :
    IsZeroVertex (SimplicialNerve (semifreeModules R).Obj) x :=
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj) :=
    CoherentNerve.quasicategory_simplicialNerve
  CoherentNerve.isZeroVertex_of_unique
    (fun _ d => {
      default := (toMapSimplex_surjective 0).choose
      uniq := fun _ => toMapSimplex_injective ((levelMod (Z : SemifreeModule R.1.obj) d).hom_ext
        fun i => isEmptyElim (α := basis (Z : SemifreeModule R.1.obj)) i) })
    (fun T d => {
      default := (toMapSimplex_surjective 0).choose
      uniq := fun _ => toMapSimplex_injective ((levelMod (T : SemifreeModule R.1.obj) d).hom_ext
        fun _ => Finsupp.ext fun i =>
          isEmptyElim (α := basis (Z : SemifreeModule R.1.obj)) i) })
    x hx

open Simplicial in
/-- Every edge of the coherent nerve comes from a map of modules. -/
theorem exists_eq_moduleHom (e : (SimplicialNerve (semifreeModules R).Obj) _⦋1⦌) :
    ∃ (M N : (semifreeModules R).Obj) (f : toDGModule (M : SemifreeModule R.1.obj) ⟶
      toDGModule (N : SemifreeModule R.1.obj)),
      e = (ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ (moduleHom f)) := by
  obtain ⟨M, N, f, hf⟩ : ∃ (M N : (semifreeModules R).Obj) (f : M ⟶ N),
      e = (ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ e⟩
  obtain ⟨f, rfl⟩ := (moduleHom_bijective _ _).2 f
  exact ⟨M, N, f, hf⟩

variable (R) in
/-- **The modules over a semifree algebra form a stable infinity-category.** -/
theorem isStableCategory_moduleCategory [Algebra ℚ k] : IsStableCategory (moduleCategory R) := by
  have := quasicategory_moduleCategory R
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj) :=
    CoherentNerve.quasicategory_simplicialNerve
  obtain ⟨Z, _⟩ := exists_isEmpty_basis R
  refine isStableCategory_of_iso (moduleNerveIso R)
    (isStableCategory_of_biCartesian ?_ (fun g => ?_) fun f => ?_)
  · exact ⟨_, isZeroVertex_of_isEmpty Z (CoherentNerve.vertexOf Z) rfl⟩
  · obtain ⟨L, N, g', hg⟩ := exists_eq_moduleHom g.edge
    obtain ⟨K, h, hinj, hdeg, hδ, r, hr, hr'⟩ := exists_cylinder g'
    obtain ⟨P, q, e, hq⟩ := exists_cellQuotient h hinj hdeg hδ
    let K' : (semifreeModules R).Obj := K
    let P' : (semifreeModules R).Obj := P
    refine ⟨strictSquare (nullSquare (K := K') (P := P') Z hq.incl_comp_proj),
      isZeroVertex_of_isEmpty Z _ rfl, isPushoutSquare_nullSquare (K := K') (P := P') Z hq,
      isPullbackSquare_nullSquare (K := K') (P := P') Z hq, exists_invertibleEdge ?_⟩
    have hτ := areNaturallyEquivalent_edge (nullSquareHom (K := K') (P := P') Z hq.incl_comp_proj
      (comp_zero : g' ≫ (0 : _ ⟶ toDGModule (Z : SemifreeModule R.1.obj)) = 0) (𝟙 _) r 0
      (hr.trans (Category.id_comp _).symm) (comp_zero.trans comp_zero.symm)) (0, 0) (1, 0)
      (by decide) (by decide)
      (FurtherTheory.SheafColimits.invertsEdge_moduleHom (quasiIsomorphisms_id _))
      (FurtherTheory.SheafColimits.invertsEdge_moduleHom hr')
    rw [strictSquare_app_edge (nullSquare Z (comp_zero :
      g' ≫ (0 : _ ⟶ toDGModule (Z : SemifreeModule R.1.obj)) = 0)) (0, 0) (1, 0),
      squareOfMaps_top] at hτ
    rw [hg]
    exact hτ
  · obtain ⟨N, P, f', hf⟩ := exists_eq_moduleHom f.edge
    obtain ⟨L, K, h, e, hdeg, hδ, q, s, hinj, he, hrange, hqh, hqe, hdege, hs, hsq⟩ :=
      exists_fibreModel f'
    have hq : IsCellQuotient (mapBasis h hdeg hδ) q h e :=
      ⟨hinj, he, hrange, hdeg, hdege, mapBasis_gen h hdeg hδ, hqh, hqe⟩
    let L' : (semifreeModules R).Obj := L
    let K' : (semifreeModules R).Obj := K
    refine ⟨strictSquare (nullSquare (L := L') (K := K') Z hq.incl_comp_proj),
      isZeroVertex_of_isEmpty Z _ rfl, isPushoutSquare_nullSquare (L := L') (K := K') Z hq,
      isPullbackSquare_nullSquare (L := L') (K := K') Z hq, exists_invertibleEdge ?_⟩
    have hτ := areNaturallyEquivalent_edge (nullSquareHom (L₁ := L') (K₁ := K') Z
      (zero_comp : (0 : toDGModule (Z : SemifreeModule R.1.obj) ⟶ _) ≫ f' = 0) hq.incl_comp_proj
      0 s (𝟙 _) (zero_comp.trans zero_comp.symm) ((Category.comp_id _).trans hsq.symm))
      (1, 0) (1, 1) (by decide) (by decide)
      (FurtherTheory.SheafColimits.invertsEdge_moduleHom hs)
      (FurtherTheory.SheafColimits.invertsEdge_moduleHom (quasiIsomorphisms_id _))
    rw [strictSquare_app_edge (nullSquare Z (zero_comp :
      (0 : toDGModule (Z : SemifreeModule R.1.obj) ⟶ _) ≫ f' = 0)) (1, 0) (1, 1),
      squareOfMaps_right] at hτ
    rw [hf]
    exact hτ.symm

end FurtherNotions.PerfectModules
