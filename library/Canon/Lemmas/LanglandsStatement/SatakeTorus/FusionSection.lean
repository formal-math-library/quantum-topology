import Canon.LanglandsStatement.Satake.Fusion.Product
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.PowerCurve
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.DivisorSurjective
import Canon.Lemmas.LanglandsStatement.SatakeTorus.FusionCoefficient
import Canon.Lemmas.LanglandsStatement.SatakeTorus.LoopClass
import Canon.Lemmas.LanglandsStatement.Torus.GraphFrames
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# The fusion sections of the Beilinson–Drinfeld Grassmannian of a torus

For a smooth connected curve `X` and cocharacters `n_i` the products of the powers of the local
equations of the graphs of the tautological point of `X^I` are the frames of a torsor on `X × X^I`
trivialised off the graphs.  Its inverse image over a rational point `z` has at a point `p` the
coefficient `∑_{z_i = p} n_i`.  For two points this gives the section through `a`, `b` and
`a + b`.

## Main results

* `LanglandsStatement.exists_trivialisedTorsor_of_equations`: the torsor of equations.
* `LanglandsStatement.exists_hasCoefficientAt_fibreClass`: the coefficients on the fibres.
* `LanglandsStatement.exists_isFusionSection_add`: fusion sections exist.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace AlgebraicGeometry

/-- Germs of inverse images of sections. -/
theorem germ_appLE_eq_stalkMap {X Y : Scheme.{u}} (f : X ⟶ Y) {O : Y.Opens} {O' : X.Opens}
    (e : O' ≤ f ⁻¹ᵁ O) (y : X) (hy : y ∈ O') (s : Γ(Y, O)) :
    X.presheaf.germ O' y hy (f.appLE O O' e s) =
      f.stalkMap y (Y.presheaf.germ O (f y) (e hy) s) := by
  refine ((Scheme.Hom.germ_stalkMap_apply _ O y (e hy) s).trans ?_).symm
  delta Scheme.Hom.appLE
  rw [CategoryTheory.comp_apply]
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

end AlgebraicGeometry

namespace LanglandsStatement

open AlgebraicGeometry AlgebraicGeometry.BeilinsonDrinfeld

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

section Equations

variable [Module.Finite ℤ M] {Y : Over (Spec (CommRingCat.of k))} [IsIntegral Y.left]
  {I : Type*} [Fintype I]

/-- **The torsor of equations**: functions on a covering that are units on `U` and associated on
overlaps give, for cocharacters `n_i`, a torsor trivialised on `U` with a frame on each open, on
which the trivialisation is the frame times the point with values `∏ φ_i ^ ⟨n_i, χ⟩`. -/
theorem exists_trivialisedTorsor_of_equations (U : Y.left.Opens) [Nonempty U] {C : Type*}
    (V : C → Y.left.Opens) [∀ j, Nonempty (V j)] (hcov : ∀ y, ∃ j, y ∈ V j)
    (φ : ∀ j, I → Γ(Y.left, V j))
    (hunit : ∀ j i y (hy : y ∈ V j ⊓ U), IsUnit (Y.left.presheaf.germ _ y hy.1 (φ j i)))
    (hass : ∀ j j' i y (hy : y ∈ V j ⊓ V j'), Associated
      (Y.left.presheaf.germ _ y hy.1 (φ j i)) (Y.left.presheaf.germ _ y hy.2 (φ j' i)))
    (n : I → (M →+ ℤ)) :
    ∃ (a : TrivialisedTorsor (torusScheme k M) (openInclusion U))
      (σ : ∀ j, Over.mk ((V j).ι ≫ Y.hom) ⟶ a.torsor.tot)
      (g : ∀ j, Over.mk ((V j ⊓ U).ι ≫ Y.hom) ⟶ torusScheme k M),
      (∀ j, σ j ≫ a.torsor.proj = openInclusion (V j)) ∧
      (∀ j, openRestriction (𝟙 Y)
            (show V j ⊓ U ≤ (𝟙 Y : Y ⟶ Y).left ⁻¹ᵁ U from inf_le_right) ≫ a.triv =
          lift (openRestriction (𝟙 Y)
              (show V j ⊓ U ≤ (𝟙 Y : Y ⟶ Y).left ⁻¹ᵁ V j from inf_le_left) ≫ σ j) (g j) ≫
            a.torsor.act) ∧
      ∀ j, ∃ v : I → Γ(Y.left, V j ⊓ U)ˣ,
        (∀ i, (v i : Γ(Y.left, V j ⊓ U)) =
          Y.left.presheaf.map (homOfLE (inf_le_left : V j ⊓ U ≤ V j)).op (φ j i)) ∧
        ∀ χ, characterValue (g j) χ =
          ((∏ i, v i ^ n i χ : Γ(Y.left, V j ⊓ U)ˣ) : Γ(Y.left, V j ⊓ U)) := by
  have hne : ∀ j, Nonempty (V j ⊓ U : Y.left.Opens) := fun j => nonempty_inf (V j) U
  have hU' : ∀ j i, IsUnit (Y.left.presheaf.map
      (homOfLE (inf_le_left : V j ⊓ U ≤ V j)).op (φ j i)) := fun j i =>
    Y.left.toRingedSpace.isUnit_of_isUnit_germ _ _ fun y hy => by
      change IsUnit (Y.left.presheaf.germ (V j ⊓ U) y hy
        (Y.left.presheaf.map (homOfLE (inf_le_left : V j ⊓ U ≤ V j)).op (φ j i)))
      rw [TopCat.Presheaf.germ_res_apply]
      exact hunit j i y hy
  let F : C → I → Y.left.functionFieldˣ := fun j i =>
    Units.map (Y.left.germToFunctionField (V j ⊓ U)).hom.toMonoidHom (hU' j i).unit
  have hF : ∀ j i, (F j i : Y.left.functionField) = Y.left.germToFunctionField (V j) (φ j i) :=
    fun j i => germToFunctionField_res inf_le_left _
  let e : C → (Multiplicative M →* Y.left.functionFieldˣ) := fun j =>
    ∏ i, (zpowersHom _ (F j i)).comp (AddMonoidHom.toMultiplicative (n i))
  have he : ∀ j m, e j m = ∏ i, F j i ^ n i (Multiplicative.toAdd m) := fun j m => by
    simp [e, zpowersHom_apply]
  have hmem : ∀ j j' i, IsRationalUnit (V j ⊓ V j') (F j i * (F j' i)⁻¹) := fun j j' i => by
    refine @fun hn => ?_
    refine isRationalUnit_of_associated
      (Y.left.presheaf.map (homOfLE (inf_le_left : V j ⊓ V j' ≤ V j)).op (φ j i))
      (Y.left.presheaf.map (homOfLE (inf_le_right : V j ⊓ V j' ≤ V j')).op (φ j' i)) ?_
      ((hF j i).trans (germToFunctionField_res inf_le_left _).symm)
      ((hF j' i).trans (germToFunctionField_res inf_le_right _).symm)
    intro y hy
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
    exact hass j j' i y hy
  obtain ⟨P, π, inst, hP, hflat, hsurj, hlfp, β, hβ, σ, hσ, hrat⟩ :=
    SplitTorus.exists_ratTranslation_eq_of_frames (k := k) (M := M) U V
      (fun y => .inr (hcov y)) e
      (fun j m => by
        have := hne j
        rw [he, isRationalUnit_iff_mem_range]
        refine prod_mem fun i _ => Subgroup.zpow_mem _ ?_ _
        exact ⟨(hU' j i).unit, rfl⟩)
      (fun j j' m => by
        have := nonempty_inf (V j) (V j')
        rw [MonoidHom.mul_apply, MonoidHom.inv_apply, he, he, ← Finset.prod_inv_distrib,
          ← Finset.prod_mul_distrib, isRationalUnit_iff_mem_range]
        refine prod_mem fun i _ => ?_
        rw [← inv_zpow, ← mul_zpow]
        exact zpow_mem (isRationalUnit_iff_mem_range.1 (hmem j j' i)) _)
  let a : TrivialisedTorsor (torusScheme k M) (openInclusion U) :=
    { torsor :=
        { tot := P
          proj := π
          action := GrpObj.RightAction.ofPoints RightActObj.act RightActObj.act_one
            RightActObj.act_mul
          act_proj := hP.w
          isPullback := hP
          flat := hflat
          surjective := hsurj
          locallyOfFinitePresentation := hlfp }
      triv := β
      triv_proj := hβ }
  choose g hg hgc using fun j => SplitTorus.exists_ratTranslation_eq hP (hσ j) hβ
    (inf_le_left : V j ⊓ U ≤ V j) (inf_le_right : V j ⊓ U ≤ U)
  have hincl : ∀ {O' O : Y.left.Opens} (h : O' ≤ O),
      (openIncl h : openOver O' ⟶ openOver O) =
        openRestriction (𝟙 Y) (show O' ≤ (𝟙 Y : Y ⟶ Y).left ⁻¹ᵁ O from h) := fun h =>
    hom_ext_openInclusion (by
      rw [openRestriction_comp_inclusion, Category.comp_id]
      exact openIncl_ι h)
  refine ⟨a, σ, g, hσ, fun j => ?_, fun j => ⟨fun i => (hU' j i).unit, fun i => rfl, fun χ => ?_⟩⟩
  · have h := hg j
    rw [hincl, hincl] at h
    exact h.symm
  · apply Y.left.germToFunctionField_injective (V j ⊓ U)
    rw [characterValue_eq_charactersEquiv]
    refine ((congrArg Units.val (DFunLike.congr_fun
      ((hgc j).trans (hrat j)) (Multiplicative.ofAdd χ))).trans ?_)
    rw [he]
    exact congrArg Units.val ((map_prod (Units.map
      (Y.left.germToFunctionField (V j ⊓ U)).hom.toMonoidHom) _ _).trans
        (Finset.prod_congr rfl fun i _ => map_zpow _ _ _)).symm

end Equations

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [SmoothOfRelativeDimension 1 X.hom]
  [IsSeparated X.hom] [ConnectedSpace X.left]

omit [IsSeparated X.hom] [ConnectedSpace X.left] in
/-- Rational points with one image are equal. -/
theorem ratPointImage_injective {p q : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    (h : ratPointImage p = ratPointImage q) : p = q := by
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  exact Over.OverMorphism.ext
    (ext_of_apply_closedPoint_eq X.hom (Over.w p) (Over.w q) h)

variable [Module.Finite ℤ M] [IsIntegral X.left] [IsLocallyNoetherian X.left]
  {I : Type u} [Fintype I]

open scoped Classical in
/-- **Coefficients on the fibres**: a torsor on `X × X^I` trivialised off the graphs of the
tautological point whose inverse image over `z` has coefficient `∑_{z_i = p} n_i` at `p`. -/
theorem exists_hasCoefficientAt_fibreClass (n : I → (M →+ ℤ)) :
    ∃ s : TrivialisedTorsor.Class (torusScheme k M)
        (openInclusion (offGraphs (𝟙 (power X I)))),
      ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I,
        ∃ r, TrivialisedTorsor.toClass r = fibreClass s z ∧
          ∀ p, HasCoefficientAt r (ratPointImage p) (∑ i, if coord z i = p then n i else 0) := by
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : IsIntegral (X ⊗ X).left := ClassicalLanglands.CurveBridge.isIntegral_square X.hom
  have : IsIntegral (X ⊗ power X I).left := isIntegral_tensor_power
  let U := offGraphs (𝟙 (power X I))
  have : Nonempty U := nonempty_offGraphs_id.to_subtype
  obtain ⟨W, t, C, V, _, c, hV, hcov, hunit, hass, hslice⟩ :=
    exists_graph_equations (𝟙 (power X I))
  obtain ⟨a, σ, g, hσ, hact, hval⟩ := exists_trivialisedTorsor_of_equations (k := k) U V hcov
    (fun j i => (X ◁ coord (𝟙 (power X I)) i).left.appLE (W (c j i)) (V j) (hV j i) (t (c j i)))
    (fun j i y hy => hunit j i y hy.1 ((mem_offGraphs_iff_forall _ y).1 hy.2 i)) hass n
  refine ⟨a.toClass, fun z => ?_⟩
  let f : X ⟶ X ⊗ power X I := lift (𝟙 X) (toUnit X ≫ z)
  refine ⟨a.pullback f (openRestriction f (le_refl (f.left ⁻¹ᵁ U)))
    (openRestriction_comp_inclusion f _), rfl, fun p => ?_⟩
  let w : (𝟙_ (Over (Spec (CommRingCat.of k)))).left := IsLocalRing.closedPoint k
  obtain ⟨j, hj⟩ := hcov (f.left (ratPointImage p))
  have hf : ∀ i, f ≫ (X ◁ coord (𝟙 (power X I)) i) = slice (coord z i) := fun i => by
    apply CartesianMonoidalCategory.hom_ext
    · simp [f, slice]
    · simp only [f, slice, Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd]
      rw [← coord_comp, Category.comp_id]
  have hfp : ∀ i, (X ◁ coord (𝟙 (power X I)) i).left (f.left (ratPointImage p)) =
      (slice (coord z i)).left (ratPointImage p) := fun i =>
    congrArg (fun ψ : X ⟶ X ⊗ X => ψ.left (ratPointImage p)) (hf i)
  have hη : genericPoint X.left ∈ f.left ⁻¹ᵁ U := by
    refine (mem_preimage_slice_offGraphs_iff z w).2 fun i hi => ?_
    have := ClassicalLanglands.CurveBridge.nontrivial_space X.hom
    obtain ⟨y, hy⟩ := exists_ne (genericPoint X.left)
    refine hy (Set.mem_singleton_iff.1 ?_)
    have hcl : IsClosed ({genericPoint X.left} : Set X.left) :=
      hi ▸ isClosed_singleton_ratPointImage (coord z i)
    rw [← hcl.closure_eq, genericPoint_spec X.left]
    trivial
  have : Nonempty (f.left ⁻¹ᵁ V j : X.left.Opens) := ⟨⟨_, hj⟩⟩
  have : Nonempty (f.left ⁻¹ᵁ U : X.left.Opens) := ⟨⟨_, hη⟩⟩
  have := nonempty_inf (f.left ⁻¹ᵁ V j) (f.left ⁻¹ᵁ U)
  refine hasCoefficientAt_pullback a f le_rfl le_rfl (σ j) (hσ j) (g j) (hact j) hj _ fun χ => ?_
  obtain ⟨v, hv, hχ⟩ := hval j
  let ρ := f.left.appLE (V j ⊓ U) (f.left ⁻¹ᵁ V j ⊓ f.left ⁻¹ᵁ U) le_rfl
  have hmap : ρ ((∏ i, v i ^ n i χ : Γ((X ⊗ power X I).left, V j ⊓ U)ˣ) :
        Γ((X ⊗ power X I).left, V j ⊓ U)) =
      ((∏ i, Units.map ρ.hom.toMonoidHom (v i) ^ n i χ : Γ(X.left, _)ˣ) : Γ(X.left, _)) :=
    congrArg Units.val ((map_prod (Units.map ρ.hom.toMonoidHom) _ _).trans
      (Finset.prod_congr rfl fun i _ => map_zpow _ _ _))
  rw [hχ, hmap]
  rw [ord_germToFunctionField_prod_zpow, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hres : (Units.map ρ.hom.toMonoidHom (v i) : Γ(X.left, _)) =
      X.left.presheaf.map (homOfLE (inf_le_left :
          f.left ⁻¹ᵁ V j ⊓ f.left ⁻¹ᵁ U ≤ f.left ⁻¹ᵁ V j)).op
        (f.left.appLE (V j) (f.left ⁻¹ᵁ V j) le_rfl
          ((X ◁ coord (𝟙 (power X I)) i).left.appLE _ _ (hV j i) (t (c j i)))) := by
    rw [Units.coe_map]
    change ρ (v i : Γ((X ⊗ power X I).left, V j ⊓ U)) = _
    rw [hv]
    exact congrArg
      (fun ψ : Γ((X ⊗ power X I).left, V j) ⟶ Γ(X.left, f.left ⁻¹ᵁ V j ⊓ f.left ⁻¹ᵁ U) =>
        ψ ((X ◁ coord (𝟙 (power X I)) i).left.appLE _ _ (hV j i) (t (c j i))))
      ((Scheme.Hom.map_appLE f.left
          (le_rfl : f.left ⁻¹ᵁ V j ⊓ f.left ⁻¹ᵁ U ≤ f.left ⁻¹ᵁ (V j ⊓ U))
          (homOfLE (inf_le_left : V j ⊓ U ≤ V j)).op).trans
        (Scheme.Hom.appLE_map f.left (le_rfl : f.left ⁻¹ᵁ V j ≤ f.left ⁻¹ᵁ V j)
          (homOfLE (inf_le_left : f.left ⁻¹ᵁ V j ⊓ f.left ⁻¹ᵁ U ≤ f.left ⁻¹ᵁ V j)).op).symm)
  rw [hres, germToFunctionField_res]
  have hj' : ratPointImage p ∈ f.left ⁻¹ᵁ V j := hj
  have hgerm : ∀ (hy : (slice (coord z i)).left (ratPointImage p) ∈ W (c j i)),
      X.left.presheaf.germ (f.left ⁻¹ᵁ V j) (ratPointImage p) hj'
        (f.left.appLE (V j) (f.left ⁻¹ᵁ V j) le_rfl
          ((X ◁ coord (𝟙 (power X I)) i).left.appLE _ _ (hV j i) (t (c j i)))) =
      (slice (coord z i)).left.stalkMap (ratPointImage p)
        ((X ⊗ X).left.presheaf.germ _ _ hy (t (c j i))) := by
    intro hy
    have key : ∀ (ψ : X ⟶ X ⊗ X), ψ = slice (coord z i) →
        ∀ (e : f.left ⁻¹ᵁ V j ≤ ψ.left ⁻¹ᵁ W (c j i)),
          X.left.presheaf.germ (f.left ⁻¹ᵁ V j) (ratPointImage p) hj'
            (ψ.left.appLE (W (c j i)) _ e (t (c j i))) =
          (slice (coord z i)).left.stalkMap (ratPointImage p)
            ((X ⊗ X).left.presheaf.germ _ _ hy (t (c j i))) := by
      rintro _ rfl e
      exact germ_appLE_eq_stalkMap _ e _ hj' _
    refine Eq.trans ?_ (key _ (hf i) (fun r hr => hV j i hr))
    exact congrArg (fun ψ : Γ((X ⊗ X).left, W (c j i)) ⟶ Γ(X.left, f.left ⁻¹ᵁ V j) =>
        X.left.presheaf.germ (f.left ⁻¹ᵁ V j) (ratPointImage p) hj' (ψ (t (c j i))))
      (Scheme.Hom.appLE_comp_appLE f.left (X ◁ coord (𝟙 (power X I)) i).left _ _ _ (hV j i) le_rfl)
  by_cases hi : coord z i = p
  · subst hi
    have := ClassicalLanglands.CurveBridge.isDiscreteValuationRing_stalk X.hom
      (isClosed_singleton_ratPointImage (coord z i))
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible
      (X.left.presheaf.stalk (ratPointImage (coord z i)))
    have hy : (slice (coord z i)).left (ratPointImage (coord z i)) ∈ W (c j i) :=
      hfp i ▸ hV j i hj
    rw [if_pos rfl, ord_germToFunctionField_of_irreducible hj', mul_one]
    rw [hgerm hy]
    exact (hslice (c j i) (coord z i) w hy hϖ).irreducible_iff.2 hϖ
  · rw [if_neg hi, AddMonoidHom.zero_apply, ord_germToFunctionField_of_isUnit hj', mul_zero]
    have hoff : (X ◁ coord (𝟙 (power X I)) i).left (f.left (ratPointImage p)) ∈
        diagonalComplement X := by
      rw [hfp i]
      exact slice_notMem_range_diagonal (coord z i) w fun h => hi (ratPointImage_injective h.symm)
    rw [germ_appLE_eq_stalkMap _ _ _ hj']
    exact (hunit j i _ hj hoff).map _

omit [IsIntegral X.left] [IsLocallyNoetherian X.left] in
variable (X) in
/-- **Fusion sections exist**: the Beilinson–Drinfeld Grassmannian of a torus over the square of a
curve has a section through any two points, which on the diagonal goes through their sum. -/
theorem exists_isFusionSection_add [Module.Free ℤ M] (a b : TorusGrassmannianPoints k M) :
    ∃ s, IsFusionSection (X := X) a b s ∧
      ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X (ULift.{u} Bool),
        coord z ⟨false⟩ = coord z ⟨true⟩ →
          ∃ r, TrivialisedTorsor.toClass r = fibreClass s z ∧
            HasLoopClassAt r (coord z ⟨false⟩) (a + b) := by
  classical
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connectedSpace X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  obtain ⟨l, rfl⟩ := (cocharacterEquiv k M).surjective a
  obtain ⟨m, rfl⟩ := (cocharacterEquiv k M).surjective b
  obtain ⟨s, hs⟩ := exists_hasCoefficientAt_fibreClass (X := X)
    fun i : ULift.{u} Bool => if i.down then -m else -l
  have hclass : ∀ {z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X (ULift.{u} Bool)}
      {r : TrivialisedTorsor (torusScheme k M) (openInclusion
        ((lift (𝟙 X) (toUnit X ≫ z)).left ⁻¹ᵁ offGraphs (𝟙 (power X (ULift.{u} Bool)))))},
      (∀ p, HasCoefficientAt r (ratPointImage p)
      (∑ i : ULift.{u} Bool, if coord z i = p then (if i.down then -m else -l) else 0)) →
        ∀ p (l' : M →+ ℤ),
      (∑ i : ULift.{u} Bool, if coord z i = p then (if i.down then -m else -l) else 0) = -l' →
        HasLoopClassAt r p (cocharacterEquiv k M l') := fun hcoef p l' h => by
    have := hasLoopClassAt_of_hasCoefficientAt_of_smooth (hcoef p)
    rwa [h, neg_neg] at this
  have hsum : ∀ (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X (ULift.{u} Bool)) p,
      (∑ i : ULift.{u} Bool, if coord z i = p then (if i.down then -m else -l) else 0) =
      (if coord z ⟨true⟩ = p then -m else 0) + if coord z ⟨false⟩ = p then -l else 0 := fun z p => by
    rw [show (Finset.univ : Finset (ULift.{u} Bool)) = {⟨true⟩, ⟨false⟩} by
      ext ⟨i⟩; cases i <;> simp, Finset.sum_pair (by simp)]
    simp
  refine ⟨s, fun z hne => ?_, fun z heq => ?_⟩ <;> obtain ⟨r, hr, hcoef⟩ := hs z
  · refine ⟨r, hr, hclass hcoef _ l ?_, hclass hcoef _ m ?_⟩
    · simp [hsum, Ne.symm hne]
    · simp [hsum, hne]
  · refine ⟨r, hr, ?_⟩
    rw [← map_add]
    refine hclass hcoef _ (l + m) ?_
    simp [hsum, heq, add_comm]

omit [IsIntegral X.left] [IsLocallyNoetherian X.left] in
variable (X) in
/-- There is a section through any two points. -/
theorem exists_isFusionSection [Module.Free ℤ M] (a b : TorusGrassmannianPoints k M) :
    ∃ s, IsFusionSection (X := X) a b s :=
  (exists_isFusionSection_add X a b).imp fun _ h => h.1

end LanglandsStatement
