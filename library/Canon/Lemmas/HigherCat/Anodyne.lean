import Canon.Lemmas.HigherCat.HomotopyClass
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Anodyne extensions and homotopy classes of maps

An anodyne extension `f : X ⟶ Y` of simplicial sets induces, for every Kan complex `W`, a
bijection `[Y, W] → [X, W]` between sets of homotopy classes of maps
(`HigherCat.HomotopyClass.precomp_bijective_of_anodyneExtensions`): maps into `W` extend along
`f`, and so do homotopies, because the restriction map `W^Y ⟶ W^X` lifts against the inclusion
`∂Δ[1] ⟶ Δ[1]`.

Such a map need not have a homotopy inverse. The boundary `∂Δ[2]` is rigid: a map
`∂Δ[2] ⟶ ∂Δ[2]` in the homotopy class of the identity is the identity
(`HigherCat.boundaryTwo_eq_id_of_homotopyClass_eq`). Gluing a `2`-simplex to `∂Δ[2]` along the
horn `Λ[2, 1]` is an anodyne extension `∂Δ[2] ⟶ pushout Λ[2, 1].ι hornBoundaryIncl`, and no map
back is a left inverse of it, even up to homotopy
(`HigherCat.not_exists_homotopyClass_inr_comp_eq`): the glued simplex would have to go to a
`2`-simplex of `∂Δ[2]` with the three vertices `0`, `1`, `2`.

The file starts with maps out of `∂Δ[1]`, which consists of the two vertices of `Δ[1]`; it also
records that a simplicial set without vertices is a Kan complex and that maps into standard
simplices are determined by their values on vertices.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HomotopicalAlgebra Limits Opposite SSet.modelCategoryQuillen

namespace HigherCat

variable {X Y W Z K : SSet.{u}}

/-! ### Maps out of the boundary of the standard 1-simplex -/

/-- A simplex of `∂Δ[1]` is a constant map to `Fin 2`: it is not surjective. -/
theorem boundaryOne_asOrderHom_eq {n : SimplexCategoryᵒᵖ} (s : (∂Δ[1] : SSet.{u}).obj n)
    (a b : Fin (n.unop.len + 1)) :
    SSet.stdSimplex.asOrderHom s.1 a = SSet.stdSimplex.asOrderHom s.1 b := by
  by_contra hab
  refine s.2 (fun c => ?_)
  have h2 : ∀ x y z : Fin 2, x ≠ y → z = x ∨ z = y := by decide
  rcases h2 _ _ c hab with h | h
  · exact ⟨a, h.symm⟩
  · exact ⟨b, h.symm⟩

/-- The map `∂Δ[1] ⟶ Z` that is constant with value `z₀` on the simplices at the vertex `0` and
constant with value `z₁` on the simplices at the vertex `1`. -/
noncomputable def boundaryOneDesc (z₀ z₁ : Z _⦋0⦌) : (∂Δ[1] : SSet.{u}) ⟶ Z where
  app n := ↾fun s => if SSet.stdSimplex.asOrderHom s.1 0 = 0 then
    (SSet.const z₀ : (∂Δ[1] : SSet.{u}) ⟶ Z).app n s
    else (SSet.const z₁ : (∂Δ[1] : SSet.{u}) ⟶ Z).app n s
  naturality n m θ := by
    ext s
    have hc : SSet.stdSimplex.asOrderHom ((∂Δ[1] : SSet.{u}).map θ s).1 0 =
        SSet.stdSimplex.asOrderHom s.1 0 :=
      boundaryOne_asOrderHom_eq s _ _
    have h₀ := NatTrans.naturality_apply (SSet.const z₀ : (∂Δ[1] : SSet.{u}) ⟶ Z) θ s
    have h₁ := NatTrans.naturality_apply (SSet.const z₁ : (∂Δ[1] : SSet.{u}) ⟶ Z) θ s
    simp only [TypeCat.Fun.toFun_apply, types_comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
    by_cases h : SSet.stdSimplex.asOrderHom s.1 0 = 0
    · rw [if_pos (hc.trans h), if_pos h]
      exact h₀
    · rw [if_neg (fun h' => h (hc.symm.trans h')), if_neg h]
      exact h₁

/-- The map `boundaryOneDesc z₀ z₁` sends the vertex `0` of `∂Δ[1]` to `z₀`. -/
theorem boundary_ι_one_comp_boundaryOneDesc (z₀ z₁ : Z _⦋0⦌) :
    SSet.boundary.ι (1 : Fin 2) ≫ boundaryOneDesc z₀ z₁ = SSet.const z₀ := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
  have hc : SSet.stdSimplex.asOrderHom
      (SSet.yonedaEquiv (SSet.boundary.ι.{u} (1 : Fin 2))).1 0 = 0 := by decide
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by decide
  simp [boundaryOneDesc, hc, h]

/-- The map `boundaryOneDesc z₀ z₁` sends the vertex `1` of `∂Δ[1]` to `z₁`. -/
theorem boundary_ι_zero_comp_boundaryOneDesc (z₀ z₁ : Z _⦋0⦌) :
    SSet.boundary.ι (0 : Fin 2) ≫ boundaryOneDesc z₀ z₁ = SSet.const z₁ := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
  have hc : SSet.stdSimplex.asOrderHom
      (SSet.yonedaEquiv (SSet.boundary.ι.{u} (0 : Fin 2))).1 0 ≠ 0 := by decide
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by decide
  simp [boundaryOneDesc, hc, h]

/-! ### Anodyne extensions induce bijections on homotopy classes of maps into Kan complexes -/

/-- For an anodyne extension `f : X ⟶ Y` and a Kan complex `W`, the restriction map
`W^Y ⟶ W^X` has the right lifting property with respect to every monomorphism. -/
theorem hasLiftingProperty_pre_app_of_anodyneExtensions {A B : SSet.{u}} (j : A ⟶ B) [Mono j]
    {f : X ⟶ Y} (hf : SSet.anodyneExtensions f) (W : SSet.{u}) [SSet.KanComplex W] :
    HasLiftingProperty j ((MonoidalClosed.pre f).app W) := by
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) f j
  let sq₁₃ := Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom f (terminal.from W)
    terminalIsTerminal
  have h : HasLiftingProperty sq₁₂.ι (terminal.from W) :=
    SSet.anodyneExtensions_pushoutObjObjι' sq₁₂ hf _
      ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  exact (internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂ sq₁₃).1 h

/-- A map from the source of an anodyne extension into a Kan complex extends along it. -/
theorem exists_extension_of_anodyneExtensions {f : X ⟶ Y} (hf : SSet.anodyneExtensions f)
    [SSet.KanComplex W] (k : X ⟶ W) : ∃ g : Y ⟶ W, f ≫ g = k := by
  have h : HasLiftingProperty f (terminal.from W) :=
    hf _ ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  have sq : CommSq k f (terminal.from W) (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- Two maps into a Kan complex whose restrictions along an anodyne extension are homotopic
are homotopic. -/
theorem nonempty_homotopy_of_anodyneExtensions {f : X ⟶ Y} (hf : SSet.anodyneExtensions f)
    [SSet.KanComplex W] {g g' : Y ⟶ W} (H : SSet.Homotopy (f ≫ g) (f ≫ g')) :
    Nonempty (SSet.Homotopy g g') := by
  have : HasLiftingProperty (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
      ((MonoidalClosed.pre f).app W) :=
    hasLiftingProperty_pre_app_of_anodyneExtensions _ hf W
  -- the two maps as points of the internal hom
  let c : Δ[0] ⟶ (ihom Y).obj W := curry (fst Y Δ[0] ≫ g)
  let c' : Δ[0] ⟶ (ihom Y).obj W := curry (fst Y Δ[0] ≫ g')
  let top : (∂Δ[1] : SSet.{u}) ⟶ (ihom Y).obj W :=
    boundaryOneDesc (SSet.yonedaEquiv c) (SSet.yonedaEquiv c')
  have htop₁ : SSet.boundary.ι (1 : Fin 2) ≫ top = c := by
    rw [boundary_ι_one_comp_boundaryOneDesc, ← SSet.yonedaEquiv_symm_zero,
      Equiv.symm_apply_apply]
  have htop₀ : SSet.boundary.ι (0 : Fin 2) ≫ top = c' := by
    rw [boundary_ι_zero_comp_boundaryOneDesc, ← SSet.yonedaEquiv_symm_zero,
      Equiv.symm_apply_apply]
  -- restriction of the cylinder to its two ends
  have hδ₁ : ∀ (K : SSet.{u}), K ◁ SSet.stdSimplex.δ (1 : Fin 2) = fst K Δ[0] ≫ SSet.ι₀ := by
    intro K
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    rw [whiskerLeft_snd, Category.assoc, SSet.ι₀_snd, SSet.stdSimplex.δ_one_eq_const,
      SSet.comp_const, SSet.comp_const]
  have hδ₀ : ∀ (K : SSet.{u}), K ◁ SSet.stdSimplex.δ (0 : Fin 2) = fst K Δ[0] ≫ SSet.ι₁ := by
    intro K
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    rw [whiskerLeft_snd, Category.assoc, SSet.ι₁_snd, SSet.stdSimplex.δ_zero_eq_const,
      SSet.comp_const, SSet.comp_const]
  have sq : CommSq top (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ((MonoidalClosed.pre f).app W)
      (curry H.h) := by
    refine ⟨SSet.boundary.hom_ext (fun i => ?_)⟩
    fin_cases i
    · change SSet.boundary.ι (0 : Fin 2) ≫ top ≫ _ = SSet.boundary.ι (0 : Fin 2) ≫ _ ≫ _
      rw [reassoc_of% htop₀, SSet.boundary.ι_ι_assoc, curry_pre_app, ← curry_natural_left,
        hδ₀, Category.assoc, H.h₁]
      congr 1
    · change SSet.boundary.ι (1 : Fin 2) ≫ top ≫ _ = SSet.boundary.ι (1 : Fin 2) ≫ _ ≫ _
      rw [reassoc_of% htop₁, SSet.boundary.ι_ι_assoc, curry_pre_app, ← curry_natural_left,
        hδ₁, Category.assoc, H.h₀]
      congr 1
  have hin : ∀ (K : SSet.{u}), (SSet.ι₀ : K ⟶ K ⊗ Δ[1]) =
      lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) ≫ K ◁ SSet.stdSimplex.δ (1 : Fin 2) := by
    intro K
    rw [hδ₁, lift_fst_assoc, Category.id_comp]
  have hin' : ∀ (K : SSet.{u}), (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) =
      lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) ≫ K ◁ SSet.stdSimplex.δ (0 : Fin 2) := by
    intro K
    rw [hδ₀, lift_fst_assoc, Category.id_comp]
  refine ⟨{ h := uncurry sq.lift, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
  · change SSet.ι₀ ≫ uncurry sq.lift = g
    rw [hin, Category.assoc, ← uncurry_natural_left, ← SSet.boundary.ι_ι, Category.assoc,
      sq.fac_left, htop₁, uncurry_curry, lift_fst_assoc, Category.id_comp]
  · change SSet.ι₁ ≫ uncurry sq.lift = g'
    rw [hin', Category.assoc, ← uncurry_natural_left, ← SSet.boundary.ι_ι, Category.assoc,
      sq.fac_left, htop₀, uncurry_curry, lift_fst_assoc, Category.id_comp]
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- Precomposition with an anodyne extension is a bijection on homotopy classes of maps into a
Kan complex. -/
theorem HomotopyClass.precomp_bijective_of_anodyneExtensions {f : X ⟶ Y}
    (hf : SSet.anodyneExtensions f) (W : SSet.{u}) [SSet.KanComplex W] :
    Function.Bijective (HomotopyClass.precomp f W) := by
  -- extensions of homotopic maps are homotopic, so extension is well defined on classes
  have key : ∀ (k k' : X ⟶ W), Nonempty (SSet.Homotopy k k') → ∀ (g g' : Y ⟶ W),
      f ≫ g = k → f ≫ g' = k' → HomotopyClass.mk g = HomotopyClass.mk g' := by
    rintro k k' ⟨H⟩ g g' rfl rfl
    obtain ⟨G⟩ := nonempty_homotopy_of_anodyneExtensions hf H
    exact HomotopyClass.mk_eq_of_homotopy G
  let ext : (X ⟶ W) → (Y ⟶ W) := fun k => (exists_extension_of_anodyneExtensions hf k).choose
  have hext : ∀ k, f ≫ ext k = k :=
    fun k => (exists_extension_of_anodyneExtensions hf k).choose_spec
  let s : HomotopyClass X W → HomotopyClass Y W :=
    Quot.lift (fun k => HomotopyClass.mk (ext k))
      (fun k k' h => key k k' h _ _ (hext k) (hext k'))
  refine Function.bijective_iff_has_inverse.2 ⟨s, ?_, ?_⟩
  · intro c
    obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
    exact key (f ≫ g) (f ≫ g) ⟨SSet.RelativeMorphism.Homotopy.refl _⟩ _ _ (hext _) rfl
  · intro c
    obtain ⟨k, rfl⟩ := HomotopyClass.mk_surjective c
    change HomotopyClass.mk (f ≫ ext k) = HomotopyClass.mk k
    rw [hext]

/-! ### Simplicial sets without vertices -/

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- A simplicial set without vertices is a Kan complex: no horn maps to it. -/
theorem kanComplex_of_isEmpty (W : SSet.{u}) [IsEmpty (W _⦋0⦌)] : SSet.KanComplex W := by
  rw [SSet.KanComplex, isFibrant_iff, fibration_iff]
  intro A B i hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  constructor
  intro f g sq
  obtain ⟨j, hj⟩ := exists_ne i
  exact isEmptyElim (W.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
    (f.app _ (SSet.horn.face i j hj)))

/-- The empty subcomplex has no vertices. -/
instance isEmpty_bot_obj (Z : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    IsEmpty (((⊥ : Z.Subcomplex) : SSet.{u}).obj n) :=
  ⟨fun x => by simpa using x.2⟩

/-! ### Maps into standard simplices -/

/-- The value of a map into a standard simplex on a simplex `x`, at the index `i`, is its value
on the `i`-th vertex of `x`. -/
theorem stdSimplex_app_apply {n m : ℕ} (φ : K ⟶ Δ[n]) (x : K _⦋m⦌) (i : Fin (m + 1)) :
    (φ.app _ x) i = (φ.app _ (K.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op x)) 0 := by
  have h := NatTrans.naturality_apply φ (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op x
  rw [h]
  rfl

/-- A map into a standard simplex is determined by its values on vertices. -/
theorem stdSimplex_hom_ext {n : ℕ} {φ ψ : K ⟶ Δ[n]}
    (h : ∀ x : K _⦋0⦌, φ.app _ x = ψ.app _ x) : φ = ψ := by
  ext ⟨m⟩ x
  induction m using SimplexCategory.rec with | _ m => ?_
  apply SSet.stdSimplex.ext
  intro i
  exact (stdSimplex_app_apply φ x i).trans ((congrArg (fun y : (Δ[n] : SSet.{u}) _⦋0⦌ => y 0)
    (h _)).trans (stdSimplex_app_apply ψ x i).symm)

/-! ### The boundary of the standard 2-simplex is rigid -/

/-- The simplex of `∂Δ[2]` with vertices `f 0 ≤ … ≤ f m`, for a monotone map `f` to `Fin 3` that
is not surjective. -/
def boundaryTwoSimplex {m : ℕ} (f : Fin (m + 1) →o Fin 3) (hf : ¬ Function.Surjective f) :
    (∂Δ[2] : SSet.{u}) _⦋m⦌ :=
  ⟨SSet.stdSimplex.objMk f, hf⟩

/-- A constant map from a point to `Fin 3` is not surjective. -/
theorem not_surjective_const_fin_three (a : Fin 3) :
    ¬ Function.Surjective (OrderHom.const (Fin 1) a) := fun h => by
  have := Fintype.card_le_of_surjective _ h
  simp at this

/-- The vertex `a` of `∂Δ[2]`. -/
def boundaryTwoVertex (a : Fin 3) : (∂Δ[2] : SSet.{u}) _⦋0⦌ :=
  boundaryTwoSimplex (OrderHom.const (Fin 1) a) (not_surjective_const_fin_three a)

/-- Every vertex of `∂Δ[2]` is one of the three vertices `boundaryTwoVertex a`. -/
theorem boundaryTwoVertex_surjective (x : (∂Δ[2] : SSet.{u}) _⦋0⦌) :
    ∃ a, boundaryTwoVertex a = x := by
  refine ⟨x.1 0, Subtype.ext (SSet.stdSimplex.ext _ _ (fun i => ?_))⟩
  fin_cases i
  rfl

/-- The value at the index `i` of the image of a simplex of `∂Δ[2] ⊗ Δ[1]` under a map to
`∂Δ[2]` is the image of its `i`-th vertex. -/
theorem boundaryTwo_app_apply (h : (∂Δ[2] ⊗ Δ[1] : SSet.{u}) ⟶ ∂Δ[2]) {m : ℕ}
    (f : Fin (m + 1) →o Fin 3) (hf : ¬ Function.Surjective f) (g : Fin (m + 1) →o Fin 2)
    (i : Fin (m + 1)) :
    (h.app _ (boundaryTwoSimplex f hf, SSet.stdSimplex.objMk g)).1 i =
      (h.app _ (boundaryTwoVertex (f i),
        SSet.stdSimplex.objMk (OrderHom.const (Fin 1) (g i)))).1 0 :=
  stdSimplex_app_apply (h ≫ (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι)
    (boundaryTwoSimplex f hf, SSet.stdSimplex.objMk g) i

/-- A `2`-simplex of `∂Δ[2]` is a monotone map `Fin 3 → Fin 3` other than the identity. -/
theorem boundaryTwo_simplex_two (s : (∂Δ[2] : SSet.{u}) _⦋2⦌) :
    s.1 0 ≤ s.1 1 ∧ s.1 1 ≤ s.1 2 ∧ ¬ (s.1 0 = 0 ∧ s.1 1 = 1 ∧ s.1 2 = 2) := by
  refine ⟨SSet.stdSimplex.monotone_apply s.1 (by decide),
    SSet.stdSimplex.monotone_apply s.1 (by decide), fun ⟨h0, h1, h2⟩ => s.2 (fun j => ?_)⟩
  fin_cases j
  · exact ⟨0, h0⟩
  · exact ⟨1, h1⟩
  · exact ⟨2, h2⟩

/-- A triple `p ≤ q ≤ r` is a monotone map out of `Fin 3`. -/
theorem monotone_vecCons_three {n : ℕ} (p q r : Fin n) (hpq : p ≤ q) (hqr : q ≤ r) :
    Monotone ![p, q, r] := by
  rw [Fin.monotone_iff_le_succ]
  intro i
  fin_cases i
  · exact hpq
  · exact hqr

/-- The two triangles of the prism over the edge from `a` to `b` of `∂Δ[2]`: under a map
`∂Δ[2] ⊗ Δ[1] ⟶ ∂Δ[2]` taking the value `v c e` at the vertex `c` and the time `e`, the triples
`(v a 0, v a 1, v b 1)` and `(v a 0, v b 0, v b 1)` are `2`-simplices of `∂Δ[2]`. -/
theorem boundaryTwo_prism (h : (∂Δ[2] ⊗ Δ[1] : SSet.{u}) ⟶ ∂Δ[2]) (a b : Fin 3) (hab : a < b) :
    let v : Fin 3 → Fin 2 → Fin 3 := fun c e => (h.app _ (boundaryTwoVertex c,
      SSet.stdSimplex.objMk (OrderHom.const (Fin 1) e))).1 0
    (v a 0 ≤ v a 1 ∧ v a 1 ≤ v b 1 ∧ ¬ (v a 0 = 0 ∧ v a 1 = 1 ∧ v b 1 = 2)) ∧
    (v a 0 ≤ v b 0 ∧ v b 0 ≤ v b 1 ∧ ¬ (v a 0 = 0 ∧ v b 0 = 1 ∧ v b 1 = 2)) := by
  intro v
  have hs₁ : ¬ Function.Surjective ![a, a, b] := by
    revert a b; decide
  have hs₂ : ¬ Function.Surjective ![a, b, b] := by
    revert a b; decide
  constructor
  · have key := boundaryTwo_simplex_two (h.app _
      (boundaryTwoSimplex ⟨![a, a, b], monotone_vecCons_three a a b le_rfl hab.le⟩ hs₁,
        SSet.stdSimplex.objMk ⟨![0, 1, 1],
          monotone_vecCons_three 0 1 1 (by decide) (by decide)⟩))
    rw [boundaryTwo_app_apply, boundaryTwo_app_apply, boundaryTwo_app_apply] at key
    exact key
  · have key := boundaryTwo_simplex_two (h.app _
      (boundaryTwoSimplex ⟨![a, b, b], monotone_vecCons_three a b b hab.le le_rfl⟩ hs₂,
        SSet.stdSimplex.objMk ⟨![0, 0, 1],
          monotone_vecCons_three 0 0 1 (by decide) (by decide)⟩))
    rw [boundaryTwo_app_apply, boundaryTwo_app_apply, boundaryTwo_app_apply] at key
    exact key

/-- The finite check behind the rigidity of `∂Δ[2]`: if the six triangles of the prism over
`∂Δ[2]` go to `2`-simplices of `∂Δ[2]`, then the vertex map at time `0` is the identity exactly
when the vertex map at time `1` is. -/
theorem boundaryTwo_rigid_aux (x0 x1 x2 y0 y1 y2 : Fin 3)
    (h₁ : (x0 ≤ y0 ∧ y0 ≤ y1 ∧ ¬ (x0 = 0 ∧ y0 = 1 ∧ y1 = 2)) ∧
      (x0 ≤ x1 ∧ x1 ≤ y1 ∧ ¬ (x0 = 0 ∧ x1 = 1 ∧ y1 = 2)))
    (h₂ : (x0 ≤ y0 ∧ y0 ≤ y2 ∧ ¬ (x0 = 0 ∧ y0 = 1 ∧ y2 = 2)) ∧
      (x0 ≤ x2 ∧ x2 ≤ y2 ∧ ¬ (x0 = 0 ∧ x2 = 1 ∧ y2 = 2)))
    (h₃ : (x1 ≤ y1 ∧ y1 ≤ y2 ∧ ¬ (x1 = 0 ∧ y1 = 1 ∧ y2 = 2)) ∧
      (x1 ≤ x2 ∧ x2 ≤ y2 ∧ ¬ (x1 = 0 ∧ x2 = 1 ∧ y2 = 2))) :
    (x0 = 0 ∧ x1 = 1 ∧ x2 = 2) ↔ (y0 = 0 ∧ y1 = 1 ∧ y2 = 2) := by
  simp only [Fin.le_def, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two] at h₁ h₂ h₃ ⊢
  omega

/-- A map `∂Δ[2] ⟶ ∂Δ[2]` is the identity exactly when it fixes the three vertices. -/
theorem boundaryTwo_hom_eq_id_iff (φ : (∂Δ[2] : SSet.{u}) ⟶ ∂Δ[2]) :
    φ = 𝟙 _ ↔ (φ.app _ (boundaryTwoVertex 0)).1 0 = 0 ∧
      (φ.app _ (boundaryTwoVertex 1)).1 0 = 1 ∧ (φ.app _ (boundaryTwoVertex 2)).1 0 = 2 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    rw [← cancel_mono (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι]
    refine stdSimplex_hom_ext (fun x => ?_)
    obtain ⟨a, rfl⟩ := boundaryTwoVertex_surjective x
    refine SSet.stdSimplex.ext _ _ (fun i => ?_)
    fin_cases i
    fin_cases a
    · exact h0
    · exact h1
    · exact h2

/-- The end of a vertex of the cylinder at time `0`. -/
theorem ι₀_app_vertex (x : K _⦋0⦌) :
    (SSet.ι₀ : K ⟶ K ⊗ Δ[1]).app _ x =
      (x, SSet.stdSimplex.objMk (OrderHom.const (Fin 1) (0 : Fin 2))) :=
  Prod.ext rfl (SSet.stdSimplex.ext _ _ (fun i => by fin_cases i; rfl))

/-- The end of a vertex of the cylinder at time `1`. -/
theorem ι₁_app_vertex (x : K _⦋0⦌) :
    (SSet.ι₁ : K ⟶ K ⊗ Δ[1]).app _ x =
      (x, SSet.stdSimplex.objMk (OrderHom.const (Fin 1) (1 : Fin 2))) :=
  Prod.ext rfl (SSet.stdSimplex.ext _ _ (fun i => by fin_cases i; rfl))

/-- Of two homotopic maps `∂Δ[2] ⟶ ∂Δ[2]`, one is the identity exactly when the other is. -/
theorem boundaryTwo_eq_id_iff_of_homotopy {φ ψ : (∂Δ[2] : SSet.{u}) ⟶ ∂Δ[2]}
    (H : SSet.Homotopy φ ψ) : φ = 𝟙 _ ↔ ψ = 𝟙 _ := by
  have hφ : ∀ a, φ.app _ (boundaryTwoVertex a) = H.h.app _ (boundaryTwoVertex a,
      SSet.stdSimplex.objMk (OrderHom.const (Fin 1) (0 : Fin 2))) := by
    intro a
    rw [← ι₀_app_vertex]
    exact (congrArg (fun k : (∂Δ[2] : SSet.{u}) ⟶ ∂Δ[2] =>
      k.app (op ⦋0⦌) (boundaryTwoVertex a)) H.h₀).symm
  have hψ : ∀ a, ψ.app _ (boundaryTwoVertex a) = H.h.app _ (boundaryTwoVertex a,
      SSet.stdSimplex.objMk (OrderHom.const (Fin 1) (1 : Fin 2))) := by
    intro a
    rw [← ι₁_app_vertex]
    exact (congrArg (fun k : (∂Δ[2] : SSet.{u}) ⟶ ∂Δ[2] =>
      k.app (op ⦋0⦌) (boundaryTwoVertex a)) H.h₁).symm
  rw [boundaryTwo_hom_eq_id_iff, boundaryTwo_hom_eq_id_iff, hφ, hφ, hφ, hψ, hψ, hψ]
  exact boundaryTwo_rigid_aux _ _ _ _ _ _ (boundaryTwo_prism H.h 0 1 (by decide))
    (boundaryTwo_prism H.h 0 2 (by decide)) (boundaryTwo_prism H.h 1 2 (by decide))

/-- The boundary `∂Δ[2]` is rigid: a map `∂Δ[2] ⟶ ∂Δ[2]` in the homotopy class of the identity
is the identity. -/
theorem boundaryTwo_eq_id_of_homotopyClass_eq {φ : (∂Δ[2] : SSet.{u}) ⟶ ∂Δ[2]}
    (h : HomotopyClass.mk φ = HomotopyClass.mk (𝟙 _)) : φ = 𝟙 _ := by
  let F : HomotopyClass (∂Δ[2] : SSet.{u}) ∂Δ[2] → Prop :=
    Quot.lift (fun φ => φ = 𝟙 _) (fun _ _ ⟨H⟩ => propext (boundaryTwo_eq_id_iff_of_homotopy H))
  have hF : F (HomotopyClass.mk φ) = F (HomotopyClass.mk (𝟙 _)) := congrArg F h
  exact hF.mpr rfl

/-! ### An anodyne extension without a homotopy inverse -/

/-- The inclusion of the horn `Λ[2, 1]` into the boundary `∂Δ[2]`. -/
def hornBoundaryIncl : (Λ[2, 1] : SSet.{u}) ⟶ ∂Δ[2] :=
  SSet.Subcomplex.homOfLE (fun _ _ hx hs => hx (by rw [Set.range_eq_univ.2 hs]; simp))

/-- The inclusion of the horn into the boundary, followed by the inclusion of the boundary, is
the inclusion of the horn. -/
theorem hornBoundaryIncl_ι :
    hornBoundaryIncl ≫ (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι = Λ[2, 1].ι :=
  rfl

/-- Gluing a `2`-simplex to `∂Δ[2]` along the horn `Λ[2, 1]` is an anodyne extension. -/
theorem anodyneExtensions_pushout_inr_hornBoundaryIncl :
    SSet.anodyneExtensions
      (pushout.inr (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι hornBoundaryIncl) :=
  MorphismProperty.pushout_inr _ _ (SSet.anodyneExtensions.horn_ι 1)

/-- The inclusion of `∂Δ[2]` into `∂Δ[2]` with a `2`-simplex glued in along the horn `Λ[2, 1]`
has no left inverse up to homotopy. -/
theorem not_exists_homotopyClass_inr_comp_eq :
    ¬ ∃ r : pushout (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι hornBoundaryIncl ⟶ ∂Δ[2],
      HomotopyClass.mk (pushout.inr _ _ ≫ r) = HomotopyClass.mk (𝟙 _) := by
  rintro ⟨r, hr⟩
  have h1 := boundaryTwo_eq_id_of_homotopyClass_eq hr
  -- the glued simplex goes to a simplex of the boundary that restricts to the horn
  have hρ : (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι ≫ pushout.inl _ _ ≫ r =
      hornBoundaryIncl := by
    rw [← Category.assoc, pushout.condition, Category.assoc, h1, Category.comp_id]
  -- so it is the identity of the standard simplex: all vertices lie in the horn
  have hid : (pushout.inl _ _ ≫ r) ≫ (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι = 𝟙 Δ[2] := by
    refine stdSimplex_hom_ext (fun x => ?_)
    have hx : x ∈ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      rw [SSet.horn_obj_zero]
      trivial
    have h := congrArg (fun k : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2] => k.app (op ⦋0⦌) ⟨x, hx⟩)
      (congrArg (· ≫ (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι) hρ)
    exact h
  have hmem := ((pushout.inl _ _ ≫ r).app (op ⦋2⦌) (SSet.stdSimplex.objMk .id)).2
  have hval : (((pushout.inl _ _ ≫ r).app (op ⦋2⦌) (SSet.stdSimplex.objMk .id)).1 :
      (Δ[2] : SSet.{u}) _⦋2⦌) = SSet.stdSimplex.objMk .id :=
    congrArg (fun k : (Δ[2] : SSet.{u}) ⟶ Δ[2] => k.app (op ⦋2⦌) (SSet.stdSimplex.objMk .id)) hid
  rw [hval] at hmem
  exact SSet.stdSimplex.notMem_boundary 2 hmem

end HigherCat
