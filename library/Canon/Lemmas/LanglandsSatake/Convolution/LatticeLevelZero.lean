/-
The lattice of a graph at level zero.
-/
import Canon.LanglandsSatake.GraphComposition
import Canon.Lemmas.LanglandsSatake.GraphComposition.Laws

/-!
# The lattice of a graph at level zero

The window of level zero is the zero space, so a graph from it to the window of level `b` is just
a subspace of the latter: the map `Γ ↦ Γ ∘ Λ₀` identifies the graph ambient of levels `0`, `b`
with the lattice ambient of level `b`.

## Main results

* `LanglandsSatake.isIso_lift_imageHom`: on each factor.
* `LanglandsSatake.isIso_graphLattice_zero`: the lattice of a graph at level zero is an
  isomorphism.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian

namespace LanglandsSatake

section Factor

variable {K : Type u} [CommRing K] {ι κ : Type u} [Fintype ι] [Fintype κ]

omit [Fintype ι] [Fintype κ] in
/-- Extending scalars commutes with forgetting an empty block of coordinates. -/
theorem extendSubmodule_comap_funLeft_inr [IsEmpty ι] {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (N : Submodule A (κ → A)) :
    extendSubmodule B (N.comap (LinearMap.funLeft A A (Sum.inr : κ → ι ⊕ κ))) =
      (extendSubmodule B N).comap (LinearMap.funLeft B B (Sum.inr : κ → ι ⊕ κ)) := by
  have hinj : Function.Injective (LinearMap.funLeft B B (Sum.inr : κ → ι ⊕ κ)) :=
    fun v w h => funext fun x => by
      rcases x with x | x
      · exact isEmptyElim x
      · exact congrFun h x
  refine le_antisymm ?_ (fun v hv => ?_)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    exact Submodule.subset_span ⟨LinearMap.funLeft A A Sum.inr w, hw, rfl⟩
  have hle : extendSubmodule B N ≤
      (extendSubmodule B (N.comap (LinearMap.funLeft A A (Sum.inr : κ → ι ⊕ κ)))).map
        (LinearMap.funLeft B B (Sum.inr : κ → ι ⊕ κ)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨vectorMap B (Sum.elim isEmptyElim w), Submodule.subset_span ⟨_, hw, rfl⟩,
      funext fun _ => rfl⟩
  obtain ⟨w, hw, hwv⟩ := hle hv
  exact hinj hwv ▸ hw

/-- A map to the Grassmannians of the zero space is unique. -/
theorem latticeFactor_hom_subsingleton [IsEmpty ι] {X : Over (Spec (CommRingCat.of K))}
    (f f' : X ⟶ latticeFactor K ι) : f = f' := by
  refine over_hom_ext_of_points (fun A x => ∃ (_ : Algebra K A) (N N' : Submodule A (ι → A)),
    IsPointOf (x ≫ f.left) N ∧ IsPointOf (x ≫ f'.left) N') (fun y => ?_) ?_
  · obtain ⟨A, x, hx, hy, h⟩ := exists_nhd_isPointOf f f' y
    exact ⟨A, x, hx, hy, h⟩
  · rintro A x ⟨i, N, N', hN, hN'⟩
    have : Subsingleton (ι → A) := inferInstance
    exact hN.unique (Subsingleton.elim N' N ▸ hN')

variable [DecidableEq ι] in
/-- The kernel of a matrix, preceded by an empty block, is the kernel of a graph matrix. -/
theorem exists_graphMatrix_of_isEmpty [IsEmpty ι] {A : Type u} [CommRing A] {d : ℕ}
    {M : Matrix (Fin d) κ A} {S : Matrix κ (Fin d) A} (h : M * S = 1) :
    ∃ G : GraphMatrix A ι κ (Fin d) (Fin d), LinearMap.ker G.matrix.mulVecLin =
      (LinearMap.ker M.mulVecLin).comap (LinearMap.funLeft A A (Sum.inr : κ → ι ⊕ κ)) := by
  refine ⟨{ source := 0, target := M, leftInv := 0, rest := 1, complement := 1, rightInv := S
            leftInv_mul_source := Subsingleton.elim _ _
            rest_mul_source := Subsingleton.elim _ _
            leftInv_mul_complement := Subsingleton.elim _ _
            rest_mul_complement := Matrix.one_mul _
            add_eq_one := by rw [Matrix.mul_zero, Matrix.one_mul, zero_add]
            target_mul_rightInv := h }, Submodule.ext fun v => ?_⟩
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_comap, GraphMatrix.matrix]
  rw [show v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) from (Sum.elim_comp_inl_inr v).symm]
  simp only [Matrix.fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec,
    zero_add]
  rfl

omit [Fintype ι] in
/-- A point preceded by an empty block is a graph. -/
theorem exists_isPointOf_comap_inr [Fintype ι] [IsEmpty ι] {A : Type u} [CommRing A] [Algebra K A]
    {x : Spec (CommRingCat.of A) ⟶ (latticeFactor K κ).left} {N : Submodule A (κ → A)}
    (hN : IsPointOf x N) :
    ∃ z : Spec (CommRingCat.of A) ⟶ (graphFactor K ι κ).left,
      IsPointOf (z ≫ (graphFactorι K ι κ).left)
        (N.comap (LinearMap.funLeft A A (Sum.inr : κ → ι ⊕ κ))) := by
  classical
  obtain ⟨d, φ, hφ, rfl⟩ := hN
  have := isOpenImmersion_graphFactorι K ι κ
  have hloc : ∀ p : PrimeSpectrum A, ∃ g ∉ p.asIdeal,
      ∃ G : GraphMatrix (Localization.Away g) ι κ (Fin d) (Fin d),
        extendSubmodule (Localization.Away g)
            (N.comap (LinearMap.funLeft A A (Sum.inr : κ → ι ⊕ κ))) =
          LinearMap.ker G.matrix.mulVecLin := fun p => by
    obtain ⟨g, hg, M, hM⟩ := (pointsEquiv K κ d A φ).2 p
    obtain ⟨J, hJ⟩ := hM.exists_isUnit_minor
    obtain ⟨S, hS⟩ := exists_rightInverse hJ
    obtain ⟨G, hG⟩ := exists_graphMatrix_of_isEmpty (ι := ι) hS
    exact ⟨g, hg, G, by rw [extendSubmodule_comap_funLeft_inr, hG, ← hφ, hM.eq_ker]⟩
  obtain ⟨w, hw⟩ := exists_isPointOf_of_local (k := K) (n := Fin d) fun p => by
    obtain ⟨g, hg, G, hG⟩ := hloc p
    exact ⟨g, hg, _, _, G.matrix_mul_eq_one, hG⟩
  have hrange : Set.range w ⊆ Set.range (graphFactorι K ι κ).left := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨g, hg, G, hG⟩ := hloc a
    obtain ⟨q, hq⟩ := exists_comap_eq a hg
    rw [← hq]
    refine (Scheme.Opens.range_ι _).ge ?_
    exact IsPointOf.mem_graphOpens G (hG ▸ hw.map (Localization.Away g)) q
  exact ⟨IsOpenImmersion.lift _ _ hrange, by rwa [IsOpenImmersion.lift_fac]⟩

/-- A subspace, as a graph from the zero space. -/
theorem exists_ofSubspace [IsEmpty ι] :
    ∃ g : latticeFactor K κ ⟶ graphFactor K ι κ,
      ∀ (A : Type u) [CommRing A] [Algebra K A]
        (x : Spec (CommRingCat.of A) ⟶ (latticeFactor K κ).left) (N : Submodule A (κ → A)),
        IsPointOf x N → ∀ z : Spec (CommRingCat.of A) ⟶ (graphFactor K ι κ).left,
          IsPointOf (z ≫ (graphFactorι K ι κ).left)
            (N.comap (LinearMap.funLeft A A (Sum.inr : κ → ι ⊕ κ))) → x ≫ g.left = z := by
  classical
  have := isOpenImmersion_graphFactorι K ι κ
  let R : ∀ A : CommRingCat.{u}, (Spec A ⟶ (latticeFactor K κ).left) →
      (Spec A ⟶ (graphFactor K ι κ).left) → Prop := fun A x z =>
    ∃ (_ : Algebra K A) (N : Submodule A (κ → A)), IsPointOf x N ∧
      IsPointOf (z ≫ (graphFactorι K ι κ).left)
        (N.comap (LinearMap.funLeft A A (Sum.inr : κ → ι ⊕ κ)))
  have natural : ∀ {A B : CommRingCat.{u}} (φ : A ⟶ B) x z, R A x z →
      R B (Spec.map φ ≫ x) (Spec.map φ ≫ z) := by
    rintro A B φ x z ⟨i, N, hN, hz⟩
    let _ : Algebra A B := φ.hom.toAlgebra
    let _ : Algebra K B := (φ.hom.comp (algebraMap K A)).toAlgebra
    have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
    refine ⟨inferInstance, extendSubmodule B N, hN.map B, ?_⟩
    rw [← extendSubmodule_comap_funLeft_inr, Category.assoc]
    exact hz.map B
  have unique : ∀ (A : CommRingCat.{u}) x z z', R A x z → R A x z' → z = z' := by
    rintro A x z z' ⟨i, N, hN, hz⟩ ⟨j, N', hN', hz'⟩
    obtain rfl : j = i := algebra_eq_of_isPointOf hN' hN
    rw [hN.submodule_unique hN'] at hz
    exact (cancel_mono _).1 (hz.unique hz')
  have loc : ∀ y : (latticeFactor K κ).left, ∃ (A : CommRingCat.{u})
      (x : Spec A ⟶ (latticeFactor K κ).left), IsOpenImmersion x ∧ y ∈ Set.range x ∧
        ∃ z, R A x z := by
    intro y
    obtain ⟨A, t, ht', q, hq⟩ : ∃ (A : CommRingCat.{u}) (t : Spec A ⟶ (latticeFactor K κ).left),
        IsOpenImmersion t ∧ y ∈ Set.range t :=
      ⟨_, (latticeFactor K κ).left.affineCover.f ((latticeFactor K κ).left.affineCover.idx y),
        (latticeFactor K κ).left.affineCover.map_prop _,
        (latticeFactor K κ).left.affineCover.covers y⟩
    let alg : Algebra K A := (Spec.preimage (t ≫ (latticeFactor K κ).hom)).hom.toAlgebra
    have ht : t ≫ (latticeFactor K κ).hom =
        Spec.map (CommRingCat.ofHom (@algebraMap K A _ _ alg)) := (Spec.map_preimage _).symm
    obtain ⟨g, hg, d, M, J, hJ, -, hpt⟩ := exists_away_isPointOf t ht q
    obtain ⟨S, hS⟩ := exists_rightInverse hJ
    obtain ⟨G, hG⟩ := exists_graphMatrix_of_isEmpty (ι := ι) hS
    obtain ⟨w, hw⟩ := exists_isPointOf_ker (k := K) G.matrix_mul_eq_one
    have hw' : Set.range w ⊆ Set.range (graphFactorι K ι κ).left := by
      rintro _ ⟨a, rfl⟩
      exact (Scheme.Opens.range_ι _).ge (hw.mem_graphOpens G a)
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g)))) :=
      IsOpenImmersion.of_isLocalization g
    obtain ⟨q', hq'⟩ := exists_comap_eq q hg
    refine ⟨.of (Localization.Away g),
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))) ≫ t, inferInstance,
      ⟨q', (congrArg t hq').trans hq⟩, IsOpenImmersion.lift _ _ hw', inferInstance,
      LinearMap.ker M.mulVecLin, hpt, ?_⟩
    rw [IsOpenImmersion.lift_fac, ← hG]
    exact hw
  have over : ∀ (A : CommRingCat.{u}) x z, R A x z →
      z ≫ (graphFactor K ι κ).hom = x ≫ (latticeFactor K κ).hom := by
    rintro A x z ⟨i, N, hN, hz⟩
    exact ((comp_left_comp_hom (graphFactorι K ι κ) z).symm.trans hz.comp_hom).trans
      hN.comp_hom.symm
  obtain ⟨g, hg, -⟩ := existsUnique_hom_of_points R natural unique over loc
  exact ⟨g, fun A _ _ x N hN z hz => hg (.of A) x z ⟨inferInstance, N, hN, hz⟩⟩

/-- The image of the zero space under a graph from it identifies the graphs from the zero space
with the subspaces. -/
theorem isIso_lift_imageHom [IsEmpty ι] (o : graphFactor K ι κ ⟶ latticeFactor K ι) :
    IsIso (prod.lift (𝟙 _) o ≫ imageHom K ι κ) := by
  classical
  obtain ⟨g, hg⟩ := exists_ofSubspace (K := K) (ι := ι) (κ := κ)
  have := isOpenImmersion_graphFactorι K ι κ
  set h := prod.lift (𝟙 (graphFactor K ι κ)) o ≫ imageHom K ι κ
  have key : ∀ {A : Type u} [CommRing A] [Algebra K A]
      (x : Spec (CommRingCat.of A) ⟶ (graphFactor K ι κ).left) (N : Submodule A (ι ⊕ κ → A)),
      IsPointOf (x ≫ (graphFactorι K ι κ).left) N → (∃ V, IsPointOf (x ≫ o.left) V) →
      IsPointOf (x ≫ h.left) (N.map (LinearMap.funLeft A A Sum.inr)) := by
    intro A _ _ x N hN ⟨V, hV⟩
    have hV' : V = ⊤ := (Submodule.subsingleton_iff A).2 inferInstance |>.elim _ _
    have hx := isPointOf_imageHom (x := x ≫ (prod.lift (𝟙 (graphFactor K ι κ)) o).left)
      (N := N) (V := V) ?_ ?_
    · rw [show relationImage N V = N.map (LinearMap.funLeft A A Sum.inr) by
        rw [relationImage, hV', Submodule.comap_top, inf_top_eq]] at hx
      rw [Category.assoc] at hx
      exact hx
    · rw [Category.assoc, ← Over.comp_left, prod.lift_fst_assoc, Category.id_comp]
      exact hN
    · rw [Category.assoc, ← Over.comp_left, prod.lift_snd]
      exact hV
  refine ⟨g, ?_, ?_⟩
  · refine over_hom_ext_of_points (fun A x => ∃ (_ : Algebra K A)
      (N : Submodule A (ι ⊕ κ → A)) (V : Submodule A (ι → A)),
      IsPointOf (x ≫ (graphFactorι K ι κ).left) N ∧ IsPointOf (x ≫ o.left) V) (fun y => ?_) ?_
    · obtain ⟨A, x, hx, hy, H⟩ := exists_nhd_isPointOf (graphFactorι K ι κ) o y
      exact ⟨A, x, hx, hy, H⟩
    · rintro A x ⟨i, N, V, hN, hV⟩
      rw [Over.id_left, Category.comp_id, Over.comp_left, ← Category.assoc]
      refine hg A _ _ (key x N hN ⟨V, hV⟩) x ?_
      rw [Submodule.comap_map_eq_of_injective]
      · exact hN
      · exact fun v w h => funext fun a => by
          rcases a with a | a
          · exact isEmptyElim a
          · exact congrFun h a
  · refine over_hom_ext_of_points (fun A x => ∃ (_ : Algebra K A) (N : Submodule A (κ → A))
      (N' : Submodule A (ι ⊕ κ → A)) (V : Submodule A (ι → A)),
      IsPointOf x N ∧ IsPointOf (x ≫ g.left ≫ (graphFactorι K ι κ).left) N' ∧
        IsPointOf ((x ≫ g.left) ≫ o.left) V) (fun y => ?_) ?_
    · obtain ⟨A, x, hx, hy, i, N, N', V, hN, hN', hV⟩ :=
        exists_nhd_isPointOf₃ (𝟙 (latticeFactor K κ)) (g ≫ graphFactorι K ι κ) (g ≫ o) y
      refine ⟨A, x, hx, hy, i, N, N', V, ?_, hN', by rw [Category.assoc]; exact hV⟩
      rwa [Over.id_left, Category.comp_id] at hN
    · rintro A x ⟨i, N, N', V, hN, hN', hV⟩
      rw [Over.id_left, Category.comp_id, Over.comp_left, ← Category.assoc]
      obtain ⟨z, hz⟩ := exists_isPointOf_comap_inr (ι := ι) hN
      have hzx : x ≫ g.left = z := hg A x N hN z hz
      rw [hzx] at hV ⊢
      refine (key z _ hz ⟨V, hV⟩).unique ?_
      rw [Submodule.map_comap_eq_of_surjective]
      · exact hN
      · exact fun w => ⟨Sum.elim isEmptyElim w, funext fun _ => rfl⟩

end Factor

section Ambient

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- **At level zero the lattice of a graph is an isomorphism.** -/
theorem isIso_graphLattice_zero (b : ℕ) : IsIso (graphLattice ρ 0 b) := by
  have hempty : ∀ j, IsEmpty (ρ.Slots j 0) := fun j => ⟨fun p => Fin.elim0 p.down.2⟩
  let o : ∀ j, graphFactor k (ρ.Slots j 0) (ρ.Slots j b) ⟶ latticeFactor k (ρ.Slots j 0) :=
    fun j => originMap ρ _ 0 ≫ Pi.π (fun j => latticeFactor k (ρ.Slots j 0)) j
  have hfac : ∀ j, IsIso (prod.lift (𝟙 _) (o j) ≫ imageHom k (ρ.Slots j 0) (ρ.Slots j b)) :=
    fun j => have := hempty j; isIso_lift_imageHom (o j)
  have e : graphLattice ρ 0 b = Limits.Pi.map fun j =>
      prod.lift (𝟙 _) (o j) ≫ imageHom k (ρ.Slots j 0) (ρ.Slots j b) := by
    refine Pi.hom_ext _ _ fun j => ?_
    refine Eq.trans (b := Pi.π (fun j => graphFactor k (ρ.Slots j 0) (ρ.Slots j b)) j ≫
      prod.lift (𝟙 _) (o j) ≫ imageHom k (ρ.Slots j 0) (ρ.Slots j b)) ?_
      (Limits.Pi.map_π (fun j => prod.lift (𝟙 _) (o j) ≫ imageHom k _ _) j).symm
    rw [graphLattice, graphAct]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Pi.lift_π _ j)).trans ?_)
    have := hempty j
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ _) ((prod.lift_map _ _ _ _).trans (Eq.trans ?_ (prod.comp_lift _ _ _).symm))
    exact congrArg₂ prod.lift ((Category.id_comp _).trans (Category.comp_id _).symm)
      (latticeFactor_hom_subsingleton _ _)
  rw [e]
  exact (Limits.Pi.mapIso fun j => @asIso _ _ _ _ _ (hfac j)).isIso_hom

end Ambient

end LanglandsSatake

end
