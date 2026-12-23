import Canon.Lemmas.GeometricCanonicalBasis.ConstantEnd
import Canon.Lemmas.GeometricCanonicalBasis.Generation.Trivialisation
import Canon.Lemmas.GeometricCanonicalBasis.OpenLocal
import Canon.Lemmas.GeometricCanonicalBasis.PushforwardIso
import Canon.Lemmas.GeometricCanonicalBasis.Truncation

/-!
# Locally constant complexes on irreducible schemes

On an irreducible scheme, a sheaf of `ℚ̄_ℓ`-modules is free of finite rank if it is so, with the
same rank, near every point for the Zariski topology. A complex is a shift of the constant sheaf if
it is so near every point.
-/

universe v u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

section Site

variable {C : Type (v + 1)} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{v + 1}} {M : SheafOfModules.{v + 1} R} {I : Type*} [Fintype I] {U V : C}
  {f : U ⟶ V} {e s : I → M.val.obj (op V)}

/-- If the sections of the sheaf of rings over `U` extend uniquely to `V`, then so do those of a
sheaf of modules with a local basis over `V`. -/
theorem IsLocalBasis.bijective_restrictHom (he : IsLocalBasis e)
    (hR : Function.Bijective (R.obj.map f.op)) : Function.Bijective (restrictHom M f) := by
  refine (Function.Bijective.of_comp_iff _ he.bijective).1 ?_
  refine (congrArg Function.Bijective (funext fun a ↦ ?_)).mpr
    ((he f).comp (Function.Bijective.piMap fun _ : I ↦ hR))
  exact restrict_linearCombination f e a

/-- Let the sections of the sheaf of rings over `U` extend uniquely to `V`. If a sheaf of modules
has a local basis over `V`, then sections over `V` are one if their restrictions to `U` are. -/
theorem IsLocalBasis.of_restrictHom (he : IsLocalBasis e)
    (hR : Function.Bijective (R.obj.map f.op))
    (hs : IsLocalBasis fun i ↦ restrictHom M f (s i)) : IsLocalBasis s := by
  classical
  let r : R.obj.obj (op V) →+* R.obj.obj (op U) := (R.obj.map f.op).hom
  obtain ⟨A, hA⟩ : ∃ A : Matrix I I _, ∀ i, Fintype.linearCombination _ e (A i) = s i :=
    Classical.skolem.1 fun i ↦ he.bijective.2 _
  obtain ⟨B', hB⟩ : ∃ B : Matrix I I _, ∀ i, Fintype.linearCombination _
      (fun i ↦ restrictHom M f (s i)) (B i) = restrictHom M f (e i) :=
    Classical.skolem.1 fun i ↦ hs.bijective.2 _
  obtain ⟨B, rfl⟩ : ∃ B : Matrix I I _, B.map r = B' :=
    ⟨B'.map (Function.surjInv hR.2), Matrix.ext fun i j ↦ Function.surjInv_eq hR.2 _⟩
  have hA' (i : I) : Fintype.linearCombination _ (fun i ↦ restrictHom M f (e i)) (A.map r i) =
      restrictHom M f (s i) := by
    rw [← hA]
    exact (restrict_linearCombination f e (A i)).symm
  have h₁ : B.map r * A.map r = 1 := funext fun i ↦ (he f).1 <| by
    rw [Matrix.mul_apply_eq_vecMul, linearCombination_vecMul]
    refine Eq.trans ?_ ((hB i).trans
      (linearCombination_one (fun i ↦ restrictHom M f (e i)) i).symm)
    exact congrArg (fun t ↦ Fintype.linearCombination _ t (B.map r i)) (funext hA')
  have h₂ : A.map r * B.map r = 1 := funext fun i ↦ hs.bijective.1 <| by
    rw [Matrix.mul_apply_eq_vecMul, linearCombination_vecMul]
    refine Eq.trans ?_ ((hA' i).trans
      (linearCombination_one (fun i ↦ restrictHom M f (s i)) i).symm)
    exact congrArg (fun t ↦ Fintype.linearCombination _ t (A.map r i)) (funext hB)
  have hr {A B : Matrix I I (R.obj.obj (op V))} (h : A.map r * B.map r = 1) : A * B = 1 :=
    Matrix.map_injective hR.1 (by simpa [Matrix.map_mul] using h)
  exact (funext hA : _ = s) ▸ he.of_matrix (hr h₂) (hr h₁)

end Site

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

/-- The inclusion of an open subscheme into a larger one, as a morphism of the pro-étale site. -/
noncomputable def proEtHomOfLE {U V : X.Opens} (h : U ≤ V) :
    Scheme.ProEt.mk U.ι ⟶ Scheme.ProEt.mk V.ι :=
  MorphismProperty.Over.homMk (X.homOfLE h) (X.homOfLE_ι h) trivial

/-- There is at most one morphism to an open subscheme in the pro-étale site. -/
instance (W : X.ProEt) (U : X.Opens) : Subsingleton (W ⟶ Scheme.ProEt.mk U.ι) :=
  ⟨fun f g ↦ proEt_hom_ext ((cancel_mono U.ι).1 ((Over.w f.hom).trans (Over.w g.hom).symm))⟩

/-- The image of an object with a morphism to an open subscheme lies in it. -/
theorem hom_apply_mem {W : X.ProEt} {U : X.Opens} (f : W ⟶ Scheme.ProEt.mk U.ι) (w : W.left) :
    W.hom w ∈ U := by
  have h : f.left ≫ U.ι = W.hom := Over.w f.hom
  rw [← h]
  exact (f.left w).2

/-- On an irreducible scheme the sections of the constant sheaf over nonempty open subschemes are
constants. -/
theorem bijective_restrictHom_unit_proEtHomOfLE [IrreducibleSpace X] {U V : X.Opens} (h : U ≤ V)
    (hU : (U : Set X).Nonempty) : Function.Bijective
      (restrictHom (SheafOfModules.unit (coefficientSheaf ℓ X)) (proEtHomOfLE h)) := by
  have hconst {W : X.Opens} (f : C(W, PadicAlgCl ℓ)) (x y : W) : f x = f y := by
    have : PreirreducibleSpace W := Subtype.preirreducibleSpace
      (PreirreducibleSpace.isPreirreducible_univ.open_subset W.isOpen (Set.subset_univ _))
    exact (isPreconnected_range f.continuous).subsingleton ⟨x, rfl⟩ ⟨y, rfl⟩
  obtain ⟨x, hx⟩ := hU
  let u : U := ⟨x, hx⟩
  refine ⟨fun (f g : ULift (adicFunctions ℓ V)) hfg ↦ ?_, fun (f : ULift (adicFunctions ℓ U)) ↦ ?_⟩
  · refine ULift.down_injective (Subtype.ext (ContinuousMap.ext fun y ↦ ?_))
    have h₁ := congrArg (fun k : ULift (adicFunctions ℓ U) ↦ k.down.1 u) hfg
    exact (hconst f.down.1 y _).trans (h₁.trans (hconst g.down.1 _ y))
  · obtain ⟨E, hE, h₁⟩ := f.down.2 u
    refine ⟨(⟨⟨ContinuousMap.const V (f.down.1 u), fun _ ↦ ⟨E, hE, .of_forall fun _ ↦
      h₁.self_of_nhds⟩⟩⟩ : ULift (adicFunctions ℓ V)), ?_⟩
    exact ULift.down_injective (Subtype.ext (ContinuousMap.ext fun y ↦ hconst f.down.1 u y))

/-- An open cover of a scheme covers its pro-étale site. -/
theorem coversTop_opens {ι : Type*} {V : ι → X.Opens} (hV : ∀ x, ∃ i, x ∈ V i) :
    (Scheme.ProEt.topology X).CoversTop fun i ↦ Scheme.ProEt.mk (V i).ι := fun W ↦
  mem_topology_of_opens (fun i ↦ W.hom ⁻¹ᵁ V i) (fun w ↦ hV (W.hom w)) _ fun i ↦
    ⟨i, ⟨proEtOpenPreimageHom W (V i)⟩⟩

/-- Sections of a sheaf on the members of an open cover that agree on the intersections come from a
global section. -/
theorem exists_restrictHom_opens_eq (F : AdicSheaf ℓ X) {ι : Type*} {V : ι → X.Opens}
    (hV : ∀ x, ∃ i, x ∈ V i) (s : ∀ i, F.val.obj (op (Scheme.ProEt.mk (V i).ι)))
    (hs : ∀ i j, restrictHom F (proEtHomOfLE inf_le_left) (s i) =
      restrictHom F (proEtHomOfLE (inf_le_right : V i ⊓ V j ≤ V j)) (s j)) (T : X.ProEt) :
    ∃ t : F.val.obj (op T), ∀ (i : ι) (W : X.ProEt) (f : W ⟶ T)
      (g : W ⟶ Scheme.ProEt.mk (V i).ι), restrictHom F f t = restrictHom F g (s i) := by
  have key {W : X.ProEt} {i j : ι} (f : W ⟶ Scheme.ProEt.mk (V i).ι)
      (g : W ⟶ Scheme.ProEt.mk (V j).ι) : restrictHom F f (s i) = restrictHom F g (s j) := by
    obtain ⟨k⟩ : Nonempty (W ⟶ Scheme.ProEt.mk (V i ⊓ V j).ι) :=
      nonempty_hom_opens _ _ fun w ↦ ⟨hom_apply_mem f w, hom_apply_mem g w⟩
    rw [Subsingleton.elim f (k ≫ proEtHomOfLE inf_le_left), ← restrictHom_restrictHom, hs,
      restrictHom_restrictHom, Subsingleton.elim g (k ≫ proEtHomOfLE inf_le_right)]
  choose i f using fun (W : X.ProEt) (g : W ⟶ T)
    (hg : (Sieve.ofObjects (fun i ↦ Scheme.ProEt.mk (V i).ι) T).arrows g) ↦ hg
  obtain ⟨t, ht⟩ := exists_restrictHom_eq F (coversTop_opens hV T)
    (fun W g hg ↦ restrictHom F (f W g hg).some (s (i W g hg))) fun W Z g hg h ↦ by
      rw [restrictHom_restrictHom]
      exact key _ _
  exact ⟨t, fun j W g h ↦ (ht g ⟨j, ⟨h⟩⟩).trans (key _ _)⟩

/-- On an irreducible scheme a sheaf is free of finite rank if it is so, with the same rank, in an
open neighbourhood of every point. -/
theorem nonempty_iso_free_of_opens [IrreducibleSpace X] {F : AdicSheaf ℓ X} {I : Type (u + 1)}
    [Finite I] (h : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
      Nonempty ((AdicSheaf.pullback ℓ V.ι).obj F ≅ SheafOfModules.free I)) :
    Nonempty (F ≅ SheafOfModules.free I) := by
  have := Fintype.ofFinite I
  have h' (x : X) : ∃ V : X.Opens, x ∈ V ∧
      ∃ e : I → F.val.obj (op (Scheme.ProEt.mk V.ι)), IsLocalBasis e := by
    obtain ⟨V, hx, hV⟩ := h x
    exact ⟨V, hx, (nonempty_over_iso_free_iff (M := F)).1
      ((nonempty_over_iff_pullback (Scheme.ProEt.mk V.ι) I).2 hV)⟩
  choose V hx e he using h'
  let o : X := Classical.arbitrary X
  have hne {U W : X.Opens} (hU : (U : Set X).Nonempty) (hW : (W : Set X).Nonempty) :
      ((U ⊓ W : X.Opens) : Set X).Nonempty :=
    nonempty_preirreducible_inter U.isOpen W.isOpen hU hW
  have hV (x : X) : (V x : Set X).Nonempty := ⟨x, hx x⟩
  have hR (x : X) := bijective_restrictHom_unit_proEtHomOfLE (ℓ := ℓ)
    (inf_le_left : V x ⊓ V o ≤ V x) (hne (hV x) (hV o))
  choose s hs using fun i x ↦ ((he x).bijective_restrictHom (hR x)).2
    (restrictHom F (proEtHomOfLE inf_le_right) (e o i))
  have hs' (x : X) : IsLocalBasis fun i ↦ s i x := (he x).of_restrictHom (hR x) <| by
    simp only [hs]
    exact (he o).restrict _
  have hc (i : I) (x y : X) : restrictHom F (proEtHomOfLE inf_le_left) (s i x) =
      restrictHom F (proEtHomOfLE (inf_le_right : V x ⊓ V y ≤ V y)) (s i y) := by
    refine (((he x).restrict (proEtHomOfLE inf_le_left)).bijective_restrictHom
      (bijective_restrictHom_unit_proEtHomOfLE (ℓ := ℓ)
        (inf_le_left : (V x ⊓ V y) ⊓ V o ≤ V x ⊓ V y) (hne (hne (hV x) (hV y)) (hV o)))).1 ?_
    have key (z : X) (f : Scheme.ProEt.mk ((V x ⊓ V y) ⊓ V o).ι ⟶ Scheme.ProEt.mk (V z).ι) :
        restrictHom F f (s i z) = restrictHom F (proEtHomOfLE inf_le_right) (e o i) := by
      obtain ⟨k⟩ : Nonempty (Scheme.ProEt.mk ((V x ⊓ V y) ⊓ V o).ι ⟶
          Scheme.ProEt.mk (V z ⊓ V o).ι) :=
        nonempty_hom_opens _ _ fun w ↦ ⟨hom_apply_mem f w, w.2.2⟩
      rw [Subsingleton.elim f (k ≫ proEtHomOfLE inf_le_left), ← restrictHom_restrictHom, hs,
        restrictHom_restrictHom]
      exact congrArg (restrictHom F · (e o i)) (Subsingleton.elim _ _)
    rw [restrictHom_restrictHom, restrictHom_restrictHom, key, key]
  choose t ht using fun i ↦
    exists_restrictHom_opens_eq F (fun x ↦ ⟨x, hx x⟩) (s i) (hc i) (⊤_ X.ProEt)
  refine IsLocalBasis.nonempty_iso_free terminalIsTerminal (e := t)
    (.of_mem (coversTop_opens (fun x ↦ ⟨x, hx x⟩) _) fun W f ⟨x, ⟨g⟩⟩ ↦ ?_)
  simp only [ht _ x W f g]
  exact (hs' x).restrict g

namespace AdicComplex

variable {K : AdicComplex ℓ X}

/-- If the inverse image of a complex along `f` is a shift of the constant sheaf, then so is the
inverse image along `g ≫ f`. -/
noncomputable def pullbackCompConstantIso {Y Z : Scheme.{u}} (g : Z ⟶ Y) {f : Y ⟶ X} {m : ℤ}
    (e : (pullback ℓ f).obj K ≅ (constant ℓ Y)⟦m⟧) :
    (pullback ℓ (g ≫ f)).obj K ≅ (constant ℓ Z)⟦m⟧ :=
  (pullbackComp ℓ g f).symm.app K ≪≫ (pullback ℓ g).mapIso e ≪≫
    ((pullback ℓ g).commShiftIso m).app _ ≪≫ (shiftFunctor _ m).mapIso (pullbackConstantIso ℓ g)

/-- On an irreducible scheme a complex is a shift of the constant sheaf if it is so near every
point. -/
theorem exists_iso_constant_of_forall_exists [IrreducibleSpace X]
    (h : ∀ x : X, ∃ (U : Scheme.{u}) (j : U ⟶ X) (m : ℤ), IsOpenImmersion j ∧ x ∈ Set.range j ∧
      Nonempty ((pullback ℓ j).obj K ≅ (constant ℓ U)⟦m⟧)) :
    ∃ m : ℤ, Nonempty (K ≅ (constant ℓ X)⟦m⟧) := by
  have h' (x : X) : ∃ (V : X.Opens) (m : ℤ), x ∈ V ∧
      Nonempty ((pullback ℓ V.ι).obj K ≅ (constant ℓ V)⟦m⟧) := by
    obtain ⟨U, j, m, _, hx, ⟨e⟩⟩ := h x
    exact ⟨j.opensRange, m, hx,
      j.isoOpensRange_inv_comp ▸ ⟨pullbackCompConstantIso j.isoOpensRange.inv e⟩⟩
  choose V m hx e using h'
  let o : X := Classical.arbitrary X
  have hm (x : X) : m x = m o := by
    have : Nonempty (V x ⊓ V o : X.Opens) :=
      (nonempty_preirreducible_inter (V x).isOpen (V o).isOpen ⟨x, hx x⟩ ⟨o, hx o⟩).to_subtype
    have key (z : X) (hz : V x ⊓ V o ≤ V z) :
        Nonempty ((pullback ℓ (V x ⊓ V o).ι).obj K ≅ (constant ℓ _)⟦m z⟧) :=
      X.homOfLE_ι hz ▸ ⟨pullbackCompConstantIso (X.homOfLE hz) (e z).some⟩
    refine sub_eq_zero.1 (eq_zero_of_constant_iso_shift ((shiftShiftNeg _ (m o)).symm ≪≫
      (shiftFunctor _ (-m o)).mapIso ((key o inf_le_right).some.symm ≪≫
        (key x inf_le_left).some) ≪≫ (shiftFunctorAdd' _ _ _ _ ?_).symm.app _))
    exact (sub_eq_add_neg _ _).symm
  let L := K⟦-m o⟧
  have eL (x : X) : (pullback ℓ (V x).ι).obj L ≅ constant ℓ (V x) :=
    ((pullback ℓ (V x).ι).commShiftIso (-m o)).app K ≪≫
      (shiftFunctor _ (-m o)).mapIso ((e x).some ≪≫ eqToIso (by rw [hm])) ≪≫
        (shiftShiftNeg (constant ℓ (V x)) (m o))
  have hL (i : ℤ) (x : X) := (pullbackHomologyIso ℓ (V x).ι i).symm.app L ≪≫
    (Plus.homologyFunctor _ i).mapIso (eL x)
  have h₀ (i : ℤ) (hi : i ≠ 0) : IsZero ((Plus.homologyFunctor _ i).obj L) :=
    GeometricCanonicalBasis.isZero_of_forall_exists fun x ↦ ⟨V x, (V x).ι, inferInstance,
      ⟨⟨x, hx x⟩, rfl⟩, (isZero_homology_single _ hi).of_iso (hL i x)⟩
  have : L.IsGE 0 := (plus_isGE_iff L 0).2 fun i hi ↦ h₀ i hi.ne
  have : L.IsLE 0 := (plus_isLE_iff L 0).2 fun i hi ↦ h₀ i hi.ne'
  obtain ⟨F, ⟨eF⟩⟩ := exists_iso_plusSingleFunctor_obj L 0
  obtain ⟨u⟩ := nonempty_iso_free_of_opens (F := F) (I := PUnit) fun x ↦ ⟨V x, hx x,
    ⟨(AdicSheaf.pullback ℓ _).mapIso ((homologySingleIso F 0).symm ≪≫
      (Plus.homologyFunctor _ 0).mapIso eF.symm) ≪≫ hL 0 x ≪≫ homologySingleIso _ 0 ≪≫
        unitIsoFree⟩⟩
  exact ⟨m o, ⟨(shiftNegShift K (m o)).symm ≪≫ (shiftFunctor _ (m o)).mapIso
    (eF ≪≫ (Plus.singleFunctor _ 0).mapIso (u ≪≫ unitIsoFree.symm))⟩⟩

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
