import Canon.Lemmas.InfinityCat.FlagFamilies
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.NerveProduct
import Canon.Lemmas.InfinityCat.NerveSubcomplex
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal

/-!
# Flagged sets form a monoidal infinity-category

The nerve of the families of flagged sets, with its map to the nerve of pointed finite sets, is
a symmetric monoidal infinity-category with underlying infinity-category the nerve of the
category of flagged sets; its pullback along the cut functor is a monoidal infinity-category.

## Main definitions and results

* `InfinityCat.FlagFam.fam`, `InfinityCat.FlagFam.single`: tuples and single flagged sets as
  families.
* `InfinityCat.FlagFam.fibreIso`, `InfinityCat.FlagFam.underlyingIso`: the fibres are nerves.
* `InfinityCat.FlagFam.isSymmetricMonoidal_proj`,
  `InfinityCat.FlagFam.isDeltaMonoidal_deltaProj`: the monoidal structures.
-/

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

namespace FlagFam

/-- A tuple of flagged sets as a family. -/
def fam (n : ℕ) : (Fin n → FlagType) ⥤ FlagFam where
  obj X := ⟨n, X⟩
  map {X Y} φ := ⟨some,
    fun j => ⟨fun h => ⟨j, rfl, (φ j).flag_iff.1 h⟩,
      fun ⟨i, hi, h⟩ => Option.some.inj hi ▸ (φ i).flag_iff.2 h⟩,
    fun i j h y => by
      cases h
      exact (φ i).map y⟩
  map_id X := hom_ext rfl fun i j h h' y => by
    cases h
    rfl
  map_comp φ ψ := hom_ext rfl fun i j h h' y => by
    cases h
    rfl

/-- A flagged set as a family with one member. -/
def single : FlagType ⥤ FlagFam where
  obj A := ⟨1, fun _ => A⟩
  map {A B} φ := ⟨some, fun j => ⟨fun h => ⟨j, rfl, φ.flag_iff.1 h⟩,
      fun ⟨_, _, h⟩ => φ.flag_iff.2 h⟩,
    fun _ _ _ y => φ.map y⟩
  map_id A := hom_ext rfl fun i j h h' y => by
    cases h
    rfl
  map_comp φ ψ := hom_ext rfl fun i j h h' y => by
    cases h
    rfl

/-- A vertex of the fibre over `⟨n⟩` is a tuple of flagged sets. -/
theorem exists_of_mem_fibre_zero {n : ℕ} (x : (nerve FlagFam) _⦋0⦌)
    (hx : x ∈ (fibre proj (NFin.pt n)).obj (op ⦋0⦌)) :
    ∃ X : Fin n → FlagType, x = ComposableArrows.mk₀ ((fam n).obj X) := by
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
  obtain ⟨⟨n', X'⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hcard : n' = n :=
    (congrArg (fun s : ComposableArrows FinPtd.{1} 0 => (s.obj 0).down) hφ).symm
  subst hcard
  exact ⟨X', rfl⟩

/-- An edge of the fibre over `⟨n⟩` is a tuple of morphisms of flagged sets. -/
theorem exists_of_mem_fibre_one {n : ℕ} (e : (nerve FlagFam) _⦋1⦌)
    (he : e ∈ (fibre proj (NFin.pt n)).obj (op ⦋1⦌)) :
    ∃ (X Y : Fin n → FlagType) (φ : X ⟶ Y), e = ComposableArrows.mk₁ ((fam n).map φ) := by
  obtain ⟨ψ, hψ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 he
  obtain ⟨⟨n₁, X⟩, ⟨n₂, Y⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h1 : (NFin.{1}).map ψ.op (NFin.pt n) = ComposableArrows.mk₁ (𝟙 (FinPtd.of.{1} n)) :=
    ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  have hp : ComposableArrows.mk₁ (𝟙 (FinPtd.of.{1} n)) = ComposableArrows.mk₁ (index.map f) :=
    h1.symm.trans (hψ.trans (nerveMap_app_mk₁ index f))
  obtain ⟨h₁, h₂, hf⟩ := (mk₁_eq_mk₁_iff _ _).1 hp
  obtain rfl : n = n₁ := congrArg ULift.down h₁
  obtain rfl : n = n₂ := congrArg ULift.down h₂
  have e1 : eqToHom h₁ = 𝟙 _ := rfl
  have e2 : eqToHom h₂.symm = 𝟙 _ := rfl
  have hf' : f.index = some :=
    (hf.trans ((congrArg₂ (fun a b => a ≫ index.map f ≫ b) e1 e2).trans
      ((Category.id_comp _).trans (Category.comp_id _)))).symm
  let φ : X ⟶ Y := fun i =>
    ⟨⟨fun h => by
        obtain ⟨k, hk, hx⟩ := (f.flag_iff i).1 h
        exact Option.some.inj ((congrFun hf' k).symm.trans hk) ▸ hx,
      fun h => (f.flag_iff i).2 ⟨i, congrFun hf' i, h⟩⟩,
      f.map i i (congrFun hf' i)⟩
  refine ⟨X, Y, φ, congrArg ComposableArrows.mk₁ (hom_ext hf' fun i j h h' y => ?_)⟩
  obtain rfl : i = j := Option.some.inj h'
  rfl

/-- The nerve of the functor from tuples takes values in the fibre over `⟨n⟩`. -/
theorem range_nerveMap_fam_le (n : ℕ) :
    Subcomplex.range (nerveMap (fam n)) ≤ fibre proj (NFin.pt n) :=
  range_le_fibre proj _ _ (nerveMap_const (J := Fin n → FlagType) (FinPtd.of.{1} n))

/-- The nerve of the functor from flagged sets takes values in the underlying
infinity-category. -/
theorem range_nerveMap_single_le :
    Subcomplex.range (nerveMap single) ≤ underlying proj :=
  range_le_fibre proj _ _ (nerveMap_const (J := FlagType) (FinPtd.of.{1} 1))

/-- The functor from tuples is faithful. -/
instance fam_faithful (n : ℕ) : (fam n).Faithful where
  map_injective {X Y} φ ψ h := funext fun i => FlagType.hom_ext fun y => by
    have key : ∀ g g' : (fam n).obj X ⟶ (fam n).obj Y, g = g' →
        ∀ (hg : g.index i = some i) (hg' : g'.index i = some i),
          g.map i i hg y = g'.map i i hg' y := by
      rintro g _ rfl _ _
      rfl
    exact key _ _ h rfl rfl

/-- The functor from tuples is injective on objects. -/
theorem fam_obj_injective (n : ℕ) : Function.Injective (fam n).obj := fun _ _ h =>
  eq_of_heq (FlagFam.mk.inj h).2

/-- The functor from flagged sets is faithful. -/
instance single_faithful : single.Faithful where
  map_injective {A B} φ ψ h := FlagType.hom_ext fun y => by
    have key : ∀ g g' : single.obj A ⟶ single.obj B, g = g' →
        ∀ (hg : g.index (0 : Fin 1) = some (0 : Fin 1))
          (hg' : g'.index (0 : Fin 1) = some (0 : Fin 1)),
          g.map (0 : Fin 1) (0 : Fin 1) hg y = g'.map (0 : Fin 1) (0 : Fin 1) hg' y := by
      rintro g _ rfl _ _
      rfl
    exact key _ _ h rfl rfl

/-- The functor from flagged sets is injective on objects. -/
theorem single_obj_injective : Function.Injective single.obj := fun _ _ h =>
  congrFun (eq_of_heq (FlagFam.mk.inj h).2) 0

/-- The fibre over `⟨n⟩` is the nerve of the category of tuples of flagged sets. -/
noncomputable def fibreIso (n : ℕ) :
    nerve (Fin n → FlagType) ≅ (fibre proj (NFin.pt n) : SSet.{1}) :=
  haveI : IsIso (Subcomplex.lift (nerveMap (fam n)) (range_nerveMap_fam_le n)) :=
    isIso_lift_nerveMap (fam n) (fam_obj_injective n) _ _
      (fun y hy => by
        obtain ⟨X, rfl⟩ := exists_of_mem_fibre_zero y hy
        exact ⟨ComposableArrows.mk₀ X, nerveMap_app_mk₀ _ _⟩)
      (fun y hy => by
        obtain ⟨X, Y, φ, rfl⟩ := exists_of_mem_fibre_one y hy
        exact ⟨ComposableArrows.mk₁ φ, nerveMap_app_mk₁ _ _⟩)
  asIso (Subcomplex.lift (nerveMap (fam n)) (range_nerveMap_fam_le n))

/-- The isomorphism to the fibre followed by the inclusion is the nerve of the functor from
tuples. -/
theorem fibreIso_hom_ι (n : ℕ) :
    (fibreIso n).hom ≫ (fibre proj (NFin.pt n)).ι = nerveMap (fam n) :=
  rfl

/-- The underlying infinity-category is the nerve of the category of flagged sets. -/
noncomputable def underlyingIso : nerve FlagType ≅ (underlying proj : SSet.{1}) :=
  haveI : IsIso (Subcomplex.lift (nerveMap single) range_nerveMap_single_le) :=
    isIso_lift_nerveMap single single_obj_injective _ _
      (fun y hy => by
        obtain ⟨X, rfl⟩ := exists_of_mem_fibre_zero y hy
        obtain ⟨A, rfl⟩ : ∃ A, X = fun _ => A :=
          ⟨X 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
        exact ⟨ComposableArrows.mk₀ A, nerveMap_app_mk₀ _ _⟩)
      (fun y hy => by
        obtain ⟨X, Y, φ, rfl⟩ := exists_of_mem_fibre_one y hy
        obtain ⟨A, rfl⟩ : ∃ A, X = fun _ => A :=
          ⟨X 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
        obtain ⟨B, rfl⟩ : ∃ B, Y = fun _ => B :=
          ⟨Y 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
        refine ⟨ComposableArrows.mk₁ (φ 0), (nerveMap_app_mk₁ _ _).trans
          (congrArg ComposableArrows.mk₁ (hom_ext rfl fun i j h h' y => ?_))⟩
        obtain rfl : i = j := Option.some.inj h'
        change Fin 1 at i
        fin_cases i
        rfl)
  asIso (Subcomplex.lift (nerveMap single) range_nerveMap_single_le)

/-- The isomorphism to the underlying infinity-category followed by the inclusion is the nerve
of the functor from flagged sets. -/
theorem underlyingIso_hom_ι : underlyingIso.hom ≫ (underlying proj).ι = nerveMap single :=
  rfl

/-- The map `ρ^i` keeps only the point `i`. -/
theorem eq_of_rho_eq_some {n : ℕ} {i k : Fin n} {j : Fin 1}
    (h : FinPtd.rho.{1} n i k = some j) : k = i := by
  by_contra hki
  exact absurd ((if_neg hki).symm.trans h) (by simp)

/-- The morphism from a tuple to the one-member family of its member of index `i`. -/
def evalHom {n : ℕ} (i : Fin n) (X : Fin n → FlagType) :
    (fam n).obj X ⟶ single.obj (X i) where
  index := FinPtd.rho.{1} n i
  flag_iff _ :=
    ⟨fun h => ⟨i, (if_pos rfl).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _)), h⟩,
      fun ⟨k, hk, h⟩ => by
        by_cases hki : k = i
        · exact hki ▸ h
        · exact absurd ((if_neg hki).symm.trans hk) (by simp)⟩
  map k _ h y :=
    Squash.mk (Eq.ndrec (motive := fun k => (X k).mem) y (eq_of_rho_eq_some h).symm)

/-- The edge of the morphism to the member of index `i` is coCartesian. -/
theorem isCoCartesianEdge_evalHom {n : ℕ} (i : Fin n) (X : Fin n → FlagType) :
    IsCoCartesianEdge proj (ComposableArrows.mk₁ (evalHom i X)) := by
  refine isCoCartesianEdge_of_bijective _
    (fun j y k => Eq.ndrec (motive := fun k => (X k).mem) y (eq_of_rho_eq_some k.2).symm)
    (fun _ _ _ _ => rfl) fun j => ⟨fun y y' h => ?_, fun x => ⟨x ⟨i, ?_⟩, funext fun k => ?_⟩⟩
  · exact congrFun h ⟨i, (if_pos rfl).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))⟩
  · exact (if_pos rfl).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  · obtain ⟨k, hk⟩ := k
    obtain rfl : k = i := eq_of_rho_eq_some hk
    rfl

/-- The morphisms to the members of index `i`, as a natural transformation. -/
def evalTransformation (n : ℕ) (i : Fin n) :
    fam n ⟶ Pi.eval (fun _ : Fin n => FlagType) i ⋙ single where
  app X := evalHom i X
  naturality X Y φ := by
    refine hom_ext (funext fun j => (Option.bind_fun_some _).symm) fun k j h h' y => ?_
    have hρ : FinPtd.rho.{1} n i k = some j := h
    obtain rfl : k = i := eq_of_rho_eq_some hρ
    refine (compMap_eq ((fam n).map φ) (evalHom k Y) h rfl hρ y).trans
      ((compMap_eq (evalHom k X) (single.map (φ k)) h' hρ rfl y).trans ?_).symm
    change Squash.bind _ _ ((φ k).map y) = Squash.cast (fun h => h) ((φ k).map y)
    generalize (φ k).map y = q
    induction q using Quot.ind with
    | mk a => rfl

/-- The morphisms to the members of index `i` lie over `ρ^i`. -/
theorem transformationFunctor_evalTransformation_comp_index (n : ℕ) (i : Fin n) :
    transformationFunctor (evalTransformation n i) ⋙ index =
      CategoryTheory.Prod.fst (Fin 2) (Fin n → FlagType) ⋙
        ComposableArrows.mk₁ (FinPtd.rho.{1} n i) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨k, X⟩
    fin_cases k <;> rfl
  · rintro ⟨k, X⟩ ⟨l, Y⟩ ⟨f, g⟩
    fin_cases k <;> fin_cases l
    · exact heq_of_eq rfl
    · exact heq_of_eq (funext fun a => Option.bind_fun_some (FinPtd.rho.{1} n i a))
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq rfl

/-- Taking the member of index `i` is a functor associated to the edge `ρ^i`. -/
theorem isAssociatedFunctor_rho (n : ℕ) (i : Fin n) :
    IsAssociatedFunctor proj (NFin.rho n i)
      ((fibreIso n).inv ≫ nerveMap (Pi.eval (fun _ : Fin n => FlagType) i) ≫
        underlyingIso.hom) :=
  isAssociatedFunctor_of_transformation index (FinPtd.rho.{1} n i)
    (Pi.eval (fun _ : Fin n => FlagType) i) (evalTransformation n i)
    (fibreIso n) (fibreIso_hom_ι n) underlyingIso underlyingIso_hom_ι
    (transformationFunctor_evalTransformation_comp_index n i)
    (fun X => isCoCartesianEdge_evalHom i X)

/-- The families of flagged sets are a symmetric monoidal infinity-category. -/
theorem isSymmetricMonoidal_proj : IsSymmetricMonoidal proj where
  isCoCartesianFibration := isCoCartesianFibration_proj
  segal n := by
    refine ⟨fun i => (fibreIso n).inv ≫ nerveMap (Pi.eval (fun _ : Fin n => FlagType) i) ≫
      underlyingIso.hom, fun i => isAssociatedFunctor_rho n i, ?_⟩
    have h1 : IsIso (Pi.lift fun i : Fin n => nerveMap (Pi.eval (fun _ : Fin n => FlagType) i)) :=
      isIso_pi_lift_nerveMap_eval _
    have h2 : (Pi.lift fun i : Fin n => (fibreIso n).inv ≫
          nerveMap (Pi.eval (fun _ : Fin n => FlagType) i) ≫ underlyingIso.hom) =
        (fibreIso n).inv ≫
          (Pi.lift fun i : Fin n => nerveMap (Pi.eval (fun _ : Fin n => FlagType) i)) ≫
            Limits.Pi.map (fun _ : Fin n => underlyingIso.hom) := by
      refine Limits.Pi.hom_ext _ _ fun i => ?_
      simp
    rw [h2]
    have : InnerFibration proj := isCoCartesianFibration_proj.1
    exact isEquivalence_of_isIso _

/-- The flagged sets with one tensor product: the pullback of their families along the cut
functor. -/
noncomputable abbrev deltaProj : pullback proj (NDelta.cut.{1} 1) ⟶ NDelta.{1} 1 :=
  pullback.snd _ _

/-- The square defining the flagged sets with one tensor product is a pullback square. -/
theorem isPullback_deltaProj :
    IsPullback (pullback.fst proj (NDelta.cut.{1} 1)) deltaProj proj (NDelta.cut.{1} 1) :=
  IsPullback.of_hasPullback _ _

/-- The flagged sets with one tensor product are a monoidal infinity-category. -/
theorem isDeltaMonoidal_deltaProj : IsDeltaMonoidal 1 deltaProj :=
  isDeltaMonoidal_of_isPullback_cut isPullback_deltaProj isSymmetricMonoidal_proj

end FlagFam

end InfinityCat
