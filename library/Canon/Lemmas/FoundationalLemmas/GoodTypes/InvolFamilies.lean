import Canon.Lemmas.FoundationalLemmas.GoodTypes.FreeInvolutions
import Canon.Lemmas.InfinityCat.NerveProduct
import Canon.Lemmas.InfinityCat.TypeFamiliesPush
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal

/-!
# Involutions without fixed points, with disjoint union

Types with an involution without fixed point contain the empty type and are closed under
disjoint unions, so that their finite families, with the morphisms of families of types that
commute with the involutions, are the operators of a symmetric monoidal infinity-category.

## Main definitions and results

* `FoundationalLemmas.GoodTypes.InvolFam`: the category of these families.
* `FoundationalLemmas.GoodTypes.InvolFam.isSymmetricMonoidal_proj`: its nerve is a symmetric
  monoidal infinity-category over the nerve of pointed finite sets.
* `FoundationalLemmas.GoodTypes.InvolFam.exists_iso_eval_of_isAssociatedFunctor`,
  `FoundationalLemmas.GoodTypes.InvolFam.exists_iso_sigma_of_isAssociatedFunctor`: the functors
  of the edges `ρ` take one member and those of the folds take the disjoint union.
-/

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat

namespace FoundationalLemmas.GoodTypes

/-- A finite family of types with involutions without fixed points. -/
structure InvolFam : Type 1 where
  /-- The number of members. -/
  card : ℕ
  /-- The members. -/
  mem : Fin card → FreeInvol

namespace InvolFam

/-- The family of types. -/
abbrev toFam (X : InvolFam) : TypeFam := ⟨X.card, fun i => (X.mem i).carrier⟩

/-- The involution on the disjoint union of the members. -/
def totalFlip (X : InvolFam) (x : X.toFam.total) : X.toFam.total := ⟨x.1, (X.mem x.1).flip x.2⟩

/-- The morphisms are those of the families of types that commute with the involutions. -/
instance category : Category.{0} InvolFam where
  Hom X Y := {f : X.toFam ⟶ Y.toFam // ∀ x, f.1.2 (X.totalFlip x) = (f.1.2 x).map Y.totalFlip}
  id _ := ⟨𝟙 _, fun _ => rfl⟩
  comp {X Y Z} f g := ⟨f.1 ≫ g.1, fun x => by
    rw [TypeFam.comp_snd, TypeFam.comp_snd, f.2]
    cases f.1.1.2 x with
    | none => rfl
    | some y => exact g.2 y⟩

/-- Forgetting the involutions. -/
def forget : InvolFam ⥤ TypeFam where
  obj := toFam
  map f := f.1

/-- The index set of a family. -/
def index : InvolFam ⥤ FinPtd.{1} :=
  forget ⋙ TypeFam.index

/-- The map to the nerve of pointed finite sets. -/
def proj : nerve InvolFam ⟶ NFin.{1} :=
  nerveMap index

/-- A morphism of families whose partial map is a bijection onto the disjoint union of the
target has a coCartesian edge. -/
theorem isCoCartesianEdge_of_bijective {X Y : InvolFam} (f : X ⟶ Y)
    (hf : ∀ y : Y.toFam.total, ∃! x, f.1.1.2 x = some y) :
    IsCoCartesianEdge proj (ComposableArrows.mk₁ f) := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff index f).2 fun Z g u hu => ?_
  obtain ⟨h, ⟨h₁, h₂⟩, hh⟩ := TypeFam.existsUnique_of_bijective f.1 hf g.1 u hu
  have key : ∀ x y, f.1.1.2 x = some y → g.1.1.2 x = h.1.2 y := fun x y hxy => by
    rw [← h₂, TypeFam.comp_snd, hxy]
    rfl
  have hflip : ∀ y, h.1.2 (Y.totalFlip y) = (h.1.2 y).map Z.totalFlip := fun y => by
    obtain ⟨x, hx, -⟩ := hf y
    rw [← key x y hx, ← key (X.totalFlip x) _ ((f.2 x).trans (congrArg (Option.map _) hx)), g.2]
  exact ⟨⟨h, hflip⟩, ⟨h₁, Subtype.ext h₂⟩, fun h' hh' =>
    Subtype.ext (hh h'.1 ⟨hh'.1, congrArg Subtype.val hh'.2⟩)⟩

/-- The disjoint union of types with involutions without fixed points. -/
def sigmaObj {ι : Type} (X : ι → FreeInvol) : FreeInvol where
  carrier := Σ i, (X i).carrier
  flip x := ⟨x.1, (X x.1).flip x.2⟩
  flip_flip x := Sigma.ext rfl (heq_of_eq ((X x.1).flip_flip x.2))
  flip_ne x h := (X x.1).flip_ne x.2 (eq_of_heq (Sigma.ext_iff.1 h).2)

/-- The pushforward of a family along a pointed map: its members are disjoint unions. -/
def push {m k : ℕ} (α : Fin m → Option (Fin k)) (X : Fin m → FreeInvol) : InvolFam :=
  ⟨k, fun j => sigmaObj fun i : {i // α i = some j} => X i.1⟩

/-- The morphism to the pushforward. -/
def toPush (X : InvolFam) {k : ℕ} (α : Fin X.card → Option (Fin k)) : X ⟶ push α X.mem :=
  ⟨TypeFam.toPush α fun i => (X.mem i).carrier, fun ⟨i, a⟩ => by
    change TypeFam.toPushFun α (fun i => (X.mem i).carrier) ⟨i, (X.mem i).flip a⟩ =
      (TypeFam.toPushFun α (fun i => (X.mem i).carrier) ⟨i, a⟩).map _
    cases h : α i with
    | none =>
      rw [TypeFam.toPushFun_of_eq_none α _ h, TypeFam.toPushFun_of_eq_none α _ h]
      rfl
    | some j =>
      erw [TypeFam.toPushFun_mk α (fun i => (X.mem i).carrier) ⟨i, h⟩,
        TypeFam.toPushFun_mk α (fun i => (X.mem i).carrier) ⟨i, h⟩]
      rfl⟩

/-- The map to pointed finite sets is a coCartesian fibration. -/
theorem isCoCartesianFibration_proj : IsCoCartesianFibration proj := by
  refine ⟨innerFibration_nerveMap index, fun x f hxf => ?_⟩
  obtain ⟨c, b, α, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hc : c = index.obj X := congrArg (fun s : ComposableArrows FinPtd 0 => s.obj 0) hxf
  subst hc
  exact ⟨ComposableArrows.mk₁ (toPush X α), ComposableArrows.ext₀ rfl,
    nerveMap_app_mk₁ index (toPush X α),
    isCoCartesianEdge_of_bijective _ (TypeFam.existsUnique_toPushFun α fun i => (X.mem i).carrier)⟩

/-! ### The fibres and the Segal condition -/

/-- The tuples of objects as families. -/
def fam (n : ℕ) : (Fin n → FreeInvol) ⥤ InvolFam where
  obj X := ⟨n, X⟩
  map {X Y} φ := ⟨(TypeFam.fam n).map (X := fun i => (X i).carrier)
      (Y := fun i => (Y i).carrier) fun i => ↾(φ i).1,
    fun x => congrArg (fun a => some (Sigma.mk x.1 a)) ((φ x.1).2 x.2)⟩

/-- An object as a family with one member. -/
def single : FreeInvol ⥤ InvolFam where
  obj A := ⟨1, fun _ => A⟩
  map φ := ⟨TypeFam.single.map (↾φ.1), fun x => congrArg (fun a => some (Sigma.mk x.1 a)) (φ.2 x.2)⟩

/-- A vertex of the fibre over `⟨n⟩` is a tuple of objects. -/
theorem exists_of_mem_fibre_zero {n : ℕ} (x : (nerve InvolFam) _⦋0⦌)
    (hx : x ∈ (fibre proj (NFin.pt n)).obj (op ⦋0⦌)) :
    ∃ X : Fin n → FreeInvol, x = ComposableArrows.mk₀ ((fam n).obj X) := by
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
  obtain ⟨⟨n', X'⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hcard : n' = n :=
    (congrArg (fun s : ComposableArrows FinPtd.{1} 0 => (s.obj 0).down) hφ).symm
  subst hcard
  exact ⟨X', rfl⟩

/-- An edge of the fibre over `⟨n⟩` is a tuple of morphisms. -/
theorem exists_of_mem_fibre_one {n : ℕ} (e : (nerve InvolFam) _⦋1⦌)
    (he : e ∈ (fibre proj (NFin.pt n)).obj (op ⦋1⦌)) :
    ∃ (X Y : Fin n → FreeInvol) (φ : X ⟶ Y), e = ComposableArrows.mk₁ ((fam n).map φ) := by
  obtain ⟨⟨n₁, X'⟩, ⟨n₂, Y'⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have he' : (nerveMap forget).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈
      (fibre TypeFam.proj (NFin.pt n)).obj (op ⦋1⦌) := he
  obtain ⟨A, B, φ, hφ⟩ := TypeFam.exists_of_mem_fibre_one _ he'
  obtain ⟨h₁, h₂, hf⟩ := (mk₁_eq_mk₁_iff _ _).1 ((nerveMap_app_mk₁ forget f).symm.trans hφ)
  obtain rfl : n₁ = n := congrArg TypeFam.card h₁
  obtain rfl : n₂ = n₁ := congrArg TypeFam.card h₂
  obtain rfl : (fun i => (X' i).carrier) = A := eq_of_heq (TypeFam.mk.inj h₁).2
  obtain rfl : (fun i => (Y' i).carrier) = B := eq_of_heq (TypeFam.mk.inj h₂).2
  have hf' : f.1 = (TypeFam.fam n₂).map φ :=
    hf.trans ((Category.id_comp _).trans (Category.comp_id _))
  refine ⟨X', Y', fun i => ⟨⇑(ConcreteCategory.hom (φ i)), fun a => ?_⟩,
    congrArg ComposableArrows.mk₁ (Subtype.ext hf')⟩
  have h := f.2 ⟨i, a⟩
  rw [hf'] at h
  exact eq_of_heq (Sigma.ext_iff.1 (Option.some.inj h)).2

/-- The functor from tuples is injective on objects. -/
theorem fam_obj_injective (n : ℕ) : Function.Injective (fam n).obj := fun _ _ h =>
  eq_of_heq (InvolFam.mk.inj h).2

/-- The functor from tuples is faithful. -/
instance fam_faithful (n : ℕ) : (fam n).Faithful where
  map_injective {X Y} φ ψ h := funext fun i => Subtype.ext (congrArg
    (fun a : (fun j => (X j).carrier) i ⟶ (fun j => (Y j).carrier) i => ⇑(ConcreteCategory.hom a))
    (congrFun ((TypeFam.fam n).map_injective (X := fun j => (X j).carrier)
      (Y := fun j => (Y j).carrier) (a₁ := fun j => ↾(φ j).1) (a₂ := fun j => ↾(ψ j).1)
      (congrArg Subtype.val h)) i))

/-- The functor from single objects is injective on objects. -/
theorem single_obj_injective : Function.Injective single.obj := fun _ _ h =>
  congrFun (eq_of_heq (InvolFam.mk.inj h).2) 0

/-- The functor from single objects is faithful. -/
instance single_faithful : single.Faithful where
  map_injective {A B} φ ψ h := Subtype.ext (congrArg
    (fun a : A.carrier ⟶ B.carrier => ⇑(ConcreteCategory.hom a))
    (TypeFam.single.map_injective (a₁ := ↾φ.1) (a₂ := ↾ψ.1) (congrArg Subtype.val h)))

/-- The nerve of the functor from tuples takes values in the fibre over `⟨n⟩`. -/
theorem range_nerveMap_fam_le (n : ℕ) :
    Subcomplex.range (nerveMap (fam n)) ≤ fibre proj (NFin.pt n) :=
  range_le_fibre proj _ _ (nerveMap_const (J := Fin n → FreeInvol) (FinPtd.of.{1} n))

/-- The nerve of the functor from single objects takes values in the underlying
infinity-category. -/
theorem range_nerveMap_single_le : Subcomplex.range (nerveMap single) ≤ underlying proj :=
  range_le_fibre proj _ _ (nerveMap_const (J := FreeInvol) (FinPtd.of.{1} 1))

/-- The fibre over `⟨n⟩` is the nerve of the category of tuples. -/
noncomputable def fibreIso (n : ℕ) :
    nerve (Fin n → FreeInvol) ≅ (fibre proj (NFin.pt n) : SSet.{1}) :=
  haveI : IsIso (Subcomplex.lift (nerveMap (fam n)) (range_nerveMap_fam_le n)) :=
    isIso_lift_nerveMap (fam n) (fam_obj_injective n) _ _
      (fun y hy => by
        obtain ⟨X, rfl⟩ := exists_of_mem_fibre_zero y hy
        exact ⟨ComposableArrows.mk₀ X, nerveMap_app_mk₀ _ _⟩)
      (fun y hy => by
        obtain ⟨X, Y, φ, rfl⟩ := exists_of_mem_fibre_one y hy
        exact ⟨ComposableArrows.mk₁ φ, nerveMap_app_mk₁ _ _⟩)
  asIso (Subcomplex.lift (nerveMap (fam n)) (range_nerveMap_fam_le n))

/-- The isomorphism to the fibre, followed by the inclusion, is the nerve of the functor from
tuples. -/
theorem fibreIso_hom_ι (n : ℕ) :
    (fibreIso n).hom ≫ (fibre proj (NFin.pt n)).ι = nerveMap (fam n) :=
  rfl

/-- The underlying infinity-category is the nerve of the category of the objects. -/
noncomputable def underlyingIso : nerve FreeInvol ≅ (underlying proj : SSet.{1}) :=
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
        refine ⟨ComposableArrows.mk₁ (φ 0), (nerveMap_app_mk₁ _ _).trans ?_⟩
        congr 1
        refine Subtype.ext (TypeFam.hom_ext rfl (funext fun (x : Σ _ : Fin 1, A.carrier) => ?_))
        obtain ⟨i, a⟩ := x
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rfl)
  asIso (Subcomplex.lift (nerveMap single) range_nerveMap_single_le)

/-- The isomorphism to the underlying infinity-category, followed by the inclusion, is the nerve
of the functor from single objects. -/
theorem underlyingIso_hom_ι : underlyingIso.hom ≫ (underlying proj).ι = nerveMap single :=
  rfl

/-- The morphisms to the member of a given index form a natural transformation. -/
def evalTransformation (n : ℕ) (i : Fin n) :
    fam n ⟶ Pi.eval (fun _ : Fin n => FreeInvol) i ⋙ single where
  app X := ⟨TypeFam.evalHom i fun j => (X j).carrier, fun ⟨(j : Fin n), a⟩ => by
    change TypeFam.evalFun i (fun j => (X j).carrier) ⟨j, (X j).flip a⟩ =
      (TypeFam.evalFun i (fun j => (X j).carrier) ⟨j, a⟩).map _
    by_cases h : j = i
    · subst h
      erw [TypeFam.evalFun_self, TypeFam.evalFun_self]
      rfl
    · erw [TypeFam.evalFun_of_ne h, TypeFam.evalFun_of_ne h]
      rfl⟩
  naturality X Y f := Subtype.ext
    ((TypeFam.evalTransformation n i).naturality (X := fun j => (X j).carrier)
      (Y := fun j => (Y j).carrier) fun j => ↾(f j).1)

/-- The morphisms to the members of index `i` lie over `ρ^i`. -/
theorem transformationFunctor_evalTransformation_comp_index (n : ℕ) (i : Fin n) :
    transformationFunctor (evalTransformation n i) ⋙ index =
      CategoryTheory.Prod.fst (Fin 2) (Fin n → FreeInvol) ⋙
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

/-- The families are a symmetric monoidal infinity-category. -/
theorem isSymmetricMonoidal_proj : IsSymmetricMonoidal proj where
  isCoCartesianFibration := isCoCartesianFibration_proj
  segal n := by
    refine ⟨fun i => (fibreIso n).inv ≫ nerveMap (Pi.eval (fun _ : Fin n => FreeInvol) i) ≫
      underlyingIso.hom, fun i => isAssociatedFunctor_of_transformation index
        (FinPtd.rho.{1} n i) (Pi.eval (fun _ : Fin n => FreeInvol) i) (evalTransformation n i)
        (fibreIso n) (fibreIso_hom_ι n) underlyingIso underlyingIso_hom_ι
        (transformationFunctor_evalTransformation_comp_index n i)
        (fun X => isCoCartesianEdge_of_bijective _
          (TypeFam.existsUnique_evalFun i fun j => (X j).carrier)), ?_⟩
    have h1 : IsIso (Pi.lift fun i : Fin n =>
        nerveMap (Pi.eval (fun _ : Fin n => FreeInvol) i)) :=
      isIso_pi_lift_nerveMap_eval _
    have h2 : (Pi.lift fun i : Fin n => (fibreIso n).inv ≫
          nerveMap (Pi.eval (fun _ : Fin n => FreeInvol) i) ≫ underlyingIso.hom) =
        (fibreIso n).inv ≫
          (Pi.lift fun i : Fin n => nerveMap (Pi.eval (fun _ : Fin n => FreeInvol) i)) ≫
            Limits.Pi.map (fun _ : Fin n => underlyingIso.hom) :=
      Limits.Pi.hom_ext _ _ fun i => by simp
    rw [h2]
    have : InnerFibration proj := isCoCartesianFibration_proj.1
    exact isEquivalence_of_isIso _

/-- The disjoint union of a tuple, as a functor. -/
def sigmaFunctor (n : ℕ) : (Fin n → FreeInvol) ⥤ FreeInvol where
  obj X := sigmaObj X
  map φ := ⟨fun x => ⟨x.1, (φ x.1).1 x.2⟩, fun x => congrArg (Sigma.mk x.1) ((φ x.1).2 x.2)⟩

/-- The morphisms to the disjoint unions form a natural transformation. -/
def foldTransformation (n : ℕ) : fam n ⟶ sigmaFunctor n ⋙ single where
  app X := ⟨TypeFam.foldHom fun j => (X j).carrier, fun _ => rfl⟩
  naturality X Y f := Subtype.ext
    ((TypeFam.foldTransformation n).naturality (X := fun j => (X j).carrier)
      (Y := fun j => (Y j).carrier) fun j => ↾(f j).1)

/-- The morphisms to the disjoint unions lie over the fold. -/
theorem transformationFunctor_foldTransformation_comp_index (n : ℕ) :
    transformationFunctor (foldTransformation n) ⋙ index =
      CategoryTheory.Prod.fst (Fin 2) (Fin n → FreeInvol) ⋙
        ComposableArrows.mk₁ (FinPtd.fold.{1} n) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨k, X⟩
    fin_cases k <;> rfl
  · rintro ⟨k, X⟩ ⟨l, Y⟩ ⟨f, g⟩
    fin_cases k <;> fin_cases l
    · exact heq_of_eq rfl
    · exact heq_of_eq (funext fun a => Option.bind_fun_some (FinPtd.fold.{1} n a))
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq rfl

/-- Every functor associated to `ρ^i` is the nerve of a functor isomorphic to taking the member
of index `i`. -/
theorem exists_iso_eval_of_isAssociatedFunctor (n : ℕ) (i : Fin n)
    {F : (fibre proj (NFin.pt n) : SSet.{1}) ⟶ underlying proj}
    (hF : IsAssociatedFunctor proj (NFin.rho n i) F) :
    ∃ Φ : (Fin n → FreeInvol) ⥤ FreeInvol,
      Nonempty (Φ ≅ Pi.eval (fun _ : Fin n => FreeInvol) i) ∧
      F = (fibreIso n).inv ≫ nerveMap Φ ≫ underlyingIso.hom :=
  exists_iso_of_isAssociatedFunctor index (FinPtd.rho.{1} n i)
    (Pi.eval (fun _ : Fin n => FreeInvol) i) (evalTransformation n i)
    (fibreIso n) (fibreIso_hom_ι n) underlyingIso underlyingIso_hom_ι
    (transformationFunctor_evalTransformation_comp_index n i)
    (fun X => isCoCartesianEdge_of_bijective _
      (TypeFam.existsUnique_evalFun i fun j => (X j).carrier)) hF

/-- Every functor associated to the fold is the nerve of a functor isomorphic to the disjoint
union. -/
theorem exists_iso_sigma_of_isAssociatedFunctor (n : ℕ)
    {T : (fibre proj (NFin.pt n) : SSet.{1}) ⟶ underlying proj}
    (hT : IsAssociatedFunctor proj (NFin.fold n) T) :
    ∃ Φ : (Fin n → FreeInvol) ⥤ FreeInvol, Nonempty (Φ ≅ sigmaFunctor n) ∧
      T = (fibreIso n).inv ≫ nerveMap Φ ≫ underlyingIso.hom :=
  exists_iso_of_isAssociatedFunctor index (FinPtd.fold.{1} n) (sigmaFunctor n)
    (foldTransformation n) (fibreIso n) (fibreIso_hom_ι n) underlyingIso underlyingIso_hom_ι
    (transformationFunctor_foldTransformation_comp_index n)
    (fun X => isCoCartesianEdge_of_bijective _ fun (y : Σ _ : Fin 1, Σ j, (X j).carrier) => by
      obtain ⟨j, a⟩ := y
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact ⟨a, rfl, fun b hb => congrArg (fun z : Σ _ : Fin 1, Σ j, (X j).carrier => z.2)
        (Option.some.inj hb)⟩) hT

end InvolFam

end FoundationalLemmas.GoodTypes
