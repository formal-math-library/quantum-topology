import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.LabelledFamilies
import Canon.Lemmas.InfinityCat.NerveBijective
import Canon.Lemmas.InfinityCat.NerveProduct
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# Families with labelled equalities form a symmetric monoidal infinity-category

The fibre of the families with labelled equalities over `{*, 1, …, n}` is the category of
families of `n` numbers, which is the `n`-fold power of the category of numbers, and
pushforward along a pointed map gives the functor associated to its edge.  The family of the
one number `0` is a unit object and is initial among numbers, whatever the labels.

## Main definitions and results

* `InfinityCat.LabFam.Fibre A n`, `InfinityCat.LabFam.fibreIso`: the fibres.
* `InfinityCat.LabFam.liftFunctor`: for a diagram of pointed finite sets under `{*, 1, …, n}`,
  the functor of the pushforwards of families of `n` numbers.
* `InfinityCat.LabFam.isSymmetricMonoidal_proj`
* `InfinityCat.LabFam.exists_isStronglyInitial_unit`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace LabFam

variable {A : Type} [AddCommMonoid A]

/-- A family of `n` natural numbers. -/
@[ext]
structure Fibre (A : Type) (n : ℕ) : Type where
  /-- The members of the family. -/
  mem : Fin n → ℕ

/-- The morphisms of families of `n` numbers: those over the identity. -/
instance Fibre.category (n : ℕ) : Category.{0} (Fibre A n) where
  Hom x y := {f : (⟨n, x.mem⟩ : LabFam A) ⟶ ⟨n, y.mem⟩ // f.map = some}
  id x := ⟨𝟙 _, rfl⟩
  comp f g := ⟨f.1 ≫ g.1, by
    funext a
    change (f.1.map a).bind g.1.map = some a
    rw [f.2, g.2]
    rfl⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The inclusion of the families of `n` numbers in all families. -/
def fibreIncl (n : ℕ) : Fibre A n ⥤ LabFam A where
  obj x := ⟨n, x.mem⟩
  map f := f.1

/-- The inclusion of the families of `n` numbers is injective on objects. -/
theorem fibreIncl_obj_injective (n : ℕ) : Function.Injective (fibreIncl (A := A) n).obj := by
  rintro ⟨x⟩ ⟨y⟩ h
  exact congrArg Fibre.mk (eq_of_heq (LabFam.mk.inj h).2)

/-- The inclusion of the families of `n` numbers is faithful. -/
instance fibreIncl_faithful (n : ℕ) : (fibreIncl (A := A) n).Faithful where
  map_injective h := Subtype.ext h

/-- The inclusion of the families of `n` numbers lies over the point `{*, 1, …, n}`. -/
theorem fibreIncl_comp_index (n : ℕ) :
    fibreIncl (A := A) n ⋙ index A = (Functor.const _).obj (FinPtd.of n) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => by
    simp only [Functor.const_obj_map]
    exact f.2.trans rfl

/-- The nerve of the inclusion of the families of `n` numbers takes values in the fibre. -/
theorem range_nerveMap_fibreIncl_le (n : ℕ) :
    Subcomplex.range (nerveMap (fibreIncl (A := A) n)) ≤ fibre (proj A) (NFin.pt n) :=
  range_le_fibre (proj A) _ _ ((congrArg nerveMap (fibreIncl_comp_index n)).trans
    (nerveMap_const (J := Fibre A n) (FinPtd.of.{0} n)))

/-- A vertex of the fibre over `{*, 1, …, n}` is a family of `n` numbers. -/
theorem exists_of_mem_fibre_zero {n : ℕ} (x : (nerve (LabFam A)) _⦋0⦌)
    (hx : x ∈ (fibre (proj A) (NFin.pt n)).obj (op ⦋0⦌)) :
    ∃ y : Fibre A n, x = ComposableArrows.mk₀ ((fibreIncl n).obj y) := by
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hcard : X.card = n :=
    (congrArg (fun s : ComposableArrows FinPtd.{0} 0 => (s.obj 0).down) hφ).symm
  obtain ⟨n', y⟩ := X
  change n' = n at hcard
  subst hcard
  exact ⟨⟨y⟩, rfl⟩

/-- An edge of the fibre over `{*, 1, …, n}` is a morphism of families of `n` numbers. -/
theorem exists_of_mem_fibre_one {n : ℕ} (e : (nerve (LabFam A)) _⦋1⦌)
    (he : e ∈ (fibre (proj A) (NFin.pt n)).obj (op ⦋1⦌)) :
    ∃ (x y : Fibre A n) (φ : x ⟶ y), e = ComposableArrows.mk₁ ((fibreIncl n).map φ) := by
  obtain ⟨ψ, hψ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 he
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h1 : (NFin.{0}).map ψ.op (NFin.pt n) = ComposableArrows.mk₁ (𝟙 (FinPtd.of.{0} n)) :=
    ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  have hp : ComposableArrows.mk₁ (𝟙 (FinPtd.of.{0} n)) =
      ComposableArrows.mk₁ ((index A).map f) :=
    h1.symm.trans (hψ.trans (nerveMap_app_mk₁ (index A) f))
  obtain ⟨h₁, h₂, hf⟩ := (mk₁_eq_mk₁_iff _ _).1 hp
  obtain ⟨n₁, x⟩ := X
  obtain ⟨n₂, y⟩ := Y
  obtain rfl : n = n₁ := congrArg ULift.down h₁
  obtain rfl : n = n₂ := congrArg ULift.down h₂
  have e1 : eqToHom h₁ = 𝟙 _ := rfl
  have e2 : eqToHom h₂.symm = 𝟙 _ := rfl
  have hf' : f.map = some :=
    (hf.trans ((congrArg₂ (fun a b => a ≫ (index A).map f ≫ b) e1 e2).trans
      ((Category.id_comp _).trans (Category.comp_id _)))).symm
  exact ⟨⟨x⟩, ⟨y⟩, ⟨f, hf'⟩, rfl⟩

/-- The nerve of the category of families of `n` numbers is the fibre over `{*, 1, …, n}`. -/
noncomputable def fibreIso (n : ℕ) :
    nerve (Fibre A n) ≅ (fibre (proj A) (NFin.pt n) : SSet.{0}) :=
  haveI : IsIso (Subcomplex.lift (nerveMap (fibreIncl (A := A) n))
      (range_nerveMap_fibreIncl_le n)) :=
    isIso_lift_nerveMap (fibreIncl (A := A) n) (fibreIncl_obj_injective n) _ _
      (fun y hy => by
        obtain ⟨x, rfl⟩ := exists_of_mem_fibre_zero y hy
        exact ⟨ComposableArrows.mk₀ x, nerveMap_app_mk₀ _ _⟩)
      (fun y hy => by
        obtain ⟨x, x', φ, rfl⟩ := exists_of_mem_fibre_one y hy
        exact ⟨ComposableArrows.mk₁ φ, nerveMap_app_mk₁ _ _⟩)
  asIso (Subcomplex.lift (nerveMap (fibreIncl (A := A) n)) (range_nerveMap_fibreIncl_le n))

/-- The isomorphism onto the fibre followed by the inclusion is the nerve of the inclusion. -/
theorem fibreIso_hom_ι (n : ℕ) :
    (fibreIso (A := A) n).hom ≫ (fibre (proj A) (NFin.pt n)).ι = nerveMap (fibreIncl n) :=
  rfl

/-! ### Pushforwards of families along a diagram under a pointed finite set -/

section Lift

variable {J : Type} [Category.{0} J] {n : ℕ} (Φ : J ⥤ FinPtd.{0})
  (c : (Functor.const J).obj (FinPtd.of n) ⟶ Φ)

/-- The morphism from a family of `n` numbers to its pushforward at an object. -/
def toLift (j : J) (x : Fibre A n) :
    (⟨n, x.mem⟩ : LabFam A) ⟶ ⟨(Φ.obj j).card, SumFam.push (c.app j) x.mem⟩ :=
  toPush _ _

/-- The pointed map from a family to its pushforward is natural. -/
theorem map_comp_point {p q : J × Fibre A n} (uf : p ⟶ q) :
    (fun a => ((toLift Φ c p.1 p.2).map a).bind (Φ.map uf.1)) =
      (uf.2.1 ≫ toLift Φ c q.1 q.2).map := by
  funext a
  change (c.app p.1 a).bind (Φ.map uf.1) = (uf.2.1.map a).bind (c.app q.1)
  rw [uf.2.2]
  exact (congrFun (c.naturality uf.1) a).symm

/-- The members of a pushforward add up to it. -/
theorem toLift_push (j : J) (x : Fibre A n) (b : Fin (Φ.obj j).card) :
    SumFam.push (toLift Φ c j x).map x.mem b = SumFam.push (c.app j) x.mem b :=
  rfl

/-- The morphism of pushforwards over a morphism of the diagram and a morphism of families. -/
def liftMap {p q : J × Fibre A n} (uf : p ⟶ q) :
    (⟨(Φ.obj p.1).card, SumFam.push (c.app p.1) p.2.mem⟩ : LabFam A) ⟶
      ⟨(Φ.obj q.1).card, SumFam.push (c.app q.1) q.2.mem⟩ :=
  liftHom (toLift Φ c p.1 p.2) (toLift_push Φ c p.1 p.2) (uf.2.1 ≫ toLift Φ c q.1 q.2)
    (Φ.map uf.1) (map_comp_point Φ c uf)

/-- The morphism to the pushforward is natural. -/
theorem toLift_comp_liftMap {p q : J × Fibre A n} (uf : p ⟶ q) :
    toLift Φ c p.1 p.2 ≫ liftMap Φ c uf = uf.2.1 ≫ toLift Φ c q.1 q.2 :=
  comp_liftHom (toLift Φ c p.1 p.2) (toLift_push Φ c p.1 p.2) rfl
    (uf.2.1 ≫ toLift Φ c q.1 q.2) (Φ.map uf.1) (map_comp_point Φ c uf)

/-- For a diagram `Φ` of pointed finite sets under `{*, 1, …, n}`, the functor sending an
object of the diagram and a family of `n` numbers to the pushforward of the family, and a
morphism to the factorization through these pushforwards. -/
def liftFunctor : J × Fibre A n ⥤ LabFam A where
  obj p := ⟨(Φ.obj p.1).card, SumFam.push (c.app p.1) p.2.mem⟩
  map uf := liftMap Φ c uf
  map_id p := eq_of_comp_eq (toLift Φ c p.1 p.2) (toLift_push Φ c p.1 p.2) rfl
    (Φ.map_id p.1) ((toLift_comp_liftMap Φ c (𝟙 p)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  map_comp {p _ _} uf vg := eq_of_comp_eq (toLift Φ c p.1 p.2) (toLift_push Φ c p.1 p.2) rfl
    (Φ.map_comp uf.1 vg.1) ((toLift_comp_liftMap Φ c (uf ≫ vg)).trans
      ((Category.assoc _ _ _).trans ((congrArg (uf.2.1 ≫ ·) (toLift_comp_liftMap Φ c vg).symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ liftMap Φ c vg) (toLift_comp_liftMap Φ c uf).symm).trans
            (Category.assoc _ _ _))))))

/-- The functor of pushforwards lies over the diagram. -/
theorem liftFunctor_comp_index :
    liftFunctor (A := A) Φ c ⋙ index A = CategoryTheory.Prod.fst J (Fibre A n) ⋙ Φ :=
  rfl

end Lift

/-- The diagram with one object given by a pointed map out of `{*, 1, …, m}`. -/
def pushCone {m k : ℕ} (α : FinPtd.of.{0} m ⟶ FinPtd.of k) :
    (Functor.const (Discrete PUnit.{1})).obj (FinPtd.of.{0} m) ⟶
      (Functor.const (Discrete PUnit.{1})).obj (FinPtd.of k) :=
  (Functor.const _).map α

/-- Pushforward along a pointed map as a functor between categories of families. -/
def pushFunctor {m k : ℕ} (α : FinPtd.of.{0} m ⟶ FinPtd.of k) : Fibre A m ⥤ Fibre A k where
  obj x := ⟨SumFam.push α x.mem⟩
  map {x y} f := ⟨(liftFunctor (A := A) _ (pushCone α)).map
    (X := (⟨⟨⟩⟩, x)) (Y := (⟨⟨⟩⟩, y)) (𝟙 _, f), rfl⟩
  map_id _ := Subtype.ext ((liftFunctor (A := A) _ (pushCone α)).map_id _)
  map_comp {x y z} f g := Subtype.ext
    ((congrArg (liftFunctor (A := A) _ (pushCone α)).map
      (Prod.ext (Category.id_comp _).symm rfl)).trans
        ((liftFunctor (A := A) _ (pushCone α)).map_comp (X := (⟨⟨⟩⟩, x)) (Y := (⟨⟨⟩⟩, y))
          (Z := (⟨⟨⟩⟩, z)) (𝟙 _, f) (𝟙 _, g)))

/-- The morphisms from families to their pushforwards form a natural transformation. -/
def pushTransformation {m k : ℕ} (α : FinPtd.of.{0} m ⟶ FinPtd.of k) :
    fibreIncl (A := A) m ⟶ pushFunctor α ⋙ fibreIncl k where
  app x := toPush (⟨m, x.mem⟩ : LabFam A) α
  naturality x y f :=
    (toLift_comp_liftMap (A := A) _ (pushCone α) (p := (⟨⟨⟩⟩, x)) (q := (⟨⟨⟩⟩, y))
      (𝟙 _, f)).symm

/-- The natural transformation to the pushforwards along `α` lies over `α`. -/
theorem transformationFunctor_pushTransformation_comp_index {m k : ℕ}
    (α : FinPtd.of.{0} m ⟶ FinPtd.of k) :
    transformationFunctor (pushTransformation (A := A) α) ⋙ index A =
      CategoryTheory.Prod.fst (Fin 2) (Fibre A m) ⋙ ComposableArrows.mk₁ α := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, x⟩
    fin_cases i <;> rfl
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨f, g⟩
    fin_cases i <;> fin_cases j
    · exact heq_of_eq (g.2 : g.1.map = some)
    · refine heq_of_eq (funext fun a => ?_)
      change (toPush (⟨m, x.mem⟩ : LabFam A) α ≫ (fibreIncl k).map ((pushFunctor α).map g)).map a =
        α a
      change (α a).bind some = α a
      exact Option.bind_fun_some (α a)
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq rfl

/-- The map between fibres given by pushforward. -/
noncomputable def pushMap {m k : ℕ} (α : FinPtd.of.{0} m ⟶ FinPtd.of k) :
    (fibre (proj A) (NFin.pt m) : SSet.{0}) ⟶ fibre (proj A) (NFin.pt k) :=
  (fibreIso m).inv ≫ nerveMap (pushFunctor α) ≫ (fibreIso k).hom

/-- Pushforward along `α` is a functor associated to the edge of `α`. -/
theorem isAssociatedFunctor_pushMap {m k : ℕ} (α : FinPtd.of.{0} m ⟶ FinPtd.of k) :
    IsAssociatedFunctor (proj A) (nerve.edgeMk α) (pushMap α) :=
  isAssociatedFunctor_of_transformation (index A) α (pushFunctor α) (pushTransformation α)
    (fibreIso m) (fibreIso_hom_ι m) (fibreIso k) (fibreIso_hom_ι k)
    (transformationFunctor_pushTransformation_comp_index α)
    (fun x => isCoCartesianEdge_mk₁ (toPush (⟨m, x.mem⟩ : LabFam A) α) (fun _ => rfl) rfl)

/-- The functor taking the member at `i` of a family of `n` numbers. -/
abbrev memberFunctor (n : ℕ) (i : Fin n) : Fibre A n ⥤ Fibre A 1 :=
  pushFunctor (FinPtd.rho.{0} n i)

/-- The label of a member of a morphism is its label. -/
theorem memberFunctor_map_lab {n : ℕ} (i : Fin n) {x y : Fibre A n} (f : x ⟶ y) :
    ((memberFunctor n i).map f).1.lab 0 = f.1.lab i := by
  change (if CanLabel (fun a => (f.1.map a).bind (FinPtd.rho.{0} n i)) x.mem
    (SumFam.push (FinPtd.rho.{0} n i) y.mem) 0 then
      0 + SumFam.push (FinPtd.rho.{0} n i) f.1.lab 0 else 0) = f.1.lab i
  simp only [f.2, Option.bind_some, CanLabel, SumFam.push_rho, zero_add]
  split_ifs with h
  · rfl
  · refine (f.1.supp i fun hi => h ?_).symm
    rw [f.2, CanLabel, SumFam.push_some] at hi
    exact hi

/-- The functor taking all the members of a family. -/
def membersFunctor (n : ℕ) : Fibre A n ⥤ ∀ _ : Fin n, Fibre A 1 :=
  Functor.pi' fun i => memberFunctor n i

/-- The functor taking all the members is bijective on objects. -/
theorem membersFunctor_obj_bijective (n : ℕ) :
    Function.Bijective (membersFunctor (A := A) n).obj := by
  refine ⟨fun x y h => Fibre.ext (funext fun i => ?_),
    fun z => ⟨⟨fun i => (z i).mem 0⟩, funext fun i => Fibre.ext (funext fun b => ?_)⟩⟩
  · exact (SumFam.push_rho i x.mem 0).symm.trans
      ((congrArg (fun z : ∀ _ : Fin n, Fibre A 1 => (z i).mem 0) h).trans
        (SumFam.push_rho i y.mem 0))
  · obtain rfl : b = 0 := Subsingleton.elim _ _
    exact SumFam.push_rho i _ 0

/-- The functor taking all the members is bijective on morphisms. -/
theorem membersFunctor_map_bijective (n : ℕ) (x y : Fibre A n) :
    Function.Bijective ((membersFunctor n).map : (x ⟶ y) → _) := by
  refine ⟨fun f g h => Subtype.ext (hom_ext (f.2.trans g.2.symm) (funext fun i => ?_)),
    fun φ => ?_⟩
  · rw [← memberFunctor_map_lab i f, ← memberFunctor_map_lab i g]
    exact congrArg (fun ψ : (membersFunctor n).obj x ⟶ (membersFunctor n).obj y =>
      (ψ i).1.lab 0) h
  · have hle : ∀ i, x.mem i ≤ y.mem i := fun i => by
      have h := (φ i).1.push_le 0
      rw [(φ i).2, SumFam.push_some] at h
      exact le_of_eq_of_le (SumFam.push_rho i x.mem 0).symm (h.trans (SumFam.push_rho i y.mem 0).le)
    let f : x ⟶ y := ⟨⟨some, fun i => (congrFun (SumFam.push_some x.mem) i).le.trans (hle i),
      fun i => (φ i).1.lab 0, fun i hi => (φ i).1.supp 0 fun h => hi (by
        rw [(φ i).2, CanLabel, SumFam.push_some] at h
        simp only [membersFunctor, Functor.pi'_obj] at h
        exact ⟨(congrFun (SumFam.push_some x.mem) i).trans ((SumFam.push_rho i x.mem 0).symm.trans
          (h.1.trans (SumFam.push_rho i y.mem 0))), fun h0 => h.2 ((SumFam.push_rho i y.mem 0).trans
            h0)⟩)⟩, rfl⟩
    refine ⟨f, funext fun i => Subtype.ext (hom_ext ((φ i).2.symm) (funext fun b => ?_))⟩
    obtain rfl : b = 0 := Subsingleton.elim _ _
    exact memberFunctor_map_lab i f

/-- Families with labelled equalities form a symmetric monoidal infinity-category. -/
instance isSymmetricMonoidal_proj : IsSymmetricMonoidal (proj A) where
  isCoCartesianFibration := isCoCartesianFibration_proj
  segal n := by
    refine ⟨fun i => pushMap (m := n) (k := 1) (FinPtd.rho.{0} n i),
      fun i => isAssociatedFunctor_pushMap _, ?_⟩
    have hI := isIso_pi_lift_nerveMap_eval (fun _ : Fin n => Fibre A 1)
    have hM : IsIso (nerveMap (membersFunctor (A := A) n)) :=
      isIso_nerveMap_of_bijective _ (membersFunctor_obj_bijective n)
        (membersFunctor_map_bijective n)
    have h1 : (Pi.lift fun i : Fin n => nerveMap (memberFunctor (A := A) n i)) =
        nerveMap (membersFunctor n) ≫ Pi.lift fun i => nerveMap (Pi.eval _ i) := by
      refine Limits.Pi.hom_ext _ _ fun i => ?_
      rw [Category.assoc, Pi.lift_π, Pi.lift_π]
      rfl
    have h2 : (Pi.lift fun i : Fin n => pushMap (A := A) (m := n) (k := 1)
          (FinPtd.rho.{0} n i)) =
        (fibreIso n).inv ≫ (nerveMap (membersFunctor (A := A) n) ≫
            Pi.lift fun i => nerveMap (Pi.eval _ i)) ≫
          Limits.Pi.map (fun _ : Fin n => (fibreIso (A := A) 1).hom) := by
      rw [← h1]
      refine Limits.Pi.hom_ext _ _ fun i => ?_
      simp [pushMap]
    rw [h2]
    have : InnerFibration (proj A) := (isCoCartesianFibration_proj (A := A)).1
    exact isEquivalence_of_isIso _

/-- The one number `0` is an initial object among the numbers. -/
def isInitialZero : IsInitial (⟨fun _ => 0⟩ : Fibre A 1) :=
  IsInitial.ofUniqueHom
    (fun y => ⟨⟨some, fun b => (congrFun (SumFam.push_some (L := ℕ) _) b).le.trans (Nat.zero_le _),
      0, fun _ _ => rfl⟩, rfl⟩)
    fun y f => Subtype.ext (hom_ext f.2 (funext fun b => f.1.supp b fun h => h.2 (by
      have h1 := h.1
      rw [f.2, SumFam.push_some] at h1
      exact h1.symm)))

/-- The family of the one number `0` is a unit object and is initial. -/
theorem exists_isStronglyInitial_unit :
    ∃ (e : (nerve (LabFam A)) _⦋1⦌) (x : (underlying (proj A) : SSet.{0}) _⦋0⦌),
      (proj A).app _ e = (NFin.fold 0).edge ∧ IsCoCartesianEdge (proj A) e ∧
        (nerve (LabFam A)).δ 0 e = x.1 ∧ IsStronglyInitial x := by
  let f := toPush (⟨0, Fin.elim0⟩ : LabFam A) (FinPtd.fold.{0} 0)
  refine ⟨ComposableArrows.mk₁ f, (fibreIso 1).hom.app _ (nerveEquiv.symm ⟨fun _ => 0⟩),
    nerveMap_app_mk₁ (index A) f, isCoCartesianEdge_mk₁ f (fun _ => rfl) rfl, ?_,
    (isStronglyInitial_app_iff_of_isIso (fibreIso (A := A) 1).hom _).2
      fun n σ hσ => nerve_boundary_extension_of_isInitial isInitialZero n σ hσ⟩
  refine ComposableArrows.ext₀ ?_
  change (⟨1, SumFam.push (FinPtd.fold.{0} 0) Fin.elim0⟩ : LabFam A) = ⟨1, fun _ => 0⟩
  congr 1

end LabFam

end InfinityCat
