import Canon.HigherCat.PointedMorita
import Canon.Lemmas.HigherCat.LabelledPowers
import Canon.Lemmas.InfinityCat.EndomorphismFamilies

/-!
# The pointed endomorphisms of a unit object

Over the families of endomorphisms of a unit object the pointings form a category of elements:
an object is a family of endomorphisms, the pointings, and a morphism is one of families that
carries the pointings of its source to those of its target.  It is the symmetric monoidal
infinity-category of pointed objects, with the pointing `0` as initial unit, when no element
but `0` has a negative.

## Main definitions and results

* `InfinityCat.EndFam.Pointed A`, `InfinityCat.EndFam.pointedProj A`
* `InfinityCat.EndFam.isPointedObjects_pointedProj`
* `InfinityCat.EndFam.pointed_hom_ext_of_vertices`: maps to the pointed families are determined
  by their projection and their vertices, if addition can be cancelled.
* `InfinityCat.EndFam.zeroSection`: the pointings `0`.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace EndFam

variable {A B : Type} [AddCommMonoid A] [AddCommMonoid B]

variable (A) in
/-- The category of families of pointed endomorphisms. -/
abbrev Pointed : Type := (pointings A).Elements

variable (A) in
/-- The functor from the pointed families to pointed finite sets. -/
abbrev pointedIndex : Pointed A ⥤ FinPtd.{0} := CategoryOfElements.π (pointings A) ⋙ index A

variable (A) in
/-- The map of nerves to the nerve of pointed finite sets. -/
def pointedProj : nerve (Pointed A) ⟶ NFin.{0} := nerveMap (pointedIndex A)

/-- A morphism without endomorphisms is coCartesian. -/
theorem isCoCartesianEdge_pointedProj_mk₁ {x y : Pointed A} (f : x ⟶ y) (hf : f.1.lab = 0) :
    IsCoCartesianEdge (pointedProj A) (ComposableArrows.mk₁ f) := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff (pointedIndex A) f).2 fun z g u hu => ?_
  let u' : y.1 ⟶ z.1 := ⟨u, g.1.lab⟩
  have h1 : f.1 ≫ u' = g.1 := hom_ext hu (lab_comp_of_eq_zero f.1 hf _)
  have h2 : (pointings A).map u' y.2 = z.2 := by
    rw [← f.2, ← g.2, ← h1]
    exact (congrArg (fun φ => φ x.2) ((pointings A).map_comp f.1 u')).symm
  refine ⟨⟨u', h2⟩, ⟨rfl, Subtype.ext h1⟩, fun h hh => Subtype.ext (hom_ext hh.1 ?_)⟩
  exact (lab_comp_of_eq_zero f.1 hf h.1).symm.trans
    (congrArg (fun e : x ⟶ z => e.1.lab) hh.2)

/-- The pushforward of a pointed family along a pointed map. -/
def pointedPush (x : Pointed A) {k : ℕ} (α : Fin x.1.card → Option (Fin k)) :
    x ⟶ (⟨⟨k⟩, SumFam.push α x.2⟩ : Pointed A) :=
  ⟨ofMap α, zero_add (SumFam.push α x.2)⟩

/-- If no element of `A` but `0` has a negative, a coCartesian morphism has no
endomorphisms. -/
theorem lab_eq_zero_of_isCoCartesianEdge_pointedProj (hA : ∀ a b : A, a + b = 0 → a = 0)
    {x y : Pointed A} (f : x ⟶ y)
    (h : IsCoCartesianEdge (pointedProj A) (ComposableArrows.mk₁ f)) : f.1.lab = 0 := by
  obtain ⟨e, ⟨he, hfe⟩, -⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff (pointedIndex A) f).1 h
    (pointedPush x f.1.map) (𝟙 _) (Category.comp_id _)
  have he' : e.1.map = some := he
  funext b
  have h' : e.1.lab b + SumFam.push e.1.map f.1.lab b = 0 :=
    congrFun (congrArg (fun d : x ⟶ (⟨⟨y.1.card⟩, _⟩ : Pointed A) => d.1.lab) hfe) b
  rw [he', SumFam.push_some, add_comm] at h'
  exact hA _ _ h'

/-- The nerve of the pointed families is a coCartesian fibration over pointed finite sets. -/
theorem isCoCartesianFibration_pointedProj : IsCoCartesianFibration (pointedProj A) := by
  refine ⟨innerFibration_nerveMap (pointedIndex A), fun x f hxf => ?_⟩
  obtain ⟨c, b, α, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain rfl : c = (pointedIndex A).obj X :=
    congrArg (fun s : ComposableArrows FinPtd 0 => s.obj 0) hxf
  exact ⟨ComposableArrows.mk₁ (pointedPush X α), ComposableArrows.ext₀ rfl,
    nerveMap_app_mk₁ (pointedIndex A) (pointedPush X α),
    isCoCartesianEdge_pointedProj_mk₁ _ rfl⟩

/-! ### The fibres -/

/-- A family of `n` pointings. -/
@[ext]
structure PointedFibre (A : Type) (n : ℕ) : Type where
  /-- The pointings. -/
  val : Fin n → A

/-- A morphism of pointings is an endomorphism that carries one to the other. -/
instance PointedFibre.category (n : ℕ) : Category.{0} (PointedFibre A n) where
  Hom x y := {d : Fin n → A // d + x.val = y.val}
  id x := ⟨0, zero_add _⟩
  comp f g := ⟨g.1 + f.1, by rw [add_assoc, f.2, g.2]⟩
  id_comp f := Subtype.ext (add_zero f.1)
  comp_id f := Subtype.ext (zero_add f.1)
  assoc f g h := Subtype.ext (add_assoc h.1 g.1 f.1).symm

/-- The inclusion of the families of `n` pointings. -/
def pointedIncl (n : ℕ) : PointedFibre A n ⥤ Pointed A where
  obj x := ⟨⟨n⟩, x.val⟩
  map {x y} f := ⟨⟨some, f.1⟩, show f.1 + SumFam.push some x.val = y.val by
    rw [SumFam.push_some, f.2]⟩
  map_id _ := rfl
  map_comp f g := Subtype.ext (hom_ext rfl
    (show g.1 + f.1 = g.1 + SumFam.push some f.1 by rw [SumFam.push_some]))

/-- The inclusion of the pointings is faithful. -/
instance pointedIncl_faithful (n : ℕ) : (pointedIncl (A := A) n).Faithful where
  map_injective h := Subtype.ext (congrArg (fun e => Hom.lab e.1) h)

/-- The inclusion of the pointings is injective on objects. -/
theorem pointedIncl_obj_injective (n : ℕ) : Function.Injective (pointedIncl (A := A) n).obj :=
  fun _ _ h => PointedFibre.ext (eq_of_heq (Sigma.mk.inj h).2)

/-- The inclusion of the pointings lies over the point `{*, 1, …, n}`. -/
theorem pointedIncl_comp_index (n : ℕ) :
    pointedIncl (A := A) n ⋙ pointedIndex A = (Functor.const _).obj (FinPtd.of n) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The nerve of the inclusion takes values in the fibre. -/
theorem range_nerveMap_pointedIncl_le (n : ℕ) :
    Subcomplex.range (nerveMap (pointedIncl (A := A) n)) ≤ fibre (pointedProj A) (NFin.pt n) :=
  range_le_fibre (pointedProj A) _ _ ((congrArg nerveMap (pointedIncl_comp_index n)).trans
    (nerveMap_const (J := PointedFibre A n) (FinPtd.of.{0} n)))

/-- The nerve of the pointings of `n` members is the fibre. -/
noncomputable def pointedFibreIso (n : ℕ) :
    nerve (PointedFibre A n) ≅ (fibre (pointedProj A) (NFin.pt n) : SSet.{0}) :=
  haveI : IsIso (Subcomplex.lift (nerveMap (pointedIncl (A := A) n))
      (range_nerveMap_pointedIncl_le n)) :=
    isIso_lift_nerveMap (pointedIncl (A := A) n) (pointedIncl_obj_injective n) _ _
      (fun y hy => by
        obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hy
        obtain ⟨⟨⟨m⟩, D⟩, rfl⟩ := ComposableArrows.mk₀_surjective y
        obtain rfl : m = n :=
          (congrArg (fun s : ComposableArrows FinPtd.{0} 0 => (s.obj 0).down) hφ).symm
        exact ⟨ComposableArrows.mk₀ ⟨D⟩, nerveMap_app_mk₀ _ _⟩)
      (fun y hy => by
        obtain ⟨ψ, hψ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hy
        obtain ⟨⟨⟨m₁⟩, D⟩, ⟨⟨m₂⟩, E⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective y
        have h1 : (NFin.{0}).map ψ.op (NFin.pt n) = ComposableArrows.mk₁ (𝟙 (FinPtd.of.{0} n)) :=
          ComposableArrows.ext₁ rfl rfl (by simp; rfl)
        have hp : ComposableArrows.mk₁ (𝟙 (FinPtd.of.{0} n)) =
            ComposableArrows.mk₁ ((pointedIndex A).map f) :=
          h1.symm.trans (hψ.trans (nerveMap_app_mk₁ (pointedIndex A) f))
        obtain ⟨h₁, h₂, hf⟩ := (mk₁_eq_mk₁_iff _ _).1 hp
        obtain rfl : n = m₁ := congrArg ULift.down h₁
        obtain rfl : n = m₂ := congrArg ULift.down h₂
        have hf' : f.1.map = some :=
          (hf.trans ((Category.id_comp _).trans (Category.comp_id _))).symm
        have h2 : (show Fin n → A from f.1.lab) + (show Fin n → A from D) = E := by
          have h : (show Fin n → A from f.1.lab) +
              SumFam.push (show Fin n → Option (Fin n) from f.1.map) (show Fin n → A from D) =
                E := f.2
          rwa [show (show Fin n → Option (Fin n) from f.1.map) = some from hf',
            SumFam.push_some] at h
        refine ⟨ComposableArrows.mk₁ (X₀ := (⟨D⟩ : PointedFibre A n))
          (X₁ := (⟨E⟩ : PointedFibre A n)) ⟨f.1.lab, h2⟩, ?_⟩
        exact (nerveMap_app_mk₁ _ _).trans
          (congrArg ComposableArrows.mk₁ (Subtype.ext (hom_ext hf'.symm rfl))))
  asIso (Subcomplex.lift (nerveMap (pointedIncl (A := A) n)) (range_nerveMap_pointedIncl_le n))

/-- The isomorphism onto the fibre followed by the inclusion is the nerve of the inclusion. -/
theorem pointedFibreIso_hom_ι (n : ℕ) :
    (pointedFibreIso (A := A) n).hom ≫ (fibre (pointedProj A) (NFin.pt n)).ι =
      nerveMap (pointedIncl n) :=
  rfl

/-! ### Segal's condition and the unit -/

/-- Pushforward of pointings along a pointed map. -/
def pointedPushFunctor {m k : ℕ} (α : FinPtd.of.{0} m ⟶ FinPtd.of k) :
    PointedFibre A m ⥤ PointedFibre A k where
  obj x := ⟨SumFam.push α x.val⟩
  map f := ⟨SumFam.push α f.1, (LabFam.push_add α _ _).symm.trans (congrArg _ f.2)⟩
  map_id _ := Subtype.ext (LabFam.push_zero α)
  map_comp f g := Subtype.ext (LabFam.push_add α g.1 f.1)

/-- The morphisms from pointed families to their pushforwards. -/
def pointedPushTransformation {m k : ℕ} (α : FinPtd.of.{0} m ⟶ FinPtd.of k) :
    pointedIncl (A := A) m ⟶ pointedPushFunctor α ⋙ pointedIncl k where
  app x := ⟨ofMap α, zero_add (SumFam.push α x.val)⟩
  naturality _ _ f := Subtype.ext ((pushTransformation (A := A) α).naturality
    (X := ⟨⟩) (Y := ⟨⟩) f.1)

/-- The transformation to the pushforwards along `α` lies over `α`. -/
theorem transformationFunctor_pointedPushTransformation_comp_index {m k : ℕ}
    (α : FinPtd.of.{0} m ⟶ FinPtd.of k) :
    transformationFunctor (pointedPushTransformation (A := A) α) ⋙ pointedIndex A =
      CategoryTheory.Prod.fst (Fin 2) (PointedFibre A m) ⋙ ComposableArrows.mk₁ α := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, x⟩
    fin_cases i <;> rfl
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨f, g⟩
    fin_cases i <;> fin_cases j
    · exact heq_of_eq rfl
    · exact heq_of_eq (funext fun a => Option.bind_fun_some (α a))
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq rfl

/-- The map between fibres given by pushforward of pointings. -/
noncomputable def pointedPushMap {m k : ℕ} (α : FinPtd.of.{0} m ⟶ FinPtd.of k) :
    (fibre (pointedProj A) (NFin.pt m) : SSet.{0}) ⟶ fibre (pointedProj A) (NFin.pt k) :=
  (pointedFibreIso m).inv ≫ nerveMap (pointedPushFunctor α) ≫ (pointedFibreIso k).hom

/-- The pointed families form a symmetric monoidal infinity-category. -/
instance isSymmetricMonoidal_pointedProj : IsSymmetricMonoidal (pointedProj A) where
  isCoCartesianFibration := isCoCartesianFibration_pointedProj
  segal n := by
    refine ⟨fun i => pointedPushMap (m := n) (k := 1) (FinPtd.rho.{0} n i),
      fun i => isAssociatedFunctor_of_transformation (pointedIndex A) _ _
        (pointedPushTransformation _) (pointedFibreIso n) (pointedFibreIso_hom_ι n)
        (pointedFibreIso 1) (pointedFibreIso_hom_ι 1)
        (transformationFunctor_pointedPushTransformation_comp_index _)
        (fun _ => isCoCartesianEdge_pointedProj_mk₁ _ rfl), ?_⟩
    have hI := isIso_pi_lift_nerveMap_eval (fun _ : Fin n => PointedFibre A 1)
    let M : PointedFibre A n ⥤ ∀ _ : Fin n, PointedFibre A 1 :=
      Functor.pi' fun i => pointedPushFunctor (FinPtd.rho.{0} n i)
    have hM : IsIso (nerveMap M) := isIso_nerveMap_of_bijective _
      ⟨fun x y h => PointedFibre.ext (funext fun i => (SumFam.push_rho i x.val 0).symm.trans
          ((congrArg (fun z : ∀ _ : Fin n, PointedFibre A 1 => (z i).val 0) h).trans
            (SumFam.push_rho i y.val 0))),
        fun z => ⟨⟨fun i => (z i).val 0⟩, funext fun i => PointedFibre.ext (funext fun b => by
          obtain rfl : b = 0 := Subsingleton.elim _ _
          exact SumFam.push_rho i _ 0)⟩⟩
      fun x y => ⟨fun f g h => Subtype.ext (funext fun i =>
          (SumFam.push_rho i f.1 0).symm.trans ((congrFun (congrArg Subtype.val (congrFun h i))
            0).trans (SumFam.push_rho i g.1 0))),
        fun φ => ⟨⟨fun i => (φ i).1 0, funext fun i => by
          have h := congrFun (φ i).2 0
          simp only [M, Functor.pi'_obj, pointedPushFunctor, Pi.add_apply,
            SumFam.push_rho] at h ⊢
          exact h⟩, funext fun i => Subtype.ext (funext fun b => by
            obtain rfl : b = 0 := Subsingleton.elim _ _
            exact SumFam.push_rho i _ 0)⟩⟩
    have h1 : (Pi.lift fun i : Fin n =>
          nerveMap (pointedPushFunctor (A := A) (FinPtd.rho.{0} n i))) =
        nerveMap M ≫ Pi.lift fun i => nerveMap (Pi.eval _ i) := by
      refine Limits.Pi.hom_ext _ _ fun i => ?_
      rw [Category.assoc, Pi.lift_π, Pi.lift_π]
      rfl
    have h2 : (Pi.lift fun i : Fin n => pointedPushMap (A := A) (m := n) (k := 1)
          (FinPtd.rho.{0} n i)) =
        (pointedFibreIso n).inv ≫ (nerveMap M ≫ Pi.lift fun i => nerveMap (Pi.eval _ i)) ≫
          Limits.Pi.map (fun _ : Fin n => (pointedFibreIso (A := A) 1).hom) := by
      rw [← h1]
      refine Limits.Pi.hom_ext _ _ fun i => ?_
      simp [pointedPushMap]
    rw [h2]
    have : InnerFibration (pointedProj A) := (isCoCartesianFibration_pointedProj (A := A)).1
    exact isEquivalence_of_isIso _

/-- The pointing `0` is initial among the pointings of one member. -/
def isInitialPointingZero : IsInitial (⟨0⟩ : PointedFibre A 1) :=
  IsInitial.ofUniqueHom (fun y => ⟨y.val, add_zero _⟩)
    fun _ f => Subtype.ext ((add_zero f.1).symm.trans f.2)

/-- If no element of `A` but `0` has a negative, the pointed families are the symmetric
monoidal infinity-category of pointed objects of the families of endomorphisms. -/
theorem isPointedObjects_pointedProj (hA : ∀ a b : A, a + b = 0 → a = 0) :
    IsPointedObjects (proj A) (pointedProj A) (nerveMap (CategoryOfElements.π (pointings A))) := by
  refine ⟨inferInstance, ⟨rfl, fun e he => ?_⟩, isCoCartesianFibration_nerveMap_π (pointings A),
    isCoCartesianEdge_nerveMap_π (pointings A), ?_⟩
  · obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    rw [nerveMap_app_mk₁]
    exact isCoCartesianEdge_mk₁ _ (lab_eq_zero_of_isCoCartesianEdge_pointedProj hA f he)
  let f := pointedPush (⟨⟨0⟩, Fin.elim0⟩ : Pointed A) (FinPtd.fold.{0} 0)
  refine ⟨ComposableArrows.mk₁ f,
    (pointedFibreIso 1).hom.app _ (nerveEquiv.symm (⟨0⟩ : PointedFibre A 1)),
    nerveMap_app_mk₁ (pointedIndex A) f, isCoCartesianEdge_pointedProj_mk₁ f rfl, ?_,
    (isStronglyInitial_app_iff_of_isIso (pointedFibreIso (A := A) 1).hom _).2
      fun n σ hσ => nerve_boundary_extension_of_isInitial isInitialPointingZero n σ hσ⟩
  refine ComposableArrows.ext₀ ?_
  change (⟨⟨1⟩, SumFam.push (FinPtd.fold.{0} 0) Fin.elim0⟩ : Pointed A) =
    ⟨⟨1⟩, (0 : Fin 1 → A)⟩
  congr 1

/-- A map of monoids gives a functor of pointed families. -/
def mapPointed (φ : A →+ B) : Pointed A ⥤ Pointed B where
  obj x := ⟨(mapLab φ).obj x.1, fun b => φ (x.2 b)⟩
  map {x y} f := ⟨(mapLab φ).map f.1, funext fun b => by
    have h : f.1.lab b + SumFam.push f.1.map x.2 b = y.2 b := congrFun f.2 b
    change φ (f.1.lab b) + SumFam.push f.1.map (fun a => φ (x.2 a)) b = φ (y.2 b)
    exact ((congrArg (φ (f.1.lab b) + ·) (LabFam.push_map _ φ x.2 b)).trans
      (map_add φ _ _).symm).trans (congrArg φ h)⟩
  map_id x := Subtype.ext ((mapLab φ).map_id x.1)
  map_comp f g := Subtype.ext ((mapLab φ).map_comp f.1 g.1)

/-- If addition can be cancelled, a morphism of pointed families is determined by its pointed
map. -/
theorem pointed_hom_ext [IsCancelAdd A] {x y : Pointed A} {f g : x ⟶ y}
    (h : f.1.map = g.1.map) : f = g :=
  Subtype.ext (hom_ext h (add_right_cancel (b := SumFam.push g.1.map x.2)
    ((congrArg (fun α => f.1.lab + SumFam.push α x.2) h.symm).trans (f.2.trans g.2.symm))))

/-- If addition can be cancelled, a map to the nerve of the pointed families is determined by
its projection and its vertices. -/
theorem pointed_hom_ext_of_vertices [IsCancelAdd A] {Z : SSet.{0}} (f g : Z ⟶ nerve (Pointed A))
    (hp : f ≫ pointedProj A = g ≫ pointedProj A)
    (hv : ∀ z : Z _⦋0⦌, f.app _ z = g.app _ z) : f = g := by
  refine nerve_hom_ext_of_edges fun w => ?_
  have key : ∀ φ ψ : ComposableArrows (Pointed A) 1, φ.obj 0 = ψ.obj 0 → φ.obj 1 = ψ.obj 1 →
      (nerveMap (pointedIndex A)).app (op ⦋1⦌) φ = (nerveMap (pointedIndex A)).app (op ⦋1⦌) ψ →
      φ = ψ := by
    intro φ ψ h0 h1 h
    obtain ⟨x, y, a, rfl⟩ := ComposableArrows.mk₁_surjective φ
    obtain ⟨x', y', b, rfl⟩ := ComposableArrows.mk₁_surjective ψ
    obtain rfl : x = x' := h0
    obtain rfl : y = y' := h1
    obtain ⟨_, _, hab⟩ := (mk₁_eq_mk₁_iff _ _).1 ((nerveMap_app_mk₁ (pointedIndex A) a).symm.trans
      (h.trans (nerveMap_app_mk₁ (pointedIndex A) b)))
    exact congrArg ComposableArrows.mk₁
      (pointed_hom_ext (hab.trans ((Category.id_comp _).trans (Category.comp_id _))))
  have hend : ∀ i : Fin 2, (f.app (op ⦋1⦌) w).obj i = (g.app (op ⦋1⦌) w).obj i := fun i => by
    have h := hv (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op w)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at h
    exact congrArg (fun c : ComposableArrows (Pointed A) 0 => c.obj 0) h
  exact key _ _ (hend 0) (hend 1) (congrArg (fun φ => φ.app (op ⦋1⦌) w) hp)

variable (A) in
/-- The families with the pointing `0` at every member. -/
def zeroSection : FinPtd.{0} ⥤ Pointed A where
  obj c := ⟨⟨c.down⟩, (0 : Fin c.down → A)⟩
  map {c d} α := ⟨ofMap α, (zero_add _).trans (LabFam.push_zero α)⟩
  map_id _ := rfl
  map_comp α β := Subtype.ext (hom_ext rfl
    (show (0 : Fin _ → A) = 0 + SumFam.push β (0 : Fin _ → A) by rw [LabFam.push_zero, add_zero]))

/-- The families with the pointings `0` lie over the pointed finite sets. -/
theorem zeroSection_comp_index : zeroSection A ⋙ pointedIndex A = 𝟭 FinPtd.{0} :=
  rfl

variable (A) in
/-- The pointings `0` form a section of coCartesian edges. -/
theorem isCoCartesianEdge_zeroSection (e : NFin.{0} _⦋1⦌) :
    IsCoCartesianEdge (pointedProj A) ((nerveMap (zeroSection A)).app _ e) := by
  obtain ⟨c, d, α, rfl⟩ := ComposableArrows.mk₁_surjective e
  rw [nerveMap_app_mk₁]
  exact isCoCartesianEdge_pointedProj_mk₁ _ rfl

/-- If `0` is the only element, the pointed families are the pointed finite sets. -/
theorem isIso_pointedProj [Subsingleton A] : IsIso (pointedProj A) :=
  isIso_nerveMap_of_bijective (pointedIndex A)
    ⟨fun x y h => by
      obtain ⟨⟨m⟩, D⟩ := x
      obtain ⟨⟨m'⟩, D'⟩ := y
      obtain rfl : m = m' := congrArg ULift.down h
      obtain rfl : D = D' := funext fun _ => Subsingleton.elim _ _
      rfl, fun c => ⟨(zeroSection A).obj c, rfl⟩⟩
    fun x y => ⟨fun f g h => Subtype.ext (hom_ext h (funext fun _ => Subsingleton.elim _ _)),
      fun α => ⟨⟨ofMap α, funext fun _ => Subsingleton.elim _ _⟩, rfl⟩⟩

end EndFam

end InfinityCat
