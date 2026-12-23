import Canon.Lemmas.DerivedGeometry.Laft.SplitInduction
import Canon.Lemmas.DerivedGeometry.ReducedPoints.IndexedPointsContractible
import Canon.Lemmas.InfinityCat.Filtered.PullbackColimit
import Canon.Lemmas.InfinityCat.NerveLeftFibration

/-!
# Filtered colimits in categories cofibred in groupoids

Let `p : E ⥤ C` be cofibred in groupoids and `c` a cocone in `C` on a filtered category `J`.  If
every object over the apex comes from a leg, two objects over one vertex with morphisms to one
object over the apex map to a common one later, and two morphisms with one composite to the apex
agree later, then the values of `p` over the diagram have the value at the apex as their colimit.
Indeed the lifted legs ending at an object over the apex form a filtered category, whose nerve
the space of paths over the cocone with that end is.

See more: Lurie, *Higher topos theory*, Proposition 5.3.3.3.

## Main definitions and results

* `InfinityCat.GroupoidColimit.LegLift`: the lifted legs with a given end.
* `InfinityCat.GroupoidColimit.isFiltered_legLift`: they form a filtered category.
* `SSet.Eventual.isWeakEquivalence_start_of_groupoid`: the criterion.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open InfinityCat HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

/-- A left fibration over a filtered base whose total space is weakly contractible is eventually
trivial over the base. -/
theorem SSet.Eventual.eventuallyTrivial_of_isWeakEquivalence {K X : SSet.{u}} [Quasicategory K]
    {π : X ⟶ K} (hπ : leftFibrations π)
    (hK : ∀ (A : SSet.{u}) [A.Finite] (s : A ⟶ K), ∃ (v : K _⦋0⦌) (H : A ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
    (hX : HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from X)) :
    EventuallyTrivial π (𝟙 K) := by
  intro n k u v hu hv
  rw [Category.comp_id] at hv
  subst hv
  have : KanComplex (Δ[0] : SSet.{u}) := HigherCat.kanComplex_stdSimplex_zero
  let q : X ⟶ Δ[0] ⊗ K := lift (stdSimplex.isTerminalObj₀.from X) π
  have hq : leftFibrations q := leftFibrations_lift_point hπ
  refine (solvable_of_isWeakEquivalence hq hK (by rwa [lift_fst]) (i := ∂Δ[n].ι)
    (v := stdSimplex.isTerminalObj₀.from _) ?_).eventuallySolvable hπ
  refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  rw [Category.assoc, lift_snd, lift_snd, hu, comp_const]

namespace InfinityCat.GroupoidColimit

variable {J E C : Type (u + 1)} [Category.{u} J] [Category.{u} E] [Category.{u} C]
  (p : E ⥤ C) {F : J ⥤ C} (c : Cocone F) (y : E)

/-- A morphism to `y` over a leg of the cocone. -/
structure LegLift : Type (u + 1) where
  /-- The vertex of the leg. -/
  index : J
  /-- The object over the vertex. -/
  point : E
  /-- The morphism. -/
  hom : point ⟶ y
  /-- It lies over the leg. -/
  isHomLift : p.IsHomLift (c.ι.app index) hom

namespace LegLift

variable {p c y}

/-- A morphism of lifted legs: an arrow of the diagram with a morphism over it between the
objects that commutes with the morphisms to `y`. -/
@[ext]
structure Hom (a b : LegLift p c y) : Type u where
  /-- The arrow of the diagram. -/
  index : a.index ⟶ b.index
  /-- The morphism of objects. -/
  point : a.point ⟶ b.point
  /-- It lies over the arrow. -/
  isHomLift : p.IsHomLift (F.map index) point
  /-- It commutes with the morphisms to `y`. -/
  w : point ≫ b.hom = a.hom

instance category : Category.{u} (LegLift p c y) where
  Hom := Hom
  id a :=
    { index := 𝟙 _
      point := 𝟙 _
      isHomLift := by
        have := a.isHomLift
        rw [F.map_id]
        exact IsHomLift.id (IsHomLift.domain_eq p (c.ι.app a.index) a.hom)
      w := Category.id_comp _ }
  comp f g :=
    { index := f.index ≫ g.index
      point := f.point ≫ g.point
      isHomLift := by
        have := f.isHomLift
        have := g.isHomLift
        rw [F.map_comp]
        exact inferInstance
      w := by rw [Category.assoc, g.w, f.w] }
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- Morphisms of lifted legs are equal when both components are. -/
@[ext]
theorem hom_ext {a b : LegLift p c y} {f g : a ⟶ b} (h : f.index = g.index)
    (h' : f.point = g.point) : f = g :=
  Hom.ext h h'

variable (p c y)

/-- The vertex of a lifted leg. -/
def toIndex : LegLift p c y ⥤ J where
  obj a := a.index
  map f := f.index

/-- The object of a lifted leg. -/
def toPoint : LegLift p c y ⥤ E where
  obj a := a.point
  map f := f.point

/-- The lifted legs, as a cocone with apex `y`. -/
def cocone : Cocone (toPoint p c y) where
  pt := y
  ι :=
    { app := fun a => a.hom
      naturality := fun _ _ f => f.w.trans (Category.comp_id _).symm }

end LegLift

/-- A morphism over `f` gives the arrow `f`. -/
theorem mk₁_map_eq {a b : E} {R S : C} (f : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift f φ] :
    ComposableArrows.mk₁ (p.map φ) = ComposableArrows.mk₁ f := by
  subst_hom_lift p f φ
  rfl

/-- A morphism with the arrow `f` lies over it. -/
theorem isHomLift_of_mk₁ {a b : E} {R S : C} {f : R ⟶ S} {φ : a ⟶ b}
    (h : ComposableArrows.mk₁ (p.map φ) = ComposableArrows.mk₁ f) : p.IsHomLift f φ := by
  obtain ⟨ha, hb, hf⟩ := (mk₁_eq_mk₁_iff _ _).1 h
  subst ha hb
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf
  subst hf
  exact IsHomLift.map p φ

/-- The nerve of the lifted legs lies over the cocone. -/
theorem nerveCocone_legLift_comp (hy : p.obj y = c.pt) :
    nerveCocone (LegLift.cocone p c y) ≫ nerveMap p =
      nerveMap (LegLift.toIndex p c y) ▷ Δ[1] ≫ nerveCocone c := by
  refine cylinder_hom_ext ?_ ?_ fun a => ?_
  · rw [ι₀_nerveCocone_assoc, ι₀_comp_assoc, ι₀_nerveCocone]
    refine hom_ext_of_app_one fun σ => ?_
    obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective σ
    have := f.isHomLift
    refine Eq.trans ?_ ((mk₁_map_eq p (F.map f.index) f.point).trans ?_)
    · exact ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm
  · rw [ι₁_nerveCocone_assoc, ι₁_comp_assoc, ι₁_nerveCocone]
    refine Eq.trans ?_ (SSet.comp_const _ _).symm
    exact (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ hy))
  · refine (congrArg ((nerveMap p).app _)
      (ReducedPoints.nerveCocone_app_component _ a)).trans ?_
    refine Eq.trans ?_ (Eq.symm (ReducedPoints.nerveCocone_app_component c
      ((nerveMap (LegLift.toIndex p c y)).app _ a)))
    have := (nerveEquiv a).isHomLift
    refine Eq.trans ?_ (mk₁_map_eq p (c.ι.app (nerveEquiv a).index) (nerveEquiv a).hom)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Maps to a nerve that agree after a functor give an arrow over an edge of the other. -/
theorem isHomLift_homEquiv {T : SSet.{u + 1}} {f : T ⟶ nerve E} {g : T ⟶ nerve J}
    (h : f ≫ nerveMap p = g ≫ nerveMap F) {x x' : T _⦋0⦌} (e : Edge x x') :
    p.IsHomLift (F.map (nerve.homEquiv (e.map g))) (nerve.homEquiv (e.map f)) := by
  refine isHomLift_of_mk₁ p ?_
  refine Eq.trans ?_ ((congrArg (fun m : T ⟶ nerve C => m.app (op ⦋1⦌) e.edge) h).trans ?_)
  · refine Eq.trans ?_ (congrArg ((nerveMap p).app (op ⦋1⦌))
      ((nerve.mk₁_homEquiv_apply (e.map f)).trans (ComposableArrows.mk₁_hom _)))
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine Eq.trans (congrArg ((nerveMap F).app (op ⦋1⦌))
      ((nerve.mk₁_homEquiv_apply (e.map g)).trans (ComposableArrows.mk₁_hom _)).symm) ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A family of paths over the cocone ending at `y` comes from the lifted legs. -/
theorem exists_lift_legLift {T : SSet.{u + 1}}
    (u' : T ⟶ Eventual.conePoints (nerveMap p) (nerveCocone c) (nerveEquiv.symm y)) :
    ∃ w : T ⟶ nerve (LegLift p c y),
      (w ▷ Δ[1]) ≫ nerveCocone (LegLift.cocone p c y) = Eventual.conePointsEval u' ∧
      w ≫ nerveMap (LegLift.toIndex p c y) = u' ≫ Eventual.conePointsBase _ _ _ := by
  let H := Eventual.conePointsEval u'
  let b := u' ≫ Eventual.conePointsBase _ _ _
  have hH₁ : ι₁ ≫ H = SSet.const (nerveEquiv.symm y) := Eventual.ι₁_conePointsEval u'
  have hd : ∀ x : T _⦋0⦌, nerveEquiv ((ι₁ ≫ H).app _ x) = y := fun x => by
    rw [hH₁]
    exact Equiv.apply_symm_apply nerveEquiv y
  have hedge : ∀ x : T _⦋0⦌, H.app _ (T.σ 0 x, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) =
      ComposableArrows.mk₁ (nerve.homEquiv (homotopyEdge H x)) := fun x =>
    ((nerve.mk₁_homEquiv_apply (homotopyEdge H x)).trans (ComposableArrows.mk₁_hom _)).symm
  have hHp : H ≫ nerveMap p = (b ▷ Δ[1]) ≫ nerveCocone c := Eventual.conePointsEval_comp u'
  have hHp₀ : (ι₀ ≫ H) ≫ nerveMap p = b ≫ nerveMap F := by
    rw [Category.assoc, hHp, ι₀_comp_assoc, ι₀_nerveCocone]
  have hleg : ∀ x : T _⦋0⦌, p.IsHomLift (c.ι.app (nerveEquiv (b.app _ x)))
      (nerve.homEquiv (homotopyEdge H x) ≫ eqToHom (hd x)) := fun x => by
    refine isHomLift_of_mk₁ p ?_
    refine Eq.trans ?_
      (ReducedPoints.nerveCocone_app_component c (b.app _ x))
    refine Eq.trans ?_ (congrArg (fun z => (nerveCocone c).app _
      (z, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))) (σ_naturality_apply b 0 x))
    refine Eq.trans ?_ (congrArg
      (fun G : T ⊗ Δ[1] ⟶ (nerve C : SSet.{u + 1}) => G.app (op ⦋1⦌)
        ((T.σ 0 x, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) :
          (T ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌)) hHp)
    refine Eq.trans ?_ (congrArg ((nerveMap p).app _) (hedge x)).symm
    refine ComposableArrows.ext₁ rfl (congrArg p.obj (hd x)).symm ?_
    exact (p.map_comp _ _).trans
      ((congrArg (_ ≫ ·) (eqToHom_map p (hd x))).trans (Category.id_comp _).symm)
  let obj : T _⦋0⦌ → LegLift p c y := fun x =>
    { index := nerveEquiv (b.app _ x)
      point := nerveEquiv ((ι₀ ≫ H).app _ x)
      hom := nerve.homEquiv (homotopyEdge H x) ≫ eqToHom (hd x)
      isHomLift := hleg x }
  let mor : ∀ {x x' : T _⦋0⦌}, Edge x x' → (obj x ⟶ obj x') := fun {x x'} e =>
    { index := nerve.homEquiv (e.map b)
      point := nerve.homEquiv (e.map (ι₀ ≫ H))
      isHomLift := isHomLift_homEquiv p hHp₀ e
      w := by
        change nerve.homEquiv (e.map (ι₀ ≫ H)) ≫ nerve.homEquiv (homotopyEdge H x') ≫ _ = _
        rw [reassoc_of% homEquiv_map_comp_homotopyEdge H e,
          ReducedPoints.homEquiv_map_eq_eqToHom hH₁ e (hd x) (hd x'), Category.assoc,
          eqToHom_trans, eqToHom_refl, Category.comp_id] }
  have hid : ∀ x, mor (Edge.id x) = 𝟙 (obj x) := fun x => LegLift.hom_ext
    ((congrArg nerve.homEquiv (Edge.map_id x _)).trans (nerve.homEquiv_id _))
    ((congrArg nerve.homEquiv (Edge.map_id x _)).trans (nerve.homEquiv_id _))
  have hcomp : ∀ {x₀ x₁ x₂ : T _⦋0⦌} {e₀₁ : Edge x₀ x₁} {e₁₂ : Edge x₁ x₂} {e₀₂ : Edge x₀ x₂},
      Edge.CompStruct e₀₁ e₁₂ e₀₂ → mor e₀₁ ≫ mor e₁₂ = mor e₀₂ := fun h =>
    LegLift.hom_ext (nerve.homEquiv_comp (h.map _)) (nerve.homEquiv_comp (h.map _))
  let w := nerveLift obj mor hid hcomp
  have hproj : ∀ {D : Type (u + 1)} [Category.{u} D] (G : LegLift p c y ⥤ D) (m : T ⟶ nerve D),
      (∀ z : T _⦋1⦌, ComposableArrows.mk₁ (G.map (mor (Edge.mk z rfl rfl))) = m.app _ z) →
        w ≫ nerveMap G = m := fun G m h => by
    refine hom_ext_of_app_one fun z => ?_
    refine ((congrArg ((nerveMap G).app _)
      (nerveLift_app_edge obj mor hid hcomp (Edge.mk z rfl rfl))).trans ?_).trans (h z)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hw₀ : w ≫ nerveMap (LegLift.toPoint p c y) = ι₀ ≫ H := hproj _ _ fun z =>
    (nerve.mk₁_homEquiv_apply ((Edge.mk z rfl rfl : Edge (T.δ 1 z) (T.δ 0 z)).map (ι₀ ≫ H))).trans
      (ComposableArrows.mk₁_hom _)
  refine ⟨w, cylinder_hom_ext ?_ ?_ fun x => ?_, hproj _ _ fun z =>
    (nerve.mk₁_homEquiv_apply ((Edge.mk z rfl rfl : Edge (T.δ 1 z) (T.δ 0 z)).map b)).trans
      (ComposableArrows.mk₁_hom _)⟩
  · rw [ι₀_comp_assoc, ι₀_nerveCocone, hw₀]
  · rw [ι₁_comp_assoc, ι₁_nerveCocone]
    exact (SSet.comp_const _ _).trans hH₁.symm
  · change (nerveCocone (LegLift.cocone p c y)).app _
      (w.app _ (T.σ 0 x), SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) = _
    rw [σ_naturality_apply]
    refine (ReducedPoints.nerveCocone_app_component _ _).trans ?_
    refine Eq.trans ?_ (hedge x).symm
    have hx : nerveEquiv (w.app _ x) = obj x :=
      (congrArg nerveEquiv (nerveLift_app_zero obj mor hid hcomp x)).trans
        (Equiv.apply_symm_apply _ _)
    rw [hx]
    exact ComposableArrows.mk₁_comp_eqToHom _ _

/-- **The paths over the cocone that end at `y` are weakly contractible** when the lifted legs
form a filtered category. -/
theorem isContractible_conePoints [IsFiltered (LegLift p c y)] (hy : p.obj y = c.pt) :
    IsContractible (Eventual.conePoints (nerveMap p) (nerveCocone c) (nerveEquiv.symm y)) := by
  refine isContractible_of_finite_eqvGen_homotopy fun T _ u' => ?_
  obtain ⟨w, hw, hwb⟩ := exists_lift_legLift p c y u'
  obtain ⟨t, K, hK₀, hK₁⟩ := DerivedGeometry.exists_homotopy_const_largeNerve _ w
  let Φ : nerve (LegLift p c y) ⟶ Eventual.conePoints (nerveMap p) (nerveCocone c)
      (nerveEquiv.symm y) :=
    Eventual.conePointsMk (nerveCocone (LegLift.cocone p c y))
      (nerveMap (LegLift.toIndex p c y)) (nerveCocone_legLift_comp p c y hy) (ι₁_nerveCocone _)
  have hΦ : w ≫ Φ = u' := by
    refine Eventual.conePoints_hom_ext ?_ ?_
    · exact (Eventual.conePointsEval_naturality w Φ).symm.trans
        ((congrArg (w ▷ Δ[1] ≫ ·) (Eventual.conePointsEval_mk _ _ _ _)).trans hw)
    · exact (Category.assoc _ _ _).trans
        ((congrArg (w ≫ ·) (Eventual.conePointsMk_base _ _ _ _)).trans hwb)
  refine ⟨Φ.app _ t, .rel _ _ ⟨RelativeMorphism.Homotopy.mk (K ≫ Φ) ?_ ?_
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim)⟩⟩
  · rw [← Category.assoc, hK₀, hΦ]
    rfl
  · rw [← Category.assoc, hK₁]
    exact SSet.const_comp _ _

variable {p c y}

/-- A morphism over `f ≫ v` factors uniquely through one over `f`, by a morphism over `v`. -/
theorem exists_factor
    (hfac : ∀ {a b : E} (φ : a ⟶ b) ⦃e : E⦄ (g : a ⟶ e) (w : p.obj b ⟶ p.obj e),
      p.map φ ≫ w = p.map g → ∃! χ : b ⟶ e, p.map χ = w ∧ φ ≫ χ = g)
    {a b e : E} {R S U : C} (f : R ⟶ S) (v : S ⟶ U) (φ : a ⟶ b) (g : a ⟶ e)
    [p.IsHomLift f φ] [p.IsHomLift (f ≫ v) g] :
    ∃ χ : b ⟶ e, p.IsHomLift v χ ∧ φ ≫ χ = g := by
  obtain rfl : p.obj b = S := IsHomLift.codomain_eq p f φ
  obtain rfl : p.obj e = U := IsHomLift.codomain_eq p (f ≫ v) g
  obtain rfl : p.obj a = R := IsHomLift.domain_eq p f φ
  obtain rfl : f = p.map φ := IsHomLift.eq_of_isHomLift p f φ
  obtain ⟨χ, ⟨hχ, hφ⟩, -⟩ := hfac φ g v (IsHomLift.eq_of_isHomLift p (p.map φ ≫ v) g)
  exact ⟨χ, hχ ▸ IsHomLift.map p χ, hφ⟩

/-- A lifted leg moves along every arrow of the diagram. -/
theorem exists_push
    (hlift : ∀ (a : E) {S : C} (f : p.obj a ⟶ S), ∃ (b : E) (φ : a ⟶ b), p.IsHomLift f φ)
    (hfac : ∀ {a b : E} (φ : a ⟶ b) ⦃e : E⦄ (g : a ⟶ e) (w : p.obj b ⟶ p.obj e),
      p.map φ ≫ w = p.map g → ∃! χ : b ⟶ e, p.map χ = w ∧ φ ≫ χ = g)
    (a : LegLift p c y) {j : J} (f : a.index ⟶ j) :
    ∃ (b : LegLift p c y) (φ : a ⟶ b), ∃ h : b.index = j, φ.index ≫ eqToHom h = f := by
  have := a.isHomLift
  have ha : p.obj a.point = F.obj a.index := IsHomLift.domain_eq p (c.ι.app a.index) a.hom
  obtain ⟨b, φ, hφ⟩ := hlift a.point (eqToHom ha ≫ F.map f)
  have hφ' : p.IsHomLift (F.map f) φ :=
    (IsHomLift.lift_eqToHom_comp_iff p (F.map f) φ ha).1 hφ
  have hg : p.IsHomLift (F.map f ≫ c.ι.app j) a.hom := by
    rw [c.w f]
    exact a.isHomLift
  obtain ⟨χ, hχ, hφχ⟩ := exists_factor hfac (F.map f) (c.ι.app j) φ a.hom
  exact ⟨⟨j, b, χ, hχ⟩, ⟨f, φ, hφ', hφχ⟩, rfl, Category.comp_id _⟩

/-- **The lifted legs form a filtered category** under the three conditions. -/
theorem isFiltered_legLift [IsFiltered J]
    (hlift : ∀ (a : E) {S : C} (f : p.obj a ⟶ S), ∃ (b : E) (φ : a ⟶ b), p.IsHomLift f φ)
    (hfac : ∀ {a b : E} (φ : a ⟶ b) ⦃e : E⦄ (g : a ⟶ e) (w : p.obj b ⟶ p.obj e),
      p.map φ ≫ w = p.map g → ∃! χ : b ⟶ e, p.map χ = w ∧ φ ≫ χ = g)
    (hess : ∃ (j : J) (a : E) (m : a ⟶ y), p.IsHomLift (c.ι.app j) m)
    (hfull : ∀ {j : J} {a b : E} (m : a ⟶ y) (m' : b ⟶ y),
      p.IsHomLift (c.ι.app j) m → p.IsHomLift (c.ι.app j) m' →
      ∃ (j' : J) (f : j ⟶ j') (d : E) (φ : a ⟶ d) (ψ : b ⟶ d) (n : d ⟶ y),
        p.IsHomLift (F.map f) φ ∧ p.IsHomLift (F.map f) ψ ∧ p.IsHomLift (c.ι.app j') n ∧
          φ ≫ n = m ∧ ψ ≫ n = m')
    (hfaith : ∀ {i j : J} (f : i ⟶ j) {a b : E} (χ χ' : a ⟶ b) (m : b ⟶ y),
      p.IsHomLift (F.map f) χ → p.IsHomLift (F.map f) χ' → p.IsHomLift (c.ι.app j) m →
      χ ≫ m = χ' ≫ m → ∃ (j' : J) (g : j ⟶ j') (d : E) (t : b ⟶ d),
        p.IsHomLift (F.map g) t ∧ χ ≫ t = χ' ≫ t) :
    IsFiltered (LegLift p c y) := by
  have : IsFilteredOrEmpty (LegLift p c y) := by
    refine ⟨fun a b => ?_, fun a b s s' => ?_⟩
    · obtain ⟨⟨ia, pa, ma, la⟩, φa, ha, -⟩ :=
        exists_push hlift hfac a (IsFiltered.leftToMax a.index b.index)
      obtain ⟨⟨ib, pb, mb, lb⟩, φb, hb, -⟩ :=
        exists_push hlift hfac b (IsFiltered.rightToMax a.index b.index)
      subst ha hb
      obtain ⟨j', f, d, φ, ψ, n, hφ, hψ, hn, hφn, hψn⟩ := hfull ma mb la lb
      exact ⟨⟨j', d, n, hn⟩, φa ≫ ⟨f, φ, hφ, hφn⟩, φb ≫ ⟨f, ψ, hψ, hψn⟩, trivial⟩
    · obtain ⟨⟨j, pb, mb, lb⟩, t, hj, ht⟩ :=
        exists_push hlift hfac b (IsFiltered.coeqHom s.index s'.index)
      dsimp only at hj ht
      subst hj
      rw [eqToHom_refl, Category.comp_id] at ht
      have he : (s ≫ t).index = (s' ≫ t).index := by
        change s.index ≫ t.index = s'.index ≫ t.index
        rw [ht]
        exact IsFiltered.coeq_condition _ _
      obtain ⟨j', g, d, t', ht', heq⟩ := hfaith (s ≫ t).index (s ≫ t).point (s' ≫ t).point mb
        (s ≫ t).isHomLift (he ▸ (s' ≫ t).isHomLift) lb ((s ≫ t).w.trans (s' ≫ t).w.symm)
      have hg : p.IsHomLift (F.map g ≫ c.ι.app j') mb := by
        rw [c.w g]
        exact lb
      obtain ⟨n, hn, ht'n⟩ := exists_factor hfac (F.map g) (c.ι.app j') t' mb
      let u' : (⟨_, pb, mb, lb⟩ : LegLift p c y) ⟶ ⟨j', d, n, hn⟩ := ⟨g, t', ht', ht'n⟩
      refine ⟨⟨j', d, n, hn⟩, t ≫ u', ?_⟩
      rw [← Category.assoc, ← Category.assoc]
      exact LegLift.hom_ext (congrArg (· ≫ g) he) heq
  obtain ⟨j, a, m, hm⟩ := hess
  exact { nonempty := ⟨⟨j, a, m, hm⟩⟩ }

end InfinityCat.GroupoidColimit

namespace SSet.Eventual

variable {J E C : Type (u + 1)} [Category.{u} J] [Category.{u} E] [Category.{u} C]
  (p : E ⥤ C) {F : J ⥤ C} (c : Cocone F)

/-- **Filtered colimits of groupoids.**  A functor cofibred in groupoids takes a cocone on a
filtered category to a colimit of spaces if objects over the apex come from the legs, two objects
over one vertex with morphisms to one object over the apex have morphisms over one arrow to a
third, compatibly, and two morphisms with one composite to the apex become equal later. -/
theorem isWeakEquivalence_start_of_groupoid [IsFiltered J]
    (hlift : ∀ (a : E) {S : C} (f : p.obj a ⟶ S), ∃ (b : E) (φ : a ⟶ b), p.IsHomLift f φ)
    (hfac : ∀ {a b : E} (φ : a ⟶ b) ⦃e : E⦄ (g : a ⟶ e) (w : p.obj b ⟶ p.obj e),
      p.map φ ≫ w = p.map g → ∃! χ : b ⟶ e, p.map χ = w ∧ φ ≫ χ = g)
    (hess : ∀ y : E, p.obj y = c.pt →
      ∃ (j : J) (a : E) (m : a ⟶ y), p.IsHomLift (c.ι.app j) m)
    (hfull : ∀ {j : J} {a b y : E} (m : a ⟶ y) (m' : b ⟶ y),
      p.IsHomLift (c.ι.app j) m → p.IsHomLift (c.ι.app j) m' →
      ∃ (j' : J) (f : j ⟶ j') (d : E) (φ : a ⟶ d) (ψ : b ⟶ d) (n : d ⟶ y),
        p.IsHomLift (F.map f) φ ∧ p.IsHomLift (F.map f) ψ ∧ p.IsHomLift (c.ι.app j') n ∧
          φ ≫ n = m ∧ ψ ≫ n = m')
    (hfaith : ∀ {i j : J} (f : i ⟶ j) {a b y : E} (χ χ' : a ⟶ b) (m : b ⟶ y),
      p.IsHomLift (F.map f) χ → p.IsHomLift (F.map f) χ' → p.IsHomLift (c.ι.app j) m →
      χ ≫ m = χ' ≫ m → ∃ (j' : J) (g : j ⟶ j') (d : E) (t : b ⟶ d),
        p.IsHomLift (F.map g) t ∧ χ ≫ t = χ' ≫ t) :
    HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd (nerveMap p) (snd (Δ[0] : SSet.{u + 1}) (nerve J) ▷ Δ[1] ≫ nerveCocone c))
      ι₀) := by
  have hp : leftFibrations (nerveMap p) := leftFibrations_nerveMap_of_existsUnique p hlift hfac
  have hK : ∀ (A : SSet.{u + 1}) [A.Finite] (s : A ⟶ nerve J),
      ∃ (v : (nerve J : SSet.{u + 1}) _⦋0⦌) (H : A ⊗ Δ[1] ⟶ nerve J),
        ι₀ ≫ H = s ∧ ι₁ ≫ H = const v := fun A _ s => by
    obtain ⟨t, H, h₀, h₁⟩ := DerivedGeometry.exists_homotopy_const_largeNerve A s
    exact ⟨_, H, h₀, h₁⟩
  refine isWeakEquivalence_start_of_eventuallyTrivial hp
    (x := nerveEquiv.symm c.pt) (ι₁_nerveCocone c) hK fun y hy => ?_
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  have hy' : p.obj y = c.pt := congrArg (fun z : ComposableArrows C 0 => z.obj 0) hy
  have := GroupoidColimit.isFiltered_legLift (y := y) hlift hfac (hess y hy')
    (fun m m' => hfull m m') fun f _ _ χ χ' m => hfaith f χ χ' m
  exact eventuallyTrivial_of_isWeakEquivalence
    (leftFibrations_conePointsBase hp ((ι₁_nerveCocone c).trans (congrArg const hy.symm))) hK
    (CobordismProgram.isWeakEquivalence_of_sSet
      (GroupoidColimit.isContractible_conePoints p c y hy'))

end SSet.Eventual

end
