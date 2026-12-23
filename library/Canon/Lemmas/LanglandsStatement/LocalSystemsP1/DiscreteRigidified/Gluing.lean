import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TorsorTwoOpens
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Torsors
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.FinitePoints
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Maps of torsors over points glue along two classes of points

Over the values in `R` of the points of finite type of a scheme over reduced algebras, maps of
torsors that are defined on two classes of points and agree on their intersection extend uniquely
to all points, once every point is covered by the restrictions to two comaximal principal opens
that lie in the two classes.

## Main definitions

* `LanglandsStatement.PointedPoints.IsOverId`: transformations over identities of the base.
* `LanglandsStatement.PointedPoints.restrictPoint`: restriction of a point to a principal open.

## Main results

* `DerivedGeometry.LocallyTrivialTorsor.existsUnique_glue`
* `LanglandsStatement.PointedPoints.existsUnique_glue_hom`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat HopfAlgebra
open InfinityCat.LeftLocalization InfinityCat.mappingFibration
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry.LocallyTrivialTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {x y yf yg yfg : LocallyTrivialTorsor k H}

/-- A map of torsors lies over an identity. -/
def IsOverId (m : x ⟶ y) : Prop :=
  ∃ h : x.base = y.base, m.base = eqToHom h

theorem IsOverId.eqToHom (h : x = y) : IsOverId (eqToHom h) := by
  subst h
  exact ⟨rfl, rfl⟩

theorem IsOverId.comp {z : LocallyTrivialTorsor k H} {m : x ⟶ y} {n : y ⟶ z}
    (hm : IsOverId m) (hn : IsOverId n) : IsOverId (m ≫ n) := by
  obtain ⟨⟨h, hm⟩, h', hn⟩ := hm, hn
  exact ⟨h.trans h', (congrArg₂ (· ≫ ·) hm hn).trans (eqToHom_trans _ _)⟩

theorem IsOverId.inv {m : x ⟶ y} {n : y ⟶ x} (hm : IsOverId m) (h : m ≫ n = 𝟙 x) :
    IsOverId n := by
  obtain ⟨hxy, hm⟩ := hm
  refine ⟨hxy.symm, (cancel_epi (CategoryTheory.eqToHom hxy)).1 ?_⟩
  rw [eqToHom_trans, eqToHom_refl, ← hm]
  exact congrArg Hom.base h

variable {f g : y.base} (hfg : f + g = 1) (a : y ⟶ yf) (b : y ⟶ yg)
  (hf : letI := a.base.hom.toRingHom.toAlgebra; IsLocalization.Away f yf.base)
  (hg : letI := b.base.hom.toRingHom.toAlgebra; IsLocalization.Away g yg.base)

include hfg hf hg in
/-- A map into a torsor is determined by its restrictions to two opens that cover the base. -/
theorem hom_ext_restrictions {m m' : x ⟶ y} (h : m.base = m'.base) (ha : m ≫ a = m' ≫ a)
    (hb : m ≫ b = m' ≫ b) : m = m' := by
  let _ := a.base.hom.toRingHom.toAlgebra
  let _ := b.base.hom.toRingHom.toAlgebra
  have : IsScalarTower k y.base yf.base :=
    .of_algebraMap_eq fun c ↦ (a.base.hom.commutes c).symm
  have : IsScalarTower k y.base yg.base :=
    .of_algebraMap_eq fun c ↦ (b.base.hom.commutes c).symm
  exact Hom.ext h (AlgHom.ext fun t ↦ AffineTorsor.Hom.injective_restrictions hfg
    (⟨a.map.toAlgHom, a.map.isEquivariant, a.map.map_algebraMap⟩ :
      AffineTorsor.Hom (IsScalarTower.toAlgHom k y.base yf.base) y.torsor yf.torsor)
    (⟨b.map.toAlgHom, b.map.isEquivariant, b.map.map_algebraMap⟩ :
      AffineTorsor.Hom (IsScalarTower.toAlgHom k y.base yg.base) y.torsor yg.torsor)
    (Prod.ext (DFunLike.congr_fun (congrArg (fun n : x ⟶ yf ↦ n.map.toAlgHom) ha) t)
      (DFunLike.congr_fun (congrArg (fun n : x ⟶ yg ↦ n.map.toAlgHom) hb) t)))

variable (c : yf ⟶ yfg) (d : yg ⟶ yfg) (w : a ≫ c = b ≫ d)
  (hfg' : letI := (a ≫ c).base.hom.toRingHom.toAlgebra; IsLocalization.Away (f * g) yfg.base)

include hfg hf hg w hfg' in
/-- **Maps of torsors glue along two opens that cover the base.** -/
theorem existsUnique_glue (hxy : x.base = y.base) (φ : x ⟶ yf) (ψ : x ⟶ yg)
    (hφ : φ.base = CategoryTheory.eqToHom hxy ≫ a.base)
    (hψ : ψ.base = CategoryTheory.eqToHom hxy ≫ b.base) (h : φ ≫ c = ψ ≫ d) :
    ∃! m : x ⟶ y, IsOverId m ∧ m ≫ a = φ ∧ m ≫ b = ψ := by
  obtain ⟨B, T, hT⟩ := x
  dsimp only at hxy
  subst hxy
  let _ := a.base.hom.toRingHom.toAlgebra
  let _ := b.base.hom.toRingHom.toAlgebra
  let _ := (a ≫ c).base.hom.toRingHom.toAlgebra
  have : IsScalarTower k y.base yf.base :=
    .of_algebraMap_eq fun c ↦ (a.base.hom.commutes c).symm
  have : IsScalarTower k y.base yg.base :=
    .of_algebraMap_eq fun c ↦ (b.base.hom.commutes c).symm
  have : IsScalarTower k y.base yfg.base :=
    .of_algebraMap_eq fun e ↦ ((a ≫ c).base.hom.commutes e).symm
  let A : AffineTorsor.Hom (IsScalarTower.toAlgHom k y.base yf.base) y.torsor yf.torsor :=
    ⟨a.map.toAlgHom, a.map.isEquivariant, a.map.map_algebraMap⟩
  let B' : AffineTorsor.Hom (IsScalarTower.toAlgHom k y.base yg.base) y.torsor yg.torsor :=
    ⟨b.map.toAlgHom, b.map.isEquivariant, b.map.map_algebraMap⟩
  let L : AffineTorsor.Hom (IsScalarTower.toAlgHom k y.base yfg.base) y.torsor yfg.torsor :=
    ⟨(a ≫ c).map.toAlgHom, (a ≫ c).map.isEquivariant, (a ≫ c).map.map_algebraMap⟩
  obtain ⟨m, ⟨hma, hmb⟩, hm⟩ := AffineTorsor.Hom.existsUnique_glue hfg A B' L c.map d.map rfl
    (congrArg (fun n : y ⟶ yfg ↦ n.map.toAlgHom) w.symm)
    (T := T)
    ⟨φ.map.toAlgHom, φ.map.isEquivariant, fun e ↦ (φ.map.map_algebraMap e).trans
      (congrArg (algebraMap _ yf.torsor.A)
        (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hφ.trans (Category.id_comp _))) e))⟩
    ⟨ψ.map.toAlgHom, ψ.map.isEquivariant, fun e ↦ (ψ.map.map_algebraMap e).trans
      (congrArg (algebraMap _ yg.torsor.A)
        (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hψ.trans (Category.id_comp _))) e))⟩
    (congrArg (fun n : (⟨y.base, T, hT⟩ : LocallyTrivialTorsor k H) ⟶ yfg ↦ n.map.toAlgHom) h)
  refine ⟨⟨𝟙 _, m⟩, ⟨⟨rfl, rfl⟩, Hom.ext hφ.symm hma, Hom.ext hψ.symm hmb⟩, ?_⟩
  rintro m' ⟨⟨_, hm'⟩, ha, hb⟩
  refine hom_ext_restrictions hfg a b hf hg hm' ?_ ?_
  · exact ha.trans (Hom.ext hφ.symm hma).symm
  · exact hb.trans (Hom.ext hψ.symm hmb).symm

end DerivedGeometry.LocallyTrivialTorsor

namespace LanglandsStatement.PointedPoints

variable {k : Type u} [Field k] {Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}
  {X : Over (Spec (CommRingCat.of k))}

/-- The values in `R` of the points of finite type. -/
abbrev finiteValues (R : CommAlgCat.{u} k) : FinitePoints Ψ X ⥤ CommAlgCat.{u} k :=
  incl ⋙ push Ψ R ⋙ arrowsUnderπ alg R ⋙ alg

/-- Restriction of a point to a principal open. -/
def restrictPoint (z : FinitePoints Ψ X) (f : z.1.obj) : FinitePoints Ψ X :=
  have : Algebra.FiniteType k z.1.obj := z.1.property
  ⟨⟨CommAlgCat.of k (Localization.Away f), .trans ‹_› inferInstance⟩,
    ((Scheme.schemePoints (CommRingCat.of k)).obj X).map
      (Ψ.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k z.1.obj (Localization.Away f)) :
        z.1.obj ⟶ CommAlgCat.of k (Localization.Away f))) z.2⟩

/-- The map of a restriction. -/
def restrictPointHom (z : FinitePoints Ψ X) (f : z.1.obj) : z ⟶ restrictPoint z f :=
  CategoryOfElements.homMk _ _ (ObjectProperty.homMk
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k z.1.obj (Localization.Away f)))) rfl

/-- Maps that invert the element factor through the restriction. -/
theorem exists_restrictPointHom_comp {z w : FinitePoints Ψ X} (m : z ⟶ w) {f : z.1.obj}
    (hf : IsUnit (m.1.hom.hom f)) :
    ∃ m' : restrictPoint z f ⟶ w, restrictPointHom z f ≫ m' = m := by
  let l : Localization.Away f →ₐ[k] w.1.obj :=
    { IsLocalization.Away.lift (S := Localization.Away f) f (g := m.1.hom.hom.toRingHom) hf with
      commutes' := fun c ↦ by
        rw [IsScalarTower.algebraMap_apply k z.1.obj (Localization.Away f)]
        exact (IsLocalization.Away.lift_eq f hf _).trans (m.1.hom.hom.commutes c) }
  let l' : (restrictPoint z f).1 ⟶ w.1 := ObjectProperty.homMk (CommAlgCat.ofHom l)
  have hl : (restrictPointHom z f).1 ≫ l' = m.1 := ObjectProperty.hom_ext _
    (CommAlgCat.hom_ext (AlgHom.ext fun e ↦ IsLocalization.Away.lift_eq (S := Localization.Away f) f hf e))
  exact ⟨CategoryOfElements.homMk _ _ l' ((Functor.map_comp_apply _ _ _ _).symm.trans
    ((congrArg (fun h ↦ ((ObjectProperty.ι _) ⋙ Ψ ⋙
      (Scheme.schemePoints (CommRingCat.of k)).obj X).map h z.2) hl).trans m.2)),
    CategoryOfElements.ext _ _ _ hl⟩

/-- The restricted values are the localisation. -/
theorem isLocalization_away_restrictPointHom (R : CommAlgCat.{u} k) (z : FinitePoints Ψ X)
    (f : z.1.obj) :
    letI := ((finiteValues R).map (restrictPointHom z f)).hom.toRingHom.toAlgebra
    IsLocalization.Away (show (finiteValues R).obj z from (1 : R) ⊗ₜ[k] f)
      ((finiteValues R).obj (restrictPoint z f)) := by
  let _ : Algebra (R ⊗[k] z.1.obj) (R ⊗[k] Localization.Away f) :=
    (Algebra.TensorProduct.map (AlgHom.id k R)
      (IsScalarTower.toAlgHom k z.1.obj (Localization.Away f))).toRingHom.toAlgebra
  have : IsScalarTower R (R ⊗[k] z.1.obj) (R ⊗[k] Localization.Away f) :=
    .of_algebraMap_eq fun r ↦ by simp [RingHom.algebraMap_toAlgebra]
  have h := IsLocalization.tensorProduct_tensorProduct_right k R (Submonoid.powers f)
    (Localization.Away f) (RingHom.ext fun e ↦ by simp [RingHom.algebraMap_toAlgebra])
  rw [Submonoid.map_powers] at h
  exact h

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Localisations of values are localisations of the bases of torsors over them. -/
theorem isLocalization_away_of_forget_eq {K : Type*} [Category K]
    {G : K ⥤ LocallyTrivialTorsor k H} {D : K ⥤ CommAlgCat.{u} k}
    (hG : G ⋙ LocallyTrivialTorsor.forget k H = D) {z w : K} (m : z ⟶ w) (r : D.obj z)
    (h : letI := (D.map m).hom.toRingHom.toAlgebra; IsLocalization.Away r (D.obj w)) :
    letI := (G.map m).base.hom.toRingHom.toAlgebra
    IsLocalization.Away (show (G.obj z).base from (eqToHom (Functor.congr_obj hG z).symm).hom r)
      (G.obj w).base := by
  subst hG
  exact h

/-- Maps between two functors to torsors over the same values commute with the values. -/
theorem base_map_comm {K : Type*} [Category K] {G G' : K ⥤ LocallyTrivialTorsor k H}
    {D : K ⥤ CommAlgCat.{u} k} (hG : G ⋙ LocallyTrivialTorsor.forget k H = D)
    (hG' : G' ⋙ LocallyTrivialTorsor.forget k H = D) {z w : K} (m : z ⟶ w) :
    (G.map m).base ≫ eqToHom ((Functor.congr_obj hG w).trans (Functor.congr_obj hG' w).symm :
        (G.obj w).base = (G'.obj w).base) =
      eqToHom ((Functor.congr_obj hG z).trans (Functor.congr_obj hG' z).symm :
        (G.obj z).base = (G'.obj z).base) ≫ (G'.map m).base := by
  subst hG'
  refine (congrArg (· ≫ _) (Functor.congr_hom hG m)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl))).trans
      (Category.comp_id _))))

/-- A transformation between functors to torsors lies over identities. -/
def IsOverId {K : Type*} [Category K] {G G' : K ⥤ LocallyTrivialTorsor k H} (φ : G ⟶ G') : Prop :=
  ∀ z, LocallyTrivialTorsor.IsOverId (φ.app z)

variable {R : CommAlgCat.{u} k} {U₀ U₁ : ObjectProperty (FinitePoints Ψ X)}
  (hU₀ : ∀ {z w : FinitePoints Ψ X}, (z ⟶ w) → U₀ z → U₀ w)
  (hU₁ : ∀ {z w : FinitePoints Ψ X}, (z ⟶ w) → U₁ z → U₁ w)
  (hcover : ∀ z : FinitePoints Ψ X, ∃ f g : z.1.obj, f + g = 1 ∧
    U₀ (restrictPoint z f) ∧ U₁ (restrictPoint z g))
  {G G' : FinitePoints Ψ X ⥤ LocallyTrivialTorsor k H}
  (hG : G ⋙ LocallyTrivialTorsor.forget k H = finiteValues R)
  (hG' : G' ⋙ LocallyTrivialTorsor.forget k H = finiteValues R)

include hU₀ hU₁ hcover hG hG' in
/-- **Transformations of torsors over points glue.** -/
theorem existsUnique_glue_hom (φ₀ : U₀.ι ⋙ G ⟶ U₀.ι ⋙ G') (φ₁ : U₁.ι ⋙ G ⟶ U₁.ι ⋙ G')
    (h₀ : IsOverId φ₀) (h₁ : IsOverId φ₁)
    (h : ∀ z (hz₀ : U₀ z) (hz₁ : U₁ z), φ₀.app ⟨z, hz₀⟩ = φ₁.app ⟨z, hz₁⟩) :
    ∃! φ : G ⟶ G', IsOverId φ ∧ Functor.whiskerLeft U₀.ι φ = φ₀ ∧
      Functor.whiskerLeft U₁.ι φ = φ₁ := by
  have hbase : ∀ z, (G.obj z).base = (G'.obj z).base := fun z ↦
    (Functor.congr_obj hG z).trans (Functor.congr_obj hG' z).symm
  have hmap : ∀ {z w} (m : z ⟶ w),
      (G.map m).base ≫ eqToHom (hbase w) = eqToHom (hbase z) ≫ (G'.map m).base :=
    fun m ↦ base_map_comm hG hG' m
  let ι : ∀ z : FinitePoints Ψ X, z.1.obj →ₐ[k] (G'.obj z).base := fun z ↦
    (eqToHom (Functor.congr_obj hG' z).symm).hom.comp
      (Algebra.TensorProduct.includeRight : z.1.obj →ₐ[k] R ⊗[k] z.1.obj)
  have haway : ∀ (z : FinitePoints Ψ X) (f : z.1.obj),
      letI := (G'.map (restrictPointHom z f)).base.hom.toRingHom.toAlgebra
      IsLocalization.Away (ι z f) (G'.obj (restrictPoint z f)).base := fun z f ↦
    isLocalization_away_of_forget_eq hG' _ _ (isLocalization_away_restrictPointHom R z f)
  -- maps into points of the classes
  let P : ∀ z, (G.obj z ⟶ G'.obj z) → Prop := fun z ψ ↦ LocallyTrivialTorsor.IsOverId ψ ∧
    (∀ w (hw : U₀ w) (m : z ⟶ w), G.map m ≫ φ₀.app ⟨w, hw⟩ = ψ ≫ G'.map m) ∧
    ∀ w (hw : U₁ w) (m : z ⟶ w), G.map m ≫ φ₁.app ⟨w, hw⟩ = ψ ≫ G'.map m
  have nat₀ : ∀ {z w} (m : z ⟶ w) (hz : U₀ z) (hw : U₀ w),
      G.map m ≫ φ₀.app ⟨w, hw⟩ = φ₀.app ⟨z, hz⟩ ≫ G'.map m := fun {z w} m hz hw ↦
    φ₀.naturality (ObjectProperty.homMk (X := ⟨z, hz⟩) (Y := ⟨w, hw⟩) m)
  have nat₁ : ∀ {z w} (m : z ⟶ w) (hz : U₁ z) (hw : U₁ w),
      G.map m ≫ φ₁.app ⟨w, hw⟩ = φ₁.app ⟨z, hz⟩ ≫ G'.map m := fun {z w} m hz hw ↦
    φ₁.naturality (ObjectProperty.homMk (X := ⟨z, hz⟩) (Y := ⟨w, hw⟩) m)
  -- two maps that agree on the opens of a cover are equal
  have ext : ∀ {x} (z : FinitePoints Ψ X) (f g : z.1.obj), f + g = 1 →
      ∀ {m m' : x ⟶ G'.obj z}, m.base = m'.base →
      m ≫ G'.map (restrictPointHom z f) = m' ≫ G'.map (restrictPointHom z f) →
      m ≫ G'.map (restrictPointHom z g) = m' ≫ G'.map (restrictPointHom z g) → m = m' := by
    intro x z f g hfg m m' hm ha hb
    exact LocallyTrivialTorsor.hom_ext_restrictions (by rw [← map_add, hfg, map_one]) _ _
      (haway z f) (haway z g) hm ha hb
  have hP : ∀ z, ∃! ψ, P z ψ := by
    intro z
    obtain ⟨f, g, hfg, hzf, hzg⟩ := hcover z
    let a := restrictPointHom z f
    let b := restrictPointHom z g
    obtain ⟨c, hc⟩ := exists_restrictPointHom_comp (restrictPointHom z (f * g)) (f := f)
      (isUnit_of_mul_isUnit_left (y := (restrictPointHom z (f * g)).1.hom.hom g) (by
        rw [← map_mul]
        exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (f * g)) (f * g)))
    obtain ⟨d, hd⟩ := exists_restrictPointHom_comp (restrictPointHom z (f * g)) (f := g)
      (isUnit_of_mul_isUnit_right (x := (restrictPointHom z (f * g)).1.hom.hom f) (by
        rw [← map_mul]
        exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (f * g)) (f * g)))
    have hfg' := haway z (f * g)
    rw [map_mul] at hfg'
    have hfab : G'.map a ≫ G'.map c = G'.map (restrictPointHom z (f * g)) :=
      (G'.map_comp a c).symm.trans (congrArg G'.map hc)
    obtain ⟨ψ, ⟨hψ, hψa, hψb⟩, -⟩ := LocallyTrivialTorsor.existsUnique_glue
      (x := G.obj z) (by rw [← map_add, hfg, map_one])
      (G'.map a) (G'.map b) (haway z f) (haway z g) (G'.map c) (G'.map d)
      (hfab.trans ((congrArg G'.map hd.symm).trans (G'.map_comp b d)))
      (by rw [← hfab] at hfg'; exact hfg') (hbase z)
      (G.map a ≫ φ₀.app ⟨_, hzf⟩) (G.map b ≫ φ₁.app ⟨_, hzg⟩)
      (by
        obtain ⟨_, e⟩ := h₀ ⟨_, hzf⟩
        exact (congrArg ((G.map a).base ≫ ·) e).trans (hmap a))
      (by
        obtain ⟨_, e⟩ := h₁ ⟨_, hzg⟩
        exact (congrArg ((G.map b).base ≫ ·) e).trans (hmap b))
      (by
        refine (Category.assoc _ _ _).trans ((congrArg (G.map a ≫ ·)
          (nat₀ c hzf (hU₀ c hzf)).symm).trans ?_)
        refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (G.map b ≫ ·)
          (nat₁ d hzg (hU₁ d hzg)).symm)).symm
        rw [← Category.assoc, ← Category.assoc, ← G.map_comp, ← G.map_comp, hc, hd,
          h _ (hU₀ c hzf) (hU₁ d hzg)])
    have step : ∀ (w : FinitePoints Ψ X) (m : z ⟶ w) (φw : G.obj w ⟶ G'.obj w),
        LocallyTrivialTorsor.IsOverId φw →
        (∀ v (m' : w ⟶ v) (hv : U₀ v), G.map m' ≫ φ₀.app ⟨v, hv⟩ = φw ≫ G'.map m') →
        (∀ v (m' : w ⟶ v) (hv : U₁ v), G.map m' ≫ φ₁.app ⟨v, hv⟩ = φw ≫ G'.map m') →
        G.map m ≫ φw = ψ ≫ G'.map m := by
      intro w m φw hφw hw₀ hw₁
      refine ext w (m.1.hom.hom f) (m.1.hom.hom g) (by rw [← map_add, hfg, map_one]) ?_ ?_ ?_
      · obtain ⟨_, e⟩ := hφw
        obtain ⟨_, e'⟩ := hψ
        exact (congrArg ((G.map m).base ≫ ·) e).trans ((hmap m).trans
          (congrArg (· ≫ (G'.map m).base) e').symm)
      · obtain ⟨m', hm'⟩ := exists_restrictPointHom_comp (m ≫ restrictPointHom w (m.1.hom.hom f))
          (f := f) (IsLocalization.Away.algebraMap_isUnit (R := w.1.obj) (S := Localization.Away (m.1.hom.hom f)) (m.1.hom.hom f))
        have hw := hU₀ m' hzf
        calc (G.map m ≫ φw) ≫ G'.map (restrictPointHom w _)
            = G.map (m ≫ restrictPointHom w _) ≫ φ₀.app ⟨_, hw⟩ := by
              rw [Category.assoc, ← hw₀ _ _ hw, ← Category.assoc, ← G.map_comp]
          _ = (G.map a ≫ φ₀.app ⟨_, hzf⟩) ≫ G'.map m' := by
              rw [← hm', G.map_comp, Category.assoc, nat₀ m' hzf hw, ← Category.assoc]
          _ = ψ ≫ G'.map (a ≫ m') := by rw [← hψa, Category.assoc, ← G'.map_comp]
          _ = _ := by rw [show a ≫ m' = _ from hm', G'.map_comp, ← Category.assoc]
      · obtain ⟨m', hm'⟩ := exists_restrictPointHom_comp (m ≫ restrictPointHom w (m.1.hom.hom g))
          (f := g) (IsLocalization.Away.algebraMap_isUnit (R := w.1.obj) (S := Localization.Away (m.1.hom.hom g)) (m.1.hom.hom g))
        have hw := hU₁ m' hzg
        calc (G.map m ≫ φw) ≫ G'.map (restrictPointHom w _)
            = G.map (m ≫ restrictPointHom w _) ≫ φ₁.app ⟨_, hw⟩ := by
              rw [Category.assoc, ← hw₁ _ _ hw, ← Category.assoc, ← G.map_comp]
          _ = (G.map b ≫ φ₁.app ⟨_, hzg⟩) ≫ G'.map m' := by
              rw [← hm', G.map_comp, Category.assoc, nat₁ m' hzg hw, ← Category.assoc]
          _ = ψ ≫ G'.map (b ≫ m') := by rw [← hψb, Category.assoc, ← G'.map_comp]
          _ = _ := by rw [show b ≫ m' = _ from hm', G'.map_comp, ← Category.assoc]
    refine ⟨ψ, ⟨hψ, fun w hw m ↦ ?_, fun w hw m ↦ ?_⟩, fun ψ' hψ' ↦ ?_⟩
    · refine step w m _ (h₀ ⟨w, hw⟩) (fun v m' hv ↦ nat₀ m' hw hv) fun v m' hv ↦ ?_
      rw [← h v (hU₀ m' hw) hv]
      exact nat₀ m' hw _
    · refine step w m _ (h₁ ⟨w, hw⟩) (fun v m' hv ↦ ?_) fun v m' hv ↦ nat₁ m' hw hv
      rw [h v hv (hU₁ m' hw)]
      exact nat₁ m' hw _
    · obtain ⟨⟨_, e⟩, hw₀, hw₁⟩ := hψ'
      obtain ⟨_, e'⟩ := hψ
      exact ext z f g hfg (e.trans e'.symm) ((hw₀ _ hzf a).symm.trans hψa.symm)
        ((hw₁ _ hzg b).symm.trans hψb.symm)
  choose ψ hψ hψu using hP
  refine ⟨{ app := ψ, naturality := fun z w m ↦ ?_ }, ⟨fun z ↦ (hψ z).1, ?_, ?_⟩, ?_⟩
  · obtain ⟨f, g, hfg, hwf, hwg⟩ := hcover w
    refine ext w f g hfg ?_ ?_ ?_
    · obtain ⟨_, e⟩ := (hψ w).1
      obtain ⟨_, e'⟩ := (hψ z).1
      exact (congrArg ((G.map m).base ≫ ·) e).trans ((hmap m).trans
        (congrArg (· ≫ (G'.map m).base) e').symm)
    · rw [Category.assoc, Category.assoc, ← (hψ w).2.1 _ hwf, ← Category.assoc, ← G.map_comp,
        (hψ z).2.1 _ hwf, G'.map_comp]
    · rw [Category.assoc, Category.assoc, ← (hψ w).2.2 _ hwg, ← Category.assoc, ← G.map_comp,
        (hψ z).2.2 _ hwg, G'.map_comp]
  · refine NatTrans.ext (funext fun z ↦ ?_)
    have := (hψ z.obj).2.1 z.obj z.property (𝟙 z.obj)
    rw [G.map_id, G'.map_id, Category.id_comp, Category.comp_id] at this
    exact this.symm
  · refine NatTrans.ext (funext fun z ↦ ?_)
    have := (hψ z.obj).2.2 z.obj z.property (𝟙 z.obj)
    rw [G.map_id, G'.map_id, Category.id_comp, Category.comp_id] at this
    exact this.symm
  · rintro φ ⟨hφ, rfl, rfl⟩
    exact NatTrans.ext (funext fun z ↦ hψu z _ ⟨hφ z,
      fun w _ m ↦ φ.naturality m, fun w _ m ↦ φ.naturality m⟩)

end LanglandsStatement.PointedPoints

end
