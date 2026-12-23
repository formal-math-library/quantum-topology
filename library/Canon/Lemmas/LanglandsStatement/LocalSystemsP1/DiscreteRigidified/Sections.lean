import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.Sections
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.Charts

/-!
# Torsors over the points of the projective line, pointed at one

Torsors over the values in a `ℚ`-algebra `R` of the points of finite type of the projective line
restrict to rigidified families on the two charts and glue from them, so between any two with a
given trivialisation at the point one there is exactly one map.  Hence sections of the torsors
over the points and the rational point with trivial value at the rational point form a category
equivalent to a point.

## Main results

* `LanglandsStatement.ProjectiveLine.existsUnique_pointedHom`
* `LanglandsStatement.ProjectiveLine.exists_trivialSection`
* `LanglandsStatement.ProjectiveLine.existsUnique_sectionHom`
-/

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra
open DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open LanglandsStatement.PointedPoints DerivedGeometry.ClassicalPrestack
open scoped TensorProduct

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : CommAlgCat.{u} k}

namespace TorsorFamily

variable {E : ObjectProperty (LinePoint k)}

/-- A functor to the torsors over the values is that of a family. -/
theorem exists_iso_toSectionObj (G : E.FullSubcategory ⥤ LocallyTrivialTorsor k H)
    (hG : G ⋙ LocallyTrivialTorsor.forget k H = E.ι ⋙ LinePoint.values R) :
    ∃ (F : TorsorFamily H R E) (θ : G ≅ F.toSectionObj), IsOverId θ.hom := by
  let t : TorsorSection H R E := ⟨downSmall.{u} ⋙ G ⋙ upSmall.{u},
    congrArg (fun D ↦ downSmall.{u} ⋙ D ⋙ upSmall.{u}) hG⟩
  exact ⟨t.family, NatIso.ofComponents (fun z ↦ t.toValueIso z)
    (fun f ↦ LocallyTrivialTorsor.Hom.ext (t.pointMap_base f)
      (t.existsUnique_valueMap f).choose_spec.1.symm), fun z ↦ ⟨t.point_base z, rfl⟩⟩

/-- A transformation over identities between the functors of two families is a map of them. -/
theorem exists_toSection_map_eq {F F' : TorsorFamily H R E}
    (φ : F.toSectionObj ⟶ F'.toSectionObj) (hφ : IsOverId φ) :
    ∃ α : F ⟶ F', toSection.map α = φ := by
  have hb : ∀ z, (φ.app z).base = 𝟙 _ := fun z ↦ (hφ z).choose_spec
  let α : F ⟶ F' :=
    ⟨fun z ↦ ⟨(φ.app z).map.toAlgHom, (φ.app z).map.isEquivariant, fun x ↦
        ((φ.app z).map.map_algebraMap x).trans (congrArg (algebraMap (R ⊗[k] z.obj.alg) (F'.torsor z).A)
          (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hb z)) x))⟩,
      fun f ↦ (congrArg (fun m : F.toSectionObj.obj _ ⟶ F'.toSectionObj.obj _ ↦ m.map.toAlgHom)
        (φ.naturality f)).symm⟩
  exact ⟨α, NatTrans.ext (funext fun z ↦ LocallyTrivialTorsor.Hom.ext (hb z).symm rfl)⟩

/-- A map of families lies over identities. -/
theorem isOverId_toSection_map {F F' : TorsorFamily H R E} (α : F ⟶ F') :
    IsOverId (toSection.map α) :=
  fun _ ↦ ⟨rfl, rfl⟩

/-- A map of families is determined by its transformation. -/
theorem toSection_map_injective {F F' : TorsorFamily H R E} {α β : F ⟶ F'}
    (h : toSection.map α = toSection.map β) : α = β :=
  hom_ext fun z ↦ congrArg (fun φ : F.toSectionObj ⟶ F'.toSectionObj ↦ (φ.app z).map.toAlgHom) h

end TorsorFamily

variable {Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k} (e : Ψ ≅ CommAlgCat.nilradicalReduction k)

/-- The values of the points of a chart. -/
theorem chartPoints_finiteValues (i : Fin 2) :
    chartPoints e i ⋙ finiteValues R = (finitePoints k).ι ⋙ LinePoint.values R :=
  rfl

section Squares

variable {C : Type*} [Category C] {a b c a₁ a' b' c' a₁' : C} {M : b ⟶ c} {M' : b' ⟶ c'}
  {o : a₁ ⟶ a} {o' : a₁' ⟶ a'} (θ : a₁ ≅ b) (θw : a ≅ c) (η : a₁' ≅ b') (ηw : a' ≅ c')

/-- A commutative square moved to isomorphic sides. -/
theorem conj_comm (hθ : θ.hom ≫ M = o ≫ θw.hom) (hη : η.hom ≫ M' = o' ≫ ηw.hom) {A₀ : b ⟶ b'}
    {A : c ⟶ c'} (h : M ≫ A = A₀ ≫ M') :
    (θ.hom ≫ A₀ ≫ η.inv) ≫ o' = o ≫ θw.hom ≫ A ≫ ηw.inv := by
  rw [← reassoc_of% hθ, reassoc_of% h, ← cancel_mono ηw.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← hη, Iso.inv_hom_id_assoc]

/-- A commutative square moved back along isomorphic sides. -/
theorem comm_of_conj (hθ : θ.hom ≫ M = o ≫ θw.hom) (hη : η.hom ≫ M' = o' ≫ ηw.hom)
    {f₁ : a₁ ⟶ a₁'} {f : a ⟶ a'} (h : o ≫ f = f₁ ≫ o') :
    M ≫ θw.inv ≫ f ≫ ηw.hom = (θ.inv ≫ f₁ ≫ η.hom) ≫ M' := by
  rw [← cancel_epi θ.hom, reassoc_of% hθ]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hη]
  rw [reassoc_of% h]

/-- A map is the conjugate of the map it conjugates to. -/
theorem eq_conj_of_eq {A₀ : b ⟶ b'} {f : a₁ ⟶ a₁'} (h : A₀ = θ.inv ≫ f ≫ η.hom) :
    f = θ.hom ≫ A₀ ≫ η.inv := by
  simp [h]

end Squares

variable (G : FinitePoints Ψ (projectiveLine k) ⥤ LocallyTrivialTorsor k H)
  (hG : G ⋙ LocallyTrivialTorsor.forget k H = finiteValues R)

/-- The trivial torsor over `R`. -/
abbrev trivialPoint (H : Type u) [CommRing H] [HopfAlgebra k H] (R : CommAlgCat.{u} k) :
    LocallyTrivialTorsor k H :=
  ⟨R, AffineTorsor.trivial k H R, AffineTorsor.isLocallyTrivial_trivial R⟩

/-- A map to the trivial torsor over `R` from the torsor at the rational point. -/
abbrev IsPointing (t : G.obj (groundPoint Ψ (chartLineOne k ≫ chartIncl k 0)) ⟶ trivialPoint H R) :
    Prop :=
  t.base = eqToHom (Functor.congr_obj hG _) ≫
    (CommAlgCat.ofHom (Algebra.TensorProduct.rid k k R).toAlgHom :
      CommAlgCat.of k (R ⊗[k] k) ⟶ R)

/-- The torsors on equal points are identified over the identity. -/
theorem isOverId_map_sameAlgIso (A : (finiteTypeProp (k := k)).FullSubcategory)
    {x y : (algSpec (CommRingCat.of k)).obj (Opposite.op (Ψ.obj A.obj)) ⟶ projectiveLine k}
    (h : x = y) : LocallyTrivialTorsor.IsOverId (G.map (sameAlgIso A h).inv) := by
  subst h
  exact ⟨rfl, congrArg LocallyTrivialTorsor.Hom.base (G.map_id _)⟩

/-- Over an identity followed by a map over `ρ` lies over `ρ`. -/
theorem base_comp_eq {x y z : LocallyTrivialTorsor k H} {m : x ⟶ y}
    (hm : LocallyTrivialTorsor.IsOverId m) {n : y ⟶ z} {Q : CommAlgCat.{u} k} {h : y.base = Q}
    {ρ : Q ⟶ z.base} (hn : n.base = eqToHom h ≫ ρ) :
    ∃ h' : x.base = Q, (m ≫ n).base = eqToHom h' ≫ ρ := by
  obtain ⟨hxy, hm⟩ := hm
  exact ⟨hxy.trans h, (congrArg₂ (· ≫ ·) hm hn).trans (eqToHom_trans_assoc _ _ _)⟩

include hG in
/-- **The rigidified family of torsors over the points.** -/
theorem exists_rigidifiedFamily
    (t : G.obj (groundPoint Ψ (chartLineOne k ≫ chartIncl k 0)) ⟶ trivialPoint H R)
    (ht : IsPointing G hG t) :
    ∃ (X : RigidifiedFamily k H R) (θ₀ : chartPoints e 0 ⋙ G ≅ X.zero.toSectionObj)
      (θ₁ : chartPoints e 1 ⋙ G ≅ X.infinity.toSectionObj)
      (θ : ((overlapIncl k).functor ⋙ chartPoints e 0) ⋙ G ≅ X.overlap.toSectionObj)
      (T : X.overlap.toSectionObj.obj (onePoint k) ⟶ trivialPoint H R),
      IsOverId θ₀.hom ∧ IsOverId θ₁.hom ∧ IsOverId θ.hom ∧
      T.base = CommAlgCat.ofHom (Algebra.TensorProduct.rid k k R).toAlgHom ∧
      T.map.toAlgHom = X.point.toAlgHom ∧
      (∀ w, θ₀.hom.app ((overlapIncl k).functor.obj w) ≫
        (TorsorFamily.toSection.map X.zeroMap).app w = θ.hom.app w) ∧
      (∀ w, θ₁.hom.app ((overlapInfty k).functor.obj w) ≫
        (TorsorFamily.toSection.map X.inftyMap).app w =
          G.map ((overlapIso e).inv.app w) ≫ θ.hom.app w) ∧
      θ.hom.app (onePoint k) ≫ T = G.map (eqToHom (chartPoints_onePoint e)) ≫ t := by
  obtain ⟨F₀, θ₀, h₀⟩ := TorsorFamily.exists_iso_toSectionObj (chartPoints e 0 ⋙ G)
    ((congrArg (chartPoints e 0 ⋙ ·) hG).trans (chartPoints_finiteValues e 0))
  obtain ⟨F₁, θ₁, h₁⟩ := TorsorFamily.exists_iso_toSectionObj (chartPoints e 1 ⋙ G)
    ((congrArg (chartPoints e 1 ⋙ ·) hG).trans (chartPoints_finiteValues e 1))
  let ψ : ((TorsorFamily.restrict (overlapInfty k)).obj F₁).toSectionObj ⟶
      ((TorsorFamily.restrict (overlapIncl k)).obj F₀).toSectionObj :=
    Functor.whiskerLeft (overlapInfty k).functor θ₁.inv ≫
      Functor.whiskerRight (overlapIso e).inv G ≫
        Functor.whiskerLeft (overlapIncl k).functor θ₀.hom
  have hψ : IsOverId ψ := by
    intro w
    exact ((h₁ _).inv (θ₁.hom_inv_id_app _)).comp (LocallyTrivialTorsor.IsOverId.comp
      (isOverId_map_sameAlgIso G ⟨w.obj.alg, w.property.1⟩
        (chartPointHom_eq_of_mul_eq_one e (reducedPt_overlap_mul_eq_one w))) (h₀ _))
  obtain ⟨β, hβ⟩ := TorsorFamily.exists_toSection_map_eq ψ hψ
  let o := (overlapIncl k).functor.obj (onePoint k)
  let T : F₀.toSectionObj.obj o ⟶ trivialPoint H R :=
    θ₀.inv.app o ≫ G.map (eqToHom (chartPoints_onePoint e)) ≫ t
  have hT : T.base = CommAlgCat.ofHom (Algebra.TensorProduct.rid k k R).toAlgHom := by
    have hc := LocallyTrivialTorsor.IsOverId.eqToHom (congrArg G.obj (chartPoints_onePoint e))
    rw [← eqToHom_map G (chartPoints_onePoint e)] at hc
    obtain ⟨_, hb⟩ := base_comp_eq (Q := CommAlgCat.of k (R ⊗[k] k))
      ((h₀ o).inv (θ₀.hom_inv_id_app o))
      ((base_comp_eq (Q := CommAlgCat.of k (R ⊗[k] k)) hc ht).choose_spec)
    exact hb.trans (Category.id_comp _)
  let X : RigidifiedFamily k H R :=
    { zero := F₀
      infinity := F₁
      overlap := (TorsorFamily.restrict (overlapIncl k)).obj F₀
      zeroMap := 𝟙 _
      inftyMap := β
      point := ⟨T.map.toAlgHom, T.map.isEquivariant, fun x ↦ (T.map.map_algebraMap x).trans
        (congrArg (algebraMap _ _) (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hT) x))⟩ }
  refine ⟨X, θ₀, θ₁, Functor.isoWhiskerLeft (overlapIncl k).functor θ₀, T, h₀, h₁,
    fun w ↦ h₀ _, hT, rfl, fun w ↦ Category.comp_id _, fun w ↦ ?_, ?_⟩
  · refine (congrArg (θ₁.hom.app _ ≫ ·) (NatTrans.congr_app hβ w)).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (θ₁.hom_inv_id_app _)).trans (Category.id_comp _))
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (θ₀.hom_inv_id_app _)).trans (Category.id_comp _))

variable [CharZero k] [Algebra ℚ R]
  (G' : FinitePoints Ψ (projectiveLine k) ⥤ LocallyTrivialTorsor k H)
  (hG' : G' ⋙ LocallyTrivialTorsor.forget k H = finiteValues R)

include e hG hG' in
/-- **Torsors over the points with a trivialisation at one have exactly one map.** -/
theorem existsUnique_pointedHom
    (t : G.obj (groundPoint Ψ (chartLineOne k ≫ chartIncl k 0)) ⟶ trivialPoint H R)
    (ht : IsPointing G hG t)
    (t' : G'.obj (groundPoint Ψ (chartLineOne k ≫ chartIncl k 0)) ⟶ trivialPoint H R)
    (ht' : IsPointing G' hG' t') :
    ∃! ψ : G ⟶ G', IsOverId ψ ∧ ψ.app _ ≫ t' = t := by
  obtain ⟨X, θ₀, θ₁, θ, T, h₀, h₁, h, hT, hTX, hz, hi, ho⟩ := exists_rigidifiedFamily e G hG t ht
  obtain ⟨Y, η₀, η₁, η, U, g₀, g₁, g, hU, hUY, kz, ki, ko⟩ :=
    exists_rigidifiedFamily e G' hG' t' ht'
  obtain ⟨α, -, hα⟩ := (RigidifiedFamily.nonempty_and_existsUnique_hom (k := k) (H := H)
    (R := R)).2 X Y
  let W (i : Fin 2) :=
    (Functor.whiskeringLeft _ _ (LocallyTrivialTorsor k H)).obj (chartFunctor e i)
  have hW : ∀ i, (W i).IsEquivalence := fun i ↦
    have := isEquivalence_chartFunctor e i
    inferInstanceAs ((Functor.whiskeringLeft _ _ _).obj (chartFunctor e i)).IsEquivalence
  let extend (i : Fin 2) (φ : chartPoints e i ⋙ G ⟶ chartPoints e i ⋙ G') :
      (InChart (Ψ := Ψ) i).ι ⋙ G ⟶ (InChart (Ψ := Ψ) i).ι ⋙ G' :=
    (W i).preimage (X := (InChart (Ψ := Ψ) i).ι ⋙ G) (Y := (InChart (Ψ := Ψ) i).ι ⋙ G') φ
  have extend_app : ∀ i φ w, (extend i φ).app ((chartFunctor e i).obj w) = φ.app w := fun i φ w ↦
    congr_app ((W i).map_preimage (X := (InChart (Ψ := Ψ) i).ι ⋙ G) (Y := (InChart (Ψ := Ψ) i).ι ⋙ G') φ) w
  have extend_over : ∀ i φ, IsOverId φ → IsOverId (extend i φ) := by
    rintro i φ hφ ⟨z, hz'⟩
    obtain ⟨w, rfl⟩ := exists_chartPoints_obj_eq e hz'
    exact (extend_app i φ w).symm ▸ hφ w
  -- the maps on the charts
  let φ₀ := θ₀.hom ≫ TorsorFamily.toSection.map α.zero ≫ η₀.inv
  let φ₁ := θ₁.hom ≫ TorsorFamily.toSection.map α.infinity ≫ η₁.inv
  have hφ₀ : IsOverId φ₀ := fun z ↦ (h₀ z).comp
    ((TorsorFamily.isOverId_toSection_map α.zero z).comp ((g₀ z).inv (η₀.hom_inv_id_app z)))
  have hφ₁ : IsOverId φ₁ := fun z ↦ (h₁ z).comp
    ((TorsorFamily.isOverId_toSection_map α.infinity z).comp ((g₁ z).inv (η₁.hom_inv_id_app z)))
  have hz₀ : ∀ w, φ₀.app ((overlapIncl k).functor.obj w) =
      θ.hom.app w ≫ (TorsorFamily.toSection.map α.overlap).app w ≫ η.inv.app w := fun w ↦
    (Category.comp_id _).symm.trans ((conj_comm (o := 𝟙 _) (o' := 𝟙 _) (θ₀.app _) (θ.app w)
      (η₀.app _) (η.app w) ((hz w).trans (Category.id_comp _).symm)
      ((kz w).trans (Category.id_comp _).symm)
      ((congr_app (congrArg TorsorFamily.toSection.map α.zero_comm) w :))).trans
        (Category.id_comp _))
  have hz₁ : ∀ w, φ₁.app ((overlapInfty k).functor.obj w) ≫ G'.map ((overlapIso e).inv.app w) =
      G.map ((overlapIso e).inv.app w) ≫ φ₀.app ((overlapIncl k).functor.obj w) := fun w ↦
    (conj_comm (θ₁.app _) (θ.app w) (η₁.app _) (η.app w) (hi w) (ki w)
      ((congr_app (congrArg TorsorFamily.toSection.map α.infinity_comm) w :))).trans
        (congrArg (G.map ((overlapIso e).inv.app w) ≫ ·) (hz₀ w).symm)
  obtain ⟨ψ, ⟨hψ, hψ₀, hψ₁⟩, hψu⟩ := existsUnique_glue_hom
    (fun m ↦ InChart.map (i := 0) m) (fun m ↦ InChart.map (i := 1) m) (exists_cover e) hG hG'
    (extend 0 φ₀) (extend 1 φ₁) (extend_over 0 _ hφ₀) (extend_over 1 _ hφ₁) fun z hz₀' hz₁' ↦ by
      obtain ⟨w, rfl⟩ := exists_overlapPoint_eq e hz₀' hz₁'
      have n := (extend 1 φ₁).naturality (ObjectProperty.homMk
        (X := (chartFunctor e 1).obj ((overlapInfty k).functor.obj w))
        (Y := ⟨_, hz₁'⟩) ((overlapIso e).inv.app w))
      rw [extend_app] at n
      exact (extend_app 0 φ₀ _).trans ((cancel_epi (G.map ((overlapIso e).inv.app w))).1
        ((hz₁ w).symm.trans n.symm))
  have happ₀ : ∀ w, ψ.app ((chartPoints e 0).obj w) = φ₀.app w := fun w ↦
    (congr_app hψ₀ ((chartFunctor e 0).obj w)).trans (extend_app 0 φ₀ w)
  let ε := chartPoints_onePoint e
  refine ⟨ψ, ⟨hψ, ?_⟩, fun ψ' hψ' ↦ ?_⟩
  · refine (cancel_epi (G.map (eqToHom ε))).1 ?_
    refine Eq.trans ?_ ho
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t') (ψ.naturality _)).trans
      ((Category.assoc _ _ _).trans ?_))
    refine (congrArg₂ (· ≫ ·) ((happ₀ _).trans (hz₀ _)) ko.symm).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (θ.hom.app (onePoint k) ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (η.inv_hom_id_app_assoc _ _)).trans
        (LocallyTrivialTorsor.Hom.ext ?_ ?_))))
    · exact ((congrArg (𝟙 _ ≫ ·) hU).trans (Category.id_comp _)).trans hT.symm
    · exact (congrArg (fun f ↦ AlgHom.comp f (α.overlap.app (onePoint k)).toAlgHom) hUY).trans (α.point_comm.trans hTX.symm)
  -- uniqueness
  obtain ⟨hψ', hψt⟩ := hψ'
  obtain ⟨β₀, hβ₀⟩ := TorsorFamily.exists_toSection_map_eq
    (θ₀.inv ≫ Functor.whiskerLeft (chartPoints e 0) ψ' ≫ η₀.hom)
    fun z ↦ ((h₀ z).inv (θ₀.hom_inv_id_app z)).comp ((hψ' _).comp (g₀ z))
  obtain ⟨β₁, hβ₁⟩ := TorsorFamily.exists_toSection_map_eq
    (θ₁.inv ≫ Functor.whiskerLeft (chartPoints e 1) ψ' ≫ η₁.hom)
    fun z ↦ ((h₁ z).inv (θ₁.hom_inv_id_app z)).comp ((hψ' _).comp (g₁ z))
  obtain ⟨β, hβ⟩ := TorsorFamily.exists_toSection_map_eq
    (θ.inv ≫ Functor.whiskerLeft ((overlapIncl k).functor ⋙ chartPoints e 0) ψ' ≫ η.hom)
    fun z ↦ ((h z).inv (θ.hom_inv_id_app z)).comp ((hψ' _).comp (g z))
  have hcomm₀ : X.zeroMap ≫ β = (TorsorFamily.restrict (overlapIncl k)).map β₀ ≫ Y.zeroMap :=
    TorsorFamily.toSection_map_injective (NatTrans.ext (funext fun w ↦
      ((congrArg ((TorsorFamily.toSection.map X.zeroMap).app w ≫ ·) (NatTrans.congr_app hβ w)).trans
        (comm_of_conj (o := 𝟙 _) (o' := 𝟙 _) (θ₀.app _) (θ.app w) (η₀.app _) (η.app w)
          ((hz w).trans (Category.id_comp _).symm) ((kz w).trans (Category.id_comp _).symm)
          ((Category.id_comp _).trans (Category.comp_id _).symm))).trans
        (congrArg (· ≫ (TorsorFamily.toSection.map Y.zeroMap).app w)
          (NatTrans.congr_app hβ₀ ((overlapIncl k).functor.obj w)).symm)))
  have hcomm₁ : X.inftyMap ≫ β = (TorsorFamily.restrict (overlapInfty k)).map β₁ ≫ Y.inftyMap :=
    TorsorFamily.toSection_map_injective (NatTrans.ext (funext fun w ↦
      ((congrArg ((TorsorFamily.toSection.map X.inftyMap).app w ≫ ·) (NatTrans.congr_app hβ w)).trans
        (comm_of_conj (θ₁.app _) (θ.app w) (η₁.app _) (η.app w) (hi w) (ki w)
          (ψ'.naturality ((overlapIso e).inv.app w)))).trans
        (congrArg (· ≫ (TorsorFamily.toSection.map Y.inftyMap).app w)
          (NatTrans.congr_app hβ₁ ((overlapInfty k).functor.obj w)).symm)))
  have hpt : Y.point.toAlgHom.comp (β.app (onePoint k)).toAlgHom = X.point.toAlgHom := by
    rw [← hTX, ← hUY]
    refine congrArg (fun m : X.overlap.toSectionObj.obj (onePoint k) ⟶ trivialPoint H R ↦
      m.map.toAlgHom) (?_ : (TorsorFamily.toSection.map β).app (onePoint k) ≫ U = T)
    rw [hβ]
    refine (cancel_epi (θ.hom.app (onePoint k))).1 ?_
    refine ((congrArg (θ.hom.app _ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ko))))).trans
        (θ.hom_inv_id_app_assoc _ _)).trans ?_
    rw [ho, ← hψt, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ t') (ψ'.naturality _).symm
  have hβα : (⟨β₀, β₁, β, hcomm₀, hcomm₁, hpt⟩ : X ⟶ Y) = α := hα _ trivial
  refine hψu ψ' ⟨hψ', ?_, ?_⟩
  · refine (W 0).map_injective ?_
    refine Eq.trans ?_ ((W 0).map_preimage (X := (InChart (Ψ := Ψ) 0).ι ⋙ G) (Y := (InChart (Ψ := Ψ) 0).ι ⋙ G') φ₀).symm
    show Functor.whiskerLeft (chartPoints e 0) ψ' = φ₀
    exact eq_conj_of_eq θ₀ η₀
      ((congrArg (fun a : X ⟶ Y ↦ TorsorFamily.toSection.map a.zero) hβα).symm.trans hβ₀)
  · refine (W 1).map_injective ?_
    refine Eq.trans ?_ ((W 1).map_preimage (X := (InChart (Ψ := Ψ) 1).ι ⋙ G) (Y := (InChart (Ψ := Ψ) 1).ι ⋙ G') φ₁).symm
    show Functor.whiskerLeft (chartPoints e 1) ψ' = φ₁
    exact eq_conj_of_eq θ₁ η₁
      ((congrArg (fun a : X ⟶ Y ↦ TorsorFamily.toSection.map a.infinity) hβα).symm.trans hβ₁)

section Index

variable (R)

omit [CharZero k] [Algebra ℚ R] in
/-- On the points of finite type the values at the indices are the values. -/
theorem someFunctor_values (p) :
    someFunctor Ψ p ⋙ PointedPoints.values Ψ p R = finiteValues (X := projectiveLine k) R :=
  congrArg (· ⋙ InfinityCat.mappingFibration.arrowsUnderπ alg R ⋙ alg) (someFunctor_pushed Ψ p R)

omit [CharZero k] [Algebra ℚ R] in
/-- **The trivial torsors are a section with trivial value at the rational point.** -/
theorem exists_trivialSection (p) :
    ∃ s : Index Ψ p ⥤ LocallyTrivialTorsor k H,
      s ⋙ LocallyTrivialTorsor.forget k H = PointedPoints.values (X := projectiveLine k) Ψ p R ∧
        s.obj (ratIndex Ψ p) = trivialPoint H R := by
  let D := PointedPoints.values (X := projectiveLine k) Ψ p R
  have key := fun {o o'} (f : o ⟶ o') ↦
    (TorsorFamily.existsUnique_constantMap H (D.map f).hom).choose_spec
  refine ⟨{
    obj := fun o ↦ trivialPoint H (D.obj o)
    map := fun f ↦ ⟨D.map f, (TorsorFamily.existsUnique_constantMap H (D.map f).hom).choose⟩
    map_id := fun o ↦ ?_
    map_comp := fun {a b c} f g ↦ ?_ }, rfl, rfl⟩
  · refine LocallyTrivialTorsor.Hom.ext (D.map_id o) ?_
    exact congrArg AffineTorsor.Hom.toAlgHom ((key (𝟙 o)).2
      ⟨AlgHom.id k _, (AffineTorsor.Hom.id _).isEquivariant, fun x ↦ congrArg (algebraMap (D.obj o) (AffineTorsor.trivial k H (D.obj o)).A)
        (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (D.map_id o)) x).symm⟩
      (AffineTorsor.Hom.ext (AlgHom.id_comp _))).symm
  · refine LocallyTrivialTorsor.Hom.ext (D.map_comp f g) ?_
    exact congrArg AffineTorsor.Hom.toAlgHom ((key (f ≫ g)).2
      ((TorsorFamily.existsUnique_constantMap H (D.map g).hom).choose.comp
        (TorsorFamily.existsUnique_constantMap H (D.map f).hom).choose
        fun x ↦ DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (D.map_comp f g)) x)
      (AffineTorsor.Hom.ext ((AlgHom.comp_assoc _ _ _).trans
        ((congrArg _ (congrArg AffineTorsor.Hom.toAlgHom (key f).1)).trans
          (congrArg AffineTorsor.Hom.toAlgHom (key g).1))))).symm

include e in
/-- **Between two sections there is exactly one map.** -/
theorem existsUnique_sectionHom
    (s s' : Index Ψ (chartLineOne k ≫ chartIncl k 0) ⥤ LocallyTrivialTorsor k H)
    (hs : s ⋙ LocallyTrivialTorsor.forget k H = PointedPoints.values Ψ _ R)
    (hs' : s' ⋙ LocallyTrivialTorsor.forget k H = PointedPoints.values Ψ _ R)
    (h : s.obj (ratIndex Ψ _) = trivialPoint H R) (h' : s'.obj (ratIndex Ψ _) = trivialPoint H R) :
    ∃! f : s ⟶ s',
      (∀ o, (LocallyTrivialTorsor.forget k H).map (f.app o) =
        eqToHom ((Functor.congr_obj hs o).trans (Functor.congr_obj hs' o).symm)) ∧
      f.app (ratIndex Ψ _) = eqToHom (h.trans h'.symm) := by
  let p := chartLineOne k ≫ chartIncl k 0
  let J := someFunctor Ψ p
  have := isEquivalence_someFunctor Ψ p
  let V := (Functor.whiskeringLeft _ _ (LocallyTrivialTorsor k H)).obj J
  let r : J.obj (groundPoint Ψ p) ⟶ ratIndex Ψ p := InducedCategory.homMk (𝟙 (groundPoint Ψ p))
  have hrD : (PointedPoints.values Ψ p R).map r =
      CommAlgCat.ofHom (Algebra.TensorProduct.rid k k R).toAlgHom := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x ↦ ?_)
    change Algebra.TensorProduct.rid k k R
      (Algebra.TensorProduct.map (AlgHom.id k R) (AlgHom.id k k) x) = _
    rw [Algebra.TensorProduct.map_id]
    rfl
  have hrIso : IsIso r :=
    ⟨InducedCategory.homMk (X := ratIndex Ψ p) (Y := J.obj (groundPoint Ψ p))
      (𝟙 (groundPoint Ψ p)), InducedCategory.hom_ext (Category.id_comp _),
      InducedCategory.hom_ext (Category.id_comp _)⟩
  let G := J ⋙ s
  let G' := J ⋙ s'
  have hG : G ⋙ LocallyTrivialTorsor.forget k H = finiteValues R :=
    (congrArg (J ⋙ ·) hs).trans (someFunctor_values R p)
  have hG' : G' ⋙ LocallyTrivialTorsor.forget k H = finiteValues R :=
    (congrArg (J ⋙ ·) hs').trans (someFunctor_values R p)
  have pointing : ∀ (s : Index Ψ p ⥤ LocallyTrivialTorsor k H)
      (hs : s ⋙ LocallyTrivialTorsor.forget k H = PointedPoints.values Ψ p R)
      (h : s.obj (ratIndex Ψ p) = trivialPoint H R),
      IsPointing (J ⋙ s) ((congrArg (J ⋙ ·) hs).trans (someFunctor_values R p))
        (s.map r ≫ eqToHom h) := by
    intro s hs h
    obtain ⟨_, he⟩ := LocallyTrivialTorsor.IsOverId.eqToHom h
    refine (congrArg₂ (· ≫ ·) ((Functor.congr_hom hs r).trans
      (congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _) hrD)) he).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl))).trans
        (Category.comp_id _))))
  obtain ⟨ψ, ⟨hψ, hψt⟩, hψu⟩ := existsUnique_pointedHom e G hG G' hG' _ (pointing s hs h)
    _ (pointing s' hs' h')
  have hbase : ∀ f : s ⟶ s', IsOverId (V.map f) → ∀ o,
      (LocallyTrivialTorsor.forget k H).map (f.app o) =
        eqToHom ((Functor.congr_obj hs o).trans (Functor.congr_obj hs' o).symm) := by
    intro f hf o
    have he : Functor.whiskerRight f (LocallyTrivialTorsor.forget k H) =
        eqToHom (hs.trans hs'.symm) := by
      refine ((Functor.whiskeringLeft _ _ _).obj J).map_injective (NatTrans.ext (funext fun z ↦ ?_))
      refine (hf z).choose_spec.trans ?_
      exact (eqToHom_app (hs.trans hs'.symm) (J.obj z)).symm
    exact (congr_app he o).trans (eqToHom_app _ _)
  have hrat : ∀ f : s ⟶ s', f.app (ratIndex Ψ p) = eqToHom (h.trans h'.symm) ↔
      (V.map f).app (groundPoint Ψ p) ≫ s'.map r ≫ eqToHom h' = s.map r ≫ eqToHom h := by
    intro f
    have := hrIso
    show _ ↔ f.app _ ≫ _ = _
    rw [← Category.assoc, ← f.naturality r, Category.assoc, cancel_epi]
    refine ⟨fun e₁ ↦ by rw [e₁, eqToHom_trans], fun e₁ ↦ ?_⟩
    rw [← cancel_mono (eqToHom h'), e₁, eqToHom_trans]
  refine ⟨V.preimage ψ, ⟨hbase _ ((V.map_preimage ψ).symm ▸ hψ),
    (hrat _).2 ((congrArg (fun a ↦ a.app (groundPoint Ψ p) ≫ _) (V.map_preimage ψ)).trans hψt)⟩,
    fun f hf ↦ V.map_injective ?_⟩
  exact (hψu (V.map f) ⟨fun z ↦
    ⟨(Functor.congr_obj hG z).trans (Functor.congr_obj hG' z).symm, hf.1 (J.obj z)⟩,
    (hrat f).1 hf.2⟩).trans
    (V.map_preimage ψ).symm

end Index

end LanglandsStatement.ProjectiveLine

end
