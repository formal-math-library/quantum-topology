import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Products
import Canon.Lemmas.InfinityCat.ProductHoEquivalence
import Canon.Lemmas.InfinityCat.Proofs.MapsToPowers
import Canon.Lemmas.InfinityCat.SectionEdges

/-!
# The components of maps to a power

The `r`-th power of a symmetric monoidal infinity-category is the `r`-fold product of the first one,
so the maps to it are tuples of maps.  In particular two maps to the `r`-th power are equivalent
over the base as soon as their `r` components are.

## Main definitions

* `InfinityCat.deltaPowerRestrict`: the map that a map between sets of copies gives, on the
  infinity-categories of maps of two variables that give maps to a power.

## Main results

* `InfinityCat.exists_edge_of_isEquivalence_piLift`, `InfinityCat.exists_of_isEquivalence_piLift`:
  objects of a product of infinity-categories are tuples of objects.
* `InfinityCat.isEquivalence_app_of_piLift`: a natural map between products is an equivalence if its
  components are.
* `InfinityCat.isEquivalence_lift_deltaPowerRestrict`: maps to the `r`-th power are tuples.
* `InfinityCat.areNaturallyEquivalentOver_of_components`: they are determined by their components.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open HigherCat (SegalGamma)
open HigherCat.SegalGamma (segalMorphism)
open HigherCat.Bridge (overHom overHomMap)

noncomputable section

namespace InfinityCat

section Product

variable {I : Type} {Y : SSet.{u}} {Z : I → SSet.{u}} [∀ i, Quasicategory (Z i)] {F : ∀ i, Y ⟶ Z i}

/-- If an infinity-category is a product, then objects with equivalent components are
equivalent. -/
theorem exists_edge_of_isEquivalence_piLift [Quasicategory Y] (h : IsEquivalence (Pi.lift F))
    {x y : Y _⦋0⦌} (e : ∀ i, ∃ e : Edge ((F i).app _ x) ((F i).app _ y), IsInvertibleEdge e) :
    ∃ e : Edge x y, IsInvertibleEdge e := by
  have := isEquivalence_pi'_of_isEquivalence_pi_lift h
  choose e he using e
  exact exists_isInvertibleEdge_of_iso ((Functor.pi' fun i =>
    mapHomotopyCategory ((truncation 2).map (F i))).preimageIso (X := HomotopyCategory.mk x)
      (Y := HomotopyCategory.mk y) (Pi.isoMk fun i =>
        @asIso _ _ _ _ (HomotopyCategory.homMk (e i).toTruncated)
          ((isInvertibleEdge_iff_isIso_homMk (e i)).1 ((isInvertibleEdge_iff_edge _).1 (he i)))))

/-- If an infinity-category is a product, then it has objects with given components. -/
theorem exists_of_isEquivalence_piLift (h : IsEquivalence (Pi.lift F)) (z : ∀ i, Z i _⦋0⦌) :
    ∃ y : Y _⦋0⦌, ∀ i, ∃ e : Edge ((F i).app _ y) (z i), IsInvertibleEdge e := by
  have := isEquivalence_pi'_of_isEquivalence_pi_lift h
  let G := Functor.pi' fun i => mapHomotopyCategory ((truncation 2).map (F i))
  let W : ∀ i, HomotopyCategory ((truncation 2).obj (Z i)) := fun i => HomotopyCategory.mk (z i)
  obtain ⟨y, hy⟩ := HomotopyCategory.mk_surjective (G.objPreimage W)
  exact ⟨y, fun i => exists_isInvertibleEdge_of_iso
    ((Pi.eval _ i).mapIso (eqToIso (congrArg G.obj hy) ≪≫ G.objObjPreimageIso W))⟩

section NatTrans

variable {D : Type*} [Category* D] {E E' : D ⥤ SSet.{u}} (η : E ⟶ E') [Finite I] {d : D}
  {d' : I → D} {f : ∀ i, d ⟶ d' i}

/-- A natural map that consists of equivalences preserves and reflects products. -/
theorem isEquivalence_piLift_map_iff (hd : IsEquivalence (η.app d))
    (hd' : ∀ i, IsEquivalence (η.app (d' i))) :
    IsEquivalence (Pi.lift fun i => E.map (f i)) ↔
      IsEquivalence (Pi.lift fun i => E'.map (f i)) := by
  have := hd.1
  have := hd.2.1
  have := fun i => (hd' i).1
  have := fun i => (hd' i).2.1
  have := quasicategory_pi fun i => E.obj (d' i)
  have := quasicategory_pi fun i => E'.obj (d' i)
  rw [isEquivalence_iff_isCategoricalEquivalence, isEquivalence_iff_isCategoricalEquivalence]
  exact isCategoricalEquivalence_piLift_iff ((isEquivalence_iff_isCategoricalEquivalence _).1 hd)
    (fun i => (isEquivalence_iff_isCategoricalEquivalence _).1 (hd' i)) _ _
      fun i => η.naturality (f i)

/-- A natural map between products is an equivalence if its components are. -/
theorem isEquivalence_app_of_piLift (hE : IsEquivalence (Pi.lift fun i => E.map (f i)))
    (hE' : IsEquivalence (Pi.lift fun i => E'.map (f i)))
    (hd' : ∀ i, IsEquivalence (η.app (d' i))) : IsEquivalence (η.app d) := by
  have := hE.1
  have := hE'.1
  have := hE.2.1
  have := hE'.2.1
  have hp := IsCategoricalEquivalence_o.piMap (fun i => (hd' i).1) (fun i => (hd' i).2.1)
    (fun i => η.app (d' i)) fun i =>
      have := (hd' i).1
      have := (hd' i).2.1
      (isEquivalence_iff_isCategoricalEquivalence _).1 (hd' i)
  rw [isEquivalence_iff_isCategoricalEquivalence] at hE hE' ⊢
  have e : (Pi.lift fun i => E.map (f i)) ≫ Limits.Pi.map (fun i => η.app (d' i)) =
      η.app d ≫ Pi.lift fun i => E'.map (f i) :=
    Pi.hom_ext _ _ fun i => by simp
  exact .of_comp hE' (e ▸ hE.comp hp)

end NatTrans

end Product

/-- Maps over the base that are joined by an equivalence in an infinity-category of such maps are
equivalent over the base. -/
theorem areNaturallyEquivalentOver_of_edge {O V S : SSet.{u}} {p : O ⟶ S} {q : V ⟶ S}
    [InnerFibration q] {A : Set (O ⟶ V)} {x y : (mapsOver p q A : SSet.{u}) _⦋0⦌} {e : Edge x y}
    (he : IsInvertibleEdge e) : AreNaturallyEquivalentOver q ((homVertexEquiv O V).symm x.1)
      ((homVertexEquiv O V).symm y.1) := by
  refine areNaturallyEquivalentOver_of_transformation (edgeFamily e) (ι₀_edgeFamily e)
    (ι₁_edgeFamily e) ?_ fun v => ?_
  · rw [edgeFamily_comp, comp_eq_of_mem_mapsOver]
  · refine isInvertibleEdge_of_edge_eq (Eq.symm ?_) (he.map ((mapsOver p q A).ι ≫ SSet.evalAt V v))
    change SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ edgeFamily e) = _
    refine SSet.yonedaEquiv.symm.injective ?_
    rw [Equiv.symm_apply_apply, Edge.map_edge, ← yonedaEquiv_symm_comp, edgeFamily,
      MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp, SSet.evalAt]
    simp [← Category.assoc]

variable {n : ℕ} {O V : SSet.{u}} {q : V ⟶ NFin.{u}} {k k' : SegalGamma} {t : O ⟶ NDelta.{u} n}

/-- Maps of two variables that give maps to a power are preserved by maps between sets of
copies. -/
theorem whiskerRight_comp_mem_deltaPowerMaps (f : k ⟶ k') {a : gammaUnder.{u}.obj (op k) ⊗ O ⟶ V}
    (ha : a ∈ deltaPowerMaps q k t) :
    gammaUnder.{u}.map f.op ▷ O ≫ a ≫ 𝟙 V ∈ deltaPowerMaps q k' t := by
  refine ⟨?_, fun e o => ha.2 _ o⟩
  rw [Category.comp_id, Category.assoc, ha.1]
  rfl

variable (q t) in
/-- The map that a map between sets of copies gives, on the infinity-categories of maps of two
variables that give maps to a power. -/
def deltaPowerRestrict (f : k ⟶ k') :
    (mapsOver (deltaPowerBase k t) q (deltaPowerMaps q k t) : SSet.{u}) ⟶
      (mapsOver (deltaPowerBase k' t) q (deltaPowerMaps q k' t) : SSet.{u}) :=
  mapsOverMap (gammaUnder.{u}.map f.op ▷ O) (𝟙 V) rfl (Category.id_comp q)
    fun _ => whiskerRight_comp_mem_deltaPowerMaps f

/-- The maps of two variables that belong to maps to a power are natural for maps between sets of
copies. -/
theorem overHomMap_deltaPowerHom (f : k ⟶ k') :
    overHomMap t (deltaPowerMap q n f) (deltaPowerMap_proj q n f) ≫ deltaPowerHom q k' t =
      deltaPowerHom q k t ≫ deltaPowerRestrict q t f := by
  let I := overHom t (deltaPower.proj q n k)
  have e : (MonoidalClosed.uncurry I.ι ≫ deltaPowerMap q n f) ≫ (deltaPower q n k').ι ≫ fst _ _ =
      (MonoidalClosed.uncurry I.ι ≫ (deltaPower q n k).ι ≫ fst _ _) ≫
        (MonoidalClosed.pre (gammaUnder.{u}.map f.op)).app V := by
    rw [Category.assoc, deltaPowerMap_ι_assoc, whiskerRight_fst, Category.assoc, Category.assoc]
  refine (cancel_mono (Subcomplex.ι _)).1 (MonoidalClosed.uncurry_injective ?_)
  have h₁ := uncurry_deltaPowerValues q k' (I.ι ≫ (ihom O).map (deltaPowerMap q n f))
  rw [MonoidalClosed.uncurry_natural_right, e, MonoidalClosed.uncurry_pre_app] at h₁
  have h₂ : (deltaPowerHom q k t ≫ deltaPowerRestrict q t f) ≫ Subcomplex.ι _ =
      (I.ι ≫ deltaPowerValues n O q k) ≫
        (MonoidalClosed.pre (gammaUnder.{u}.map f.op ▷ O)).app V := rfl
  rw [h₂, MonoidalClosed.uncurry_pre_app, uncurry_deltaPowerValues]
  exact h₁.trans (associator_naturality_left_assoc _ _ _ _).symm

/-- **Maps to the `r`-th power are tuples of maps**, read as maps of two variables. -/
theorem isEquivalence_lift_deltaPowerRestrict (hq : IsSymmetricMonoidal q) (t : O ⟶ NDelta.{u} n)
    (r : ℕ) :
    IsEquivalence (Pi.lift fun β : Fin r => deltaPowerRestrict q t (segalMorphism r β)) := by
  have := hq.isCoCartesianFibration.1
  have : ∀ k, Quasicategory (mapsOver (deltaPowerBase k t) q (deltaPowerMaps q k t) : SSet.{u}) :=
    fun k => quasicategory_inf_fullSubcomplex _ _
  have := fun k => HigherCat.Bridge.innerFibration_deltaPower_proj hq (n := n) k
  have : Quasicategory (∏ᶜ fun _ : Fin r =>
      (mapsOver (deltaPowerBase (1 : ℕ) t) q (deltaPowerMaps q (1 : ℕ) t) : SSet.{u})) :=
    quasicategory_pi _
  have e : ∀ k, IsCategoricalEquivalence_o (deltaPowerHom q k t) := fun k =>
    have := isIso_deltaPowerHom q k t
    (isEquivalence_iff_isCategoricalEquivalence _).1 (isEquivalence_of_isIso _)
  exact (isEquivalence_iff_isCategoricalEquivalence _).2 ((isCategoricalEquivalence_piLift_iff
    (e (r : ℕ)) (fun _ => e (1 : ℕ)) _ _ fun β => overHomMap_deltaPowerHom _).1
      (HigherCat.Bridge.isCategoricalEquivalence_lift_overHomMap_deltaPower t hq r))

/-- **Maps to the `r`-th power are equivalent over the base if their components are.** -/
theorem areNaturallyEquivalentOver_of_components (hq : IsSymmetricMonoidal q) {r : ℕ}
    {a a' : gammaUnder.{u}.obj (op (r : SegalGamma)) ⊗ O ⟶ V}
    (ha : a ∈ deltaPowerMaps q (r : SegalGamma) t) (ha' : a' ∈ deltaPowerMaps q (r : SegalGamma) t)
    (h : ∀ β : Fin r, AreNaturallyEquivalentOver q
      (gammaUnder.{u}.map (segalMorphism r β).op ▷ O ≫ a)
      (gammaUnder.{u}.map (segalMorphism r β).op ▷ O ≫ a')) :
    AreNaturallyEquivalentOver q a a' := by
  have := hq.isCoCartesianFibration.1
  have : ∀ k, Quasicategory (mapsOver (deltaPowerBase k t) q (deltaPowerMaps q k t) : SSet.{u}) :=
    fun k => quasicategory_inf_fullSubcomplex _ _
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory V := quasicategory_of_innerFibration q
  obtain ⟨e, he⟩ := exists_edge_of_isEquivalence_piLift
    (isEquivalence_lift_deltaPowerRestrict hq t r) (x := ⟨_, homVertexEquiv_mem_mapsOver ha ha.1⟩)
    (y := ⟨_, homVertexEquiv_mem_mapsOver ha' ha'.1⟩) fun β => exists_edge_mapsOver (h β)
  exact areNaturallyEquivalentOver_of_edge he

end InfinityCat
