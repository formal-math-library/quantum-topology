import Canon.Lemmas.InfinityCat.CatInftyCells
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.HoEquivalence

/-!
# Joint equivalences to products of infinity-categories are kept by equivalences

The functors of edges `x ⟶ yᵢ` of the infinity-category of infinity-categories are jointly an
equivalence to the product of the `yᵢ` exactly when `x` is the product of the `yᵢ` in the homotopy
category, with the classes of the edges as projections.  An equivalence of the infinity-category
with itself keeps this.

## Main results

* `InfinityCat.CatInfty.isEquivalence_pi_lift_iff`: products in the homotopy category.
* `InfinityCat.CatInfty.isEquivalence_pi_lift_map`: they are kept by equivalences.
-/

universe u

open CategoryTheory SSet Simplicial Limits
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

/-- An equivalence of categories keeps products. -/
theorem bijective_comp_map_of_isEquivalence {C D : Type*} [Category* C] [Category* D] (Φ : C ⥤ D)
    [Φ.IsEquivalence] {ι : Type*} {X : C} {Y : ι → C} {e : ∀ i, X ⟶ Y i}
    (h : ∀ W, Function.Bijective fun (g : W ⟶ X) i => g ≫ e i) (W : D) :
    Function.Bijective fun (g : W ⟶ Φ.obj X) i => g ≫ Φ.map (e i) := by
  let φ := Φ.objObjPreimageIso W
  refine ⟨fun g g' hg => ?_, fun k => ?_⟩
  · refine (cancel_epi φ.hom).1 ((Φ.map_preimage _).symm.trans ((congrArg Φ.map
      ((h _).1 (a₁ := Φ.preimage (φ.hom ≫ g)) (a₂ := Φ.preimage (φ.hom ≫ g')) (funext fun i =>
        Φ.map_injective ?_))).trans (Φ.map_preimage _)))
    simpa using congrArg (φ.hom ≫ ·) (congrFun hg i)
  · obtain ⟨g, hg⟩ := (h _).2 fun i => Φ.preimage (φ.hom ≫ k i)
    refine ⟨φ.inv ≫ Φ.map g, funext fun i => ?_⟩
    have hi := congrArg Φ.map (congrFun hg i)
    rw [Φ.map_comp, Φ.map_preimage] at hi
    simp [hi]

namespace CatInfty

/-- Edges of `CatInfty` have the same class when their functors are naturally equivalent. -/
theorem homMk_eq_iff {x y : CatInfty.{u} _⦋0⦌} {a b : Edge x y} :
    HomotopyCategory.homMk a.toTruncated = HomotopyCategory.homMk b.toTruncated ↔
      AreNaturallyEquivalent (functor a).hom (functor b).hom := by
  have := Straightening.quasicategory_catInfty.{u}
  have h := (TwoCells.nonempty_compStruct_iff b (Edge.id y) a).symm.trans nonempty_compStruct_iff
  have hid : HomotopyCategory.homMk (Edge.id y).toTruncated = 𝟙 _ := HomotopyCategory.homMk_id _
  rw [hid, Category.comp_id, CatTransfer.functor_edgeId, Category.comp_id] at h
  exact eq_comm.trans h

variable {ι : Type} {x : CatInfty.{u} _⦋0⦌} {y : ι → CatInfty.{u} _⦋0⦌}

/-- **The functors of edges out of one vertex are jointly an equivalence to the product of the
targets exactly when the edges make the vertex a product in the homotopy category.** -/
theorem isEquivalence_pi_lift_iff (e : ∀ i, Edge x (y i)) :
    IsEquivalence (Pi.lift fun i => (functor (e i)).hom) ↔
      ∀ W, Function.Bijective fun
        (g : W ⟶ HomotopyCategory.mk (V := (truncation 2).obj CatInfty.{u}) x) i =>
          g ≫ HomotopyCategory.homMk (e i).toTruncated := by
  have := Straightening.quasicategory_catInfty.{u}
  have hq : ∀ z : CatInfty.{u} _⦋0⦌, Quasicategory (obj z).obj := fun z => (obj z).property
  have hcomp : ∀ {w : CatInfty.{u} _⦋0⦌} (a : Edge w x) (i : ι) (b : Edge w (y i)),
      HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk (e i).toTruncated =
        HomotopyCategory.homMk b.toTruncated ↔
      AreNaturallyEquivalent (functor b).hom ((functor a).hom ≫ (functor (e i)).hom) :=
    fun a i b => (TwoCells.nonempty_compStruct_iff a (e i) b).symm.trans nonempty_compStruct_iff
  set P := Pi.lift fun i => (functor (e i)).hom
  have hP : ∀ i, P ≫ Pi.π _ i = (functor (e i)).hom := fun i => Pi.lift_π _ i
  have hl : ∀ {A : SSet.{u}} (f : A ⟶ (obj x).obj),
      (Pi.lift fun i => f ≫ (functor (e i)).hom) = f ≫ P := fun f =>
    Pi.hom_ext _ _ fun i => by rw [Pi.lift_π, Category.assoc, hP]
  constructor
  · rintro ⟨-, hQ, Q, h₁, h₂⟩ W
    obtain ⟨w, rfl⟩ := HomotopyCategory.mk_surjective W
    refine ⟨fun g g' hg => ?_, fun k => ?_⟩
    · obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq g
      obtain ⟨a', rfl⟩ := TwoCells.exists_homMk_eq g'
      have hi := AreNaturallyEquivalent.pi_lift fun i => by
        obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq
          (HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk (e i).toTruncated)
        exact AreNaturallyEquivalent.trans (((hcomp a i c).1 hc.symm).symm)
          ((hcomp a' i c).1 ((congrFun hg i).symm.trans hc.symm))
      rw [hl, hl] at hi
      have hQ' := hi.comp_right Q
      rw [Category.assoc, Category.assoc] at hQ'
      have ha := h₁.comp_left (functor a).hom
      have ha' := h₁.comp_left (functor a').hom
      rw [Category.comp_id] at ha ha'
      exact homMk_eq_iff.2 ((ha.trans hQ').trans ha'.symm)
    · choose b hb using fun i => TwoCells.exists_homMk_eq (k i)
      obtain ⟨a, ha⟩ := (bijective_functor w x).2
        (ObjectProperty.homMk ((Pi.lift fun i => (functor (b i)).hom) ≫ Q))
      refine ⟨HomotopyCategory.homMk a.toTruncated, funext fun i =>
        ((hcomp a i (b i)).2 (AreNaturallyEquivalent.symm ?_)).trans (hb i)⟩
      have h := (h₂.comp_right (Pi.π _ i)).comp_left (Pi.lift fun i => (functor (b i)).hom)
      rw [Category.id_comp, Pi.lift_π, Category.assoc, hP] at h
      rw [ha]
      exact h
  · intro h
    obtain ⟨w, q, hθ⟩ : ∃ (w : CatInfty.{u} _⦋0⦌) (q : ∀ i, (obj w).obj ⟶ (obj (y i)).obj),
        IsIso (Pi.lift q) := by
      obtain ⟨w, hw⟩ := bijective_obj.2
        (⟨∏ᶜ fun i => (obj (y i)).obj, quasicategory_pi _⟩ : SSet.QCat.{u})
      refine ⟨w, ?_⟩
      rw [hw]
      refine ⟨Pi.π _, ?_⟩
      rw [show Pi.lift (Pi.π fun i => (obj (y i)).obj) = 𝟙 _ from Pi.hom_ext _ _ fun i => by simp]
      infer_instance
    choose b hb using fun i => (bijective_functor w (y i)).2 (ObjectProperty.homMk (q i))
    obtain ⟨g, hg⟩ := (h _).2 fun i => HomotopyCategory.homMk (b i).toTruncated
    obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq g
    have hab : ∀ i, AreNaturallyEquivalent (q i) ((functor a).hom ≫ (functor (e i)).hom) :=
      fun i => by
        have := (hcomp a i (b i)).1 (congrFun hg i)
        rwa [hb] at this
    let G := inv (Pi.lift q) ≫ (functor a).hom
    obtain ⟨d, hd⟩ := (bijective_functor x x).2 (ObjectProperty.homMk (P ≫ G))
    have hG : ∀ i, AreNaturallyEquivalent (Pi.π _ i) (G ≫ (functor (e i)).hom) := fun i => by
      have := (hab i).comp_left (inv (Pi.lift q))
      rwa [← Pi.lift_π q i, IsIso.inv_hom_id_assoc, ← Category.assoc] at this
    refine ⟨hq x, quasicategory_pi _, G, ?_, ?_⟩
    · have hd' : HomotopyCategory.homMk d.toTruncated =
          HomotopyCategory.homMk (Edge.id x).toTruncated := (h _).1 (funext fun i => by
        refine ((hcomp d i (e i)).2 ?_).trans ((hcomp (Edge.id x) i (e i)).2 ?_).symm
        · have := (hG i).comp_left P
          rwa [hP, ← Category.assoc, show P ≫ G = (functor d).hom by rw [hd]; rfl] at this
        · rw [CatTransfer.functor_edgeId, Category.id_comp]
          exact areNaturallyEquivalent_refl _)
      have := homMk_eq_iff.1 hd'
      rw [hd, CatTransfer.functor_edgeId] at this
      exact this.symm
    · have := AreNaturallyEquivalent.pi_lift hG
      rw [hl, show Pi.lift (Pi.π fun i => (obj (y i)).obj) = 𝟙 _ from
        Pi.hom_ext _ _ fun i => by simp] at this
      exact this.symm

/-- **An equivalence of `CatInfty` with itself keeps joint equivalences to products.** -/
theorem isEquivalence_pi_lift_map {T : CatInfty.{u} ⟶ CatInfty.{u}} (hT : IsEquivalence T)
    (e : ∀ i, Edge x (y i)) (h : IsEquivalence (Pi.lift fun i => (functor (e i)).hom)) :
    IsEquivalence (Pi.lift fun i => (functor ((e i).map T)).hom) := by
  have := isEquivalence_hoFunctor_map hT
  exact (isEquivalence_pi_lift_iff _).2 (bijective_comp_map_of_isEquivalence
    (hoFunctor.map T).toFunctor ((isEquivalence_pi_lift_iff e).1 h))

end CatInfty

end InfinityCat
