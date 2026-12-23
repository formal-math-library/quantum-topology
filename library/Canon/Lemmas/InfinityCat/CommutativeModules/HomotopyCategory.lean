import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.InfinityCat.LeftTensoredHomotopy
import Canon.Lemmas.InfinityCat.TensorPairingExistence.ModuleArrows

/-!
# The homotopy category of a module

For a module `(s, r)` over a symmetric monoidal infinity-category `q` the homotopy category of the
module maps to that of the fibre product `V ×_{N(Fin_*)} N(MarkedFin)`, over finite sets with a
marked point.  It has strongly cocartesian lifts, the map preserves them, and over maps that send
no point to the marked one they are cartesian for the map: an arrow into the start of such an
arrow is an arrow into its end and a compatible arrow of the fibre product (Lurie, *Higher
algebra*, Definition 4.5.1.3).

## Main results

* `InfinityCat.IsCommutativeModule.exists_cocartesian_homotopy`,
  `InfinityCat.IsCommutativeModule.map_cocartesian_homotopy`.
* `InfinityCat.IsCommutativeModule.isStronglyCartesian_homotopy`: the Segal condition.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat.MapEdge (component)

namespace InfinityCat

open HomotopyAction CategoryTheory.SegalAction

/-- The maps of finite sets with a marked point that send no point to the marked one. -/
def MarkedFin.avoidsMarked : MorphismProperty (MarkedFin.{u} Unit) :=
  fun _ _ f => ∀ i, f i ≠ MarkedPos.marked ()

/-- Following a map that avoids the marked point by forgetting all points forgets all points. -/
theorem MarkedFin.avoidsMarked.comp_base {x y : MarkedFin.{u} Unit} {f : x ⟶ y}
    (hf : MarkedFin.avoidsMarked f) {z : MarkedFin.{u} Unit} :
    f ≫ (fun _ => MarkedPos.base : y ⟶ z) = fun _ => MarkedPos.base :=
  funext fun i => by
    rw [MarkedFin.comp_apply]
    rcases hfi : f i with _ | ⟨⟩ | j
    · rfl
    · exact absurd hfi (hf i)
    · rfl

instance : MarkedFin.avoidsMarked.{u}.RespectsIso := by
  refine MorphismProperty.RespectsIso.mk _ (fun {x y z} e f hf i => ?_)
    fun {x y z} e f hf i => ?_
  · rw [MarkedFin.comp_apply]
    rcases he : e.hom i with _ | ⟨⟩ | j
    · exact nofun
    · have h := congrFun e.hom_inv_id i
      rw [MarkedFin.comp_apply, he] at h
      exact absurd h nofun
    · exact hf j
  · rw [MarkedFin.comp_apply]
    rcases hfi : f i with _ | ⟨⟩ | j
    · exact nofun
    · exact absurd hfi (hf i)
    · intro hj
      have h := congrFun e.hom_inv_id j
      rw [MarkedFin.comp_apply, show e.hom j = _ from hj] at h
      exact absurd h nofun

variable {V M : SSet.{u}}

/-- The functor from the homotopy category of the fibre product of the bases to finite sets with
a marked point. -/
noncomputable abbrev pairsIndex (q : V ⟶ NFin.{u}) :
    ((truncation 2).obj (pullback q (NMarked.collapse.{u} (ι := Unit)))).HomotopyCategory ⥤
      MarkedFin.{u} Unit :=
  indexFunctor (show pullback q (NMarked.collapse.{u} (ι := Unit)) ⟶ nerve (MarkedFin.{u} Unit) from
    pullback.snd q NMarked.collapse)

/-- The components of a family over the edge that forgets all points lie over that edge. -/
theorem app_component_forgetEdge {K : SSet.{u}} {s : M ⟶ NMarked.{u} Unit} {n : ℕ}
    {H : K ⊗ Δ[1] ⟶ M}
    (hH : H ≫ s = snd _ _ ≫ SSet.yonedaEquiv.symm (NMarked.forgetEdge Unit n).edge) (k : K _⦋0⦌) :
    s.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)) =
      (ComposableArrows.mk₁
        (fun _ => MarkedPos.base : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 0) :
          (nerve (MarkedFin.{u} Unit)) _⦋1⦌) := by
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hH]
  exact component_snd_yonedaEquiv_symm _ k

variable {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  (h : IsCommutativeModule q s r)

namespace IsCommutativeModule

/-- The functor of homotopy categories of the map to the fibre product of the bases. -/
noncomputable abbrev toPairsHo :
    ((truncation 2).obj M).HomotopyCategory ⥤
      ((truncation 2).obj (pullback q (NMarked.collapse.{u} (ι := Unit)))).HomotopyCategory :=
  toBaseHo (pullback.lift r s h.comp_eq)

include h in
/-- A module is a quasicategory. -/
theorem quasicategory : Quasicategory M := h.isIsofibration.1

/-- The functor to the sets is that of the module. -/
theorem toPairsHo_comp :
    h.toPairsHo ⋙ pairsIndex q = indexFunctor (show M ⟶ nerve (MarkedFin.{u} Unit) from s) := by
  refine (mapHomotopyCategory_comp_indexFunctor (D := MarkedFin.{u} Unit) _ _).trans
    (congrArg (fun g : M ⟶ NMarked.{u} Unit => indexFunctor (D := MarkedFin.{u} Unit) g) ?_)
  exact pullback.lift_snd r s h.comp_eq

/-- The class of a coCartesian edge is strongly cocartesian over its image. -/
theorem isStronglyCocartesian_homMk {a b : M _⦋0⦌} (e : Edge a b)
    (he : IsCoCartesianEdge s e.edge) :
    (h.toPairsHo ⋙ pairsIndex q).IsStronglyCocartesian
      ((h.toPairsHo ⋙ pairsIndex q).map (HomotopyCategory.homMk e.toTruncated))
      (HomotopyCategory.homMk e.toTruncated) := by
  have := h.quasicategory
  rw [toPairsHo_comp]
  refine IsCoCartesianEdge.isStronglyCocartesian_homMk
    (p := (show M ⟶ nerve (MarkedFin.{u} Unit) from s)) (e := e) he _ ?_
  exact ((congrArg ComposableArrows.mk₁ (indexFunctor_map _ e)).trans (mk₁_arrowBelow _ e)).symm

/-- Arrows of the sets lift to strongly cocartesian arrows. -/
theorem exists_cocartesian_homotopy (x : ((truncation 2).obj M).HomotopyCategory)
    {S : MarkedFin.{u} Unit} (f : (h.toPairsHo ⋙ pairsIndex q).obj x ⟶ S) :
    ∃ (y : ((truncation 2).obj M).HomotopyCategory) (φ : x ⟶ y),
      (h.toPairsHo ⋙ pairsIndex q).IsStronglyCocartesian f φ := by
  have := h.quasicategory
  revert f
  rw [toPairsHo_comp]
  exact fun f => IsCoCartesianFibration.exists_isStronglyCocartesian h.isCoCartesianFibration x f

/-- The map to the fibre product of the bases preserves strongly cocartesian arrows. -/
theorem map_cocartesian_homotopy {R S : MarkedFin.{u} Unit} (f : R ⟶ S)
    {x y : ((truncation 2).obj M).HomotopyCategory} (φ : x ⟶ y)
    (hφ : (h.toPairsHo ⋙ pairsIndex q).IsStronglyCocartesian f φ) :
    (pairsIndex q).IsStronglyCocartesian f (h.toPairsHo.map φ) := by
  have := h.quasicategory
  have := h.isIsofibration.2.1
  rw [toPairsHo_comp] at hφ
  refine isStronglyCocartesian_map (p := (show M ⟶ nerve (MarkedFin.{u} Unit) from s))
    h.isCoCartesianFibration (pullback.lift r s h.comp_eq) (pullback.lift_snd _ _ _)
    (fun e he => ?_) f φ hφ
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback q NMarked.collapse) ?_
  rw [← NatTrans.comp_app_apply, pullback.lift_fst]
  exact h.isCoCartesianEdge_map e he

/-- Over `{1, …, n}` the homotopy category is the product of that of the fibre product of the
bases and of the underlying one, by arrows cocartesian over the map that forgets all points. -/
theorem exists_segal_homotopy (n : ℕ) :
    ∃ (J : ((truncation 2).obj (fibre s (NMarked.pt n) : SSet.{u})).HomotopyCategory ⥤
        (h.toPairsHo ⋙ pairsIndex q).Fiber (MarkedFin.of n))
      (G : ((truncation 2).obj (fibre s (NMarked.pt n) : SSet.{u})).HomotopyCategory ⥤
        (h.toPairsHo ⋙ pairsIndex q).Fiber (MarkedFin.of 0))
      (τ : J ⋙ Functor.Fiber.fiberInclusion ⟶ G ⋙ Functor.Fiber.fiberInclusion),
      J.IsEquivalence ∧
      (∀ y, (h.toPairsHo ⋙ pairsIndex q).IsStronglyCocartesian
        (a := Functor.Fiber.fiberInclusion.obj (J.obj y))
        (b := Functor.Fiber.fiberInclusion.obj (G.obj y))
        (fun _ => MarkedPos.base : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 0) (τ.app y)) ∧
      ((J ⋙ fiberMap h.toPairsHo (pairsIndex q) (MarkedFin.of n)).prod' G).IsEquivalence := by
  have := h.quasicategory
  have := h.isIsofibration.2.1
  have hs : InnerFibration (show M ⟶ nerve (MarkedFin.{u} Unit) from s) :=
    h.isCoCartesianFibration.1
  let π := pullback.snd q (NMarked.collapse.{u} (ι := Unit))
  have sq := IsPullback.of_hasPullback q (NMarked.collapse.{u} (ι := Unit))
  have hπ : InnerFibration (show pullback q NMarked.collapse ⟶ nerve (MarkedFin.{u} Unit) from π) :=
    (h.isSymmetricMonoidal.isCoCartesianFibration.of_isPullback sq).1
  let L : M ⟶ pullback q NMarked.collapse := pullback.lift r s h.comp_eq
  have hL : L ≫ π = s := pullback.lift_snd _ _ _
  -- the fibres of the homotopy category
  have key : ∀ (k : ℕ) (P : ((truncation 2).obj M).HomotopyCategory ⥤ MarkedFin.{u} Unit)
      (_ : indexFunctor (show M ⟶ nerve (MarkedFin.{u} Unit) from s) = P),
      ∃ J : ((truncation 2).obj (fibre s (NMarked.pt k) : SSet.{u})).HomotopyCategory ⥤
        P.Fiber (MarkedFin.of k), J.IsEquivalence ∧
          J ⋙ Functor.Fiber.fiberInclusion = toBaseHo (fibre s (NMarked.pt k)).ι := by
    rintro k _ rfl
    exact ⟨fibreToFiber (D := MarkedFin.{u} Unit) s (NMarked.pt k),
      isEquivalence_fibreToFiber (D := MarkedFin.{u} Unit) s _, rfl⟩
  obtain ⟨J, hJ, hJι⟩ := key n _ h.toPairsHo_comp.symm
  obtain ⟨J₀, hJ₀, hJ₀ι⟩ := key 0 _ h.toPairsHo_comp.symm
  obtain ⟨F, ⟨H, ⟨hH, hHc⟩, H₀, H₁⟩, heq⟩ := h.segal n
  let G := toBaseHo F ⋙ J₀
  let τ : J ⋙ Functor.Fiber.fiberInclusion ⟶ G ⋙ Functor.Fiber.fiberInclusion :=
    eqToHom hJι ≫ homotopyNatTrans H H₀ H₁ ≫ eqToHom ((toBaseHo_comp _ _).trans
      ((congrArg (toBaseHo F ⋙ ·) hJ₀ι.symm).trans (Functor.assoc _ _ _).symm))
  refine ⟨J, G, τ, hJ, fun y => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := HomotopyCategory.mk_surjective y
    have hc : (h.toPairsHo ⋙ pairsIndex q).IsStronglyCocartesian
        (fun _ => MarkedPos.base : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 0)
        (HomotopyCategory.homMk (component H H₀ H₁ k).toTruncated) := by
      rw [toPairsHo_comp]
      refine IsCoCartesianEdge.isStronglyCocartesian_homMk
        (p := (show M ⟶ nerve (MarkedFin.{u} Unit) from s)) (e := component H H₀ H₁ k) (hHc k)
        _ (app_component_forgetEdge hH k)
    simp only [τ, NatTrans.comp_app, eqToHom_app]
    have e : ∀ {a a' b b' : ((truncation 2).obj M).HomotopyCategory} (ha : a = a') (hb : b' = b)
        (φ : a' ⟶ b'), (h.toPairsHo ⋙ pairsIndex q).IsStronglyCocartesian
          (fun _ => MarkedPos.base : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 0) φ →
        (h.toPairsHo ⋙ pairsIndex q).IsStronglyCocartesian
          (fun _ => MarkedPos.base : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 0)
          (eqToHom ha ≫ φ ≫ eqToHom hb) := by
      rintro a _ b _ rfl rfl φ hφ
      simpa using hφ
    exact e _ _ _ hc
  · let i := fibreIsoOfIsPullback sq (NMarked.pt.{u} (ι := Unit) n)
    let ρ : (fibre s (NMarked.pt n) : SSet.{u}) ⟶
        (fibre π (NMarked.pt n) : SSet.{u}) ⊗ (fibre s (NMarked.pt 0) : SSet.{u}) :=
      lift (fibreMap (p := s) (q := π) L hL (NMarked.pt n)) F
    have hρ : IsEquivalence ρ := by
      have he : lift (fibreMapOver NMarked.collapse r h.comp_eq (NMarked.pt n)) F ≫
          (i.symm ⊗ᵢ Iso.refl _).hom = ρ := by
        have : fibreMap (p := s) (q := π) L hL (NMarked.pt n) ≫ i.hom =
            fibreMapOver NMarked.collapse r h.comp_eq (NMarked.pt n) := by
          rw [← cancel_mono (fibre q (NMarked.collapse.app _ (NMarked.pt n))).ι]
          simp only [i, fibreMap, fibreMapOver, Category.assoc, Subcomplex.lift_ι,
            fibreIsoOfIsPullback_hom_ι]
          exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))))
        rw [← this]
        simp [ρ]
      rw [← he]
      simpa using heq.iso_comp_iso (Iso.refl _) (i.symm ⊗ᵢ Iso.refl _)
    have : (toBaseHo ρ).IsEquivalence := isEquivalence_hoFunctor_map hρ
    let P := (toBaseHo (fst (fibre π (NMarked.pt n) : SSet.{u})
      (fibre s (NMarked.pt 0) : SSet.{u}))).prod' (toBaseHo (snd _ _))
    have : P.IsEquivalence := isEquivalence_toBaseHo_prod _ _
    let B := fibreToFiber (D := MarkedFin.{u} Unit) π (NMarked.pt n)
    have : B.IsEquivalence := isEquivalence_fibreToFiber (D := MarkedFin.{u} Unit) π _
    have := hJ₀
    have hBJ : (B.prod J₀).IsEquivalence :=
      (B.asEquivalence.prod J₀.asEquivalence).isEquivalence_functor
    have eJ : J ⋙ fiberMap h.toPairsHo (pairsIndex q) (MarkedFin.of n) =
        toBaseHo (fibreMap (p := s) (q := π) L hL (NMarked.pt n)) ⋙ B := by
      have hι : (J ⋙ fiberMap h.toPairsHo (pairsIndex q) (MarkedFin.of n)) ⋙
          Functor.Fiber.fiberInclusion =
            (toBaseHo (fibreMap (p := s) (q := π) L hL (NMarked.pt n)) ⋙ B) ⋙
              Functor.Fiber.fiberInclusion := by
        change (J ⋙ Functor.Fiber.fiberInclusion) ⋙ h.toPairsHo =
          toBaseHo (fibreMap (p := s) (q := π) L hL (NMarked.pt n)) ⋙
            toBaseHo (fibre π (NMarked.pt n)).ι
        rw [hJι, ← toBaseHo_comp, ← toBaseHo_comp, fibreMap, Subcomplex.lift_ι]
      refine CategoryTheory.Functor.ext (fun x => Subtype.ext (Functor.congr_obj hι x))
        fun x y f => Functor.Fiber.hom_ext ?_
      refine (Functor.congr_hom hι f).trans ?_
      erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      rfl
    have e : (J ⋙ fiberMap h.toPairsHo (pairsIndex q) (MarkedFin.of n)).prod' G =
        toBaseHo ρ ⋙ P ⋙ B.prod J₀ := by
      have e₁ : toBaseHo (fibreMap (p := s) (q := π) L hL (NMarked.pt n)) =
          toBaseHo ρ ⋙ toBaseHo (fst _ _) := by
        rw [← toBaseHo_comp, lift_fst]
      have e₂ : toBaseHo F = toBaseHo ρ ⋙ toBaseHo (snd _ _) := by
        rw [← toBaseHo_comp, lift_snd]
      rw [eJ]
      change (toBaseHo (fibreMap (p := s) (q := π) L hL (NMarked.pt n)) ⋙ B).prod'
        (toBaseHo F ⋙ J₀) = _
      rw [e₁, e₂]
      rfl
    rw [e]
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ (toBaseHo ρ) (P ⋙ B.prod J₀) inferInstance
      (@Functor.isEquivalence_trans _ _ _ _ _ _ P (B.prod J₀) inferInstance hBJ)

/-- An arrow that is cocartesian over a map that forgets all points is cartesian over the fibre
product of the bases. -/
theorem isStronglyCartesian_forget {n : ℕ} {Y m : ((truncation 2).obj M).HomotopyCategory}
    (η : Y ⟶ m) (hη : (h.toPairsHo ⋙ pairsIndex q).IsStronglyCocartesian
      (fun _ => MarkedPos.base : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 0) η) :
    h.toPairsHo.IsStronglyCartesian (h.toPairsHo.map η) η := by
  obtain ⟨J, G, τ, hJ, hτ, hG⟩ := h.exists_segal_homotopy n
  refine { universal_property' := fun {a'} g φ' _ => ?_ }
  let t : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 0 := fun _ => MarkedPos.base
  have hd := IsHomLift.domain_eq (h.toPairsHo ⋙ pairsIndex q) t η
  let f : (h.toPairsHo ⋙ pairsIndex q).obj a' ⟶ MarkedFin.of n :=
    (pairsIndex q).map g ≫ eqToHom hd
  have hA : (pairsIndex q).IsHomLift f g :=
    inferInstanceAs ((pairsIndex q).IsHomLift ((pairsIndex q).map g ≫ eqToHom hd) g)
  have hφ : h.toPairsHo.map φ' = g ≫ h.toPairsHo.map η :=
    (IsHomLift.eq_of_isHomLift h.toPairsHo (g ≫ h.toPairsHo.map η) φ').symm
  have hm : (h.toPairsHo ⋙ pairsIndex q).IsHomLift (f ≫ t) φ' := by
    have : (pairsIndex q).IsHomLift (f ≫ t) (h.toPairsHo.map φ') := by
      rw [hφ]
      have : (pairsIndex q).IsHomLift t (h.toPairsHo.map η) := isHomLift_map t η
      infer_instance
    exact isHomLift_of_map _ φ'
  obtain ⟨χ, ⟨hχ, hχ'⟩, hu⟩ := existsUnique_lift_of_equivalence t J G τ hτ
    (fun x _ f => h.exists_cocartesian_homotopy x f)
    (fun f _ _ φ hφ => h.map_cocartesian_homotopy f φ hφ) η hη f g φ' hA hm
  refine ⟨χ, ⟨?_, hχ'⟩, fun χ' ⟨hl, hχ''⟩ => hu χ' ⟨?_, hχ''⟩⟩
  · rw [← hχ]
    exact IsHomLift.map _ _
  · exact (IsHomLift.eq_of_isHomLift h.toPairsHo g χ').symm

/-- **Segal's condition**: strongly cocartesian arrows over maps that send no point to the marked
one are cartesian over the fibre product of the bases. -/
theorem isStronglyCartesian_homotopy {x y : ((truncation 2).obj M).HomotopyCategory} (φ : x ⟶ y)
    (hφ : MarkedFin.avoidsMarked ((h.toPairsHo ⋙ pairsIndex q).map φ))
    (hc : (h.toPairsHo ⋙ pairsIndex q).IsStronglyCocartesian
      ((h.toPairsHo ⋙ pairsIndex q).map φ) φ) :
    h.toPairsHo.IsStronglyCartesian (h.toPairsHo.map φ) φ := by
  let P := h.toPairsHo ⋙ pairsIndex q
  obtain ⟨z, η, hη⟩ := h.exists_cocartesian_homotopy y
    (fun _ => MarkedPos.base : P.obj y ⟶ MarkedFin.of 0)
  have h₁ := h.isStronglyCartesian_forget (n := (P.obj y).card) η hη
  have h₂ : h.toPairsHo.IsStronglyCartesian (h.toPairsHo.map (φ ≫ η)) (φ ≫ η) := by
    refine h.isStronglyCartesian_forget (n := (P.obj x).card) (φ ≫ η) ?_
    have := hφ.comp_base (z := MarkedFin.of 0)
    rw [← this]
    have := hc
    exact @Functor.IsStronglyCocartesian.comp _ _ _ _ P _ _ _ _ _ _ (P.map φ)
      (fun _ => MarkedPos.base) φ η hc hη
  rw [h.toPairsHo.map_comp] at h₂
  exact Functor.IsStronglyCartesian.of_comp (p := h.toPairsHo) (f := h.toPairsHo.map φ)
    (g := h.toPairsHo.map η) (φ := φ) (ψ := η)

end IsCommutativeModule

end InfinityCat
