import Canon.Bridge.Proofs.InfinityCat.GoodBridge.SiftedDelta
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Straightened
import Canon.Bridge.Proofs.InfinityCat.Rectification.SegalReindex
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Good
import Canon.Bridge.Proofs.InfinityCat.Sifted.UliftSifted
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre
import Canon.Lemmas.InfinityCat.Transport.UliftCocone
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.Links2.Proofs.HigherCategory.RectificationNerve
import Canon.Lemmas.Links2.Proofs.Quasicategory.Sifted

/-!
# Good symmetric monoidal infinity-categories

The proofs work with symmetric monoidal quasicategories: strict diagrams of quasicategories over
Segal's category whose Segal maps are categorical equivalences.  Such a diagram is good if its
underlying quasicategory has small sifted colimits and its tensor product preserves them jointly.
The official notion is about coCartesian fibrations over the nerve of pointed finite sets, and asks
that the tensor functors preserve small sifted colimits in each variable.

The relative nerve of a diagram is such a coCartesian fibration, and the straightening of a
coCartesian fibration is such a diagram.  Both constructions keep and reflect being good.

## Main results

* `Published2.Links.GoodMonoidal.isSymmetricMonoidal_total`: the relative nerve of a symmetric
  monoidal quasicategory is a symmetric monoidal infinity-category.
* `Published2.Links.GoodMonoidal.isGood_iff`: one is good exactly when the other is.
* `Published2.Links.GoodMonoidal.isGood_straighten_iff`: a symmetric monoidal infinity-category is
  good exactly when its straightening is.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat

namespace Published2.Links.GoodMonoidal

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

section Comparison

variable (hsm : IsSymmetricMonoidal q) (S : Canon.SymmetricMonoidalQuasicategory.{u + 1})
  (ε : ∀ m, S.diagram.obj (Canon.SegalGamma.mk m) ⟶ (fibre q (NFin.pt m) : SSet.{u + 1}))
  (hε : ∀ m, IsCategoricalEquivalence_o (ε m))
  (hnat : ∀ {m k} (g : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk k)
    (F : (fibre q (NFin.pt m) : SSet.{u + 1}) ⟶ fibre q (NFin.pt k)),
    IsAssociatedFunctor q (nerve.edgeMk (g.toFun : FinPtd.of m ⟶ FinPtd.of k)) F →
      AreNaturallyEquivalent (S.diagram.map g ≫ ε k) (ε m ≫ F))

include hsm hε in
/-- Colimits in the underlying quasicategory give colimits in the fibre. -/
theorem hasColimitsOfShape_fibre {K : SSet.{u + 1}}
    (h : ∀ d : K ⟶ S.underlying, ∃ k z, ι₀ ≫ k = d ∧ IsColimitCylinder k z) :
    HasColimitsOfShape K (fibre q (NFin.pt 1) : SSet.{u + 1}) := by
  intro d
  have := hsm.isCoCartesianFibration.1
  have : Quasicategory (fibre q (NFin.pt 1) : SSet.{u + 1}) := quasicategory_fibre q _
  have := S.isQuasicategory
  obtain ⟨g, -, ⟨H, hH⟩⟩ := hε 1
  obtain ⟨k, z, hk, hc⟩ := h (d ≫ g)
  have hk₁ : ι₁ ≫ k = const z := by
    obtain ⟨H', e, -⟩ := hc.exists_homotopy
    rw [← e]; exact H'.h₁
  have hd : AreEquivalentMaps ((d ≫ g) ≫ ε 1) d := by
    have := (AreEquivalentMaps.of_homotopy H hH).precomp d
    simpa using this
  obtain ⟨k', z', hk', hc'⟩ := exists_isColimitCylinder_congr hd
    (k := k ≫ ε 1) (z := (ε 1).app _ z) (by rw [← Category.assoc, hk])
    ((isColimitCylinder_comp_iff_of_isCategoricalEquivalence (hε 1) hk₁).2 hc)
  exact ⟨k', z', hk', isColimitCocone_iff_isColimitCylinder.2 hc'⟩

include hsm hε hnat in
/-- If the tensor product preserves colimits of a sifted shape, then so do the tensor functors of
the infinity-category in each variable. -/
theorem preservesColimitsOfShape_tensorFunctor {K : SSet.{u + 1}} (hK : SSet.IsSifted_o K)
    (hT : ∀ d : K ⟶ S.diagram.obj (Canon.SegalGamma.mk 2), PreservesColimitOf S.tensor d)
    {n : ℕ} {i : Fin n}
    {W : ∀ _ : {j : Fin n // j ≠ i}, (fibre q (NFin.pt 1) : SSet.{u + 1}) _⦋0⦌}
    {G : (fibre q (NFin.pt 1) : SSet.{u + 1}) ⟶ fibre q (NFin.pt 1)}
    (hG : IsCompatibleWithColimitsOfShape.IsTensorFunctor q (NFin.rho n) (NFin.fold n) i W G) :
    PreservesColimitsOfShape K G := by
  intro k z hk
  have := hsm.isCoCartesianFibration.1
  have : ∀ m, Quasicategory (fibre q (NFin.pt m) : SSet.{u + 1}) := fun m => quasicategory_fibre q _
  have := S.isQuasicategory
  obtain ⟨F, T, L, hF, hT', rfl, hLi, hLj⟩ := hG
  have hk₁ : ι₁ ≫ k = const z := hk.1
  rw [isColimitCocone_iff_isColimitCylinder] at hk ⊢
  obtain ⟨g, -, ⟨H, hH⟩⟩ := hε n
  have hg : AreEquivalentMaps (g ≫ ε n) (𝟙 _) := .of_homotopy H hH
  -- the cylinder in the straightened value
  let k' := k ≫ L ≫ g
  let z' := (L ≫ g).app _ z
  have hk' : ι₁ ≫ k' = const z' := by rw [← Category.assoc, hk₁, const_comp]
  have hc : IsColimitCylinder k' z' := by
    refine (S.isColimitCylinder_iff_proj hk').2 fun j => ?_
    refine (isColimitCylinder_comp_iff_of_isCategoricalEquivalence (hε 1)
      (by rw [← Category.assoc, hk', const_comp])).1 ?_
    have e : AreEquivalentMaps ((L ≫ g) ≫ S.projMap j ≫ ε 1) (L ≫ F j) := by
      have h₁ := (hnat (Canon.SegalGamma.proj n j) (F j) (hF j)).areEquivalentMaps.precomp (L ≫ g)
      have h₂ := (hg.postcomp (F j)).precomp L
      simp only [Category.assoc, Category.id_comp] at h₁ h₂ ⊢
      exact h₁.trans h₂
    have key : IsColimitCylinder (k ≫ L ≫ F j) ((L ≫ F j).app _ z) := by
      by_cases hj : j = i
      · subst hj
        refine (IsColimitCylinder.comp_iff_of_equivalent hk₁ hLi.areEquivalentMaps).2 ?_
        rwa [Category.comp_id]
      · refine (IsColimitCylinder.comp_iff_of_equivalent hk₁ (hLj ⟨j, hj⟩).areEquivalentMaps).2 ?_
        rw [comp_const, app_vertex_const]
        exact hK.isColimitCylinder_const _
    have := (IsColimitCylinder.comp_iff_of_equivalent hk₁ e).2 key
    simpa only [k', z', Category.assoc, NatTrans.comp_app, CategoryTheory.comp_apply] using this
  -- the tensor product preserves it
  let f : Canon.SegalGamma.mk n ⟶ Canon.SegalGamma.mk 1 := ⟨fun _ => some 0⟩
  have hf := S.preservesColimitOf_map_of_tensor hK.1 (fun _ => hK.isColimitCylinder_const) hT f
    (ι₀ ≫ k') k' z' rfl hc
  have hf' := (isColimitCylinder_comp_iff_of_isCategoricalEquivalence (hε 1)
    (by rw [← Category.assoc, hk', const_comp])).2 hf
  have e : AreEquivalentMaps ((L ≫ g) ≫ S.diagram.map f ≫ ε 1) (L ≫ T) := by
    have h₁ := (hnat f T hT').areEquivalentMaps.precomp (L ≫ g)
    have h₂ := (hg.postcomp T).precomp L
    simp only [Category.assoc, Category.id_comp] at h₁ h₂ ⊢
    exact h₁.trans h₂
  refine (IsColimitCylinder.comp_iff_of_equivalent hk₁ e).1 ?_
  simpa only [k', z', Category.assoc, NatTrans.comp_app, CategoryTheory.comp_apply] using hf'

include hsm hε hnat in
/-- Colimits of a sifted shape which the tensor product preserves are colimits with which the
infinity-category is compatible. -/
theorem isCompatibleWithColimitsOfShape {K : SSet.{u + 1}} (hK : SSet.IsSifted_o K)
    (hcol : ∀ d : K ⟶ S.underlying, ∃ k z, ι₀ ≫ k = d ∧ IsColimitCylinder k z)
    (hT : ∀ d : K ⟶ S.diagram.obj (Canon.SegalGamma.mk 2), PreservesColimitOf S.tensor d) :
    IsCompatibleWithColimitsOfShape K (𝟙 _) q := by
  refine ⟨fun Y hY => ?_, fun n Xs Y X e f he hf i W G hG => ?_⟩
  · obtain rfl : Y = NFin.pt 1 := hY
    exact hasColimitsOfShape_fibre hsm S ε hε hcol
  · have he' : ∀ j, (e j).edge = (NFin.rho n j).edge := fun j => (he j).1
    have hf' : f.edge = (NFin.fold n).edge := hf
    obtain rfl : Xs = NFin.pt n := by rw [← f.src_eq, hf', (NFin.fold n).src_eq]
    obtain rfl : Y = NFin.pt 1 := by rw [← f.tgt_eq, hf', (NFin.fold n).tgt_eq]
    obtain rfl : X = fun _ => NFin.pt 1 := funext fun j => by
      rw [← (e j).tgt_eq, he' j, (NFin.rho n j).tgt_eq]
    obtain rfl : e = NFin.rho n := funext fun j => SSet.Edge.ext (he' j)
    obtain rfl : f = NFin.fold n := SSet.Edge.ext hf'
    exact preservesColimitsOfShape_tensorFunctor hsm S ε hε hnat hK hT hG

include hsm hε hnat in
/-- A symmetric monoidal infinity-category is good if a symmetric monoidal quasicategory with
values equivalent to its fibres is. -/
theorem isGood_of_comparison (hS : S.IsGood) : InfinityCat.IsGood q := by
  refine ⟨hsm, fun K hK hsift => ?_⟩
  have := S.isQuasicategory
  obtain ⟨K', -, ⟨e⟩⟩ := exists_iso_ulift_of_small.{u, u + 1, u} K
  have hK' : SSet.IsSifted_o K' := (Quasicategory.isSifted_iff K').2
    ((isSifted_ulift_iff.{u + 1} K').1 (hsift.of_iso e.symm))
  refine isCompatibleWithColimitsOfShape hsm S ε hε hnat ((Quasicategory.isSifted_iff K).2 hsift)
    (fun d => ?_) fun d => ?_
  · obtain ⟨η, hη⟩ := hS.hasColimit K' hK' (e.hom ≫ d)
    obtain ⟨H, hH⟩ := coconeSpace_o.exists_ofHomotopy_eq η
    rw [← hH] at hη
    exact ⟨e.inv ▷ Δ[1] ≫ H.h, η.apex, by rw [ι₀_comp_assoc, H.h₀, e.inv_hom_id_assoc],
      (IsColimitCylinder.precomp_iff_rightAnodyne H.h₁ e.inv (rightAnodyne.of_isIso _)).2
        ((isColimitCylinder_iff H).2 hη)⟩
  · rw [← e.inv_hom_id_assoc d]
    exact PreservesColimitOf.precomp_iso (hS.preservesColimitOf_tensor hK' (e.hom ≫ d)) e.inv

end Comparison

/-- **Straightening keeps and reflects goodness**: the symmetric monoidal quasicategory that
straightens a symmetric monoidal infinity-category is good exactly when the infinity-category is. -/
theorem isGood_straighten_iff (hq : IsSymmetricMonoidal q) :
    (Rectification.symmetricMonoidal hq).IsGood ↔ InfinityCat.IsGood q :=
  ⟨isGood_of_comparison hq _ (fun m => Rectification.evalFibre q (FinPtd.of.{u + 1} m))
    (Rectification.comparison_straighten hq).1 (Rectification.comparison_straighten hq).2,
    fun h => h.isGood_straighten⟩

section Total

variable (S : Canon.SymmetricMonoidalQuasicategory.{u})

/-- The diagram of a symmetric monoidal quasicategory on the nerve of pointed finite sets. -/
abbrev diagram : ULiftHom.{u} FinPtd.{u} ⥤ SSet.{u} :=
  ULiftHom.down ⋙ FinPtd.toSegal ⋙ S.diagram

/-- The nerve of pointed finite sets, with morphisms in the lowest universe. -/
abbrev toNFin : nerve (ULiftHom.{u} FinPtd.{u}) ⟶ NFin.{u} :=
  (HigherCategory.nerveLiftIso FinPtd.{u}).inv

/-- That map is an isomorphism. -/
instance : IsIso toNFin.{u} :=
  inferInstanceAs (IsIso (HigherCategory.nerveLiftIso FinPtd.{u}).inv)

/-- The coCartesian fibration over pointed finite sets with the values of a symmetric monoidal
quasicategory as fibres: the relative nerve of its diagram. -/
noncomputable abbrev total : Export.relativeNerve (diagram S) ⟶ NFin.{u} :=
  Export.relativeNerve.proj (diagram S) ≫ toNFin

/-- Its fibre over `{*, 1, …, m}` is the value at `⟨m⟩`. -/
noncomputable def fibreIso (m : ℕ) :
    S.diagram.obj (Canon.SegalGamma.mk m) ≅ (fibre (total S) (NFin.pt m) : SSet.{u}) :=
  Monadicity.fibreValueIso (diagram S) toNFin (ULiftHom.objUp (FinPtd.of.{u} m))

/-- The map of the diagram at a map of finite pointed sets is an associated functor. -/
theorem isAssociatedFunctor_map {m k : ℕ} (g : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk k) :
    IsAssociatedFunctor (total S) (nerve.edgeMk (g.toFun : FinPtd.of m ⟶ FinPtd.of k))
      ((fibreIso S m).inv ≫ S.diagram.map g ≫ (fibreIso S k).hom) :=
  Monadicity.isAssociatedFunctor_fibreTransport (e := toNFin) (F := diagram S)
    (X := ULiftHom.objUp (FinPtd.of.{u} m)) (Y := ULiftHom.objUp (FinPtd.of.{u} k))
    (ULift.up (g.toFun : FinPtd.of.{u} m ⟶ FinPtd.of k)) (fun _ => S.isQuasicategory _) _
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The relative nerve is a coCartesian fibration. -/
theorem isCoCartesianFibration_total : IsCoCartesianFibration (total S) :=
  Monadicity.isCoCartesianFibration_proj_comp (fun _ => S.isQuasicategory _) toNFin

/-- The coCartesian fibration of a symmetric monoidal quasicategory is a symmetric monoidal
infinity-category. -/
theorem isSymmetricMonoidal_total : IsSymmetricMonoidal (total S) where
  isCoCartesianFibration := isCoCartesianFibration_total S
  segal n := by
    refine ⟨_, fun i => isAssociatedFunctor_map S (Canon.SegalGamma.proj n i), ?_⟩
    have := S.isQuasicategory
    have := (isCoCartesianFibration_total S).1
    have : ∀ m, Quasicategory (fibre (total S) (NFin.pt m) : SSet.{u}) := fun _ =>
      quasicategory_fibre _ _
    have : Quasicategory (∏ᶜ fun _ : Fin n => (fibre (total S) (NFin.pt 1) : SSet.{u})) :=
      quasicategory_pi _
    have e : (Pi.lift fun i => (fibreIso S n).inv ≫ S.diagram.map (Canon.SegalGamma.proj n i) ≫
        (fibreIso S 1).hom) = (fibreIso S n).inv ≫ (Pi.lift fun i =>
          S.diagram.map (Canon.SegalGamma.proj n i)) ≫
            (Pi.mapIso fun _ : Fin n => fibreIso S 1).hom :=
      Pi.hom_ext _ _ fun i => by simp
    have h : IsCategoricalEquivalence_o ((fibreIso S n).inv ≫ (Pi.lift fun i =>
        S.diagram.map (Canon.SegalGamma.proj n i)) ≫
          (Pi.mapIso fun _ : Fin n => fibreIso S 1).hom) :=
      (isCategoricalEquivalence_of_isIso _).comp ((S.segal n).comp_isIso _)
    exact (isEquivalence_iff_isCategoricalEquivalence _).2 (e ▸ h)

/-- Functors associated to a map of finite pointed sets are the map of the diagram. -/
theorem areNaturallyEquivalent_map {m k : ℕ} (g : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk k)
    (F : (fibre (total S) (NFin.pt m) : SSet.{u}) ⟶ fibre (total S) (NFin.pt k))
    (hF : IsAssociatedFunctor (total S) (nerve.edgeMk (g.toFun : FinPtd.of m ⟶ FinPtd.of k)) F) :
    AreNaturallyEquivalent (S.diagram.map g ≫ (fibreIso S k).hom) ((fibreIso S m).hom ≫ F) := by
  have h := ((isAssociatedFunctor_map S g).areNaturallyEquivalent
    (isCoCartesianFibration_total S) rfl hF).comp_left (fibreIso S m).hom
  exact (fibreIso S m).hom_inv_id_assoc (S.diagram.map g ≫ (fibreIso S k).hom) ▸ h

end Total

/-- **The two notions of a good symmetric monoidal infinity-category agree.** A symmetric monoidal
quasicategory is good exactly when the coCartesian fibration over pointed finite sets that it gives
is a good symmetric monoidal infinity-category. -/
theorem isGood_iff (S : Canon.SymmetricMonoidalQuasicategory.{u + 1}) :
    S.IsGood ↔ InfinityCat.IsGood (total S) := by
  have := S.isQuasicategory
  have := (isCoCartesianFibration_total S).1
  have : ∀ m, Quasicategory (fibre (total S) (NFin.pt m) : SSet.{u + 1}) := fun _ =>
    quasicategory_fibre _ _
  have hε : ∀ m, IsCategoricalEquivalence_o (fibreIso S m).hom := fun m =>
    isCategoricalEquivalence_of_isIso _
  exact ⟨isGood_of_comparison (isSymmetricMonoidal_total S) S (fun m => (fibreIso S m).hom) hε
    (areNaturallyEquivalent_map S), fun h => h.isGood_of_comparison S
      (fun m => (fibreIso S m).hom) hε (areNaturallyEquivalent_map S)⟩

end Published2.Links.GoodMonoidal
