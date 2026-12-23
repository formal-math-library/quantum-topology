import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.EquivalenceLifting
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.Proofs.CommutativeModuleColimits
import Canon.Lemmas.InfinityCat.RelativeColimitOverBase
import Canon.Lemmas.InfinityCat.RelativeColimitTransport
import Canon.Lemmas.InfinityCat.RelativeSectionColimit

/-!
# Relative colimits in a module over a symmetric monoidal infinity-category

A cone in a module over its algebra is transported if it lies in one fibre and every transport to
the underlying infinity-category makes it a colimit cocone.  Transports keep such cones, they are
colimits relative to the algebra, every diagram over a point of the algebra has one when the
action preserves colimits of its shape, and then every relative colimit is one (Lurie, *Higher
algebra*, Corollary 4.2.3.5).

## Main definitions and results

* `InfinityCat.exists_cocone_over`: colimits in the fibres of a projection.
* `InfinityCat.IsCommutativeModule.IsTransportedCone`.
* `InfinityCat.IsCommutativeModule.IsTransportedCone.isInitialOver`
* `InfinityCat.IsCommutativeModule.exists_isTransportedCone`
* `InfinityCat.IsCommutativeModule.isTransportedCone_of_isInitialOver`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {V M L : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- A diagram over a point of the base of an isofibration which, with a second map, is equivalent
to a projection has a cocone over that point which the second map makes a colimit cocone. -/
theorem exists_cocone_over {Z B U : SSet.{u}} [Quasicategory U] {φ : Z ⟶ B} (hφ : IsIsofibration φ)
    {F : Z ⟶ U} (he : IsCategoricalEquivalence_o (lift φ F)) (hU : HasColimitsOfShape L U)
    (d : L ⟶ Z) {b : B _⦋0⦌} (hd : d ≫ φ = SSet.const b) :
    ∃ (c : L ⊗ Δ[1] ⟶ Z) (x : Z _⦋0⦌), ι₀ ≫ c = d ∧ ι₁ ≫ c = SSet.const x ∧
      c ≫ φ = SSet.const b ∧ φ.app _ x = b ∧ IsColimitCocone (c ≫ F) (F.app _ x) := by
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point
  have := hφ.1
  have := hφ.2.1
  have := hφ.2.2.1
  have : Quasicategory (fibre φ b : SSet.{u}) := inferInstance
  have sq : IsPullback (stdSimplex.isTerminalObj₀.from (fibre φ b : SSet.{u})) (fibre φ b).ι
      (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) φ :=
    (⟨⟨by rw [fibre_ι_comp, comp_const]⟩, ⟨PullbackCone.IsLimit.mk _
      (fun c => Subcomplex.lift c.fst (range_le_fibre φ b _ (by rw [c.condition, comp_const])))
      (fun c => Subcomplex.lift_ι _ _) (fun c => stdSimplex.isTerminalObj₀.hom_ext _ _)
      (fun c m h₁ _ => by rw [← cancel_mono (fibre φ b).ι, Subcomplex.lift_ι]; exact h₁)⟩⟩ :
      IsPullback (fibre φ b).ι (stdSimplex.isTerminalObj₀.from (fibre φ b : SSet.{u})) φ
        (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).flip
  have : IsIso (snd (Δ[0] : SSet.{u}) U) :=
    ⟨lift (stdSimplex.isTerminalObj₀.from U) (𝟙 U),
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp),
      by simp⟩
  let Ψ : (fibre φ b : SSet.{u}) ⟶ U := (fibre φ b).ι ≫ F
  have hΨ : IsCategoricalEquivalence_o Ψ := by
    have h := (hφ.isCategoricalEquivalence_lift_of_isPullback he sq).comp
      (isCategoricalEquivalence_of_isIso (snd (Δ[0] : SSet.{u}) U))
    rwa [lift_snd] at h
  let D : L ⟶ (fibre φ b : SSet.{u}) := Subcomplex.lift d (range_le_fibre φ b _ hd)
  obtain ⟨k, y, hk₀, hk⟩ := hU (D ≫ Ψ)
  obtain ⟨c, x, hc₀, hc₁, H, ε, hH, hε, hHε⟩ := exists_cylinder_of_homotopy hΨ.hasHomotopyLifts D
    hk.1 (Homotopy.ofCylinder (Homotopy.constant (D ≫ Ψ)).h (Homotopy.constant _).h₀
      ((Homotopy.constant _).h₁.trans hk₀.symm))
    fun v => isEquivalenceEdge_of_edge_eq (e := (Homotopy.constant (D ≫ Ψ)).track v) rfl
      (Homotopy.isInvertible_constant (D ≫ Ψ) v)
  refine ⟨c ≫ (fibre φ b).ι, (fibre φ b).ι.app _ x, ?_, ?_, ?_,
    (vertex_mem_fibre_iff φ b x.1).1 x.2, ?_⟩
  · rw [← Category.assoc, hc₀, Subcomplex.lift_ι]
  · rw [← Category.assoc, hc₁, SSet.const_comp]
  · rw [Category.assoc, fibre_ι_comp, comp_const]
  · rw [Category.assoc]
    exact isColimitCocone_iff_isColimitCylinder.2 ((IsColimitCylinder.iff_of_homotopy H hH ε hε
      hHε).2 (isColimitCocone_iff_isColimitCylinder.1 hk))

/-- Over a composite equal to the given map, an isofibration is one on fibres. -/
theorem isIsofibration_fibreMap_of_comp_eq {A S : SSet.{u}} {p : A ⟶ S} [InnerFibration p]
    {φ : M ⟶ A} (hφ : IsIsofibration φ) {σ : M ⟶ S} (hσ : φ ≫ p = σ) (v : S _⦋0⦌) :
    IsIsofibration (fibreMap φ hσ v) := by
  subst hσ
  exact isIsofibration_fibreMap p φ hφ v

namespace IsCommutativeModule

variable (h : IsCommutativeModule q s r)

/-- A cone that lies in one fibre and which every transport to the underlying infinity-category
makes a colimit cocone. -/
def IsTransportedCone (c : L ⊗ Δ[1] ⟶ M) (x : M _⦋0⦌) : Prop :=
  ∃ (v : (NMarked.{u} Unit) _⦋0⦌) (c' : L ⊗ Δ[1] ⟶ (fibre s v : SSet.{u}))
    (x' : (fibre s v : SSet.{u}) _⦋0⦌),
    c' ≫ (fibre s v).ι = c ∧ x'.1 = x ∧ h.IsTransportedColimit c' x'

include h

/-- The module is coCartesian over the sets with a marked point, through the algebra. -/
theorem isCoCartesianFibration_toAlgebraOver :
    IsCoCartesianFibration (h.toAlgebraOver ≫ pullback.snd _ _) :=
  h.toAlgebraOver_snd.symm ▸ h.isCoCartesianFibration

variable {h}

/-- A cocone joined to a transported one by an invertible homotopy which is an edge at the apex is
one. -/
theorem IsTransportedColimit.of_homotopy {v : (NMarked.{u} Unit) _⦋0⦌}
    {c c' : L ⊗ Δ[1] ⟶ (fibre s v : SSet.{u})} {x x' : (fibre s v : SSet.{u}) _⦋0⦌}
    (hc : h.IsTransportedColimit c x) (hc' : ι₁ ≫ c' = SSet.const x') (H : Homotopy c' c)
    (hH : H.IsInvertible) (e : Edge x' x) (he : IsEquivalenceEdge_o e)
    (hHe : ι₁ ▷ Δ[1] ≫ H.h = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) :
    h.IsTransportedColimit c' x' where
  ι₁_comp := hc'
  legs := by
    have := h.quasicategory_fibre_algebra v
    have hE := ((AreEquivalentMaps.of_homotopy H hH).postcomp (h.algebraPart v)).symm
    have := HasInvertibleLegs.comp_of_areEquivalentMaps (a := 𝟙 (L ⊗ Δ[1] : SSet.{u}))
      (by rw [Category.id_comp]; exact hc.legs) hE
    rwa [Category.id_comp] at this
  colimit f G hG := by
    have := h.quasicategory_fibre_module (NMarked.pt 0)
    let H' : Homotopy (c' ≫ G) (c ≫ G) := Homotopy.ofCylinder (H.h ≫ G)
      (by rw [← Category.assoc, H.h₀]) (by rw [← Category.assoc, H.h₁])
    refine isColimitCocone_iff_isColimitCylinder.2 ((IsColimitCylinder.iff_of_homotopy H'
      (fun w => isEquivalenceEdge_of_edge_eq (e := (H.track w).map G) rfl
        ((hH w).map fun I => I.map _))
      (e.map G) (he.map fun I => I.map _) ?_).2
      (isColimitCocone_iff_isColimitCylinder.1 (hc.colimit f G hG)))
    change ι₁ ▷ Δ[1] ≫ H.h ≫ G = _
    rw [← Category.assoc, hHe, Category.assoc, yonedaEquiv_symm_comp]
    rfl

/-- **Transports keep transported cones.** -/
theorem IsTransportedCone.of_isCoCartesianPath {σ : M ⟶ NMarked.{u} Unit} (hσ : σ = s)
    (e : Δ[1] ⟶ relativeCones σ L) (he : relativeCones.IsCoCartesianPath e)
    (h₀ : h.IsTransportedCone (relativeCones.coneAt (e.app _ (stdSimplex.obj₀Equiv.symm 0)))
      (relativeCones.apexAt (e.app _ (stdSimplex.obj₀Equiv.symm 0)))) :
    h.IsTransportedCone (relativeCones.coneAt (e.app _ (stdSimplex.obj₀Equiv.symm 1)))
      (relativeCones.apexAt (e.app _ (stdSimplex.obj₀Equiv.symm 1))) := by
  subst σ
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨v, k₀, x₀, hk₀, hx₀, hk⟩ := h₀
  let f : Δ[1] ⟶ NMarked.{u} Unit := relativeCones.apex e ≫ s
  obtain rfl : v = f.app _ (stdSimplex.obj₀Equiv.symm 0) := by
    rw [← (vertex_mem_fibre_iff s v x₀.1).1 x₀.2, hx₀]
    rfl
  let w := f.app _ (stdSimplex.obj₀Equiv.symm 1)
  let fe : Edge (f.app _ (stdSimplex.obj₀Equiv.symm 0)) w := Edge.mk (SSet.yonedaEquiv f)
    ((yonedaEquiv_symm_app_zero _).symm.trans (by rw [Equiv.symm_apply_apply]))
    ((yonedaEquiv_symm_app_one _).symm.trans (by rw [Equiv.symm_apply_apply]))
  obtain ⟨F, hF⟩ := h.isCoCartesianFibration.exists_isAssociatedFunctor fe
  have hc₁ : relativeCones.coneAt (e.app _ (stdSimplex.obj₀Equiv.symm 1)) ≫ s = SSet.const w := by
    rw [relativeCones.coneAt_app, Category.assoc, relativeCones.cone_comp, ← Category.assoc,
      whiskerRight_fst, Category.assoc, lift_snd_assoc, const_comp, comp_const]
  let c₁ : L ⊗ Δ[1] ⟶ (fibre s w : SSet.{u}) := Subcomplex.lift _ (range_le_fibre _ _ _ hc₁)
  let x₁ : (fibre s w : SSet.{u}) _⦋0⦌ :=
    ⟨relativeCones.apexAt (e.app _ (stdSimplex.obj₀Equiv.symm 1)),
      (vertex_mem_fibre_iff _ _ _).2 rfl⟩
  have hc₁x : ι₁ ≫ c₁ = SSet.const x₁ := by
    rw [← cancel_mono (fibre s w).ι, Category.assoc, Subcomplex.lift_ι, const_comp,
      relativeCones.coneAt_app, ι₁_comp_assoc, relativeCones.ι₁_cone, lift_snd_assoc, const_comp]
    rfl
  obtain ⟨K, me, hK, hme, hK₀, hK₁, hKme⟩ := relativeCones.exists_homotopy_of_isCoCartesianPath
    h.isCoCartesianFibration e he fe rfl hF hk₀ hx₀ hk.ι₁_comp (h := c₁) (x := x₁)
    (Subcomplex.lift_ι _ _) rfl
  have := h.quasicategory_fibre_module w
  refine ⟨w, c₁, x₁, Subcomplex.lift_ι _ _, rfl, (hk.transport hF).of_homotopy hc₁x
    (Homotopy.ofCylinder K hK₀ hK₁) ?_ me ((isInvertibleEdge_iff_isEquivalenceEdge _).1 hme) hKme⟩
  exact (isInvertibleTransformation_iff_isInvertible (Homotopy.ofCylinder K hK₀ hK₁)).1 hK

/-- Transports over the algebra keep transported cones. -/
theorem IsTransportedCone.of_isTransportEdge
    {z z' : (relativeCones h.toAlgebraOver L) _⦋0⦌} (e : Edge z z')
    (he : relativeCones.IsTransportEdge (pullback.snd q NMarked.collapse) e.edge)
    (hz : h.IsTransportedCone (relativeCones.coneAt z) (relativeCones.apexAt z)) :
    h.IsTransportedCone (relativeCones.coneAt z') (relativeCones.apexAt z') := by
  let r' := h.toAlgebraOver
  let p := pullback.snd q (NMarked.collapse.{u} (ι := Unit))
  let c : Δ[1] ⟶ relativeCones r' L := SSet.yonedaEquiv.symm e.edge
  let cS : Δ[1] ⟶ relativeCones (r' ≫ p) L := c ≫ relativeCones.compBase r' p L
  have hiff := fun w => isCoCartesianEdge_comp_iff_of_preserves (p := p) h.isIsofibration
    h.isCoCartesianEdge_toAlgebraOver w
  have hbase : IsCoCartesianEdge p (r'.app _ (SSet.yonedaEquiv (relativeCones.apex c))) := by
    refine (congrArg (fun w => IsCoCartesianEdge p (r'.app _ w)) ?_).mpr he.2
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hcS : relativeCones.IsCoCartesianPath cS := by
    refine ⟨?_, fun y => ?_⟩
    · rw [relativeCones.apex_comp_compBase]
      exact (hiff _).2 ⟨he.1.1, hbase⟩
    · rw [show cS ≫ pullback.fst _ _ = c ≫ pullback.fst _ _ from
        (Category.assoc _ _ _).trans (congrArg (c ≫ ·) (pullback.lift_fst _ _ _))]
      refine (hiff _).2 ⟨he.1.2 y, (congrArg (IsCoCartesianEdge p) ?_).mpr hbase⟩
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
      refine congrArg SSet.yonedaEquiv
        (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_))
      exact congrArg (fun φ : (L ⊗ Δ[1]) ⊗ Δ[1] ⟶ pullback q (NMarked.collapse.{u} (ι := Unit)) =>
          φ.app d ((((SSet.const y : Δ[1] ⟶ (L ⊗ Δ[1] : SSet.{u})).app d t).1, t),
            ((SSet.const y : Δ[1] ⟶ (L ⊗ Δ[1] : SSet.{u})).app d t).2))
          (relativeCones.cone_comp c)
  have h₀ : c.app _ (stdSimplex.obj₀Equiv.symm 0) = z :=
    (yonedaEquiv_symm_app_zero _).trans e.src_eq
  have h₁ : c.app _ (stdSimplex.obj₀Equiv.symm 1) = z' :=
    (yonedaEquiv_symm_app_one _).trans e.tgt_eq
  have key := IsTransportedCone.of_isCoCartesianPath (h := h) h.toAlgebraOver_snd cS hcS
  simp only [cS, NatTrans.comp_app, CategoryTheory.comp_apply,
    relativeCones.coneAt_compBase, relativeCones.apexAt_compBase, h₀, h₁] at key
  exact key hz

/-- In each fibre the underlying object is a second component, and it sees transported cones as
colimit cocones. -/
theorem exists_component {σ : M ⟶ NMarked.{u} Unit} (hσ : σ = s)
    {φ : M ⟶ pullback q (NMarked.collapse (ι := Unit))} (hφ : φ ≫ pullback.snd _ _ = σ)
    (hφ' : φ = h.toAlgebraOver) (v : (NMarked.{u} Unit) _⦋0⦌) :
    ∃ (U : SSet.{u}) (_ : Quasicategory U) (F : (fibre σ v : SSet.{u}) ⟶ U),
      IsEquivalence (lift (fibreMap φ hφ v) F) ∧
      ∀ (c : L ⊗ Δ[1] ⟶ (fibre σ v : SSet.{u})) (x : (fibre σ v : SSet.{u}) _⦋0⦌),
        h.IsTransportedCone (c ≫ (fibre σ v).ι) x.1 → IsColimitCocone (c ≫ F) (F.app _ x) := by
  subst σ φ
  obtain ⟨m, rfl⟩ : ∃ m, v = NMarked.pt m :=
    ⟨(nerveEquiv v).down, (nerveEquiv.symm_apply_apply v).symm⟩
  obtain ⟨F, hF, hE⟩ := h.exists_segal_lift m
  have := h.quasicategory_fibre_algebra
  have := h.quasicategory_fibre_module
  refine ⟨_, inferInstance, F, (isEquivalence_iff_isCategoricalEquivalence _).2 hE,
    fun c x ⟨w, c', x', hc', hx', hgood⟩ => ?_⟩
  obtain rfl : w = NMarked.pt m :=
    ((vertex_mem_fibre_iff s w x'.1).1 x'.2).symm.trans
      ((congrArg (s.app _) hx').trans ((vertex_mem_fibre_iff s _ x.1).1 x.2))
  obtain rfl : c' = c := (cancel_mono (fibre s _).ι).1 hc'
  obtain rfl : x' = x := Subtype.ext hx'
  exact hgood.colimit _ F hF

/-- **Transported cones are colimits relative to the algebra.** -/
theorem IsTransportedCone.isInitialOver {z : (relativeCones h.toAlgebraOver L) _⦋0⦌}
    (hz : h.IsTransportedCone (relativeCones.coneAt z) (relativeCones.apexAt z)) :
    IsInitialOver (relativeCones.toDiagrams h.toAlgebraOver L) z := by
  refine relativeCones.isInitialOver_toDiagrams_of_components h.isIsofibration
    (h.isCoCartesianFibration_algebraOver Unit) h.isCoCartesianFibration_toAlgebraOver
    h.isCoCartesianEdge_toAlgebraOver z fun z' e he v _ => ?_
  obtain ⟨U, hU, F, hE, hF⟩ := exists_component (h := h) (L := L) h.toAlgebraOver_snd rfl rfl v
  refine ⟨U, hU, F, hE, fun c x hc hx => hF c x ?_⟩
  exact (congr (congrArg h.IsTransportedCone hc) hx).mpr (hz.of_isTransportEdge e he)

variable (hA : h.ToColimit L MarkedFin.markOne.{u})
  (hU : HasColimitsOfShape L (fibre s (NMarked.pt 0) : SSet.{u}))

include hA hU

/-- A diagram in a fibre over a point of the algebra has a transported cocone over that point. -/
theorem exists_isTransportedColimit_over {v : (NMarked.{u} Unit) _⦋0⦌}
    (d : L ⟶ (fibre s v : SSet.{u}))
    {b : (fibre (pullback.snd q NMarked.collapse) v : SSet.{u}) _⦋0⦌}
    (hd : d ≫ h.algebraPart v = SSet.const b) :
    ∃ c x, ι₀ ≫ c = d ∧ c ≫ h.algebraPart v = SSet.const b ∧ (h.algebraPart v).app _ x = b ∧
      h.IsTransportedColimit c x := by
  obtain ⟨m, rfl⟩ : ∃ m, v = NMarked.pt m :=
    ⟨(nerveEquiv v).down, (nerveEquiv.symm_apply_apply v).symm⟩
  obtain ⟨F, hF, hE⟩ := h.exists_segal_lift m
  have := (h.isCoCartesianFibration_algebraOver Unit).1
  have := h.quasicategory_fibre_module (nerveEquiv.symm (MarkedFin.of.{u} (ι := Unit) 0))
  have := h.quasicategory_fibre_module (NMarked.pt 0)
  obtain ⟨c, x, hc₀, hc₁, hcb, hxb, hcF⟩ := exists_cocone_over
    (isIsofibration_fibreMap_of_comp_eq h.isIsofibration h.toAlgebraOver_snd _) hE hU d hd
  refine ⟨c, x, hc₀, hcb, hxb, IsTransportedColimit.of_forget hA hc₁ ?_ fun G hG => ?_⟩
  · rw [hcb]
    exact HasInvertibleLegs.const b
  · obtain ⟨T, hT, hT₀, hT₁⟩ := hG
    exact (isColimitCocone_comp_iff_of_areEquivalentMaps ((Category.id_comp F) ▸
      (hF.areEquivalentMaps_of_transformation h.isCoCartesianFibration hT (a := 𝟙 _)
        (hT₀.trans (Category.id_comp _).symm) hT₁).symm) hc₁).1 hcF

/-- **Every diagram over the algebra has a transported cone.** -/
theorem exists_isTransportedCone (w : (relativeDiagrams h.toAlgebraOver L) _⦋0⦌) :
    ∃ z, (relativeCones.toDiagrams h.toAlgebraOver L).app _ z = w ∧
      h.IsTransportedCone (relativeCones.coneAt z) (relativeCones.apexAt z) := by
  let r' := h.toAlgebraOver
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let W : (Δ[0] : SSet.{u}) ⟶ relativeDiagrams r' L := SSet.yonedaEquiv.symm w
  let b := SSet.yonedaEquiv (relativeDiagrams.base W)
  let v : (NMarked.{u} Unit) _⦋0⦌ := (pullback.snd q NMarked.collapse).app _ b
  have hW : relativeDiagrams.base W = SSet.const b :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const b).symm
  let d₀ : L ⟶ M := lift (𝟙 L) (SSet.const pt) ≫ relativeDiagrams.diagram W
  have hd₀ : d₀ ≫ r' = SSet.const b := by
    rw [Category.assoc, relativeDiagrams.diagram_comp, lift_snd_assoc, hW, comp_const]
  have hd₀s : d₀ ≫ s = SSet.const v := by
    rw [← h.toAlgebraOver_snd, ← Category.assoc]
    exact (congrArg (· ≫ pullback.snd q NMarked.collapse) hd₀).trans (SSet.const_comp _ _)
  let b' : (fibre (pullback.snd q NMarked.collapse) v : SSet.{u}) _⦋0⦌ :=
    ⟨b, (vertex_mem_fibre_iff _ _ _).2 rfl⟩
  obtain ⟨k, x, hk₀, hkb, hxb, hk⟩ := exists_isTransportedColimit_over (h := h) hA hU
    (Subcomplex.lift d₀ (range_le_fibre _ _ _ hd₀s)) (b := b') (by
      rw [← cancel_mono (fibre (pullback.snd q NMarked.collapse) v).ι, Category.assoc,
        algebraPart, fibreMap, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, hd₀, const_comp]
      rfl)
  have hkr : (k ≫ (fibre s v).ι) ≫ r' = SSet.const b := by
    have h' := hkb =≫ (fibre (pullback.snd q NMarked.collapse) v).ι
    rw [Category.assoc, algebraPart, fibreMap, Subcomplex.lift_ι, const_comp] at h'
    rw [Category.assoc]
    exact h'
  have hxr : r'.app _ x.1 = b := congrArg Subtype.val hxb
  obtain ⟨c, hcone, hapex⟩ := relativeCones.exists_hom (p := r') (L := L) (T := Δ[0])
    (fst L Δ[0] ▷ Δ[1] ≫ k ≫ (fibre s v).ι) (SSet.const x.1)
    (by
      rw [ι₁_comp_assoc, ← Category.assoc ι₁, hk.ι₁_comp, const_comp, comp_const, comp_const]
      rfl)
    (by
      rw [Category.assoc, hkr, comp_const, const_comp, hxr, comp_const, comp_const])
  have hcd : c ≫ relativeCones.toDiagrams r' L = W := by
    refine relativeDiagrams.hom_ext ?_ ?_
    · rw [relativeCones.diagram_comp_toDiagrams, hcone, ι₀_comp_assoc, ← Category.assoc ι₀, hk₀,
        Subcomplex.lift_ι]
      ext m ⟨l, t⟩
      exact congrArg (fun y => (relativeDiagrams.diagram W).app m (l, y))
        (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
    · rw [relativeCones.base_comp_toDiagrams, hapex, hW, const_comp, hxr]
  refine ⟨c.app _ pt, ?_, v, k, x, ?_, ?_, hk⟩
  · refine (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ relativeDiagrams r' L => φ.app _ pt) hcd).trans ?_
    refine (congrArg (W.app _)
      (SSet.stdSimplex.ext pt _ fun _ => Subsingleton.elim (α := Fin 1) _ _)).trans
      (Equiv.apply_symm_apply SSet.yonedaEquiv w)
  · rw [relativeCones.coneAt_app, hcone, ← comp_whiskerRight_assoc, lift_fst]
    ext m ⟨l, t⟩
    rfl
  · exact ((congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ M => φ.app _ pt) hapex).trans
      (const_app_vertex _ _)).symm

/-- **Every colimit relative to the algebra is a transported cone.** -/
theorem isTransportedCone_of_isInitialOver
    {z : (relativeCones h.toAlgebraOver L) _⦋0⦌}
    (hz : IsInitialOver (relativeCones.toDiagrams h.toAlgebraOver L) z) :
    h.IsTransportedCone (relativeCones.coneAt z) (relativeCones.apexAt z) := by
  let r' := h.toAlgebraOver
  obtain ⟨z₀, hz₀, hgood⟩ := exists_isTransportedCone (h := h) hA hU
    ((relativeCones.toDiagrams r' L).app _ z)
  have := h.isCoCartesianFibration.1
  have := (h.isCoCartesianFibration_algebraOver Unit).1
  have := h.isIsofibration.2.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : InnerFibration r' := h.isIsofibration.2.2.1
  have := quasicategory_relativeDiagrams (p := r') (L := L)
  have := innerFibration_toDiagrams (p := r') (L := L)
  have : Quasicategory (relativeCones r' L) :=
    quasicategory_of_innerFibration (relativeCones.toDiagrams r' L)
  obtain ⟨E, -, hE⟩ := hgood.isInitialOver.exists_invertible_lift hz
    ((Edge.id ((relativeCones.toDiagrams r' L).app _ z₀)).ofEq rfl hz₀)
    ((Edge.InvStruct.invStructId ((relativeCones.toDiagrams r' L).app _ z₀)).ofEq rfl)
  obtain ⟨I⟩ := hE
  have hinv : ∀ f : relativeCones r' L ⟶ M, IsCoCartesianEdge r' (f.app _ E.edge) := fun f =>
    isCoCartesianEdge_of_invStruct r' ⟨(I.map f).ofEq rfl⟩
  refine hgood.of_isTransportEdge E ⟨⟨?_, fun y => ?_⟩, ?_⟩
  · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hinv _
  · rw [← comp_evalAt, Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hinv _
  · exact isCoCartesianEdge_of_invStruct (pullback.snd q NMarked.collapse)
      ⟨((I.map (pullback.snd _ _)).map r').ofEq rfl⟩

end IsCommutativeModule

end InfinityCat
