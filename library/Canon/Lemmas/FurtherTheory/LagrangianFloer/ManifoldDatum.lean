/-
The perverse sheaf of a pair in a manifold in terms of functions.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.Datum
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedCycles

/-!
# The perverse sheaf of a pair with trivial spin structures

When the spin structures have global sections, the double covers of the families of charts are
those of the square roots of functions.
-/

open CategoryTheory Limits TopologicalSpace Topology Set Bundle
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

open FarTopology.SkeinFloer (sqrtCover sqrtDeck twistedVanishingCycles sqrtCoverMap
  twistedVanishingCyclesPullback)

variable {n : ℕ} {L : LagrangianPair n}

/-- A spin structure with a global section without zeros. -/
structure SpinLagrangian.IsSection (Λ : SpinLagrangian L.isSymplectic)
    (s : ∀ x, Λ.spin.fibre x) : Prop where
  continuous : Continuous fun x => TotalSpace.mk' ℂ x (s x)
  ne_zero : ∀ x, s x ≠ 0

variable {s₀ : ∀ x, L.fst.spin.fibre x} {s₁ : ∀ x, L.snd.spin.fibre x} (h₀ : L.fst.IsSection s₀)
  (h₁ : L.snd.IsSection s₁)

namespace LZeroChartFamily

variable {d : ℕ} (F : LZeroChartFamily L d)

include h₀ h₁ in
theorem isFrame : F.IsFrame univ (fun z => s₀ (F.zeroPoint z)) fun z => s₁ (F.graphPoint z) where
  ne_zero₀ _ _ := h₀.ne_zero _
  ne_zero₁ _ _ := h₁.ne_zero _
  continuousAt₀ _ _ := (h₀.continuous.comp F.zeroPoint.continuous).continuousAt
  continuousAt₁ _ _ := (h₁.continuous.comp F.graphPoint.continuous).continuousAt

/-- The function whose square roots are the points of the double cover. -/
abbrev ratio (s₀ : ∀ x, L.fst.spin.fibre x) (s₁ : ∀ x, L.snd.spin.fibre x) (z : F.base) : ℂ :=
  F.squareRatio (fun z => s₀ (F.zeroPoint z)) (fun z => s₁ (F.graphPoint z)) z

/-- The double cover is that of the square roots of a function. -/
def coverHomeomorph :
    F.rootCover ≃ₜ {q : F.base × ℂ // q.2 ^ 2 = F.ratio s₀ s₁ q.1} where
  toFun p := ⟨(p.1.1, F.rootCoord (fun z => s₀ (F.zeroPoint z)) (fun z => s₁ (F.graphPoint z)) p),
    (F.isFrame h₀ h₁).rootCoord_sq trivial⟩
  invFun q := (F.isFrame h₀ h₁).root (z := q.1.1) trivial q.2
  left_inv p := (F.isFrame h₀ h₁).root_rootCoord trivial
  right_inv q := Subtype.ext (Prod.ext rfl ((F.isFrame h₀ h₁).rootCoord_root trivial q.2))
  continuous_toFun := ((by fun_prop : Continuous fun p : F.rootCover => p.1.1).prodMk
    (continuous_iff_continuousAt.2 fun p =>
      (F.isFrame h₀ h₁).continuousAt_rootCoord trivial)).subtype_mk _
  continuous_invFun := (F.isFrame h₀ h₁).continuous_root (b := fun q : {q : F.base × ℂ //
    q.2 ^ 2 = F.ratio s₀ s₁ q.1} => q.1.1) (by fun_prop) (by fun_prop) _ _

/-- The map to the double cover of square roots. -/
def coverToSqrt : coverOver F.isDoubleCovering ⟶
    sqrtCover (U := TopCat.of F.base) (F.ratio s₀ s₁) :=
  Over.homMk (TopCat.ofHom ⟨F.coverHomeomorph h₀ h₁, (F.coverHomeomorph h₀ h₁).continuous⟩)

instance : IsIso (F.coverToSqrt h₀ h₁) :=
  ⟨Over.homMk (TopCat.ofHom ⟨(F.coverHomeomorph h₀ h₁).symm,
    (F.coverHomeomorph h₀ h₁).symm.continuous⟩) (by
      refine ConcreteCategory.hom_ext _ _ fun q => ?_
      exact congrArg (fun q => q.1.1) ((F.coverHomeomorph h₀ h₁).apply_symm_apply q)), by
      ext p; exact (F.coverHomeomorph h₀ h₁).symm_apply_apply p, by
      ext p; exact (F.coverHomeomorph h₀ h₁).apply_symm_apply p⟩

theorem coverToSqrt_swap : coverSwap F.isDoubleCovering ≫ F.coverToSqrt h₀ h₁ =
    F.coverToSqrt h₀ h₁ ≫ sqrtDeck _ := by
  ext p
  set e := F.coverHomeomorph h₀ h₁ with he
  have hp := F.isDoubleCovering.apply_otherPoint p
  have hz : (e (F.isDoubleCovering.otherPoint p)).1.1 = (e p).1.1 := hp
  have ht : (e (F.isDoubleCovering.otherPoint p)).1.2 ^ 2 = (e p).1.2 ^ 2 := by
    rw [(e (F.isDoubleCovering.otherPoint p)).2, (e p).2, hz]
  refine Subtype.ext (Prod.ext hz ((sq_eq_sq_iff_eq_or_eq_neg.1 ht).resolve_left fun h => ?_))
  exact F.isDoubleCovering.otherPoint_ne p (e.injective (Subtype.ext (Prod.ext hz h)))

/-- The square of a section on the standard frame depends only on the point and the chart. -/
theorem square_frame_congr {Λ : SpinLagrangian L.isSymplectic} {s : ∀ x, Λ.spin.fibre x} {d' : ℕ}
    {F' : LZeroChartFamily L d'} {g : F.base → Λ.carrier} {g' : F'.base → Λ.carrier}
    {z : F.base} {z' : F'.base} (hx : g z = g' z')
    (h : ∀ u, (F.chart z.1.1).projectionDeriv (g z) (F.pointDeriv g z u) = u)
    (h' : ∀ u, (F'.chart z'.1.1).projectionDeriv (g' z') (F'.pointDeriv g' z' u) = u)
    (hc : ∀ v, (F'.chart z'.1.1).projectionDeriv (g' z') v =
      (F.chart z.1.1).projectionDeriv (g' z') v) :
    Λ.spin.square (g z) (s (g z)) (F.frame g z) =
      Λ.spin.square (g' z') (s (g' z')) (F'.frame g' z') := by
  have key : ∀ (x : Λ.carrier) (_ : x = g' z') (v : Fin n → TangentSpace 𝓘(ℂ, Coord n) x),
      (∀ i, (F.chart z.1.1).projectionDeriv x (v i) = Pi.single i 1) →
      Λ.spin.square x (s x) v = Λ.spin.square (g' z') (s (g' z')) (F'.frame g' z') := by
    rintro x rfl v hv
    refine congrArg _ (funext fun i => ?_)
    rw [← F'.pointDeriv_projectionDeriv h' (v i), hc, hv]
    rfl
  exact key (g z) hx _ fun i => h _

end LZeroChartFamily

namespace LZeroChartFamily.Hom

variable {d' d : ℕ} {F' : LZeroChartFamily L d'} {F : LZeroChartFamily L d} (g : F'.Hom F)

/-- Maps of families preserve the function whose square roots form the double cover. -/
theorem ratio_baseMap (z : F'.base) : F'.ratio s₀ s₁ z = F.ratio s₀ s₁ (g.baseMap z) := by
  have hs := (F'.chart z.1.1).toChart.map_target z.2
  have hs' := (F'.chart z.1.1).toChart.map_target ((F'.chart z.1.1).graph_mem _ z.2)
  exact congrArg₂ (· / ·)
    (F'.square_frame_congr (F' := F) (g.zeroPoint_baseMap z).symm (F'.projectionDeriv_zeroPoint z)
      (F.projectionDeriv_zeroPoint _) fun v => ((g.isRestriction _).projectionDeriv_eq
        (by rw [g.zeroPoint_baseMap]; exact hs) v).symm)
    (F'.square_frame_congr (F' := F) (g.graphPoint_baseMap z).symm
      (F'.projectionDeriv_graphPoint z) (F.projectionDeriv_graphPoint _) fun v =>
        ((g.isRestriction _).projectionDeriv_eq (by rw [g.graphPoint_baseMap]; exact hs') v).symm)

end LZeroChartFamily.Hom

variable {X : TopCat.{0}} {j : X → L.ambient} (hj : IsIntersection L j)

/-- The functions of a family of charts. -/
def manifoldDatum (s₀ : ∀ x, L.fst.spin.fibre x) (s₁ : ∀ x, L.snd.spin.fibre x)
    (F : Σ d, LZeroChartFamily L d) : Datum n X where
  d := F.1
  U := F.2.base
  S := F.2.critical
  f := F.2.potentialMap
  φ := F.2.ratio s₀ s₁
  x := F.2.toIntersection hj

theorem LZeroChartFamily.Hom.potentialMap_baseMap {d' d : ℕ} {F' : LZeroChartFamily L d'}
    {F : LZeroChartFamily L d} (g : F'.Hom F) (z : F'.base) :
    F'.potentialMap z = F.potentialMap (g.baseMap z) :=
  (g.isRestriction z.1.1).potential_eqOn z.2

theorem LZeroChartFamily.Hom.toIntersection_criticalMap {d' d : ℕ} {F' : LZeroChartFamily L d'}
    {F : LZeroChartFamily L d} (g : F'.Hom F) (z : F'.critical) :
    F.toIntersection hj (g.criticalMap z) = F'.toIntersection hj z := by
  rw [← g.criticalMap_toIntersection hj]
  rfl

/-- The map of functions of a map of families. -/
def manifoldHom (s₀ : ∀ x, L.fst.spin.fibre x) (s₁ : ∀ x, L.snd.spin.fibre x)
    (F' F : Σ d, LZeroChartFamily L d) (g : F'.2.Hom F.2) :
    Datum.Hom (manifoldDatum hj s₀ s₁ F') (manifoldDatum hj s₀ s₁ F) where
  G := TopCat.ofHom g.baseMap
  mem := g.mapsTo_critical
  f_eq := g.potentialMap_baseMap
  φ_eq := g.ratio_baseMap
  x_eq := g.toIntersection_criticalMap hj

/-- The coordinate of a homomorphism for sections of the two spin structures. -/
def homCoord (s₀ : ∀ x, L.fst.spin.fibre x) (s₁ : ∀ x, L.snd.spin.fibre x)
    (ϑ : TotalSpace (ℂ →L[ℂ] ℂ) (spinHom L)) : ℂ :=
  lineRatio L.snd.spin.fibre (ϑ.snd (s₀ ϑ.proj.1) : L.snd.spin.fibre ϑ.proj.2) (s₁ ϑ.proj.2)

theorem LZeroChartFamily.rootCoord_eq {d : ℕ} (F : LZeroChartFamily L d) (p : F.rootCover) :
    F.rootCoord (fun z => s₀ (F.zeroPoint z)) (fun z => s₁ (F.graphPoint z)) p =
      homCoord s₀ s₁ p.1.2 := by
  rw [← F.mk_rootAt p]
  rfl

theorem LZeroChartFamily.Hom.coverHomOver_coverToSqrt {d' d : ℕ} {F' : LZeroChartFamily L d'}
    {F : LZeroChartFamily L d} (g : F'.Hom F) :
    (Over.map (TopCat.ofHom g.baseMap)).map (F'.coverToSqrt h₀ h₁) ≫
        sqrtCoverMap (TopCat.ofHom g.baseMap) (g.ratio_baseMap (s₀ := s₀) (s₁ := s₁)) =
      coverHomOver (G := g.baseMap) (m := g.rootMap) (fun _ => rfl) ≫ F.coverToSqrt h₀ h₁ := by
  ext p
  exact Subtype.ext (Prod.ext rfl ((F'.rootCoord_eq p).trans (F.rootCoord_eq (g.rootMap p)).symm))

/-- The vanishing cycles twisted by square roots of a function are those of a family of charts. -/
def LZeroChartFamily.vanishingCyclesIso (k : Type) [Field k] {d : ℕ}
    (F : LZeroChartFamily L d) :
    DerivedCategory.Q.obj ((manifoldDatum hj s₀ s₁ ⟨d, F⟩).cycles k) ≅
      DerivedCategory.Q.obj (F.vanishingCycles k) :=
  twistedCyclesIso F.potentialMap_eq_zero (F.coverToSqrt h₀ h₁) (F.coverToSqrt_swap h₀ h₁) n

/-- Compatibility does not change when the vanishing cycles twisted by square roots are replaced by
those of a family of charts. -/
theorem LZeroChartFamily.Hom.isCompatible_iff {k : Type} [Field k] {d' d : ℕ}
    {F' : LZeroChartFamily L d'} {F : LZeroChartFamily L d} (g : F'.Hom F)
    {K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))}
    (θ : InverseImageIso k (F.toIntersection hj) K.obj ((manifoldDatum hj s₀ s₁ ⟨d, F⟩).cycles k))
    (θ' : InverseImageIso k (F'.toIntersection hj) K.obj
      ((manifoldDatum hj s₀ s₁ ⟨d', F'⟩).cycles k)) :
    θ.IsCompatible θ' (manifoldHom hj s₀ s₁ ⟨d', F'⟩ ⟨d, F⟩ g).crit
        (manifoldHom hj s₀ s₁ ⟨d', F'⟩ ⟨d, F⟩ g).crit_comp
        ((manifoldHom hj s₀ s₁ ⟨d', F'⟩ ⟨d, F⟩ g).pull k) ↔
      (θ.trans (F.vanishingCyclesIso h₀ h₁ hj k)).IsCompatible
        (θ'.trans (F'.vanishingCyclesIso h₀ h₁ hj k)) g.criticalMap
        (g.criticalMap_toIntersection hj) (g.vanishingCyclesPullback k) :=
  isCompatible_twistedCycles_iff F.potentialMap_eq_zero F'.potentialMap_eq_zero
    (F.coverToSqrt h₀ h₁) (F.coverToSqrt_swap h₀ h₁) (F'.coverToSqrt h₀ h₁)
    (F'.coverToSqrt_swap h₀ h₁) n (G := g.baseMap) (m := g.rootMap) (fun _ => rfl)
    (fun _ _ h h' => Subtype.ext (Prod.ext h (congrArg (fun p : F.rootCover => p.1.2) h')))
    g.potentialMap_baseMap g.ratio_baseMap g.mapsTo_critical (g.coverHomOver_coverToSqrt h₀ h₁)
    (g.criticalMap_toIntersection hj) θ θ'

include h₀ h₁ in
/-- The description of the perverse sheaf of a pair with trivial spin structures by functions. -/
theorem isPerverseSheafOfPair_iff (k : Type) [Field k]
    (K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))) :
    IsPerverseSheafOfPair k hj K ↔
      (∀ x : X, ∃ c : LZeroChart L, j x ∈ c.toChart.source) ∧
        Datum.IsGlued k (manifoldDatum hj s₀ s₁) (manifoldHom hj s₀ s₁) K := by
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨θ, hθ⟩
    refine ⟨fun F => InverseImageIso.trans (θ F.2) (F.2.vanishingCyclesIso h₀ h₁ hj k).symm,
      fun F' F g => (LZeroChartFamily.Hom.isCompatible_iff h₀ h₁ hj g _ _).2 ?_⟩
    exact (congrArg₂ (fun α α' => InverseImageIso.IsCompatible α α'
      (LZeroChartFamily.Hom.criticalMap g) (g.criticalMap_toIntersection hj)
      (g.vanishingCyclesPullback k))
      (InverseImageIso.trans_symm_trans (θ F.2) (F.2.vanishingCyclesIso h₀ h₁ hj k))
      (InverseImageIso.trans_symm_trans (θ F'.2) (F'.2.vanishingCyclesIso h₀ h₁ hj k))).mpr (hθ g)
  · rintro ⟨θ, hθ⟩
    exact ⟨fun {d} F => (θ ⟨d, F⟩).trans (F.vanishingCyclesIso h₀ h₁ hj k),
      fun {d' d} F' F g => (g.isCompatible_iff h₀ h₁ hj _ _).1 (hθ ⟨d', F'⟩ ⟨d, F⟩ g)⟩

end FurtherTheory.LagrangianFloer

end
