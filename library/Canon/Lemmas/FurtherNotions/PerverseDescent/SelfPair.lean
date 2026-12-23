/-
The perverse sheaf of a complex Lagrangian and itself.
-/
import Canon.Lemmas.FurtherNotions.PerverseDescent.PerverseSheaf
import Canon.Lemmas.FurtherNotions.SimplyConnectedCycles

/-!
# The perverse sheaf of a complex Lagrangian and itself

If both Lagrangians are the same, with the same spin structure, then the functions of `L₀`-charts
vanish, and the identity of the spin structure is a section of their double covers.  So the perverse
sheaf of the pair is the constant sheaf in the degree `-n`, where `n` is the dimension of the
Lagrangian.

## Main results

* `FurtherNotions.PerverseDescent.isPerverseSheafOfPair_self_iff`
-/

open Bundle CategoryTheory TopologicalSpace Topology Set
open FurtherTheory.LagrangianFloer
open FarTopology.SkeinFloer (rankOneSheaf)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PerverseDescent

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (Coord n × Coord n) M]
  [IsManifold 𝓘(ℂ, Coord n × Coord n) ω M]
  {σ : (x : M) → TangentSpace 𝓘(ℂ, Coord n × Coord n) x [⋀^Fin 2]→L[ℂ] ℂ}
  {hσ : Manifold.IsHolomorphicSymplecticForm σ}

/-- A Lagrangian and itself. -/
abbrev selfPair (Λ : SpinLagrangian hσ) : LagrangianPair n :=
  ⟨Λ, Λ⟩

variable {Λ : SpinLagrangian hσ} {d : ℕ} (F : LZeroChartFamily (selfPair Λ) d)

/-- The functions of the charts have no differential. -/
theorem differential_self_eq_zero (z : F.base) :
    differential (F.chart z.1.1).potential z.1.2 = 0 := by
  have h := ((F.chart z.1.1).mem_snd_iff _ ((F.chart z.1.1).toChart.map_target z.2)).1
    (F.zeroPoint z).2
  rw [(F.chart z.1.1).toChart.right_inv z.2] at h
  exact h.symm

/-- The functions of the charts vanish. -/
theorem potentialMap_self_eq_zero (z : F.base) : F.potentialMap z = 0 :=
  F.potentialMap_eq_zero z (differential_self_eq_zero F z)

/-- The two points of a chart over a point of the base agree. -/
theorem graphPoint_self (z : F.base) : F.graphPoint z = F.zeroPoint z :=
  Subtype.ext (congrArg (fun p ↦ (F.chart z.1.1).toChart.symm (z.1.2, p))
    (differential_self_eq_zero F z))

/-- The identity of the spin structure, as a section of the double cover of a family. -/
def identityRoot : C(F.base, F.rootCover) where
  toFun z := ⟨(z, ⟨(F.zeroPoint z, F.zeroPoint z),
    ContinuousLinearMap.id ℂ (Λ.spin.fibre (F.zeroPoint z))⟩),
      Prod.ext rfl (graphPoint_self F z).symm, fun s v w h ↦ by
        have hv (v : TangentSpace 𝓘(ℂ, Coord n) (F.zeroPoint z)) :=
          F.pointDeriv_projectionDeriv (F.projectionDeriv_zeroPoint z) v
        exact congrArg (Λ.spin.square (F.zeroPoint z) s) (funext fun i ↦
          (hv (w i)).symm.trans ((congrArg _ (h i)).trans (hv (v i))))⟩
  continuous_toFun := by
    refine (continuous_id.prodMk (continuous_iff_continuousAt.2 fun z ↦ ?_)).subtype_mk _
    obtain ⟨s, U, -, hz, hs⟩ := exists_section Λ.spin.fibre (F.zeroPoint z)
    have h := (hs _ hz).2.comp F.zeroPoint.continuous.continuousAt
    exact continuousAt_spinHom (L := selfPair Λ) (b := fun z ↦ (F.zeroPoint z, F.zeroPoint z))
      (F.zeroPoint.continuous.prodMk F.zeroPoint.continuous).continuousAt h (hs _ hz).1 h
      fun _ ↦ rfl

/-- The double cover of a family maps to the trivial one of the Lagrangian. -/
def rootSheet : C(F.rootCover, Λ.carrier × Bool) where
  toFun y := (F.zeroPoint y.1.1, {y | identityRoot F y.1.1 = y}.boolIndicator y)
  continuous_toFun := (F.zeroPoint.continuous.comp (by fun_prop)).prodMk
    ((continuous_boolIndicator_iff_isClopen _).2 (isClopen_sheet F.isDoubleCovering fun _ ↦ rfl))

/-- This map separates the two sheets. -/
theorem eq_of_rootSheet_eq {y z : F.rootCover} (h : y.1.1 = z.1.1)
    (h' : rootSheet F y = rootSheet F z) : y = z := by
  have e : identityRoot F y.1.1 = y ↔ identityRoot F z.1.1 = z :=
    (mem_iff_boolIndicator _ _).trans ((congrArg (·.2 = true) h').to_iff.trans
      (mem_iff_boolIndicator _ _).symm)
  by_cases hy : identityRoot F y.1.1 = y
  · exact hy.symm.trans ((congrArg (identityRoot F) h).trans (e.1 hy))
  · exact eq_of_ne_of_ncard_preimage_eq_two F.isDoubleCovering.2 (y := identityRoot F y.1.1)
      (Ne.symm hy) rfl (h ▸ Ne.symm (mt e.2 hy)) h.symm

variable {F} {d' : ℕ} {F' : LZeroChartFamily (selfPair Λ) d'} (g : F'.Hom F)

/-- These maps are natural for maps of families. -/
theorem rootSheet_rootMap (y : F'.rootCover) : rootSheet F (g.rootMap y) = rootSheet F' y := by
  refine Prod.ext (g.zeroPoint_baseMap _) (Bool.eq_iff_iff.2 ((mem_iff_boolIndicator _ _).symm.trans
    (Iff.trans ?_ (mem_iff_boolIndicator _ _))))
  have e : (identityRoot F (g.baseMap y.1.1)).1.2 = (identityRoot F' y.1.1).1.2 :=
    congrArg (fun x ↦ (⟨(x, x), ContinuousLinearMap.id ℂ (Λ.spin.fibre x)⟩ :
      TotalSpace (ℂ →L[ℂ] ℂ) (spinHom (selfPair Λ)))) (g.zeroPoint_baseMap y.1.1)
  exact ⟨fun h ↦ Subtype.ext (Prod.ext rfl (e.symm.trans (congrArg (·.1.2) h))),
    fun h ↦ Subtype.ext (Prod.ext rfl (e.trans (congrArg (·.1.2) h)))⟩

variable (k : Type) [CommRing k]

/-- The zero function on a Lagrangian. -/
abbrev zeroFunction (Λ : SpinLagrangian hσ) : C^ω⟮𝓘(ℂ, Coord n), Λ.carrier; 𝓘(ℂ), ℂ⟯ :=
  .const 0

/-- The vanishing cycles of the zero function on the Lagrangian. -/
def zeroCycles (Λ : SpinLagrangian hσ) : SheafComplex k (TopCat.of (univ : Set Λ.carrier)) :=
  (vanishingCycles k (zeroFunction Λ) (isDoubleCovering_fst Λ.carrier) fun _ _ ↦ rfl)⟦(n : ℤ) - 1⟧

section Pullback

variable (F) (G : C(F.base, Λ.carrier)) (m : C(F.rootCover, Λ.carrier × Bool))
  (hm : ∀ y, (m y).1 = G y.1.1) (hm' : ∀ y z : F.rootCover, y.1.1 = z.1.1 → m y = m z → y = z)

/-- The pull back of these vanishing cycles to a family. -/
def zeroCyclesPullback : inverseImage k (restrictMap G (mapsTo_univ _ F.critical))
    (zeroCycles k Λ) ⟶ F.vanishingCycles k :=
  inverseImageShift (vanishingCyclesPullback k G m (potentialMap_self_eq_zero F) (mapsTo_univ _ _)
    hm hm') ((n : ℤ) - 1)

/-- It is an isomorphism. -/
theorem isIso_Q_map_zeroCyclesPullback :
    IsIso (DerivedCategory.Q.map (zeroCyclesPullback F k G m hm hm')) := by
  have := isIso_adjunct_localSystemMap (k := k) (hp := isDoubleCovering_fst Λ.carrier)
    F.isDoubleCovering G m hm hm'
  have : QuasiIso (vanishingCyclesPullback k (f := zeroFunction Λ)
      (hp := isDoubleCovering_fst Λ.carrier) (hp' := F.isDoubleCovering) (X := univ)
      (hX := fun _ _ ↦ rfl) (hX' := F.potentialMap_eq_zero) G m (potentialMap_self_eq_zero F)
      (mapsTo_univ _ _) hm hm') :=
    quasiIso_vanishingCyclesMap_of_eq_zero (fun _ ↦ rfl) _ _ _ inferInstance
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 (quasiIso_inverseImageShift _ _)

/-- It is natural for maps of families. -/
theorem Q_map_zeroCyclesPullback_comp (hr : ∀ y, (m (g.rootMap y)).1 = G (g.baseMap y.1.1))
    (hr' : ∀ y z : F'.rootCover, y.1.1 = z.1.1 → m (g.rootMap y) = m (g.rootMap z) → y = z) :
    DerivedCategory.Q.map ((inverseImageFunctor k g.criticalMap).map
        (zeroCyclesPullback F k G m hm hm')) ≫ DerivedCategory.Q.map (g.vanishingCyclesPullback k) =
      DerivedCategory.Q.map ((inverseImageComp g.criticalMap
          (restrictMap G (mapsTo_univ _ F.critical))).hom.app _) ≫
        DerivedCategory.Q.map (zeroCyclesPullback F' k (G.comp g.baseMap) (m.comp g.rootMap) hr
          hr') :=
  Q_map_inverseImageShift_comp (Q_map_vanishingCyclesPullback_comp (k := k)
    (f := zeroFunction Λ) (hp := isDoubleCovering_fst Λ.carrier) (hp' := F.isDoubleCovering)
    (hp'' := F'.isDoubleCovering) (X := univ) (hX := fun _ _ ↦ rfl) (hX' := F.potentialMap_eq_zero)
    (hX'' := F'.potentialMap_eq_zero) (G := G) (m := m) (hf := potentialMap_self_eq_zero F)
    (hG := mapsTo_univ _ _) (hm := hm) (hm' := hm') (G' := g.baseMap) (m' := g.rootMap)
    (hf' := fun z ↦ (g.isRestriction _).potential_eqOn z.2) (hG' := g.mapsTo_critical)
    (hn := fun _ ↦ rfl) (hn' := fun _ _ h h' ↦ Subtype.ext (Prod.ext h
      (congrArg (fun p : F.rootCover ↦ p.1.2) h'))) (potentialMap_self_eq_zero F')
    (mapsTo_univ _ _) hr hr') ((n : ℤ) - 1)

end Pullback

variable {k} {X : TopCat.{0}} {j : X → M} (hj : IsIntersection (selfPair Λ) j)

/-- The points of the Lagrangian as points of the intersection. -/
def selfIntersection : TopCat.of (univ : Set Λ.carrier) ⟶ X :=
  TopCat.ofHom ⟨fun x ↦ hj.isEmbedding.toHomeomorph.symm ⟨x, hj.range_eq ▸ ⟨x.1.2, x.1.2⟩⟩,
    hj.isEmbedding.toHomeomorph.symm.continuous.comp (by fun_prop)⟩

/-- A complex on the intersection which restricts to the vanishing cycles of the zero function is
the perverse sheaf of a Lagrangian and itself. -/
theorem isPerverseSheafOfPair_of_inverseImageIso
    {K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))}
    (θ₀ : InverseImageIso k (selfIntersection hj) K.obj (zeroCycles k Λ)) :
    IsPerverseSheafOfPair k hj K := by
  have H {d : ℕ} (F : LZeroChartFamily (selfPair Λ) d) :
      ∃ θ : InverseImageIso k (F.toIntersection hj) K.obj (F.vanishingCycles k),
        θ₀.IsCompatible θ (restrictMap F.zeroPoint (mapsTo_univ _ F.critical)) rfl
          (zeroCyclesPullback F k F.zeroPoint (rootSheet F) (fun _ ↦ rfl)
            fun _ _ ↦ eq_of_rootSheet_eq F) := by
    have := isIso_Q_map_zeroCyclesPullback F k F.zeroPoint (rootSheet F) (fun _ ↦ rfl)
      fun _ _ ↦ eq_of_rootSheet_eq F
    exact θ₀.exists_isCompatible _ _ _
  refine ⟨fun x ↦ ?_, fun F ↦ (H F).choose, fun {d' d F' F} g ↦ ?_⟩
  · obtain ⟨h₀, h₁⟩ : j x ∈ Λ.carrier ∩ Λ.carrier := hj.range_eq ▸ mem_range_self x
    exact exists_LZeroChart (selfPair Λ) h₀ h₁
  have key (G : C(F'.base, Λ.carrier)) (m : C(F'.rootCover, Λ.carrier × Bool))
      (hG : G = F.zeroPoint.comp g.baseMap) (hm : m = (rootSheet F).comp g.rootMap)
      (hm₁ : ∀ y, (m y).1 = G y.1.1) (hm₂ : ∀ y z, y.1.1 = z.1.1 → m y = m z → y = z)
      (hc : restrictMap G (mapsTo_univ _ F'.critical) ≫ selfIntersection hj = F'.toIntersection hj)
      (θ' : InverseImageIso k (F'.toIntersection hj) K.obj (F'.vanishingCycles k))
      (h : θ₀.IsCompatible θ' (restrictMap G (mapsTo_univ _ F'.critical)) hc
        (zeroCyclesPullback F' k G m hm₁ hm₂)) :
      (H F).choose.IsCompatible θ' g.criticalMap (g.criticalMap_toIntersection hj)
        (g.vanishingCyclesPullback k) := by
    subst hG hm
    have hr : (g.criticalMap ≫ restrictMap F.zeroPoint (mapsTo_univ _ F.critical)) ≫
      selfIntersection hj = F'.toIntersection hj := hc
    exact (InverseImageIso.IsCompatible.comp_iff (H F).choose_spec (hr := hr)
      (Q_map_zeroCyclesPullback_comp F g k F.zeroPoint (rootSheet F) (fun _ ↦ rfl)
        (fun _ _ ↦ eq_of_rootSheet_eq F) hm₁ hm₂)).2 h
  exact key F'.zeroPoint (rootSheet F') (ContinuousMap.ext fun z ↦ (g.zeroPoint_baseMap z).symm)
    (ContinuousMap.ext fun y ↦ (rootSheet_rootMap g y).symm) _ _ _ _ (H F').choose_spec

/-- **The perverse sheaf of a Lagrangian and itself** is the constant sheaf in the degree `-n`. -/
theorem isPerverseSheafOfPair_self_iff [SecondCountableTopology X] {L : LagrangianPair n}
    (h : L.snd = L.fst) {j : X → L.ambient} {hj : IsIntersection L j}
    {K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))} : IsPerverseSheafOfPair k hj K ↔
      Nonempty (DerivedCategory.Q.obj K.obj ≅
        (DerivedCategory.singleFunctor _ (-(n : ℤ))).obj (rankOneSheaf k X)) := by
  obtain ⟨Λ, Λ'⟩ := L
  obtain rfl : Λ = Λ' := h.symm
  have key {K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))} (e : DerivedCategory.Q.obj K.obj ≅
      (DerivedCategory.singleFunctor _ (-(n : ℤ))).obj (rankOneSheaf k X)) :
      IsPerverseSheafOfPair k hj K :=
    (SimplyConnectedCycles.nonempty_inverseImage_iso_of_section (f := zeroFunction Λ)
      (isDoubleCovering_fst Λ.carrier) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (selfIntersection hj)
      (a := (n : ℤ) - 1) (by lia) e (s := ⟨(·, true), by fun_prop⟩) fun _ ↦ rfl).elim
        (isPerverseSheafOfPair_of_inverseImageIso hj)
  refine ⟨fun h ↦ ?_, fun ⟨e⟩ ↦ key e⟩
  let K₀ : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k)) :=
    ⟨(CochainComplex.singleFunctor _ (-(n : ℤ))).obj (rankOneSheaf k X), -n, inferInstance⟩
  exact nonempty_iso h (key (K := K₀) (Iso.refl _))

end FurtherNotions.PerverseDescent

end
