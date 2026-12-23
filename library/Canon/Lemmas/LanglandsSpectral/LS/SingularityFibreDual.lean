import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibre
import Canon.Lemmas.LanglandsSpectral.LS.DeformationPairing

/-!
# The singularities over a point as functions on its deformations

Let a space of sections pair perfectly and naturally with the deformations over `K ⊕ V[1]` of a
point `σ`. Then over a dg point `w` mapping to `σ` the singularities of the stack are the
sections, and inverse images of them follow maps of such pairings.

## Main results

* `LanglandsSpectral.exists_linearEquiv_singularityFibre`;
* `LanglandsSpectral.isPullbackFunctional_of_pairing`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.DG DerivedGeometry.DGModule DerivedGeometry.FreeGenerators
  DerivedGeometry.Prestack
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order

/-- Tests do not depend on the generators. -/
theorem shiftMap_eq_shiftMap {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
    (G G' : FreeGenerators R) {K : CommAlgCat.{u} k} (ev : R.zeroHomology →ₐ[k] K)
    {V : Type u} [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
    [IsScalarTower k K V] [Algebra ℚ k] {ι : Type*} [Fintype ι]
    (f : ι → homCycles (differentials R) (DGModule.self R.obj) (-1)) (v : ι → V) :
    G.shiftMap ev f v = G'.shiftMap ev f v := by
  have hε : ∀ a, G.pointEval ev a = G'.pointEval ev a := fun a =>
    (fst_shiftMap G ev f v a).symm.trans
      (fst_eq_pointEval G' ev (shiftBase_shiftMap G ev f v) a)
  refine hom_ext_apply fun a => ?_
  rw [shiftMap_apply, shiftMap_apply]
  refine congrArg₂ (fun t y => TrivSqZeroExt.inl t + TrivSqZeroExt.inr y) (hε a)
    (Finset.sum_congr rfl fun r _ => congrArg (· • v r) ?_)
  exact hε _

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {K : CommAlgCat.{u} k}
  {σ : Y.points _⦋0⦌} {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {a : hoObj w.1.1 ⟶ hoObj σ}

/-- The map of the point of a chart to `σ` through a map of `w` to `σ`. -/
abbrev chartClass (c : SmoothChartAt Y w) (a : hoObj w.1.1 ⟶ hoObj σ) :
    hoObj c.chart.1.1.1 ⟶ hoObj σ :=
  edgeClass (c.edge.map (dgPoints.point Y)) ≫ a

variable {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K}
  (ha : dgPoints.IsEvaluationAlong a θ)

include ha in
/-- Evaluation along the map of the point of a chart. -/
theorem isEvaluationAlong_chartClass (c : SmoothChartAt Y w) :
    dgPoints.IsEvaluationAlong (chartClass c a) (θ.comp (zeroHomologyMap c.map)) := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  exact isEvaluationAlong_comp_edge ha c.edge c.map_edge.symm

variable {S : Type u} [AddCommGroup S] [Module K S] [Module.IsReflexive K S]
  {β : ∀ m : ℕ, ShiftDeformation K (Fin m → K) σ → S →ₗ[K] (Fin m → K)}
  (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
    (zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hqs : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
    DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))

omit [Module.IsReflexive K S] in
include ha hft hqs in
/-- **Compatibility.** Along a smooth map of charts the pairings agree on related classes. -/
theorem IsDeformationPairing.apply_eq_of_isRelatedClass (hβ : IsDeformationPairing β)
    {c c' : SmoothChartAt Y w} (e : Edge c.chart c'.chart)
    (he : Nonempty (Edge.CompStruct (chartEdge e) c'.edge c.edge))
    {ψ : (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ c'.chart.1)).1}
    (hψ : (algebraEdge ψ).edge = (dgPoints.algebra Y).app _ (chartEdge e).edge)
    (G : FreeGenerators (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1)
    (G' : FreeGenerators (algebraOf ((dgPoints.algebra Y).app _ c'.chart.1)).1)
    (f : homCycles (differentials (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1)
      (DGModule.self (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1.obj) (-1))
    (f' : homCycles (differentials (algebraOf ((dgPoints.algebra Y).app _ c'.chart.1)).1)
      (DGModule.self (algebraOf ((dgPoints.algebra Y).app _ c'.chart.1)).1.obj) (-1))
    (hf : IsRelatedClass ψ (homClass f) (homClass f'))
    {d d' : ShiftDeformation K (Fin 1 → K) σ}
    (hd : d.IsPushforward (chartClass c a)
      (G.shiftMap (θ.comp (zeroHomologyMap c.map)) (fun _ : Fin 1 => f)
        fun _ => (1 : Fin 1 → K)))
    (hd' : d'.IsPushforward (chartClass c' a)
      (G'.shiftMap (θ.comp (zeroHomologyMap c'.map)) (fun _ : Fin 1 => f')
        fun _ => (1 : Fin 1 → K))) : β 1 d = β 1 d' := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  have := quasicategory_dgPoints Y
  have hcl : edgeClass ((chartEdge e).map (dgPoints.point Y)) ≫ chartClass c' a =
      chartClass c a :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a)
      ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨he.some.map (dgPoints.point Y)⟩))
  have hev : θ.comp (zeroHomologyMap c.map) =
      (θ.comp (zeroHomologyMap c'.map)).comp (zeroHomologyMap ψ) :=
    eq_of_isEvaluationAlong (isEvaluationAlong_chartClass ha c)
      ((congrArg (fun b => dgPoints.IsEvaluationAlong b _) hcl).mp
        (isEvaluationAlong_comp_edge (isEvaluationAlong_chartClass ha c') (chartEdge e) hψ.symm))
  have hd₂ := (congrArg (fun b => d'.IsPushforward b _) hcl).mp
    (isPushforward_comp_edge (chartEdge e) hψ.symm hd')
  have : Algebra.FiniteType k
      (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1) := hft c.chart
  have := Algebra.FiniteType.isNoetherianRing k
    (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1)
  refine (exists_classMap_amplitude G (hqs c.chart)).elim fun n hn => hn.elim fun x hx => ?_
  refine (exists_null_of_isRelatedClass G _ G' _ hx.2.1
    (Amplitude.exists_contraction G x hx.1 hx.2.1 hx.2.2) ψ
    (fun r => (DFunLike.congr_fun hev r).trans (congrArg (θ.comp (zeroHomologyMap c'.map))
      (DFunLike.congr_fun (mapZeroHomology_eq_zeroHomologyMap ψ) r).symm))
    (fun _ : Fin 1 => f) (fun _ => f') (fun _ => hf) fun _ => (1 : Fin 1 → K)).elim fun h hh => ?_
  refine (exists_pathHom_comp_shiftMap G _ G' ψ hev (fun _ : Fin 1 => f) (fun _ => f')
    (fun _ => (1 : Fin 1 → K)) hh.1 hh.2).elim fun H hH => ?_
  exact (hβ.apply_eq_of_rel (rel_of_path hd₂ hd H hH.1 hH.2)).symm

include ha hT hft hqs in
/-- **The singularities over the point are the sections.** -/
theorem exists_linearEquiv_singularityFibre (hw : Nonempty (SmoothChartAt Y w))
    (hβ : IsDeformationPairing β) :
    ∃ Φ : S ≃ₗ[K] chartFunctionals Y w (θ : _ →+* K),
      ∀ s (c : SmoothChartAt Y w)
        (G : FreeGenerators (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1) f
        (d : ShiftDeformation K (Fin 1 → K) σ),
        d.IsPushforward (chartClass c a)
          (G.shiftMap (θ.comp (zeroHomologyMap c.map)) (fun _ : Fin 1 => f)
            fun _ => (1 : Fin 1 → K)) →
          ((Φ s).1 c).1 (homClass f) = β 1 d s 0 := by
  let G (c : SmoothChartAt Y w) :
      FreeGenerators (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1 :=
    (FreeGenerators.nonempty_of_isSemifree (algebraOf ((dgPoints.algebra Y).app _
        c.chart.1)).2).some
  choose Φc hΦc using fun c : SmoothChartAt Y w =>
    haveI : Algebra.FiniteType k
        (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1) := hft c.chart
    exists_linearEquiv_singularityFunctionals (G c) (isEvaluationAlong_chartClass ha c) hT
      (isSmoothPoint_of_mem_smoothPoints c.chart) (hqs c.chart) hβ
  have hmem : ∀ s, (fun c => Φc c s) ∈ chartFunctionals Y w (θ : _ →+* K) := by
    intro s c c' e b g h₁ h₂ ξ ξ' hξ
    have := animatedAlgebras.quasicategory k
    have := Y.property.innerFibration
    have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
    have := quasicategory_dgPoints Y
    have he : Nonempty (Edge.CompStruct (chartEdge e) c'.edge c.edge) :=
      (TwoCells.nonempty_compStruct_iff _ _ _).2
        (((TwoCells.nonempty_compStruct_iff _ _ _).1 h₂).trans
          (((TwoCells.nonempty_compStruct_iff _ _ _).1 h₁).symm.trans
            ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨Edge.CompStruct.compId c.edge⟩)))
    have hψ : (algebraEdge (edgeMap (chartEdge e))).edge =
        (dgPoints.algebra Y).app _ (chartEdge e).edge := by
      have h := (existsUnique_algebraMap ((chartEdge e).map (dgPoints.algebra Y))).choose_spec.1
      first
        | exact h
        | exact congrArg Edge.edge h
    refine (QuotientAddGroup.mk_surjective ξ).elim fun f hf => ?_
    refine (QuotientAddGroup.mk_surjective ξ').elim fun f' hf' => ?_
    refine (exists_isPushforward_shiftMap (G c) (isEvaluationAlong_chartClass ha c)
      (fun _ : Fin 1 => f) fun _ => (1 : Fin 1 → K)).elim fun d hd => ?_
    refine (exists_isPushforward_shiftMap (G c') (isEvaluationAlong_chartClass ha c')
      (fun _ : Fin 1 => f') fun _ => (1 : Fin 1 → K)).elim fun d' hd' => ?_
    have key : (Φc c s).1 ξ = (Φc c' s).1 ξ' :=
      ((congrArg (Φc c s).1 hf).symm.trans (hΦc c s f d hd)).trans
        ((congrArg (fun A : S →ₗ[K] (Fin 1 → K) => A s 0)
          (hβ.apply_eq_of_isRelatedClass ha hft hqs e he hψ (G c) (G c') f f'
            ((congrArg₂ (IsRelatedClass (edgeMap (chartEdge e))) hf hf').mpr hξ) hd hd')).trans
              ((hΦc c' s f' d' hd').symm.trans (congrArg (Φc c' s).1 hf')))
    exact key.symm
  let Φ : S →ₗ[K] chartFunctionals Y w (θ : _ →+* K) :=
    (LinearMap.pi fun c => (Φc c).toLinearMap).codRestrict _ hmem
  have hbij : Function.Bijective Φ := by
    have h₁ := bijective_singularityFibre_chart hT hft hqs (θ : _ →+* K) hw.some
    exact (Function.Bijective.of_comp_iff' h₁ Φ).1 (Φc hw.some).bijective
  refine ⟨LinearEquiv.ofBijective Φ hbij, fun s c G' f d hd => ?_⟩
  rw [shiftMap_eq_shiftMap G' (G c)] at hd
  exact hΦc c s f d hd

variable {K' : CommAlgCat.{u} k} {σ' : Y.points _⦋0⦌} {w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {a' : hoObj w'.1.1 ⟶ hoObj σ'}
  {θ' : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w')).1 →ₐ[k] K'}
  (ha' : dgPoints.IsEvaluationAlong a' θ') (γ : K →ₐ[k] K') (m : hoObj σ ⟶ hoObj σ')
  (hm : ∀ {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {h : hoObj v.1.1 ⟶ hoObj σ}
    {θ₀ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ v)).1 →ₐ[k] K},
    dgPoints.IsEvaluationAlong h θ₀ → dgPoints.IsEvaluationAlong (h ≫ m) (γ.comp θ₀))
/-- The map of `Fin 1 → K` given by a map of fields. -/
abbrev coordinatewiseMap : (Fin 1 → K) →+ (Fin 1 → K') :=
  γ.toLinearMap.toAddMonoidHom.compLeft (Fin 1)

omit [CharZero k] in
/-- The coordinatewise map is semilinear. -/
theorem coordinatewiseMap_smul (t : K) (v : Fin 1 → K) :
    coordinatewiseMap γ (t • v) = γ t • coordinatewiseMap γ v :=
  funext fun i => map_mul γ t (v i)

omit [Module.IsReflexive K S] in
include ha ha' hm in
/-- **Inverse images follow the pairings.** -/
theorem isPullbackFunctional_of_pairing (g : Edge w w')
    (hg : edgeClass (g.map (dgPoints.point Y)) ≫ a' = a ≫ m)
    {A : chartFunctionals Y w (θ : _ →+* K)} {A' : chartFunctionals Y w' (θ' : _ →+* K')}
    (val : ShiftDeformation K (Fin 1 → K) σ → K) (val' : ShiftDeformation K' (Fin 1 → K') σ' → K')
    (hA : ∀ (c : SmoothChartAt Y w)
      (G : FreeGenerators (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1) f
      (d : ShiftDeformation K (Fin 1 → K) σ),
      d.IsPushforward (chartClass c a)
        (G.shiftMap (θ.comp (zeroHomologyMap c.map)) (fun _ : Fin 1 => f)
          fun _ => (1 : Fin 1 → K)) → (A.1 c).1 (homClass f) = val d)
    (hA' : ∀ (c : SmoothChartAt Y w')
      (G : FreeGenerators (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1) f
      (d : ShiftDeformation K' (Fin 1 → K') σ'),
      d.IsPushforward (chartClass c a')
        (G.shiftMap (θ'.comp (zeroHomologyMap c.map)) (fun _ : Fin 1 => f)
          fun _ => (1 : Fin 1 → K')) → (A'.1 c).1 (homClass f) = val' d)
    (hval : ∀ d d', ShiftDeformation.IsPushforward (x := resolvedDGPoint d.point) d'
      (d.map ≫ m) (resolutionProj _ ≫
        shiftNat γ (coordinatewiseMap γ) (coordinatewiseMap_smul γ) 1) → val' d' = γ (val d)) :
    IsChartPullback g (γ : K →+* K') A A' := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  have := quasicategory_dgPoints Y
  refine ⟨fun ψ hψ x => DFunLike.congr_fun (eq_of_isEvaluationAlong (hm ha)
    ((congrArg (fun b => dgPoints.IsEvaluationAlong b _) hg).mp
      (isEvaluationAlong_comp_edge ha' g hψ.symm))) x, fun c d φ hφ ht ξ => ?_⟩
  refine (QuotientAddGroup.mk_surjective ξ).elim fun f hf => ?_
  let c' : SmoothChartAt Y w' := ⟨c.chart, d, φ, hφ⟩
  have hcl : chartClass c a ≫ m = chartClass c' a' :=
    ((Category.assoc _ _ _).trans (congrArg (edgeClass (c.edge.map (dgPoints.point Y)) ≫ ·)
      hg.symm)).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a')
        ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨ht.some.map (dgPoints.point Y)⟩)))
  have hev : γ.comp (θ.comp (zeroHomologyMap c.map)) = θ'.comp (zeroHomologyMap φ) :=
    eq_of_isEvaluationAlong
      ((congrArg (fun b => dgPoints.IsEvaluationAlong b _) hcl).mp
        (hm (isEvaluationAlong_chartClass ha c))) (isEvaluationAlong_chartClass ha' c')
  refine (FreeGenerators.nonempty_of_isSemifree
    (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).2).elim fun G => ?_
  refine (exists_isPushforward_shiftMap G (isEvaluationAlong_chartClass ha c)
    (fun _ : Fin 1 => f) fun _ => (1 : Fin 1 → K)).elim fun D hD => ?_
  refine (exists_isPushforward (x := resolvedDGPoint D.point) (h := D.map ≫ m)
    (V := Fin 1 → K') (resolutionProj _ ≫
      shiftNat γ (coordinatewiseMap γ) (coordinatewiseMap_smul γ) 1)
    ((congrArg (dgPoints.IsEvaluationAlong (D.map ≫ m)) ?_).mpr (hm D.isEvaluation))).elim
      fun D' hD' => ?_
  · exact CommDGAlgCat.zeroHomology_hom_ext fun z =>
      (shiftBase_toZeroHomology _ z).trans ((fst_extensionMap γ (coordinatewiseMap γ)
        (coordinatewiseMap_smul γ) _).trans
          (congrArg γ (shiftBase_toZeroHomology (resolutionProj _) z).symm))
  have hD'' := isPushforward_trans hD m hD'
  rw [hcl, shiftMap_shiftNat, hev] at hD''
  refine ((congrArg (A'.1 c').1 hf).symm.trans ((hA' c' G f D' ?_).trans ((hval D D' hD').trans
    (congrArg γ (hA c G f D hD)).symm))).trans (congrArg (fun z => γ ((A.1 c).1 z)) hf)
  refine Eq.mp ?_ hD''
  exact congrArg (fun v => D'.IsPushforward (chartClass c' a')
      (G.shiftMap (θ'.comp (zeroHomologyMap φ)) (fun _ : Fin 1 => f) v))
    (funext fun _ : Fin 1 => funext fun _ => map_one γ)

end LanglandsSpectral

end
