/-
Fields of linear maps of the fibres as operators of order zero over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.FieldTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Solvable
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Field

/-!
# Fields of linear maps as operators of order zero over an orbifold

A field of linear maps of the fibres of a bundle over an orbifold is smooth if it carries the smooth
sections over the manifold over the orbifold to such sections.  It is not enough to ask this of the
sections over the orbifold, whose values at a singular point are invariant.  A smooth field is
bounded in every order of an operator of Dirac type, and so is its commutator with an operator of
first order if it commutes with the symbol.

## Main definitions

* `FurtherProofs.Orbifold.MetricBundle.IsSmoothField`: smooth fields of linear maps.
* `FurtherProofs.Orbifold.IsFieldTerm`: operators which are smooth fields.
* `FurtherProofs.Orbifold.HasSymbol`: operators of order one with a given parallel symbol.

## Main results

* `FurtherProofs.Orbifold.IsParallelSymbol.exists_field_commutator`,
  `FurtherProofs.Orbifold.HasSymbol.isFieldTerm_commutator`: commutators.
* `FurtherProofs.Orbifold.IsFieldTerm.isBoundedTerm`: fields have order zero.
* `FurtherProofs.Orbifold.QuaternionBundle.hasSymbol_hessian`: the extended Hessian.
-/

open Set Module Manifold Filter
open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Manifold

open InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {n : ℕ}
  {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {γ : Fin n → V →L[ℝ] V} {Y : M → V →ₗ[ℝ] V}
  (hY : ∀ w, F.IsSmooth w → F.IsSmooth fun x => Y x (w x))
include hY

/-- The derivative of a smooth field of linear maps along a vector of the frame. -/
private theorem exists_deriv_field (i : Fin n) : ∃ Z : M → V →ₗ[ℝ] V, ∀ w, F.IsSmooth w → ∀ x,
    F.deriv i (fun y => Y y (w y)) x = Y x (F.deriv i w x) + Z x (w x) := by
  let A (x y : M) : V →L[ℝ] V := ((F.turn (T.index x) y).toLinearEquiv.toLinearMap ∘ₗ Y y ∘ₗ
    (F.turn (T.index x) y).symm.toLinearEquiv.toLinearMap).toContinuousLinearMap
  have hA (x : M) : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] V) ∞ (A x) x := contMDiffAt_clm_of_apply fun v =>
    (MetricBundle.contMDiffOn_turn_comp hY (T.index x) v).contMDiffAt
      ((T.isOpen_source _).mem_nhds (T.mem_source_index x))
  refine ⟨fun x => (F.turn (T.index x) x).symm.toLinearEquiv.toLinearMap ∘ₗ
    ((frameDeriv T.frame i (A x) x : V →L[ℝ] V).toLinearMap + F.form (T.index x) i x ∘ₗ
      (A x x).toLinearMap - (A x x).toLinearMap ∘ₗ F.form (T.index x) i x) ∘ₗ
        (F.turn (T.index x) x).toLinearEquiv.toLinearMap, fun w hw x => ?_⟩
  set k := T.index x
  have hk : x ∈ T.source k := T.mem_source_index x
  have h1 (y : M) (v : V) : F.turn k y (Y y v) = A x y (F.turn k y v) := by
    change _ = F.turn k y (Y y ((F.turn k y).symm (F.turn k y v)))
    rw [LinearIsometryEquiv.symm_apply_apply]
  have h2 : F.read k (fun y => Y y (w y)) = fun y => A x y (F.read k w y) := funext fun y => h1 y _
  have h3 := frameDeriv_fun_bilin T.frame i (ContinuousLinearMap.id ℝ (V →L[ℝ] V))
    ((hA x).mdifferentiableAt (by simp)) ((hw.contMDiffAt hk).mdifferentiableAt (by simp))
  refine (F.turn k x).injective ?_
  rw [MetricBundle.turn_deriv hk ((hY w hw).isDiffAt x), map_add, h1,
    MetricBundle.turn_deriv hk (hw.isDiffAt x), h2]
  simp only [ContinuousLinearMap.id_apply] at h3
  rw [h3]
  have h4 : F.turn k x (((F.turn k x).symm.toLinearEquiv.toLinearMap ∘ₗ
    ((frameDeriv T.frame i (A x) x : V →L[ℝ] V).toLinearMap + F.form k i x ∘ₗ
      (A x x).toLinearMap - (A x x).toLinearMap ∘ₗ F.form k i x) ∘ₗ
        (F.turn k x).toLinearEquiv.toLinearMap) (w x)) =
      frameDeriv T.frame i (A x) x (F.read k w x) + F.form k i x (A x x (F.read k w x)) -
        A x x (F.form k i x (F.read k w x)) := LinearIsometryEquiv.apply_symm_apply _ _
  rw [h4, map_add]
  abel

/-- **A smooth field of linear maps which commutes with a parallel symbol** commutes with the
operator up to a smooth field. -/
theorem InstantonKnot.IsParallelSymbol.exists_field_commutator (h : IsParallelSymbol F F γ)
    (hγ : ∀ i x p, Y x (γ i p) = γ i (Y x p)) : ∃ Z : M → V →ₗ[ℝ] V,
      (∀ w, F.IsSmooth w → F.IsSmooth fun x => Z x (w x)) ∧ ∀ w, F.IsSmooth w → ∀ x,
        ∑ i, γ i (F.deriv i (fun y => Y y (w y)) x) =
          Y x (∑ i, γ i (F.deriv i w x)) + Z x (w x) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  choose Z hZ using exists_deriv_field hY
  have h1 (w : M → V) (hw : F.IsSmooth w) (x : M) :
      ∑ i, γ i (F.deriv i (fun y => Y y (w y)) x) =
        Y x (∑ i, γ i (F.deriv i w x)) + (∑ i, (γ i).toLinearMap ∘ₗ Z i x) (w x) := by
    simp only [hZ _ w hw x, map_add, map_sum, hγ, Finset.sum_add_distrib, LinearMap.sum_apply]
    rfl
  have h2 (w : M → V) (hw : F.IsSmooth w) : F.IsSmooth fun x => ∑ i, γ i (F.deriv i w x) :=
    (congrArg F.IsSmooth (funext fun x => symbolMap_apply γ (F.gradient w x))).mp
      ((isParallelSymbol_iff.1 h).isSmooth (MetricBundle.isSmooth_gradient hw))
  refine ⟨_, fun w hw => ?_, h1⟩
  have h3 := (h2 _ (hY w hw)).sub (hY _ (h2 w hw))
  exact (congrArg F.IsSmooth (funext fun x => sub_eq_iff_eq_add'.2 (h1 w hw x))).mp h3

/-- Smooth fields of linear maps over the cylinder. -/
private theorem isSmooth_field_cylinder {w : ℝ × M → V}
    (hw : F.cylinder.IsSmooth w) : F.cylinder.IsSmooth fun p => Y p.2 (w p) := by
  refine MetricBundle.isSmooth_iff.2 fun p => ?_
  set k := T.index p.2
  have hk : p.2 ∈ T.source k := T.mem_source_index p.2
  refine (MetricBundle.isSmoothAt_iff (F := F.cylinder) (k := k) hk).2 ?_
  let A (x : M) : V →L[ℝ] V := ((F.turn k x).toLinearEquiv.toLinearMap ∘ₗ Y x ∘ₗ
    (F.turn k x).symm.toLinearEquiv.toLinearMap).toContinuousLinearMap
  have hA : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] V) ∞ A p.2 := contMDiffAt_clm_of_apply fun v =>
    (MetricBundle.contMDiffOn_turn_comp hY k v).contMDiffAt ((T.isOpen_source k).mem_nhds hk)
  refine ((hA.comp p contMDiffAt_snd).clm_apply ((MetricBundle.isSmoothAt_iff (F := F.cylinder)
    (k := k) hk).1 (hw.isSmoothAt p))).congr_of_eventuallyEq (.of_forall fun q => ?_)
  exact congrArg (fun v => F.turn k q.2 (Y q.2 v)) ((F.turn k q.2).symm_apply_apply _).symm

end Manifold

namespace Orbifold

open InstantonKnot (IsBoundedTerm hessianSymbol imaginary pairsIn valuesIn)
open InstantonKnot.QuaternionBundle (hessianSymbol_mem imaginaryBracket turn_imaginaryBracket)
open OrbifoldSpace

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
  {Y Z : X → V →ₗ[ℝ] V}

namespace MetricBundle

/-- The field `Y` of linear maps of the fibres is smooth: it carries smooth sections over the
manifold to smooth sections. -/
def IsSmoothField (F : MetricBundle T V) (Y : X → V →ₗ[ℝ] V) : Prop :=
  ∀ w, F.cover.IsSmooth w → F.cover.IsSmooth fun u => Y (proj u) (w u)

namespace IsSmoothField

/-- Smooth fields carry smooth sections to smooth sections. -/
theorem isSmooth (hY : F.IsSmoothField Y) {f : X → V} (hf : F.IsSmooth f) :
    F.IsSmooth fun x => Y x (f x) :=
  hY _ hf

theorem add [FiniteDimensional ℝ V] (hY : F.IsSmoothField Y) (hZ : F.IsSmoothField Z) :
    F.IsSmoothField fun x => Y x + Z x := fun w hw => (hY w hw).add (hZ w hw)

theorem const_smul [FiniteDimensional ℝ V] (hY : F.IsSmoothField Y) (c : ℝ) :
    F.IsSmoothField fun x => c • Y x := fun w hw => (hY w hw).const_smul c

theorem comp (hY : F.IsSmoothField Y) (hZ : F.IsSmoothField Z) :
    F.IsSmoothField fun x => Y x ∘ₗ Z x := fun w hw => hY _ (hZ w hw)

variable [FiniteDimensional ℝ V]

/-- Smooth fields in the gauges. -/
theorem contMDiffOn_turn (hY : F.IsSmoothField Y) (k : T.cover.Index) (p : V) :
    ContMDiffOn I 𝓘(ℝ, V) ∞
      (fun u => F.cover.turn k u (Y (proj u) ((F.cover.turn k u).symm p))) (T.cover.source k) :=
  InstantonKnot.MetricBundle.contMDiffOn_turn_comp hY k p

/-- Smooth fields over the cylinder. -/
theorem cylinder (hY : F.IsSmoothField Y) : F.cylinder.IsSmoothField fun p => Y p.2 :=
  fun _ hw => isSmooth_field_cylinder hY hw

end IsSmoothField

variable [FiniteDimensional ℝ V] [I.Boundaryless] [T2Space X]

/-- A smooth field over the manifold which carries sections over the orbifold to functions on the
orbifold is a field over the orbifold. -/
private theorem eq_field_lift {Z : Cover I X → V →ₗ[ℝ] V}
    (hZ : ∀ w, F.cover.IsSmooth w → F.cover.IsSmooth fun u => Z u (w u))
    (h : ∀ f, F.IsSmooth f → ∃ g : X → V, ∀ u, Z u (f (proj u)) = g (proj u)) (u : Cover I X) :
    Z (lift (proj u)) = Z u := by
  have h1 {v : Cover I X} (hv : v ∈ regular) {m : Move I X} (hm : v ∈ (move m).source) :
      Z (move m v) = Z v := LinearMap.ext fun p => by
    have hk := T.cover.mem_source_index v
    obtain ⟨f, hf, h2⟩ := F.exists_read_eventuallyEq hv hk (F.cover.turn _ v p)
    obtain ⟨g, hg⟩ := h f hf
    have h3 : f (proj v) = p := (F.cover.turn _ v).injective h2.self_of_nhds
    have h4 := hg (move m v)
    rw [proj_move m hm, ← hg v, h3] at h4
    exact h4
  set l : Cover I X := lift (proj u)
  have hm := isMatched_base u
  set k := T.cover.index l
  have hk : l ∈ T.cover.source k := T.cover.mem_source_index l
  have hk' := T.mem_source_carry hm.1 hk
  have hc := (move (base u)).continuousAt hm.1
  refine LinearMap.ext fun p => (F.cover.turn k l).injective ?_
  have h2 := eq_of_eventually_regular (I := I) (X := X) (u := l)
    (f := fun v => F.cover.turn k v (Z v ((F.cover.turn k v).symm (F.cover.turn k l p))))
    (g := fun v => F.cover.turn (T.carry (base u) k) (move (base u) v) (Z (move (base u) v)
      ((F.cover.turn (T.carry (base u) k) (move (base u) v)).symm (F.cover.turn k l p))))
    ((InstantonKnot.MetricBundle.contMDiffOn_turn_comp hZ k _).continuousOn.continuousAt
      ((T.cover.isOpen_source k).mem_nhds hk))
    (ContinuousAt.comp (f := move (base u)) ((InstantonKnot.MetricBundle.contMDiffOn_turn_comp hZ
      (T.carry (base u) k) _).continuousOn.continuousAt
        ((T.cover.isOpen_source _).mem_nhds hk')) hc) ?_
  · have h3 : move (base u) l = u := move_base u
    beta_reduce at h2
    rw [F.turn_carry hm hk, h3, LinearIsometryEquiv.symm_apply_apply] at h2
    exact h2
  · filter_upwards [((move (base u)).open_source.inter (T.cover.isOpen_source k)).mem_nhds
      ⟨hm.1, hk⟩] with v hv hr
    rw [h1 hr hv.1, F.turn_carry ⟨hv.1, .inl hr⟩ hv.2]

end MetricBundle

variable [FiniteDimensional ℝ V] [I.Boundaryless] {γ : Fin n → V →L[ℝ] V}

/-- **A smooth field of linear maps which commutes with a parallel symbol** commutes with the
operator up to a smooth field. -/
theorem IsParallelSymbol.exists_field_commutator [T2Space X] (h : IsParallelSymbol F F γ)
    (hY : F.IsSmoothField Y) (hγ : ∀ i x p, Y x (γ i p) = γ i (Y x p)) :
    ∃ Z, F.IsSmoothField Z ∧ ∀ f, F.IsSmooth f → ∀ x,
      ∑ i, γ i (F.deriv i (fun y => Y y (f y)) x) =
        Y x (∑ i, γ i (F.deriv i f x)) + Z x (f x) := by
  obtain ⟨Z, hZ, h1⟩ := InstantonKnot.IsParallelSymbol.exists_field_commutator
    (F := F.cover) hY h fun i u p => hγ i (proj u) p
  have h2 (f : X → V) (hf : F.IsSmooth f) (u : Cover I X) : Z u (f (proj u)) =
      ∑ i, γ i (F.deriv i (fun y => Y y (f y)) (proj u)) -
        Y (proj u) (∑ i, γ i (F.deriv i f (proj u))) := by
    refine eq_sub_iff_add_eq'.2 (Eq.trans ?_ ((h1 _ hf u).symm.trans ?_))
    · exact congrArg (fun a => Y (proj u) (∑ i, γ i (a i)) + _)
        (funext fun i => congrFun (hf.deriv_comp_proj i) u)
    · exact congrArg (fun a => ∑ i, γ i (a i))
        (funext fun i => (congrFun ((hY.isSmooth hf).deriv_comp_proj i) u).symm)
  have h3 := MetricBundle.eq_field_lift hZ fun f hf => ⟨fun x =>
    ∑ i, γ i (F.deriv i (fun y => Y y (f y)) x) - Y x (∑ i, γ i (F.deriv i f x)), h2 f hf⟩
  refine ⟨fun x => Z (lift x), fun w hw => ?_, fun f hf x => ?_⟩
  · exact (congrArg F.cover.IsSmooth (funext fun u =>
      congrArg (fun L : V →ₗ[ℝ] V => L (w u)) (h3 u).symm)).mp (hZ w hw)
  · have h4 := h2 f hf (lift x)
    rw [proj_lift] at h4
    rw [h4, add_sub_cancel]

variable [MeasurableSpace E] [BorelSpace E] [CompactSpace X] {K D : End ℝ (SmoothSection F)}

/-- The operator is a smooth field of linear maps of the fibres. -/
def IsFieldTerm (K : End ℝ (SmoothSection F)) : Prop :=
  ∃ Y, F.IsSmoothField Y ∧ ∀ u x, K u x = Y x (u x)

variable (F) in
/-- The operator `D` has order one with the parallel symbol `σ`. -/
def HasSymbol (σ : Fin n → V →L[ℝ] V) (D : End ℝ (SmoothSection F)) : Prop :=
  IsParallelSymbol F F σ ∧ ∃ Z, F.IsSmoothField Z ∧
    ∀ u x, D u x = ∑ i, σ i (F.deriv i u x) + Z x (u x)

/-- An operator with a parallel symbol. -/
theorem IsParallelSymbol.hasSymbol_operator (h : IsParallelSymbol F F γ) :
    HasSymbol F γ h.operator :=
  ⟨h, 0, fun _ _ => InstantonKnot.MetricBundle.isSmooth_zero, fun u x =>
    (h.operator_apply u x).trans (add_zero _).symm⟩

section Terms

variable [T2Space X]

/-- **Commutators** of an operator of order one with a field which commutes with its symbol. -/
theorem HasSymbol.isFieldTerm_commutator (hD : HasSymbol F γ D) (hY : F.IsSmoothField Y)
    (hK : ∀ u x, K u x = Y x (u x)) (hγ : ∀ i x p, Y x (γ i p) = γ i (Y x p)) :
    IsFieldTerm (D ∘ₗ K - K ∘ₗ D) := by
  obtain ⟨h, Z, hZ, h1⟩ := hD
  obtain ⟨W, hW, h2⟩ := h.exists_field_commutator hY hγ
  refine ⟨fun x => W x + (Z x ∘ₗ Y x + (-1 : ℝ) • Y x ∘ₗ Z x),
    hW.add ((hZ.comp hY).add ((hY.comp hZ).const_smul _)), fun u x => ?_⟩
  have e : (K u : X → V) = fun y => Y y (u y) := funext (hK u)
  have h3 : (D ∘ₗ K - K ∘ₗ D) u x = D (K u) x - K (D u) x := rfl
  rw [h3, h1, hK u, hK (D u), h1, e, h2 u u.isSmooth, map_add]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  module

/-- **Fields of linear maps** are bounded in every order of an operator of Dirac type. -/
theorem IsFieldTerm.isBoundedTerm {ι : Type*} [Fintype ι] {bas : Basis ι ℝ E} {a b}
    (h : F.readings.IsDirac bas D a b) (hK : IsFieldTerm K) :
    IsBoundedTerm h.solvableOperator K := by
  obtain ⟨Y, hY, h1⟩ := hK
  have key (m : ℕ) : h.solvableOperator.IsScaleBounded m m K := by
    refine h.isScaleBounded_of_zeroOrder K (β := fun c y => LinearMap.toContinuousLinearMap
      ((F.cover.turn (T.cover.index (lift (c : X)))
        ((chart I (c : X)).symm y)).toLinearEquiv.toLinearMap ∘ₗ
          Y (proj ((chart I (c : X)).symm y)) ∘ₗ (F.cover.turn (T.cover.index (lift (c : X)))
            ((chart I (c : X)).symm y)).symm.toLinearEquiv.toLinearMap))
      (fun c => contDiffOn_clm_apply.2 fun p => ?_) (fun c u y hy => ?_) m
    · exact ((hY.contMDiffOn_turn (T.cover.index (lift (c : X))) p).comp
        ((contMDiffOn_extChartAt_symm _).mono inter_subset_left) fun y hy =>
          T.window_subset_gauge c hy.2).contDiffOn
    · refine (congrArg (F.cover.turn _ _) (h1 u _)).trans
        (congrArg (fun p => F.cover.turn _ _ (Y _ p)) ?_)
      exact ((F.cover.turn _ _).symm_apply_apply _).symm
  exact ⟨key 0, 0, fun m _ => key m⟩

end Terms

/-- **The symbol of the extended Hessian.** -/
theorem QuaternionBundle.hasSymbol_hessian {T : MetricFrame I X 3} {F : QuaternionBundle T}
    {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.forms.IsSmooth A) :
    HasSymbol F.imaginaryPairs (fun i => (hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i))
      (F.hessian hA) := by
  refine ⟨F.isParallelSymbol_imaginaryPairs, fun x => imaginaryBracket (A x), fun w hw k => ?_,
    fun u x => Subtype.ext ?_⟩
  · have h : ContMDiffOn I 𝓘(ℝ, pairsIn imaginary (valuesIn 3 imaginary)) ∞
        (fun v => imaginaryBracket.toContinuousBilinearMap (F.forms.cover.read k (A ∘ proj) v)
          (F.imaginaryPairs.cover.read k w v)) (T.cover.source k) :=
      ((ContinuousLinearMap.contMDiff _).comp_contMDiffOn (hA k)).clm_apply (hw k)
    exact h.congr fun v hv => turn_imaginaryBracket (F := F.onCover) hv _ _
  · refine (coe_hessian hA u x).trans (congrArg (· + _) (Eq.symm ?_))
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (InstantonKnot.hessianMap i) (MetricBundle.coe_deriv_restrict _ i u x)

end Orbifold

end FurtherProofs
