/-
Paths of pairs which are placed on the ends of a cobordism of singular instanton homology.
-/
import Canon.Lemmas.FurtherProofs.Excision.CobordismSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.PlacedValues
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FormFamilies
import Canon.Lemmas.FurtherProofs.SingularSigns.CobordismTime
import Canon.Lemmas.FurtherProofs.SingularSigns.PlacedPaths

/-!
# Pairs which are placed on the ends

A path of pairs on the line which is moved far out on an end of a cobordism with data of singular
instanton homology is a smooth pair of a section and a self-dual two-form on the cobordism.  Over
the orbifold with its ends, with an exponential weight, it is a one-form over the cylinder over the
end which is moved out and cut off where the end begins.

## Main definition

* `FarTopology.Excision.CobordismData.placedPath`: the paths on the two ends.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.orderSize_eq_zero`: sections which vanish off
  an end.
* `FarTopology.Excision.CobordismData.exists_placed_eq`: the pair on the cobordism.
* `FarTopology.Excision.CobordismData.isPlaced_readValue`: **the pair over the orbifold.**
-/

open scoped Manifold ContDiff Topology Quaternion
open Set InstantonWeb
open GaugeAnalysis (pairForms)
open GaugeAnalysis.WebProductCylinder (IsSmoothPath)
open FurtherProofs.InstantonKnot (consForm)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldEnds.Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {κ : Type*} {g : BifoldMetric A} {P : BifoldBundle A}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ} [LindelofSpace W] [T2Space W] {D : BifoldEnds g P N ε ρ}
  {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} (m : D.Model ho hA S δ)

/-- The end of the orbifold in that of the bifold. -/
theorem mem_target_iff (hδ : 0 ≤ δ) (e : κ) {p : ℝ × (N e).Slice} (hp : ρ e < ε e * p.1) :
    (D.isPiece e).map p ∈ (m.ends.endAt e).map.target ↔ ρ e + δ < ε e * p.1 := by
  constructor
  · intro h
    have h1 := ((m.ends.endAt e).mem_source_map _).1 ((m.ends.endAt e).map.map_target h)
    have h2 := ((m.ends.endAt e).map.right_inv h).symm.trans (m.map_eq e _ h1)
    set q := (m.ends.endAt e).map.symm ((D.isPiece e).map p)
    have h3 := D.sign_mul_time δ e q.1
    have h4 : p = (D.time δ e q.1, q.2) := (D.isPiece e).injOn ⟨hp, mem_univ _⟩
      ⟨show ρ e < ε e * D.time δ e q.1 by linarith, mem_univ q.2⟩ h2
    rw [show p.1 = D.time δ e q.1 from congrArg Prod.fst h4, h3]
    linarith
  · intro h
    obtain ⟨t, ht, h1⟩ := D.exists_time_eq δ e p.1
    have h2 : 0 < ε e * t := by linarith
    have h3 := m.map_eq e (t, p.2) h2
    rw [ht] at h3
    exact Eq.mp (congrArg (· ∈ (m.ends.endAt e).map.target) h3) ((m.ends.endAt e).map.map_source
      (((m.ends.endAt e).mem_source_map _).2 h2))

/-- A point off an end is a limit of inner points of the complement. -/
private theorem compl_target_subset (hδ : 0 < δ) (e : κ) : (m.ends.endAt e).map.targetᶜ ⊆
    closure (interior (m.ends.endAt e).map.targetᶜ) := by
  intro x hx
  by_cases hx' : x ∈ closure (m.ends.endAt e).map.target
  · have h1 : (m.ends.endAt e).map.target ⊆ D.collar e '' {p | ρ e + δ ≤ ε e * p.1} := by
      intro y hy
      have h1 := ((m.ends.endAt e).mem_source_map _).1 ((m.ends.endAt e).map.map_target hy)
      have h2 := D.sign_mul_time δ e ((m.ends.endAt e).map.symm y).1
      exact ⟨_, show ρ e + δ ≤ _ by linarith, (m.map_eq e _ h1).symm.trans
        ((m.ends.endAt e).map.right_inv hy)⟩
    obtain ⟨p, hp, rfl⟩ := closure_minimal h1 (D.isClosed e (by linarith)) hx'
    have hps : ρ e < ε e * p.1 := (lt_add_of_pos_right _ hδ).trans_le hp
    have hp' : ε e * p.1 = ρ e + δ :=
      le_antisymm (not_lt.1 fun h => hx ((m.mem_target_iff hδ.le e hps).2 h)) hp
    let f (s : ℝ) : Bifold A := (D.isPiece e).map (ε e * s, p.2)
    have h2 (s : ℝ) : ε e * (ε e * s) = s := by rw [← mul_assoc, D.sign_mul_self, one_mul]
    have h3 : f (ρ e + δ) = D.collar e p := by
      show (D.isPiece e).map (ε e * (ρ e + δ), p.2) = _
      rw [← hp', h2]
      rfl
    have h4 : ContinuousAt f (ρ e + δ) := by
      refine ContinuousAt.comp (g := (D.isPiece e).map) (f := fun s : ℝ => (ε e * s, p.2))
        ((D.isPiece e).map.continuousAt ⟨?_, mem_univ _⟩) (by fun_prop)
      show ρ e < ε e * (ε e * (ρ e + δ))
      linarith [h2 (ρ e + δ)]
    have h5 : ρ e + δ ∈ closure (Ioo (ρ e) (ρ e + δ)) := by
      rw [closure_Ioo (by linarith)]
      exact right_mem_Icc.2 (by linarith)
    rw [← h3]
    refine closure_mono ?_ (h4.continuousWithinAt.mem_closure_image h5)
    refine Subset.trans (b := (D.isPiece e).map ''
      {q : ℝ × (N e).Slice | ρ e < ε e * q.1 ∧ ε e * q.1 < ρ e + δ}) ?_ (interior_maximal ?_ ?_)
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨(ε e * s, p.2), ⟨(h2 s).symm ▸ hs.1, (h2 s).symm ▸ hs.2⟩, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩ h
      exact hq.2.not_gt ((m.mem_target_iff hδ.le e hq.1).1 h)
    · exact (D.isPiece e).map.isOpen_image_of_subset_source
        ((isOpen_lt continuous_const (continuous_const.mul continuous_fst)).inter
          (isOpen_lt (continuous_const.mul continuous_fst) continuous_const))
            fun q hq => ⟨hq.1, mem_univ _⟩
  · rw [interior_compl]
    exact subset_closure hx'

/-- **A section which vanishes off an end** vanishes there with all derivatives. -/
theorem orderSize_eq_zero (hδ : 0 < δ) {e : κ} {y : Bifold A → FormSpace}
    (hy : m.bundle.values.IsSmooth y) (h0 : ∀ x ∉ (m.ends.endAt e).map.target, y x = 0) (j : ℕ)
    {x : Bifold A} (hx : x ∉ (m.ends.endAt e).map.target) :
    m.bundle.values.orderSize j y x = 0 := by
  refine closure_minimal (s := interior (m.ends.endAt e).map.targetᶜ)
    (t := {x | m.bundle.values.orderSize j y x = 0}) (fun z hz => ?_)
    (isClosed_eq (hy.continuous_orderSize j) continuous_const) (m.compl_target_subset hδ e hx)
  refine MetricBundle.orderSize_eq_zero_of_notMem_tsupport j (notMem_tsupport_iff_eventuallyEq.2 ?_)
  filter_upwards [isOpen_interior.mem_nhds hz] with w hw using h0 w (interior_subset hw)

/-- Sections and self-dual two-forms on the ends of the orbifold, with the opposite section and half
of the two-form. -/
theorem readValue_neg_map (v : SelfDualPair g P) (e : κ) {p : ℝ × (N e).Slice}
    (hp : 0 < ε e * p.1) :
    m.readValue (-v.1.1, (2 : ℝ)⁻¹ • v.1.2) ((m.ends.endAt e).map p) =
      consForm 3 ℍ[ℝ] (WithLp.toLp 2
        (toSection (fun i x => v.1.1 (D.index e i) (timeCons (D.time δ e p.1) x)) p.2,
          toForm (N e).metric (N e).convex_domain
            (timeContraction (D.index e) v.1.2 (D.time δ e p.1)) p.2)) := by
  refine (m.readValue_map (v := (-v.1.1, (2 : ℝ)⁻¹ • v.1.2)) (isZeroForm_neg v.2.1)
    ((2 : ℝ)⁻¹ • v).2.2.1 ((2 : ℝ)⁻¹ • v).2.2.2 e hp).trans ?_
  refine congrArg (fun q => consForm 3 ℍ[ℝ] (WithLp.toLp 2 q)) (Prod.ext ?_ ?_)
  · exact (congrArg (-·) (congrFun (toSection_neg _) _)).trans (neg_neg _)
  · exact congrArg (fun b => toForm (N e).metric (N e).convex_domain b p.2)
      (funext fun i => funext₂ fun x μ => smul_inv_smul₀ (two_ne_zero' ℝ) _)

end FurtherProofs.Orbifold.Official.BifoldEnds.Model

namespace FarTopology.Excision.CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  (E : CobordismData a b left right S₄ w₄ φ₄) [Nonempty X.Y] [Nonempty X'.Y]
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ w₄}

private theorem zero_smul_pair {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Set M} {A : BifoldAtlas 3 (𝓡 3) M K}
    (v : FramePair A) : (0 : ℝ) • v = 0 :=
  Prod.ext (funext₂ fun _ _ => FlatModel.zero_smul_end _)
    (funext₂ fun _ _ => funext fun _ => FlatModel.zero_smul_end _)

private theorem consForm_smul {N : BifoldSlice} (t : ℝ) (v : FramePair N.atlas) (x : N.Slice) :
    consForm 3 ℍ[ℝ] (WithLp.toLp 2 (toSection (t • v).1 x,
      toForm N.metric N.convex_domain (t • v).2 x)) =
        t • consForm 3 ℍ[ℝ] (WithLp.toLp 2 (toSection v.1 x,
          toForm N.metric N.convex_domain v.2 x)) := by
  rw [Prod.smul_fst, Prod.smul_snd, toSection_smul, toForm_smul, ← map_smul]
  rfl

/-- The paths on the two ends if the path `v` on the line is moved by `T` in the direction of the
end `e` and cut off there at the distance `2`: on the other end there is none. -/
def placedPath (e : Fin 1 ⊕ Fin 1) (T : ℝ) (v : PairPaths (E.slices α β e).atlas) :
    ∀ e, PairPaths (E.slices α β e).atlas :=
  Function.update 0 e fun t =>
    Real.smoothTransition (Sum.elim (fun _ => -1) (fun _ => 1) e * t - 2) •
      v (t - Sum.elim (fun _ => -1) (fun _ => 1) e * T)

theorem placedPath_self (e : Fin 1 ⊕ Fin 1) (T : ℝ) (v : PairPaths (E.slices α β e).atlas) (t : ℝ) :
    E.placedPath e T v e t =
      Real.smoothTransition (Sum.elim (fun _ => -1) (fun _ => 1) e * t - 2) •
        v (t - Sum.elim (fun _ => -1) (fun _ => 1) e * T) := by
  rw [placedPath, Function.update_self]

theorem placedPath_of_ne {e e' : Fin 1 ⊕ Fin 1} (h : e' ≠ e) (T : ℝ)
    (v : PairPaths (E.slices α β e).atlas) : E.placedPath e T v e' = 0 :=
  Function.update_of_ne h _ _

/-- Placed paths by the paths on the two ends. -/
private theorem placed_eq (e : Fin 1 ⊕ Fin 1) (T : ℝ) (v : PairPaths (E.slices α β e).atlas) :
    E.placed α β c e T v = endsForm E.leftEnd E.rightEnd c.bundle (E.placedPath e T v (.inl 0))
      (E.placedPath e T v (.inr 0)) := by
  rcases e with i | i <;> obtain rfl := Subsingleton.elim i 0
  · refine congrArg₂ (endsForm E.leftEnd E.rightEnd c.bundle) (funext fun t => ?_)
      (E.placedPath_of_ne Sum.inr_ne_inl T v).symm
    rw [placedPath_self]
    show Real.smoothTransition (-t - 2) • v (t + T) =
      Real.smoothTransition (-1 * t - 2) • v (t - -1 * T)
    rw [neg_one_mul, neg_one_mul, sub_neg_eq_add]
  · refine congrArg₂ (endsForm E.leftEnd E.rightEnd c.bundle)
      (E.placedPath_of_ne Sum.inl_ne_inr T v).symm (funext fun t => ?_)
    rw [placedPath_self]
    show Real.smoothTransition (t - 2) • v (t - T) =
      Real.smoothTransition (1 * t - 2) • v (t - 1 * T)
    rw [one_mul, one_mul]

private theorem isSmoothPath_placedPath {e : Fin 1 ⊕ Fin 1} (T : ℝ)
    {v : PairPaths (E.slices α β e).atlas}
    (hv : v ∈ orientingSections (E.slices α β e).bundle) (e' : Fin 1 ⊕ Fin 1) :
    IsSmoothPath univ (E.placedPath e T v e') := by
  by_cases h : e' = e
  · subst h
    intro i
    have h2 : ContDiff ℝ ∞ fun p : ℝ × Coord 3 =>
        Real.smoothTransition (Sum.elim (fun _ => -1) (fun _ => 1) e' * p.1 - 2) :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
    have h3 : ContDiff ℝ ∞ fun p : ℝ × Coord 3 =>
        (p.1 - Sum.elim (fun _ => -1) (fun _ => 1) e' * T, p.2) :=
      (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
    have h4 : MapsTo (fun p : ℝ × Coord 3 =>
        (p.1 - Sum.elim (fun _ => -1) (fun _ => 1) e' * T, p.2))
          (univ ×ˢ (E.slices α β e').atlas.domain i) (univ ×ˢ (E.slices α β e').atlas.domain i) :=
      fun p hp => ⟨trivial, hp.2⟩
    simp only [placedPath_self]
    exact ⟨h2.contDiffOn.smul (((hv.2.1 i).1).comp h3.contDiffOn h4),
      fun μ => h2.contDiffOn.smul (((hv.2.1 i).2 μ).comp h3.contDiffOn h4)⟩
  · rw [E.placedPath_of_ne h]
    exact fun i => ⟨contDiffOn_const, fun μ => contDiffOn_const⟩

private theorem placedPath_mem_pairForms {e : Fin 1 ⊕ Fin 1} (T : ℝ)
    {v : PairPaths (E.slices α β e).atlas}
    (hv : v ∈ orientingSections (E.slices α β e).bundle) (e' : Fin 1 ⊕ Fin 1) (t : ℝ) :
    E.placedPath e T v e' t ∈ pairForms (E.slices α β e').bundle := by
  by_cases h : e' = e
  · subst h
    rw [placedPath_self]
    exact Submodule.smul_mem _ _ (hv.1 _)
  · rw [E.placedPath_of_ne h]
    exact zero_mem _

variable (hα : E.leftEnd.IsAsymptotic c α (Iic (-2))) (hβ : E.rightEnd.IsAsymptotic c β (Ici 2))
include hα hβ

/-- **Paths of pairs on the two ends** which are zero at the first times are the values of a pair
on the cobordism. -/
theorem exists_endsForm_eq {u : ∀ e, PairPaths (E.slices α β e).atlas}
    (hu : ∀ e t, (E.slices α β e).bundle.IsZeroForm (u e t).1 ∧
      (E.slices α β e).bundle.IsOneForm (u e t).2) (hus : ∀ e, IsSmoothPath univ (u e))
    (h0 : ∀ e t, Sum.elim (fun _ => -1) (fun _ => 1) e * t < 1 + 1 → u e t = 0) :
    ∃ v : SelfDualPair E.metric c.bundle,
      endsForm E.leftEnd E.rightEnd c.bundle (u (.inl 0)) (u (.inr 0)) = v ∧
      (∀ i, ∀ x ∈ E.atlas.domain i, (∀ e (p : ℝ × (E.slices α β e).Space),
        1 < Sum.elim (fun _ => -1) (fun _ => 1) e * p.1 → (E.bifoldEnds hα hβ).collar e p =
          E.atlas.chart i x → u e p.1 = 0) → v.1.1 i x = 0 ∧ v.1.2 i x = 0) ∧
      ∀ e t, 1 < Sum.elim (fun _ => -1) (fun _ => 1) e * t →
        (fun i x => v.1.1 ((E.bifoldEnds hα hβ).index e i) (timeCons t x)) = (u e t).1 ∧
        timeContraction ((E.bifoldEnds hα hβ).index e) v.1.2 t = (u e t).2 := by
  have := (E.bifoldEnds hα hβ).sigmaCompactSpace
  obtain ⟨v, hv, hv0, hve⟩ := (E.bifoldEnds hα hβ).exists_slices_eq E.isOriented E.isConvex
    c.isConnection one_pos hu hus h0
  refine ⟨⟨v, hv⟩, EndsFormUnique.endsForm_eq E.isEndPair.1 ⟨hv.1, hv.2.1, hv.2.2,
    fun i z hz hi hi' => hv0 i z hz fun e p hp h => absurd h ?_, fun i t ht x hx => ?_,
      fun i t ht x hx => ?_⟩, hv0, hve⟩
  · rcases e with j | j
    · exact fun h => hi ⟨p, ⟨show p.1 < -1 by linarith [show 1 < -1 * p.1 from hp], trivial⟩, h⟩
    · exact fun h => hi' ⟨p, ⟨show 1 < p.1 by linarith [show 1 < 1 * p.1 from hp], trivial⟩, h⟩
  · have h1 := hve (.inl 0) t (show 1 < -1 * t by linarith)
    exact ⟨congrFun (congrFun h1.1 i) x, congrFun (congrFun h1.2 i) x⟩
  · have h1 := hve (.inr 0) t (show 1 < 1 * t by linarith)
    exact ⟨congrFun (congrFun h1.1 i) x, congrFun (congrFun h1.2 i) x⟩

/-- **A path which is placed on an end** is a smooth pair on the cobordism, with the given values on
the ends. -/
theorem exists_placed_eq {e : Fin 1 ⊕ Fin 1} (T : ℝ) {v : PairPaths (E.slices α β e).atlas}
    (hv : v ∈ orientingSections (E.slices α β e).bundle) :
    ∃ u : SelfDualPair E.metric c.bundle, E.placed α β c e T v = u ∧
      (∀ i, ∀ x ∈ E.atlas.domain i, (∀ e' (p : ℝ × (E.slices α β e').Space),
        1 < Sum.elim (fun _ => -1) (fun _ => 1) e' * p.1 → (E.bifoldEnds hα hβ).collar e' p =
          E.atlas.chart i x → E.placedPath e T v e' p.1 = 0) → u.1.1 i x = 0 ∧ u.1.2 i x = 0) ∧
      ∀ e' t, 1 < Sum.elim (fun _ => -1) (fun _ => 1) e' * t →
        (fun i x => u.1.1 ((E.bifoldEnds hα hβ).index e' i) (timeCons t x)) =
          (E.placedPath e T v e' t).1 ∧
        timeContraction ((E.bifoldEnds hα hβ).index e') u.1.2 t =
          (E.placedPath e T v e' t).2 := by
  obtain ⟨u, hu, h⟩ := E.exists_endsForm_eq hα hβ (E.placedPath_mem_pairForms T hv)
    (E.isSmoothPath_placedPath T hv) fun e' t ht => by
      by_cases h : e' = e
      · subst h
        rw [placedPath_self, Real.smoothTransition.zero_of_nonpos (by linarith)]
        exact zero_smul_pair _
      · rw [E.placedPath_of_ne h]
        rfl
  exact ⟨u, (E.placed_eq e T v).trans hu, h⟩

/-- A path which is placed on an end is a smooth pair. -/
theorem placed_mem {e : Fin 1 ⊕ Fin 1} (T : ℝ) {v : PairPaths (E.slices α β e).atlas}
    (hv : v ∈ orientingSections (E.slices α β e).bundle) :
    E.placed α β c e T v ∈ selfDualPairs E.metric c.bundle := by
  obtain ⟨u, h, -⟩ := E.exists_placed_eq hα hβ T hv
  exact h ▸ u.2

variable {hl hr hα hβ} {S : ∀ e, SliceTerm (E.slices α β e).quaternions} {δ : ℝ} [LindelofSpace W]
  (m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex S δ)

omit [LindelofSpace W] in
/-- The time on the ends. -/
theorem time_collar (e : Fin 1 ⊕ Fin 1) {t : ℝ}
    (ht : 2 ≤ Sum.elim (fun _ => -1) (fun _ => 1) e * t) (y : (E.slices α β e).Space) :
    time left right ((E.bifoldEnds hα hβ).collar e (t, y)) = t := by
  rcases e with i | i
  · exact time_left E.isEndPair.1 E.leftEnd.isPiece.injOn
      (by linarith [show 2 ≤ -1 * t from ht]) y
  · exact time_right E.isEndPair.1 E.rightEnd.isPiece.injOn
      (by linarith [show 2 ≤ 1 * t from ht]) y

/-- **A path which is placed on an end**, over the orbifold with its ends and with an exponential
weight. -/
theorem isPlaced_readValue (hδ : δ = 1)
    (hτ : IsSmoothFunction 𝓘(ℝ, Coord 4) (X := Bifold E.atlas) (time left right))
    {e : Fin 1 ⊕ Fin 1} {v : PairPaths (E.slices α β e).atlas}
    (hv : v ∈ orientingSections (E.slices α β e).bundle) (η : ℝ)
    {w : ((E.slices α β e).datum (S e)).cylinder.decayingForms}
    (hw : ∀ p, w.1 p = Real.exp (η * p.1) • consForm 3 ℍ[ℝ] (WithLp.toLp 2
      (toSection (v p.1).1 p.2,
        toForm (E.slices α β e).metric (E.slices α β e).convex_domain (v p.1).2 p.2))) :
    m.ends.IsPlaced e w fun r x => moveFactor η e (2 * r + 4 + δ) •
      Real.exp (η * time left right x) • m.readValue (-(E.placed α β c e (2 * r + 4 + δ) v).1,
        (2 : ℝ)⁻¹ • (E.placed α β c e (2 * r + 4 + δ) v).2) x := by
  have h3 (r : Ioi (0 : ℝ)) := E.exists_placed_eq hα hβ (2 * r + 4 + δ) hv
  choose u hu h0 h1 using h3
  simp only [hu]
  have hm (r : Ioi (0 : ℝ)) {p : ℝ × (E.slices α β e).Slice}
      (hp : 0 < Sum.elim (fun _ => -1) (fun _ => 1) e * p.1) :
      moveFactor η e (2 * r + 4 + δ) • Real.exp (η * time left right ((m.ends.endAt e).map p)) •
        m.readValue (-(u r).1.1, (2 : ℝ)⁻¹ • (u r).1.2) ((m.ends.endAt e).map p) =
          Real.smoothTransition (Sum.elim (fun _ => -1) (fun _ => 1) e * p.1) •
            w.1 (p.1 - Sum.elim (fun _ => -1) (fun _ => 1) e * (2 * r + 3), p.2) := by
    have h2 := (E.bifoldEnds hα hβ).sign_mul_time δ e p.1
    have h3 : time left right ((m.ends.endAt e).map p) = (E.bifoldEnds hα hβ).time δ e p.1 :=
      (congrArg (time left right) (m.map_eq e p hp)).trans (E.time_collar e (by linarith) p.2)
    obtain ⟨h4, h5⟩ := h1 r e ((E.bifoldEnds hα hβ).time δ e p.1) (by linarith)
    rw [h3, m.readValue_neg_map _ _ hp, h4, h5, placedPath_self, hw, consForm_smul]
    have h4 : (E.bifoldEnds hα hβ).time δ e p.1 -
        Sum.elim (fun _ => -1) (fun _ => 1) e * (2 * r + 4 + δ) =
          p.1 - Sum.elim (fun _ => -1) (fun _ => 1) e * (2 * r + 3) := by
      show p.1 + Sum.elim (fun _ => -1) (fun _ => 1) e * (1 + δ) - _ = _
      ring
    have h5 : Sum.elim (fun _ => -1) (fun _ => 1) e * (E.bifoldEnds hα hβ).time δ e p.1 - 2 =
        Sum.elim (fun _ => -1) (fun _ => 1) e * p.1 := by linarith
    have h6 : moveFactor η e (2 * r + 4 + δ) *
        Real.exp (η * (E.bifoldEnds hα hβ).time δ e p.1) =
          Real.exp (η * (p.1 - Sum.elim (fun _ => -1) (fun _ => 1) e * (2 * r + 3))) := by
      rw [moveFactor, ← Real.exp_add, ← h4]
      ring_nf
    rw [h4, h5, smul_smul, smul_smul, smul_smul, h6, mul_comm]
  have he : IsSmoothFunction 𝓘(ℝ, Coord 4) (X := Bifold E.atlas)
      fun x => Real.exp (η * time left right x) :=
    (contDiff_const.mul contDiff_id).exp.contMDiff.comp (show ContMDiff _ _ _ _ from hτ)
  have hs (r : Ioi (0 : ℝ)) : m.bundle.values.IsSmooth fun x => moveFactor η e (2 * r + 4 + δ) •
      Real.exp (η * time left right x) • m.readValue (-(u r).1.1, (2 : ℝ)⁻¹ • (u r).1.2) x :=
    (MetricBundle.IsSmooth.smul he (m.isSmooth_readValue ⟨(-(u r).1.1, (2 : ℝ)⁻¹ • (u r).1.2),
      isZeroForm_neg (u r).2.1, ((2 : ℝ)⁻¹ • u r).2.2⟩)).const_smul _
  refine ⟨hs, fun r j x hx => m.orderSize_eq_zero (by linarith) (hs r) (fun x hx => ?_) j hx, hm⟩
  obtain ⟨i, z, rfl, h⟩ := m.exists_readValue_eq_zero x
  have h2 : (u r).1.1 i z = 0 ∧ (u r).1.2 i z = 0 := by
    by_cases hz : z ∈ E.atlas.domain i
    · refine h0 r i z hz fun e' p hp hpz => ?_
      by_cases h' : e' = e
      · subst h'
        rw [placedPath_self, Real.smoothTransition.zero_of_nonpos]
        · exact zero_smul_pair _
        · by_contra! h3
          exact hx (hpz ▸ (m.mem_target_iff (by linarith) e' hp).2
            (show 1 + δ < Sum.elim (fun _ => -1) (fun _ => 1) e' * p.1 by linarith))
      · rw [E.placedPath_of_ne h']
        rfl
    · exact ⟨(u r).2.1.2.1 i z hz, (u r).2.2.1.2.1 i z hz⟩
  have h3 := h (-(u r).1.1, (2 : ℝ)⁻¹ • (u r).1.2) (neg_eq_zero.2 h2.1)
    (funext₂ fun μ ν => (congrArg ((2 : ℝ)⁻¹ • ·) (congrFun₂ h2.2 μ ν)).trans
      (FlatModel.smul_zero_end _))
  rw [h3, smul_zero, smul_zero]

end FarTopology.Excision.CobordismData
