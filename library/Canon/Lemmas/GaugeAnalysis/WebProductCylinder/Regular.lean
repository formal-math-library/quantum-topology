/-
Regularity and index of triples on the product cylinder without perturbation.
-/
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Instanton
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Operators
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.RelationIndex
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Sections

/-!
# Triples on the product cylinder without perturbation

Without perturbation the linearised equation of a triple on the product cylinder depends on its
connection alone.  At a connection on a pulled-back bundle without time component it is the
equation `d/dt + D` along the path of the connection, with the same sections.  So at a flat
connection the constant triple is regular exactly when the constant trajectory is, and has the same
index.

## Main definitions

* `GaugeAnalysis.WebProductCylinder.SolvesUnperturbed`: the equation at a connection.
* `GaugeAnalysis.WebProductCylinder.pathIso`: forms on the product and paths.

## Main results

* `GaugeAnalysis.WebProductCylinder.solvesUnperturbed_iff`: the two operators.
* `GaugeAnalysis.WebProductCylinder.isRegular_marked_iff`: regularity.
* `GaugeAnalysis.WebProductCylinder.hasIndex_marked_iff`: the index.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open FarTopology.Excision

noncomputable section

namespace GaugeAnalysis.WebProductCylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S} {g : BifoldMetric A} {P : BifoldBundle A}
  {Q : BifoldBundle (atlas A)} {C u : FrameOneForm (atlas A)}

/-- The perturbation with no terms. -/
abbrev noPerturbation (A : BifoldAtlas 3 I M S) (U w : Set M) : Perturbation A U w :=
  ([] : Perturbation A U w)

/-- The linearised equation of anti-self-duality with gauge fixing at the connection `C`, which on
the ends is asked for the time components. -/
def SolvesUnperturbed (g : BifoldMetric A) (C u : FrameOneForm (atlas A))
    (v : FrameZeroForm (atlas A) × FrameTwoForm (atlas A)) : Prop :=
  (∀ q, ∀ z ∈ (atlas A).domain q, covAdjoint (metric g) C u q z = v.1 q z) ∧
    (∀ q, ∀ z ∈ (atlas A).domain q, z 0 ∈ Icc (0 : ℝ) 1 → ∀ μ ν,
      selfDualPart (metric g) (covCurl C u) q z μ ν = v.2 q z μ ν) ∧
    ∀ (e : Bool) i, ∀ t ∈ window (some e), ∀ x ∈ A.domain i, ∀ k : Fin 3,
      selfDualPart (metric g) (covCurl C u) (some e, i) (joinTime t x) 0 k.succ =
        v.2 (some e, i) (joinTime t x) 0 k.succ

/-- The time components of the self-dual part of the curl of a 1-form, by time and space. -/
theorem two_smul_selfDualPart (hu : Q.IsOneForm u) {o : Option Bool} {t : ℝ} (ht : t ∈ window o)
    {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) (k : Fin 3) :
    (2 : ℝ) • selfDualPart (metric g) (covCurl C u) (o, i) (joinTime t x) 0 k.succ =
      covCurl C u (o, i) (joinTime t x) 0 k.succ +
        starTwo g (covCurl ((productEnd g o).slice C t) ((productEnd g o).slice u t)) i x k := by
  have hz : joinTime t x ∈ (atlas A).domain (o, i) := ⟨ht, (spaceProj_joinTime t x).symm ▸ hx⟩
  have hanti : ∀ μ ν, covCurl C u (o, i) (joinTime t x) ν μ =
      -covCurl C u (o, i) (joinTime t x) μ ν := fun μ ν => by simp only [covCurl]; abel
  have ps : ∀ a b : Fin 3, covCurl C u (o, i) (joinTime t x) a.succ b.succ =
      covCurl ((productEnd g o).slice C t) ((productEnd g o).slice u t) i x a b := fun a b => by
    have h : ∀ (k : Fin 3) ν, pderiv k.succ (fun z => u (o, i) z ν) (joinTime t x) =
        pderiv k (fun y => u (o, i) (joinTime t y) ν) x := fun k ν =>
      EndOperators.pderiv_succ (t := t) (x := x) (((hu.1 (o, i) ν).contDiffAt
        (((atlas A).isOpen_domain _).mem_nhds hz)).differentiableAt (by simp)) k
    simp only [covCurl, h]
    rfl
  simp only [selfDualPart]
  rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
    starFour_time (g := metric g) (i := (o, i)) (z := joinTime t x) rfl hanti]
  simp only [ps, spaceProj_joinTime]
  rfl

/-- Without perturbation there is no term on the ends. -/
theorem termDeriv_nil (L : SpinLift P (U \ (S ∪ w))) (s : ℝ) (B b : FrameOneForm A) (i : A.Index)
    (x : Coord 3) (μ : Fin 3) :
    (endPerturbation A U w).termDeriv g (noPerturbation A U w) L s B b i x μ = 0 := by
  have h : (noPerturbation A U w).gradientDeriv g L B b i x μ = 0 := by
    simp [Perturbation.gradientDeriv, gradient_nil_eq]
  change (endPerturbation A U w).cutoff s • (noPerturbation A U w).gradientDeriv g L B b i x μ +
    (0 : ℝ) • (noPerturbation A U w).gradientDeriv g L B b i x μ = 0
  rw [h, smul_zero_end, smul_zero_end, add_zero]

/-- Without perturbation the linearised equation of a triple depends on its connection alone. -/
theorem solvesLinearized_nil_iff (hA : A.IsOriented) {hD : ∀ i, Convex ℝ (A.domain i)}
    {T : (cobordism hA hD g (noPerturbation A U w)).Triple} (hu : T.1.bundle.IsOneForm u)
    (v : FrameZeroForm (atlas A) × FrameTwoForm (atlas A)) :
    (cobordism hA hD g (noPerturbation A U w)).SolvesLinearized T u v ↔
      SolvesUnperturbed g T.1.form u v := by
  have hend : ∀ (e : Bool) (dist : ℝ → ℝ) (α : MarkedConnection A U w),
      (productEnd g (some e)).SolvesLinearized (noPerturbation A U w) (endPerturbation A U w) dist
          T.1 α u v.2 ↔
        ∀ i, ∀ t ∈ window (some e), ∀ x ∈ A.domain i, ∀ k : Fin 3,
          selfDualPart (metric g) (covCurl T.1.form u) (some e, i) (joinTime t x) 0 k.succ =
            v.2 (some e, i) (joinTime t x) 0 k.succ := fun e dist α => by
    refine forall_congr' fun i => forall₂_congr fun t ht => forall₂_congr fun x hx =>
      forall_congr' fun k => ?_
    rw [termDeriv_nil, add_zero]
    have h := two_smul_selfDualPart (g := g) (C := T.1.form) hu ht hx k
    exact ⟨fun e' => smul_right_injective End3 two_ne_zero (h.trans e'),
      fun e' => h.symm.trans (congrArg ((2 : ℝ) • ·) e')⟩
  have h := and_congr (hend false (fun t => -t - 1) T.2.1) (hend true (fun t => t - 1 - 1) T.2.2)
  rw [← Bool.forall_bool (p := fun e => ∀ i, ∀ t ∈ window (some e), ∀ x ∈ A.domain i, ∀ k : Fin 3,
          selfDualPart (metric g) (covCurl T.1.form u) (some e, i) (joinTime t x) 0 k.succ =
            v.2 (some e, i) (joinTime t x) 0 k.succ)] at h
  exact and_congr Iff.rfl (and_congr Iff.rfl h)

/-- At a connection on a pulled-back bundle without time component the linearised equation is that
of the path of the connection. -/
theorem solvesUnperturbed_iff
    (hC : ∀ q, ∀ z ∈ (atlas A).domain q, C q z 0 = 0 ∧ C q z = C (none, q.2) z)
    (L : SpinLift P (U \ (S ∪ w))) (hu : (bundle P).IsOneForm u) (y : ℝ → FramePair A) :
    SolvesUnperturbed g C u (ofTarget g y) ↔
      AgreeOnCharts (linearizedOperator g (noPerturbation A U w) L (fun t => (timePath C t).2)
        (timePath u)) y := by
  set D := linearizedOperator g (noPerturbation A U w) L (fun t => (timePath C t).2) (timePath u)
    with hD
  have hdom : ∀ (o : Option Bool) {t : ℝ}, t ∈ window o → ∀ i, ∀ x ∈ A.domain i,
      joinTime t x ∈ (atlas A).domain (o, i) := fun o t ht i x hx =>
    ⟨ht, (spaceProj_joinTime t x).symm ▸ hx⟩
  -- the functions
  have hfst : ∀ o, ∀ t ∈ window o, ∀ i, ∀ x ∈ A.domain i,
      covAdjoint (metric g) C u (o, i) (joinTime t x) = (ofTarget g y).1 (o, i) (joinTime t x) ↔
        (D t).1 i x = (y t).1 i x := by
    intro o t ht i x hx
    have hz := hdom o ht i x hx
    rw [(covCurl_window (g := g) hu hz (hC _ _ hz).2).2, (ofTarget_apply y hz.1).1,
      (operators_join (g := g) hu hx (hC _ _ (hdom none trivial i x hx)).1).2.2]
    simp only [joinTime_time, spaceProj_joinTime]
    change _ ↔ deriv (fun s => (timePath u s).1 i x) t +
      -covAdjoint g (timePath C t).2 (timePath u t).2 i x = _
    constructor <;> intro h
    · linear_combination (norm := module) -h
    · linear_combination (norm := module) -h
  -- the time components of the forms
  have hsnd : ∀ o, ∀ t ∈ window o, ∀ i, ∀ x ∈ A.domain i, ∀ k : Fin 3,
      selfDualPart (metric g) (covCurl C u) (o, i) (joinTime t x) 0 k.succ =
          (ofTarget g y).2 (o, i) (joinTime t x) 0 k.succ ↔
        (D t).2 i x k = (y t).2 i x k := by
    intro o t ht i x hx k
    have hz := hdom o ht i x hx
    have hs : covCurl ((productEnd g o).slice C t) ((productEnd g o).slice u t) i x =
        covCurl (timePath C t).2 (timePath u t).2 i x := by
      have e : (productEnd g o).slice C t i x = (timePath C t).2 i x :=
        funext fun μ => congrFun (hC _ _ hz).2 μ.succ
      rw [slice_eq hu o ht]
      funext a b
      simp only [covCurl, e]
    have e1 : (2 : ℝ) • selfDualPart (metric g) (covCurl C u) (o, i) (joinTime t x) 0 k.succ =
        (D t).2 i x k := by
      rw [two_smul_selfDualPart hu ht hx k, (covCurl_window (g := g) hu hz (hC _ _ hz).2).1,
        (operators_join (g := g) hu hx (hC _ _ (hdom none trivial i x hx)).1).1 k]
      change _ = deriv (fun s => (timePath u s).2 i x k) t +
        (starTwo g (covCurl (timePath C t).2 (timePath u t).2) i x k +
          Perturbation.gradientDeriv (noPerturbation A U w) g L (timePath C t).2 (timePath u t).2
            i x k - covDeriv (timePath C t).2 (timePath u t).1 i x k)
      rw [show Perturbation.gradientDeriv (noPerturbation A U w) g L (timePath C t).2
        (timePath u t).2 i x k = 0 by simp [Perturbation.gradientDeriv, gradient_nil_eq]]
      simp only [starTwo, hs]
      abel
    have e2 : (2 : ℝ) • (ofTarget g y).2 (o, i) (joinTime t x) 0 k.succ = (y t).2 i x k := by
      rw [congrFun (congrFun (ofTarget_apply (g := g) y (q := (o, i)) (z := joinTime t x) ht).2 0)
        k.succ, Pi.smul_apply, Pi.smul_apply, (twoFromTime_spec _ _).1, smul_smul]
      simp
    rw [← e1, ← e2]
    exact (smul_right_injective End3 two_ne_zero).eq_iff.symm
  constructor
  · rintro ⟨h1, h2, h3⟩ t i x hx
    refine ⟨(hfst none t trivial i x hx).1 (h1 _ _ (hdom none trivial i x hx)), funext fun k => ?_⟩
    rcases lt_or_ge t 0 with h | h
    · exact (hsnd (some false) t h i x hx k).1 (h3 false i t h x hx k)
    rcases le_or_gt t 1 with h' | h'
    · exact (hsnd none t trivial i x hx k).1 (h2 _ _ (hdom none trivial i x hx) ⟨h, h'⟩ 0 k.succ)
    · exact (hsnd (some true) t h' i x hx k).1 (h3 true i t h' x hx k)
  · intro h
    refine ⟨fun q z hz => ?_, fun q z hz _ => ?_, fun e i t ht x hx k =>
      (hsnd (some e) t ht i x hx k).2 (congrFun (h t i x hx).2 k)⟩
    · rw [← joinTime_spaceProj z]
      exact (hfst q.1 _ hz.1 q.2 _ hz.2).2 (h _ _ _ hz.2).1
    · have hanti : ∀ μ ν, covCurl C u q z ν μ = -covCurl C u q z μ ν := fun μ ν => by
        simp only [covCurl]
        abel
      have hG := g.posDef_gram q.2 _ hz.2
      obtain ⟨ha, hs⟩ := selfDualPart_spec (g := metric g) (i := q) (z := z) rfl hG.1 hG.det_pos
        hanti
      obtain ⟨ha', hs'⟩ := ofTarget_selfDual (g := g) y hz
      refine selfDual_ext (g := metric g) (i := q) (z := z) rfl hG.1 ha ha' hs hs' fun k => ?_
      have hk := (hsnd q.1 _ hz.1 q.2 _ hz.2 k).2 (congrFun (h _ _ _ hz.2).2 k)
      rwa [joinTime_spaceProj] at hk

/-- Forms on the product and paths, at a connection without time component. -/
def pathIso (hA : A.IsOriented)
    (hC : ∀ q, ∀ z ∈ (atlas A).domain q, C q z 0 = 0 ∧ C q z = C (none, q.2) z)
    (L : SpinLift P (U \ (S ∪ w))) :
    RelationIso (variations g (bundle P)) (obstructions g (bundle P)) (SolvesUnperturbed g C)
      (cylinderSections P) (cylinderSections P) fun u y => AgreeOnCharts
        (linearizedOperator g (noPerturbation A U w) L (fun t => (timePath C t).2) u) y where
  source := timePath
  sourceInv := ofPath
  target := targetPath
  targetInv := ofTarget g
  source_mem := ⟨fun _ => timePath_mem, fun _ => ofPath_mem⟩
  target_mem := ⟨fun _ => targetPath_mem, fun _ => ofTarget_mem hA⟩
  source_inv := ⟨fun _ hu => ofPath_timePath hu.1, fun u _ => timePath_ofPath u⟩
  target_inv := ⟨fun _ hv => ofTarget_targetPath hA hv, fun v _ => targetPath_ofTarget v⟩
  rel u hu v hv := by
    have h : ofTarget g (targetPath v) = v :=
      LinearMap.eqOn_span (f := ofTarget g ∘ₗ targetPath) (g := LinearMap.id)
        (fun v hv => ofTarget_targetPath hA hv) hv
    rw [← solvesUnperturbed_iff hC L hu.1, h]

/-- Regularity of a triple without perturbation. -/
theorem isRegular_nil_iff (hA : A.IsOriented) {hD : ∀ i, Convex ℝ (A.domain i)}
    {T : (cobordism hA hD g (noPerturbation A U w)).Triple} :
    (cobordism hA hD g (noPerturbation A U w)).IsRegular T ↔ ∀ v ∈ obstructions g T.1.bundle,
      ∃ u ∈ variations g T.1.bundle, SolvesUnperturbed g T.1.form u v :=
  forall₂_congr fun v _ => exists_congr fun _ => and_congr_right fun hu =>
    solvesLinearized_nil_iff hA hu.1 v

/-- The index of a triple on a cobordism as that of a relation. -/
theorem hasIndex_cobordism_iff {S' U' w' : Set M} {A' : BifoldAtlas 3 I M S'} {g₀ : BifoldMetric A}
    {π₀ : Perturbation A U w} {g₁ : BifoldMetric A'} {π₁ : Perturbation A' U' w'}
    {S₄ U₄ w₄ : Set (ℝ × M)} (X : CylinderCobordism g₀ π₀ g₁ π₁ S₄ U₄ w₄) {T : X.Triple} {d : ℤ} :
    X.HasIndex T d ↔ X.HasLimits T ∧
      HasRelationIndex (X.variations T) (X.obstructions T) (X.SolvesLinearized T) d :=
  Iff.rfl

/-- The index of a triple without perturbation. -/
theorem hasIndex_nil_iff (hA : A.IsOriented) {hD : ∀ i, Convex ℝ (A.domain i)}
    {T : (cobordism hA hD g (noPerturbation A U w)).Triple} {d : ℤ} :
    (cobordism hA hD g (noPerturbation A U w)).HasIndex T d ↔
      (cobordism hA hD g (noPerturbation A U w)).HasLimits T ∧
        HasRelationIndex (variations g T.1.bundle) (obstructions g T.1.bundle)
          (SolvesUnperturbed g T.1.form) d := by
  rw [hasIndex_cobordism_iff]
  refine and_congr_right fun _ => ?_
  have h := hasRelationIndex_congr (D := variations g T.1.bundle) (R := obstructions g T.1.bundle)
    (S := (cobordism hA hD g (noPerturbation A U w)).SolvesLinearized T)
    (S₁ := SolvesUnperturbed g T.1.form) (d := d)
    (fun _ hu v => solvesLinearized_nil_iff hA hu.1 v)
  exact h

/-- The index of a path as that of a relation. -/
theorem hasIndex_path_iff {π : Perturbation A U w} {L : SpinLift P (U \ (S ∪ w))}
    {B : ℝ → FrameOneForm A} {d : ℤ} :
    HasIndex g π L B d ↔ HasRelationIndex (cylinderSections P) (cylinderSections P)
      (fun u y => AgreeOnCharts (linearizedOperator g π L B u) y) d := by
  have h : ∀ r s y : ℝ → FramePair A, AgreeOnCharts (r + s) y ↔ AgreeOnCharts r (y - s) :=
    fun r s y => forall_congr' fun t => forall_congr' fun i => forall₂_congr fun x hx =>
      and_congr eq_sub_iff_add_eq.symm eq_sub_iff_add_eq.symm
  simp only [HasIndex, h]
  rfl

/-! ### Connections constant in time -/

variable {c : MarkedConnection A U w}

/-- A connection constant in time has no time component and is one over all windows. -/
theorem form_window (B : FrameOneForm A) (q : (atlas A).Index) (z : Coord 4)
    (hz : z ∈ (atlas A).domain q) : form B q z 0 = 0 ∧ form B q z = form B (none, q.2) z := by
  refine ⟨(form_apply B hz.1).1, funext fun μ => ?_⟩
  cases μ using Fin.cases with
  | zero => rw [(form_apply B hz.1).1, (form_apply B (p := (none, q.2)) (z := z) trivial).1]
  | succ k => rw [(form_apply B hz.1).2, (form_apply B (p := (none, q.2)) (z := z) trivial).2]

/-- Its path is constant. -/
theorem timePath_form (B : FrameOneForm A) : (fun t => (timePath (form B) t).2) = fun _ => B := by
  funext t i x k
  change form B (none, i) (joinTime t x) k.succ = B i x k
  rw [(form_apply B (p := (none, i)) (z := joinTime t x) trivial).2, spaceProj_joinTime]

/-- Without perturbation the constant triple is regular exactly when the constant trajectory
is. -/
theorem isRegular_marked_iff (hA : A.IsOriented) {hD : ∀ i, Convex ℝ (A.domain i)} :
    (cobordism hA hD g (noPerturbation A U w)).IsRegular (marked c, c, c) ↔
      IsRegular g (noPerturbation A U w) c.spin fun _ => c.form := by
  have h := (pathIso hA (g := g) (form_window c.form) c.spin).onto_iff
  rw [timePath_form] at h
  exact (isRegular_nil_iff hA).trans h

/-- Without perturbation the constant triple at a critical connection has the index `d` exactly
when the constant trajectory has. -/
theorem hasIndex_marked_iff (hA : A.IsOriented) {hD : ∀ i, Convex ℝ (A.domain i)}
    (hc : c.form ∈ criticalForms g (noPerturbation A U w) c.spin) (d : ℤ) :
    (cobordism hA hD g (noPerturbation A U w)).HasIndex (marked c, c, c) d ↔
      HasIndex g (noPerturbation A U w) c.spin (fun _ => c.form) d := by
  have h := (pathIso hA (g := g) (form_window c.form) c.spin).hasRelationIndex_iff (d := d)
  rw [timePath_form] at h
  exact (hasIndex_nil_iff hA).trans
    ((and_iff_right (hasLimits_marked hA hc)).trans (h.trans hasIndex_path_iff.symm))

end GaugeAnalysis.WebProductCylinder

end
