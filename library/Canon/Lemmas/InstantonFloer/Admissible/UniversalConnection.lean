/-
Connections on the universal bundle of a family of connections.
-/
import Canon.Lemmas.InstantonFloer.Admissible.ConnectionFamily
import Canon.Lemmas.Manifold.ChernWeil.FrameForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Forms
import Canon.Manifold.Orientation.Prod

/-!
# Connections on the universal bundle

A smooth family of connections on a bundle over `M`, with parameters in a manifold `N`, is a
connection along `M` on the universal bundle over `N × M`.  A one-form on `N` with values in the
sections of the adjoint bundle completes it to a connection.

## Main definitions

* `InstantonFloer.Admissible.ConnectionFamily.Completion`: the one-forms on `N`.
* `InstantonFloer.Admissible.ConnectionFamily.Completion.frameForms`: the connection.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.ConvexCharts GaugeAnalysis.Marking ChernWeil
open FurtherProofs.InstantonKnot.Official

set_option maxSynthPendingDepth 3

noncomputable section

namespace InstantonFloer.Admissible

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {P : BifoldBundle A}

/-- One-forms on `N` with values in the sections of the adjoint bundle, one for each lift, which the
gauge transformations carry to each other as they do the forms of a connection. -/
structure ConnectionFamily.Completion (F : ConnectionFamily J N P) where
  /-- The forms. -/
  form : F.Index → (t : N) → TangentSpace J t →ₗ[ℝ] FrameZeroForm A
  /-- Their values are sections of the adjoint bundle. -/
  isZeroForm : ∀ a, ∀ t ∈ F.baseSet a, ∀ v, P.IsZeroForm (form a t v)
  /-- They are smooth in the points of `N` and `M`. -/
  contMDiffAt_form : ∀ a, ∀ t ∈ F.baseSet a, ∀ i, ∀ x ∈ A.domain i, ∀ v : E',
    ContMDiffAt (J.prod 𝓘(ℝ, Coord 3)) 𝓘(ℝ, End3) ∞
      (fun q : N × Coord 3 => form a q.1 (chartField J t v q.1) i q.2) (t, x)
  /-- The gauge transformations carry them to each other. -/
  form_mul_change : ∀ a b, ∀ t ∈ F.baseSet a ∩ F.baseSet b, ∀ v i, ∀ x ∈ A.domain i,
    form b t v i x * F.change a b t i x =
      F.change a b t i x * form a t v i x - mvfderiv J (fun s => F.change a b s i x) t v

namespace ConnectionFamily.Completion

variable [FiniteDimensional ℝ E'] {F : ConnectionFamily J N P} (Θ : F.Completion)

/-- The form of the connection in a frame of the universal bundle, on all vectors. -/
private def linearForm (k : F.Index × A.Index) (q : N × M) :
    E' × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] End3 :=
  (LinearMap.proj (R := ℝ) (φ := fun _ => End3) (inv A k.2 q.2) ∘ₗ
    LinearMap.proj (R := ℝ) (φ := fun _ : A.Index => Coord 3 → End3) k.2) ∘ₗ
      Θ.form k.1 q.1 ∘ₗ LinearMap.fst ℝ E' (EuclideanSpace ℝ (Fin 3)) +
    formValue (F.connection k.1 q.1) k.2 q.2 ∘ₗ LinearMap.snd ℝ E' (EuclideanSpace ℝ (Fin 3))

/-- The form of the connection in a frame of the universal bundle. -/
def frameForm (k : F.Index × A.Index) (q : N × M) : TangentSpace (J.prod I) q →L[ℝ] End3 :=
  (Θ.linearForm k q).toContinuousLinearMap

omit [IsManifold I ∞ M] in
theorem frameForm_apply (k : F.Index × A.Index) (q : N × M) (v : TangentSpace (J.prod I) q) :
    Θ.frameForm k q v = Θ.form k.1 q.1 v.1 k.2 (inv A k.2 q.2) +
      formValue (F.connection k.1 q.1) k.2 q.2 v.2 :=
  rfl

/-- The derivative of a product of functions with values in the endomorphisms. -/
theorem mvfderiv_mul_end3 {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*}
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} {B : Type*} [TopologicalSpace B]
    [ChartedSpace H₀ B] {f h : B → End3} {x : B} (hf : MDifferentiableAt I₀ 𝓘(ℝ, End3) f x)
    (hh : MDifferentiableAt I₀ 𝓘(ℝ, End3) h x) (v : TangentSpace I₀ x) :
    mvfderiv I₀ (fun y => f y * h y) x v = mvfderiv I₀ f x v * h x + f x * mvfderiv I₀ h x v :=
  (congrArg (fun L => L v) (hf.hasMFDerivAt.mul' hh.hasMFDerivAt).mfderiv).trans (add_comm _ _)

/-- The derivative of a function of the coordinates of a chart. -/
theorem mvfderiv_comp_inv (hA : ∀ i, Convex ℝ (A.domain i)) {i : A.Index} {p : M}
    (hp : p ∈ A.chart i '' A.domain i) {f : Coord 3 → End3}
    (hf : DifferentiableAt ℝ f (inv A i p)) (w : TangentSpace I p) :
    mvfderiv I (fun y => f (inv A i y)) p w =
      ∑ μ, coordinates A i p w μ • pderiv μ f (inv A i p) := by
  have hσ : MDifferentiableAt I 𝓘(ℝ, Coord 3) (inv A i) p :=
    ((wholeSection (hA i)).contMDiffOn_toFun.contMDiffAt
      ((wholeSection (hA i)).isOpen_baseSet.mem_nhds hp)).mdifferentiableAt (by simp)
  have h := (hf.hasFDerivAt.hasMFDerivAt.comp p hσ.hasMFDerivAt).mfderiv
  refine (congrArg (fun L => L w) h).trans ?_
  change fderiv ℝ f (inv A i p) (coordinates A i p w) = _
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (coordinates A i p w)]
  simp [map_sum, pderiv]

variable (hA : ∀ i, Convex ℝ (A.domain i))

omit [FiniteDimensional ℝ E'] in
/-- The coordinate changes of the universal bundle carry the forms to each other. -/
private theorem form_mul_coordChange {a b : F.Index} {i j : A.Index} {t : N} {p : M}
    (ha : t ∈ F.baseSet a) (hb : t ∈ F.baseSet b) (hi : p ∈ A.chart i '' A.domain i)
    (hj : p ∈ A.chart j '' A.domain j) (u : TangentSpace J t) (w : TangentSpace I p) :
    (Θ.form b t u j (inv A j p) + formValue (F.connection b t) j p w) *
        (F.universalBundle hA).coordChange (a, i) (b, j) (t, p) =
      (F.universalBundle hA).coordChange (a, i) (b, j) (t, p) *
        (Θ.form a t u i (inv A i p) + formValue (F.connection a t) i p w) -
        mvfderiv (J.prod I) ((F.universalBundle hA).coordChange (a, i) (b, j)) (t, p) (u, w) := by
  set x := inv A i p
  have hx := (inv_spec hi).1
  set g := FurtherProofs.InstantonKnot.Official.change (I := I) P hA j i
  let τ : N → Coord 3 → End3 := fun s => F.change a b s i
  have hg : MDifferentiableAt I 𝓘(ℝ, End3) g p :=
    (contMDiffAt_change P hA hj hi).mdifferentiableAt (by simp)
  have hO : F.baseSet a ∩ F.baseSet b ∈ 𝓝 t :=
    ((F.isOpen_baseSet a).inter (F.isOpen_baseSet b)).mem_nhds ⟨ha, hb⟩
  have hτ := (F.contMDiffOn_change a b i).contMDiffAt (x := (t, x))
    (prod_mem_nhds hO ((A.isOpen_domain i).mem_nhds hx))
  have hτ1 : MDifferentiableAt J 𝓘(ℝ, End3) (fun s => τ s x) t :=
    (hτ.comp t (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  have hτ2 : DifferentiableAt ℝ (τ t) x :=
    (hτ.comp x (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt.differentiableAt (by simp)
  have hσ : MDifferentiableAt I 𝓘(ℝ, Coord 3) (inv A i) p :=
    ((wholeSection (hA i)).contMDiffOn_toFun.contMDiffAt
      ((wholeSection (hA i)).isOpen_baseSet.mem_nhds hi)).mdifferentiableAt (by simp)
  have hB := (F.isIrreducible b t hb).1
  -- the law of the connections of a lift between two charts
  have h1 := change_mul_formValue hB hA hi hj (fun (_ : Unit) _ => w) ()
  change g p * formValue (F.connection b t) i p w = mvfderiv I g p w +
    formValue (F.connection b t) j p w * g p at h1
  -- the law of the connections of two lifts in a chart
  have h2 : formValue (F.connection b t) i p w * τ t x = τ t x * formValue (F.connection a t) i p w
      - mvfderiv I (fun y => τ t (inv A i y)) p w := by
    rw [mvfderiv_comp_inv hA hi hτ2, formValue_apply, formValue_apply, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [smul_mul_end3, F.carries_change a b t ⟨ha, hb⟩ i x hx μ, mul_smul_end3, smul_sub_end3]
  -- the laws of the forms on the parameters
  have h3 := Θ.form_mul_change a b t ⟨ha, hb⟩ u i x hx
  have h4 : Θ.form b t u j (inv A j p) * g p = g p * Θ.form b t u i x := by
    obtain ⟨U, ψ, hl, hU, -, hψ⟩ := isLift_wholeSection (I := I) hA hj hi
    have h := (Θ.isZeroForm b t hb u).2.2.2 i j U ψ hl _ hU (isFree_of_mem_domain hx)
    rwa [hψ] at h
  -- the derivative of the coordinate change
  have h5 : mvfderiv (J.prod I) ((F.universalBundle hA).coordChange (a, i) (b, j)) (t, p) (u, w) =
      g p * mvfderiv J (fun s => τ s x) t u + (mvfderiv I g p w * τ t x +
        g p * mvfderiv I (fun y => τ t (inv A i y)) p w) := by
    have hd : MDifferentiableAt (J.prod I) 𝓘(ℝ, End3)
        ((F.universalBundle hA).coordChange (a, i) (b, j)) (t, p) :=
      ((F.contMDiffOn_frameChange hA (a, i) (b, j)).contMDiffAt
        ((((F.universalBundle hA).isOpen_baseSet (a, i)).inter
          ((F.universalBundle hA).isOpen_baseSet (b, j))).mem_nhds
            ⟨⟨ha, hi⟩, hb, hj⟩)).mdifferentiableAt (by simp)
    have e1 := mvfderiv_mul_end3 (f := fun _ => g p) mdifferentiableAt_const hτ1 u
    have e2 := mvfderiv_mul_end3 hg (hτ2.mdifferentiableAt.comp p hσ) w
    rw [mvfderiv_const] at e1
    have e3 := mfderiv_prod_eq_add_apply (v := (show TangentSpace (J.prod I) (t, p) from (u, w))) hd
    refine e3.trans (congrArg₂ (· + ·) ?_ e2)
    exact e1.trans (by rw [zero_apply, zero_mul, zero_add])
  rw [h5]
  change _ * (g p * τ t x) = g p * τ t x * _ - _
  linear_combination (norm := noncomm_ring) h4 * τ t x + g p * h3 - h1 * τ t x + g p * h2

include hA in
/-- The forms are smooth. -/
private theorem contMDiffAt_frameForm {k : F.Index × A.Index} {q : N × M}
    (hq : q ∈ (F.universalBundle hA).baseSet k) (v : E' × EuclideanSpace ℝ (Fin 3)) :
    ContMDiffAt (J.prod I) 𝓘(ℝ, End3) ∞
      (fun r => Θ.frameForm k r (chartField (J.prod I) q v r)) q := by
  obtain ⟨a, i⟩ := k
  obtain ⟨t, p⟩ := q
  obtain ⟨ha, hi⟩ : t ∈ F.baseSet a ∧ p ∈ A.chart i '' A.domain i := hq
  have hx := (inv_spec hi).1
  have hσ : ContMDiffAt I 𝓘(ℝ, Coord 3) ∞ (inv A i) p :=
    (wholeSection (hA i)).contMDiffOn_toFun.contMDiffAt
      ((wholeSection (hA i)).isOpen_baseSet.mem_nhds hi)
  have h0 : ContMDiffAt (J.prod I) (J.prod 𝓘(ℝ, Coord 3)) ∞
      (fun r : N × M => (r.1, inv A i r.2)) (t, p) :=
    contMDiffAt_fst.prodMk (hσ.comp (t, p) contMDiffAt_snd)
  have h1 : ContMDiffAt (J.prod I) 𝓘(ℝ, End3) ∞
      (fun r : N × M => Θ.form a r.1 (chartField J t v.1 r.1) i (inv A i r.2)) (t, p) :=
    (Θ.contMDiffAt_form a t ha i _ hx v.1).comp (t, p) h0
  have h2 : ContMDiffAt I 𝓘(ℝ, Coord 3) ∞
      (fun y => coordinates A i y (chartField I p v.2 y)) p :=
    Manifold.contMDiffAt_mfderiv_section (wholeSection (I := I) (hA i)).isOpen_baseSet hi
      (wholeSection (hA i)).contMDiffOn_toFun ((contMDiffOn_chartField p v.2).contMDiffAt
        ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p)))
  have h3 (μ : Fin 3) : ContMDiffAt (J.prod I) 𝓘(ℝ, End3) ∞
      (fun r : N × M => F.connection a r.1 i (inv A i r.2) μ) (t, p) :=
    ((F.contMDiffOn_connection a i μ).contMDiffAt (x := (t, inv A i p)) (prod_mem_nhds
      ((F.isOpen_baseSet a).mem_nhds ha) ((A.isOpen_domain i).mem_nhds hx))).comp (t, p) h0
  have h4 : ContMDiffAt (J.prod I) 𝓘(ℝ, End3) ∞ (fun r : N × M => ∑ μ,
      coordinates A i r.2 (chartField I p v.2 r.2) μ • F.connection a r.1 i (inv A i r.2) μ)
      (t, p) :=
    contMDiffAt_finsetSum fun μ _ =>
      (((EuclideanSpace.proj μ : Coord 3 →L[ℝ] ℝ).contMDiff.contMDiffAt.comp p h2).comp (t, p)
        contMDiffAt_snd).smul (h3 μ)
  refine (h1.add h4).congr_of_eventuallyEq ?_
  filter_upwards [prod_mem_nhds ((isOpen_extChartAt_source (I := J) t).mem_nhds
    (mem_extChartAt_source t)) ((isOpen_extChartAt_source (I := I) p).mem_nhds
      (mem_extChartAt_source p))] with r hr
  have h5 : chartField (J.prod I) (t, p) v r =
      (chartField J t v.1 r.1, chartField I p v.2 r.2) :=
    congrArg (fun L => L v) (tangentCoordChange_prod (p := (t, p)) (q := r) (z := r)
      ⟨hr.1, mem_extChartAt_source r.1⟩ ⟨hr.2, mem_extChartAt_source r.2⟩)
  refine (congrArg (Θ.frameForm (a, i) r) h5).trans ((Θ.frameForm_apply (a, i) r _).trans ?_)
  exact congrArg (Θ.form a r.1 (chartField J t v.1 r.1) i (inv A i r.2) + ·)
    (formValue_apply (F.connection a r.1) i r.2 (chartField I p v.2 r.2))

/-- **The connection on the universal bundle.** -/
def frameForms : FrameForms (J.prod I) (F.universalBundle hA) where
  form k q := Θ.frameForm k q
  contMDiffAt_form k q hq v := Θ.contMDiffAt_frameForm hA hq v
  form_coordChange k l q hq v z := by
    have h := Θ.form_mul_coordChange hA hq.1.1 hq.2.1 hq.1.2 hq.2.2 v.1 v.2
    exact congrArg (fun L : End3 => L z) h

end ConnectionFamily.Completion

end InstantonFloer.Admissible
