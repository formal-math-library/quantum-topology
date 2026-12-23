/-
The curvature of the connections on the universal bundle of a family of connections.
-/
import Canon.Lemmas.InstantonFloer.Admissible.UniversalConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProductConnection

/-!
# The curvature of the universal bundle

A connection on the universal bundle over `N × M` consists of the connections of the family along
`M` and of a form `θ` on `N`.  Its curvature is that of the connections on two vectors of `M`, the
velocity less the covariant derivative of `θ` on a vector of each factor, and `dθ + θ ∧ θ` on two
vectors of `N`.

## Main results

* `InstantonFloer.Admissible.ConnectionFamily.Completion.frameCurvature_chartField`,
  `InstantonFloer.Admissible.ConnectionFamily.Completion.frameCurvature_mixed`,
  `InstantonFloer.Admissible.ConnectionFamily.Completion.frameCurvature_coordField`: the curvature.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.ConvexCharts GaugeAnalysis.Marking ChernWeil
open FurtherProofs.InstantonKnot.Official

set_option maxSynthPendingDepth 3

noncomputable section

namespace InstantonFloer.Admissible

section Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] [BoundarylessManifold J N]

/-- The field on a product that is given by fields on the factors. -/
def prodField (V : (t : N) → TangentSpace J t) (Y : (p : M) → TangentSpace I p) (q : N × M) :
    TangentSpace (J.prod I) q :=
  (V q.1, Y q.2)

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [FiniteDimensional ℝ E']
  [BoundarylessManifold J N] in
/-- It is smooth if they are. -/
theorem contMDiffAt_prodField {V : (t : N) → TangentSpace J t} {Y : (p : M) → TangentSpace I p}
    {t : N} {p : M} (hV : CMDiffAt ∞ (T% V) t) (hY : CMDiffAt ∞ (T% Y) p) :
    CMDiffAt ∞ (T% (prodField V Y)) (t, p) := by
  have h1 : ContMDiffAt (J.prod I) J.tangent ∞
      (fun q : N × M => (⟨q.1, V q.1⟩ : TangentBundle J N)) (t, p) := hV.comp (t, p) contMDiffAt_fst
  have h2 : ContMDiffAt (J.prod I) I.tangent ∞
      (fun q : N × M => (⟨q.2, Y q.2⟩ : TangentBundle I M)) (t, p) := hY.comp (t, p) contMDiffAt_snd
  exact (contMDiff_equivTangentBundleProd_symm (n := ∞)).contMDiffAt.comp (t, p) (h1.prodMk h2)

/-- The bracket of such fields is given by the brackets on the factors. -/
theorem mlieBracket_prodField {V V' : (t : N) → TangentSpace J t}
    {Y Y' : (p : M) → TangentSpace I p} {t : N} {p : M} (hV : CMDiffAt ∞ (T% V) t)
    (hV' : CMDiffAt ∞ (T% V') t) (hY : CMDiffAt ∞ (T% Y) p) (hY' : CMDiffAt ∞ (T% Y') p) :
    VectorField.mlieBracket (J.prod I) (prodField V Y) (prodField V' Y') (t, p) =
      ((VectorField.mlieBracket J V V' t, VectorField.mlieBracket I Y Y' p) : E' × E) := by
  have h1 : ∀ i, ContMDiffAt J J.tangent ∞
      (fun t => (⟨t, (![V, V'] i) t⟩ : TangentBundle J N)) t := Fin.forall_fin_two.2 ⟨hV, hV'⟩
  have h2 : ∀ i, ContMDiffAt I I.tangent ∞
      (fun p => (⟨p, (![Y, Y'] i) p⟩ : TangentBundle I M)) p := Fin.forall_fin_two.2 ⟨hY, hY'⟩
  have h (i : Fin 2) := contMDiffAt_prodField (h1 i) (h2 i)
  have h3 := FurtherProofs.InstantonKnot.mfderiv_mlieBracket_of_eventually
    (π := (Prod.fst : N × M → N)) contMDiffAt_fst h h1
    (fun i => .of_forall fun z => by rw [mfderiv_fst]; rfl) 0 1
  have h4 := FurtherProofs.InstantonKnot.mfderiv_mlieBracket_of_eventually
    (π := (Prod.snd : N × M → M)) contMDiffAt_snd h h2
    (fun i => .of_forall fun z => by rw [mfderiv_snd]; rfl) 0 1
  rw [mfderiv_fst] at h3
  rw [mfderiv_snd] at h4
  exact Prod.ext h3 h4

/-- Such fields commute if those on the factors do. -/
theorem mlieBracket_prodField_eq_zero {V V' : (t : N) → TangentSpace J t}
    {Y Y' : (p : M) → TangentSpace I p} {t : N} {p : M} (hV : CMDiffAt ∞ (T% V) t)
    (hV' : CMDiffAt ∞ (T% V') t) (hY : CMDiffAt ∞ (T% Y) p) (hY' : CMDiffAt ∞ (T% Y') p)
    (h : VectorField.mlieBracket J V V' t = 0) (h' : VectorField.mlieBracket I Y Y' p = 0) :
    VectorField.mlieBracket (J.prod I) (prodField V Y) (prodField V' Y') (t, p) = 0 :=
  (mlieBracket_prodField hV hV' hY hY').trans (Prod.ext h h')

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The field `0` is smooth. -/
theorem contMDiffAt_zeroField (p : M) : CMDiffAt ∞ (T% (0 : (p : M) → TangentSpace I p)) p :=
  (Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffAt

end Fields

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {P : BifoldBundle A} (hA : ∀ i, Convex ℝ (A.domain i))

include hA

/-- The vector fields of the coordinates of a chart commute. -/
theorem mlieBracket_coordField {i : A.Index} {p : M} (hp : p ∈ A.chart i '' A.domain i)
    (μ ν : Fin 3) :
    VectorField.mlieBracket I (coordField A i μ) (coordField A i ν) p = 0 := by
  have hσ : ContMDiffAt I 𝓘(ℝ, Coord 3) ∞ (inv A i) p :=
    (wholeSection (hA i)).contMDiffOn_toFun.contMDiffAt
      ((wholeSection (hA i)).isOpen_baseSet.mem_nhds hp)
  have h := FurtherProofs.InstantonKnot.mfderiv_mlieBracket_of_eventually
    (hσ.of_le ENat.LEInfty.out) (X := coordField A i)
    (Y := fun μ => constantField (EuclideanSpace.single μ 1))
    (fun μ => contMDiffAt_coordField hA hp μ) (fun μ => contMDiff_constantField _ _)
    (fun μ => by
      filter_upwards [(wholeSection (I := I) (hA i)).isOpen_baseSet.mem_nhds hp] with q hq
      exact coordinates_coordField hA hq μ) μ ν
  obtain ⟨L, hL, -⟩ := exists_equiv_coordinates (I := I) (hA i) hp
  refine L.injective (((congrArg (fun f : TangentSpace I p →L[ℝ] Coord 3 => f _) hL).trans
    (h.trans ?_)).trans L.map_zero.symm)
  have h1 (v w : Coord 3) : VectorField.lieBracketWithin ℝ (fun _ => v) (fun _ => w) univ = 0 := by
    rw [VectorField.lieBracketWithin_univ]
    funext y
    simp [VectorField.lieBracket]
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  exact congrFun (h1 _ _) _

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ N] [I.Boundaryless] in
/-- The derivative of a function of the parameters and of the coordinates of a chart. -/
theorem mvfderiv_prod_comp_inv {i : A.Index} {t : N} {p : M} (hp : p ∈ A.chart i '' A.domain i)
    {G : N × Coord 3 → End3}
    (hG : ContMDiffAt (J.prod 𝓘(ℝ, Coord 3)) 𝓘(ℝ, End3) ∞ G (t, inv A i p)) (u : TangentSpace J t)
    (w : TangentSpace I p) :
    mvfderiv (J.prod I) (fun q : N × M => G (q.1, inv A i q.2)) (t, p) (u, w) =
      mvfderiv J (fun s => G (s, inv A i p)) t u +
        ∑ μ, coordinates A i p w μ • pderiv μ (fun y => G (t, y)) (inv A i p) := by
  have hσ : ContMDiffAt I 𝓘(ℝ, Coord 3) ∞ (inv A i) p :=
    (wholeSection (hA i)).contMDiffOn_toFun.contMDiffAt
      ((wholeSection (hA i)).isOpen_baseSet.mem_nhds hp)
  have hd : MDifferentiableAt (J.prod I) 𝓘(ℝ, End3)
      (fun q : N × M => G (q.1, inv A i q.2)) (t, p) :=
    (hG.comp (t, p) (contMDiffAt_fst.prodMk (hσ.comp (t, p) contMDiffAt_snd))).mdifferentiableAt
      (by simp)
  have h1 : DifferentiableAt ℝ (fun y => G (t, y)) (inv A i p) :=
    (hG.comp (inv A i p) (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt.differentiableAt
      (by simp)
  have h2 := mfderiv_prod_eq_add_apply (v := (show TangentSpace (J.prod I) (t, p) from (u, w))) hd
  exact h2.trans (congrArg (_ + ·) (ConnectionFamily.Completion.mvfderiv_comp_inv hA hp h1 w))

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ N] [I.Boundaryless] in
/-- The derivative in a direction of the parameters. -/
theorem mvfderiv_prodField_left {i : A.Index} {t : N} {p : M} (hp : p ∈ A.chart i '' A.domain i)
    {G : N × Coord 3 → End3}
    (hG : ContMDiffAt (J.prod 𝓘(ℝ, Coord 3)) 𝓘(ℝ, End3) ∞ G (t, inv A i p))
    (V : (t : N) → TangentSpace J t) :
    mvfderiv (J.prod I) (fun q : N × M => G (q.1, inv A i q.2)) (t, p) (prodField V 0 (t, p)) =
      mvfderiv J (fun s => G (s, inv A i p)) t (V t) := by
  refine (mvfderiv_prod_comp_inv hA hp hG (V t) 0).trans ?_
  simp

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ N] [I.Boundaryless] in
/-- The derivative in the direction of a coordinate. -/
theorem mvfderiv_prodField_right {i : A.Index} {t : N} {p : M} (hp : p ∈ A.chart i '' A.domain i)
    {G : N × Coord 3 → End3}
    (hG : ContMDiffAt (J.prod 𝓘(ℝ, Coord 3)) 𝓘(ℝ, End3) ∞ G (t, inv A i p)) (μ : Fin 3) :
    mvfderiv (J.prod I) (fun q : N × M => G (q.1, inv A i q.2)) (t, p)
        (prodField 0 (coordField A i μ) (t, p)) = pderiv μ (fun y => G (t, y)) (inv A i p) := by
  refine (mvfderiv_prod_comp_inv hA hp hG 0 (coordField A i μ p)).trans ?_
  rw [coordinates_coordField hA hp, map_zero, zero_add,
    Finset.sum_eq_single μ (fun ν _ hν => by simp [hν]) (by simp)]
  simp

namespace ConnectionFamily.Completion

variable {F : ConnectionFamily J N P} (Θ : F.Completion) {a : F.Index} {i : A.Index} {t : N} {p : M}
  (ha : t ∈ F.baseSet a) (hi : p ∈ A.chart i '' A.domain i)

omit [J.Boundaryless] [I.Boundaryless] in
/-- The form of the connection on the fields of the parameters. -/
theorem frameForm_field (V : (t : N) → TangentSpace J t) (q : N × M) :
    (Θ.frameForms hA).form (a, i) q (prodField V 0 q) = Θ.form a q.1 (V q.1) i (inv A i q.2) := by
  refine (Θ.frameForm_apply (a, i) q _).trans ?_
  exact (congrArg (_ + ·) (map_zero (formValue (F.connection a q.1) i q.2))).trans (add_zero _)

include hi

omit [J.Boundaryless] [I.Boundaryless] in
/-- The form of the connection on the fields of the coordinates. -/
theorem frameForm_coordField (μ : Fin 3) (t : N) :
    (Θ.frameForms hA).form (a, i) (t, p) (prodField 0 (coordField A i μ) (t, p)) =
      F.connection a t i (inv A i p) μ := by
  refine (Θ.frameForm_apply (a, i) (t, p) _).trans ?_
  refine (congrArg (· + formValue (F.connection a t) i p (coordField A i μ p)) (congrFun (congrFun
    (map_zero (Θ.form a t)) i) (inv A i p))).trans ((zero_add _).trans ?_)
  rw [formValue_apply, coordinates_coordField hA hi,
    Finset.sum_eq_single μ (fun ν _ hν => by simp [hν]) (by simp)]
  simp

section Curvature

include ha

/-- **The curvature on two vectors of `N`.** -/
theorem frameCurvature_chartField (v w : E') :
    (Θ.frameForms hA).frameCurvature (a, i) (prodField (chartField J t v) 0)
        (prodField (chartField J t w) 0) (t, p) =
      mvfderiv J (fun s => Θ.form a s (chartField J t w s) i (inv A i p)) t (chartField J t v t) -
        mvfderiv J (fun s => Θ.form a s (chartField J t v s) i (inv A i p)) t (chartField J t w t) +
        (Θ.form a t (chartField J t v t) i (inv A i p) *
            Θ.form a t (chartField J t w t) i (inv A i p) -
          Θ.form a t (chartField J t w t) i (inv A i p) *
            Θ.form a t (chartField J t v t) i (inv A i p)) := by
  have hs := (isOpen_extChartAt_source t).mem_nhds (mem_extChartAt_source (I := J) t)
  have h0 : VectorField.mlieBracket (J.prod I) (prodField (chartField J t v) 0)
      (prodField (I := I) (chartField J t w) 0) (t, p) = 0 :=
    mlieBracket_prodField_eq_zero ((contMDiffOn_chartField t v).contMDiffAt hs)
      ((contMDiffOn_chartField t w).contMDiffAt hs) (contMDiffAt_zeroField p)
      (contMDiffAt_zeroField p) (mlieBracket_chartField (mem_extChartAt_source t) v w)
      (congrFun VectorField.mlieBracket_zero_left p)
  have h1 (v w : E') : mvfderiv (J.prod I) (fun q => (Θ.frameForms hA).form (a, i) q
      (prodField (chartField J t w) 0 q)) (t, p) (prodField (chartField J t v) 0 (t, p)) =
        mvfderiv J (fun s => Θ.form a s (chartField J t w s) i (inv A i p)) t
          (chartField J t v t) := by
    have h2 : (fun q => (Θ.frameForms hA).form (a, i) q (prodField (chartField J t w) 0 q)) =
        fun q : N × M => Θ.form a q.1 (chartField J t w q.1) i (inv A i q.2) :=
      funext fun q => Θ.frameForm_field hA _ q
    rw [h2]
    exact mvfderiv_prodField_left hA hi (Θ.contMDiffAt_form a t ha i _ (inv_spec hi).1 w) _
  rw [FrameForms.frameCurvature, h1, h1, h0, map_zero, sub_zero, Θ.frameForm_field hA]
  rw [Θ.frameForm_field hA]

omit [J.Boundaryless] [I.Boundaryless] ha in
/-- The forms on the fields of the coordinates, near a point. -/
private theorem frameForm_coordField_eventuallyEq (μ : Fin 3) :
    (fun q => (Θ.frameForms hA).form (a, i) q (prodField 0 (coordField A i μ) q)) =ᶠ[𝓝 (t, p)]
      fun q : N × M => F.connection a q.1 i (inv A i q.2) μ := by
  filter_upwards [prod_mem_nhds Filter.univ_mem
    ((A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl).mem_nhds hi)] with q hq
  exact Θ.frameForm_coordField hA hq.2 μ q.1

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ N] [I.Boundaryless]
  [IsManifold I ∞ M] hA in
private theorem contMDiffAt_connection (μ : Fin 3) :
    ContMDiffAt (J.prod 𝓘(ℝ, Coord 3)) 𝓘(ℝ, End3) ∞
      (fun z : N × Coord 3 => F.connection a z.1 i z.2 μ) (t, inv A i p) :=
  (F.contMDiffOn_connection a i μ).contMDiffAt (prod_mem_nhds ((F.isOpen_baseSet a).mem_nhds ha)
    ((A.isOpen_domain i).mem_nhds (inv_spec hi).1))

/-- **The curvature on a vector of `N` and one of `M`**: the velocity of the connections less the
covariant derivative of the form. -/
theorem frameCurvature_mixed (v : E') (μ : Fin 3) :
    (Θ.frameForms hA).frameCurvature (a, i) (prodField (chartField J t v) 0)
        (prodField 0 (coordField A i μ)) (t, p) =
      F.velocity a t (chartField J t v t) i (inv A i p) μ -
        covDeriv (F.connection a t) (Θ.form a t (chartField J t v t)) i (inv A i p) μ := by
  have hs := (isOpen_extChartAt_source t).mem_nhds (mem_extChartAt_source (I := J) t)
  have h0 : VectorField.mlieBracket (J.prod I) (prodField (chartField J t v) 0)
      (prodField 0 (coordField A i μ)) (t, p) = 0 :=
    mlieBracket_prodField_eq_zero ((contMDiffOn_chartField t v).contMDiffAt hs)
      (contMDiffAt_zeroField t) (contMDiffAt_zeroField p) (contMDiffAt_coordField hA hi μ)
      (congrFun VectorField.mlieBracket_zero_right t) (congrFun VectorField.mlieBracket_zero_left p)
  have h1 : mvfderiv (J.prod I) (fun q => (Θ.frameForms hA).form (a, i) q
      (prodField 0 (coordField A i μ) q)) (t, p) (prodField (chartField J t v) 0 (t, p)) =
        F.velocity a t (chartField J t v t) i (inv A i p) μ := by
    have h2 := (Θ.frameForm_coordField_eventuallyEq hA hi μ (t := t) (a := a)).mfderiv_eq
      (I := J.prod I) (I' := 𝓘(ℝ, End3))
    refine (congrArg (fun L => L (prodField (chartField J t v) 0 (t, p))) h2).trans ?_
    exact mvfderiv_prodField_left hA hi (contMDiffAt_connection ha hi μ) _
  have h3 : mvfderiv (J.prod I) (fun q => (Θ.frameForms hA).form (a, i) q
      (prodField (chartField J t v) 0 q)) (t, p) (prodField 0 (coordField A i μ) (t, p)) =
        pderiv μ (Θ.form a t (chartField J t v t) i) (inv A i p) := by
    have h2 : (fun q => (Θ.frameForms hA).form (a, i) q (prodField (chartField J t v) 0 q)) =
        fun q : N × M => Θ.form a q.1 (chartField J t v q.1) i (inv A i q.2) :=
      funext fun q => Θ.frameForm_field hA _ q
    rw [h2]
    exact mvfderiv_prodField_right hA hi (Θ.contMDiffAt_form a t ha i _ (inv_spec hi).1 v) μ
  rw [FrameForms.frameCurvature, h1, h3, h0, map_zero, sub_zero, Θ.frameForm_field hA,
    Θ.frameForm_coordField hA hi, covDeriv]
  abel

/-- **The curvature on two vectors of `M`** is that of the connections. -/
theorem frameCurvature_coordField (μ ν : Fin 3) :
    (Θ.frameForms hA).frameCurvature (a, i) (prodField 0 (coordField A i μ))
        (prodField 0 (coordField A i ν)) (t, p) =
      curvature (F.connection a t) i (inv A i p) μ ν := by
  have h0 : VectorField.mlieBracket (J.prod I) (prodField 0 (coordField A i μ))
      (prodField 0 (coordField A i ν)) (t, p) = 0 :=
    mlieBracket_prodField_eq_zero (contMDiffAt_zeroField t) (contMDiffAt_zeroField t)
      (contMDiffAt_coordField hA hi μ) (contMDiffAt_coordField hA hi ν)
      (congrFun VectorField.mlieBracket_zero_right t) (mlieBracket_coordField hA hi μ ν)
  have h1 (μ ν : Fin 3) : mvfderiv (J.prod I) (fun q => (Θ.frameForms hA).form (a, i) q
      (prodField 0 (coordField A i ν) q)) (t, p) (prodField 0 (coordField A i μ) (t, p)) =
        pderiv μ (fun y => F.connection a t i y ν) (inv A i p) := by
    have h2 := (Θ.frameForm_coordField_eventuallyEq hA hi ν (t := t) (a := a)).mfderiv_eq
      (I := J.prod I) (I' := 𝓘(ℝ, End3))
    refine (congrArg (fun L => L (prodField 0 (coordField A i μ) (t, p))) h2).trans ?_
    exact mvfderiv_prodField_right hA hi (contMDiffAt_connection ha hi ν) μ
  rw [FrameForms.frameCurvature, h1, h1, h0, map_zero, sub_zero, Θ.frameForm_coordField hA hi,
    Θ.frameForm_coordField hA hi, curvature]

end Curvature

end ConnectionFamily.Completion

end InstantonFloer.Admissible
