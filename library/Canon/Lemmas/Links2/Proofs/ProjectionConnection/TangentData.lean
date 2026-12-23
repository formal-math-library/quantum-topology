/-
The tangent bundle as a direct summand of a trivial bundle.
-/
import Canon.Lemmas.Links2.ProjectionConnection.Line
import Canon.Lemmas.Manifold.Pontryagin.DataConnection
import Canon.Published2.ProjectionConnection.PontryaginForm

/-!
# The tangent bundle as a direct summand of a trivial bundle

The proofs record an injection of the tangent bundle into a trivial bundle, with a left inverse, by
linear maps of the model space. These data are the direct summands in the official sense, with the
same connection and the same Pontryagin form.

## Main results

* `Published2.Links.ProjectionConnection.summandEquiv`: the tangent bundle as a direct summand.
* `Published2.Links.ProjectionConnection.connection_eq`: the connections agree.
* `Published2.Links.ProjectionConnection.form_eq`: the Pontryagin forms agree.
-/

open Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.ProjectionConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The data of the proofs make the tangent bundle a direct summand of a trivial bundle. -/
def summand (D : _root_.Manifold.TangentData I M F) :
    Published2.ProjectionConnection.Summand I E (fun x : M => TangentSpace I x) F where
  incl := D.incl
  proj := D.proj
  proj_incl := D.proj_incl
  contMDiff_incl v₀ := by
    have h1 : ContMDiffAt (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] F) ∞
        (fun v : TangentBundle I M => (D.incl v.1).comp (tangentCoordChange I v₀.1 v.1 v.1)) v₀ :=
      (D.smooth_incl v₀.1).comp v₀ (contMDiff_proj _ _)
    have h2 := (contMDiffAt_totalSpace.1 (contMDiffAt_id (I := I.prod 𝓘(ℝ, E)) (n := ∞)
      (x := v₀))).2
    refine (h1.clm_apply h2).congr_of_eventuallyEq ?_
    filter_upwards [(FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).continuousAt
      (extChartAt_source_mem_nhds (I := I) v₀.1)] with v hv
    exact congrArg (D.incl v.1) (_root_.Manifold.TangentData.coordChange_coordChange hv v.2).symm
  contMDiff_proj p₀ := by
    refine contMDiffAt_totalSpace.2 ⟨contMDiffAt_fst, ?_⟩
    exact ((D.smooth_proj p₀.1).comp p₀ contMDiffAt_fst).clm_apply contMDiffAt_snd

/-- A family of continuous linear maps is smooth at a point if it is smooth as a map of two
variables. -/
theorem contMDiffAt_of_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {A : M → V →L[ℝ] W} {x₀ : M}
    (h : ContMDiffAt (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, W) ∞ (fun p : M × V => A p.1 p.2) (x₀, 0)) :
    ContMDiffAt I 𝓘(ℝ, V →L[ℝ] W) ∞ A x₀ := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have h1 := ContMDiffAt.mfderiv (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, W)) (J := I) (x₀ := x₀) (m := ∞)
    (n := ∞) (fun x v => A x v) (fun _ => (0 : V)) h contMDiffAt_const (by simp)
  simpa [inTangentCoordinates_model_space] using h1

/-- **The data are the same**: the injections of the tangent bundle into a trivial bundle with a
left inverse are the official direct summands, with the same maps of the fibres. -/
def summandEquiv : _root_.Manifold.TangentData I M F ≃
    Published2.ProjectionConnection.Summand I E (fun x : M => TangentSpace I x) F where
  toFun := summand
  invFun S :=
    { incl := S.incl
      proj := S.proj
      proj_incl := S.proj_incl
      smooth_incl := fun x₀ => contMDiffAt_of_apply <| by
        have h : ContMDiffAt (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E)) ∞ (fun p : M × E =>
            (⟨p.1, tangentCoordChange I x₀ p.1 p.1 p.2⟩ : TangentBundle I M)) (x₀, 0) := by
          refine contMDiffAt_totalSpace.2 ⟨contMDiffAt_fst,
            contMDiffAt_snd.congr_of_eventuallyEq ?_⟩
          filter_upwards [continuousAt_fst.preimage_mem_nhds
            (extChartAt_source_mem_nhds (I := I) x₀)] with p hp
          exact (tangentCoordChange_comp ⟨⟨hp, mem_extChartAt_source p.1⟩, hp⟩).trans
            (tangentCoordChange_self hp)
        exact (S.contMDiff_incl _).comp (x₀, (0 : E)) h
      smooth_proj := fun x₀ => contMDiffAt_of_apply
        (contMDiffAt_totalSpace.1 (S.contMDiff_proj (x₀, 0))).2 }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The covariant derivative of the proofs is that of the official connection. -/
theorem covariant_eq (D : _root_.Manifold.TangentData I M F) :
    D.covariant = Published2.ProjectionConnection.connection (summand D) :=
  rfl

/-- **The connection.** The connection of the proofs is the official one. -/
theorem connection_eq (D : _root_.Manifold.TangentData I M F) :
    D.connection = Published2.ProjectionConnection.connection (summand D) :=
  rfl

/-- **The Pontryagin form.** The form of the proofs is the official one. -/
theorem form_eq [FiniteDimensional ℝ F] (D : _root_.Manifold.TangentData I M F) :
    D.form = Published2.ProjectionConnection.pontryaginForm (summand D) := by
  have h (T : (F →L[ℝ] F) →L[ℝ] ℝ) (a : F →L[ℝ] F) :
      _root_.Manifold.idemForm T a = ChernCharacter.idempotentForm T 2 a := by
    ext v
    refine (_root_.Manifold.idemForm_apply T a v).trans <|
      .trans (Finset.sum_congr rfl fun σ _ => ?_)
        (Published2.ProjectionConnection.idempotentForm_apply T a v).symm
    simp [mul_assoc, Units.smul_def]
  funext x
  ext v
  exact congrArg₂ (· * ·) (neg_div _ _).symm (DFunLike.congr_fun (h _ _) _)

end Published2.Links.ProjectionConnection
