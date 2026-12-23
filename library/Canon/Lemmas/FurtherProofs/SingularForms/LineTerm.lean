/-
The gradient of a function of singular connections as a term of the equation over the cylinder.
-/
import Canon.Lemmas.FurtherNotions.ProductSolutions.Sections
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Basic
import Canon.Lemmas.FurtherProofs.SingularCobordism.Solutions
import Canon.Lemmas.FurtherProofs.SingularForms.SphereHessian

/-!
# Perturbation terms over the cylinder

The gradient of a function of singular connections on the three-sphere with a link is a term of the
equation of anti-self-duality over the cylinder, at all times.

## Main result

* `FurtherProofs.Orbifold.IsSphere.isPathTermOf_line`
-/

open scoped Manifold ContDiff Quaternion
open Set SingularInstanton
open FurtherProofs.InstantonKnot (readForm readPair readPath readPath_productGram readValue timeSlice)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] [CompactSpace (Cover I X)]
  {T : MetricFrame I X 3} {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form}
  {r : X → ℍ[ℝ]} {f : Form → ℝ} {S : SliceTerm F}

/-- **The gradient of a function** as a term of the equation over the cylinder. -/
theorem isPathTermOf_line (h : IsSphere V G A₀ R F r) (hS : IsTermOf V R r G A₀ f S) :
    IsPathTermOf F.cylinder (fun _ => V) (fun _ x => productGram (R x)) (fun _ => (0, A₀))
      (Prod.map id r) (fun _ B => starTwo G (variation V f B)) S.line.toFun := by
  intro A a ha haA p hp
  have hc := ha.isConnectionPath_timeSlice.isConnection p.1
  have h1 (x : X) (hx : r x ∈ V) : timeSlice a p.1 x = readForm R r ((A p.1).2 - A₀) x :=
    PiLp.ext fun i => congrArg (fun v : FormSpace => v i.succ)
      ((haA (p.1, x) hx).trans (readPath_productGram R r _ (p.1, x)))
  set g : X → WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :=
    fun x => WithLp.toLp 2 (0, timeSlice a p.1 x)
  have h2 : (F.prod F.forms).IsSmooth g :=
    MetricBundle.isSmooth_prod.2 ⟨MetricBundle.isSmooth_zero, hc.1⟩
  have h3 (x : X) (hx : r x ∈ V) : g x = readPair R r (0, (A p.1).2 - A₀) x :=
    congrArg (fun v => WithLp.toLp 2 ((0 : ℍ[ℝ]), v)) (h1 x hx)
  have h4 (k : Fin 3) (q : ℍ[ℝ]) (hq : q ∈ V) :
      ((A p.1).2 - A₀) k q = (ofSection V R r g).2 k q := by
    obtain ⟨x, rfl⟩ := h.subset_range hq
    exact ((h.readPair_inj hq).1 ((h3 x hq).symm.trans (h.readPair_ofSection g hq).symm)).2 k
  have h5 := h.isOrbifoldSmooth_ofSection h2 fun x => ⟨rfl, hc.2 x⟩
  have h6 : (A p.1).2 ∈ configurationSpace V G A₀ := h.isOrbifoldSmooth_of_isSmooth h2
    contDiffOn_const (fun k => (h5.2.1 k).congr fun q hq => h4 k _ hq) (fun q hq =>
      ⟨rfl, fun k => (congrArg (fun q : ℍ[ℝ] => q.re) (h4 k q hq)).trans ((h5.2.2.1 q hq).2 k)⟩) h3
  have h7 := hS _ h6 p.2 hp
  rw [show toForm V R r F ((A p.1).2 - A₀) = timeSlice a p.1 from
    funext fun x => congrArg WithLp.snd (congrFun (h.toSection_eq h2 h3) x)] at h7
  refine (one_smul ℝ _).trans ((congrArg (InstantonKnot.headForm 3 ℍ[ℝ]) h7).trans ?_)
  exact PiLp.ext (Fin.cases rfl fun i => (one_smul ℝ _).symm)

end FurtherProofs.Orbifold.IsSphere
