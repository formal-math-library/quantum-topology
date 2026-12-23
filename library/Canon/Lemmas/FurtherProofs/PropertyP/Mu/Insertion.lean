/-
Solutions of the equation of anti-self-duality together with points at which sums of transports
vanish.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Count
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Section
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Border

/-!
# Insertions

An insertion is a condition on a connection `A` and a point `x`: a weighted sum of the transports of
`A` from a base point to `x` vanishes, and so does a function of the point with values in a complex
vector space.  The sum of transports is a section of a bundle of quaternionic lines, so an insertion
cuts the dimension of the space of solutions down by the dimension of the values of the function.

## Main definitions

* `FurtherProofs.PropertyP.Insertions e G ι κ Φ`: a family of insertions.
* `FurtherProofs.PropertyP.IsInsertionLinearization`: the linearised equation and conditions.
* `FurtherProofs.PropertyP.insertionSign`: the sign of a regular solution.
* `FurtherProofs.PropertyP.insertionCount`: the number of solutions near a connection.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The derivative of a function at a point, on tangent vectors with given coordinates in the
frame. -/
def frameDifferential {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : Fin 4 → (x : M) → TangentSpace I x) (f : M → V) (x : M) : ℍ[ℝ] →L[ℝ] V :=
  ∑ j, (EuclideanSpace.proj j ∘L (Quaternion.linearIsometryEquivTuple : ℍ[ℝ] →L[ℝ] _)).smulRight
    (frameDeriv e j f x)

variable (e : Fin 4 → (x : M) → TangentSpace I x) (G : Type*) [Group G] [MulAction G M]
  (ι κ Φ : Type*)

/-- Conditions on a connection and the points `x i`: path systems from a base point for each `i`,
weights for the sums of their transports, and functions of the points.  The points lie in given
domains, and the paths run in given regions. -/
structure Insertions where
  /-- The base points. -/
  base : ι → M
  /-- The paths. -/
  path (i : ι) : κ → PathSystem e G (base i)
  /-- The regions in which the paths run. -/
  region : ι → Set M
  /-- The domains of the points. -/
  domain : ι → Set M
  /-- The weights of the transports. -/
  weight : ι → κ → M → ℝ
  /-- The functions of the points. -/
  place : ι → M → Φ

namespace Insertions

variable {e G ι κ Φ} [Fintype κ] (C : Insertions e G ι κ Φ) (q : G → ℍ[ℝ])

/-- The values of the conditions. -/
def value (A : Fin 4 → M → ℍ[ℝ]) (x : ι → M) (i : ι) : ℍ[ℝ] × Φ :=
  (transportSum q (C.path i) (C.weight i) A (x i), C.place i (x i))

variable [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- The derivative of the conditions in the connection. -/
def derivForm (A a : Fin 4 → M → ℍ[ℝ]) (x : ι → M) (i : ι) : ℍ[ℝ] × Φ :=
  (transportSumDeriv q (C.path i) (C.weight i) A a (x i), 0)

/-- The derivative of the conditions in the points. -/
def derivPoints (A : Fin 4 → M → ℍ[ℝ]) (x : ι → M) : (ι → ℍ[ℝ]) →L[ℝ] ι → ℍ[ℝ] × Φ :=
  .pi fun i => (frameDifferential e (transportSum q (C.path i) (C.weight i) A) (x i)).prod
    (frameDifferential e (C.place i) (x i)) ∘L .proj i

end Insertions

end Data

section Complex

variable (ι Φ : Type*)

/-- The complex structure on the coordinates of tangent vectors at finitely many points. -/
def pointLeft : (ι → ℍ[ℝ]) →L[ℝ] ι → ℍ[ℝ] :=
  .pi fun i => ContinuousLinearMap.mul ℝ ℍ[ℝ] ⟨0, 1, 0, 0⟩ ∘L .proj i

variable [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]

/-- The complex structure on the values of the conditions. -/
def valueLeft : (ι → ℍ[ℝ] × Φ) →L[ℝ] ι → ℍ[ℝ] × Φ :=
  .pi fun i => ((ContinuousLinearMap.mul ℝ ℍ[ℝ] ⟨0, 1, 0, 0⟩).prodMap
    ((Complex.I • .id ℂ Φ : Φ →L[ℂ] Φ).restrictScalars ℝ)) ∘L .proj i

private theorem mul_mul_eq_neg {u : ℍ[ℝ]} (hu : u = ⟨0, 1, 0, 0⟩) (v : ℍ[ℝ]) :
    u * (u * v) = -v := by
  have h0 : u.re = 0 := by rw [hu]
  have h1 : u.imI = 1 := by rw [hu]
  have h2 : u.imJ = 0 := by rw [hu]
  have h3 : u.imK = 0 := by rw [hu]
  ext <;> simp [h0, h1, h2, h3]

omit [NormedAddCommGroup Φ] [NormedSpace ℂ Φ] in
theorem pointLeft_comp_self : pointLeft ι ∘L pointLeft ι = -.id ℝ (ι → ℍ[ℝ]) :=
  ContinuousLinearMap.ext fun v => funext fun i => mul_mul_eq_neg rfl (v i)

theorem valueLeft_comp_self : valueLeft ι Φ ∘L valueLeft ι Φ = -.id ℝ (ι → ℍ[ℝ] × Φ) := by
  refine ContinuousLinearMap.ext fun v => funext fun i => Prod.ext (mul_mul_eq_neg rfl (v i).1) ?_
  show Complex.I • Complex.I • (v i).2 = -(v i).2
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

end Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  (P : Perturbation (I := I) e q) (C : Insertions e G ι κ Φ)
  (A A₀ : Fin 4 → M → ℍ[ℝ]) (x : ι → M) {s : M → ℍ[ℝ]}

/-- On the set `O` the twisted jet has the continuous value `w`. -/
def HasValueOn (J : TwistedJets (twistForm q) imaginaryForms he) (O : Set M) (w : M → FormSpace) :
    Prop :=
  ContinuousOn w O ∧ (fun x => (J.1.1 x).1) =ᵐ[(frameVolume e).restrict O] w

variable (he) in
/-- The solutions near `A₀` together with points in the domains at which the conditions hold. -/
def insertionsNear : Set ((Fin 4 → M → ℍ[ℝ]) × (ι → M)) :=
  {z | z.1 ∈ solutionsNear he P A₀ ∧ (∀ i, z.2 i ∈ C.domain i) ∧ C.value q z.1 z.2 = 0}

variable (he) in
/-- Gauge equivalence of solutions with points. -/
def insertionSetoid : Setoid (insertionsNear he P C A₀) where
  r z w := IsGaugeEquivalent e q z.1.1 w.1.1 ∧ z.1.2 = w.1.2
  iseqv := ⟨fun _ => ⟨.refl _, rfl⟩, fun h => ⟨h.1.symm, h.2.symm⟩,
    fun h h' => ⟨h.1.trans h'.1, h.2.trans h'.2⟩⟩

/-- The operator `D` is the linearised equation at the connection `A`, and the operator `l` is on
its kernel the derivative of the conditions. -/
structure IsInsertionLinearization (D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e))
    (l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ) : Prop where
  isLinearization : IsLinearization he P A D
  eq_derivForm {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace} :
    D J = 0 → (∀ i, HasValueOn J (C.region i) w) → l J = C.derivForm q A (components w) x

variable (he) in
/-- The linearised equation and conditions are an isomorphism. -/
def IsRegularInsertion : Prop :=
  ∃ p : (TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) ×
    (TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ),
    IsInsertionLinearization P C A x p.1 p.2 ∧
      (border p.1 p.2 (C.derivPoints q A x)).IsInvertible

variable [T2Space M] (ht : IsTwist e q) (hs : IsComplexField he G s)

open scoped Classical in
/-- **The sign of a regular solution** of the equation and the conditions. -/
def insertionSign : ℤ :=
  if h : IsRegularInsertion he P C A x then
    complexSign ((leftJets ht hs).prodMap (pointLeft ι)) ((leftLp q hs).prodMap (valueLeft ι Φ))
      (border h.choose.1 h.choose.2 (C.derivPoints q A x)) else 0

/-- **The number of solutions near `A₀` with insertions**: the sum of the signs of the classes. -/
def insertionCount : ℤ :=
  ∑ᶠ c : Quotient (insertionSetoid he P C A₀), insertionSign P C c.out.1.1 c.out.1.2 ht hs

end FurtherProofs.PropertyP
