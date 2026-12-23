/-
The operator `∂̄ + ∂̄*` of an almost complex structure, coupled to a connection.
-/
import Canon.InstantonFloer.Webs.FloerComplex

/-!
# The operator `∂̄_B + ∂̄_B*`

Let `G` be a metric on an orbifold chart, `J` an almost complex structure that is orthogonal for it
and `B` a connection.  The forms with values in the adjoint bundle tensored with `ℂ` split into
types, and `∂̄_B + ∂̄_B*` goes from the forms of type `(0, 1)` to the pairs of a function and a form
of type `(0, 2)`.  A complex form is written as the pair of its real and imaginary part.

In dimension four the real 1-forms are the forms of type `(0, 1)`, by `u ↦ u + i u ∘ J`, and the
pairs of a function and a self-dual 2-form are the pairs of a complex function and a form of type
`(0, 2)`.  So the operator can be compared with `-d_B* + 2 d_B⁺`.

## Main definitions

* `InstantonWeb.Dolbeault.antiOne`, `antiTwo`: the parts of type `(0, 1)` and `(0, 2)`.
* `InstantonWeb.Dolbeault.dbarZero`, `dbarOne`: the operators `∂̄_B` on functions and on 1-forms.
* `InstantonWeb.Dolbeault.dbarAdjoint`: the adjoint `∂̄_B*` of the first.
* `InstantonWeb.Dolbeault.ofReal`, `toReal`: the identifications of real and complex forms.
* `InstantonWeb.Dolbeault.realOperator`: the operator `∂̄_B + ∂̄_B*` on real forms.
-/

open scoped Matrix

noncomputable section

namespace InstantonWeb.Dolbeault

variable {n : ℕ}

/-- The covariant derivative `d_B f` of a function in a chart. -/
def derivZero (B : Coord n → Fin n → End3) (f : Coord n → End3) : Coord n → Fin n → End3 :=
  fun z μ => pderiv μ f z + (B z μ * f z - f z * B z μ)

/-- The covariant exterior derivative `d_B b` of a 1-form in a chart. -/
def derivOne (B b : Coord n → Fin n → End3) : Coord n → Fin n → Fin n → End3 :=
  fun z μ ν => pderiv μ (fun y => b y ν) z - pderiv ν (fun y => b y μ) z +
    (B z μ * b z ν - b z ν * B z μ) - (B z ν * b z μ - b z μ * B z ν)

/-- The formal adjoint `d_B* b` of the covariant derivative of functions, for the metric `G`. -/
def derivAdjoint (G : Coord n → Matrix (Fin n) (Fin n) ℝ) (B b : Coord n → Fin n → End3) :
    Coord n → End3 :=
  let v (μ : Fin n) (y : Coord n) : End3 := √(G y).det • ∑ ν, (G y)⁻¹ μ ν • b y ν
  fun z => -((√(G z).det)⁻¹ • ∑ μ, (pderiv μ (v μ) z + (B z μ * v μ z - v μ z * B z μ)))

/-- Multiplication by `i`, complex forms being pairs of a real and an imaginary part. -/
def timesI {V : Type*} [Neg V] (a : V × V) : V × V := (-a.2, a.1)

section Types

variable (J : Coord n → Matrix (Fin n) (Fin n) ℝ)

/-- The 1-form `b ∘ J`. -/
def rotate (b : Coord n → Fin n → End3) : Coord n → Fin n → End3 :=
  fun z μ => ∑ ν, J z ν μ • b z ν

/-- The 2-form `b (J ·, ·)`. -/
def rotateLeft (b : Coord n → Fin n → Fin n → End3) : Coord n → Fin n → Fin n → End3 :=
  fun z μ ν => ∑ α, J z α μ • b z α ν

/-- The 2-form `b (·, J ·)`. -/
def rotateRight (b : Coord n → Fin n → Fin n → End3) : Coord n → Fin n → Fin n → End3 :=
  fun z μ ν => ∑ β, J z β ν • b z μ β

/-- The part of type `(0, 1)` of a complex 1-form: `(a + i a ∘ J) / 2`. -/
def antiOne (a : (Coord n → Fin n → End3) × (Coord n → Fin n → End3)) :
    (Coord n → Fin n → End3) × (Coord n → Fin n → End3) :=
  (2 : ℝ)⁻¹ • (a + timesI (a.map (rotate J) (rotate J)))

/-- The part of type `(0, 2)` of a complex 2-form: the part of type `(0, 1)` in both arguments. -/
def antiTwo (a : (Coord n → Fin n → Fin n → End3) × (Coord n → Fin n → Fin n → End3)) :
    (Coord n → Fin n → Fin n → End3) × (Coord n → Fin n → Fin n → End3) :=
  let b := (2 : ℝ)⁻¹ • (a + timesI (a.map (rotateLeft J) (rotateLeft J)))
  (2 : ℝ)⁻¹ • (b + timesI (b.map (rotateRight J) (rotateRight J)))

/-- The operator `∂̄_B` on complex functions: the part of type `(0, 1)` of `d_B f`. -/
def dbarZero (B : Coord n → Fin n → End3) (f : (Coord n → End3) × (Coord n → End3)) :
    (Coord n → Fin n → End3) × (Coord n → Fin n → End3) :=
  antiOne J (f.map (derivZero B) (derivZero B))

/-- The operator `∂̄_B` on forms of type `(0, 1)`: the part of type `(0, 2)` of `d_B a`. -/
def dbarOne (B : Coord n → Fin n → End3)
    (a : (Coord n → Fin n → End3) × (Coord n → Fin n → End3)) :
    (Coord n → Fin n → Fin n → End3) × (Coord n → Fin n → Fin n → End3) :=
  antiTwo J (a.map (derivOne B) (derivOne B))

end Types

/-- The operator `∂̄_B*` on forms of type `(0, 1)`.  The adjoint of `∂̄_B` on functions is `d_B*`,
because forms of type `(1, 0)` are orthogonal to those of type `(0, 1)`. -/
def dbarAdjoint (G : Coord n → Matrix (Fin n) (Fin n) ℝ) (B : Coord n → Fin n → End3)
    (a : (Coord n → Fin n → End3) × (Coord n → Fin n → End3)) :
    (Coord n → End3) × (Coord n → End3) :=
  a.map (derivAdjoint G B) (derivAdjoint G B)

/-- The form `u + i u ∘ J` of type `(0, 1)` of a real 1-form `u`. -/
def ofReal (J : Coord n → Matrix (Fin n) (Fin n) ℝ) (u : Coord n → Fin n → End3) :
    (Coord n → Fin n → End3) × (Coord n → Fin n → End3) :=
  (u, rotate J u)

/-- The real function and 2-form of a complex function `f` and a form `b` of type `(0, 2)`: they are
`-Re f` and `-(Im f) Ω + 2 Re b`, where `Ω (u, v) = G (J u, v)` is the Kähler form. -/
def toReal (G J : Coord n → Matrix (Fin n) (Fin n) ℝ) (f : (Coord n → End3) × (Coord n → End3))
    (b : (Coord n → Fin n → Fin n → End3) × (Coord n → Fin n → Fin n → End3)) :
    (Coord n → End3) × (Coord n → Fin n → Fin n → End3) :=
  (-f.1, fun z μ ν => (2 : ℝ) • b.1 z μ ν - ((J z)ᵀ * G z) μ ν • f.2 z)

/-- The operator `∂̄_B + ∂̄_B*`, read on real forms: from 1-forms to pairs of a function and a
self-dual 2-form. -/
def realOperator (G J : Coord n → Matrix (Fin n) (Fin n) ℝ) (B u : Coord n → Fin n → End3) :
    (Coord n → End3) × (Coord n → Fin n → Fin n → End3) :=
  toReal G J (dbarAdjoint G B (ofReal J u)) (dbarOne J B (ofReal J u))

section Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas n I M S} (i : A.Index)

theorem covDeriv_apply (B : FrameOneForm A) (f : FrameZeroForm A) :
    covDeriv B f i = derivZero (B i) (f i) :=
  rfl

theorem covCurl_apply (B b : FrameOneForm A) : covCurl B b i = derivOne (B i) (b i) :=
  rfl

theorem covAdjoint_apply (g : BifoldMetric A) (B b : FrameOneForm A) :
    covAdjoint g B b i = derivAdjoint (g.gram i) (B i) (b i) :=
  rfl

end Atlas

end InstantonWeb.Dolbeault
