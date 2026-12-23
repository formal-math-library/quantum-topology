/-
Connections on the trivial bundle over a normed space.
-/
import Canon.Gauge.Connection
import Canon.Lemmas.Manifold.DifferentialForm.Basic

/-!
# Connections over a normed space

A normed space `E` is a manifold over itself, and a connection on the trivial bundle over `E` is
given by a smooth map from `E` to the linear maps from `E` to the algebra `𝔸` with values in the
Lie algebra (`Gauge.Connection.ofContDiff`).  On the real line the constant maps give the
connections `X dt` (`Gauge.Connection.line`).  These serve as examples.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The Lie algebra of a matrix group is stable under multiplication by real numbers. -/
theorem smul_mem_lieAlgebra {X : 𝔸} (hX : X ∈ lieAlgebra G) (c : ℝ) : c • X ∈ lieAlgebra G := by
  intro t
  rw [smul_smul]
  exact hX (t * c)

/-- The Lie algebra of the group of all elements is everything. -/
theorem mem_lieAlgebra_top (X : 𝔸) : X ∈ lieAlgebra (⊤ : Submonoid 𝔸) := fun _ =>
  Submonoid.mem_top _

/-- A connection is determined by the values of its form on tangent vectors. -/
theorem Connection.ext_apply {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {A B : Connection I M G} (h : ∀ (x : M) (v : TangentSpace I x), A x ![v] = B x ![v]) :
    A = B := by
  obtain ⟨a, ha, ha'⟩ := A
  obtain ⟨b, hb, hb'⟩ := B
  have hab : a = b := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hv : v = ![v 0] := by
      funext i
      fin_cases i
      rfl
    rw [hv]
    exact h x (v 0)
  subst hab
  rfl

/-- A connection on the trivial bundle over a normed space `E`, viewed as a manifold over itself,
given by a smooth map `a` from `E` to the linear maps from `E` to `𝔸` all of whose values lie in
the Lie algebra of `G`: the connection form at `x` sends a vector `v` to `a x v`. -/
def Connection.ofContDiff (a : E → E →L[ℝ] 𝔸) (ha : ContDiff ℝ ∞ a)
    (hG : ∀ x v, a x v ∈ lieAlgebra G) : Connection 𝓘(ℝ, E) E G where
  toFun x := ContinuousAlternatingMap.ofSubsingleton ℝ E 𝔸 (0 : Fin 1) (a x)
  smooth' := (Manifold.isSmoothForm_self_iff (E := E) (V := 𝔸) (k := 1) _).mpr
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := 𝔸)
      (0 : Fin 1)).contDiff.comp ha)
  mem_lieAlgebra' := fun x v => hG x (v 0)

/-- The value of the connection form of `Gauge.Connection.ofContDiff` on a vector. -/
theorem Connection.ofContDiff_apply (a : E → E →L[ℝ] 𝔸) (ha : ContDiff ℝ ∞ a)
    (hG : ∀ x v, a x v ∈ lieAlgebra G) (x : E) (v : E) :
    Connection.ofContDiff a ha hG x ![v] = a x v :=
  rfl

/-- The connection `X dt` on the real line, for `X` in the Lie algebra of `G`: its form sends the
vector `v` at any point to `v • X`. -/
def Connection.line (X : 𝔸) (hX : X ∈ lieAlgebra G) : Connection 𝓘(ℝ, ℝ) ℝ G :=
  Connection.ofContDiff (fun _ => ContinuousLinearMap.toSpanSingleton ℝ X) contDiff_const
    (fun _ v => by
      rw [ContinuousLinearMap.toSpanSingleton_apply]
      exact smul_mem_lieAlgebra hX v)

/-- The value of the connection form of `X dt` on a vector. -/
theorem Connection.line_apply (X : 𝔸) (hX : X ∈ lieAlgebra G) (t v : ℝ) :
    Connection.line X hX t ![v] = v • X :=
  rfl

/-- The wedge product, through a bilinear map `B`, of the connection form of `X dt` with a
constant function `Y`: on the vector `v` its value is `B (v • X) Y`. -/
theorem Connection.wedgeOne_line_const (B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] 𝔸) (X Y : 𝔸) (hX : X ∈ lieAlgebra G)
    (t v : ℝ) :
    Manifold.wedgeOne 𝓘(ℝ, ℝ) B (Connection.line X hX).toFun
      (fun s : ℝ => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, ℝ) s) (Fin 0) Y)
      t ![v] = B (v • X) Y :=
  Manifold.wedgeOne_apply_zero (I := 𝓘(ℝ, ℝ)) (M := ℝ) B (Connection.line X hX).toFun
    (fun s : ℝ => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, ℝ) s) (Fin 0) Y)
    t v

end Gauge
