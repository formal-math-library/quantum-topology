/-
Flat connections on products with the torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineTensor
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.OddLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.PulledBack
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Shear

/-!
# Flat connections on products with the torus

Over the point `x` of a manifold let a bundle consist of the line of the twisted bundle over the
torus, translated by `f x` and multiplied with the line of a unit vector `v x`.  Then it has a
connection which comes from the twisted bundle.

## Main definitions

* `FurtherProofs.InstantonKnot.vectorLine g v q`: the line `g q`, multiplied with that of `v`.
* `FurtherProofs.InstantonKnot.vectorTurn g U v q`: the isomorphism between the fibres of the
  bundles of these two lines.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isPulledBack_vectorTurn`: this connection.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

section Fibres

variable {k l : ℕ}

/-- The phase between two unit vectors of one line. -/
def linePhase (w u : Fin k → ℂ) : Circle := direction (∑ a, conj (w a) * u a)

theorem ProjectsOnto.linePhase_mul {P : Matrix (Fin k) (Fin k) ℂ} {w u : Fin k → ℂ}
    (hw : ProjectsOnto P w) (hu : ProjectsOnto P u) (a : Fin k) : linePhase w u * w a = u a := by
  obtain ⟨c, hc⟩ := hw.exists_eq_mul hu
  have h1 : ∑ a, conj (w a) * u a = c * 1 := by
    rw [← hw.sum_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [hc]; ring
  have h2 : direction 1 = 1 := by simpa using direction_real_mul one_pos 1
  rw [linePhase, h1, direction_circle_mul c one_ne_zero, h2, mul_one, hc]

/-- The line `g q` over the torus, multiplied with the line of the unit vector `v`. -/
def vectorLine (g : FlatTorus 2 → Matrix (Fin k) (Fin k) ℂ) (v : Fin l → ℂ) (q : FlatTorus 2) :
    Matrix (Fin (l * k)) (Fin (l * k)) ℂ :=
  tensorLine (.of fun a b => v a * conj (v b)) (g q)

variable (g : FlatTorus 2 → Matrix (Fin k) (Fin k) ℂ) (U : FlatTorus 2 → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])

/-- The isomorphism from the fibre of the line `vectorLine g v q` to that of the line `g q`. -/
def vectorTurn (v : Fin l → ℂ) (q : FlatTorus 2) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  (lineTurn (linePhase (fun a => v (finProdFinEquiv.symm a).1 *
    unitVector (g q) (finProdFinEquiv.symm a).2) (unitVector (vectorLine g v q)))).trans (U q)

end Fibres

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold I ∞ B] {m k l : ℕ} {T₁ : MetricFrame I B m}
  {T : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) (m + 2)} {F : QuaternionBundle T}
  {g : FlatTorus 2 → Matrix (Fin k) (Fin k) ℂ} {U : FlatTorus 2 → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {Q : B → Matrix (Fin l) (Fin l) ℂ} {v : B → Fin l → ℂ} {f : B → FlatTorus 2}

namespace QuaternionBundle

/-- The isomorphisms are smooth. -/
private theorem isCovered_vectorTurn (hU : oddTorus.IsLineBy g U)
    (hv : ∀ a, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => v x a) (hv1 : ∀ x, ∑ a, v x a * conj (v x a) = 1)
    (hf : ContMDiff I (𝓡 2) ∞ f) (hF : F.ConsistsOf fun p => vectorLine g (v p.1) (p.2 + f p.1)) :
    F.IsCovered (oddTorus.ofSnd T₁).toMetricBundle
      (torusShear hf.continuous).toOpenPartialHomeomorph
        fun p => vectorTurn g U (v p.1) (p.2 + f p.1) := by
  have hg := hU.isOfLine.isLineField
  have hs (q : FlatTorus 2) : ProjectsOnto (g q) (unitVector (g q)) :=
    (hU.exists_projectsOnto q).choose_spec.projectsOnto_unitVector
  have hs' (p : B × FlatTorus 2) := (hF.exists_projectsOnto p).choose_spec.projectsOnto_unitVector
  have hj : ContMDiff (I.prod (𝓡 2)) (I.prod (𝓡 2)) ∞ (torusShear hf.continuous) :=
    contMDiffOn_univ.1 (isPositive_torusShear hf T₁ rfl).contMDiffOn
  let w (p : B × FlatTorus 2) (a : Fin (l * k)) : ℂ :=
    v p.1 (finProdFinEquiv.symm a).1 * unitVector (g (p.2 + f p.1)) (finProdFinEquiv.symm a).2
  have hw (p : B × FlatTorus 2) : ProjectsOnto (vectorLine g (v p.1) (p.2 + f p.1)) (w p) :=
    .tensor ⟨hv1 p.1, fun _ _ => rfl⟩ (hs _)
  let R (p : B × FlatTorus 2) : Matrix (Fin (l * k)) (Fin k) ℂ :=
    .of fun a b => v p.1 (finProdFinEquiv.symm a).1 * g (p.2 + f p.1) (finProdFinEquiv.symm a).2 b
  have hR (a : Fin (l * k)) (b : Fin k) : ContMDiff (I.prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ fun p => R p a b :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp (((hv _).comp contMDiff_fst).prodMk_space
      ((hg.contMDiff _ _).comp (contMDiff_snd.comp hj)))
  have h1 := isCovered_lineTurn (F' := F) (F := oddTorus.ofSnd T₁) (U' := fun _ => .refl ℝ ℍ[ℝ])
    (U := fun p => U p.2) (s := fun p => unitVector (g p.2))
    (fun _ _ _ => rfl) hs' hF.isSmooth_I hF.isSmooth_vector (fun p => hU.map_mul p.2)
    (fun p => hs p.2)
    (MetricBundle.isSmooth_iff.2 fun p => (hU.isSmooth_I.isSmoothAt p.2).ofSnd)
    (fun a => MetricBundle.isSmooth_iff.2 fun p => ((hU.isSmooth_vector a).isSmoothAt p.2).ofSnd)
    (j := (torusShear hf.continuous).toOpenPartialHomeomorph) hj.contMDiffOn
    (fun a b => (hR a b).contMDiffOn)
    (c := fun p => linePhase (w p) (unitVector (vectorLine g (v p.1) (p.2 + f p.1))))
    fun p _ a b => by
      have h2 := (hs (p.2 + f p.1)).apply_eq (finProdFinEquiv.symm a).2 b
      have h3 := (hw p).linePhase_mul (hs' p) a
      simp only [R, Matrix.of_apply]
      rw [h2, ← h3]
      change _ = _ * (v p.1 _ * unitVector (g (p.2 + f p.1)) _) *
        conj (unitVector (g (p.2 + f p.1)) b)
      ring
  convert h1 using 2 with p
  exact LinearIsometryEquiv.ext fun _ => rfl

/-- **The connection** which comes from the twisted bundle over the torus. -/
theorem exists_isPulledBack_vectorTurn [FiniteDimensional ℝ E] (hU : oddTorus.IsLineBy g U)
    (hv : ∀ a, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => v x a) (hQ : ∀ x, ProjectsOnto (Q x) (v x))
    (hf : ContMDiff I (𝓡 2) ∞ f) (hT : T.frame = (T₁.prod squareTorus).frame)
    (hF : F.ConsistsOf fun p => tensorLine (Q p.1) (g (p.2 + f p.1))) :
    ∃ (A : _) (hA : F.IsConnection A), IsPulledBack hA oddTorus (fun p => p.2 + f p.1)
      fun p => vectorTurn g U (v p.1) (p.2 + f p.1) := by
  have hQ' : Q = fun x => .of fun a b => v x a * conj (v x b) :=
    funext fun x => Matrix.ext (hQ x).apply_eq
  obtain ⟨A, hA, h⟩ := exists_isPulledBack (isCovered_vectorTurn (T₁ := T₁) hU hv
    (fun x => (hQ x).sum_eq) hf (hQ' ▸ hF)) (isPositive_torusShear hf T₁ hT) rfl fun y p q => by
      simp [vectorTurn, lineTurn_mul, hU.map_mul]
  exact ⟨A, hA, h.snd⟩

end QuaternionBundle

end FurtherProofs.InstantonKnot
