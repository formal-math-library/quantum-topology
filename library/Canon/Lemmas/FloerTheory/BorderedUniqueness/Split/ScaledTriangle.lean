/-
Triangles for structures scaled by a function of the point of the triangle.
-/
import Canon.Lemmas.FloerApplications.Based.TRI.PolygonAvoid
import Canon.Lemmas.FloerApplications.Based.TRI.RestrictedPoints
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleEnergy
import Canon.Lemmas.FloerAnalysis.Stab.SplitPath
import Canon.Lemmas.FloerAnalysis.TRI.EnergyBound
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.TriangleTaming

/-!
# Triangles for scaled families

The part of a triangle in a split piece solves, at the point `z`, the equation of a family over
the triangle scaled towards the complex structure by a number `c z` in `[0, 1]` given by the other
part.  All these structures are the complex one near the diagonal and are tamed with one constant,
so such a triangle has no negative multiplicity, avoids a neighbourhood of the basepoints when its
class does, and has energy bounded by its multiplicities at the marked points.

## Main results

* `FloerTheory.BorderedUniqueness.exists_scaledFamily_taming`: the constant of taming.
* `FloerTheory.BorderedUniqueness.IsScaledTriangle.multiplicity_nonneg`: the multiplicities.
* `FloerTheory.BorderedUniqueness.exists_avoid_of_isScaledTriangle`: the points that are avoided.
* `FloerTheory.BorderedUniqueness.exists_energy_le_of_isScaledTriangle`: the energy bound.
-/

open Set Metric Filter Function HeegaardFloer FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {P : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {F : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- The triangle is smooth off the vertices and solves, at the point `z`, the equation of the
family `F` scaled towards the complex structure by `c z ∈ [0, 1]`. -/
structure IsScaledTriangle
    (F : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (c : ℂ → ℝ) (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) : Prop where
  /-- The amount of scaling is a number of `[0, 1]`. -/
  mem_Icc : ∀ z ∈ ball (0 : ℂ) 1, c z ∈ Icc (0 : ℝ) 1
  /-- The triangle is smooth off the vertices. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u) puncturedTriangle
  /-- It solves the equation of the scaled structures. -/
  equation : ∀ z ∈ ball (0 : ℂ) 1, planeDeriv (diskExtension u) z Complex.I =
    Scaling.scaledPath (fun _ _ => c z) (fun _ => F z) 0 (diskExtension u z)
      (planeDeriv (diskExtension u) z 1)

variable {c : ℂ → ℝ} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

/-- The open disc lies in the punctured triangle. -/
theorem ball_subset_puncturedTriangle : ball (0 : ℂ) 1 ⊆ puncturedTriangle := fun z hz =>
  ⟨ball_subset_closedBall hz, fun hzv => by
    simp only [mem_insert_iff, mem_singleton_iff] at hzv
    rcases hzv with rfl | rfl | rfl <;> simp at hz⟩

/-- A scaled triangle is smooth inside. -/
theorem IsScaledTriangle.contMDiffOn_ball (hu : IsScaledTriangle F c u) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u) (ball 0 1) :=
  hu.contMDiffOn.mono ball_subset_puncturedTriangle

variable (hF : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (P 0) (P 1) (P 2) T F)

include hF in
/-- The scaled structures are the complex one near the diagonal. -/
theorem scaledFamily_apply_of_mem {z : ℂ} (hz : z ∈ puncturedTriangle) (a : ℝ)
    {x : SymmetricProductSpace D.Surface D.d} (hx : x ∈ Δ.nearDiagonal) (v : Fin D.d → ℂ) :
    Scaling.scaledPath (fun _ _ => a) (fun _ => F z) 0 x v = Complex.I • v :=
  Scaling.scaledPath_apply_of_eq ((hF.2.1 z hz).1.2.2.1 0 ⟨le_rfl, zero_le_one⟩ x hx) v

include hF in
/-- The scaled structures are smooth in the point, the amount of scaling and the tangent
vector. -/
theorem contMDiffOn_scaledFamily :
    ContMDiffOn (𝓘(ℝ, ℂ × ℝ).prod 𝓘(ℝ, Fin D.d → ℂ).tangent) 𝓘(ℝ, Fin D.d → ℂ).tangent ∞
      (fun a : (ℂ × ℝ) × TangentBundle 𝓘(ℝ, Fin D.d → ℂ)
          (SymmetricProductSpace D.Surface D.d) =>
        (⟨a.2.1, Scaling.scaledPath (fun _ _ => a.1.2) (fun _ => F a.1.1) 0 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)))
      ((puncturedTriangle ×ˢ Icc (0 : ℝ) 1) ×ˢ univ) := by
  obtain ⟨-, hdiag, -, hg⟩ := Δ.data_conditions
  have hu : ∀ z ∈ puncturedTriangle, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      IsUnit (Scaling.modelMap (F z x) + Scaling.mulI (Fin D.d → ℂ)) ∧
        IsUnit (1 + t • Scaling.deviation (Scaling.modelMap (F z x))) := fun z hz t ht x =>
    Stab.isUnit_scaling hdiag hg (hF.2.1 z hz).1.2 (s := 0) ⟨le_rfl, zero_le_one⟩ ht x
  refine Scaling.contMDiffOn_of_coefficients_param
    (J := fun q : ℂ × ℝ => Scaling.scaledPath (fun _ _ => q.2) (fun _ => F q.1) 0) fun x₀ => ?_
  have hc := contDiffOn_coefficients_family hF.1 x₀
  rintro ⟨⟨z, t⟩, y⟩ ⟨⟨hz, ht⟩, hy⟩
  have key : ∀ q ∈ (puncturedTriangle ×ˢ Icc (0 : ℝ) 1) ×ˢ
      (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target,
      PathCoefficients.coefficients
          (fun _ => Scaling.scaledPath (fun _ _ => q.1.2) (fun _ => F q.1.1) 0) x₀ ((0 : ℝ), q.2) =
        Scaling.scaleToI q.1.2
          (PathCoefficients.coefficients (fun _ => F q.1.1) x₀ ((0 : ℝ), q.2)) := fun q hq =>
    (Scaling.coefficients_scaledPath (ρ := fun _ _ => q.1.2) (J := fun _ => F q.1.1) x₀ hq.2
      (hu _ hq.1.1 _ hq.1.2 _).1 (hu _ hq.1.1 _ hq.1.2 _).2).2.2
  obtain ⟨h1, h2, -⟩ := Scaling.coefficients_scaledPath (ρ := fun _ _ => t) (J := fun _ => F z)
    x₀ (s := 0) hy (hu z hz t ht _).1 (hu z hz t ht _).2
  have hc' : ContDiffWithinAt ℝ ∞ (fun q : (ℂ × ℝ) × (Fin D.d → ℂ) =>
        PathCoefficients.coefficients (fun _ => F q.1.1) x₀ ((0 : ℝ), q.2))
      ((puncturedTriangle ×ˢ Icc (0 : ℝ) 1) ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)
      ((z, t), y) :=
    ContDiffWithinAt.comp (g := fun a : ℂ × (Fin D.d → ℂ) =>
        PathCoefficients.coefficients (fun _ => F a.1) x₀ ((0 : ℝ), a.2))
      (f := fun q : (ℂ × ℝ) × (Fin D.d → ℂ) => (q.1.1, q.2)) ((z, t), y) (hc (z, y) ⟨hz, hy⟩)
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffAt.contDiffWithinAt
      fun q hq => ⟨hq.1.1, hq.2⟩
  exact (ContDiffAt.comp_contDiffWithinAt
    (g := fun w : ℝ × ((Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) => Scaling.scaleToI w.1 w.2)
    (f := fun q : (ℂ × ℝ) × (Fin D.d → ℂ) =>
      (q.1.2, PathCoefficients.coefficients (fun _ => F q.1.1) x₀ ((0 : ℝ), q.2)))
    ((z, t), y) (Scaling.contDiffAt_scaleToI h1 h2)
    ((contDiff_snd.comp contDiff_fst).contDiffAt.contDiffWithinAt.prodMk hc')).congr key
      (key _ ⟨⟨hz, ht⟩, hy⟩)

include hF in
/-- **One constant of taming** serves all points of the triangle and all amounts of scaling. -/
theorem exists_scaledFamily_taming :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ puncturedTriangle, ∀ a ∈ Icc (0 : ℝ) 1,
      ∀ p : Fin D.d → D.Surface, Injective p → ∀ v w : Fin D.d → ℂ,
        mkDeriv p w = Scaling.scaledPath (fun _ _ => a) (fun _ => F z) 0
          (SymmetricProductSpace.mk p) (mkDeriv p v) →
        0 ≤ ∑ k, Δ.metric.inner (p k) (Complex.I * v k) (w k) ∧
        ∑ k, (Δ.metric.inner (p k) (v k) (v k) + Δ.metric.inner (p k) (w k) (w k)) ≤
          C * ∑ k, Δ.metric.inner (p k) (Complex.I * v k) (w k) := by
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  obtain ⟨n, hn⟩ := exists_core_representative (S := D.Surface) (d := D.d)
    (a := range ∘ D.curve i) (b := range ∘ D.curve j) (c := range ∘ D.curve l)
    (B := Δ.marked) (V := Δ.nearDiagonal) (g := Δ.metric) T
  have hsub : FamilySpace.triangleCore n ×ˢ Icc (0 : ℝ) 1 ⊆ puncturedTriangle ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono (FamilySpace.triangleCore_subset n) subset_rfl
  obtain ⟨C, hC0, hC⟩ := exists_forall_sum_sq_le_taming_of_isCompact Δ.metric hV hdiag hg
    ((FamilySpace.isCompact_triangleCore n).prod isCompact_Icc)
    (J := fun q : ℂ × ℝ => Scaling.scaledPath (fun _ _ => q.2) (fun _ => F q.1) 0)
    ((contMDiffOn_scaledFamily Δ hF).continuousOn.mono (prod_mono hsub subset_rfl))
    (fun q hq x hx v => scaledFamily_apply_of_mem Δ hF (hsub hq).1 q.2 hx v)
    fun q hq p hp v w hv hvw => by
      obtain ⟨B, hs, hI, hpos, ⟨hsq, hB⟩, htame⟩ := Scaling.exists_form hdiag hg
        (hF.2.1 _ (hsub hq).1).1.2 (s := 0) ⟨le_rfl, zero_le_one⟩ hp
      exact htame _ (fun a ha => Scaling.scaleToI_pos B hs hI hpos hsq hB hq.2 ha) v w hv hvw
  refine ⟨C, hC0, fun z hz a ha => ?_⟩
  obtain ⟨z', hz', hFz⟩ := hn z hz
  rw [← hFz hF]
  exact hC (z', a) ⟨hz', ha⟩

variable {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
  (hW : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) x.1 y.1 v.1 u)

include hF in
/-- **Positivity.**  The class of a scaled triangle has no negative multiplicity off the circles,
and these are bounded by a bound at the marked points. -/
theorem IsScaledTriangle.multiplicity_nonneg (hu : IsScaledTriangle F c u) {p : D.Surface}
    (hp : p ∉ ⋃ a, familySet D.curve a) {m : ℤ}
    (hm : IsTriangleMultiplicity p (Quot.mk _ ⟨u, hW⟩ : D.TriClass x y v) m) :
    0 ≤ m ∧ ∀ M : ℤ, (∀ z ∈ Δ.marked, ∀ m',
      IsTriangleMultiplicity z (Quot.mk _ ⟨u, hW⟩ : D.TriClass x y v) m' → m' ≤ M) → m ≤ M := by
  obtain ⟨hV, -, hB, -⟩ := Δ.data_conditions
  have hiff : ∀ {p}, p ∉ ⋃ a, familySet D.curve a → ∀ {m}, IsTriangleMultiplicity p
      (Quot.mk _ ⟨u, hW⟩ : D.TriClass x y v) m ↔
        HasDiscWinding SymmetricProductSpace.mk p (diskExtension u) m := fun hp =>
    isTriangleMultiplicity_mk_iff (D.notMem_circle hp i) (D.notMem_circle hp j)
      (D.notMem_circle hp l) hW
  obtain ⟨h0, hle⟩ := discWinding_nonneg_and_le (N := ⋃ a, familySet D.curve a)
    (B := Δ.marked) Δ.meetsEveryRegion hV hB
    (J := fun z => Scaling.scaledPath (fun _ _ => c z) (fun _ => F z) 0)
    (fun z hz x hx => scaledFamily_apply_of_mem Δ hF (ball_subset_puncturedTriangle hz) _ hx)
    hu.contMDiffOn_ball hu.equation
    (fun z hz q hq => MultiAnalyticData.mem_circles_of_isWhitneyTriangle hW hz hq)
      hp ((hiff hp).1 hm)
  exact ⟨h0, fun M hM => hle M fun z hz hzoff m' hm' => hM z hz m' ((hiff hzoff).2 hm')⟩

include hF in
/-- **The points that are avoided.**  An open set about the basepoints is avoided by all scaled
triangles of classes free of them. -/
theorem exists_avoid_of_isScaledTriangle :
    ∃ O : Set D.Surface, IsOpen O ∧ (∀ m, D.w m ∈ O) ∧
      ∀ (c : ℂ → ℝ) (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
        IsScaledTriangle F c u → ∀ (x : D.Generator i j) (y : D.Generator j l)
          (v : D.Generator i l) (hW : IsWhitneyTriangle (torus (range ∘ D.curve i))
            (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 u),
        IsWFreeTriangle D.w (Quot.mk _ ⟨u, hW⟩ : D.TriClass x y v) →
        ∀ z, ∀ p ∈ SymmetricProductSpace.points (u z), p ∉ O := by
  obtain ⟨O, hO, hw, hmain⟩ := Δ.exists_avoid_basepoints_polygon
  refine ⟨O, hO, hw, fun c u hu x y v hW hfree => hmain
    (fun z => Scaling.scaledPath (fun _ _ => c z) (fun _ => F z) 0) u
    (fun z hz x hx v => scaledFamily_apply_of_mem Δ hF (ball_subset_puncturedTriangle hz) _ hx v)
    hu.contMDiffOn_ball hu.equation
    (fun z hz q hq => MultiAnalyticData.mem_circles_of_isWhitneyTriangle hW hz hq)
    fun m => ?_⟩
  have hm : D.w m ∉ ⋃ a, familySet D.curve a := fun h => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 h
    exact D.w_notMem m a ha
  exact (isTriangleMultiplicity_mk_iff (D.notMem_circle hm i) (D.notMem_circle hm j)
    (D.notMem_circle hm l) hW).1 ((hfree m 0).2 rfl)

include hF in
/-- **The energy bound.**  One constant serves all the triangles of finite energy scaled by any
functions: the energy is at most the constant times a bound of the multiplicities at the marked
points. -/
theorem exists_energy_le_of_isScaledTriangle
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun q : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q) :
    ∃ K : ℝ≥0, ∀ (c : ℂ → ℝ) (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsScaledTriangle F c u → ∀ (x : D.Generator i j) (y : D.Generator j l)
        (v : D.Generator i l) (hW : IsWhitneyTriangle (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 u),
      energy G (ball 0 1) (diskExtension u) ≠ ⊤ → ∀ M : ℕ,
      (∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z
        (Quot.mk _ ⟨u, hW⟩ : D.TriClass x y v) m → m ≤ (M : ℤ)) →
      energy G (ball 0 1) (diskExtension u) ≤ K * M := by
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  obtain ⟨C₁, h₁, hC₁⟩ := exists_scaledFamily_taming Δ hF
  obtain ⟨C, hC0, hC⟩ := exists_isTamedField_of_taming (g := Δ.metric) G hV hdiag h₁
  lift C to ℝ≥0 using hC0.le
  obtain ⟨K, hK⟩ := exists_energy_le_of_windings (g := Δ.metric) G hg
  refine ⟨C * K, fun c u hu x y v hW hfin M hM => ?_⟩
  rw [ENNReal.coe_mul]
  refine hK Δ.nearDiagonal C (fun z => Scaling.scaledPath (fun _ _ => c z) (fun _ => F z) 0) u hV
    hdiag hu.contMDiffOn_ball (fun z hz => ?_) hu.equation _
    (MultiAnalyticData.isChartNull_circles D)
    (fun z hz q hq => MultiAnalyticData.mem_circles_of_isWhitneyTriangle hW hz hq)
    ⟨1, by simp, ?_⟩ hfin M
    fun p hp m hm => (hu.multiplicity_nonneg Δ hF hW hp
      ((isTriangleMultiplicity_mk_iff (D.notMem_circle hp i) (D.notMem_circle hp j)
        (D.notMem_circle hp l) hW).2 hm)).2 M hM
  · have hz' := ball_subset_puncturedTriangle hz
    exact ⟨hC _ (hC₁ z hz' _ (hu.mem_Icc z hz)),
      fun x hx => scaledFamily_apply_of_mem Δ hF hz' _ hx⟩
  · have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    obtain ⟨q, hq, hqv⟩ := hW.2.2.2.1 ⟨1, h1⟩ (by simp) (by simp)
    rw [diskExtension, dif_pos h1, ← hqv, SymmetricProductSpace.nodup_points_mk]
    exact not_not.1 fun h => disjoint_left.1 (Δ.disjoint_closure i)
      (subset_closure (hdiag ⟨q, h, rfl⟩)) ⟨q, hq, rfl⟩

end FloerTheory.BorderedUniqueness

end
