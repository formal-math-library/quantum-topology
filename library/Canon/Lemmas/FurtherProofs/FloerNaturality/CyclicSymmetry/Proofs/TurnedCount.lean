/-
Families over the triangle with coordinates moved deep in the ends have the same rigid triangles.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.TriangleCount
import Canon.Lemmas.FurtherProofs.FloerNaturality.CyclicSymmetry.TurnedSequence
import Canon.Lemmas.FurtherProofs.FloerNaturality.Proofs.ExhaustingTriangles

/-!
# Rigid triangles of a family with moved coordinates

With one basepoint, let discs of the paths at the vertices have positive index, and let the
triangles of a family of multiplicities at most `M` at the marked points have index at least zero
and be regular when it is zero.  Then the same holds for the family with coordinates moved
sufficiently deep in the ends, and it has as many triangles in each class of index zero.

## Main results

* `FurtherProofs.FloerNaturality.exists_compact_values_moveEnds`: the changed family takes its
  values on a compact set.
* `FurtherProofs.FloerNaturality.exists_subseq_tendsto_moveEnds`: compactness.
* `FurtherProofs.FloerNaturality.exists_tendsto_moveEnds`: regular triangles continue uniquely.
* `FurtherProofs.FloerNaturality.eventually_moveEnds_rigid`: the count and the regularity.
-/

open Complex Filter Function Metric Set FloerAnalysis HeegaardFloer
open FurtherTheory.FloerNaturality (HasPositiveIndexOn eventually_ncard_triangleModuli_eq
  exists_tendsto_unique_triangle_of_regular)
open scoped Manifold Topology ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {R : ℝ}
  (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac R K) (hR : 1 ≤ R)
include hab hbc hac hK hR

/-- **The values** of the changed family are taken on a compact set. -/
theorem exists_compact_values_moveEnds {T : ℝ} (hRT : R < T) :
    ∃ C ⊆ puncturedTriangle, IsCompact C ∧ ∀ z ∈ puncturedTriangle, ∃ z' ∈ C,
      moveEnds T (vertexPaths Jab Jbc Jac) K z = moveEnds T (vertexPaths Jab Jbc Jac) K z' := by
  have hrot := isTriangleFamily_rotateFamily_moveEnds Δ hab hbc hac hK hR hRT
  obtain ⟨C, hC, hCc, hCv⟩ := FurtherTheory.FloerNaturality.exists_compact_values
    (P := ![fun s => Jac (1 - s), Jab, fun s => Jbc (1 - s)]) fun z hz =>
      ⟨hrot.2.2.1 z hz, hrot.2.2.2.1 z hz, hrot.2.2.2.2 z hz⟩
  refine ⟨vertexShiftFun '' C, image_subset_iff.2 fun z hz =>
    vertexShiftFun_mem_puncturedTriangle (hC hz), hCc.image_of_continuousOn
      (contDiffOn_vertexShiftFun.continuousOn.mono fun z hz => (hC hz).1), fun z hz => ?_⟩
  obtain ⟨z', hz', he⟩ := hCv _ (vertexShiftFun_mem_puncturedTriangle
    (vertexShiftFun_mem_puncturedTriangle hz))
  have h3 : vertexShiftFun (vertexShiftFun (vertexShiftFun z)) = z :=
    congrArg Subtype.val (vertexShift_iterate_three ⟨z, hz.1⟩)
  refine ⟨_, mem_image_of_mem _ hz', ?_⟩
  change moveEnds T (vertexPaths Jab Jbc Jac) K (vertexShiftFun (vertexShiftFun (vertexShiftFun z)))
    = _ at he
  rwa [h3] at he

variable (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) [Subsingleton (Fin D.k)] (m₀ : Fin D.k)
  {A : Set (D.Generator i j)} {B : Set (D.Generator j l)} {C : Set (D.Generator i l)}
  (hA : HasPositiveIndexOn D Jab A) (hB : HasPositiveIndexOn D Jbc B)
  (hC : HasPositiveIndexOn D Jac C) {M : ℕ}
include hij hjl hil m₀ hA hB hC

/-- **Compactness.**  Let the coordinates be moved deeper and deeper.  Triangles of the changed
families of index at most zero and multiplicities at most `M` have a subsequence in one class of
index zero that converges to a triangle of the family. -/
theorem exists_subseq_tendsto_moveEnds
    (h0 : ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ c : D.TriClass x y v,
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c).Nonempty →
      (∀ p ∈ Δ.marked, ∀ k, IsTriangleMultiplicity p c k → k ≤ (M : ℤ)) → ∀ μ,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ → 0 ≤ μ)
    {T : ℕ → ℝ} (hlim : Tendsto T atTop atTop) {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} (hx : x ∈ A) (hy : y ∈ B) (hv : v ∈ C) {ψ : ℕ → D.TriClass x y v}
    (hμ : ∀ n, ∃ μ ≤ 0,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) (ψ n) μ)
    (hM : ∀ n, ∀ p ∈ Δ.marked, ∀ k, IsTriangleMultiplicity p (ψ n) k → k ≤ (M : ℤ))
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
      (moveEnds (T n) (vertexPaths Jab Jbc Jac) K) (ψ n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0 ∧
      (∀ p ∈ Δ.marked, ∀ k, IsTriangleMultiplicity p c k → k ≤ (M : ℤ)) ∧ (∀ n, ψ (φ n) = c) ∧
      ∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c, Tendsto (fun n => u (φ n)) atTop (𝓝 U) := by
  obtain ⟨N', e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨r, hr⟩ := eventually_atTop.1 (hlim.eventually_gt_atTop R)
  have hT := fun n => hr (n + r) (Nat.le_add_left r n)
  have hlim' := hlim.comp (tendsto_add_atTop_nat r)
  have H := isExhaustingSequence_moveEnds Δ hij hjl hil hab hbc hac hK hR hT hlim'
    (fun n => hu (n + r)) fun n => hM (n + r)
  obtain ⟨H₁, H₂, H₃⟩ :=
    hasAsymptotics_moveEnds Δ hij hjl hil hab hbc hac hK hR hT hlim' (fun a b h => he a b h) H
  obtain ⟨φ, hφ, h⟩ := H.exists_subseq_tendsto hij hjl hil hab hbc hac hK (fun n z hz p hp w =>
    (isNearlySymmetric_moveEnds Δ hK hR (hT n).le (mem_puncturedTriangle_of_mem_ball hz)).2.1 0
      (left_mem_Icc.2 zero_le_one) p hp w) (fun a b h => he a b h) H₁ H₂ H₃ hA hB hC h0 hx hy hv
        (fun n => hμ (n + r)) (fun n => hM (n + r)) m₀
  exact ⟨fun n => φ n + r, hφ.add_const r, h⟩

omit [Subsingleton (Fin D.k)] m₀ hA hB hC in
/-- **Regular triangles** of index zero continue to the changed families, in one way only. -/
theorem exists_tendsto_moveEnds {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {ψ : D.TriClass x y v}
    (hψ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0)
    {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu₀ : u₀ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ)
    (hreg : IsRegularTriangle p K (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 u₀) :
    ∃ O ∈ 𝓝 u₀, ∃ u : ℝ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
      Tendsto u atTop (𝓝 u₀) ∧ ∀ᶠ T in atTop,
        u T ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (moveEnds T (vertexPaths Jab Jbc Jac) K) ψ ∧
        IsRegularTriangle p (moveEnds T (vertexPaths Jab Jbc Jac) K) (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 (u T) ∧
        ∀ w ∈ O, w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (moveEnds T (vertexPaths Jab Jbc Jac) K) ψ →
          w = u T := by
  have hends := eq_vertexPaths (zero_le_one.trans hR) hK.2.2.1 hK.2.2.2.1 hK.2.2.2.2
  have hP : ∀ k, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (vertexPaths Jab Jbc Jac k) := fun k => by
    fin_cases k
    exacts [hab.1, hbc.1, (isNearlySymmetricPathFor_reverse Δ hac).1]
  -- all depths beyond `R`
  set τ : ℝ → ℝ := fun T => max T (R + 1)
  have hτ : ∀ T, R < τ T := fun T => (lt_add_one R).trans_le (le_max_right _ _)
  have hτlim : Tendsto τ atTop atTop := tendsto_atTop_mono (fun T => le_max_left _ _) tendsto_id
  have hsym := fun T z (hz : z ∈ puncturedTriangle) =>
    isNearlySymmetric_moveEnds Δ hK hR (hτ T).le hz
  obtain ⟨N', e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨O, hO, u, hu, hev⟩ := exists_tendsto_unique_triangle_of_regular Δ hij hjl hil hp hp' hab
    hbc hac hK hψ hu₀ hreg (he l j hjl.symm) (fun T => contDiffOn_coefficients_family
      (contMDiffOn_moveEnds hR (hτ T) hends hP hK.1))
    (fun T z hz => (hsym T z hz).1.1 0 (left_mem_Icc.2 zero_le_one)) (fun T b z hz q hq => by
      have : Nontrivial (Fin N) := ⟨i, j, hij⟩
      obtain ⟨b', hb'⟩ := exists_ne b
      exact Δ.exists_straightening hb'.symm hb' (l := b) (hsym T z hz) (Or.inl rfl) hq)
    (fun T => exists_compact_values_moveEnds Δ hab hbc hac hK hR (hτ T))
    (comeTogether_moveEnds hR hP hends hτlim) (Eventually.of_forall fun T w hw =>
      exists_isPieceTriangle_moveEnds Δ hij hjl hil hab hbc hac hK hR (he l j hjl.symm) (hτ T) hw)
  refine ⟨O, hO, u, hu, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (R + 1)] with T h hT
  rwa [show τ T = T from max_eq_left hT] at h

/-- **The count and the regularity.**  Let the triangles of the family with corners in `A`, `B`, `C`
and multiplicities at most `M` have index at least zero, and be regular when it is zero.  When the
coordinates are moved sufficiently deep in the ends, the same holds for the changed family, and each
such class of index zero has finitely many triangles, as many as for the family. -/
theorem eventually_moveEnds_rigid {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (h0 : ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ, ∀ μ,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
      0 ≤ μ ∧ (μ = 0 → IsRegularTriangle p K (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 u)) :
    ∀ᶠ T in atTop, ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
      (∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (moveEnds T (vertexPaths Jab Jbc Jac) K) ψ, ∀ μ,
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
        0 ≤ μ ∧ (μ = 0 → IsRegularTriangle p (moveEnds T (vertexPaths Jab Jbc Jac) K)
          (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
          x.1 y.1 v.1 u)) ∧
      (IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
        (triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
            (moveEnds T (vertexPaths Jab Jbc Jac) K) ψ).Finite ∧
          (triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
            (moveEnds T (vertexPaths Jab Jbc Jac) K) ψ).ncard =
            (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ).ncard) := by
  have hcomp := fun {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} (hx : x ∈ A)
      (hy : y ∈ B) (hv : v ∈ C) {ψ : ℕ → D.TriClass x y v} hμ hM {t : ℕ → ℝ}
      (ht : Tendsto t atTop atTop) {u} hu =>
    exists_subseq_tendsto_moveEnds Δ hab hbc hac hK hR hij hjl hil m₀ hA hB hC (M := M)
      (fun x hx y hy v hv ψ ⟨u, hu⟩ hle μ hμ => (h0 x hx y hy v hv ψ hle u hu μ hμ).1) ht hx hy hv
      (ψ := ψ) hμ hM (u := u) hu
  have key : ∀ (x : A) (y : B) (v : C),
      (∀ᶠ T in atTop, ∀ ψ : D.TriClass x.1 y.1 v.1,
        (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
        ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (moveEnds T (vertexPaths Jab Jbc Jac) K) ψ, ∀ μ,
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ → 0 ≤ μ) ∧
      ∀ᶠ T in atTop, ∀ ψ ∈ {ψ : D.TriClass x.1 y.1 v.1 |
        (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) ∧
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0},
        (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (moveEnds T (vertexPaths Jab Jbc Jac) K) ψ).Finite ∧
        (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (moveEnds T (vertexPaths Jab Jbc Jac) K) ψ).ncard =
          (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ).ncard ∧
        ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (moveEnds T (vertexPaths Jab Jbc Jac) K) ψ,
          IsRegularTriangle p (moveEnds T (vertexPaths Jab Jbc Jac) K) (torus (range ∘ D.curve i))
            (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1.1 y.1.1 v.1.1 u :=
      fun x y v => by
    refine ⟨?_, eventually_ncard_triangleModuli_eq Δ hij (fun ψ hψ u₀ hu₀ =>
      exists_tendsto_moveEnds Δ hab hbc hac hK hR hij hjl hil hp hp' hψ.2 hu₀
        ((h0 x x.2 y y.2 v v.2 ψ hψ.1 u₀ hu₀ 0 hψ.2).2 rfl)) fun t ψ u ht hψ => ?_⟩
    · by_contra hnot
      obtain ⟨t, ht, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
      push Not at hbad
      choose ψ hψ u hu μ hμ hneg using hbad
      obtain ⟨φ, -, c, hc, -, hψc, -⟩ := hcomp x.2 y.2 v.2 (fun n => ⟨μ n, (hneg n).le, hμ n⟩) hψ ht
        hu
      obtain ⟨ν, -, huniq⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
        (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
        (D.transverse j l hjl) (D.transverse i l hil) c
      have h1 := (huniq _ (hψc 0 ▸ hμ (φ 0))).trans (huniq _ hc).symm
      exact (hneg (φ 0)).ne h1
    · obtain ⟨φ, hφ, c, hc, hcM, -, U, hU, hlim⟩ := hcomp x.2 y.2 v.2
        (fun n => ⟨0, le_rfl, (hψ n).1.2⟩) (fun n => (hψ n).1.1) ht fun n => (hψ n).2
      exact ⟨φ, hφ, c, ⟨hcM, hc⟩, U, hU, hlim⟩
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  filter_upwards [
    eventually_all.2 fun x => eventually_all.2 fun y => eventually_all.2 fun v => (key x y v).1,
    eventually_all.2 fun x => eventually_all.2 fun y => eventually_all.2 fun v => (key x y v).2]
    with T h₁ h₂ x hx y hy v hv ψ hψ
  have h₁' := h₁ ⟨x, hx⟩ ⟨y, hy⟩ ⟨v, hv⟩ ψ hψ
  have h₂' := h₂ ⟨x, hx⟩ ⟨y, hy⟩ ⟨v, hv⟩ ψ
  exact ⟨fun u hu μ hμ => ⟨h₁' u hu μ hμ, fun h => (h₂' ⟨hψ, h ▸ hμ⟩).2.2 u hu⟩,
    fun h => ⟨(h₂' ⟨hψ, h⟩).1, (h₂' ⟨hψ, h⟩).2.1⟩⟩

end FurtherProofs.FloerNaturality
