/-
Products of a closed surface and a torus as closed sums of two halves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Lines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Stretching
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ClosedSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SurfaceFactor

/-!
# Products as closed sums

A closed surface consists of two surfaces with a hole.  So its product with the torus is a closed
sum of two halves.  Their bundles consist of lines over the surfaces times translates of a line over
the torus.

## Main definitions

* `FurtherProofs.InstantonKnot.HoledMetric.IsHalf S Q f L`: the half `L` over the surface `S` with
  a hole, with the bundle of the line `Q` and of the translations `f`.
* `FurtherProofs.InstantonKnot.ClosedSum.IsProduct Z γ Q f`: the same for a closed surface.

## Main results

* `FurtherProofs.InstantonKnot.HoledMetric.exists_isHalf`: the halves.
* `FurtherProofs.InstantonKnot.IsJoined.exists_closedSum`: the closed sums.
-/

open scoped Manifold ContDiff
open Set Manifold Metric
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {g : FlatTorus 2 → Matrix (Fin 2) (Fin 2) ℂ} {hg : IsLineField (𝓡 2) g}
  {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {m : ℕ}
  {c : BoundaryCoordinates X m} {i : Fin m} {r ε : ℝ}

/-- The half `L` is the product of the surface `S` with a hole and the torus.  Its bundle consists
of the line `Q` over the surface times the line `g`, translated by `f`.  Near the hole `Q` and `f`
are trivial. -/
structure HoledMetric.IsHalf (S : HoledMetric c i r ε)
    (Q : holedSurface c i → Matrix (Fin 2) (Fin 2) ℂ) (f : holedSurface c i → FlatTorus 2)
    (L : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface c i × FlatTorus 2) (lineSlice hg) ε) : Prop where
  isLineField : IsLineField 𝓘(ℝ, ℂ) Q
  line_map (p : ℝ × FlatTorus 1) : 0 < ε * p.1 → Q (S.map p) = .single 0 0 1
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ f
  shift_map (p : ℝ × FlatTorus 1) : 0 < ε * p.1 → f (S.map p) = 0
  frame_eq : L.frame.frame = (S.frame.prod squareTorus).frame
  consistsOf : L.bundle.ConsistsOf fun p => tensorLine (Q p.1) (g (p.2 + f p.1))
  endAt_map (t : ℝ) (y : FlatTorus 1) (q : FlatTorus 2) : 0 < ε * t →
    (L.ends.endAt (.inl ())).map (t, y, q) = (S.map (t, y), q)

/-- **The halves exist.** -/
theorem HoledMetric.exists_isHalf [CompactSpace X] (S : HoledMetric c i r ε) (hε : ε * ε = 1)
    (hr : 0 < r) (hc : closedBall 0 (Real.exp (3 * r)) ⊆ (c.coord i).target)
    (hg : IsLineField (𝓡 2) g) {Q : holedSurface c i → Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : IsLineField 𝓘(ℝ, ℂ) Q) (hQS : ∀ p, -1 ≤ ε * p.1 → Q (S.map p) = .single 0 0 1)
    {f : holedSurface c i → FlatTorus 2} (hf : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ f)
    (hfS : ∀ p, -1 ≤ ε * p.1 → f (S.map p) = 0) :
    ∃ L : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface c i × FlatTorus 2) (lineSlice hg) ε,
      S.IsHalf Q f L := by
  obtain ⟨T, F, W, hT, hF, hκ, hW⟩ := S.exists_ends hε hr hc hg (N := Empty.elim)
    (ε' := Empty.elim) (hQ.tensor_translate hg hf)
    fun t y q ht => by rw [hQS (t, y) ht, hfS (t, y) ht, add_zero]
  obtain ⟨κ, h⟩ := S.frame.exists_hasPlaneFactor_prod isParallel_squareTorus
  exact ⟨⟨T, ⟨κ, hκ κ h⟩, F, W⟩, hQ, fun p hp => hQS p (by linarith), hf,
    fun p hp => hfS p (by linarith), hT, hF, hW⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {n : ℕ}
  {d : BoundaryCoordinates Y n} {j : Fin n}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {B : Type}
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B] [MeasurableSpace (B × FlatTorus 2)]
  [BorelSpace (B × FlatTorus 2)] [MeasurableSpace (holedSurface c i × FlatTorus 2)]
  [BorelSpace (holedSurface c i × FlatTorus 2)] [MeasurableSpace (holedSurface d j × FlatTorus 2)]
  [BorelSpace (holedSurface d j × FlatTorus 2)]
  {L : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface c i × FlatTorus 2) (lineSlice hg) 1}
  {R : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface d j × FlatTorus 2) (lineSlice hg) (-1)}

/-- The closed sum `Z` is the product of the closed surface `B` and the torus.  The surface contains
a long cylinder along the neck `γ`.  The bundles consist of the line `Q` over the surface times the
line `g`, translated by `f`. -/
structure ClosedSum.IsProduct (Z : ClosedSum (I.prod (𝓡 2)) (B × FlatTorus 2) L R)
    (γ : ℝ × FlatTorus 1 → B) (Q : B → Matrix (Fin 2) (Fin 2) ℂ) (f : B → FlatTorus 2) : Prop where
  isLineField : IsLineField I Q
  contMDiff : ContMDiff I (𝓡 2) ∞ f
  apply_neck (t : ℝ) (y : FlatTorus 1) : t ∈ Ioo (-1) 1 →
    Q (γ (t, y)) = .single 0 0 1 ∧ f (γ (t, y)) = 0
  consistsOf (n : ℕ) : (Z.bundle n).ConsistsOf fun p => tensorLine (Q p.1) (g (p.2 + f p.1))
  exists_frame_eq (n : ℕ) : ∃ T : MetricFrame I B 2,
    (Z.frame n).frame = (T.prod squareTorus).frame ∧ T.HasNeck (unitTorus 1) γ (2 * n + 8)

variable {S : HoledMetric c i r 1} {S' : HoledMetric d j r (-1)} {a : holedSurface c i → B}
  {a' : holedSurface d j → B} {γ : ℝ × FlatTorus 1 → B}
  {Q : holedSurface c i → Matrix (Fin 2) (Fin 2) ℂ} {f : holedSurface c i → FlatTorus 2}
  {Q' : holedSurface d j → Matrix (Fin 2) (Fin 2) ℂ} {f' : holedSurface d j → FlatTorus 2}

/-- **The closed sums exist.** -/
theorem IsJoined.exists_closedSum
    (h : IsJoined I (fun _ : Unit => S.toEnd (one_mul 1)) (fun _ => S'.toEnd (by norm_num))
      (fun _ => .refl (FlatTorus 1)) a a' fun _ => γ) (hL : S.IsHalf Q f L)
    (hR : S'.IsHalf Q' f' R) :
    ∃ (Z : ClosedSum (I.prod (𝓡 2)) (B × FlatTorus 2) L R) (Q₀ : B → Matrix (Fin 2) (Fin 2) ℂ)
      (f₀ : B → FlatTorus 2), Z.IsProduct γ Q₀ f₀ ∧ (∀ x, Q₀ (a x) = Q x ∧ f₀ (a x) = f x) ∧
        (∀ x, Q₀ (a' x) = Q' x ∧ f₀ (a' x) = f' x) ∧
        (∀ n p, p.1 ∉ S.map '' {p | 0 < p.1} →
          p ∈ (Z.neck n).left.source ∧ (Z.neck n).left p = (a p.1, p.2)) ∧
        ∀ n p, p.1 ∉ S'.map '' {p | p.1 < 0} →
          p ∈ (Z.neck n).right.source ∧ (Z.neck n).right p = (a' p.1, p.2) := by
  obtain ⟨Q₀, f₀, hQ, hf, ha, ha', hγ⟩ := h.exists_lines hL.isLineField
    (fun p hp => hL.line_map p (by linarith)) hR.isLineField
    (fun p hp => hR.line_map p (by linarith)) hL.contMDiff
    (fun p hp => hL.shift_map p (by linarith)) hR.contMDiff
    fun p hp => hR.shift_map p (by linarith)
  obtain ⟨s, s', T, F, X, W, hX, h1⟩ := h.exists_isStretching (hg := hg)
    (P := fun p => tensorLine (Q₀ p.1) (g (p.2 + f₀ p.1))) (hQ.tensor_translate hg hf)
    (fun t ht y q => by rw [(hγ t ht y).1, (hγ t ht y).2, add_zero]) hL.frame_eq
    (by simpa only [(ha _).1, (ha _).2] using hL.consistsOf)
    (fun t y q ht => hL.endAt_map t y q (by linarith)) hR.frame_eq
    (by simpa only [(ha' _).1, (ha' _).2] using hR.consistsOf)
    (fun t y q ht => hR.endAt_map t y q (by linarith))
  obtain ⟨κ₁, hκ₁⟩ := L.exists_hasPlaneFactor
  obtain ⟨κ₂, hκ₂⟩ := R.exists_hasPlaneFactor
  exact ⟨⟨T, fun n => (h1 n).2.2.2.2 κ₁ κ₂ hκ₁ hκ₂, F, s, s', X, W, hX⟩, Q₀, f₀,
    ⟨hQ, hf, fun t y ht => hγ t ht y, fun n => (h1 n).1, fun n => (h1 n).2.1⟩, ha, ha',
    fun n => (h1 n).2.2.1, fun n => (h1 n).2.2.2.1⟩

end FurtherProofs.InstantonKnot
