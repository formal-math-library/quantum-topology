/-
The closest generators of a generator are joined by discs.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ArcLifts
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.MeridianTurns
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.LongitudeRegions
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.TriangleTurns

/-!
# The closest generators of a generator

In a triple of the zero surgery two triangles start in one generator.  The arcs between their third
vertices turn along the meridian as often as the difference of their multiplicities at the two
basepoints changes.  All other middle circles are translates of circles of the last family.  So any
two closest generators of a generator are joined by a class of discs.

## Main results

* `FurtherNotions.KnotFloer.IsZeroSurgeryTriple.exists_angles_of_triangles`: the arcs.
* `FurtherNotions.KnotFloer.IsZeroSurgeryTriple.nonempty_whitneyClass`: the class of discs.
-/

open scoped Topology Real Manifold ContDiff
open Set Filter Function HeegaardFloer FloerAnalysis Manifold3
open HeegaardFloer.CurveFamily (IsCurveFamily)
open FloerAnalysis.Surgery (IsCircleLift)

noncomputable section

namespace FurtherNotions.KnotFloer.IsZeroSurgeryTriple

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {w z : S} {i j : Fin d} {P : S → ℤ}
  (h : IsZeroSurgeryTriple a b c w z i j P)
include h

/-- The middle circles are closed curves. -/
theorem isCurveFamily_middle : IsCurveFamily b :=
  h.isTwoHandleTriple.1.1.2.2.1.isCurveFamily

/-- **The degrees along the translates.** -/
theorem exists_degree_eq_mul {k : Fin d} (hk : k ≠ i) : ∃ (l : Fin d) (κ : ℤ), ∀ u : C(S, Circle),
    Circle.degree (u.comp ⟨b k, h.isCurveFamily_middle.continuous k⟩) =
      Circle.degree (u.comp ⟨c l, h.isTwoHandleTriple.1.1.2.2.2.1.isCurveFamily.continuous l⟩) *
        κ := by
  obtain ⟨⟨-, -, -, hc, -⟩, σ, L, hL, hdis, -, htwo⟩ := h.isTwoHandleTriple.1
  have hij := h.ncard_eq_one
  obtain rfl : j = σ i := by
    by_contra hji
    rw [(hdis i j hji).inter_eq, ncard_empty] at hij
    exact zero_ne_one hij
  have hi : i ∈ L := by
    by_contra hi
    rw [(htwo i hi).1] at hij
    exact absurd hij (by norm_num)
  obtain ⟨r, rfl⟩ := Finset.card_eq_one.1 hL
  obtain ⟨-, F, hF, hF0, -, hF1, -⟩ := htwo k fun hkr =>
    hk ((Finset.mem_singleton.1 hkr).trans (Finset.mem_singleton.1 hi).symm)
  exact ⟨σ k, exists_degree_eq_mul_of_homotopic (h.isCurveFamily_middle.continuous k)
    (hc.1 (σ k)).isEmbedding hF hF0 fun s => hF1 ▸ mem_range_self s⟩

/-- **Arcs between the third vertices of two triangles.** -/
theorem exists_angles_of_triangles {s t : Circle} (hst : b i s = c j t)
    {x θ θ' y v : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ')
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y)
    (ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ' v)
    {nw nz nw' nz' : ℤ} (hnw : IsTriangleMultiplicity w ψ nw) (hnz : IsTriangleMultiplicity z ψ nz)
    (hnw' : IsTriangleMultiplicity w ψ' nw') (hnz' : IsTriangleMultiplicity z ψ' nz') :
    ∃ (sa ea sc ec : Fin d → ℝ) (N : Fin d → ℤ),
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (sa k))) = y ∧
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (ea k))) = v ∧
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (sc k))) = v ∧
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (ec k))) = y ∧
      N i = crossingSign (b i) (c j) s t * (nw' - nz' - (nw - nz)) ∧
      ∀ (u : C(S, Circle)) (Ha Hc : Fin d → ℝ → ℝ), (∀ k, IsCircleLift u (a k) (Ha k)) →
        (∀ k, IsCircleLift u (c k) (Hc k)) →
          ∑ k, (Ha k (ea k) - Ha k (sa k)) + ∑ k, (Hc k (ec k) - Hc k (sc k)) =
            -((∑ k, N k * Circle.degree (u.comp ⟨b k, h.isCurveFamily_middle.continuous k⟩) : ℤ) *
              (2 * π)) := by
  have hTw := h.isTwoHandleTriple.1.1
  have hTz := h.isTwoHandleTriple.2.1
  have ha := hTw.2.1.isCurveFamily
  have hb := h.isCurveFamily_middle
  have hc := hTw.2.2.2.1.isCurveFamily
  obtain ⟨s', t', m, hst', hij, hm, hside⟩ := h.crosses
  obtain rfl : s = s' := hb.injective i (hij.subset ⟨mem_range_self s, t, hst.symm⟩)
  obtain rfl : t = t' := hc.injective j (hst.symm.trans hst')
  obtain ⟨m, rfl⟩ := Circle.exp_surjective m
  have hoff : ∀ {p}, IsPointedTriple a b c p → p ∈ offTriple a b c := fun hT h' =>
    h'.elim (fun h' => h'.elim hT.2.1.2.2.2 hT.2.2.1.2.2.2) hT.2.2.2.1.2.2.2
  have hmul : ∀ {p}, IsPointedTriple a b c p → ∃ n, IsClassMultiplicity (range ∘ b) (range ∘ c) p
      φ n := fun {p} hT => CLS.exists_hasClassMultiplicity
    (fun k hk => hT.2.2.1.2.2.2 (mem_iUnion.2 ⟨k, hk⟩))
    (fun k hk => hT.2.2.2.1.2.2.2 (mem_iUnion.2 ⟨k, hk⟩)) φ
  obtain ⟨mw, hmw⟩ := hmul hTw
  obtain ⟨mz, hmz⟩ := hmul hTz
  obtain rfl := h.eq_of_disc φ hmw hmz
  have hε := hTw.2.2.2.2.2.2.1 i j s t hst
  have hε1 : crossingSign (b i) (c j) s t = 1 ∨ crossingSign (b i) (c j) s t = -1 := by
    rcases lt_trichotomy (starRingEnd ℂ (velocity (b i) s) * velocity (c j) t).im 0 with h | h | h
    · exact .inr (by rw [crossingSign, sign_neg h]; rfl)
    · exact absurd (by rw [crossingSign, h, sign_zero]; rfl) hε
    · exact .inl (by rw [crossingSign, sign_pos h]; rfl)
  have key : ∀ r : ℝ, besideCurve (b i) (Circle.exp m) r = sidePoint (b i) m r := fun _ => rfl
  simp only [key] at hside
  rcases hε1 with hs | hs
  · obtain ⟨sa, ea, sc, ec, N, h₁, h₂, h₃, h₄, hN, hu⟩ :=
      KnotFloer.exists_angles_of_triangles ha hb hc hm (hoff hTw) (hoff hTz)
        (by simpa [hs] using hside) φ ψ ψ' hmw hmz hnw hnz hnw' hnz'
    exact ⟨sa, ea, sc, ec, N, h₁, h₂, h₃, h₄, by rw [hN, hs]; ring, hu⟩
  · obtain ⟨sa, ea, sc, ec, N, h₁, h₂, h₃, h₄, hN, hu⟩ :=
      KnotFloer.exists_angles_of_triangles ha hb hc hm (hoff hTz) (hoff hTw)
        (hside.mono fun r hr => by simpa [hs, and_comm] using hr) φ ψ ψ' hmz hmw hnz hnw hnz' hnw'
    exact ⟨sa, ea, sc, ec, N, h₁, h₂, h₃, h₄, by rw [hN, hs]; ring, hu⟩

/-- **The closest generators are joined** by a class of discs. -/
theorem nonempty_whitneyClass {x v v' : SymmetricProductSpace S d} (hv : IsClosest a b c w z x v)
    (hv' : IsClosest a b c w z x v') :
    Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v') := by
  classical
  obtain ⟨θ, ψ, hθ, hnw, hnz⟩ := hv
  obtain ⟨θ', ψ', hθ', hnw', hnz'⟩ := hv'
  obtain ⟨φ, -⟩ := hθ.2 θ' hθ'.1
  obtain ⟨s, t, -, hst, -⟩ := h.crosses
  have hT := h.isTwoHandleTriple.1.1
  have hc := hT.2.2.2.1.isCurveFamily
  obtain ⟨sa, ea, sc, ec, N, h₁, h₂, h₃, h₄, hN, hu⟩ :=
    h.exists_angles_of_triangles hst φ ψ ψ' hnw hnz hnw' hnz'
  have hN0 : N i = 0 := by rw [hN]; ring
  choose! l κ hκ using fun k => h.exists_degree_eq_mul (k := k)
  -- the turns along the translates are made on the circles of the last family
  let M : Fin d → ℤ := fun q => ∑ k, if l k = q then N k * κ k else 0
  have hM : ∀ u : C(S, Circle), ∑ q, M q * Circle.degree (u.comp ⟨c q, hc.continuous q⟩) =
      ∑ k, N k * Circle.degree (u.comp ⟨b k, h.isCurveFamily_middle.continuous k⟩) := fun u => by
    simp only [M, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rcases eq_or_ne k i with rfl | hk
    · rw [hN0]; ring
    · rw [hκ k hk]; ring
  refine (FloerTheory.TorsionNonvanishing.nonempty_whitneyClass_iff_angles hT.1
    (by have := Fin.pos i; omega) hT.2.1.isCurveFamily hc).2
    ⟨sa, ea, sc, fun k => ec k + M k * (2 * π), h₁, h₂, h₃, ?_, fun u Ha Hc hHa hHc => ?_⟩
  · rw [← h₄]
    exact congrArg _ (funext fun k => congrArg (c k) (Circle.exp_eq_exp.2 ⟨M k, rfl⟩))
  · have lift : ∀ k, Hc k (ec k + M k * (2 * π)) =
        Hc k (ec k) + M k * Circle.degree (u.comp ⟨c k, hc.continuous k⟩) * (2 * π) := fun k =>
      Circle.lift_add_int_mul (f := u.comp ⟨c k, hc.continuous k⟩) (hHc k).1 (hHc k).2 _ _
    have e := hu u Ha Hc hHa hHc
    rw [← hM] at e
    simp only [lift, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at e ⊢
    push_cast at e
    linarith

end FurtherNotions.KnotFloer.IsZeroSurgeryTriple

end
