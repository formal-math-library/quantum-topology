/-
The low triangles of long necks are pairs for short parameters.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Fit
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.Triangles
import Canon.Lemmas.FurtherProofs.NeckTriangles.MarkCutoffs
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.LowCrossings
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ThinCircles

/-!
# Long necks are split

Let the triangles of low index of long necks lie in the image of `Θ`.  For short parameters the
pairs of a low triangle of the surface and a triangle of the torus lie in its domain, so that the
low triangles of the necks are these pairs.  This applies to the circles of a thin triple, which
have one triangle.

## Main definitions

* `FurtherProofs.NeckTriangles.MarkedCircles.HasNearTriangles`: the condition on the torus.

## Main results

* `FurtherProofs.NeckTriangles.TripleSetup.eventually_hasSplitTriangles`: long necks are split.
* `FurtherProofs.NeckTriangles.hasNearTriangles_thinCircles`: thin circles.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold NNReal ENNReal Real

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0} {O : Set (SymmetricProductSpace D.Surface D.d)}

/-- The holomorphic triangles of the torus of index at most zero are finitely many and near the
cross. -/
structure MarkedCircles.HasNearTriangles (T : MarkedCircles) : Prop where
  /-- They are finitely many. -/
  finite : {e | T.IsTriangle e}.Finite
  /-- They are near the cross. -/
  mem_crossNbhd : ∀ e, T.IsTriangle e → ∀ z, e z ∈ crossNbhd 1

variable (hT : T.HasNearTriangles) (hk : D.k = 1) {N : ℕ} (hN : HasLowTriangleBound D V N)
  (hO : IsOpen O) (hξ : ∀ ξ ∈ S.crossings, ξ ∈ O)
include hT hk hN hO hξ

/-- **Pairs fit**: for short parameters the pairs of a low triangle of the surface and one of the
torus are in the domain of `Θ`. -/
theorem TripleSetup.eventually_mem_source : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    ∀ u ∈ {u | IsLowTriangle K (V 0 1) (V 1 2) (V 0 2) 0 u}, ∀ e ∈ {e | T.IsTriangle e},
      ∀ ρ χ c hc hdis β Δ' J' K' Θ, IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ →
        ∀ z, sumTuple (u z) (e z) ∈ Θ.source := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  refine (eventually_all_finite (finite_setOf_isLowTriangle hk hN (p := 3) (by norm_num)
    (by norm_num) S.regular_path S.regular_family)).2 fun u hu =>
      (eventually_all_finite hT.finite).2 fun e he => ?_
  filter_upwards [eventually_outer_or_inner S.target hO
    (isCompact_markDiscs T.mark (2 * T.radius)).isClosed
    (isCompact_range (u.continuous.prodMk e.continuous)) (forall_mem_range.2 fun z hz =>
      ⟨⟨hξ _ (S.triangle_mem_crossings u hu z hz),
        (S.points_crossing _ (S.triangle_mem_crossings u hu z hz)).2⟩,
        S.triangle_notMem e he u hu z hz⟩)] with t ht ρ χ c hc hdis β Δ' J' K' Θ h z
  rcases ht _ ⟨z, rfl⟩ with h' | h'
  · exact h.mem_source _ h' _ (hT.mem_crossNbhd e he z)
  · exact h.mem_source_inner _ h'.1 _ (hT.mem_crossNbhd e he z) h'.2

/-- **Long necks are split**: for short parameters the low triangles are pairs. -/
theorem TripleSetup.eventually_hasSplitTriangles (hconf : S.HasConfinedTriangles) :
    ∀ᶠ s : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, s.1 ≤ 2 * T.radius ∧ ∀ χ c hc hdis β Δ' J' K' Θ,
      IsNeckTriple S B C O s.1 s.2 χ c hc hdis β Δ' J' K' Θ → HasSplitTriangles S hc hdis K' Θ := by
  have hρ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ 2 * T.radius :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (mul_pos zero_lt_two T.radius_pos))
  filter_upwards [hconf B C O hO hξ, hρ.prod_inl _,
    (S.eventually_mem_source hT hk hN hO hξ).prod_inr _] with s h₁ h₂ h₃
  exact ⟨h₂, fun χ c hc hdis β Δ' J' K' Θ h => ⟨fun u hu e he => h₃ u hu e he _ _ _ _ _ _ _ _ _ _ h,
    fun p q r => h₁ _ _ _ _ _ _ _ _ _ h p q r⟩⟩

omit hT hk hN hO hξ in
/-- **Thin circles** have one triangle of index at most zero, and it is near the cross. -/
theorem hasNearTriangles_thinCircles {h R : ℝ} {q : Fin 3 → ℂ} (h0 : 0 < h) (h1 : h ≤ 1 / 8)
    (hq : IsThinMarking h q R) : (thinCircles h0 h1 hq).HasNearTriangles := by
  obtain ⟨e₀, -, -, hr, huniq⟩ := exists_thinTriangle h0 (h1.trans (by norm_num))
  have hiff := fun e => isTriangle_thinCircles_iff h0 h1 hq (e := e)
  refine ⟨(finite_singleton e₀).subset fun e he => huniq e ((hiff e).1 he), fun e he z => ?_⟩
  rw [huniq e ((hiff e).1 he)]
  obtain ⟨w, hw, hwz⟩ := hr ▸ mem_range_self z
  rw [← hwz]
  refine mem_image_of_mem _ (Or.inr ?_)
  have h2 := abs_le.1 (abs_thinHeight_le_one w.re)
  have h3 := mem_uIcc.1 hw.2
  rw [abs_lt]
  constructor <;> rcases h3 with h3 | h3 <;> nlinarith [h3.1, h3.2]

omit hT hk hN hO hξ in
/-- It is the only one at its corners, which have index zero. -/
theorem ncard_triangles_thinCircles {h R : ℝ} {q : Fin 3 → ℂ} (h0 : 0 < h) (h1 : h ≤ 1 / 8)
    (hq : IsThinMarking h q R) :
    ((thinCircles h0 h1 hq).triangles (AngleTorus.proj (-(π / 2 : ℝ)))
      (AngleTorus.proj (h * Complex.I)) (AngleTorus.proj 0)).ncard = 1 ∧
    (thinCircles h0 h1 hq).triangleIndex (AngleTorus.proj (-(π / 2 : ℝ)))
      (AngleTorus.proj (h * Complex.I)) (AngleTorus.proj 0) = 0 := by
  obtain ⟨e₀, he₀, -, -, huniq⟩ := exists_thinTriangle h0 (h1.trans (by norm_num))
  refine ⟨ncard_eq_one.2 ⟨e₀, eq_singleton_iff_unique_mem.2 ⟨he₀, huniq⟩⟩, if_neg fun he => ?_⟩
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst he)
  have hn' : (-1 : ℝ) = 2 * n := by
    have := Real.pi_pos
    simp only [Complex.ofReal_re, Complex.neg_re] at hn
    nlinarith
  have : (-1 : ℤ) = 2 * n := by exact_mod_cast hn'
  omega

end FurtherProofs.NeckTriangles

end
