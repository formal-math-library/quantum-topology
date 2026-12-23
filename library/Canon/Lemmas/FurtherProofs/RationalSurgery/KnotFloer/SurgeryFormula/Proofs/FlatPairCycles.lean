/-
The tops of a flat table of lenses are cycles of the twisted sums.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.DiscEnds
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.LensCounts
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProductLenses
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.TwistedCounts

/-!
# Cycles of a flat table of lenses

Let two families of a diagram with one basepoint have a table of lenses in which every domain
takes one value at the marked points, three of which are the basepoint and the two points of the
label.  For generic paths the lenses are counted oddly and the weighted discs are finitely many,
so the table is a pair of lenses in every multiplicity.  The discs have the label zero, so a
generator without lower crossings is a cycle of the twisted sums.

## Main results

* `KnotFloer.SurgeryFormula.holdsForGenericPath_isLensPair_of_flat`: the pair of lenses.
* `KnotFloer.SurgeryFormula.holdsForGenericPath_discSum_eq_zero_of_flat`: the cycles.
* `KnotFloer.SurgeryFormula.IsWaveTable.lowerCount_eq_zero`: a tuple through all tops.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Function Manifold3 FloerAnalysis FurtherProofs.RationalSurgery.FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted
  HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (topPoint lensQuarter)
open FurtherProofs.RationalSurgery.FloerAnalysis.Isotopy.LensTable
  (IsLensPair IsBandChoice lowerCount)
open FloerAnalysis.Degeneration (Disc exponent exponent_apply)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

section Table

variable {n : ℕ} {M : MultiDiagram n} (Δ : MultiAnalyticData M) (I : MinusParity.SystemInputs)
  (hk : M.k = 1) (hadm : M.IsAdmissible) {i j : Fin n} (hij : i ≠ j) {W : Set M.Surface}
  {ι C : Type*} [Fintype ι]
  {T : RegionTable (range ∘ M.curve i) (range ∘ M.curve j) W (ι × Bool) C} {e : ι × Bool → C}
  (hinj : Injective e) (he : ∀ c r, T.quarter (e c) r = (lensQuarter c.2 r).map (Prod.mk c.1))
  (hne : ∀ c ∉ range e, ∀ r, T.quarter c r = none)
  (hclosed : ∀ c, Nonempty (closure (T.region c) ≃ₜ Metric.closedBall (0 : ℂ) 1))
  (hchoice : ∀ x : (M.pair i j hij).Generator, IsBandChoice T e x.1)
  (hd : Nonempty ι → 2 ≤ M.d)
  {w : Fin 3 → M.Surface} {m₀ : Fin M.k} (hw₀ : w 0 = M.w m₀) (hw : ∀ k, w k ∈ W)
  (hoff : ∀ k, w k ∈ offCurves (range ∘ M.curve i) (range ∘ M.curve j))
  (hflat : ∀ (x y : (M.pair i j hij).Generator)
    (φ : WhitneyClass (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j)) x.1 y.1) (f),
    IsDomain (range ∘ M.curve i) (range ∘ M.curve j) φ f → ∀ p ∈ W, ∀ p' ∈ W, f p = f p')

include Δ I hk hadm hinj he hne hclosed hchoice hd hw₀ hw hoff hflat

/-- **Lens paths are generic** at a flat table of lenses, in every multiplicity. -/
theorem holdsForGenericPath_isLensPair_of_flat [Fact (1 ≤ (3 : ℝ≥0∞))] :
    (Δ.pairData i j hij).HoldsForGenericPath fun (J : ℝ →
        ∀ x : SymmetricProductSpace M.Surface M.d,
        TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x) => ∀ N : ℕ,
      IsLensPair (D := M.pair i j hij) T e (baseValue N) w 0 J := by
  classical
  have : Subsingleton (Fin M.k) := by rw [hk]; infer_instance
  have hbase : range M.w ⊆ W := by
    rintro _ ⟨r, rfl⟩
    rw [Subsingleton.elim r m₀, ← hw₀]
    exact hw 0
  obtain ⟨G₁, hG₁, hd₁, hP₁⟩ := Isotopy.LensTable.holdsForGenericPath_oddLenses_of_flat
    (D := M.pair i j hij) (T := T) hinj he hne hk hbase
    (fun x y ψ f hf h0 u hu =>
      (hflat x y ψ f hf u hu _ (hbase ⟨m₀, rfl⟩)).trans (h0 m₀))
    hchoice hd hclosed (Δ.pairData i j hij)
  obtain ⟨G₂, hG₂, hd₂, hP₂⟩ :=
    Δ.holdsForGenericPath_isGoodPath (p := 3) (by norm_num) (by norm_num) hij (hadm.pair hij)
  have := (Δ.pairData i j hij).baireSpace_nearlySymmetricPaths
  refine ⟨G₁ ∩ G₂, hG₁.inter hG₂, Dense.inter_of_Gδ hG₁ hG₂ hd₁ hd₂, fun J hJ N => ?_⟩
  have hroot : (AdjoinRoot.root ((Polynomial.X : Polynomial (ZMod 2)) ^ N)) ^ N = 0 := by
    rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
  have hgood : Δ.IsGoodPath 3 i j hij _ := hP₂ J hJ.2
  exact
    { injective := hinj
      quarter := he
      quarter_other := hne
      k_eq := hk
      choice := hchoice
      flat := fun x y ψ f hf u hu => hflat x y ψ f hf u hu _ (hw 0)
      base_mem := hw 0
      off := hoff
      nilpotent := ⟨N, hroot⟩
      value_one := fun r hr => by fin_cases r <;> first | exact absurd rfl hr | rfl
      finite := (hgood.weightedDiscEnds I hk hadm hoff m₀ (i₀ := 0) hw₀ (N := N)
        (u := baseValue N) fun x hx => by
          simp [weight, Fin.prod_univ_three, baseValue, pow_eq_zero_of_le hx.le hroot]).finite
      nonneg := fun x y u f hf p hp => by
        obtain ⟨V, hV, -⟩ := u.2.2
        exact GLUA.isClassMultiplicity_nonneg (Δ.pairData i j hij).toNearlySymmetricData J.2.1
          hV hp ((hf p hp _).2 rfl)
      odd := hP₁ J hJ.1 }

/-- **Without lower crossings a generator is a cycle** of the twisted sums for generic paths. -/
theorem holdsForGenericPath_discSum_eq_zero_of_flat [Fact (1 ≤ (3 : ℝ≥0∞))] (N m : ℕ) :
    (Δ.pairData i j hij).HoldsForGenericPath fun (J : ℝ →
        ∀ x : SymmetricProductSpace M.Surface M.d,
        TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x) =>
      ∀ θ : (M.pair i j hij).Generator, lowerCount T e θ.1 = 0 → ∀ y,
        discSum (twistedValue N m) (M.curve i) (M.curve j) w J θ y = 0 := by
  obtain ⟨G₁, hG₁, hd₁, hP₁⟩ := holdsForGenericPath_isLensPair_of_flat Δ I hk hadm hij hinj he
    hne hclosed hchoice hd hw₀ hw hoff hflat
  refine ⟨G₁, hG₁, hd₁, fun J hJ θ hθ y => ?_⟩
  let J₀ : ℝ → ∀ x : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x := J.1
  show discSum _ _ _ _ J₀ _ _ = 0
  have hpair : IsLensPair (D := M.pair i j hij) T e (baseValue N) w 0 J₀ := hP₁ J hJ N
  have h0 : discSum (baseValue N) (M.curve i) (M.curve j) w J₀ θ y = 0 :=
    hpair.discSum_eq_zero hθ y
  have hfin : (support (discWeight (baseValue N) (M.curve i) (M.curve j) w J₀
      (x := θ) (y := y))).Finite := hpair.finite θ y
  -- the discs have the label zero
  have hlab : ∀ u : Disc (M.curve i) (M.curve j) J₀ θ y,
      discWeight (twistedValue N m) (M.curve i) (M.curve j) w J₀ u =
        AddMonoidAlgebra.single 0 (discWeight (baseValue N) (M.curve i) (M.curve j) w J₀ u) := by
    intro u
    obtain ⟨g, hg⟩ := exists_isDomain u.1.1
    have he' : ∀ r, exponent (M.curve i) (M.curve j) w u.1.1 r = (g (w r)).toNat := fun r =>
      exponent_apply hoff ((hg _ (hoff r) _).2 rfl)
    rw [discWeight, weight_twistedValue, he' 2, he' 1,
      hflat θ y u.1.1 g hg _ (hw 2) _ (hw 1), sub_self]
    simp [discWeight, weight, Fin.prod_univ_three, baseValue]
  rw [discSum, finsum_congr hlab]
  refine ((AddMonoidAlgebra.singleAddHom (0 : ZMod m)).map_finsum hfin).symm.trans ?_
  exact (congrArg (AddMonoidAlgebra.single (0 : ZMod m)) h0).trans (AddMonoidAlgebra.single_zero _)

end Table

namespace IsWaveTable

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : WindingFrame S (t + 1)}
  {v v' : ℝ × ℝ} {a b : Fin (t + 1) → Circle → S}
  {T : RegionTable (range ∘ a) (range ∘ b) (tunnelOutside F a b) (Tunnel F × Bool)
    ((Tunnel F × Bool) ⊕ ↥(range (a F.μ) ∩ range (b F.μ)))}
  (hT : IsWaveTable F v v' a b T)

include hT

/-- The crossings at the meridian are the only others and see no lens. -/
theorem quarter_other : ∀ c ∉ range (Sum.inl : Tunnel F × Bool →
    (Tunnel F × Bool) ⊕ ↥(range (a F.μ) ∩ range (b F.μ))), ∀ r, T.quarter c r = none := by
  rintro (c | c) hc r
  exacts [absurd (mem_range_self c) hc, hT.quarter_meet c r]

omit hT in
/-- With a tunnel there are two circles in a family. -/
theorem two_le (h : Nonempty (Tunnel F)) : 2 ≤ t + 1 := by
  obtain ⟨⟨r, hr⟩⟩ := h
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact absurd (Fin.ext (by omega)) hr
  · omega

/-- **A generator through all tops has no lower crossing.** -/
theorem lowerCount_eq_zero (ha : IsCurveFamily a) {x : SymmetricProductSpace S (t + 1)}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (htop : ∀ k, k ≠ F.μ →
      topPoint (tunnelBand F) v v' k ∈ SymmetricProductSpace.points x) :
    lowerCount T Sum.inl x = 0 := by
  classical
  refine Finset.sum_eq_zero fun i _ => ?_
  have h2 := (hT.choice ha hx).2 i
  have h3 := Multiset.count_pos.2 (htop i.1 i.2)
  rw [← hT.crossing_top i] at h3
  omega

end IsWaveTable

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
