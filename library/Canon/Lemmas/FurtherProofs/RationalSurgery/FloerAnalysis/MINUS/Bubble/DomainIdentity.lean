/-
Bubbling changes the domain of a chain by a positive constant.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.WindowChain
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.WindowDeficit
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.WindowTurns
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Bubble.EdgeTurns

/-!
# The domain of a bubbled chain

On a diagram with one basepoint whose families of circles have dual maps to the circle let
structures over the strip be as for bubbled chains.  Solutions of one domain with bounded
Dirichlet integral and unbounded gradient leave a chain of non-constant solutions whose domains
sum, off the curves, to that domain less a positive constant.  No grading is used.

## Main results

* `FloerAnalysis.Bubble.exists_bubbled_family_domain_of_deficit`: from the deficit in
  windows.
* `FloerAnalysis.AnalyticData.exists_bubbled_family_domain`: for structures that are the complex
  structure near the diagonal.
-/

open Set Filter Metric MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis

section Deficit

variable {D : PointedDiagram} {κ : Type*}
  {F : κ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}

/-- **The domain of a bubbled chain, given the deficit in windows.**  Let translates of
subsequences of the members of the solutions have limits among the members with index in `Λ`, and
let windows with limits for these cost one multiplicity at the basepoint for each point of
concentration.  Then solutions between `x` and `y` of one domain with unbounded gradient give a
chain of non-constant solutions for these members from `x` to `y` whose multiplicities off the
curves sum to those of the solutions less one positive constant. -/
theorem Bubble.exists_bubbled_family_domain_of_deficit {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    (hfam : IsStructureFamily (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) F)
    (hshift : ∀ i (τ : ℝ), ∃ i', (fun z => F i (z + (0, τ))) = F i')
    {r : ℕ → κ} {Λ : Set κ}
    (hsub : ∀ (φ : ℕ → ℕ) (τ : ℕ → ℝ) (r' : ℕ → κ), StrictMono φ →
      (∀ n, (fun z => F (r (φ n)) (z + (0, τ n))) = F (r' n)) →
      ∃ (χ : ℕ → ℕ) (i : κ), StrictMono χ ∧ i ∈ Λ ∧
      ∀ (x : SymmetricProductSpace D.Surface D.d), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        ∀ y ∈ (chartAt (Fin D.d → ℂ) x).target,
        Tendsto (fun p : ℕ × (Fin D.d → ℂ) =>
            chartCoeff (chartAt (Fin D.d → ℂ) x) (F (r' (χ p.1))) (z, p.2))
          (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt (Fin D.d → ℂ) x) (F i) (z, y))))
    (i₀ : Fin D.k) {U V : Fin D.d → C(D.Surface, Circle)}
    (hU : ∀ i j, Circle.degree ((U i).comp ⟨D.lower j, D.isCurveFamily_lower.continuous j⟩) =
      if j = i then 1 else 0)
    (hV : ∀ i j, Circle.degree ((V i).comp ⟨D.upper j, D.isCurveFamily_upper.continuous j⟩) =
      if j = i then 1 else 0)
    {x y : D.Generator}
    {φ : ℕ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hW : ∀ n, ∃ h : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1
      (u n), Quot.mk _ ⟨u n, h⟩ = φ n)
    (hsol : ∀ n, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (F (r n)) univ (stripForm (u n)))
    (hdom : ∀ n, ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ a,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ n) a ↔
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ 0) a)
    (hdeficit : ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ (q : ℝ), 0 < q → ∀ (k : ℕ) (c : ℕ → Fin k → ℝ),
      (∀ i j, i ≠ j → Tendsto (fun s => |c s i - c s j|) atTop atTop) →
      ∀ (Bc : Fin k → Set (ℝ × ℝ)) (a b : Fin k → SymmetricProductSpace D.Surface D.d)
        (v : Fin k → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (idx : Fin k → κ), (∀ j, idx j ∈ Λ) →
      ∀ (hv : ∀ j, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (a j) (b j)
          (v j)),
      (∀ j, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
        (F (idx j)) univ (stripForm (v j))) →
      (∀ j, IsPuncturedLimit (fun s z => e (stripForm (u (σ s)) (z.1, z.2 + c s j))) q (Bc j)
        (e ∘ stripForm (v j))) →
      ∀ (n : Fin k → ℤ), (∀ j, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀)
          (Quot.mk _ ⟨v j, hv j⟩) (n j)) →
      ∀ m : ℤ, (∀ s, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) (φ s) m) →
        ∑ j, (n j + (Bc j).ncard) ≤ m)
    {B : ℝ} (hB : ∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal B)
    {P : ℕ → ℝ × ℝ} (hP : ∀ n, P n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hbig : Tendsto (fun n => ‖fderivWithin ℝ (e ∘ stripForm (u n)) (Icc (0 : ℝ) 1 ×ˢ univ) (P n)‖)
      atTop atTop) :
    ∃ (l : ℕ) (p : Fin (l + 1) → D.Generator)
      (v : Fin l → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (idx : Fin l → κ)
      (ψ : ∀ i, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (p i.castSucc).1 (p i.succ).1)
      (K : ℤ), p 0 = x ∧ p (Fin.last l) = y ∧
      (∀ i, idx i ∈ Λ ∧
        (∃ h : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (p i.castSucc).1 (p i.succ).1 (v i), Quot.mk _ ⟨v i, h⟩ = ψ i) ∧
        IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) (F (idx i)) univ
          (stripForm (v i)) ∧
        ∃ z z', v i z ≠ v i z') ∧ 1 ≤ K ∧
      ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∃ n : Fin l → ℤ,
        (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (ψ i) (n i)) ∧
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ 0) (∑ i, n i + K) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  choose hW hWφ using hW
  obtain ⟨ρ, hρ, hturns⟩ := Bubble.exists_radius_eventually_turn
    T.isClosedEmbedding.isEmbedding (Sum.elim
      (fun i => ClassExistence.productMap (d := D.d) (U i))
      (fun i => ClassExistence.productMap (d := D.d) (V i)))
  obtain ⟨q, σ, k, c, Bc, g, p, R, hq, hσ, hgap, hwin, hp, hp0, hp1, hends, hfar, hbub⟩ :=
    T.exists_window_chain hfam hshift hsub (v := fun n => stripForm (u n)) hsol hB
      (x := x.1) (y := y.1) ⟨x.2.2, x.2.1⟩ ⟨y.2.2, y.2.1⟩
      (fun n ε hε => by
        obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_bot (hW n)
          ((T.isClosedEmbedding.continuous.tendsto x.1) (ball_mem_nhds (e x.1) hε))
        refine ⟨R, fun z hz => ?_⟩
        simpa using hR (x := (z.1, -z.2)) ⟨hz.1, show R ≤ -z.2 by linarith [mem_Iic.1 hz.2]⟩)
      (fun n ε hε => by
        obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_top (hW n)
          ((T.isClosedEmbedding.continuous.tendsto y.1) (ball_mem_nhds (e y.1) hε))
        exact ⟨R, fun z hz => hR (x := z) hz⟩) hρ
  choose idx hidx hgsol using fun j => (hwin j).1
  let pg : Fin (k + 1) → D.Generator := fun j => ⟨p j, (hp j).2, (hp j).1⟩
  -- the limits in the windows are strip forms of discs
  have hdisc : ∀ j, ∃ v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
      IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (p j.castSucc) (p j.succ)
        v ∧ ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, stripForm v z = g j z := by
    intro j
    have hcm := (hgsol j).contMDiffOn
    rw [univ_inter] at hcm
    exact exists_whitneyDisk_of_strip T.isClosedEmbedding.isInducing (pg j.castSucc).2
      (pg j.succ).2 hcm.continuousOn (fun t => (hgsol j).edge_zero t (mem_univ _))
      (fun t => (hgsol j).edge_one t (mem_univ _)) (hends j).1 (hends j).2
  choose v hv hvg using hdisc
  have hvsol : ∀ j, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (F (idx j)) univ (stripForm (v j)) := fun j =>
    (hgsol j).congr_strip fun z hz => hvg j z hz.2
  have hlim : ∀ j, IsPuncturedLimit (fun s z => e (stripForm (u (σ s)) (z.1, z.2 + c s j))) q
      (Bc j) (e ∘ stripForm (v j)) := fun j =>
    (hwin j).2.2.congr_off fun z hz => congrArg e (hvg j z hz.1).symm
  choose f hf using fun j => exists_isDomain (Quot.mk _ ⟨v j, hv j⟩ :
    WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (p j.castSucc) (p j.succ))
  obtain ⟨f₀, hf₀⟩ := exists_isDomain (φ 0)
  -- the turns agree, so the domains differ by a constant
  obtain ⟨s, hs⟩ := (hturns (u := fun s => u (σ s)) (v := v) (p := p) hgap
    (fun j => (hlim j).finite) (fun j => (hlim j).tendsto)
    (fun s => ⟨((hW (σ s)).1 _ rfl).trans hp0.symm, ((hW (σ s)).2.1 _ rfl).trans hp1.symm⟩)
    (fun j => ⟨(hv j).1 _ rfl, (hv j).2.1 _ rfl⟩) hfar).exists
  have hu : ∀ {a b : SymmetricProductSpace D.Surface D.d}, a = x.1 → b = y.1 →
      ∃ h : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a b (u (σ s)),
        FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨u (σ s), h⟩) f₀ := by
    rintro a b rfl rfl
    exact ⟨hW (σ s), fun w hw n => by rw [hWφ]; exact (hdom (σ s) w hw n).trans (hf₀ w hw n)⟩
  obtain ⟨hu, huf⟩ := hu hp0 hp1
  obtain ⟨K, hK⟩ := Bubble.exists_eq_sum_add_const_of_turns D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses hU hV hu huf hv hf fun W hW' Θ Θ' hΘ hΘ' zb zt hb ht => by
      obtain rfl : zb = StripPath.bottomPoint := Subtype.ext hb
      obtain rfl : zt = StripPath.topPoint := Subtype.ext ht
      rcases hW' with ⟨i, rfl⟩ | ⟨i, rfl⟩
      exacts [hs (.inl i) Θ Θ' hΘ hΘ', hs (.inr i) Θ Θ' hΘ hΘ']
  -- the constant is at least the number of points of concentration
  have hw : D.w i₀ ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := D.w_notMem i₀
  have hdef := hdeficit σ hσ q hq k c
    (fun i j hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · exact (tendsto_abs_atTop_atTop.comp (hgap i j h)).congr fun s => abs_sub_comm _ _
      · exact tendsto_abs_atTop_atTop.comp (hgap j i h))
    Bc _ _ v idx hidx hv hvsol hlim (fun j => f j (D.w i₀)) (fun j => (hf j _ hw _).2 rfl)
    (f₀ (D.w i₀)) (fun s => (hdom s _ hw _).2 ((hf₀ _ hw _).2 rfl))
  obtain ⟨j₀, hj₀⟩ := hbub (fun n => P (σ n)) (fun n => hP (σ n)) (hbig.comp hσ.tendsto_atTop)
  have hone : (1 : ℤ) ≤ K := by
    have h1 : (1 : ℤ) ≤ ∑ j, ((Bc j).ncard : ℤ) := le_trans
      (by exact_mod_cast (ncard_pos (hlim j₀).finite).2 hj₀)
      (Finset.single_le_sum (f := fun j => ((Bc j).ncard : ℤ)) (fun j _ => Nat.cast_nonneg _)
        (Finset.mem_univ j₀))
    rw [Finset.sum_add_distrib, hK _ hw] at hdef
    linarith
  -- constant windows are left out
  obtain ⟨l, ι, p', -, hp'0, hp'1, hι, hsum⟩ := Bubble.exists_subchain pg
    (fun j => ∃ z z', v j z ≠ v j z')
    (fun j (w : offCurves (range ∘ D.lower) (range ∘ D.upper)) => f j w) fun j hj => by
    push Not at hj
    refine ⟨Subtype.ext ?_, funext fun w => ?_⟩
    · exact ((hv j).1 StripPath.bottomPoint rfl).symm.trans
        ((hj _ StripPath.topPoint).trans ((hv j).2.1 _ rfl))
    · obtain ⟨hwa, -⟩ := notMem_of_mem_offCurves w.2
      refine ((hf j w w.2 0).1 ?_).symm
      have hvj : ∀ z, v j z = p j.castSucc := fun z =>
        (hj z StripPath.bottomPoint).trans ((hv j).1 _ rfl)
      refine ⟨v j, hv j, rfl, ∅, fun _ => 0, fun z hz => ⟨?_, fun h => absurd h
        (Finset.notMem_empty z)⟩, fun z h => absurd h (Finset.notMem_empty z), rfl⟩
      rintro ⟨t, ht, i, hti⟩
      obtain ⟨t', ht', hq'⟩ := (hp j.castSucc).2
      simp only [diskExtension, dif_pos hz, hvj] at ht
      obtain ⟨π, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hq'.trans ht.symm)
      exact absurd (hti ▸ ht' (π i)) (hwa (π i))
  have hkeep : ∀ i, ∃ χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (p' i.castSucc).1 (p' i.succ).1,
      (∃ h : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (p' i.castSucc).1
        (p' i.succ).1 (v (ι i)), Quot.mk _ ⟨v (ι i), h⟩ = χ) ∧
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) χ (f (ι i)) := by
    intro i
    rw [(hι i).2.1, (hι i).2.2]
    exact ⟨_, ⟨hv (ι i), rfl⟩, hf (ι i)⟩
  choose χ hχ hχf using hkeep
  refine ⟨l, p', fun i => v (ι i), fun i => idx (ι i), χ, K, hp'0.trans (Subtype.ext hp0),
    hp'1.trans (Subtype.ext hp1), fun i => ⟨hidx (ι i), hχ i, hvsol (ι i), (hι i).1⟩, hone,
    fun w hw => ⟨fun i => f (ι i) w, fun i => (hχf i w hw _).2 rfl, (hf₀ w hw _).2 ?_⟩⟩
  rw [hK w hw]
  have h := congrFun hsum ⟨w, hw⟩
  simp only [Finset.sum_apply] at h
  rw [h]

end Deficit

namespace AnalyticData

variable {D : PointedDiagram} (A : AnalyticData D) {κ : Type*}
  {F : κ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}

/-- **The domain of a bubbled chain.**  Solutions for members of the family between `x` and `y` of
one domain, with bounded Dirichlet integral and gradient tending to infinity, give a chain of
non-constant solutions for members from `x` to `y` whose multiplicities off the curves sum to
those of the solutions less one positive constant. -/
theorem exists_bubbled_family_domain [Subsingleton (Fin D.k)] {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    (hfam : IsStructureFamily (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) F)
    (hFV : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ x ∈ A.nearDiagonal,
      ∀ ξ : Fin D.d → ℂ, F i z x ξ = Complex.I • ξ)
    {C₁ : ℝ} (hC₁ : 0 < C₁)
    (htame : ∀ i, ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ p : Fin D.d → D.Surface,
      Function.Injective p → ∀ a b : Fin D.d → ℂ,
        mkDeriv p b = F i z (SymmetricProductSpace.mk p) (mkDeriv p a) →
        ∑ k, (A.metric.inner (p k) (a k) (a k) + A.metric.inner (p k) (b k) (b k)) ≤
          C₁ * ∑ k, A.metric.inner (p k) (Complex.I * a k) (b k))
    (hshift : ∀ i (τ : ℝ), ∃ i', (fun z => F i (z + (0, τ))) = F i')
    (hsub : ∀ r : ℕ → κ, ∃ (χ : ℕ → ℕ) (i : κ), StrictMono χ ∧
      ∀ (x : SymmetricProductSpace D.Surface D.d), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        ∀ y ∈ (chartAt (Fin D.d → ℂ) x).target,
        Tendsto (fun p : ℕ × (Fin D.d → ℂ) =>
            chartCoeff (chartAt (Fin D.d → ℂ) x) (F (r (χ p.1))) (z, p.2))
          (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt (Fin D.d → ℂ) x) (F i) (z, y))))
    (i₀ : Fin D.k) {U V : Fin D.d → C(D.Surface, Circle)}
    (hU : ∀ i j, Circle.degree ((U i).comp ⟨D.lower j, D.isCurveFamily_lower.continuous j⟩) =
      if j = i then 1 else 0)
    (hV : ∀ i j, Circle.degree ((V i).comp ⟨D.upper j, D.isCurveFamily_upper.continuous j⟩) =
      if j = i then 1 else 0)
    {x y : D.Generator}
    {φ : ℕ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hW : ∀ n, ∃ h : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1
      (u n), Quot.mk _ ⟨u n, h⟩ = φ n)
    {r : ℕ → κ} (hsol : ∀ n, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (F (r n)) univ (stripForm (u n)))
    (hdom : ∀ n, ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ a,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ n) a ↔
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ 0) a)
    {B : ℝ} (hB : ∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal B)
    {P : ℕ → ℝ × ℝ} (hP : ∀ n, P n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hbig : Tendsto (fun n => ‖fderivWithin ℝ (e ∘ stripForm (u n)) (Icc (0 : ℝ) 1 ×ˢ univ) (P n)‖)
      atTop atTop) :
    ∃ (l : ℕ) (p : Fin (l + 1) → D.Generator)
      (v : Fin l → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (idx : Fin l → κ)
      (ψ : ∀ i, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (p i.castSucc).1 (p i.succ).1)
      (K : ℤ), p 0 = x ∧ p (Fin.last l) = y ∧
      (∀ i, (∃ h : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (p i.castSucc).1 (p i.succ).1 (v i), Quot.mk _ ⟨v i, h⟩ = ψ i) ∧
        IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) (F (idx i)) univ
          (stripForm (v i)) ∧
        ∃ z z', v i z ≠ v i z') ∧ 1 ≤ K ∧
      ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∃ n : Fin l → ℤ,
        (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (ψ i) (n i)) ∧
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ 0) (∑ i, n i + K) := by
  obtain ⟨l, p, v, idx, ψ, K, hp0, hp1, hv, hK⟩ := Bubble.exists_bubbled_family_domain_of_deficit
    T hfam
    hshift (r := r) (Λ := univ) (fun _ _ r' _ _ => (hsub r').imp fun _ => Exists.imp fun _ h =>
      ⟨h.1, mem_univ _, h.2⟩) i₀ hU hV hW hsol hdom
    (fun σ _ q hq k c hgap Bc a b v idx _ hv hvsol hlim n hn m hm =>
      (A.sum_window_multiplicity_le T hfam hFV hC₁ htame hshift i₀ (u := fun s => u (σ s))
        (fun s => hW (σ s)) (r := fun s => r (σ s)) (fun s => hsol (σ s))
        (fun s => ⟨m, le_rfl, hm (σ s)⟩) hq hgap hv hvsol hlim hn).2) hB hP hbig
  exact ⟨l, p, v, idx, ψ, K, hp0, hp1, fun i => (hv i).2, hK⟩

end AnalyticData

end FurtherProofs.RationalSurgery.FloerAnalysis
