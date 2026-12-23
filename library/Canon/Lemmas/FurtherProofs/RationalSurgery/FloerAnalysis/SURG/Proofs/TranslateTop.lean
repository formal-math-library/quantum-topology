/-
The triangle at the tops of two families with bigons and a small wave about the first.
-/
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.FloerAnalysis.Diagram.AddFamily
import Canon.Lemmas.FloerAnalysis.MOV.DiagramsJoined
import Canon.Lemmas.FloerAnalysis.SURG.BandShift
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.EndClassTopCount
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.EndClassWindows

/-!
# The product of the tops beside a small wave

In bands about the middle family of a triple let the third family be, over an interval in every
band, the graph of a function that rises through zero, stays low and falls back, so that it bounds
a bigon with the core there.  Away from one index it is low graphs all around; at that index the
two sides of the band over the interval are reached from the basepoint in a compact set off both
families.  Then for every small wave whose top lies in all the intervals the product of the first
corners and the crossings near the second has coefficient one at the top of the wave.

## Main definitions

* `FloerAnalysis.Surgery.IsBigonSystem`: the position of the third family.

## Main results

* `FloerAnalysis.Surgery.exists_nhds_coefficient_of_windows`: a coefficient from windows.
* `FloerAnalysis.Surgery.IsBigonSystem.eventually_topCoefficient`: the coefficient.
-/

noncomputable section

open Set Filter Function Topology HeegaardFloer Manifold3
open scoped Manifold ContDiff Real ENNReal TensorProduct

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery
open FloerAnalysis.Isotopy (IsBandFamily IsPositiveAt wave bandCurve)

/-- **A coefficient from windows**: in an admissible multi-diagram with windows of three families
that hold no basepoint, at whose crossings the non-negative domains that avoid the basepoints
agree, the product of the two crossings has coefficient one at the third. -/
theorem exists_nhds_coefficient_of_windows {N : ℕ} {M : MultiDiagram N} (Δ : MultiAnalyticData M)
    (hadm : M.IsAdmissible) {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 2 < r) (hr' : r ≠ ⊤)
    (hfred : HasTriangleFredholm (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 r)
    (hindex : HasTriangleFredholmIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 r)
    {G : Fin M.d → ℝ × ℝ → M.Surface} {u q p φ₁ φ₂ ρ : Fin M.d → ℝ} {g h : Fin M.d → ℝ → ℝ}
    (W : ∀ k, IsTopWindow (G k) (M.curve i) (M.curve j) (M.curve l) k (u k) (q k) (p k) (φ₁ k)
      (φ₂ k) (ρ k) (g k) (h k))
    (hdisj : ∀ i j (z z' : ℝ × ℝ), |z.2| < 1 → |z'.2| < 1 → G i z = G j z' → i = j)
    (hpos : ∀ k, ∀ t ∈ Ioc (q k) (p k), 0 < h k t)
    (hXw : Disjoint (topRegion G u q p g h) (range M.w))
    (huniq : ∀ f f' : M.Surface → ℤ,
      HS.IsTriangleDomain (M.curve i) (M.curve j) (M.curve l)
        (SymmetricProductSpace.mk fun k => M.curve i k (Circle.exp (u k)))
        (SymmetricProductSpace.mk fun k => M.curve j k (Circle.exp (p k)))
        (SymmetricProductSpace.mk fun k => M.curve i k (Circle.exp (q k))) f →
      HS.IsTriangleDomain (M.curve i) (M.curve j) (M.curve l)
        (SymmetricProductSpace.mk fun k => M.curve i k (Circle.exp (u k)))
        (SymmetricProductSpace.mk fun k => M.curve j k (Circle.exp (p k)))
        (SymmetricProductSpace.mk fun k => M.curve i k (Circle.exp (q k))) f' →
      (∀ x ∈ range M.w, f x = 0) → (∀ x ∈ range M.w, f' x = 0) →
      (∀ x ∈ (univ \ (circleSet (M.curve i) ∪ circleSet (M.curve j))) \ circleSet (M.curve l),
        0 ≤ f x) →
      (∀ x ∈ (univ \ (circleSet (M.curve i) ∪ circleSet (M.curve j))) \ circleSet (M.curve l),
        0 ≤ f' x) →
      ∀ x ∈ (univ \ (circleSet (M.curve i) ∪ circleSet (M.curve j))) \ circleSet (M.curve l),
        f x = f' x)
    {θ : M.Generator i j} {θ' : M.Generator j l} {θ'' : M.Generator i l}
    (hθ : θ.1 = SymmetricProductSpace.mk fun k => M.curve i k (Circle.exp (u k)))
    (hθ' : θ'.1 = SymmetricProductSpace.mk fun k => M.curve j k (Circle.exp (p k)))
    (hθ'' : θ''.1 = SymmetricProductSpace.mk fun k => M.curve i k (Circle.exp (q k))) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
            (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ K, P K ∧ triangleMap (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l) M.w K
            (Finsupp.single θ 1 ⊗ₜ Finsupp.single θ' 1) θ'' = 1 := by
  have : PreconnectedSpace M.Surface := M.isOfType.connectedSpace.toPreconnectedSpace
  obtain ⟨hXc, ψ₀, u₀, -, hu₀, hmult, -⟩ := exists_topTriangle (M.isCurveFamily_curve i)
    (M.isCurveFamily_curve j) (M.isCurveFamily_curve l) (M.pair i j hij).crosses
    (M.pair i l hil).crosses (M.pair j l hjl).crosses W hdisj hpos
  set X := topRegion G u q p g h
  set P : Set M.Surface := Xᶜ ∩ (⋃ a, ⋃ c, range (M.curve a c))ᶜ
  have hoff : ∀ x ∈ P, x ∉ circleSet (M.curve i) ∧ x ∉ circleSet (M.curve j) ∧
      x ∉ circleSet (M.curve l) := fun x hx =>
    ⟨fun e => hx.2 (mem_iUnion.2 ⟨i, e⟩), fun e => hx.2 (mem_iUnion.2 ⟨j, e⟩),
      fun e => hx.2 (mem_iUnion.2 ⟨l, e⟩)⟩
  have hwP : range M.w ⊆ P := by
    rintro _ ⟨a, rfl⟩
    refine ⟨fun e => disjoint_left.1 hXw e (mem_range_self a), fun e => ?_⟩
    obtain ⟨b, hb⟩ := mem_iUnion.1 e
    exact M.w_notMem a b hb
  have hPd : Xᶜ ⊆ closure P := M.dense_compl_curves.open_subset_closure_inter hXc.isOpen_compl
  have hPX : Disjoint P X := disjoint_left.2 fun x hx hx' => hx.1 hx'
  have hlist : HasDomainList M i j l θ.1 θ'.1 θ''.1 (fun _ : Unit => P) fun _ _ => 0 := by
    rw [hθ, hθ', hθ'']
    exact hasDomainList_of_unique hu₀ hwP hoff
      (fun x hx => hmult x (disjoint_left.1 hPX hx)) huniq
  exact exists_nhds_forall_coefficient Δ hil hlist
    (hasOddCountAt_topRegion Δ hadm hij hjl hil hr hr' hfred hindex W hdisj hpos hθ hθ' hθ'' hwP
      hPd hPX hoff)

/-- *Bigons beside the middle family*: in positive bands about it, of heights below one, the third
family is over the intervals from `lo` to `hi` only the graph of `g`, which rises at `u`, falls at
`v` and is no higher than `m` between them; at the indices other than `μ` it is that graph all
around, and a compact connected set off both families holds a basepoint and the heights `ρ` and
`-ρ` over the interval of `μ`. -/
structure IsBigonSystem (T : MultiDiagram 3) (G : Fin T.d → ℝ × ℝ → T.Surface) (μ : Fin T.d)
    (φ m ρ : ℝ) (lo hi u v : Fin T.d → ℝ) (g : Fin T.d → ℝ → ℝ) : Prop where
  /-- One basepoint. -/
  k_eq_one : T.k = 1
  /-- The bands. -/
  bands : IsBandFamily (range T.w) G
  /-- They are positive. -/
  positive : ∀ k, IsPositiveAt (G k) 0
  /-- The middle family is the cores. -/
  core : ∀ k s, T.curve 1 k (Circle.exp s) = G k (s, 0)
  /-- The heights. -/
  height : 0 < m ∧ m < ρ ∧ ρ < 1
  /-- The graphs are smooth. -/
  smooth : ∀ k, ContDiff ℝ 1 (g k)
  /-- The intervals about the phase. -/
  angles : ∀ k, lo k < u k ∧ u k < φ ∧ φ < v k ∧ v k < hi k ∧ φ - π < u k ∧ v k < φ + π
  /-- The corners. -/
  zero_left : ∀ k, g k (u k) = 0
  /-- The other corners. -/
  zero_right : ∀ k, g k (v k) = 0
  /-- The bigon. -/
  pos : ∀ k, ∀ t ∈ Ioo (u k) (v k), 0 < g k t
  /-- The graph rises at the first corner. -/
  neg : ∀ k, ∀ᶠ t in 𝓝[<] (u k), g k t < 0
  /-- The bigon is low. -/
  bound : ∀ k, ∀ t ∈ Icc (u k) (v k), |g k t| ≤ m
  /-- The third family follows the graphs. -/
  param : ∀ k t, |g k t| < 1 → T.curve 2 k (Circle.exp t) = G k (t, g k t)
  /-- The other circles of the third family are low graphs. -/
  low : ∀ k ≠ μ, ∀ t, |g k t| ≤ m
  /-- Over the intervals it is only the graphs. -/
  only : ∀ k (z : ℝ × ℝ), z.1 ∈ Icc (lo k) (hi k) → |z.2| < 1 →
    G k z ∈ circleSet (T.curve 2) → z.2 = g k z.1
  /-- The ends over the interval of `μ` are seen from a basepoint. -/
  seen : ∃ R : Set T.Surface, IsCompact R ∧ IsPreconnected R ∧ (∃ m, T.w m ∈ R) ∧
    Disjoint R (circleSet (T.curve 1)) ∧ Disjoint R (circleSet (T.curve 2)) ∧
    ∀ t ∈ Icc (lo μ) (hi μ), G μ (t, ρ) ∈ R ∧ G μ (t, -ρ) ∈ R

namespace IsBigonSystem

variable {T : MultiDiagram 3} {G : Fin T.d → ℝ × ℝ → T.Surface} {μ : Fin T.d} {φ m ρ : ℝ}
  {lo hi u v : Fin T.d → ℝ} {g : Fin T.d → ℝ → ℝ}

variable (B : IsBigonSystem T G μ φ m ρ lo hi u v g) {A : ℝ} (hA : A ∈ Ioo 0 m)

include B hA

omit B in
/-- The wave is low. -/
theorem abs_wave_le (t : ℝ) : |wave (A * Real.cos φ, -(A * Real.sin φ)) t| ≤ A := by
  rw [Isotopy.wave_phase, abs_mul, abs_of_pos hA.1]
  exact mul_le_of_le_one_right hA.1.le (Real.abs_sin_le_one _)

omit hA in
/-- The points of the wave family. -/
theorem bandCurve_exp (k : Fin T.d) (t : ℝ) :
    bandCurve G (A * Real.cos φ, -(A * Real.sin φ)) k (Circle.exp t) =
      G k (t, wave (A * Real.cos φ, -(A * Real.sin φ)) t) :=
  Manifold.circleDescent_exp (fun s => by
    simp only [Isotopy.waveGraph, Isotopy.periodic_wave _ s, (B.bands.isBand k).periodic]) t

variable (h : T.IsFurtherFamily (bandCurve G (A * Real.cos φ, -(A * Real.sin φ))))

/-- **The windows**: in every band a crossing `p` of the wave and the third family after the top. -/
theorem exists_window (k : Fin T.d) : ∃ p φ₁ φ₂, lo k < φ₁ ∧ φ₁ < u k ∧ p < φ₂ ∧ φ₂ < v k ∧
    IsTopWindow (G k) ((T.addFamily h).curve 1) ((T.addFamily h).curve 2) ((T.addFamily h).curve 3)
      k (u k) φ p φ₁ φ₂ ρ (g k) (wave (A * Real.cos φ, -(A * Real.sin φ))) ∧ p < φ + π := by
  obtain ⟨hm, hmρ, hρ⟩ := B.height
  set w₀ := wave (A * Real.cos φ, -(A * Real.sin φ))
  have hwv : ∀ t, w₀ t = A * Real.sin (t - φ) := fun t => Isotopy.wave_phase _ _ _
  have hwA : ∀ t, |w₀ t| ≤ A := abs_wave_le hA
  have hw1 : ∀ t, |w₀ t| < 1 := fun t => by linarith [hwA t, hA.2]
  have hGc := B.bandCurve_exp (A := A)
  obtain ⟨hlo, hu, hv, hhi, hu', hv'⟩ := B.angles k
  obtain ⟨p, φ₁, φ₂, h₁, h₂, h₃, h₄, hturn, hs, hl, hr, hb⟩ := exists_strand_window
    (B.smooth k).continuous (Isotopy.contDiff_wave _).continuous hu hv
    (by linarith [Real.pi_pos] : v k < u k + 2 * π) hρ hlo (B.zero_left k) (B.zero_right k)
    (B.pos k) (B.neg k) (show w₀ φ = 0 by simp [hwv])
    (fun t ht => by
      rw [Isotopy.wave_phase]
      exact mul_neg_of_pos_of_neg hA.1 (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.2])
        (by linarith [ht.1])))
    (by rw [Isotopy.wave_phase]
        exact mul_pos hA.1 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
    fun t ht => ⟨(B.bound k t ht).trans_lt hmρ, (hwA t).trans_lt (hA.2.trans hmρ)⟩
  refine ⟨p, φ₁, φ₂, h₁, h₂, h₃, h₄, ⟨B.bands.isBand k, B.positive k, hs, B.smooth k,
    (Isotopy.contDiff_wave _).of_le (by simp), h₂, h₃, hturn, hρ,
    fun t ht => ⟨(hb t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1.le,
      (hb t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.le⟩, hl, hr, fun t => B.core k t,
    fun t ht => B.param k t ht, fun t _ => hGc k t, fun z _ hz hmem => ?_,
    fun z hz hz' hmem => B.only k z ⟨by linarith [hz.1], by linarith [hz.2]⟩ hz' hmem,
    fun z _ hz hmem => ?_⟩, by linarith⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
    obtain ⟨c, hc⟩ := hj
    obtain ⟨s, rfl⟩ := Circle.exp_surjective c
    have e : G j (s, 0) = G k z := (B.core j s).symm.trans hc
    obtain rfl := B.bands.eq_of_apply_eq j k (s, 0) z (by simp) hz e
    exact ((B.bands.isBand j).injective (s, 0) z (by simp) hz e).1.symm
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
    obtain ⟨c, hc⟩ := hj
    obtain ⟨s, rfl⟩ := Circle.exp_surjective c
    have e : G j (s, w₀ s) = G k z := (hGc j s).symm.trans hc
    obtain rfl := B.bands.eq_of_apply_eq j k (s, w₀ s) z (hw1 s) hz e
    obtain ⟨e1, l, hl'⟩ := (B.bands.isBand j).injective (s, w₀ s) z (hw1 s) hz e
    rw [← e1, show z.1 = s + (-l : ℤ) * (2 * π) by push_cast; simp only at hl'; linarith]
    exact ((Isotopy.periodic_wave _).int_mul (-l) s).symm

/-- **One domain at the tops**: the non-negative ones that avoid the basepoint agree, if the
wave misses a connected set as in the definition. -/
theorem eq_of_triangleDomain {p φ₁ φ₂ : Fin T.d → ℝ} {R : Set T.Surface} (hR : IsPreconnected R)
    {i₀ : Fin T.k} (hiR : T.w i₀ ∈ R) (hRa : Disjoint R (circleSet (T.curve 1)))
    (hRb : Disjoint R (circleSet (T.curve 2)))
    (hRc : ∀ k s, G k (s, wave (A * Real.cos φ, -(A * Real.sin φ)) s) ∉ R)
    (hRends : ∀ t ∈ Icc (lo μ) (hi μ), G μ (t, ρ) ∈ R ∧ G μ (t, -ρ) ∈ R)
    (hlo₁ : ∀ k, lo k < φ₁ k) (hφ₁ : ∀ k, φ₁ k < u k) (hpφ₂ : ∀ k, p k < φ₂ k)
    (hφ₂ : ∀ k, φ₂ k < v k)
    (W : ∀ k, IsTopWindow (G k) ((T.addFamily h).curve 1) ((T.addFamily h).curve 2)
      ((T.addFamily h).curve 3) k (u k) φ (p k) (φ₁ k) (φ₂ k) ρ (g k)
      (wave (A * Real.cos φ, -(A * Real.sin φ))))
    {f f' : T.Surface → ℤ}
    (hf : HS.IsTriangleDomain ((T.addFamily h).curve 1) ((T.addFamily h).curve 2)
      ((T.addFamily h).curve 3)
      (SymmetricProductSpace.mk fun k => (T.addFamily h).curve 1 k (Circle.exp (u k)))
      (SymmetricProductSpace.mk fun k => (T.addFamily h).curve 2 k (Circle.exp (p k)))
      (SymmetricProductSpace.mk fun k => (T.addFamily h).curve 1 k (Circle.exp φ)) f)
    (hf' : HS.IsTriangleDomain ((T.addFamily h).curve 1) ((T.addFamily h).curve 2)
      ((T.addFamily h).curve 3)
      (SymmetricProductSpace.mk fun k => (T.addFamily h).curve 1 k (Circle.exp (u k)))
      (SymmetricProductSpace.mk fun k => (T.addFamily h).curve 2 k (Circle.exp (p k)))
      (SymmetricProductSpace.mk fun k => (T.addFamily h).curve 1 k (Circle.exp φ)) f')
    (h0 : ∀ x ∈ range T.w, f x = 0) (h0' : ∀ x ∈ range T.w, f' x = 0)
    (hn : ∀ x ∈ (univ \ (circleSet ((T.addFamily h).curve 1) ∪ circleSet ((T.addFamily h).curve 2)))
      \ circleSet ((T.addFamily h).curve 3), 0 ≤ f x)
    (hn' : ∀ x ∈ (univ \
      (circleSet ((T.addFamily h).curve 1) ∪ circleSet ((T.addFamily h).curve 2)))
      \ circleSet ((T.addFamily h).curve 3), 0 ≤ f' x) :
    ∀ x ∈ (univ \ (circleSet ((T.addFamily h).curve 1) ∪ circleSet ((T.addFamily h).curve 2))) \
      circleSet ((T.addFamily h).curve 3), f x = f' x := by
  have : PreconnectedSpace T.Surface := T.isOfType.connectedSpace.toPreconnectedSpace
  have : T2Space T.Surface := T.isOfType.t2Space
  obtain ⟨hm, hmρ, hρ⟩ := B.height
  let Q := T.addFamily h
  set w₀ := wave (A * Real.cos φ, -(A * Real.sin φ))
  have hwA : ∀ t, |w₀ t| ≤ A := abs_wave_le hA
  have hw1 : ∀ t, |w₀ t| < 1 := fun t => by linarith [hwA t, hA.2]
  have hGc := B.bandCurve_exp (A := A)
  have hdisj : ∀ i j (z z' : ℝ × ℝ), |z.2| < 1 → |z'.2| < 1 → G i z = G j z' → i = j :=
    B.bands.eq_of_apply_eq
  have hz : ∀ k, p k ∈ Icc (u k) (p k) := fun k =>
    ⟨((W k).strand.lt_left.trans (W k).strand.lt_right).le, le_rfl⟩
  have hthin : ∀ k, ∀ t ∈ Icc (u k) (p k), |g k t| ≤ m := fun k t ht =>
    B.bound k t ⟨ht.1, by linarith [ht.2, hpφ₂ k, hφ₂ k]⟩
  have hab := (Q.pair 1 2 (by decide)).crosses
  have hac := (Q.pair 1 3 (by decide)).crosses
  have hbc := (Q.pair 2 3 (by decide)).crosses
  set K := (⋃ k, G k '' (univ ×ˢ Icc (-m) m))ᶜ with hK
  have hlowK : ∀ k (z : ℝ × ℝ), |z.2| ≤ m → G k z ∉ K := fun k z hz e =>
    e (mem_iUnion.2 ⟨k, z, ⟨mem_univ _, abs_le.1 hz⟩, rfl⟩)
  have hwK : Q.w i₀ ∈ K := fun e => by
    obtain ⟨k, z, hz, he⟩ := mem_iUnion.1 e
    exact B.bands.notMem k z ((abs_le.2 hz.2).trans_lt (hmρ.trans hρ)) (he ▸ mem_range_self i₀)
  have hconn : IsPreconnected (⋃ k, range fun s => G k (s, 0))ᶜ := by
    have e := (MOV.isSystem_upper (D := T.pair 0 1 (by decide)) B.k_eq_one (z := ∅)
      fun i => disjoint_empty _).isPreconnected_compl
    have hset : (⋃ k, range fun s => G k (s, 0)) = ⋃ k, range (T.curve 1 k) :=
      iUnion_congr fun k => by
        rw [← Circle.exp_surjective.range_comp (T.curve 1 k)]
        exact congrArg range (funext fun s => (B.core k s).symm)
    rw [hset]
    exact e
  have hab' : ∀ z ∈ R, z ∈ (univ \ (circleSet (Q.curve 1) ∪ circleSet (Q.curve 2))) \
      circleSet (Q.curve 3) := fun z hz => by
    refine ⟨⟨trivial, ?_⟩, fun e => ?_⟩
    · rintro (e | e)
      exacts [disjoint_left.1 hRa hz e, disjoint_left.1 hRb hz e]
    · obtain ⟨j, c, hc⟩ := mem_iUnion.1 e
      obtain ⟨s, rfl⟩ := Circle.exp_surjective c
      exact hRc j s (((hGc j s).symm.trans hc) ▸ hz)
  have hρ0 : |ρ| = ρ := abs_of_pos (hm.trans hmρ)
  refine eq_of_topWindows (Q.isCurveFamily_curve 1) (Q.isCurveFamily_curve 2)
    (Q.isCurveFamily_curve 3) hab hac hbc W μ (hab' _ hiR) ?_ (K := K) ?_ ?_ hwK ?_
    ?_ ?_ ?_ ?_ hf hf' (h0 _ (mem_range_self i₀)) (h0' _ (mem_range_self i₀)) hn hn'
  · intro x hx
    refine hR.subset_connectedComponentIn hiR hab' ?_
    have l₁ : φ₁ μ ∈ Icc (lo μ) (hi μ) :=
      ⟨(hlo₁ μ).le, by linarith [hφ₁ μ, (B.angles μ).2.1, (B.angles μ).2.2.1, (B.angles μ).2.2.2.1]⟩
    have l₂ : φ₂ μ ∈ Icc (lo μ) (hi μ) :=
      ⟨by linarith [hpφ₂ μ, (hz μ).1, (B.angles μ).1], by linarith [hφ₂ μ, (B.angles μ).2.2.2.1]⟩
    rcases hx with rfl | rfl | rfl | rfl
    exacts [(hRends _ l₁).2, (hRends _ l₁).1, (hRends _ l₂).2, (hRends _ l₂).1]
  · exact (isClosed_iUnion_of_finite fun k => (B.bands.isBand k).isClosed_image_middle).isOpen_compl
  · exact isPreconnected_compl_closed_strips B.bands.isBand hdisj hm.le (hmρ.trans hρ) hconn
  · intro k hk x hx hxK
    obtain ⟨j, z, hz, he⟩ := mem_iUnion.1 hxK
    have hz1 : |z.2| ≤ m := abs_le.2 hz.2
    have key : ∀ t r, |r| = ρ → G j z ≠ G k (t, r) := fun t r hr e => by
      obtain rfl := hdisj j k z (t, r) (hz1.trans_lt (hmρ.trans hρ)) (hr.trans_lt hρ) e
      rw [((B.bands.isBand j).injective z (t, r) (hz1.trans_lt (hmρ.trans hρ)) (hr.trans_lt hρ)
        e).1, hr] at hz1
      exact hmρ.not_ge hz1
    rcases hx with rfl | rfl | rfl | rfl
    exacts [key _ _ (by rw [abs_neg, hρ0]) he, key _ _ hρ0 he, key _ _ (by rw [abs_neg, hρ0]) he,
      key _ _ hρ0 he]
  · intro k s
    obtain ⟨t, rfl⟩ := Circle.exp_surjective s
    rw [(W k).param_a]
    exact hlowK k _ (by simpa using hm.le)
  · intro k hk s
    obtain ⟨t, rfl⟩ := Circle.exp_surjective s
    rw [(W k).param_b t ((B.low k hk t).trans_lt (hmρ.trans hρ))]
    exact hlowK k _ (B.low k hk t)
  · intro t ht
    rw [(W μ).param_b t ((hthin μ t ht).trans_lt (hmρ.trans hρ))]
    exact hlowK μ _ (hthin μ t ht)
  · intro k s
    obtain ⟨t, rfl⟩ := Circle.exp_surjective s
    rw [(W k).param_c t (hw1 t)]
    exact hlowK k _ ((hwA t).trans hA.2.le)

omit hA in
/-- **The product of the tops.**  For all small waves the crossings near the second corners exist
and the product of the first corners and them has coefficient one at the top of the wave. -/
theorem eventually_topCoefficient :
    ∀ᶠ A in 𝓝[>] (0 : ℝ),
      ∀ (h : T.IsFurtherFamily (bandCurve G (A * Real.cos φ, -(A * Real.sin φ)))),
        (T.addFamily h).IsAdmissible →
        ∃ (θ : (T.addFamily h).Generator 1 2) (θ' : (T.addFamily h).Generator 2 3)
          (θ'' : (T.addFamily h).Generator 1 3),
          θ.1 = SymmetricProductSpace.mk (fun k => G k (u k, 0)) ∧
          θ''.1 = SymmetricProductSpace.mk (fun k => G k (φ, 0)) ∧
          ∀ (Δ : MultiAnalyticData (T.addFamily h)) {r : ℝ≥0∞} [Fact (1 ≤ r)], 2 < r → r ≠ ⊤ →
            HasTriangleFredholm (range ∘ (T.addFamily h).curve 1)
              (range ∘ (T.addFamily h).curve 2) (range ∘ (T.addFamily h).curve 3) Δ.marked
              Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
              (complexStructurePath _) 1 r →
            HasTriangleFredholmIndex (range ∘ (T.addFamily h).curve 1)
              (range ∘ (T.addFamily h).curve 2) (range ∘ (T.addFamily h).curve 3) Δ.marked
              Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
              (complexStructurePath _) 1 r →
            ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace T.Surface T.d)),
              ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J₁ →
                (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 1 3 (by decide)).IsPath J₃ →
                ∀ P, HoldsForGenericTriangleFamily (range ∘ (T.addFamily h).curve 1)
                    (range ∘ (T.addFamily h).curve 2) (range ∘ (T.addFamily h).curve 3)
                    Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
                  ∃ K, P K ∧ triangleMap (range ∘ (T.addFamily h).curve 1)
                    (range ∘ (T.addFamily h).curve 2) (range ∘ (T.addFamily h).curve 3)
                    (T.addFamily h).w K (Finsupp.single θ 1 ⊗ₜ Finsupp.single θ' 1) θ'' = 1 := by
  obtain ⟨hm, hmρ, hρ⟩ := B.height
  obtain ⟨R, hRc, hR, ⟨i₀, hiR⟩, hRa, hRb, hRends⟩ := B.seen
  have : T2Space T.Surface := T.isOfType.t2Space
  -- thin waves miss the connected set
  have hthin : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ k, ∀ s ∈ Icc (0 : ℝ) (2 * π), G k (s, r) ∉ R :=
    eventually_all.2 fun k => isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun r s => G k (s, r) ∉ R) fun s _ => by
        refine (hRc.isClosed.isOpen_compl.preimage ((B.bands.isBand k).contMDiff.continuous.comp
          (continuous_snd.prodMk continuous_fst))).mem_nhds (x := ((0 : ℝ), s)) ?_
        exact fun e => disjoint_left.1 hRa e (mem_iUnion.2 ⟨k, _, B.core k s⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hthin
  filter_upwards [Ioo_mem_nhdsGT hm, Ioo_mem_nhdsGT hδ] with A hA hAδ h hadm
  have hRw : ∀ k s, G k (s, wave (A * Real.cos φ, -(A * Real.sin φ)) s) ∉ R := fun k s => by
    obtain ⟨s', hs', e⟩ := (show Periodic
        (fun x => G k (x, wave (A * Real.cos φ, -(A * Real.sin φ)) x)) (2 * π) from fun x => by
      simp only [Isotopy.periodic_wave _ x, (B.bands.isBand k).periodic]).exists_mem_Ico₀
        Real.two_pi_pos s
    rw [e]
    exact hball (by
      rw [Real.dist_eq, sub_zero]
      exact (abs_wave_le hA _).trans_lt hAδ.2) k s' (Ico_subset_Icc_self hs')
  choose p φ₁ φ₂ hlo₁ hφ₁ hpφ₂ hφ₂ W hpπ using B.exists_window hA h
  have hpos : ∀ k, ∀ t ∈ Ioc φ (p k), 0 < wave (A * Real.cos φ, -(A * Real.sin φ)) t :=
    fun k t ht => by
    rw [Isotopy.wave_phase]
    exact mul_pos hA.1 (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1])
      (by linarith [ht.2, hpπ k]))
  let θ : (T.addFamily h).Generator 1 2 :=
    ⟨SymmetricProductSpace.mk fun k => (T.addFamily h).curve 1 k (Circle.exp (u k)),
      ⟨_, fun k => ⟨_, rfl⟩, rfl⟩, ⟨_, fun k => ⟨Circle.exp (u k), by
        have e := (W k).strand.zero_left
        rw [(W k).param_a, (W k).param_b _ (by simp [e]), e]⟩, rfl⟩⟩
  have hz : ∀ k, p k ∈ Icc (u k) (p k) := fun k =>
    ⟨((W k).strand.lt_left.trans (W k).strand.lt_right).le, le_rfl⟩
  let θ' : (T.addFamily h).Generator 2 3 :=
    ⟨SymmetricProductSpace.mk fun k => (T.addFamily h).curve 2 k (Circle.exp (p k)),
      ⟨_, fun k => ⟨_, rfl⟩, rfl⟩, ⟨_, fun k => ⟨Circle.exp (p k), by
        have hs := (W k).strand.small _ (hz k)
        rw [(W k).param_b _ hs.1, (W k).param_c _ hs.2, (W k).strand.meet_right]⟩, rfl⟩⟩
  let θ'' : (T.addFamily h).Generator 1 3 :=
    ⟨SymmetricProductSpace.mk fun k => (T.addFamily h).curve 1 k (Circle.exp φ),
      ⟨_, fun k => ⟨_, rfl⟩, rfl⟩, ⟨_, fun k => ⟨Circle.exp φ, by
        have e := (W k).strand.zero_middle
        rw [(W k).param_a, (W k).param_c _ (by simp [e]), e]⟩, rfl⟩⟩
  refine ⟨θ, θ', θ'', congrArg SymmetricProductSpace.mk (funext fun k => B.core k (u k)),
    congrArg SymmetricProductSpace.mk (funext fun k => B.core k φ),
    fun Δ r _ hr hr' hfred hindex => ?_⟩
  exact exists_nhds_coefficient_of_windows Δ hadm (i := 1) (j := 2) (l := 3) (by decide)
    (by decide) (by decide) hr hr' hfred hindex W B.bands.eq_of_apply_eq hpos
    (disjoint_left.2 fun x hx hxw => by
      obtain ⟨k, z, hz, hzg, e⟩ := exists_of_mem_topRegion hpos hx
      exact B.bands.notMem k z ((hzg.trans (B.bound k z.1 ⟨hz.1,
        by linarith [hz.2, hpφ₂ k, hφ₂ k]⟩)).trans_lt (hmρ.trans hρ)) (e ▸ hxw))
    (fun f f' hf hf' h0 h0' hn hn' =>
      B.eq_of_triangleDomain hA h hR hiR hRa hRb hRw hRends hlo₁ hφ₁ hpφ₂ hφ₂ W hf hf' h0 h0'
        hn hn') (θ := θ) (θ' := θ')
    (θ'' := θ'') rfl rfl rfl

end IsBigonSystem

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
