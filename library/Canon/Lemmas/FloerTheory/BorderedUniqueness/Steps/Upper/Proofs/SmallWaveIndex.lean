/-
Lemmas only: discs of a family and a small wave have positive index if those of the cores do.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.BandModel
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FloerApplications.Based.PositivityEnergy.Proofs
import Canon.Lemmas.FloerApplications.Based.TR.DiagramFacts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.Proofs.ClassDifference
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.Proofs.FarPoints
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.Proofs.WaveThin
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.WaveRegions
import Canon.Lemmas.FloerAnalysis.HS.TranslateWindows
import Canon.Lemmas.FloerAnalysis.SURG.ClassEdges
import Canon.Lemmas.FloerAnalysis.ISO.BandModelExists
import Canon.Lemmas.FloerAnalysis.Stab.ModelTurns

/-!
# The index of discs at one small wave

Let every class of discs of the lower circles and the cores of bands with non-negative domain that
is zero at the basepoints and of index at most zero be trivial.  Spliced with the small triangle at
its last generator, such a class of the lower circles and a small wave differs from the triangle at
its first one by a class of the cores, hence by periodic classes of the bands.  These do not jump
across the cores, as the domain does not, so it is zero.

## Main results

* `FloerTheory.BorderedUniqueness.exists_one_le_index_smallWave`: the index at the complex structure.
-/

open Set Function Filter Topology Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open Manifold3
open FloerAnalysis.Isotopy (IsBandFamily bandCurve wave abs_wave_le topPoint topPoint_mem)
open FarFloer.Based (BasedDiagram)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower)
open FarFloer.Signs (HasWaveRegion)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {D : BasedDiagram} {K : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- **Domains at one wave.**  Spliced with the thin triangles a class of a wave gives one of the
cores with the same domain off the bands.  If that class is trivial the domain vanishes. -/
theorem eq_zero_of_waveTriangles_of_cores (hG : IsBandFamily K G) (hK : range D.w ⊆ K) {c : ℝ}
    (hc : |c| < 1) (hc₀ : IsDiagramFamily D (bandCurve G 0))
    (hx₀ : Crosses D.lower (bandCurve G 0)) (hd : IsDiagramFamily D (bandCurve G (c, 0)))
    (hx : Crosses D.lower (bandCurve G (c, 0)))
    (hbc : Crosses (bandCurve G (c, 0)) (bandCurve G 0))
    {R : SymmetricProductSpace D.Surface D.d → SymmetricProductSpace D.Surface D.d → Prop}
    (hR : ∀ z z' y, R z y → R z' y → z = z')
    (hthin : ∀ z ∈ torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G (c, 0)),
      ∃ y ∈ torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G 0), R z y ∧
      ∃ (ψ : TriangleClass (torus (range ∘ D.lower)) (torus (range ∘ bandCurve G (c, 0)))
          (torus (range ∘ bandCurve G 0)) z (SymmetricProductSpace.mk (topPoint G (c, 0) 0)) y)
        (f : D.Surface → ℤ),
        IsTriangleIndex (range ∘ D.lower) (range ∘ bandCurve G (c, 0)) (range ∘ bandCurve G 0) ψ 0 ∧
        HS.IsTriangleMultiplicities D.lower (bandCurve G (c, 0)) (bandCurve G 0) ψ f ∧
        ∀ p, p ∉ circleSet D.lower → p ∉ circleSet (bandCurve G (c, 0)) →
          p ∉ circleSet (bandCurve G 0) → (∀ i (q : ℝ × ℝ), |q.2| < 1 → G i q ≠ p) → f p = 0)
    {x y : SymmetricProductSpace D.Surface D.d}
    (hxm : x ∈ torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G (c, 0)))
    (hym : y ∈ torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G (c, 0)))
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ bandCurve G (c, 0))) x y}
    {f : D.Surface → ℤ} {μ : ℤ}
    (hf : IsDomain (range ∘ D.lower) (range ∘ bandCurve G (c, 0)) φ f)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ bandCurve G (c, 0)) φ μ)
    (hcores : ∀ (g₁ g₂ : SymmetricProductSpace D.Surface D.d)
      (φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ bandCurve G 0)) g₁ g₂)
      (g : D.Surface → ℤ),
      g₁ ∈ torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G 0) →
      g₂ ∈ torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G 0) →
      IsDomain (range ∘ D.lower) (range ∘ bandCurve G 0) φ' g →
      IsMaslovIndex (range ∘ D.lower) (range ∘ bandCurve G 0) φ' μ →
      (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ bandCurve G 0),
        (∀ i (r : ℝ × ℝ), |r.2| < 1 → G i r ≠ q) → g q = f q) →
      g₁ = g₂ ∧ ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ bandCurve G 0), g q = 0) :
    ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ bandCurve G (c, 0)), f q = 0 := by
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hv : |(c, (0 : ℝ)).1| + |(c, (0 : ℝ)).2| < 1 := by simpa using hc
  have hv₀ : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  have ha : IsCurveFamily D.lower := D.isCurveFamily_lower
  have hb : IsCurveFamily (bandCurve G (c, 0)) := hG.isCurveFamily_bandCurve hv
  have he : IsCurveFamily (bandCurve G 0) := hG.isCurveFamily_bandCurve hv₀
  have hcl : ∀ {k : Fin D.d → Circle → D.Surface}, IsCurveFamily k → ∀ l,
      IsClosed (range (k l)) := fun h l => (isCompact_range (h.continuous l)).isClosed
  have hout : ∀ {p}, p ∉ circleSet D.lower → p ∉ circleSet (bandCurve G (c, 0)) →
      p ∈ offCurves (range ∘ D.lower) (range ∘ bandCurve G (c, 0)) :=
    fun h₁ h₂ h => h.elim h₁ h₂
  choose yy hyy hRy ψ f' hψ hf' hf'0 using hthin
  have hsum : HS.IsTriangleMultiplicities D.lower (bandCurve G (c, 0)) (bandCurve G 0)
      (spliceFirst φ (ψ y hym)) (fun p => f p + f' y hym p) := fun p h₁ h₂ h₃ =>
    isTriangleMultiplicity_spliceFirst (a := range ∘ D.lower)
      (b := range ∘ bandCurve G (c, 0)) (c := range ∘ bandCurve G 0) h₁ h₂ h₃
      ((hf p (hout (fun h => (mem_iUnion.1 h).elim h₁) fun h => (mem_iUnion.1 h).elim h₂) _).2 rfl)
      (hf' y hym p h₁ h₂ h₃)
  obtain ⟨φ', g, P, n, hg, hφ', hfg, hPout, hPk, hPb, hPc⟩ := exists_band_difference_second
    (σ := Equiv.refl _) hG ⟨one_pos, le_rfl⟩ hv hv₀ ha hb he hx hbc hx₀ rfl rfl
    ⟨⟨_, fun k => (topPoint_mem hG _ _ k).1, rfl⟩, ⟨_, fun k => (topPoint_mem hG _ _ k).2, rfl⟩⟩
    hxm (hyy x hxm) (hyy y hym) (hψ x hxm)
    (Polygon.isTriangleIndex_spliceFirst ha hb he hx hbc hx₀ hμ (hψ y hym)) (hf' x hxm) hsum
  simp only [add_zero, sub_zero] at hφ'
  have hband : ∀ {p : D.Surface}, (∀ i (r : ℝ × ℝ), |r.2| < 1 → G i r ≠ p) →
      p ∉ circleSet (bandCurve G (c, 0)) := fun {p} hp h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    obtain ⟨t, rfl⟩ := (hG.range_bandCurve _ i).le hi
    exact hp i _ ((abs_wave_le _ t).trans_lt hv) rfl
  have hgf : ∀ p, p ∈ offCurves (range ∘ D.lower) (range ∘ bandCurve G 0) →
      (∀ i (r : ℝ × ℝ), |r.2| < 1 → G i r ≠ p) → g p = f p := fun p hp hp' => by
    have h₁ : p ∉ circleSet D.lower := fun h => hp (Or.inl h)
    have h₃ : p ∉ circleSet (bandCurve G 0) := fun h => hp (Or.inr h)
    have h := hfg p h₁ (hband hp') h₃
    rw [hPout p (hband hp') h₃ hp', hf'0 x hxm p h₁ (hband hp') h₃ hp',
      hf'0 y hym p h₁ (hband hp') h₃ hp'] at h
    linarith
  have hwband : ∀ m i (r : ℝ × ℝ), |r.2| < 1 → G i r ≠ D.w m := fun m i r hr he' =>
    hG.notMem i r hr (he' ▸ hK (mem_range_self m))
  -- the class of the cores is trivial, so the two triangles are one
  obtain ⟨hxy, hg0⟩ := hcores _ _ φ' g (hyy x hxm) (hyy y hym) hg hφ' hgf
  obtain rfl : x = y := hR x y (yy x hxm) (hRy x hxm) (by rw [hxy]; exact hRy y hym)
  have hfP : ∀ p, p ∉ circleSet D.lower → p ∉ circleSet (bandCurve G (c, 0)) →
      p ∉ circleSet (bandCurve G 0) → f p = P p := by
    intro p h₁ h₂ h₃
    have h := hfg p h₁ h₂ h₃
    rw [hg0 p fun h => h.elim h₁ h₃, zero_add] at h
    linarith
  -- no jump across the cores
  have hn : ∀ k, n k = 0 := fun k => by
    obtain ⟨θ, hθa, hθb⟩ := HS.exists_angle_notMem_two ha he hb (Isotopy.crosses_swap hx₀)
      (Isotopy.crosses_swap hbc) k
    have hθb' : bandCurve G 0 k (Circle.exp θ) ∉ circleSet (bandCurve G (c, 0)) := fun h =>
      (mem_iUnion.1 h).elim hθb
    have hθab : bandCurve G 0 k (Circle.exp θ) ∉
        curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ bandCurve G (c, 0)) := fun h =>
      h.elim (fun h => (mem_iUnion.1 h).elim hθa) hθb'
    have h0 : HasJump f (bandCurve G 0 k) θ 0 := Surgery.hasJump_zero
      ((isClosed_iUnion_of_finite (hcl ha)).union (isClosed_iUnion_of_finite (hcl hb)))
      (fun u hu v hv' => hf.eq_of_mem_connectedComponentIn (hcl ha) (hcl hb) hu hv') hθab
    have h1 : HasJump f (bandCurve G 0 k) θ (-n k) := by
      filter_upwards [hPc k θ hθb', Stab.eventually_sidePoint_mem_offCurves he ha hθa,
        Stab.eventually_sidePoint_mem_offCurves he hb hθb] with ε h hea heb
      rwa [hfP _ (fun h => hea.1 (Or.inr h)) (fun h => heb.1 (Or.inr h))
          (fun h => hea.1 (Or.inl h)),
        hfP _ (fun h => hea.2 (Or.inr h)) (fun h => heb.2 (Or.inr h))
          (fun h => hea.2 (Or.inl h))]
    have := h0.unique h1
    omega
  have hU : (⋃ i : Bool, circleSet (cond i (bandCurve G (c, 0)) (bandCurve G 0)))ᶜ =
      offCurves (range ∘ bandCurve G (c, 0)) (range ∘ bandCurve G 0) := by
    ext q
    simp [offCurves, curveUnion, circleSet]
    tauto
  have hP : ∀ p ∈ offCurves (range ∘ bandCurve G (c, 0)) (range ∘ bandCurve G 0), P p = 0 := by
    intro p hp
    obtain ⟨m, -⟩ := (hd.component p fun h => hp (Or.inl h)).exists
    refine HS.eq_zero_of_hasJump_zero 
      (C := fun i : Bool => cond i (bandCurve G (c, 0)) (bandCurve G 0))
      (by rintro (_ | _); exacts [he, hb]) (finite_curves_inter hb he hbc) (g := P)
      (by
        rintro (_ | _) (_ | _) h
        exacts [absurd rfl h, fun q hq => ⟨hq.2, hq.1⟩, fun q hq => hq, absurd rfl h])
      (fun u hu u' hu' => hPk u (hU ▸ hu) u' (hU ▸ hu')) (fun i k θ hθ => ?_) (y₀ := D.w m)
      ?_ (fun h => hd.w_notMem m h.1)
      (hPout _ (hd.w_notMem m) (hc₀.w_notMem m) (hwband m)) p ?_
    · cases i
      · exact neg_zero (G := ℤ) ▸ hn k ▸ hPc k θ fun h => hθ ⟨h, mem_iUnion.2 ⟨k, _, rfl⟩⟩
      · exact hn k ▸ hPb k θ fun h => hθ ⟨mem_iUnion.2 ⟨k, _, rfl⟩, h⟩
    · intro h
      obtain ⟨_ | _, hi⟩ := mem_iUnion.1 h
      exacts [hc₀.w_notMem m hi, hd.w_notMem m hi]
    · rintro (h | h)
      · exact (hU.symm ▸ hp) h
      · exact hp (Or.inl h.1)
  intro q hq
  obtain ⟨q', hq', hq''⟩ := (dense_compl_iUnion_curves ha hb he).inter_open_nonempty _
    (((isClosed_iUnion_of_finite (hcl ha)).union
      (isClosed_iUnion_of_finite (hcl hb))).isOpen_compl.connectedComponentIn)
    ⟨q, mem_connectedComponentIn hq⟩
  simp only [comp_apply, mem_compl_iff, iUnion_union_distrib, mem_union, not_or] at hq''
  rw [← hf.eq_of_mem_connectedComponentIn (hcl ha) (hcl hb) hq hq',
    hfP q' hq''.1.1 hq''.1.2 hq''.2]
  exact hP q' fun h => h.elim hq''.1.2 hq''.2

/-- **Trivial domains at one wave.**  The thin triangles at the generators of a wave carry the
triviality of the discs of the cores to those of the wave. -/
theorem eq_zero_of_waveTriangles (hG : IsBandFamily K G) (hK : range D.w ⊆ K) {c : ℝ}
    (hc : |c| < 1) (hc₀ : IsDiagramFamily D (bandCurve G 0))
    (hx₀ : Crosses D.lower (bandCurve G 0)) (hd : IsDiagramFamily D (bandCurve G (c, 0)))
    (hx : Crosses D.lower (bandCurve G (c, 0)))
    (hbc : Crosses (bandCurve G (c, 0)) (bandCurve G 0))
    (hfar : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ bandCurve G 0),
      ∃ q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ bandCurve G 0)) p,
        ∀ i (r : ℝ × ℝ), |r.2| < 1 → G i r ≠ q)
    (htriv : ∀ (g₁ g₂ : SymmetricProductSpace D.Surface D.d)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ bandCurve G 0)) g₁ g₂)
      (g : D.Surface → ℤ) (ν : ℤ),
      g₁ ∈ torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G 0) →
      g₂ ∈ torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G 0) →
      IsDomain (range ∘ D.lower) (range ∘ bandCurve G 0) φ g →
      IsMaslovIndex (range ∘ D.lower) (range ∘ bandCurve G 0) φ ν →
      (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ bandCurve G 0), 0 ≤ g q) →
      (∀ m, g (D.w m) = 0) → ν ≤ 0 →
      g₁ = g₂ ∧ ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ bandCurve G 0), g q = 0)
    {R : SymmetricProductSpace D.Surface D.d → SymmetricProductSpace D.Surface D.d → Prop}
    (hR : ∀ z z' y, R z y → R z' y → z = z')
    (hthin : ∀ z ∈ torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G (c, 0)),
      ∃ y ∈ torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G 0), R z y ∧
      ∃ (ψ : TriangleClass (torus (range ∘ D.lower)) (torus (range ∘ bandCurve G (c, 0)))
          (torus (range ∘ bandCurve G 0)) z (SymmetricProductSpace.mk (topPoint G (c, 0) 0)) y)
        (f : D.Surface → ℤ),
        IsTriangleIndex (range ∘ D.lower) (range ∘ bandCurve G (c, 0)) (range ∘ bandCurve G 0) ψ 0 ∧
        HS.IsTriangleMultiplicities D.lower (bandCurve G (c, 0)) (bandCurve G 0) ψ f ∧
        ∀ p, p ∉ circleSet D.lower → p ∉ circleSet (bandCurve G (c, 0)) →
          p ∉ circleSet (bandCurve G 0) → (∀ i (q : ℝ × ℝ), |q.2| < 1 → G i q ≠ p) → f p = 0)
    {x y : SymmetricProductSpace D.Surface D.d}
    (hxm : x ∈ torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G (c, 0)))
    (hym : y ∈ torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G (c, 0)))
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ bandCurve G (c, 0))) x y}
    {f : D.Surface → ℤ} {μ : ℤ}
    (hf : IsDomain (range ∘ D.lower) (range ∘ bandCurve G (c, 0)) φ f)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ bandCurve G (c, 0)) φ μ)
    (hnn : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ bandCurve G (c, 0)), 0 ≤ f q)
    (hw : ∀ m, f (D.w m) = 0) (hμ0 : μ ≤ 0) :
    ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ bandCurve G (c, 0)), f q = 0 := by
  have hv : |(c, (0 : ℝ)).1| + |(c, (0 : ℝ)).2| < 1 := by simpa using hc
  have hband : ∀ {p : D.Surface}, (∀ i (r : ℝ × ℝ), |r.2| < 1 → G i r ≠ p) →
      p ∉ circleSet (bandCurve G (c, 0)) := fun {p} hp h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    obtain ⟨t, rfl⟩ := (hG.range_bandCurve _ i).le hi
    exact hp i _ ((abs_wave_le _ t).trans_lt hv) rfl
  refine eq_zero_of_waveTriangles_of_cores hG hK hc hc₀ hx₀ hd hx hbc hR hthin hxm hym hf hμ
    fun g₁ g₂ φ' g hg₁ hg₂ hg hφ' hgf => htriv g₁ g₂ φ' g μ hg₁ hg₂ hg hφ' (fun q hq => ?_)
      (fun m => (hgf _ (fun h => h.elim (fun h => D.w_notMem m (Or.inl h)) (hc₀.w_notMem m))
        fun i r hr he => hG.notMem i r hr (he ▸ hK (mem_range_self m))).trans (hw m)) hμ0
  obtain ⟨q', hq', hfar'⟩ := hfar q hq
  have hq'o := connectedComponentIn_subset _ _ hq'
  rw [← hg.eq_of_mem_connectedComponentIn
    (fun l => (isCompact_range (D.isCurveFamily_lower.continuous l)).isClosed)
    (fun l => (isCompact_range ((hG.isCurveFamily_bandCurve (by simp)).continuous l)).isClosed)
    hq hq', hgf q' hq'o hfar']
  exact hnn q' fun h => h.elim (fun h => hq'o (Or.inl h)) (hband hfar')

/-- **The triangles at small waves.**  Below a bound every generator of the lower circles and a
wave has a thin triangle to one of the cores at the top, which determines it. -/
theorem exists_waveTriangles (hG : IsBandFamily K G) (hK : range D.w ⊆ K)
    (hc₀ : IsDiagramFamily D (bandCurve G 0)) (hx₀ : Crosses D.lower (bandCurve G 0))
    (hoff : ∀ i u, Real.sin u = 0 → G i (u, 0) ∉ circleSet D.lower) :
    ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ c : ℝ, |c| < τ →
      ∃ (_ : IsDiagramFamily D (bandCurve G (c, 0)))
        (_ : Crosses D.lower (bandCurve G (c, 0))), c ≠ 0 →
      Crosses (bandCurve G (c, 0)) (bandCurve G 0) ∧
      ∃ R : SymmetricProductSpace D.Surface D.d → SymmetricProductSpace D.Surface D.d → Prop,
        (∀ z z' y, R z y → R z' y → z = z') ∧
        ∀ z ∈ torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G (c, 0)),
        ∃ y ∈ torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G 0), R z y ∧
        ∃ (ψ : TriangleClass (torus (range ∘ D.lower)) (torus (range ∘ bandCurve G (c, 0)))
            (torus (range ∘ bandCurve G 0)) z (SymmetricProductSpace.mk (topPoint G (c, 0) 0)) y)
          (f : D.Surface → ℤ),
          IsTriangleIndex (range ∘ D.lower) (range ∘ bandCurve G (c, 0)) (range ∘ bandCurve G 0)
            ψ 0 ∧
          HS.IsTriangleMultiplicities D.lower (bandCurve G (c, 0)) (bandCurve G 0) ψ f ∧
          ∀ p, p ∉ circleSet D.lower → p ∉ circleSet (bandCurve G (c, 0)) →
            p ∉ circleSet (bandCurve G 0) → (∀ i (q : ℝ × ℝ), |q.2| < 1 → G i q ≠ p) →
            f p = 0 := by
  classical
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have : Nonempty (Fin D.d) := ⟨⟨0, D.d_pos⟩⟩
  have hv₀ : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  set a := D.lower
  have ha : IsCurveFamily a := D.isCurveFamily_lower
  have hb₀ : IsCurveFamily (bandCurve G 0) := hG.isCurveFamily_bandCurve hv₀
  have hexp : ∀ i u, bandCurve G 0 i (Circle.exp u) = G i (u, 0) := fun i u => by
    rw [hG.bandCurve_exp hv₀]
    simp [wave]
  set X := circleSet a ∩ circleSet (bandCurve G 0)
  have hXfin : X.Finite := finite_curves_inter ha hb₀ hx₀
  -- the regions at the crossings of the cores
  have hloc : ∀ p ∈ X, ∃ (m i : Fin D.d) (N : Set D.Surface), p ∈ range (a m) ∧
      p ∈ range (bandCurve G 0 i) ∧ N ∈ 𝓝 p ∧ ∃ ε > 0, ∃ τ > 0, ∀ c : ℝ, |c| < τ → c ≠ 0 →
        ∀ x ∈ range (a m) ∩ range (bandCurve G (c, 0) i), x ∈ N →
          ∀ v ∈ range (a m) ∩ range (bandCurve G 0 i), v ∈ N →
            HasWaveRegion G a ε (c, 0) 0 m i x v := by
    rintro p ⟨hpA, hpB⟩
    obtain ⟨m, u, hu⟩ := mem_iUnion.1 hpA
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hpB
    obtain ⟨N, hN, ε, hε, τ, hτ, hreg⟩ := exists_sineRegion i (hG.isBand i) ha m
      ((hb₀.contMDiff i).of_le le_rfl) (hexp i) (hu.trans hz.symm)
      (hx₀ m i u z (hu.trans hz.symm)) fun him => by
        obtain ⟨t, rfl⟩ := Circle.exp_surjective z
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at him
        exact hoff i t him (by rw [← hexp, hz]; exact hpA)
    rw [hz] at hN
    refine ⟨m, i, N, ⟨u, hu⟩, ⟨z, hz⟩, hN, ε, hε, min τ 1, lt_min hτ one_pos,
      fun c hc hne x hx hxN v hv hvN => hreg c 0 (hc.trans_le (min_le_left _ _))
        (by simpa using hτ) hne _ _ (fun t => ?_) (fun t => ?_) x hx hxN v hv hvN⟩
    · rw [hG.bandCurve_exp (by simpa using hc.trans_le (min_le_right _ _))]
      simp [wave]
    · rw [hexp]
      simp
  choose! mp ip N hmp hip hN εp hεp τp hτp hreg using hloc
  obtain ⟨ε, hε, hεle⟩ : ∃ ε > 0, ∀ p ∈ X, ε ≤ εp p :=
    (((hXfin.eventually_all.2 fun p hp => eventually_le_nhds (hεp p hp)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists.imp
      fun e he => ⟨he.2, he.1⟩
  obtain ⟨Q, K', circ, lo, hi, ch, q, -, hfar⟩ := HS.exists_farData ha hb₀ hx₀ finite_empty
    (empty_subset _)
  obtain ⟨τ₀, hτ₀, htrans⟩ := HS.exists_translate ha hb₀ hx₀ hG.isBand hexp hG.eq_of_apply_eq hfar
    (U := N) hN
  have hcross : ∀ᶠ c in 𝓝 (0 : ℝ), |c| < 1 → Crosses a (bandCurve G (c, 0)) := by
    have hα := FloerAnalysis.Isotopy.isCircleSystem_comp_exp (K := (∅ : Set D.Surface))
      D.lower_isSmoothEmbedding ha.disjoint fun i => disjoint_empty _
    have h₀ := FloerAnalysis.Isotopy.isTransverse_comp_exp D.lower_isSmoothEmbedding
      hc₀.isSmoothEmbedding hx₀
    simp only [show ∀ i, bandCurve G 0 i ∘ Circle.exp = fun u => G i (u, 0) from
      fun i => funext (hexp i)] at h₀
    filter_upwards [((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) (0 : ℝ × ℝ) rfl
      ).eventually (eventually_all.2 fun j => eventually_all.2 fun i =>
        (hG.isBand i).eventually_transverse_wave (hα.contMDiff j) (hα.periodic j) (h₀ j i))]
      with c h hc j i s t hst
    have := FloerAnalysis.Isotopy.IsTransverse.velocity_circleDescent
      (α := fun j => D.lower j ∘ Circle.exp)
      (γ := FloerAnalysis.Isotopy.waveGraph G (c, 0)) (fun j i => h j i) hα
      (hG.isCircleSystem_waveGraph (by simpa using hc)) j i s t
    simp only [Manifold.circleDescent_comp_exp] at this
    exact this hst
  have hsmall : ∀ᶠ c in 𝓝 (0 : ℝ), |c| < τ₀ ∧ (∀ p ∈ X, |c| < τp p) ∧ |c| < 1 := by
    have h := fun {r : ℝ} (hr : 0 < r) =>
      (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const hr
    exact (h hτ₀).and ((hXfin.eventually_all.2 fun p hp => h (hτp p hp)).and (h one_pos))
  obtain ⟨τ, hτ, hball⟩ := Metric.eventually_nhds_iff.1 (hsmall.and hcross)
  refine ⟨min τ 1, ⟨lt_min hτ one_pos, min_le_right _ _⟩, fun c hc => ?_⟩
  obtain ⟨⟨hcτ₀, hcp, hc1⟩, hcr⟩ := hball (y := c)
    (by rw [Real.dist_eq, sub_zero]; exact hc.trans_le (min_le_left _ _))
  have hv : |(c, (0 : ℝ)).1| + |(c, (0 : ℝ)).2| < 1 := by simpa using hc1
  have hs := hG.isCircleSystem_waveGraph hv
  have hdis : Pairwise fun i j => Disjoint (range (bandCurve G (c, 0) i))
      (range (bandCurve G (c, 0) j)) := fun i j hij => by
    simp only [bandCurve, Manifold.range_circleDescent (hs.periodic _)]
    exact hs.disjoint hij
  have hd : IsDiagramFamily D (bandCurve G (c, 0)) :=
    hc₀.move (finite_range D.w).isClosed subset_rfl
      (FloerAnalysis.Isotopy.isSmoothCircleIsotopy_mono
        (hG.isSmoothCircleIsotopy_bandCurve (v := 0) (by simp) hv) hK)
      hs.isSmoothEmbedding_circleDescent hdis
  have hx : Crosses a (bandCurve G (c, 0)) := hcr hc1
  refine ⟨hd, hx, fun hne => ?_⟩
  have hbc : Crosses (bandCurve G (c, 0)) (bandCurve G 0) := fun i j s t hst =>
    (hG.isTransverse_waveGraph hv hv₀ fun h => hne (congrArg Prod.fst h)).velocity_circleDescent
      hs (hG.isCircleSystem_waveGraph hv₀) i j s t hst
  refine ⟨hbc, ?_⟩
  have hb := hG.isCurveFamily_bandCurve hv
  obtain ⟨-, T, hT, hTN, hTidx⟩ := htrans (fun _ => wave (c, 0))
    (fun _ => (FloerAnalysis.Isotopy.contDiff_wave _).differentiable (by simp))
    (fun _ => FloerAnalysis.Isotopy.periodic_wave _)
    (fun _ s => (abs_wave_le _ s).trans_lt (by simpa using hcτ₀))
    (fun _ s => by
      have h : wave (c, 0) = fun s => c * Real.sin s := funext fun s => by simp [wave]
      rw [h, deriv_const_mul _ (Real.differentiable_sin s), Real.deriv_sin, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one s)).trans_lt hcτ₀)
    _ hb (fun i s => hG.bandCurve_exp hv i s)
  refine ⟨fun z y => ∃ t p : Fin D.d → D.Surface, SymmetricProductSpace.mk t = z ∧
    SymmetricProductSpace.mk p = y ∧ ∀ m, T (p m) = t m, ?_, fun z hz => ?_⟩
  · rintro z z' y ⟨t, p, rfl, hp, ht⟩ ⟨t', p', rfl, hp', ht'⟩
    obtain ⟨π', hπ'⟩ := (SymmetricProductSpace.mk_eq_mk_iff p' p).1 (hp'.trans hp.symm)
    rw [show t = t' ∘ π' from funext fun m => (ht m).symm.trans
      ((congrArg T (congrFun hπ' m)).trans (ht' _))]
    exact Transport.mk_comp_perm t' π'
  obtain ⟨⟨t, hta, rfl⟩, r, hr, hrt⟩ := hz
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff r t).1 hrt
  have htb : ∀ m, t m ∈ range (bandCurve G (c, 0) (σ m)) := fun m => by
    rw [congrFun hσ m]
    exact hr _
  set p : Fin D.d → D.Surface := invFunOn T X ∘ t
  have hts : ∀ m, t m ∈ circleSet a ∩ circleSet (bandCurve G (c, 0)) := fun m =>
    ⟨mem_iUnion.2 ⟨m, hta m⟩, mem_iUnion.2 ⟨_, htb m⟩⟩
  have hpX : ∀ m, p m ∈ X := fun m => hT.surjOn.mapsTo_invFunOn (hts m)
  have hTp : ∀ m, T (p m) = t m := fun m => hT.surjOn.rightInvOn_invFunOn (hts m)
  have hpa : ∀ m, p m ∈ range (a m) := fun m => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hpX m).1
    obtain rfl : j = m := by
      by_contra hjm
      exact disjoint_left.1 (ha.disjoint hjm) (hTp m ▸ (hTidx _ (hpX m) j).1 hj) (hta m)
    exact hj
  have hpb : ∀ m, p m ∈ range (bandCurve G 0 (σ m)) := fun m => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hpX m).2
    obtain rfl : j = σ m := by
      by_contra hjm
      exact disjoint_left.1 (hb.disjoint hjm) (hTp m ▸ (hTidx _ (hpX m) j).2.1 hj) (htb m)
    exact hj
  have hmeq : ∀ m, mp (p m) = m ∧ ip (p m) = σ m := fun m =>
    ⟨by_contra fun h => disjoint_left.1 (ha.disjoint h) (hmp _ (hpX m)) (hpa m),
      by_contra fun h => disjoint_left.1 (hb₀.disjoint h) (hip _ (hpX m)) (hpb m)⟩
  have hregm : ∀ m, HasWaveRegion G a ε (c, 0) 0 m (σ m) (t m) (p m) := fun m => by
    have h := hreg _ (hpX m) c (hcp _ (hpX m)) hne (t m)
    rw [(hmeq m).1, (hmeq m).2] at h
    obtain ⟨K₁, E, Φ, Ψ, φ, h₁, h₂, h₃⟩ := h ⟨hta m, htb m⟩ (hTp m ▸ hTN _ (hpX m)) (p m)
      ⟨hpa m, hpb m⟩ (mem_of_mem_nhds (hN _ (hpX m)))
    refine ⟨K₁, E, Φ, Ψ, φ, h₁, h₂.trans (image_mono ?_), h₃⟩
    exact fun q hq => ⟨hq.1, lt_of_le_of_lt (by linarith [hεle _ (hpX m)]) hq.2⟩
  have h3 : circleSet a ∩ circleSet (bandCurve G (c, 0)) ∩ circleSet (bandCurve G 0) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun q ⟨⟨hqa, hqb⟩, hqe⟩ => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hqb
    obtain ⟨j, hj⟩ := mem_iUnion.1 hqe
    obtain ⟨s, rfl⟩ := (hG.range_bandCurve _ i).le hi
    obtain ⟨s', hs'⟩ := (hG.range_bandCurve _ j).le hj
    obtain rfl := hG.eq_of_apply_eq j i (s', wave 0 s') (s, wave (c, 0) s)
      ((abs_wave_le _ _).trans_lt hv₀) ((abs_wave_le _ _).trans_lt hv) hs'
    obtain ⟨h2, -⟩ := (hG.isBand j).injective (s', wave 0 s') (s, wave (c, 0) s)
      ((abs_wave_le _ _).trans_lt hv₀) ((abs_wave_le _ _).trans_lt hv) hs'
    have h0 : wave (c, 0) s = 0 := h2.symm.trans (by simp [wave])
    refine hoff j s ?_ (h0 ▸ hqa)
    simpa [wave, hne] using h0
  refine ⟨SymmetricProductSpace.mk p, ⟨⟨p, hpa, rfl⟩, ⟨p ∘ σ.symm, fun k => ?_,
    Transport.mk_comp_perm p σ.symm⟩⟩, ⟨t, p, rfl, rfl, hTp⟩, ?_⟩
  · show p (σ.symm k) ∈ range (bandCurve G 0 k)
    simpa using hpb (σ.symm k)
  obtain ⟨ψ, f, hμ, hf, hf0⟩ := exists_thinClass_of_waveRegions hG hv hv₀ ha
    (fun k => ((D.lower_isSmoothEmbedding k).comp_circleExp (by simp)).1) hx hbc hx₀ h3 hregm
  exact ⟨ψ, f, hμ, hf, fun q h₁ h₂ h₃ hq => (hf0 q h₁ h₂ h₃).2 fun i r hr _ => hq i r hr⟩

/-- Non-constant discs at the complex structure have index at least one where non-negative domains
of index at most zero vanish. -/
theorem exists_one_le_index_of_trivial {b : Fin D.d → Circle → D.Surface}
    (hd : IsDiagramFamily D b) (hx : Crosses D.lower b)
    {x y : SymmetricProductSpace D.Surface D.d}
    (hxm : x ∈ torus (range ∘ D.lower) ∩ torus (range ∘ b))
    (hym : y ∈ torus (range ∘ D.lower) ∩ torus (range ∘ b))
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ b)) x y}
    (htriv : ∀ (f : D.Surface → ℤ) (ν : ℤ), IsDomain (range ∘ D.lower) (range ∘ b) φ f →
      IsMaslovIndex (range ∘ D.lower) (range ∘ b) φ ν →
      (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ b), 0 ≤ f q) → (∀ m, f (D.w m) = 0) → ν ≤ 0 →
      ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ b), f q = 0)
    (hfree : IsWFree (range ∘ D.lower) (range ∘ b) D.w φ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
      (complexStructurePath (SymmetricProductSpace D.Surface D.d))
      (torus (range ∘ D.lower)) (torus (range ∘ b)) x y φ)
    (hne : ∃ z z', u z ≠ u z') :
    ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ D.lower) (range ∘ b) φ ν := by
  let D' := withCircles (isDiagramFamily_lower D) hd hx
  obtain ⟨A⟩ := FarFloer.Based.nonempty_analyticData D'
  obtain ⟨M, hM⟩ := FarFloer.Based.exists_metric_forall_domain_nonneg_and_energy_le D'
  obtain ⟨f, hf, hpos, hconst⟩ :=
    (hM A _ A.isPath_complexStructurePath ⟨x, hxm⟩ ⟨y, hym⟩ φ).1 u hu
  obtain ⟨ν, hν⟩ := (FarFloer.Based.TR.existsUnique_isMaslovIndex (D := D') (x := ⟨x, hxm⟩)
    (y := ⟨y, hym⟩) φ).exists
  refine ⟨ν, ?_, hν⟩
  by_contra hlt
  have h0 := htriv f ν hf hν (fun q hq => hpos q hq)
    ((hf.isWFree_iff fun m => D'.w_notMem m).1 hfree) (by omega)
  obtain ⟨z, z', hzz⟩ := hne
  exact hzz ((hconst fun q hq => h0 q hq) z |>.trans ((hconst fun q hq => h0 q hq) z').symm)

/-- **The index at a small wave.**  If the classes of the lower circles and the cores with
non-negative domain, zero at the basepoints and of index at most zero are trivial, then the free
non-constant discs of the lower circles and a small wave at the complex structure have index at
least one. -/
theorem exists_one_le_index_smallWave (hG : IsBandFamily K G) (hK : range D.w ⊆ K)
    (hc₀ : IsDiagramFamily D (bandCurve G 0)) (hx₀ : Crosses D.lower (bandCurve G 0))
    (hoff : ∀ i u, Real.sin u = 0 → G i (u, 0) ∉ circleSet D.lower)
    (htriv : ∀ (g₁ g₂ : SymmetricProductSpace D.Surface D.d)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ bandCurve G 0)) g₁ g₂)
      (g : D.Surface → ℤ) (ν : ℤ),
      g₁ ∈ torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G 0) →
      g₂ ∈ torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G 0) →
      IsDomain (range ∘ D.lower) (range ∘ bandCurve G 0) φ g →
      IsMaslovIndex (range ∘ D.lower) (range ∘ bandCurve G 0) φ ν →
      (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ bandCurve G 0), 0 ≤ g q) →
      (∀ m, g (D.w m) = 0) → ν ≤ 0 →
      g₁ = g₂ ∧ ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ bandCurve G 0), g q = 0) :
    ∃ τ > 0, ∀ c : ℝ, |c| < τ → ∀ (x y : SymmetricProductSpace D.Surface D.d),
      x ∈ torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G (c, 0)) →
      y ∈ torus (range ∘ D.lower) ∩ torus (range ∘ bandCurve G (c, 0)) →
      ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ bandCurve G (c, 0))) x y),
      IsWFree (range ∘ D.lower) (range ∘ bandCurve G (c, 0)) D.w φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
        (complexStructurePath (SymmetricProductSpace D.Surface D.d))
        (torus (range ∘ D.lower)) (torus (range ∘ bandCurve G (c, 0))) x y φ,
      (∃ z z', u z ≠ u z') →
      ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ D.lower) (range ∘ bandCurve G (c, 0)) φ ν := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  obtain ⟨ρ, hρ, hfar⟩ := (Filter.Eventually.and
    (show ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioc (0 : ℝ) 1 from Ioc_mem_nhdsGT zero_lt_one)
    (eventually_forall_region_far hG D.isCurveFamily_lower hx₀)).exists
  set G' : Fin D.d → ℝ × ℝ → D.Surface := fun i r => G i (r.1, ρ * r.2) with hG'def
  have hG' : IsBandFamily K G' :=
    { isBand := fun i => Surgery.isBand_scale (hG.isBand i) hρ.1 hρ.2
      eq_of_apply_eq := fun i j r s hr hs => hG.eq_of_apply_eq i j _ _
        (Surgery.abs_mul_lt hρ.1 hρ.2 hr) (Surgery.abs_mul_lt hρ.1 hρ.2 hs)
      notMem := fun i r hr => hG.notMem i _ (Surgery.abs_mul_lt hρ.1 hρ.2 hr) }
  have hscale : ∀ c : ℝ, bandCurve G' (c / ρ, 0) = bandCurve G (c, 0) := fun c => by
    simpa using bandCurve_scale G hρ.1.ne' (c, 0)
  have h0 : bandCurve G' 0 = bandCurve G 0 :=
    (congrArg (bandCurve G') (show (0 : ℝ × ℝ) = (0 / ρ, 0) by rw [zero_div]; rfl)).trans (hscale 0)
  have hfar' : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ bandCurve G 0),
      ∃ q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ bandCurve G 0)) p,
        ∀ i (r : ℝ × ℝ), |r.2| < 1 → G' i r ≠ q := fun p hp => by
    obtain ⟨q, hq, hq'⟩ := hfar p hp
    refine ⟨q, hq, fun i r hr => interior_subset hq' i _ ?_⟩
    rw [abs_mul, abs_of_pos hρ.1]
    exact mul_lt_of_lt_one_right hρ.1 hr
  rw [← h0] at hc₀ hx₀ htriv hfar'
  obtain ⟨τ, hτ, hdata⟩ := exists_waveTriangles hG' hK hc₀ hx₀
    (fun i u hu => by simpa [hG'def] using hoff i u hu)
  refine ⟨ρ * τ, mul_pos hρ.1 hτ.1, fun c hc => ?_⟩
  rw [← hscale c]
  set c' := c / ρ
  have hc' : |c'| < τ := by
    rwa [abs_div, abs_of_pos hρ.1, div_lt_iff₀ hρ.1, mul_comm]
  obtain ⟨hd, hx, hthin⟩ := hdata c' hc'
  rcases eq_or_ne c' 0 with h | h
  · rw [h]
    intro x y hxm hym φ hfree u hu hne
    exact exists_one_le_index_of_trivial hc₀ hx₀ hxm hym (fun f ν hf hν hnn hw hν0 =>
      (htriv x y φ f ν hxm hym hf hν hnn hw hν0).2) hfree hu hne
  · intro x y hxm hym φ hfree u hu hne
    obtain ⟨hbc, R, hR, hthin'⟩ := hthin h
    exact exists_one_le_index_of_trivial hd hx hxm hym (fun f ν hf hν hnn hw hν0 =>
      eq_zero_of_waveTriangles hG' hK (hc'.trans_le hτ.2) hc₀ hx₀ hd hx hbc hfar' htriv hR
        hthin' hxm hym hf hν hnn hw hν0) hfree hu hne

end FloerTheory.BorderedUniqueness

end
