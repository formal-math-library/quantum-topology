/-
Lemmas only: every family of a multi-diagram has small translates.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Translate.Proofs.Copies
import Canon.Lemmas.FurtherTheory.FloerNaturality.Translate.Proofs.WaveTranslate
import Canon.Lemmas.FloerAnalysis.Diag.Regions
import Canon.Lemmas.FloerAnalysis.Diagram.AddFamily
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerApplications.Signs.Finger.FingerRegions

/-!
# Small translates exist

In a multi-diagram the other families consist of fibres in thin bands about one family.  Small
multiples of a wave whose zeros are off them are further families of the multi-diagram, and small
translates of the family for all the others at once (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Section 9.1).

## Main results

* `FurtherTheory.FloerNaturality.exists_waveTranslate`: the translates.
-/

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily bandCurve wave)
open FarFloer.Signs (HasWaveRegion')
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheory.FloerNaturality

/-- Small translates from copies of given families. -/
theorem isWaveTranslate_of_copies {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}
    {G : Fin D.d → ℝ × ℝ → D.Surface} {v v' : ℝ × ℝ} (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v') {a : Fin D.d → Circle → D.Surface}
    (hi : D.curve i = a) (hj : D.curve j = bandCurve G v) (hl : D.curve l = bandCurve G v')
    {Q : Set D.Surface} (hQ : Q.Finite) (hw : range D.w ⊆ Q) (hG : IsBandFamily Q G)
    (hoff : ∀ p ∈ Q, p ∉ circleSet a)
    (h₁ : MeetsEveryRegion (range ∘ a) (range ∘ bandCurve G v) Q)
    (h₂ : MeetsEveryRegion (range ∘ a) (range ∘ bandCurve G v') Q) {ε : ℝ} (hε : 0 < ε)
    (he : ∃ e : ↥(torus (range ∘ a) ∩ torus (range ∘ bandCurve G v)) ≃
        ↥(torus (range ∘ a) ∩ torus (range ∘ bandCurve G v')), ∀ x,
      ∃ (τ : Equiv.Perm (Fin D.d)) (r r' : Fin D.d → D.Surface), x.1 = SymmetricProductSpace.mk r ∧
        (e x).1 = SymmetricProductSpace.mk r' ∧
        ∀ k, HasWaveRegion' G a ε v v' k (τ k) (r k) (r' k) ∧
          HasWaveRegion' G a ε v' v k (τ k) (r' k) (r k)) :
    IsWaveTranslate D G v v' i j l := by
  subst hi
  rw [← hj, ← hl] at he
  exact ⟨hv, hv', hne, hj, hl, ⟨Q, hQ, hw, hG, hoff, hj ▸ h₁, hl ▸ h₂⟩, ε, hε, he⟩

variable {N : ℕ} (M : MultiDiagram N) (j : Fin N)

/-- **Small translates exist.** -/
theorem exists_waveTranslate {K : Set M.Surface} (hK : IsClosed K)
    (hjK : ∀ m, Disjoint (range (M.curve j m)) K) :
    ∃ (G : Fin M.d → ℝ × ℝ → M.Surface) (u : ℝ × ℝ), IsBandFamily (K ∪ range M.w) G ∧
      M.curve j = bandCurve G 0 ∧ ∀ᶠ A in 𝓝[>] (0 : ℝ),
        ∃ h : M.IsFurtherFamily (bandCurve G (A • u)), ∀ i ≠ j,
          IsWaveTranslate (M.addFamily h) G 0 (A • u) i.castSucc j.castSucc (Fin.last N) := by
  classical
  have hne : Nonempty (Fin M.d) := ⟨⟨0, M.d_pos⟩⟩
  -- points that see all regions
  have hmarks : ∀ i : {i : Fin N // i ≠ j}, ∃ B : Set M.Surface, B.Finite ∧ range M.w ⊆ B ∧
      Disjoint B (⋃ k, range (M.curve i k) ∪ range (M.curve j k)) ∧
        MeetsEveryRegion (range ∘ M.curve i) (range ∘ M.curve j) B := fun i =>
    Diag.exists_finite_meetsEveryRegion (M.isCurveFamily_curve i) (M.isCurveFamily_curve j)
      (M.transverse i j i.2) (finite_range M.w) (disjoint_left.2 fun x ⟨m, hm⟩ hx => by
        rw [iUnion_union_distrib] at hx
        exact hx.elim (fun h => M.w_notMem m i (hm ▸ h)) fun h => M.w_notMem m j (hm ▸ h))
  choose B hB hwB hBoff hBmeet using hmarks
  set K' : Set M.Surface := (K ∪ range M.w) ∪ ⋃ i, B i
  have hK' : IsClosed K' := (hK.union (finite_range M.w).isClosed).union
    (isClosed_iUnion_of_finite fun i => (hB i).isClosed)
  have hjK' : ∀ m, Disjoint (range (M.curve j m)) K' := fun m => by
    refine disjoint_left.2 fun x hx hxK => ?_
    rcases hxK with (h | ⟨k, hk⟩) | h
    · exact disjoint_left.1 (hjK m) hx h
    · exact M.w_notMem k j (mem_iUnion.2 ⟨m, hk ▸ hx⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hBoff i) hi (mem_iUnion.2 ⟨m, Or.inr hx⟩)
  -- the bands
  obtain ⟨G, L, φ, hG, hcore, hrad, hφ⟩ := exists_radialBands
    (a := fun p : {i : Fin N // i ≠ j} × Fin M.d => M.curve p.1 p.2) (b := M.curve j)
    (fun p => M.curve_isSmoothEmbedding p.1 p.2) (M.curve_isSmoothEmbedding j) (M.curve_disjoint j)
    (fun p p' m x hx h h' => by
      have h1 : p.1 = p'.1 := by
        by_contra hne
        exact (M.no_triple_point p.1 p'.1 j (fun e => hne (Subtype.ext e)) p'.1.2 p.1.2
          p.2 p'.2 m).le ⟨⟨h, h'⟩, hx⟩
      refine Prod.ext h1 ?_
      by_contra hne
      exact disjoint_left.1 (M.curve_disjoint p.1 hne) h (h1 ▸ h'))
    (fun p m s t e => M.transverse p.1 j p.1.2 p.2 m s t e) hK' hjK'
  have hcore' : M.curve j = bandCurve G 0 := by
    funext m z
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    rw [hcore, hG.bandCurve_exp (by simp)]
    simp [wave]
  have hGw : IsBandFamily (K ∪ range M.w) G :=
    ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp h => hG.notMem i p hp (Or.inl h)⟩
  set u : ℝ × ℝ := (Real.cos φ, -Real.sin φ)
  refine ⟨G, u, hGw, hcore', ?_⟩
  have hwave : ∀ s, wave u s = Real.sin (s - φ) := fun s => by
    simp only [wave, u, Real.sin_sub]
    ring
  have hAu : ∀ A : ℝ, (A * Real.cos φ, -(A * Real.sin φ)) = A • u := fun A =>
    Prod.ext rfl (by simp [u])
  have hrad' : ∀ i : {i : Fin N // i ≠ j}, ∀ m,
      Surgery.IsRadialFamily (G m) (M.curve i) fun k => L m (i, k) := fun i m =>
    ⟨M.curve_isSmoothEmbedding i, fun k => (hrad m).mem_iff (i, k),
      fun k => (hrad m).discrete (i, k)⟩
  have hfurther := M.eventually_isFurtherFamily j
    (⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp h => hG.notMem i p hp (Or.inl (Or.inr h))⟩) hcore
    (φ := φ) fun i hi m s hs h => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact hφ m (⟨i, hi⟩, k) s (((hrad m).mem_iff (⟨i, hi⟩, k) (s, 0) (by simp)).1 hk) hs
  have hcopies := fun i : {i : Fin N // i ≠ j} => eventually_exists_copies
    (M.curve_isSmoothEmbedding i) (M.isCurveFamily_curve i) hG (hrad' i)
    (hcore' ▸ M.transverse i j i.2) (u := u) fun m k s hs => by
      rw [hwave]
      exact hφ m (i, k) s hs
  choose ε hε hcopies using hcopies
  have hlt : ∀ᶠ A in 𝓝[>] (0 : ℝ), |(A • u).1| + |(A • u).2| < 1 :=
    ((Continuous.tendsto' (by fun_prop) (0 : ℝ) 0 (by simp)).eventually_lt_const
      one_pos).filter_mono nhdsWithin_le_nhds
  filter_upwards [hfurther, eventually_all.2 hcopies, hlt, self_mem_nhdsWithin]
    with A h hc hA1 (hA : 0 < A)
  rw [hAu] at h
  refine ⟨h, fun i hi => ?_⟩
  obtain ⟨he, hmeet⟩ := hc ⟨i, hi⟩
  have hu : u ≠ 0 := fun h0 => by
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    simp only [u, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
    have := Real.sin_sq_add_cos_sq φ
    simp [h1, h2] at this
  have hBK : B ⟨i, hi⟩ ⊆ K' := (subset_iUnion B _).trans subset_union_right
  refine isWaveTranslate_of_copies (D := M.addFamily h) (i := i.castSucc) (j := j.castSucc)
    (l := Fin.last N) (a := M.curve i) (by simp) hA1 (smul_ne_zero hA.ne' hu).symm (by simp)
    (by simpa using hcore') (by simp) (hB ⟨i, hi⟩) (hwB ⟨i, hi⟩)
    ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp h => hG.notMem i p hp (hBK h)⟩ (fun p hp hm => ?_)
    (hcore' ▸ hBmeet ⟨i, hi⟩) (hmeet _ hBK (hcore' ▸ hBmeet ⟨i, hi⟩)) (hε ⟨i, hi⟩) he
  obtain ⟨k, hk⟩ := mem_iUnion.1 hm
  exact disjoint_left.1 (hBoff ⟨i, hi⟩) hp (mem_iUnion.2 ⟨k, Or.inl hk⟩)

end FurtherTheory.FloerNaturality

end
