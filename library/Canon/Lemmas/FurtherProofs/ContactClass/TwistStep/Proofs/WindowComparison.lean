/-
The crossings in the windows of three families are boundaries for one pair if they are for another.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Counts.Proofs.RegionCounts
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.Proofs.Comparison
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.TripleDomains

/-!
# Boundaries in the windows of three families

Let three families cross one another in windows of disjoint bands, with a small triangle in each
window, and let the crossings of the second and the third family there form a cycle.  If the
crossings of the first and the second family in the windows form a boundary, so do those of the
first and the third.

## Main results

* `FurtherProofs.ContactClass.IsTripleWindow.exists_regions`: the small triangles in the windows.
* `FurtherProofs.ContactClass.IsTripleWindow.exists_nhds_ncard`: their one holomorphic triangle.
* `FurtherProofs.ContactClass.IsTripleWindow.exists_open_mem_range`: this comparison.
-/

open scoped Topology ENNReal
open Set Function HeegaardFloer Manifold3 FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open FloerTheory.BorderedUniqueness (IsRegularBothWays)
open FarFloer.Based.Signs (awayFrom exists_nhds_forall_ncard_regions)

noncomputable section

namespace FurtherProofs.ContactClass

variable {N : FarFloer.Based.MultiDiagram 3} {G : Fin N.d → ℝ × ℝ → N.Surface}
  {w : Fin 3 → Fin N.d → ℝ → ℝ} {lo hi : ℝ} {τ : Fin 3 → Fin N.d → ℝ} {m : Fin N.k}

/-- **Small triangles in the windows.**  A set `K k` in the part of the band over the angles of
`(a, b)` is a triangle with its vertices at the crossings. -/
structure HasWindowTriangles (N : FarFloer.Based.MultiDiagram 3) (G : Fin N.d → ℝ × ℝ → N.Surface)
    (lo hi : ℝ) (τ : Fin 3 → Fin N.d → ℝ) (K : Fin N.d → Set N.Surface) : Prop where
  exists_region : ∀ k, ∃ (E : Set N.Surface) (Φ : N.Surface → ℂ) (Ψ : ℂ → N.Surface)
    (χ : OpenPartialHomeomorph N.Surface ℂ),
    HS.IsTranslateRegion (circleSet (N.curve 0)) (N.curve 0 k) (N.curve 1 k) (N.curve 2 k)
      (K k) E Φ Ψ χ ∧
    Ψ (-Complex.I) = N.curve 0 k (Circle.exp (τ 1 k)) ∧
    Ψ (-1) = N.curve 1 k (Circle.exp (τ 0 k)) ∧
    Ψ Complex.I = N.curve 0 k (Circle.exp (τ 2 k))
  subset : ∀ k, ∃ a ∈ Ioo lo (τ 0 k), ∃ b ∈ Ioo (τ 2 k) hi,
    K k ⊆ G k '' (Ioo a b ×ˢ Ioo (-1) 1)

/-- **The small triangles in the windows** are disjoint, lead from crossings to crossings and miss
the basepoints; multi-periodic domains that are not negative off them vanish there. -/
theorem IsTripleWindow.exists_regions (h : IsTripleWindow N.curve G w lo hi τ (N.w m))
    (hw : ∀ j k t y, t ∈ Ioo lo hi → |y| < 1 → G k (t, y) ≠ N.w j)
    {K : Fin N.d → Set N.Surface} (hK : HasWindowTriangles N G lo hi τ K) {x : N.Generator 0 1}
    {θ : N.Generator 1 2} {v : N.Generator 0 2}
    (hx : x.1 = SymmetricProductSpace.mk fun k => N.curve 0 k (Circle.exp (τ 1 k)))
    (hθ : θ.1 = SymmetricProductSpace.mk fun k => N.curve 1 k (Circle.exp (τ 0 k)))
    (hv : v.1 = SymmetricProductSpace.mk fun k => N.curve 0 k (Circle.exp (τ 2 k))) :
    ∃ (E : Fin N.d → Set N.Surface) (Φ : Fin N.d → N.Surface → ℂ) (Ψ : Fin N.d → ℂ → N.Surface)
      (χ : Fin N.d → OpenPartialHomeomorph N.Surface ℂ),
      (∀ k, HS.IsTranslateRegion (circleSet (N.curve 0)) (N.curve 0 k) (N.curve 1 k) (N.curve 2 k)
        (K k) (E k) (Φ k) (Ψ k) (χ k)) ∧
      Pairwise (onFun Disjoint K) ∧
      (∀ k, circleSet (N.curve 1) ∩ K k ⊆ range (N.curve 1 k)) ∧
      (∀ k, circleSet (N.curve 2) ∩ K k ⊆ range (N.curve 2 k)) ∧
      x.1 = SymmetricProductSpace.mk (fun k => Ψ k (-Complex.I)) ∧
      θ.1 = SymmetricProductSpace.mk (fun k => Ψ k (-1)) ∧
      v.1 = SymmetricProductSpace.mk (fun k => Ψ k Complex.I) ∧ (∀ j k, N.w j ∉ K k) ∧
      ∀ φ, N.IsMultiPeriodicDomain φ → (∀ q ∈ awayFrom N K, 0 ≤ φ q) →
        ∀ q ∈ awayFrom N K, φ q = 0 := by
  choose e Φ Ψ χ hR hΨx hΨθ hΨv using hK.exists_region
  choose a ha b hb hsub using hK.subset
  -- a point of a triangle has coordinates in the window of its band
  have hbox : ∀ k, ∀ p ∈ K k, ∃ t y, t ∈ Ioo (a k) (b k) ∧ t ∈ Ioo lo hi ∧ |y| < 1 ∧
      G k (t, y) = p := fun k p hp => by
    obtain ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩ := hsub k hp
    exact ⟨t, y, ht, ⟨(ha k).1.trans ht.1, ht.2.trans (hb k).2⟩, abs_lt.2 hy, rfl⟩
  have hdisj : Pairwise (onFun Disjoint K) := fun k l hkl => disjoint_left.2 fun p hp hp' => by
    obtain ⟨t, y, -, -, hy, e₁⟩ := hbox k p hp
    obtain ⟨t', y', -, -, hy', e₂⟩ := hbox l p hp'
    exact hkl (h.eq_of_apply_eq k l _ _ hy hy' (e₁.trans e₂.symm))
  have hin : ∀ i k, circleSet (N.curve i) ∩ K k ⊆ range (N.curve i k) := by
    rintro i k p ⟨hp, hpK⟩
    obtain ⟨t, y, -, ht, hy, rfl⟩ := hbox k p hpK
    rw [(h.mem_iff i k t ht y hy).1 hp, ← h.apply_eq i k t ht]
    exact mem_range_self _
  refine ⟨e, Φ, Ψ, χ, hR, hdisj, hin 1, hin 2, by rw [hx, funext hΨx], by rw [hθ, funext hΨθ],
    by rw [hv, funext hΨv], fun j k hm => ?_, fun φ hφ hpos q hq => h.apply_eq_zero hφ (fun k =>
      ⟨a k, ha k, b k, hb k, fun t ht y hy hm => hpos _ ⟨fun hmK => ?_, hm⟩⟩) q hq.2⟩
  · obtain ⟨t, y, -, ht, hy, e⟩ := hbox k _ hm
    exact hw j k t y ht hy e
  · obtain ⟨l, hl⟩ := mem_iUnion.1 hmK
    obtain ⟨t', y', ht', -, hy', e⟩ := hbox l _ hl
    obtain rfl := h.eq_of_apply_eq l k (t', y') (t, y) hy' hy e
    have ht1 : t ∈ Icc (a l) (b l) := by
      have := ht'.1.trans ht'.2
      rcases ht with rfl | rfl
      exacts [⟨le_rfl, this.le⟩, ⟨this.le, le_rfl⟩]
    have he := (h.isBand l).eq_of_abs_lt (p := (t', y')) (q := (t, y)) hy' hy e (abs_lt.2
      ⟨by linarith [h.width, ht'.1, ht1.2, (ha l).1, (hb l).2],
        by linarith [h.width, ht'.2, ht1.1, (ha l).1, (hb l).2]⟩)
    have ht2 : t' = t := congrArg Prod.fst he
    rcases ht with rfl | rfl
    exacts [ht'.1.ne' ht2, ht'.2.ne ht2]

/-- **One triangle in the windows** for some family of every generic set, for paths near the complex
structure. -/
theorem IsTripleWindow.exists_nhds_ncard (h : IsTripleWindow N.curve G w lo hi τ (N.w m))
    (hw : ∀ j k t y, t ∈ Ioo lo hi → |y| < 1 → G k (t, y) ≠ N.w j)
    {K : Fin N.d → Set N.Surface} (hK : HasWindowTriangles N G lo hi τ K)
    (Δ : MultiAnalyticData N) {x : N.Generator 0 1} {θ : N.Generator 1 2} {v : N.Generator 0 2}
    (hx : x.1 = SymmetricProductSpace.mk fun k => N.curve 0 k (Circle.exp (τ 1 k)))
    (hθ : θ.1 = SymmetricProductSpace.mk fun k => N.curve 1 k (Circle.exp (τ 0 k)))
    (hv : v.1 = SymmetricProductSpace.mk fun k => N.curve 0 k (Circle.exp (τ 2 k))) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace N.Surface N.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
        (Δ.pairData 1 2 (by decide)).IsPath J₂ → (Δ.pairData 0 2 (by decide)).IsPath J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1)
            (range ∘ N.curve 2) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ F, P F ∧ (rigidTriangles (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 2)
            N.w F x.1 θ.1 v.1).ncard = 1 := by
  obtain ⟨O, hO, hF⟩ := exists_nhds_forall_ncard_regions Δ (i := 0) (j := 1) (l := 2) (by decide)
    (by decide) (by decide) h.isAdmissible θ (R := fun p q => p = x.1 ∧ q = v.1)
    fun x' v' ⟨hx', hv'⟩ => by
      obtain rfl := Subtype.ext hx'
      obtain rfl := Subtype.ext hv'
      obtain ⟨E, Φ, Ψ, χ, hr⟩ := h.exists_regions hw hK hx hθ hv
      exact ⟨Equiv.refl _, K, E, Φ, Ψ, χ, hr⟩
  exact ⟨O, hO, fun J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃ P hP => (hF J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃ P hP).imp
    fun F hF => ⟨hF.1, hF.2 x v ⟨rfl, rfl⟩⟩⟩

/-- **Boundaries in the windows.**  Let the crossings of the second and the third family in the
windows form a cycle for paths near the complex structure.  If the crossings of the first and the
second family there are a boundary, those of the first and the third are one, for all regular paths
near the complex structure. -/
theorem IsTripleWindow.exists_open_mem_range (h : IsTripleWindow N.curve G w lo hi τ (N.w m))
    (hw : ∀ j k t y, t ∈ Ioo lo hi → |y| < 1 → G k (t, y) ≠ N.w j)
    {K : Fin N.d → Set N.Surface} (hK : HasWindowTriangles N G lo hi τ K)
    (Δ : MultiAnalyticData N) (E : AnalyticData (N.pair 0 1 (by decide)))
    (E' : AnalyticData (N.pair 0 2 (by decide))) (hE : Δ.nearDiagonal ⊆ E.nearDiagonal)
    (hE' : Δ.nearDiagonal ⊆ E'.nearDiagonal) {x : N.Generator 0 1} {θ : N.Generator 1 2}
    {v : N.Generator 0 2}
    (hx : x.1 = SymmetricProductSpace.mk fun k => N.curve 0 k (Circle.exp (τ 1 k)))
    (hθ : θ.1 = SymmetricProductSpace.mk fun k => N.curve 1 k (Circle.exp (τ 0 k)))
    (hv : v.1 = SymmetricProductSpace.mk fun k => N.curve 0 k (Circle.exp (τ 2 k)))
    (hcycle : ∀ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace N.Surface N.d)), ∃ J ∈ O,
      (Δ.pairData 1 2 (by decide)).IsPath J ∧ IsRegularBothWays (N.pair 1 2 (by decide)) J ∧
      (N.pair 1 2 (by decide)).hatDifferential J (Finsupp.single θ 1) = 0) :
    ∃ O, IsOpen O ∧ complexStructurePath (SymmetricProductSpace N.Surface N.d) ∈ O ∧
      ∃ O', IsOpen O' ∧ complexStructurePath (SymmetricProductSpace N.Surface N.d) ∈ O' ∧
      ∀ J ∈ O, ∀ J' ∈ O', E.IsPath J → E'.IsPath J' →
        IsRegularBothWays (N.pair 0 1 (by decide)) J →
        IsRegularBothWays (N.pair 0 2 (by decide)) J' →
        Finsupp.single x 1 ∈ LinearMap.range ((N.pair 0 1 (by decide)).hatDifferential J) →
        Finsupp.single v 1 ∈ LinearMap.range ((N.pair 0 2 (by decide)).hatDifferential J') := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hC := N.isCurveFamily_curve
  obtain ⟨E₀, Φ, Ψ, χ, hR, hdisj, hin₁, hin₂, hx', hθ', hv', hwK, hzero⟩ :=
    h.exists_regions hw hK hx hθ hv
  set P := awayFrom N K
  have hPK : ∀ q ∈ P, ∀ k, q ∉ K k := fun q hq k h => hq.1 (mem_iUnion.2 ⟨k, h⟩)
  have hPC : ∀ q ∈ P, q ∉ ⋃ i, circleSet (N.curve i) := fun q hq => hq.2
  have hoff : ∀ q ∈ P, q ∉ circleSet (N.curve 0) ∪ circleSet (N.curve 1) ∪ circleSet (N.curve 2) :=
    fun q hq h => hPC q hq (h.elim (fun h => h.elim (fun h => mem_iUnion.2 ⟨0, h⟩)
      fun h => mem_iUnion.2 ⟨1, h⟩) fun h => mem_iUnion.2 ⟨2, h⟩)
  have hwP : range N.w ⊆ P := by
    rintro _ ⟨j, rfl⟩
    exact ⟨fun h => by obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact hwK j k hk,
      fun h => by obtain ⟨i, hi⟩ := mem_iUnion.1 h; exact N.w_notMem j i hi⟩
  have hclosed : IsClosed (⋃ k, K k) := isClosed_iUnion_of_finite fun k =>
    ((hR k).region.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (hR k).region.inv_continuousOn).isClosed
  have hdense : (⋃ k, K k)ᶜ ⊆ closure P :=
    N.dense_compl_curves.open_subset_closure_inter hclosed.isOpen_compl
  obtain ⟨u, hu, -, -, hψ₀, -⟩ := HS.exists_translateTriangle (hC 0) (hC 1) (hC 2)
    (Equiv.refl _) hR hdisj
    (fun k q hq hm => hm.imp (fun hm => hin₁ k ⟨hm, hq⟩) fun hm => hin₂ k ⟨hm, hq⟩) hx' hθ' hv'
    hdense hoff hPK
  refine ContactClass.exists_open_mem_range Δ h.isAdmissible E E' hE hE' hcycle
    (fun J F hJ hJlim hF hFlim => ?_) fun v' f hf hfw hf0 => Subtype.ext ?_
  · filter_upwards [FarFloer.Based.Signs.eventually_ncard_regionTriangle Δ (by decide) (by decide)
      (by decide) (p := 4) (by norm_num) (by norm_num) h.isAdmissible (Equiv.refl _) hR hdisj hin₁
      hin₂ hx' hθ' hv' hwP hdense hoff hPK hJ hJlim hF hFlim] with n hn
    rwa [FarFloer.Based.Signs.rigidTriangles_eq_of_rigid Δ (by decide) (by decide) (by decide) hwP
      hPC hψ₀ hzero (hF n)]
  · rw [hx] at hf
    rw [hv]
    exact h.eq_of_isTriangleDomain hC hf hf0 (hfw _ (mem_range_self m)) v'.2.2

end FurtherProofs.ContactClass

end
