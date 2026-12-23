import Canon.Lemmas.FloerTheory.InfinityPrime.Proofs.CopyTriangles
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleGeneratorTriangles

/-!
# The regions at the copies

In a small quadruple of a frame a generator of the first or of the last pair is joined with each
middle generator in its windows, through a top, by local triangles at the crossings.  These are
disjoint regions of small translates in the thin set, and they leave no periodic domain that is
non-negative outside them, so with the corners they form copy regions.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.hasCopyRegions_of_localTriangles`: the regions
  of local triangles.
* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.exists_copyRegions`: the regions of both maps
  at small widths.
-/

open Set Filter Topology Function Complex HeegaardFloer HeegaardFloer.CurveFamily Manifold

open Manifold3 FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.Surgery
  FloerAnalysis.Surgery.TriangleFrame FurtherProofs.DInvariant.FloerAnalysis.Surgery.TriangleFrame

open scoped Manifold Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InfinityPrime

open _root_.FloerTheory.InfinityPrime

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)

/-- **Local triangles form copy regions.**  The local triangles at the indices `τ k` have the
vertices of three generators of the quadruple. -/
theorem hasCopyRegions_of_localTriangles (h : F.IsSmall Q K circ lo hi ch q hε hε')
    (hε8 : ε < 1 / 8) (hεr : 2 * ε ≤ F.radius)
    (hcoarse : ∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base}
      φ → (∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), 0 ≤ φ v) →
      ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), φ v = 0)
    {G : CutFamily S (Fin (t + 1))} (hG : ∀ k, G.curve k = range (F.lower k)) {C : Set S}
    (hpaths : ∀ k, ∃ (x y : S) (γ : Path x y), range γ ⊆ C ∧
      crossing (G.isCut k) γ = 1 ∧ (∀ j, j ≠ k → crossing (G.isCut j) γ = 0) ∧
      ∀ e, e = x ∨ e = y → e ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem) ∧
        ∀ D, Disjoint D C → ∃ u ∈ Q, u ∈ connectedComponentIn
          ((univ \ (circleSet F.lower ∪ circleSet F.coarseSystem)) \ D) e)
    (hC : Disjoint (F.upperSet hε hε') C) (hK : Disjoint (F.thinSet (3 * ε) (2 * ε)) K)
    {j l : Fin 4} (hj : j ≠ 0) (hl : l ≠ 0)
    {x : (F.quadruple h hS hc).Generator 0 j} {y : (F.quadruple h hS hc).Generator j l}
    {v : (F.quadruple h hS hc).Generator 0 l} {τ : Equiv.Perm (Fin (t + 1))}
    {P T V : Fin (t + 1) → S} (hx : x.1 = SymmetricProductSpace.mk P)
    (hy : y.1 = SymmetricProductSpace.mk T) (hv : v.1 = SymmetricProductSpace.mk V)
    (hloc : ∀ k, F.HasLocalTriangle (F.families hε hε' j) (F.families hε hε' l) ε k (τ k) (P k)
      (T (τ k)) (V k)) :
    HasCopyRegions x y v := by
  choose W E Φ Ψ χ hreg hP hT hV hW using hloc
  have hpiece : ∀ k, W k ⊆ F.piece (τ k) := fun k => (hW k).subset_piece (by linarith) hεr
  have hWc : IsClosed (⋃ k, W k) := isClosed_iUnion_of_finite fun k =>
    ((hreg k).region.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (hreg k).region.inv_continuousOn).isClosed
  have hfar : ∀ p ∈ Q, p ∉ ⋃ k, W k := fun p hp hmem => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hmem
    exact disjoint_left.1 hK ((hW k).subset_thinSet hk) (h.isFarData.subset hp)
  have hin : ∀ {a : Fin 4}, a ≠ 0 → ∀ k, circleSet (F.families hε hε' a) ∩ W k ⊆
      range (F.families hε hε' a (τ k)) := fun {a} ha k p hp => by
    obtain ⟨c, hc'⟩ := mem_iUnion.1 hp.1
    obtain rfl := F.eq_of_mem_piece (hpiece k hp.2)
      (range_families_subset_piece h.lt_half h.le_radius ha c hc')
    exact hc'
  refine ⟨τ, W, E, Φ, Ψ, χ, hreg, fun k k' hne => disjoint_left.2
      fun p hp hp' => hne (τ.injective (F.eq_of_mem_piece (hpiece k hp) (hpiece k' hp'))),
    hin hj, hin hl, ?_, ?_, ?_, fun m k hm => hfar _ h.base_mem (mem_iUnion.2 ⟨k, hm⟩),
    fun ψ hψ hpos => ?_⟩
  · rw [hx]
    exact congrArg _ (funext fun k => (hP k).symm)
  · rw [hy]
    exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨τ, funext fun k => hT k⟩
  · rw [hv]
    exact congrArg _ (funext fun k => (hV k).symm)
  refine h.eq_zero_of_nonneg_off hS hc hε8 hcoarse hG hpaths hC hWc
    (disjoint_right.2 fun p hp => hfar p hp) (fun i => ?_) (fun p hp₁ hp₂ hp => ?_) hψ hpos
  · -- two opposite fibres of a tunnel miss the region of its index
    set k := τ.symm i.castSucc
    obtain ⟨L, R, hLR, hsub⟩ := (hW k).1 i (by simp [k])
    obtain ⟨θ, hθ, hgood⟩ :=
      ((countable_range fun m : ℤ => (m : ℝ) * (π / 6)).dense_compl ℝ).exists_mem_open
        isOpen_Ioo (nonempty_Ioo.2 hLR)
    have hne : ∀ m : ℤ, θ ≠ (m : ℝ) * (π / 6) := fun m e => hθ ⟨m, e.symm⟩
    refine ⟨θ, fun h0 => ?_, fun h0 => ?_, fun h0 => ?_, fun y hy => ?_⟩
    · obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h0
      exact hne (6 * m) (by rw [← hm]; push_cast; ring)
    · obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.1 h0
      exact hne (6 * m + 3) (by rw [hm]; push_cast; ring)
    · obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h0
      exact hne (6 * m + 2) (by push_cast; linarith)
    · have hout : ∀ c, θ ≤ c → c ≤ θ + π → F.band i (c, y) ∉ ⋃ k, W k := fun c h1 h2 hm => by
        obtain ⟨k', hk'⟩ := mem_iUnion.1 hm
        have hτ : τ k' = i.castSucc := F.eq_of_mem_piece (hpiece k' hk') (by
          simp only [piece, Fin.snoc_castSucc]
          exact mem_image_of_mem _ (show |((c, y) : ℝ × ℝ).2| < 1 from hy))
        obtain rfl : k' = k := by simp [k, ← hτ]
        obtain ⟨u, hu, he⟩ := hsub hk'
        obtain ⟨-, m, hm'⟩ := (F.isBand i).injective u (c, y)
          (abs_lt.2 ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩) hy he
        simp only at hm'
        have a1 : (m : ℝ) * (2 * π) < 0 * (2 * π) := by linarith [hu.1.2, hgood.1]
        have a2 : (-1 : ℝ) * (2 * π) < m * (2 * π) := by
          linarith [hu.1.1, hgood.2, Real.pi_pos]
        have b1 : m < 0 := by exact_mod_cast lt_of_mul_lt_mul_right a1 Real.two_pi_pos.le
        have b2 : -1 < m := by exact_mod_cast lt_of_mul_lt_mul_right a2 Real.two_pi_pos.le
        omega
      exact ⟨hout θ le_rfl (by linarith [Real.pi_pos]), hout _ (by linarith [Real.pi_pos]) le_rfl⟩
  · -- a square on the torus misses the region of the last index
    obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    have hsq : ∀ u : ℝ, |u| < 1 / 10 → squeeze (1 / 8) ε u = ε * u ∧ |ε * u| < ε / 10 :=
      fun u hu => by
        have := squeeze_eighth_of_abs_lt (ε := ε) (s := u) (m := 0)
          (by push_cast; rw [sub_zero]; linarith)
        refine ⟨by simpa using this, ?_⟩
        rw [abs_mul, abs_of_pos hε]
        nlinarith
    obtain ⟨e₁, l₁⟩ := hsq _ hp₁
    obtain ⟨e₂, l₂⟩ := hsq _ hp₂
    have hcross : squeezePair ε p ∈ cross F.radius := mem_cross.2 (Or.inl ⟨0, by
      simp only [squeezePair, e₁, Int.cast_zero, sub_zero]
      linarith⟩)
    have hτ : τ k = Fin.last t := F.eq_of_mem_piece (hpiece k hk) (by
      simp only [piece, Fin.snoc_last]
      exact mem_image_of_mem F.torus hcross)
    obtain ⟨u, ⟨hu, hsquare⟩, he⟩ := (hW k).2 hτ hk
    obtain ⟨⟨m, hm⟩, n, hn⟩ := F.torus_injective u (mem_cross.2 ((mem_cross.1 hu).imp
      (fun ⟨m, hm⟩ => ⟨m, hm.trans_le hεr⟩) fun ⟨m, hm⟩ => ⟨m, hm.trans_le hεr⟩)) _ hcross he
    simp only [squeezePair, e₁, e₂] at hm hn
    rcases hsquare m n with h' | h'
    · rw [show u.1 - m = ε * p.1 by linarith] at h'
      linarith
    · rw [show u.2 - n = ε * p.2 by linarith] at h'
      linarith

omit [CompactSpace S] [Nonempty S] in
/-- The local triangles beside one point, with the points of the tops in the places of the
indices. -/
private theorem exists_localTriangles [PreconnectedSpace S] (F : TriangleFrame S t) (p : S)
    (k j : Fin (t + 1)) :
    ∃ N ∈ 𝓝 p, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ (hε : 0 < ε) (hε' : ε ≤ 1),
      (p ∈ range (F.lower k) → p ∈ range (F.meridianSystem j) →
        ∀ v ∈ N, v ∈ range (F.lower k) → v ∈ range (F.middleSystem hε hε' j) →
          F.HasLocalTriangle F.meridianSystem (F.middleSystem hε hε') ε k j p
            (Fin.snoc (α := fun _ => S) (fun i => F.band i (0, 0))
              (F.torus (0, 3 / 10 * ε)) j) v) ∧
      (p ∈ range (F.lower k) → p ∈ range (F.coreLongitude j) →
        ∀ u ∈ N, ∀ v ∈ N, u ∈ range (F.lower k) → u ∈ range (F.middleSystem hε hε' j) →
          v ∈ range (F.lower k) → v ∈ range (F.longitudeSystem ε j) →
            F.HasLocalTriangle (F.middleSystem hε hε') (F.longitudeSystem ε) ε k j u
              (Fin.snoc (α := fun _ => S) (fun i => F.band i (π / 2, ε))
                (F.torus (3 / 10 * ε, 0)) j) v) := by
  have hev : ∀ {ε₀ : ℝ}, 0 < ε₀ → ∀ᶠ ε in 𝓝 (0 : ℝ), ε < ε₀ := fun h => gt_mem_nhds h
  by_cases hpk : p ∈ range (F.lower k)
  swap
  · exact ⟨univ, univ_mem, Eventually.of_forall fun ε _ _ =>
      ⟨fun h => absurd h hpk, fun h => absurd h hpk⟩⟩
  induction j using Fin.lastCases with
  | cast i =>
    by_cases hpi : p ∈ range (F.meridianSystem i.castSucc)
    · obtain ⟨N, hN, ε₀, hε₀, hT⟩ := F.exists_bandTriangles i hpk hpi
      refine ⟨N, hN, (hev hε₀).mono fun ε hlt hε hε' =>
        ⟨fun _ _ => by simpa using (hT ε hε hε' hlt).1,
          fun _ _ => by simpa using (hT ε hε hε' hlt).2⟩⟩
    · exact ⟨univ, univ_mem, Eventually.of_forall fun ε _ _ => ⟨fun _ h => absurd h hpi,
        fun _ h => absurd (by simpa [coreLongitude, meridianSystem] using h) hpi⟩⟩
  | last =>
    obtain ⟨N, hN, h1⟩ : ∃ N ∈ 𝓝 p, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ (hε : 0 < ε) (hε' : ε ≤ 1),
        p ∈ range (F.meridianSystem (Fin.last t)) → ∀ v ∈ N, v ∈ range (F.lower k) →
          v ∈ range (F.middleSystem hε hε' (Fin.last t)) → F.HasLocalTriangle F.meridianSystem
            (F.middleSystem hε hε') ε k (Fin.last t) p (F.torus (0, 3 / 10 * ε)) v := by
      by_cases hp : p ∈ range (F.meridianSystem (Fin.last t))
      · obtain ⟨N, hN, ε₁, hε₁, h1⟩ := F.exists_meridianTriangle hpk hp
        exact ⟨N, hN, (hev hε₁).mono fun ε hlt hε hε' _ => h1 ε hε hε' hlt⟩
      · exact ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ h => absurd h hp⟩
    obtain ⟨N', hN', h2⟩ : ∃ N ∈ 𝓝 p, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ (hε : 0 < ε) (hε' : ε ≤ 1),
        p ∈ range (F.coreLongitude (Fin.last t)) → ∀ u ∈ N, ∀ v ∈ N, u ∈ range (F.lower k) →
          u ∈ range (F.middleSystem hε hε' (Fin.last t)) → v ∈ range (F.lower k) →
          v ∈ range (F.longitudeSystem ε (Fin.last t)) →
            F.HasLocalTriangle (F.middleSystem hε hε') (F.longitudeSystem ε) ε k (Fin.last t) u
              (F.torus (3 / 10 * ε, 0)) v := by
      by_cases hp : p ∈ range (F.coreLongitude (Fin.last t))
      · obtain ⟨N, hN, ε₂, hε₂, h2⟩ := F.exists_longitudeTriangle hpk hp
        exact ⟨N, hN, (hev hε₂).mono fun ε hlt hε hε' _ => h2 ε hε hε' hlt⟩
      · exact ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ h => absurd h hp⟩
    exact ⟨N ∩ N', inter_mem hN hN', (h1.and h2).mono fun ε h hε hε' =>
      ⟨fun _ hp v hv => by simpa using h.1 hε hε' hp v hv.1,
        fun _ hp u hu v hv => by simpa using h.2 hε hε' hp u hu.2 v hv.2⟩⟩

variable (F)

/-- **The regions of both maps**: at small widths every generator of the first and of the last
pair has copy regions with each middle generator in its windows and the top. -/
theorem exists_copyRegions (hfar : HS.IsFarData F.lower F.coarseSystem Q K circ lo hi ch q)
    (hcoarse : ∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base}
      φ → (∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), 0 ≤ φ v) →
      ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), φ v = 0) :
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
      ∀ (h : F.IsSmall Q K circ lo hi ch q hε hε')
        (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ),
        (∀ (x : (F.quadruple h hS hc).Generator 0 1) (v : (F.quadruple h hS hc).Generator 0 2)
            (s u : Fin (t + 1) → ℝ),
          SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (s k))) = x.1 →
          SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (u k))) = v.1 →
          SameWindows (circleSet F.lower ∩ circleSet F.coarseSystem) circ lo hi s u →
            HasCopyRegions x (h.topFirst hS hc) v) ∧
        ∀ (y : (F.quadruple h hS hc).Generator 0 3) (v : (F.quadruple h hS hc).Generator 0 2)
            (s u : Fin (t + 1) → ℝ),
          SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (s k))) = y.1 →
          SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (u k))) = v.1 →
          SameWindows (circleSet F.lower ∩ circleSet F.coarseSystem) circ lo hi s u →
            HasCopyRegions v (h.topSecond hS hc) y := by
  classical
  have : ConnectedSpace S := hS.connectedSpace
  set Z := circleSet F.lower ∩ circleSet F.coarseSystem with hZ
  choose N hN hT using exists_localTriangles F
  have hM : ∀ p ∈ Z, (⋂ w : Fin (t + 1) × Fin (t + 1), N p w.1 w.2) ∈ 𝓝 p := fun p _ =>
    iInter_mem.2 fun w => hN p w.1 w.2
  obtain ⟨εw, hεw, hwin⟩ := exists_window_mem_nhds hfar hM
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles F.lower_isSmoothEmbedding F.lower_disjoint
  obtain ⟨C, hCc, hCd, hpaths⟩ := F.exists_shortPaths hfar hG
  obtain ⟨δ, hδ, -, -, hCδ⟩ := F.exists_disjoint_thin (hCc.union hfar.isCompact)
    (hCd.union_left hfar.disjoint)
  rw [disjoint_union_left] at hCδ
  obtain ⟨ρ, hρ, hloc⟩ := Metric.eventually_nhds_iff.1
    ((F.finite_lower_coarse.eventually_all).2 fun p (_ : p ∈ Z) =>
      eventually_all.2 fun w : Fin (t + 1) × Fin (t + 1) => hT p w.1 w.2)
  refine ⟨min εw (min (δ / 3) (min (1 / 8) (min (F.radius / 2) ρ))),
    lt_min hεw (lt_min (by linarith) (lt_min (by norm_num) (lt_min (half_pos F.radius_pos) hρ))),
    fun ε hε hε' hlt h hc => ?_⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨hlw, hlδ, hl8, hlr, hlρ⟩ := hlt
  have hT' := fun p hp w => hloc (show dist ε 0 < ρ by simpa [abs_of_pos hε]) p hp w hε hε'
  have hthin : ∀ {a b : ℝ}, a ≤ 3 * ε → b ≤ 3 * ε → F.thinSet a b ⊆
      (⋃ i, F.band i '' {p | |p.2| ≤ δ}) ∪ F.torus '' cross δ :=
    fun ha hb => F.thinSet_mono (by linarith) (by linarith)
  have hC : Disjoint (F.upperSet hε hε') C := by
    refine Disjoint.union_left (Disjoint.union_left (hCd.symm.mono_left ?_)
      (hCδ.1.symm.mono_left ((F.middleSystem_subset hε hε').trans
        (hthin (by linarith) (by linarith)))))
      (hCδ.1.symm.mono_left ((F.longitudeSystem_subset hε).trans
        (hthin (by linarith) (by linarith))))
    rw [circleSet_coarseSystem]
    exact subset_union_left
  have hK : Disjoint (F.thinSet (3 * ε) (2 * ε)) K :=
    hCδ.2.symm.mono_left (hthin le_rfl (by linarith))
  have hperm : ∀ {B : Fin (t + 1) → Circle → S} {P : Fin (t + 1) → S},
      SymmetricProductSpace.mk P ∈ HeegaardFloer.torus (range ∘ B) →
      ∃ τ : Equiv.Perm (Fin (t + 1)), ∀ k, P k ∈ range (B (τ k)) := fun {B P} hP => by
    obtain ⟨P', hP', he⟩ := hP
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff P' P).1 he
    exact ⟨σ, fun k => by rw [hσ]; exact hP' (σ k)⟩
  -- an angle in the same windows has a turn in the window
  have hturn : ∀ {p : S} {s u : Fin (t + 1) → ℝ} {θ : ℝ}, SameWindows Z circ lo hi s u →
      p ∈ Z → θ ∈ Ioo (lo p) (hi p) → Circle.exp θ = Circle.exp (s (circ p)) →
      ∃ φ ∈ Icc (lo p) (hi p), Circle.exp φ = Circle.exp (u (circ p)) :=
    fun {p s u θ} hw hp hθ he => by
      have h1 : HS.windowCount (lo p) (hi p) (u (circ p)) = 1 := by
        rw [← hw p hp, ← HS.windowCount_eq_of_exp_eq he]
        exact HS.windowCount_eq_one (hfar.window p hp).1 (Ioo_subset_Ico_self hθ)
      obtain ⟨m, hm⟩ := exists_turn_of_windowCount_ne_zero (hθ.1.trans hθ.2).le
        (h1.trans_ne one_ne_zero)
      exact ⟨_, Ico_subset_Icc_self hm, Circle.exp_eq_exp.2 ⟨m, rfl⟩⟩
  refine ⟨fun x v s u hs hu hw => ?_, fun y v s u hs hu hw => ?_⟩
  · obtain ⟨τ, hτ⟩ := hperm (B := F.meridianSystem) (hs ▸ x.2.2)
    refine hasCopyRegions_of_localTriangles hS hc h hl8 (by linarith) hcoarse hG hpaths hC hK
      (by decide) (by decide) (τ := τ)
      (T := Fin.snoc (α := fun _ => S) (fun i => F.band i (0, 0)) (F.torus (0, 3 / 10 * ε)))
      hs.symm rfl hu.symm fun k => ?_
    set p := F.lower k (Circle.exp (s k)) with hpdef
    have hp : p ∈ Z := ⟨mem_iUnion.2 ⟨k, mem_range_self _⟩,
      by rw [circleSet_coarseSystem]; exact Or.inl (mem_iUnion.2 ⟨_, hτ k⟩)⟩
    obtain ⟨-, θ, hθ, hθp⟩ := hfar.window p hp
    have hck : circ p = k := F.eq_of_lower_eq hθp
    rw [hck] at hθp
    obtain ⟨φ, hφ, hφu⟩ := hturn hw hp hθ (by rw [hck]; exact F.exp_eq_of_lower_eq hθp)
    have hmid : F.lower k (Circle.exp (u k)) ∈ circleSet (F.middleSystem hε hε') :=
      HS.mem_iUnion_of_mk_mem (hu ▸ v.2.2) k
    have hN' := hwin ε hε hε' hlw p hp φ hφ (by rw [hφu, hck]; exact Or.inl hmid)
    have hidx := (h.same_index p hp φ hφ (τ k) (Or.inl (hτ k))).1 (by rw [hφu, hck]; exact hmid)
    rw [hφu, hck] at hN' hidx
    exact (hT' p hp (k, τ k)).1 (mem_range_self _) (hτ k) _
      (mem_iInter.1 hN' (k, τ k)) (mem_range_self _) hidx
  · obtain ⟨τ, hτ⟩ := hperm (B := F.longitudeSystem ε) (hs ▸ y.2.2)
    refine hasCopyRegions_of_localTriangles hS hc h hl8 (by linarith) hcoarse hG hpaths hC hK
      (by decide) (by decide) (τ := τ)
      (T := Fin.snoc (α := fun _ => S) (fun i => F.band i (π / 2, ε)) (F.torus (3 / 10 * ε, 0)))
      hu.symm rfl hs.symm fun k => ?_
    have hlon : F.lower k (Circle.exp (s k)) ∈ circleSet (F.longitudeSystem ε) :=
      mem_iUnion.2 ⟨_, hτ k⟩
    obtain ⟨p, hp, rfl, θ, hθ, hθs⟩ := h.isThin.outside k (s k) (Or.inr hlon)
    rw [← hθs] at hlon
    have hcore : p ∈ circleSet F.coreLongitude := by
      by_contra hn
      exact h.isThin.longitude_never p hp hn θ (Ioo_subset_Icc_self hθ) hlon
    obtain ⟨j, hj⟩ := mem_iUnion.1 hcore
    have hidx := (h.same_index p hp θ (Ioo_subset_Icc_self hθ) j (Or.inr hj)).2 hlon
    rw [hθs] at hidx
    have hjτ : j = τ (circ p) := by
      by_contra hne
      exact disjoint_left.1 (F.disjoint_longitudeSystem hε h.lt_half hne) hidx (hτ _)
    have hN' := hwin ε hε hε' hlw p hp θ (Ioo_subset_Icc_self hθ) (Or.inr hlon)
    rw [hθs] at hN'
    obtain ⟨φ, hφ, hφu⟩ := hturn hw hp hθ hθs
    have hmid : F.lower (circ p) (Circle.exp (u (circ p))) ∈
        circleSet (F.middleSystem hε hε') := HS.mem_iUnion_of_mk_mem (hu ▸ v.2.2) (circ p)
    have hMu := hwin ε hε hε' hlw p hp φ hφ (by rw [hφu]; exact Or.inl hmid)
    have hidu := (h.same_index p hp φ hφ j (Or.inr hj)).1 (by rw [hφu]; exact hmid)
    rw [hφu] at hMu hidu
    obtain ⟨-, θ₀, -, hθ₀⟩ := hfar.window p hp
    rw [← hjτ]
    exact (hT' p hp (circ p, j)).2 ⟨_, hθ₀⟩ hj _
      (mem_iInter.1 hMu (circ p, j)) _ (mem_iInter.1 hN' (circ p, j)) (mem_range_self _) hidu
      (mem_range_self _) hidx

end FurtherProofs.DInvariant.FloerTheory.InfinityPrime

end
