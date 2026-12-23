import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleLocalRegion
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleReference

/-!
# Small triangles from local ones

Local triangles, one for each upper circle, lie in different pieces of the frame and in the thin
bands and cross, which hold no far point.  They leave free two opposite fibres in every tunnel
and a square on the torus.  So a domain without negative values outside them vanishes, and they
make up the one small triangle at their vertices.

## Main definitions

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.TriangleFrame.thinSet`: the thin bands and cross
  of given widths.

## Main results

*
  `FurtherProofs.DInvariant.FloerAnalysis.Surgery.TriangleFrame.IsSmall.isSmallTriangle_of_localTriangles`:
  the triangle. -/

open Set Filter Topology Function Complex HeegaardFloer HeegaardFloer.CurveFamily Manifold

open Manifold3 FloerAnalysis.Isotopy

open scoped Manifold Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery.TriangleFrame

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery _root_.FloerAnalysis.Surgery.TriangleFrame

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- The bands of heights up to `a` and the cross of width `b`. -/
def thinSet (a b : ℝ) : Set S :=
  (⋃ i, F.band i '' {p | |p.2| ≤ a}) ∪ F.torus '' cross b

/-- Wider sets are larger. -/
theorem thinSet_mono {a b a' b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') :
    F.thinSet a b ⊆ F.thinSet a' b' :=
  union_subset_union (iUnion_mono fun i => image_mono fun p hp => le_trans hp ha)
    (image_mono fun p hp => mem_cross.2 ((mem_cross.1 hp).imp
      (fun ⟨m, hm⟩ => ⟨m, hm.trans_le hb⟩) fun ⟨m, hm⟩ => ⟨m, hm.trans_le hb⟩))

variable {F} {ε : ℝ} {j : Fin (t + 1)} {A : Set S}

/-- The place of a local triangle is thin. -/
theorem IsTriangleSupport.subset_thinSet (h : F.IsTriangleSupport ε j A) :
    A ⊆ F.thinSet (3 * ε) (2 * ε) := by
  induction j using Fin.lastCases with
  | last => exact (h.2 rfl).trans ((image_mono fun x hx => hx.1).trans subset_union_right)
  | cast i =>
    obtain ⟨L, R, -, hA⟩ := h.1 i rfl
    exact hA.trans ((image_mono fun p hp => abs_le.2 ⟨hp.2.1, hp.2.2⟩).trans
      ((subset_iUnion (fun i => F.band i '' {p | |p.2| ≤ 3 * ε}) i).trans subset_union_left))

/-- The place of a local triangle is in the piece of its index. -/
theorem IsTriangleSupport.subset_piece (h : F.IsTriangleSupport ε j A) (hε : 3 * ε < 1)
    (hr : 2 * ε ≤ F.radius) : A ⊆ F.piece j := by
  induction j using Fin.lastCases with
  | last =>
    simp only [piece, Fin.snoc_last]
    exact (h.2 rfl).trans (image_mono fun x hx => mem_cross.2 ((mem_cross.1 hx.1).imp
      (fun ⟨m, hm⟩ => ⟨m, hm.trans_le hr⟩) fun ⟨m, hm⟩ => ⟨m, hm.trans_le hr⟩))
  | cast i =>
    simp only [piece, Fin.snoc_castSucc]
    obtain ⟨L, R, -, hA⟩ := h.1 i rfl
    refine hA.trans (image_mono fun p hp => show |p.2| < 1 from abs_lt.2 ⟨?_, ?_⟩)
    · linarith [hp.2.1, hp.2.2]
    · linarith [hp.2.2]

variable [RiemannSurface S] [Nonempty S] [CompactSpace S] {Q K : Set S}
  {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {hε : 0 < ε}
  {hε' : ε ≤ 1} (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)

omit [Nonempty S] [CompactSpace S] in
/-- Each upper circle lies in the piece of its index. -/
theorem range_families_subset_piece (hε2 : ε < 1 / 2) (hr : ε ≤ F.radius) {a : Fin 4} (ha : a ≠ 0)
    (c : Fin (t + 1)) : range (F.families hε hε' a c) ⊆ F.piece c := by
  obtain ⟨h1, -, h3, h4⟩ := F.range_subset_piece hε hε2 hr c
  fin_cases a
  exacts [absurd rfl ha, h1, h3, h4]

/-- **A small triangle from local ones.**  The local triangles at the indices `τ k` have the
vertices of three generators; admissibility, the counts, the escapes from the thin set and short
paths across the lower circles are given. -/
theorem IsSmall.isSmallTriangle_of_localTriangles (h : F.IsSmall Q K circ lo hi ch q hε hε')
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
    {j l : Fin 4} (hj : j ≠ 0) (hl : l ≠ 0) (hjl : j ≠ l)
    (hesc : ∀ a, a = j ∨ a = l → ∀ p ∉ circleSet F.lower ∪ circleSet (F.families hε hε' a),
      ¬ connectedComponentIn (circleSet F.lower ∪ circleSet (F.families hε hε' a))ᶜ p ⊆
        F.thinSet (3 * ε) (2 * ε))
    (Δ : MultiAnalyticData (F.quadruple h hS hc)) (hadm : (F.quadruple h hS hc).IsAdmissible)
    (hcount : HasTranslateCounts (F.quadruple h hS hc) Δ 0 j l) {z : Finset S} (hz : ↑z ⊆ Q)
    {x : (F.quadruple h hS hc).Generator 0 j} {y : (F.quadruple h hS hc).Generator j l}
    {v : (F.quadruple h hS hc).Generator 0 l} {τ : Equiv.Perm (Fin (t + 1))}
    {P T V : Fin (t + 1) → S} (hx : x.1 = SymmetricProductSpace.mk P)
    (hy : y.1 = SymmetricProductSpace.mk T) (hv : v.1 = SymmetricProductSpace.mk V)
    (hloc : ∀ k, F.HasLocalTriangle (F.families hε hε' j) (F.families hε hε' l) ε k (τ k) (P k)
      (T (τ k)) (V k)) :
    IsSmallTriangle Δ 0 j l x.1 y.1 v.1 z := by
  choose W E Φ Ψ φ hreg hP hT hV hW using hloc
  have hε3 : 3 * ε < 1 := by linarith
  have hpiece : ∀ k, W k ⊆ F.piece (τ k) := fun k => (hW k).subset_piece hε3 hεr
  have hthin : (⋃ k, W k) ⊆ F.thinSet (3 * ε) (2 * ε) :=
    iUnion_subset fun k => (hW k).subset_thinSet
  have hWc : IsClosed (⋃ k, W k) := isClosed_iUnion_of_finite fun k =>
    ((hreg k).region.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (hreg k).region.inv_continuousOn).isClosed
  have hfar : ∀ p ∈ Q, p ∉ ⋃ k, W k := fun p hp hW =>
    disjoint_left.1 hK (hthin hW) (h.isFarData.subset hp)
  refine isSmallTriangle_of_regions Δ hj.symm hjl hl.symm hadm hcount (τ := τ) (x := x) (y := y)
    (v := v) (E := E) (Φ := Φ) (Ψ := Ψ) (φ := φ) hreg (fun k k' hne => disjoint_left.2
      fun p hp hp' => hne (τ.injective (F.eq_of_mem_piece (hpiece k hp) (hpiece k' hp'))))
    (fun k p hp hp' => ?_) ?_ ?_ ?_ (fun m k hm => ?_) (fun p hp => ⟨fun hm => ?_, fun k hk => ?_⟩)
    (fun a ha p hp hsub => hesc a ha p hp (hsub.trans hthin)) (fun ψ hψ hpos => ?_)
  · have hin : ∀ {a : Fin 4}, a ≠ 0 → p ∈ circleSet (F.families hε hε' a) →
        p ∈ range (F.families hε hε' a (τ k)) := fun {a} ha hm => by
      obtain ⟨c, hc'⟩ := mem_iUnion.1 hm
      obtain rfl := F.eq_of_mem_piece (hpiece k hp)
        (range_families_subset_piece h.lt_half h.le_radius ha c hc')
      exact hc'
    exact hp'.imp (hin hj) (hin hl)
  · rw [hx]
    exact congrArg _ (funext fun k => (hP k).symm)
  · rw [hy]
    exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨τ, funext fun k => hT k⟩
  · rw [hv]
    exact congrArg _ (funext fun k => (hV k).symm)
  · exact hfar _ h.base_mem (mem_iUnion.2 ⟨k, hm⟩)
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hm
    exact h.notMem_families (hz hp) a ha
  · exact hfar _ (hz hp) (mem_iUnion.2 ⟨k, hk⟩)
  -- a domain without negative values outside vanishes
  refine h.eq_zero_of_nonneg_off hS hc hε8 hcoarse hG hpaths hC hWc
    (disjoint_right.2 fun p hp => hfar p hp) (fun i => ?_) (fun p hp₁ hp₂ hp => ?_) hψ hpos
  · set k := τ.symm i.castSucc
    obtain ⟨L, R, hLR, hsub⟩ := (hW k).1 i (by simp [k])
    obtain ⟨θ, hθ, hgood⟩ := ((countable_range fun m : ℤ => (m : ℝ) * (π / 6)).dense_compl ℝ).exists_mem_open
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
        have a2 : (-1 : ℝ) * (2 * π) < m * (2 * π) := by linarith [hu.1.1, hgood.2, Real.pi_pos]
        have b1 : m < 0 := by exact_mod_cast lt_of_mul_lt_mul_right a1 Real.two_pi_pos.le
        have b2 : -1 < m := by exact_mod_cast lt_of_mul_lt_mul_right a2 Real.two_pi_pos.le
        omega
      exact ⟨hout θ le_rfl (by linarith [Real.pi_pos]), hout _ (by linarith [Real.pi_pos]) le_rfl⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    have hsq : ∀ u : ℝ, |u| < 1 / 10 → Surgery.squeeze (1 /
        8) ε u = ε * u ∧ |ε * u| < ε / 10 := fun u hu => by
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

end FurtherProofs.DInvariant.FloerAnalysis.Surgery.TriangleFrame

end
