import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.OneHandleSum
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.PieceFunction
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.Proofs.Intersection
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.GradingAgreement.Proofs.SystemChain

/-!
# The domain between the new circles of a one-handle sum

A map to the circle of degree zero on a system of attaching circles has degree zero along every
loop that misses the system, because the system and a dual system span.  So at the piece of a sum
with `S¹ × S²` each new circle separates the piece with its two ends, and between bands about the
new circles there is the function of `IsCarrier.exists_pieceFunction`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.degree_eq_zero_off_system`: loops that miss
  a system.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsHandlePiece.exists_pieceFunction`: the
  function of a piece. -/

open scoped Manifold ContDiff Topology

open Set Function Filter HeegaardFloer FloerAnalysis

open FloerAnalysis.Isotopy (IsBand bandDeriv)

open FloerTheory.GradingAgreement FurtherProofs.DInvariant.FloerTheory.GradingAgreement

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- **Loops off a system.**  A map to the circle of degree zero on a system of as many attaching
circles as the genus has degree zero along every loop that misses the system. -/
theorem degree_eq_zero_off_system {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] {g d : ℕ} (hd : d = g) (hS : Surface.IsOfType S g 0 0)
    {a : Fin d → Circle → S} {z : S} (ha : IsAttachingFamily a z) {u : C(S, Circle)}
    (hu : ∀ i, Circle.degree (u.comp ⟨a i, (ha.1 i).isEmbedding.continuous⟩) = 0)
    (γ : C(Circle, S)) (hγ : Disjoint (range γ) (Manifold3.circleSet a)) :
    Circle.degree (u.comp γ) = 0 := by
  subst hd
  obtain ⟨c, hc, hac⟩ := GradingAgreement.exists_dual_system hS ha
  obtain ⟨n, m, hnm⟩ := hac.exists_degree_eq_sum hS ha hc γ
  have hm : ∀ i, m i = 0 := fun i => by
    obtain ⟨v, hv⟩ := FloerAnalysis.GenusDetection.exists_isDualMap (ha.1 i)
    have h := hnm v
    have h0 : Circle.degree (v.comp γ) = 0 :=
      hv.degree_of_disjoint γ.continuous
        (hγ.mono_right (subset_iUnion (fun k => range (a k)) i))
    rw [h0, Finset.sum_eq_zero (s := Finset.univ) fun k _ => by
      rw [degree_eq_zero_of_isAttachingFamily ha hv k, mul_zero], zero_add,
      Finset.sum_eq_single i (fun k _ hk => by
        rw [hv.degree_of_disjoint _ (hac.disjoint i k hk.symm).symm, mul_zero]) (by simp),
      degree_eq_algebraicIntersection (ha.1 i) (hc.1 i) (hac.transverse i i) hv] at h
    refine (mul_eq_zero.1 h.symm).resolve_right fun h' => ?_
    have := hac.algebraicIntersection_mul_self
      (fun k => (ha.1 k).isEmbedding.injective) (fun k => (hc.1 k).isEmbedding.injective) i
    simp [h'] at this
  rw [hnm u]
  simp [hm, hu]

/-- Two points have connected neighbourhoods whose closures are disjoint and miss a closed set. -/
theorem exists_ends {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [LocallyConnectedSpace S] {p q : S} (hne : p ≠ q) {C : Set S} (hC : IsClosed C) (hp : p ∉ C)
    (hq : q ∉ C) :
    ∃ Bp Bq : Set S, IsOpen Bp ∧ IsOpen Bq ∧ IsPreconnected Bp ∧ IsPreconnected Bq ∧ p ∈ Bp ∧
      q ∈ Bq ∧ Disjoint (closure Bp) (closure Bq) ∧ Disjoint C (closure (Bp ∪ Bq)) := by
  obtain ⟨U, hpU, hU, V, hqV, hV, hd⟩ := exists_open_nhds_disjoint_closure hne
  have key : ∀ {r} {W : Set S}, IsOpen W → r ∈ W → r ∉ C → ∃ B, IsOpen B ∧ IsPreconnected B ∧
      r ∈ B ∧ closure B ⊆ closure W ∧ Disjoint C (closure B) := by
    intro r W hW hrW hrC
    obtain ⟨F, hF, hFc, hFW⟩ :=
      exists_mem_nhds_isClosed_subset ((hW.sdiff hC).mem_nhds ⟨hrW, hrC⟩)
    refine ⟨connectedComponentIn (interior F) r, isOpen_interior.connectedComponentIn,
      isPreconnected_connectedComponentIn,
      mem_connectedComponentIn (mem_interior_iff_mem_nhds.2 hF), ?_, ?_⟩ <;>
      have hsub := closure_minimal ((connectedComponentIn_subset (interior F) r).trans
        interior_subset) hFc
    · exact fun x hx => subset_closure (hFW (hsub hx)).1
    · exact disjoint_right.2 fun x hx => (hFW (hsub hx)).2
  obtain ⟨Bp, hBp, hBpc, hpB, hBpU, hBpC⟩ := key hU hpU hp
  obtain ⟨Bq, hBq, hBqc, hqB, hBqV, hBqC⟩ := key hV hqV hq
  exact ⟨Bp, Bq, hBp, hBq, hBpc, hBqc, hpB, hqB, hd.mono hBpU hBqV,
    by rw [closure_union]; exact disjoint_union_right.2 ⟨hBpC, hBqC⟩⟩

namespace IsHandlePiece

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'}
  {D : AnalyticDiagram o} {D' : AnalyticDiagram o'}
  {f : OpenPartialHomeomorph D.Surface D'.Surface} {a b : Fin (D'.genus + 1 - 1)}
  {p q : D.Surface} {K : Set D'.Surface}

/-- **The function between the new circles.**  Some neighbourhood of the piece misses the
basepoint and the carried circles, and any bands in it about the new circles have a function that
vanishes on these, jumps by one across each new circle and takes both values `1` and `-1` at every
transverse crossing. -/
theorem exists_pieceFunction (h : IsHandlePiece D D' f a b p q K) (hgen : D'.genus = D.genus + 1)
    (hK : IsPreconnected K) :
    ∃ N : Set D'.Surface, IsOpen N ∧ K ⊆ N ∧ D'.basepoint ∉ N ∧
      Disjoint N (f '' (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)) ∧
      ∀ {G H : ℝ × ℝ → D'.Surface}, IsBand G → IsBand H →
        (range fun s => G (s, 0)) = range (D'.lower a) →
        (range fun s => H (s, 0)) = range (D'.upper b) →
        G '' {z | |z.2| < 1} ⊆ N → H '' {z | |z.2| < 1} ⊆ N →
        ∀ {g k : D'.Surface → ℝ}, (∀ z : ℝ × ℝ, |z.2| < 1 → g (G z) = z.2) →
        (∀ z : ℝ × ℝ, |z.2| < 1 → k (H z) = z.2) →
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ k (H '' {z | |z.2| < 1}) →
        ∃ P : D'.Surface → ℤ,
          (∀ x ∉ range (D'.lower a) ∪ range (D'.upper b), ∀ᶠ y in 𝓝 x, P y = P x) ∧
          (∀ x ∉ K, P x = 0) ∧
          HasUnitJump (range (D'.lower a)) (range (D'.upper b)) g P ∧
          HasUnitJump (range (D'.upper b)) (range (D'.lower a)) k P ∧
          ∀ s t, G (s, 0) = H (t, 0) →
            signedArea (bandDeriv G (s, 0) (1, 0)) (bandDeriv H (t, 0) (1, 0)) ≠ 0 →
            G (s, 0) ∈ closure ((range (D'.lower a) ∪ range (D'.upper b))ᶜ ∩ {y | P y = 1}) ∧
            G (s, 0) ∈ closure ((range (D'.lower a) ∪ range (D'.upper b))ᶜ ∩ {y | P y = -1}) := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have : CompactSpace D.Surface := (isOfType_surface D).compactSpace
  have : CompactSpace D'.Surface := (isOfType_surface D').compactSpace
  have hsl := isPointedSystem_lower D
  have hsu := isPointedSystem_upper D
  have hpz : p ≠ D.basepoint ∧ q ≠ D.basepoint :=
    ⟨fun e => h.basepoint_notMem (Or.inl e.symm), fun e => h.basepoint_notMem (Or.inr e.symm)⟩
  obtain ⟨Bp, Bq, hBp, hBq, hBpc, hBqc, hp, hq, hd, hBC⟩ := exists_ends h.ne
    (C := {D.basepoint} ∪ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper))
    (isClosed_singleton.union (hsl.isClosed_iUnion.union hsu.isClosed_iUnion))
    (by simp [hpz.1, notMem_circles_of_mem_region h.fst_mem])
    (by simp [hpz.2, notMem_circles_of_mem_region h.snd_mem])
  rw [disjoint_union_left, disjoint_union_left, disjoint_singleton_left] at hBC
  obtain ⟨hBz, hBl, hBu⟩ := hBC
  have hU : IsOpen (Bp ∪ Bq) := hBp.union hBq
  have hpU : {p, q} ⊆ Bp ∪ Bq := insert_subset (Or.inl hp) (singleton_subset_iff.2 (Or.inr hq))
  have hmem : ∀ x ∉ ({p, q} : Set D.Surface),
      f x ∈ K ∪ f '' ((Bp ∪ Bq) \ {p, q}) → x ∈ Bp ∪ Bq := by
    rintro x hx (hm | ⟨y, hy, e⟩)
    · exact absurd hm (h.isCarrier.apply_notMem hx)
    · exact h.isCarrier.injOn hy.2 hx e ▸ hy.1
  refine ⟨K ∪ f '' ((Bp ∪ Bq) \ {p, q}), h.isCarrier.isOpen_union_image hU hpU, subset_union_left,
    fun hz => hBz (subset_closure (hmem _ h.basepoint_notMem (h.map_basepoint.symm ▸ hz))),
    disjoint_right.2 ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ hxN
    have hxP : x ∉ ({p, q} : Set D.Surface) := fun hm => hx.elim
      (fun hx => disjoint_left.1 h.disjoint_lower hx hm)
      fun hx => disjoint_left.1 h.disjoint_upper hx hm
    exact hx.elim (fun hx => disjoint_left.1 hBl hx (subset_closure (hmem x hxP hxN)))
      fun hx => disjoint_left.1 hBu hx (subset_closure (hmem x hxP hxN))
  intro G H hG hH hGa hHb hGN hHN g k hg hk hks
  have hla : IsAttachingFamily D.lower D.basepoint :=
    ⟨hsl.isSmoothEmbedding, hsl.disjoint, hsl.isConnected_compl.isPreconnected,
      fun hz => (mem_iUnion.1 hz).elim hsl.notMem⟩
  have hua : IsAttachingFamily D.upper D.basepoint :=
    ⟨hsu.isSmoothEmbedding, hsu.disjoint, hsu.isConnected_compl.isPreconnected,
      fun hz => (mem_iUnion.1 hz).elim hsu.notMem⟩
  have hdeg : ∀ {e : Circle → D'.Surface} {c : Fin (D.genus + 1 - 1) → Circle → D.Surface},
      IsAttachingFamily (Fin.cons e fun i => f ∘ c i :
        Fin (D.genus + 1 - 1 + 1) → Circle → D'.Surface) D'.basepoint →
      ∀ (he : Continuous e) (u : C(D'.Surface, Circle)), Circle.degree (u.comp ⟨e, he⟩) = 0 →
      (∀ i (hc : Continuous (f ∘ c i)), Circle.degree (u.comp ⟨f ∘ c i, hc⟩) = 0) →
      ∀ γ : C(Circle, D'.Surface), Disjoint (range γ) (f '' Manifold3.circleSet c ∪ range e) →
        Circle.degree (u.comp γ) = 0 := by
    intro e c hfam he u h0 hi γ hγ
    refine degree_eq_zero_off_system (by omega) (isOfType_surface D') hfam
      (fun i => Fin.cases h0 (fun j => hi j ((hfam.1 j.succ).isEmbedding.continuous)) i) γ
      (hγ.mono_right (iUnion_subset fun i => ?_))
    refine Fin.cases subset_union_right (fun j => ?_) i
    rw [Fin.cons_succ, range_comp]
    exact subset_union_of_subset_left (image_mono (subset_iUnion (fun k => range (c k)) j)) _
  obtain ⟨A, hA, hAq, hAp, hAl, hAG⟩ := h.isCarrier.exists_side hBp hBq hBpc hBqc hp hq hd
    (fun i => (hsl.isSmoothEmbedding i).isEmbedding.continuous) hBl
    ((isPointedSystem_lower D').isSmoothEmbedding a).isEmbedding.continuous h.lower_subset hK
    hla.2.2.1 (hdeg (h.isAttachingFamily_lower hla h.disjoint_lower) _) h.not_component_subset_lower
  obtain ⟨B, hB, hBq', hBp', hBl', hBH⟩ := h.isCarrier.exists_side hBp hBq hBpc hBqc hp hq hd
    (fun i => (hsu.isSmoothEmbedding i).isEmbedding.continuous) hBu
    ((isPointedSystem_upper D').isSmoothEmbedding b).isEmbedding.continuous h.upper_subset hK
    hua.2.2.1 (hdeg (h.isAttachingFamily_upper hua h.disjoint_upper) _) h.not_component_subset_upper
  obtain ⟨σ, hσ, hGA⟩ := hAG G hG hGa hGN
  obtain ⟨τ, hτ, hHB⟩ := hBH H hH hHb hHN
  exact h.isCarrier.exists_pieceFunction hBp hBq hp hq h.lower_subset h.upper_subset hA hB hAq
    hBq' hAp hBp' hAl hBl' hG hH hGa hHb hσ hτ hGA hHB hg hk hks

end IsHandlePiece

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
