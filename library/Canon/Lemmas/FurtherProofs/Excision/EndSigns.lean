/-
Lifts over an end of a bifold whose obstructions are restrictions of one class.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.SpinPush
import Canon.Lemmas.FurtherProofs.Excision.TwistedLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.MovedParts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceLifts

/-!
# Lifts over an end

Let an isomorphism of bundles over a bifold not depend on the time over an end.  It has an
obstruction to lifts of the bundles, and so has its slice.  If the second obstruction is the
restriction of the first one, then the lifts are pull-backs over the end, up to isomorphism.

## Main results

* `FarTopology.Excision.exists_isLocalSign_trans`: composites of isomorphisms as signs.
* `FarTopology.Excision.isCompatible_of_isRestriction`: **lifts over an end**.
-/

open Set Topology InstantonWeb GaugeAnalysis.BifoldConnection FurtherProofs.Orbifold.Official
open FarTopology.Excision.FrameHolonomy (isBundleIso_star mul_star_of_isRotation)

namespace FarTopology.Excision

/-- **Loops in a product with times** are moved to a slice. -/
private theorem exists_slice {M W : Type*} [TopologicalSpace M] [TopologicalSpace W]
    {φ : OpenPartialHomeomorph (ℝ × M) W} {T : Set ℝ} {t : ℝ} {N : Set M} (hT : Convex ℝ T)
    (ht : t ∈ T) (hN : T ×ˢ N ⊆ φ.source) {x : W} {γ : Path x x}
    (hγ : range γ ⊆ φ '' (T ×ˢ N)) : ∃ (y : M) (δ : Path y y)
      (γ' : Path (φ (t, y)) (φ (t, y))), range δ ⊆ N ∧ (∀ u, γ' u = φ (t, δ u)) ∧
        ∀ σ, IsLocalSign σ (φ '' (T ×ˢ N)) → pathSign σ γ = pathSign σ γ' := by
  let q (u : unitInterval) : ℝ × M := φ.symm (γ u)
  have hq (u) : q u ∈ T ×ˢ N ∧ φ (q u) = γ u := by
    obtain ⟨p, hp, hpu⟩ := hγ (mem_range_self u)
    have h1 : q u = p := by rw [← φ.left_inv (hN hp), hpu]
    exact ⟨h1 ▸ hp, by rw [h1, hpu]⟩
  have hqc : Continuous q := φ.continuousOn_symm.comp_continuous γ.continuous fun u => by
    rw [← (hq u).2]
    exact φ.map_source (hN (hq u).1)
  have h01 : q 0 = q 1 := by simp only [q, γ.source, γ.target]
  let δ : Path (q 0).2 (q 0).2 :=
    ⟨⟨fun u => (q u).2, by fun_prop⟩, rfl, congrArg Prod.snd h01.symm⟩
  have hf : ContinuousOn φ (T ×ˢ N) := φ.continuousOn.mono hN
  let γ' : Path (φ (t, (q 0).2)) (φ (t, (q 0).2)) :=
    ⟨⟨fun u => φ (t, (q u).2), hf.comp_continuous (by fun_prop) fun u => ⟨ht, (hq u).1.2⟩⟩, rfl,
      congrArg (fun p : ℝ × M => φ (t, p.2)) h01.symm⟩
  refine ⟨(q 0).2, δ, γ', range_subset_iff.2 fun u => (hq u).1.2, fun _ => rfl, fun σ hσ => ?_⟩
  have h1 (p : unitInterval × unitInterval) :
      ((1 - (p.1 : ℝ)) * (q p.2).1 + p.1 * t, (q p.2).2) ∈ T ×ˢ N :=
    ⟨hT (hq _).1.1 ht (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring), (hq _).1.2⟩
  exact hσ.pathSign_eq_of_homotopy
    (f := fun p => φ ((1 - (p.1 : ℝ)) * (q p.2).1 + p.1 * t, (q p.2).2))
    (hf.comp_continuous (by fun_prop) h1) (fun p => mem_image_of_mem φ (h1 p))
    (fun s => by simp only [h01]) (fun u => by simp [(hq u).2]) fun u => by simp [γ']

section Composites

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {K : Set M} {A : BifoldAtlas n I M K} {P Q V : BifoldBundle A}
  {R R' R'' T : Set M} {τ ρ : FrameZeroForm A}

/-- **Composites of isomorphisms as signs.**  The extensions of two isomorphisms to lifts are given
by signs of loops, and their composite extends over an open set if the two signs agree there. -/
theorem exists_isLocalSign_trans (L : SpinLift P R) (L' : SpinLift Q R') (L'' : SpinLift V R'')
    (hτ : P.IsBundleIso Q τ) (hρ : Q.IsBundleIso V ρ) (hT : IsOpen T) (hTR : T ⊆ R) (hTR' : T ⊆ R')
    (hTR'' : T ⊆ R'') : ∃ σ σ' : M → M → ℤˣ, IsLocalSign σ T ∧ IsLocalSign σ' T ∧
      ∀ N, IsOpen N → N ⊆ T →
        (L.IsCompatible L' N τ ↔ ∀ ⦃x⦄ (γ : Path x x), range γ ⊆ N → pathSign σ γ = 1) ∧
        (L'.IsCompatible L'' N ρ ↔ ∀ ⦃x⦄ (γ : Path x x), range γ ⊆ N → pathSign σ' γ = 1) ∧
        (L.IsCompatible L'' N (fun i x => ρ i x * τ i x) ↔
          ∀ ⦃x⦄ (γ : Path x x), range γ ⊆ N → pathSign σ γ = pathSign σ' γ) := by
  have := locallyPathConnectedSpace_of_bifoldAtlas A
  have hρ' := isBundleIso_star hρ
  obtain ⟨σ, h⟩ := exists_hasSigns hτ L L' hT (subset_inter hTR hTR')
  obtain ⟨σ', h'⟩ := exists_hasSigns hρ' L'' L' hT (subset_inter hTR'' hTR')
  have hσ' : IsLocalSign σ' T := fun _ => h'.eventually_eq (subset_inter hTR'' hTR')
  have hσ : IsLocalSign σ T := fun _ => h.eventually_eq (subset_inter hTR hTR')
  obtain ⟨L₁, h₁⟩ := exists_twistedLift L' hT hTR' hσ'
  have h2 : L''.IsCompatible L₁ T fun i x => star (ρ i x) :=
    ((h₁ h').isCompatible_iff (subset_inter hTR'' Subset.rfl) hT Subset.rfl).2
      ⟨fun _ => 1, fun m _ => .of_forall fun z => by simp [Int.units_mul_self]⟩
  have h3 : L₁.IsCompatible L'' T ρ := by
    simpa only [star_star] using isCompatible_symm hρ' h2
  refine ⟨σ, σ', hσ, hσ', fun N hN hNT => ⟨?_, ?_, ?_⟩⟩
  · rw [h.isCompatible_iff (subset_inter hTR hTR') hN hNT, hσ.exists_iff hN hNT]
  · rw [← hσ'.exists_iff hN hNT, ← h'.isCompatible_iff (subset_inter hTR'' hTR') hN hNT]
    exact ⟨isCompatible_symm hρ, fun h => by simpa only [star_star] using isCompatible_symm hρ' h⟩
  · have h4 : L.IsCompatible L'' N (fun i x => ρ i x * τ i x) ↔ L.IsCompatible L₁ N τ := by
      refine ⟨fun h => GaugeAnalysis.isCompatible_congr (isCompatible_trans hρ' (hNT.trans hTR'') h
        (isCompatible_mono hNT h2)) fun i x hx => ?_,
          fun h => isCompatible_trans hρ hNT h (isCompatible_mono hNT h3)⟩
      rw [← mul_assoc, (hρ.2.1 i x hx).1, one_mul]
    rw [h4, (h₁ h).isCompatible_iff (subset_inter hTR Subset.rfl) hN hNT,
      (hσ.mul hσ').exists_iff hN hNT]
    refine forall₂_congr fun x γ => imp_congr_right fun hγ => ?_
    rw [hσ.pathSign_mul hσ' (hγ.trans hNT), ← Int.units_inv_eq_self (pathSign σ' γ),
      mul_inv_eq_one, Int.units_inv_eq_self]

end Composites

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  {S₄ w₄ : Set W} {A : BifoldAtlas 4 I W S₄} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type}
  [TopologicalSpace M] [ChartedSpace H' M] {S w : Set M} {A₃ : BifoldAtlas 3 J M S}
  {g : BifoldMetric A} {g₃ : BifoldMetric A₃} {T : Set ℝ} {c : ℝ × M → W} {k : A₃.Index → A.Index}
  {P P₁ : BifoldBundle A} {Q Q₁ : BifoldBundle A₃}

/-- The marked part of an end with lifts which are pull-backs. -/
theorem image_subset_of_isLiftPullBack (h : IsPiece g g₃ T c k) {R : Set W} {U : Set M}
    {L : SpinLift P R} {l : SpinLift Q U} (hL : IsLiftPullBack L l T k) : c '' (T ×ˢ U) ⊆ R := by
  rintro _ ⟨⟨r, m⟩, ⟨hr, hm⟩, rfl⟩
  obtain ⟨p, hp, x, hx, rfl⟩ := l.exists_piece m hm
  rw [← h.chart_timeCons p.1 hr ((l.isOpen_piece p hp).2 x hx).1.1]
  exact ((L.isOpen_piece _ (hL.1 p hp)).2 (timeCons r x) ⟨hr, hx⟩).2

/-- **Lifts over an end.**  An isomorphism which does not depend on the time over the end has the
obstruction `s`, and its slice has the obstruction `s₀`.  If `s₀` is the restriction of `s`, then
the lift `L₁` is isomorphic over the end to the pull-back `L₀`. -/
theorem isCompatible_of_isRestriction [T2Space W] [T2Space M] (h : IsPiece g g₃ T c k)
    (hT : Convex ℝ T) {t : ℝ} (ht : t ∈ T) (hP₁ : IsPullBack P₁ Q₁ T k)
    {L : SpinLift P (univ \ (S₄ ∪ w₄))}
    {L₁ : SpinLift P₁ (univ \ (S₄ ∪ w₄))} {l : SpinLift Q (univ \ (S ∪ w))}
    {l₁ : SpinLift Q₁ (univ \ (S ∪ w))} (hL : IsLiftPullBack L l T k)
    {L₀ : SpinLift P₁ (c '' (T ×ˢ (univ \ (S ∪ w))))} (hL₀ : IsLiftPullBack L₀ l₁ T k)
    {τ : FrameZeroForm A} (hτ : P.IsBundleIso P₁ τ) {σ : FrameZeroForm A₃}
    (hσ : ∀ i, ∀ x ∈ A₃.domain i, τ (k i) (timeCons t x) = σ i x) {s : signClasses W}
    {s₀ : signClasses M} (hs : HasObstruction L L₁ τ s) (hs₀ : HasObstruction l l₁ σ s₀)
    (h₀ : CobordismData.IsRestriction (fun y => c (t, y)) s s₀) :
    L₀.IsCompatible L₁ (c '' (T ×ˢ (univ \ (S ∪ w)))) fun _ _ => 1 := by
  rcases isEmpty_or_nonempty M with hM | _
  · exact ⟨fun _ _ _ _ => 1, fun p hp q hq x hx y hy e ⟨r, _⟩ => (hM.false r.2).elim,
      fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' ⟨r, _⟩ => (hM.false r.2).elim,
      fun p hp q hq N ψ hψ => continuousOn_const⟩
  have := locallyPathConnectedSpace_of_bifoldAtlas A
  have := locallyPathConnectedSpace_of_bifoldAtlas A₃
  let φ : OpenPartialHomeomorph (ℝ × M) W := h.map
  have hφ {N : Set M} : T ×ˢ N ⊆ φ.source := prod_mono_right (subset_univ _)
  have hO {N : Set M} (hN : IsOpen N) : IsOpen (c '' (T ×ˢ N)) :=
    φ.isOpen_image_of_subset_source (h.isOpen.prod hN) hφ
  have hR := image_subset_of_isLiftPullBack h hL
  have hU := isOpen_of_spinLift l
  obtain ⟨a, b, ha, hb, hab⟩ := exists_isLocalSign_trans L₀ L L₁ (isBundleIso_star hτ) hτ (hO hU)
    Subset.rfl hR hR
  have hc : Continuous fun y : M => c (t, y) := continuous_iff_continuousAt.2 fun y =>
    (φ.continuousAt (x := (t, y)) ⟨ht, trivial⟩).comp (by fun_prop)
  -- the first signs on the slice
  have ha₀ : IsLocalSign (fun y z => a (c (t, y)) (c (t, z))) (univ \ (S ∪ w)) :=
    ha.comp hc fun y hy => ⟨(t, y), ⟨ht, hy⟩, rfl⟩
  have h1 (N : Set M) (hN : IsOpen N) (hNU : N ⊆ univ \ (S ∪ w)) :
      (∃ ε : M → ℤˣ, ∀ m ∈ N, ∀ᶠ z in 𝓝 m, ε z = ε m * a (c (t, m)) (c (t, z))) ↔
        VanishesOn s₀ N := by
    have hNU' : c '' (T ×ˢ N) ⊆ c '' (T ×ˢ (univ \ (S ∪ w))) := image_mono (prod_mono_right hNU)
    have h2 : l.IsCompatible l₁ N σ ↔ L.IsCompatible L₀ (c '' (T ×ˢ N)) τ := by
      refine Iff.trans ⟨fun h => GaugeAnalysis.isCompatible_congr h fun i x hx => (hσ i x hx).symm,
        fun h => GaugeAnalysis.isCompatible_congr h hσ⟩ ((h.isCompatible_slice_iff hP₁ hL hL₀ hτ ht
          (subset_inter hNU hNU)).trans ⟨fun h2 => ?_, isCompatible_mono (image_mono
            (prod_mono_left (singleton_subset_iff.2 ht)))⟩)
      exact isCompatible_image_of_homotopy φ hτ (h.isOpen.prod hN) hφ
        (subset_inter (hNU'.trans hR) hNU') h2
        (f := fun q => ((1 - q.1) * q.2.1 + q.1 * t, q.2.2)) (by fun_prop)
        (fun q hq => ⟨hT hq.2.1 ht (sub_nonneg.2 hq.1.2) hq.1.1 (by ring), hq.2.2⟩) (by simp)
        fun q hq => ⟨(t, q.2), ⟨rfl, hq.2⟩, congrArg c (Prod.ext (by simp) rfl)⟩
    have h3 : L.IsCompatible L₀ (c '' (T ×ˢ N)) τ ↔
        L₀.IsCompatible L (c '' (T ×ˢ N)) fun i x => star (τ i x) :=
      ⟨isCompatible_symm hτ, fun h => by
        simpa only [star_star] using isCompatible_symm (isBundleIso_star hτ) h⟩
    rw [ha₀.exists_iff hN hNU, ← hs₀ N hN hNU, h2, h3, (hab _ (hO hN) hNU').1]
    refine ⟨fun h4 x γ hγ => ?_, fun h4 x δ hδ => ?_⟩
    · obtain ⟨y, δ, γ', hδ, hγ', h5⟩ := exists_slice (φ := φ) hT ht hφ hγ
      rw [h5 a fun m hm => ha m (hNU' hm)]
      exact (pathSign_comp (f := fun y => c (t, y)) hγ').symm.trans (h4 δ hδ)
    · rw [pathSign_comp (f := fun y => c (t, y)) (γ := δ.map hc) fun _ => rfl]
      refine h4 _ ?_
      rintro _ ⟨u, rfl⟩
      exact ⟨(t, δ u), ⟨ht, hδ (mem_range_self u)⟩, rfl⟩
  refine GaugeAnalysis.isCompatible_congr ((hab _ (hO hU) Subset.rfl).2.2.2 fun x γ hγ => ?_)
    fun i x hx => mul_star_of_isRotation (hτ.2.1 _ _ hx)
  obtain ⟨y, δ, γ', hδ, hγ', h2⟩ := exists_slice (φ := φ) hT ht hφ hγ
  have hγU : range γ' ⊆ c '' (T ×ˢ (univ \ (S ∪ w))) := by
    rintro _ ⟨u, rfl⟩
    rw [hγ']
    exact ⟨(t, δ u), ⟨ht, hδ (mem_range_self u)⟩, rfl⟩
  have h3 : pathSign b γ' = 1 ↔ s.1 _ γ' = 0 := hb.pathSign_eq_one_iff (hO hU)
    (fun N hN hNU => (hb.exists_iff hN hNU).trans
      ((hab N hN hNU).2.1.symm.trans (hs N hN (hNU.trans hR)))) hγU
  have h4 : pathSign a γ' = 1 ↔ s₀.1 y δ = 0 :=
    pathSign_comp (f := fun y => c (t, y)) hγ' ▸ ha₀.pathSign_eq_one_iff hU h1 hδ
  have h5 : s.1 _ γ' = s₀.1 y δ := h₀ y δ γ' hγ'
  rw [h5, ← h4] at h3
  rw [h2 a ha, h2 b hb]
  exact (by decide : ∀ a b : ℤˣ, (b = 1 ↔ a = 1) → a = b) _ _ h3

end FarTopology.Excision
