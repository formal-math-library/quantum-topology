/-
Metrics and terms of equations on a four-orbifold with ends, with terms on products that may
overlap.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.CylindricalData
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Layers

/-!
# Layered data over orbifolds

Let the terms of an equation on a four-orbifold with ends only depend on the slices of the ends and
of some other products.  The other products may overlap with the ends in full slices, so that the
terms may begin before the ends.  This is kept if terms are added which begin late on the ends.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsLayerSystem W R Ω t N' J'`: the ends and other
  products.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.layeredData W R`: the metrics and terms.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.lateData_subset_layeredData`: late terms.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.layeredData_add_mem`: sums with late terms.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.layeredData_subset`: **unique continuation**.
-/

open Set
open FurtherProofs.InstantonKnot.QuaternionBundle (sliceThrough)
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]

namespace MetricFrame

variable {n : ℕ} {T : MetricFrame I M n} {κ κ' : Type*} {Ω : Set M} {t t' : κ → M → ℝ}
  {N : κ → Set M} {J : κ → Set ℝ}

/-- The products in another order, perhaps with repetitions. -/
theorem IsLayered.comp (h : T.IsLayered Ω t N J) {f : κ' → κ}
    (hf : ∀ k, ∀ x ∈ N k, ∃ k', x ∈ N (f k')) :
    T.IsLayered Ω (fun k => t (f k)) (fun k => N (f k)) fun k => J (f k) where
  isOpen := h.isOpen
  isProduct k := h.isProduct (f k)
  mem_or_exists_mem x := (h.mem_or_exists_mem x).imp_right fun ⟨k, hk⟩ => hf k x hk
  exists_inter_eq k := h.exists_inter_eq (f k)
  exists_inter_eq' k l := h.exists_inter_eq' (f k) (f l)
  eq_iff_eq := h.eq_iff_eq
  isPreconnected k := h.isPreconnected (f k)

/-- A product with another function that is the time on it. -/
theorem IsProduct.congr {t t' : M → ℝ} {N : Set M} {J : Set ℝ} (h : T.IsProduct t N J)
    (ht : EqOn t' t N) : T.IsProduct t' N J where
  isOpen := h.isOpen
  contMDiffOn := h.contMDiffOn.congr fun y hy => ht hy
  exists_ne_zero x hx := by
    obtain ⟨i, hi⟩ := h.exists_ne_zero x hx
    exact ⟨i, by rwa [T.frameDeriv_congr i (ht.eventuallyEq_of_mem (h.isOpen.mem_nhds hx))]⟩
  isOpen_times := h.isOpen_times
  ordConnected := h.ordConnected
  mapsTo := h.mapsTo.congr ht.symm
  isCompact_inter K hK hKJ := ht.inter_preimage_eq K ▸ h.isCompact_inter K hK hKJ

/-- Products with other functions that are the times on them. -/
theorem IsLayered.congr (h : T.IsLayered Ω t N J) (ht : ∀ k, EqOn (t' k) (t k) (N k)) :
    T.IsLayered Ω t' N J where
  isOpen := h.isOpen
  isProduct k := (h.isProduct k).congr (ht k)
  mem_or_exists_mem := h.mem_or_exists_mem
  exists_inter_eq k := by simpa only [(ht k).inter_preimage_eq] using h.exists_inter_eq k
  exists_inter_eq' k l := by simpa only [(ht k).inter_preimage_eq] using h.exists_inter_eq' k l
  eq_iff_eq {k l x y} hx hy := by
    rw [ht k hx.1, ht k hy.1, ht l hx.2, ht l hy.2]
    exact h.eq_iff_eq hx hy
  isPreconnected k O := (ht k).inter_preimage_eq O ▸ h.isPreconnected k O

/-- Disjoint products are layered. -/
theorem IsProductSystem.isLayered (h : T.IsProductSystem Ω t N J) : T.IsLayered Ω t N J where
  isOpen := h.isOpen
  isProduct := h.isProduct
  mem_or_exists_mem := h.mem_or_exists_mem
  exists_inter_eq := h.exists_inter_eq
  exists_inter_eq' k l := by
    by_cases hkl : k = l
    · exact ⟨univ, isOpen_univ, by rw [hkl, inter_self, preimage_univ, inter_univ]⟩
    · refine ⟨∅, isOpen_empty, ?_⟩
      rw [preimage_empty, inter_empty]
      exact eq_empty_of_forall_notMem fun x hx => hkl (h.eq_of_mem k l x hx.1 hx.2)
  eq_iff_eq {k l x y} hx _ := by rw [h.eq_of_mem k l x hx.1 hx.2]
  isPreconnected := h.isPreconnected

/-- **Layers for another metric.** -/
theorem isLayered_stretch [I.Boundaryless] (G : T.Stretch) :
    (T.stretch G).IsLayered Ω t N J ↔ T.IsLayered Ω t N J :=
  ⟨fun h => { h with isProduct := fun k => (isProduct_stretch G).1 (h.isProduct k) },
    fun h => { h with isProduct := fun k => (isProduct_stretch G).2 (h.isProduct k) }⟩

end MetricFrame

variable {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The value of a sliced term at a point depends on the slice through this point. -/
theorem QuaternionBundle.IsSliced.dependsOn_of_isLayered {κ : Type*} {Ω : Set M} {t : κ → M → ℝ}
    {N : κ → Set M} {J : κ → Set ℝ} {Q : (M → FormSpace) → M → FormSpace} (h : F.IsSliced Ω t N Q)
    (hP : T.IsLayered Ω t N J) : F.DependsOn (sliceThrough Ω t N) Q := by
  intro A B x hA hB hAB
  by_cases hx : x ∈ Ω
  · rw [h.eq_zero hA hx, h.eq_zero hB hx]
  obtain ⟨k, hk⟩ := (hP.mem_or_exists_mem x).resolve_left hx
  obtain ⟨O, -, e⟩ := hP.exists_inter_eq k
  refine h.eq_of_slice k hA hB hk fun y hy hyt => hAB y ⟨fun h0 => hx (e.superset ⟨hk, ?_⟩).2, k,
    hk, hy, hyt⟩
  rw [mem_preimage, ← hyt]
  exact (e.subset ⟨hy, h0⟩).2

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ} {R : ℝ}

namespace QuaternionBundle.Ends

/-- The products `N'` together with the ends `W` and the open set `Ω` cover the orbifold.  They may
overlap in full slices, and `Ω` and the products `N'` lie before the time `R`. -/
structure IsLayerSystem (W : F.Ends N ε) (R : ℝ) {η : Type*} (Ω : Set M) (t : η → M → ℝ)
    (N' : η → Set M) (J' : η → Set ℝ) : Prop where
  isLayered : T.IsLayered Ω (Sum.elim (fun k x => ((W.endAt k).map.symm x).1) t)
    (Sum.elim (fun k => (W.endAt k).map.target) N') (Sum.elim (fun k => {s | 0 < ε k * s}) J')
  time_lt {x : M} : x ∈ Ω → W.time x < R
  time_lt_of_mem {i : η} {x : M} : x ∈ N' i → W.time x < R

/-- The metrics which are constant on the ends `W`, with terms which vanish off these ends and some
other products and only depend on the connection on the slices there.  Products may overlap in full
slices, so that terms may begin on a product before the end. -/
def layeredData (W : F.Ends N ε) (R : ℝ) :
    Set (T.Stretch × ((M → FormSpace) → M → FormSpace)) :=
  {z | (∀ x, 0 < W.time x → z.1.toFun x = 1) ∧ ∃ (η : Type) (Ω : Set M) (t : η → M → ℝ)
    (N' : η → Set M) (J' : η → Set ℝ), W.IsLayerSystem R Ω t N' J' ∧
      F.IsSliced Ω (Sum.elim (fun k x => ((W.endAt k).map.symm x).1) t)
        (Sum.elim (fun k => (W.endAt k).map.target) N') z.2}

variable {W : F.Ends N ε} {z : T.Stretch × ((M → FormSpace) → M → FormSpace)}

theorem eq_one_of_mem_layeredData (h : z ∈ W.layeredData R) {x : M} (hx : 0 < W.time x) :
    z.1.toFun x = 1 := h.1 x hx

/-- Terms which agree at connections. -/
theorem mem_layeredData_congr {τ : (M → FormSpace) → M → FormSpace} (h : z ∈ W.layeredData R)
    (hτ : ∀ A, F.IsConnection A → τ A = z.2 A) : (z.1, τ) ∈ W.layeredData R := by
  obtain ⟨h0, η, Ω, t, N', J', h1, h2⟩ := h
  refine ⟨h0, η, Ω, t, N', J', h1, fun hA hx => ?_, fun j A B x hA hB hx h => ?_⟩
  · exact (congrFun (hτ _ hA) _).trans (h2.eq_zero hA hx)
  · exact (congrFun (hτ _ hA) _).trans ((h2.eq_of_slice j hA hB hx h).trans
      (congrFun (hτ _ hB) _).symm)

/-- Late terms on the layers. -/
theorem IsLayerSystem.isSliced {η : Type*} {Ω : Set M} {t : η → M → ℝ} {N' : η → Set M}
    {J' : η → Set ℝ} (h : W.IsLayerSystem R Ω t N' J') {q : (M → FormSpace) → M → FormSpace}
    (hq : W.IsLate q R) : F.IsSliced Ω (Sum.elim (fun k x => ((W.endAt k).map.symm x).1) t)
      (Sum.elim (fun k => (W.endAt k).map.target) N') q where
  eq_zero hA hx := hq.eq_zero hA (h.time_lt hx)
  eq_of_slice k {A B x} hA hB hx hAB := by
    obtain k | i := k
    · exact hq.eq_of_slice k hA hB hx hAB
    · rw [hq.eq_zero hA (h.time_lt_of_mem hx), hq.eq_zero hB (h.time_lt_of_mem hx)]

/-- **Sums with late terms** are layered. -/
theorem layeredData_add_mem {G : T.Stretch} {τ τ' q : (M → FormSpace) → M → FormSpace} {a b : ℝ}
    (h : (G, τ) ∈ W.layeredData R) (hq : (1, q) ∈ W.lateData R)
    (hτ : ∀ A x, τ' A x = a • τ A x + b • q A x) : (G, τ') ∈ W.layeredData R := by
  obtain ⟨h0, η, Ω, t, N', J', h1, h2⟩ := h
  exact ⟨h0, η, Ω, t, N', J', h1,
    funext₂ hτ ▸ (h2.const_smul a).add ((h1.isSliced hq.2.2).const_smul b)⟩

/-- **Late terms** are layered. -/
theorem lateData_subset_layeredData [I.Boundaryless] [∀ k, PreconnectedSpace (N k).Slice]
    (hR : 0 < R) : W.lateData R ⊆ W.layeredData R := by
  have h1 (k : κ) : PreconnectedSpace ((W.endAt k).toEnd (W.sign_mul_self k)).toEnd.Slice :=
    inferInstanceAs (PreconnectedSpace (N k).Slice)
  have h2 : W.IsLayerSystem R {x | W.time x < R} (η := Empty) (fun i _ => i.elim) (fun i => i.elim)
      fun i => i.elim := by
    refine ⟨?_, fun hx => hx, fun {i} => i.elim⟩
    have h3 := (W.isEndSystem.isProductSystem hR).isLayered.comp (f := Sum.elim id Empty.elim)
      fun k x hx => ⟨.inl k, hx⟩
    convert h3 using 1 <;> exact funext fun k => k.casesOn (fun _ => rfl) fun i => i.elim
  exact fun z hz => ⟨hz.1, _, _, _, _, _, h2, h2.isSliced hz.2.2⟩

/-- **Unique continuation** for layered data. -/
theorem layeredData_subset [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [I.Boundaryless] [T2Space M] (hR : 0 < R)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) :
    W.layeredData R ⊆ W.continuationData R := by
  rintro z ⟨h0, η, Ω, t, N', J', h1, h2⟩
  refine mem_continuationData_iff.2 ⟨⟨0, le_rfl, hR, h0⟩, _, fun x y hxy => ⟨?_, ?_⟩, fun G r =>
    (F.stretch G).hasContinuation_of_isLayered ((MetricFrame.isLayered_stretch G).2 h1.isLayered)
      fun C hC hne => ?_, h2.dependsOn_of_isLayered h1.isLayered⟩
  · rintro ⟨-, k | i, hx, hy, hyt⟩
    · exact ⟨k, hx, hy, hyt⟩
    · exact absurd hxy (not_or.2 ⟨(h1.time_lt_of_mem hx).not_ge, (h1.time_lt_of_mem hy).not_ge⟩)
  · rintro ⟨k, hx, hy, hyt⟩
    refine ⟨fun hy' => ?_, .inl k, hx, hy, hyt⟩
    have h3 : W.time y = W.time x := by rw [time_eq hx, time_eq hy, hyt]
    exact (h1.time_lt hy').not_ge (by simpa [h3] using hxy)
  · obtain ⟨y, hyC, hy⟩ := hM C hC hne
    obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hy
    have h3 : ε k * (ε k * (max r 0 + 1)) = max r 0 + 1 := by
      rw [← mul_assoc, W.sign_mul_self, one_mul]
    refine ⟨.inl k, ⟨_, hyC, (W.endAt k).map.map_source hp⟩, {s | r < ε k * s},
      isOpen_lt continuous_const (by fun_prop), ⟨ε k * (max r 0 + 1), ?_, ?_⟩, fun x hx => ?_⟩
    · show 0 < ε k * (ε k * (max r 0 + 1))
      rw [h3]
      positivity
    · show r < ε k * (ε k * (max r 0 + 1))
      rw [h3]
      exact (le_max_left r 0).trans_lt (lt_add_one _)
    · show r < W.time x
      rw [time_eq hx.1]
      exact hx.2

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
