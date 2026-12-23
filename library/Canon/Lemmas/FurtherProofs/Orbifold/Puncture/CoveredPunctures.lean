/-
Bundles over one punctured four-orbifold as bundles over another one.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CoveredRelatives
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.CoveredClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Solutions

/-!
# Four-orbifolds which are isomorphic outside some points

Without these points such four-orbifolds are isomorphic.  So the bundles over one of them become
bundles over the other one.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.exists_trans_map_inr_eq`: if the
  isomorphism is continuous at the points, then it takes new ends to new ends.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.exists_isCovered`: **the bundles**.
-/

open scoped Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M' : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [TopologicalSpace M'] [OrbifoldSpace I M']
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ M₁' : Type*}
  [TopologicalSpace M₁] [OrbifoldSpace I₁ M₁] [TopologicalSpace M₁'] [OrbifoldSpace I₁ M₁']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ ι ι₁ : Type*} {N : κ → SliceDatum J} {N₀ : ι → SliceDatum J}
  {N₁ : ι₁ → SliceDatum J} {ε : κ → ℝ} {j : OpenPartialHomeomorph M' M} {q : ι → M} {K : Set M}
  {j₁ : OpenPartialHomeomorph M₁' M₁} {q₁ : ι₁ → M₁} {K₁ : Set M₁} {T : MetricFrame I M 4}
  {T' : MetricFrame I M' 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {T₁ : MetricFrame I₁ M₁ 4} {T₁' : MetricFrame I₁ M₁' 4} {F₁ : QuaternionBundle T₁}
  {F₁' : QuaternionBundle T₁'} {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)}
  {W : F.Ends N ε} {W₁' : F₁'.Ends (Sum.elim N N₁) (Sum.elim ε fun _ => 1)} {W₁ : F₁.Ends N ε}
  {e : OpenPartialHomeomorph M₁ M}

/-- **Near a point** there is its new end only. -/
theorem eventually_exists_map_eq [T2Space M] [Finite ι] (p : Puncture W' W j q K) (i : ι)
    (r : ℝ) : ∀ᶠ x in 𝓝 (q i), ∀ y, j y = x →
      ∃ s z, r < s ∧ (W'.endAt (.inr i)).map (s, z) = y := by
  -- the other ends have other limits
  have h1 (i' : ι) : ∃ R, i' ≠ i → ∀ᶠ x in 𝓝 (q i), ∀ z, R < z.1 →
      j ((W'.endAt (.inr i')).map z) ≠ x := by
    by_cases hi : i' = i
    · exact ⟨0, fun h => absurd hi h⟩
    obtain ⟨U, V, hU, hV, hUi, hVi, hUV⟩ := t2_separation fun h => hi (p.injective h)
    obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_comap.1 ((p.tendsto i').eventually
      (hU.mem_nhds hUi)))
    refine ⟨R, fun _ => mem_of_superset (hV.mem_nhds hVi) fun x hx z hz h => ?_⟩
    exact disjoint_left.1 hUV (hR z.1 hz.le z rfl) (h ▸ hx)
  choose R hR using h1
  obtain ⟨R', hR'⟩ := (finite_range R).bddAbove
  have h2 : IsClosed (j '' {y | W'.time y ≤ max (max r R') 0}) :=
    ((W'.isEndSystem.isCompact_le _).image p.continuous).isClosed
  have h3 : q i ∉ j '' {y | W'.time y ≤ max (max r R') 0} := fun ⟨y, _, hy⟩ =>
    p.target_eq.subset (j.map_source (p.source_eq ▸ mem_univ y)) ⟨i, hy.symm⟩
  filter_upwards [h2.isOpen_compl.mem_nhds h3, p.mem_nhds i, eventually_all.2 fun i' =>
    eventually_imp_distrib_left.2 (hR i')] with x hx hxK hxR y hy
  have h4 : max (max r R') 0 < W'.time y := not_le.1 fun h => hx ⟨y, h, hy⟩
  obtain ⟨i', z, hz, rfl⟩ := p.exists_map_eq (hy ▸ hxK) ((le_max_right _ _).trans_lt h4)
  rw [← hz] at h4
  obtain rfl : i' = i := by_contra fun h5 => hxR i' h5 z ((hR' (mem_range_self i')).trans_lt
    (((le_max_right _ _).trans (le_max_left _ _)).trans_lt h4)) hy
  exact ⟨z.1, z.2, ((le_max_left _ _).trans (le_max_left _ _)).trans_lt h4, rfl⟩

/-- **Homeomorphisms outside the points** are homeomorphisms without the points. -/
theorem source_and_target_trans (p : Puncture W' W j q K) (p₁ : Puncture W₁' W₁ j₁ q₁ K₁)
    (hs : e.source = (range q₁)ᶜ) (ht : e.target = (range q)ᶜ) :
    ((j₁.trans e).trans j.symm).source = univ ∧ ((j₁.trans e).trans j.symm).target = univ ∧
      ∀ y, j (((j₁.trans e).trans j.symm) y) = e (j₁ y) := by
  have hs₁ (y : M₁') : y ∈ j₁.source := p₁.source_eq ▸ mem_univ y
  have hs' (y : M') : y ∈ j.source := p.source_eq ▸ mem_univ y
  have he (y : M₁') : j₁ y ∈ e.source := hs ▸ p₁.target_eq ▸ j₁.map_source (hs₁ y)
  have he' (y : M') : j y ∈ e.target := ht ▸ p.target_eq ▸ j.map_source (hs' y)
  have ht₁ (y : M₁') : e (j₁ y) ∈ j.target := p.target_eq ▸ ht ▸ e.map_source (he y)
  have ht' (y : M') : e.symm (j y) ∈ j₁.target := p₁.target_eq ▸ hs ▸ e.map_target (he' y)
  exact ⟨eq_univ_of_forall fun y => by simp [hs₁, he, ht₁],
    eq_univ_of_forall fun y => by simp [hs', he', ht'], fun y => j.right_inv (ht₁ y)⟩

/-- **Homeomorphisms which are continuous at the points** take the new ends to new ends. -/
theorem exists_trans_map_inr_eq [T2Space M] [Finite ι] (p : Puncture W' W j q K)
    (p₁ : Puncture W₁' W₁ j₁ q₁ K₁) (hs : e.source = (range q₁)ᶜ) (ht : e.target = (range q)ᶜ)
    {i : ι} {k : ι₁} (he : Tendsto e (𝓝[e.source] (q₁ k)) (𝓝 (q i))) (r : ℝ) :
    ∃ r', ∀ t y, r' < t → ∃ s z, r < s ∧ ((j₁.trans e).trans j.symm)
      ((W₁'.endAt (.inr k)).map (t, y)) = (W'.endAt (.inr i)).map (s, z) := by
  have h1 := (tendsto_nhdsWithin_iff.2 ⟨p₁.tendsto k, .of_forall fun z => hs ▸ p₁.target_eq ▸
    j₁.map_source (p₁.source_eq ▸ mem_univ _)⟩).eventually
      (he.eventually (p.eventually_exists_map_eq i r))
  obtain ⟨r', hr'⟩ := eventually_atTop.1 (eventually_comap.1 h1)
  refine ⟨r', fun t y hty => ?_⟩
  obtain ⟨s, z, hs', hz⟩ := hr' t hty.le (t, y) rfl _ ((p.source_and_target_trans p₁ hs ht).2.2 _)
  exact ⟨s, z, hs', hz.symm⟩

variable [I.Boundaryless] [T2Space M'] [I₁.Boundaryless] [T2Space M₁'] {T₀ : MetricFrame I M' 4}
  {F₀ : QuaternionBundle T₀} {C : Set M} {C₁ : Set M₁} {U : M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **Bundles over one punctured four-orbifold** become bundles over another one if there is an
isomorphism outside the points. -/
theorem exists_isCovered (p : Puncture W' W j q K) (p₁ : Puncture W₁' W₁ j₁ q₁ K₁)
    (hs : e.source = (range q₁)ᶜ) (ht : e.target = (range q)ᶜ) (hp : T₁.IsPositive T e)
    (hU : F₁.toMetricBundle.IsCovered F.toMetricBundle e U)
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q) (hC : IsClosed C)
    (hWC : ∀ x, 0 < W.time x → x ∈ C) (hCC : ∀ x ∈ e.source, x ∈ C₁ → e x ∈ C)
    (hK : ∀ x ∈ K₁, x ∈ e.source → ∀ y, j y = e x → y ∈ ⋃ i, (W'.endAt (.inr i)).map.target)
    (hj : ∀ k t y, 0 < ε k * t → e ((W₁.endAt k).map (t, y)) = (W.endAt k).map (t, y) ∧
      U ((W₁.endAt k).map (t, y)) = .refl ℝ ℍ[ℝ])
    (h : F₀.IsRelative F' (p.outer C)) :
    ∃ (T₂ : MetricFrame I₁ M₁' 4) (F₂ : QuaternionBundle T₂) (V : M₁' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      F₂.IsRelative F₁' (p₁.outer C₁) ∧ T₂.IsPositive T₀ ((j₁.trans e).trans j.symm) ∧
        F₂.toMetricBundle.IsCovered F₀.toMetricBundle ((j₁.trans e).trans j.symm) V ∧
          (∀ x p q, V x (p * q) = V x p * V x q) ∧ ∀ k t y, 0 < ε k * t →
            ((j₁.trans e).trans j.symm) ((W₁'.endAt (.inl k)).map (t, y)) =
              (W'.endAt (.inl k)).map (t, y) ∧
                V ((W₁'.endAt (.inl k)).map (t, y)) = .refl ℝ ℍ[ℝ] := by
  obtain ⟨hg, hg', hjg⟩ := p.source_and_target_trans p₁ hs ht
  set g := (j₁.trans e).trans j.symm
  have hgs (y : M') : g (g.symm y) = y := g.right_inv (hg' ▸ mem_univ y)
  have h1 := ((p₁.isBundleMap.isCovered.trans hU).trans p.isBundleMap.isCovered.symm).symm
  have h2 : T₁'.IsPositive T' g := (p₁.isPositive.trans hp).trans p.isPositive.symm
  have hm {U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : ∀ a b, U (a * b) = U a * U b) (a b : ℍ[ℝ]) :
      U.symm (a * b) = U.symm a * U.symm b := U.injective (by simp [h])
  obtain ⟨T₂, F₂, V, h3, h4, h5, h6⟩ := IsRelative.exists_isCovered (F₁' := F₀) (F₁ := F')
    (F := F₁') (j := g.symm) (C := g ⁻¹' (p.outer C)) (by
      rwa [← preimage_comp, show g ∘ g.symm = id from funext hgs, preimage_id]) hg' hg h2.symm h1
    (fun y => hm fun a b => by simp [hm (p.isBundleMap.map_mul _), p₁.isBundleMap.map_mul, hmul])
      ((p.isClosed_outer hC).preimage (continuousOn_univ.1 (hg ▸ g.continuousOn)))
  have h7 := (h3.isIdentification_frame.isPositive.trans h2).trans
    h.isIdentification_frame.symm.isPositive
  rw [OpenPartialHomeomorph.refl_trans, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.trans_refl] at h7
  refine ⟨T₂, F₂, _, h3.mono ?_, h7, h4.symm, fun x => hm (h5 _), fun k t y ht => ?_⟩
  · rintro y (hy | hy)
    · refine .inl ((congrArg (· ∈ C) (hjg y)).mpr (hCC _ ?_ hy))
      exact hs ▸ p₁.target_eq ▸ j₁.map_source (p₁.source_eq ▸ mem_univ y)
    · have h7 : y ∈ j₁ ⁻¹' K₁ := closure_minimal (iUnion_subset fun i z hz => by
        obtain ⟨x, hx, rfl⟩ := (W₁'.endAt (.inr i)).map.image_source_eq_target.superset hz
        exact p₁.apply_inr_mem i x ((((W₁'.endAt (.inr i)).mem_source_map x).1 hx).trans_eq
          (one_mul x.1))) (p₁.isClosed.preimage p₁.continuous) hy
      refine .inr (subset_closure (hK _ h7 ?_ _ (hjg y)))
      exact hs ▸ p₁.target_eq ▸ j₁.map_source (p₁.source_eq ▸ mem_univ y)
  · set x := (W₁'.endAt (.inl k)).map (t, y)
    have h7 : j₁ x = (W₁.endAt k).map (t, y) := p₁.apply_inl k (t, y) ht
    have h8 : j (g x) = (W.endAt k).map (t, y) := by rw [hjg, h7, (hj k t y ht).1]
    have h9 : g x = (W'.endAt (.inl k)).map (t, y) := j.injOn (p.source_eq ▸ mem_univ _)
      (p.source_eq ▸ mem_univ _) (h8.trans (p.apply_inl k (t, y) ht).symm)
    have h10 : g.symm (g x) = x := g.left_inv (hg ▸ mem_univ x)
    have h11 : V (g x) = (((p₁.turn (g.symm (g x))).trans (U (j₁ (g.symm (g x))))).trans
        (p.turn (g (g.symm (g x)))).symm).symm := h6 (g x) (by
      rw [mem_preimage, h10]
      refine .inl ((congrArg (· ∈ C) h8).mpr (hWC _ ?_))
      exact ht.trans_eq (W.time_map k (p := (t, y)) ht).symm)
    have h12 : p₁.turn x = .refl ℝ ℍ[ℝ] := p₁.turn_map_inl ht y
    have h13 : p.turn (g x) = .refl ℝ ℍ[ℝ] := h9 ▸ p.turn_map_inl ht y
    refine ⟨h9, ?_⟩
    show (V (g x)).symm = _
    rw [h11, h10, h12, h13, h7, (hj k t y ht).2]
    rfl

end FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture
