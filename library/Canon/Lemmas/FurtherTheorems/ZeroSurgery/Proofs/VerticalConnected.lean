/-
A vertical sheet over a connected curve is connected.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.SutureWinding
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.VerticalSheet

/-!
# A vertical sheet over a connected curve

The flattening of `R₊` has intervals as fibres, so the part of `R₊` over a connected curve is
connected.  The sheet is the product of this part with an interval.  In the two parts of the edge it
leaves copies of this part with segments across the annuli attached to them.

## Main results

* `FurtherTheorems.ZeroSurgery.isConnected_flatten_preimage`
* `FurtherTheorems.ZeroSurgery.isConnected_vertical`
-/

noncomputable section

open Set Filter Function Topology Sutured Sutured.SuturedManifold Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {E : M ≃ₜ γ.rPlus × HeightInterval}
  {ψ : (𝓡∂ 3).boundary M ≃ₜ (𝓡∂ 3).boundary M}
  {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M} {O : Set M}
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] {o₀ : Manifold.Orientation (𝓡 3) X} {P : Piece X} {e : M → X}
  {g α : X → ℂ}

/-- The positions beyond one that are flattened to a given position form an interval. -/
theorem isConnected_flattenPos_fibre {t : ℝ} (ht : 0 ≤ t) :
    IsConnected {s | 1 ≤ s ∧ flattenPos s = t} := by
  refine ⟨?_, OrdConnected.isPreconnected ⟨fun a ha b hb u hu => ⟨ha.1.trans hu.1, ?_⟩⟩⟩
  · have h1 : (1 : ℝ) ≤ max t 6 := le_max_of_le_right (by norm_num)
    have h6 : flattenPos (max t 6) = max t 6 :=
      flattenPos_of_ge ((le_max_right t 6).trans (le_abs_self _))
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc h1 contDiff_flattenPos.continuous.continuousOn
      (show t ∈ Icc (flattenPos 1) (flattenPos (max t 6)) by
        rw [h6, flattenPos_of_le (by norm_num)]
        exact ⟨ht, le_max_left _ _⟩)
    exact ⟨s, hs.1, he⟩
  · exact le_antisymm ((monotone_flattenPos hu.2).trans_eq hb.2)
      (ha.2.symm.trans_le (monotone_flattenPos hu.1))

/-- The part of the top that is flattened into a connected curve is connected. -/
theorem isConnected_flatten_preimage (hc : γ.IsSideCopy o₀ P.height P.sign e) (hg : Continuous g)
    (hgc : IsConnected {x ∈ P.rPlus | g x = 1}) :
    IsConnected {p : γ.rPlus | g (e (flatten γ (γ.rPlusToBoundary p))) = 1} := by
  have : CompactSpace γ.rPlus := isCompact_iff_compactSpace.1 γ.isClosed_rPlus.isCompact
  have hb : ∀ y : (𝓡∂ 3).boundary M, P.height (e y) = 0 := fun y =>
    hc.image_boundary.subset (mem_image_of_mem e y.2)
  obtain ⟨δ, ⟨hδ, -⟩, -, hP, hm⟩ := hc.exists_width
  have hfl : Continuous (flatten γ) := (γ.continuous_collarLift (Y := Unit)
    (G := fun _ => flattenPos) (contDiff_flattenPos.continuous.comp continuous_snd) (K := 6)
    fun _ _ => flattenPos_of_ge).comp (Continuous.prodMk_right ())
  have hf0 : ∀ t, 1 ≤ t → 0 ≤ flattenPos t := fun t ht => by
    rw [← flattenPos_of_le (t := 1) (by norm_num)]
    exact monotone_flattenPos ht
  have hmem : ∀ p : γ.rPlus, e (flatten γ (γ.rPlusToBoundary p)) ∈ P.rPlus := fun p => by
    refine ⟨hb _, ?_⟩
    by_cases h : ∃ i, γ.rPlusToBoundary p ∈ range (γ.collarToBoundary i)
    · obtain ⟨i, ⟨z, t⟩, h⟩ := h
      rw [← h, flatten, γ.collarLift_apply]
      exact (sign_collar_nonneg_iff hc i z _).2 (hf0 t ((γ.collarToBoundary_mem_rPlus_iff i z t).1
        (by rw [h]; exact p.2)))
    · push Not at h
      rw [flatten, γ.collarLift_of_notMem _ h]
      exact hδ.le.trans (hP _ p.2)
  let f : γ.rPlus → P.rPlus := fun p => ⟨_, hmem p⟩
  have hf : Continuous f := (hc.contMDiff.continuous.comp (continuous_subtype_val.comp
    (hfl.comp γ.continuous_rPlusToBoundary))).subtype_mk _
  have hfib : ∀ x : P.rPlus, IsConnected (f ⁻¹' {x}) := by
    intro x
    obtain ⟨y, hy⟩ : ∃ y : (𝓡∂ 3).boundary M, e y = x := by
      obtain ⟨q, hq, h⟩ := hc.image_boundary.superset x.2.1
      exact ⟨⟨q, hq⟩, h⟩
    have hiff : ∀ p : γ.rPlus, f p = x ↔ flatten γ (γ.rPlusToBoundary p) = y := fun p => by
      rw [Subtype.ext_iff, ← hy]
      exact hc.isEmbedding.injective.eq_iff.trans Subtype.ext_iff.symm
    by_cases h : ∃ i, y ∈ range (γ.collarToBoundary i)
    · obtain ⟨i, ⟨z, t⟩, rfl⟩ := h
      have ht : 0 ≤ t := (sign_collar_nonneg_iff hc i z t).1 (by rw [hy]; exact x.2.2)
      have he : Subtype.val '' (f ⁻¹' {x}) =
          (fun s => (γ.collarToBoundary i (z, s) : M)) '' {s | 1 ≤ s ∧ flattenPos s = t} := by
        ext q
        constructor
        · rintro ⟨p, hp, rfl⟩
          have hp' := (hiff p).1 hp
          by_cases h : ∃ j, γ.rPlusToBoundary p ∈ range (γ.collarToBoundary j)
          · obtain ⟨j, ⟨w, s⟩, h⟩ := h
            rw [← h, flatten, γ.collarLift_apply] at hp'
            obtain ⟨rfl, h2⟩ := γ.eq_of_collarToBoundary_eq hp'
            obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2
            refine ⟨s, ⟨(γ.collarToBoundary_mem_rPlus_iff j w s).1 (by rw [h]; exact p.2), rfl⟩,
              congrArg Subtype.val h⟩
          · push Not at h
            rw [flatten, γ.collarLift_of_notMem _ h] at hp'
            exact absurd ⟨_, hp'.symm⟩ (h i)
        · rintro ⟨s, ⟨h1, rfl⟩, rfl⟩
          refine ⟨⟨_, (γ.collarToBoundary_mem_rPlus_iff i z s).2 h1⟩, (hiff _).2 ?_, rfl⟩
          exact γ.collarLift_apply flattenPos i z s
      have hcon := (isConnected_flattenPos_fibre ht).image
        (fun s => (γ.collarToBoundary i (z, s) : M)) (continuous_subtype_val.comp
          ((γ.contMDiff_collarToBoundary i).continuous.comp
            (Continuous.prodMk_right z))).continuousOn
      rw [← he] at hcon
      exact ⟨hcon.nonempty.of_image,
        IsInducing.subtypeVal.isPreconnected_image.1 hcon.isPreconnected⟩
    · push Not at h
      have hyP : (y : M) ∈ γ.rPlus := by
        rcases γ.boundary_eq.subset y.2 with ((h1 | h1) | h1) | h1
        · exact h1
        · have h2 := x.2.2
          rw [← hy] at h2
          linarith [hm _ h1]
        · exact absurd h1 (hc.tori_eq ▸ notMem_empty _)
        · obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h1
          exact absurd ⟨p, Subtype.ext hp⟩ (h i)
      have he : f ⁻¹' {x} = {⟨y, hyP⟩} := by
        ext p
        refine (hiff p).trans ⟨fun hp => ?_, ?_⟩
        · by_cases h' : ∃ j, γ.rPlusToBoundary p ∈ range (γ.collarToBoundary j)
          · obtain ⟨j, ⟨w, s⟩, h'⟩ := h'
            rw [← h', flatten, γ.collarLift_apply] at hp
            exact absurd ⟨_, hp⟩ (h j)
          · push Not at h'
            rw [flatten, γ.collarLift_of_notMem _ h'] at hp
            exact mem_singleton_iff.2
              (Subtype.ext (congrArg (fun u : (𝓡∂ 3).boundary M => (u : M)) hp))
        · rintro rfl
          exact γ.collarLift_of_notMem _ h
      rw [he]
      exact isConnected_singleton
  have hD : IsClosed {x : P.rPlus | g x = 1} :=
    isClosed_eq (hg.comp continuous_subtype_val) continuous_const
  have hDc : IsConnected {x : P.rPlus | g x = 1} := by
    have he : Subtype.val '' {x : P.rPlus | g x = 1} = {x ∈ P.rPlus | g x = 1} := by
      ext x
      exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩, fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
    rw [← he] at hgc
    exact ⟨hgc.nonempty.of_image, IsInducing.subtypeVal.isPreconnected_image.1 hgc.isPreconnected⟩
  exact (hf.isClosedMap.isQuotientMap hf fun x =>
    (hfib x).nonempty).isCoinducing.isConnected_preimage_of_isClosed hfib hD hDc

/-- A connected set with connected sets attached to it that meet it is connected. -/
theorem isConnected_of_forall_attached {Y : Type*} [TopologicalSpace Y] {S T : Set Y}
    (hS : IsConnected S) (hST : S ⊆ T)
    (h : ∀ y ∈ T, y ∉ S → ∃ L ⊆ T, y ∈ L ∧ (S ∩ L).Nonempty ∧ IsPreconnected L) :
    IsConnected T := by
  obtain ⟨x, hx⟩ := hS.nonempty
  refine ⟨⟨x, hST hx⟩, isPreconnected_of_forall x fun y hy => ?_⟩
  by_cases hyS : y ∈ S
  · exact ⟨S, hST, hx, hyS, hS.isPreconnected⟩
  · obtain ⟨L, hLT, hyL, ⟨z, hzS, hzL⟩, hL⟩ := h y hy hyS
    exact ⟨S ∪ L, union_subset hST hLT, Or.inl hx, Or.inr hyL,
      hS.isPreconnected.union z hzS hzL hL⟩

/-- **The sheet and its rim in the two parts of the edge are connected** if the curve is. -/
theorem isConnected_vertical (hc : γ.IsSideCopy o₀ P.height P.sign e)
    (hE : γ.IsSmoothProduct E ψ c O) (hg : Continuous g)
    (hgc : IsConnected {x ∈ P.rPlus | g x = 1}) (hαe : ∀ q, α (e q) = g (e (vertical γ E q))) :
    IsConnected (P.sheet α) ∧ IsConnected (P.rim α ∩ P.rPlus) ∧
      IsConnected (P.rim α ∩ P.rMinus) := by
  have hC := isConnected_flatten_preimage hc hg hgc
  set C := {p : γ.rPlus | g (e (flatten γ (γ.rPlusToBoundary p))) = 1}
  obtain ⟨δ, ⟨hδ, -⟩, hA, hP, hm⟩ := hc.exists_width
  have hec : Continuous e := hc.contMDiff.continuous
  have hb : ∀ y : (𝓡∂ 3).boundary M, P.height (e y) = 0 := fun y =>
    hc.image_boundary.subset (mem_image_of_mem e y.2)
  -- the points across the annuli
  have hband : ∀ i z t, |t| ≤ 1 → vertical γ E (γ.collarToBoundary i (z, t)) =
      γ.collarToBoundary i (z, 0) := fun i z t ht => by
    rw [vertical, hE.proj_boundary, γ.cornerProj_band 0 i z (ht.trans_lt (by norm_num)),
      cornerPos_zero, max_eq_right ht, flatten, γ.collarLift_apply,
      flattenPos_of_le (by norm_num)]
  have hC1 : ∀ i z, g (e (γ.collarToBoundary i (z, 0))) = 1 →
      (⟨γ.collarToBoundary i (z, 1), (γ.collarToBoundary_mem_rPlus_iff i z 1).2 le_rfl⟩ :
        γ.rPlus) ∈ C := fun i z h => by
    show g (e (flatten γ (γ.collarToBoundary i (z, 1)))) = 1
    rw [flatten, γ.collarLift_apply, flattenPos_of_le (by norm_num), h]
  refine ⟨?_, ?_, ?_⟩
  · -- the sheet
    have he : P.sheet α = (e ∘ E.symm) '' (C ×ˢ univ) := by
      ext x
      constructor
      · rintro ⟨hx, h1⟩
        obtain ⟨q, rfl⟩ := hc.range_eq.superset hx
        exact ⟨E q, ⟨(hαe q).symm.trans h1, trivial⟩, congrArg e (E.symm_apply_apply q)⟩
      · rintro ⟨p, ⟨hp, -⟩, rfl⟩
        refine ⟨hc.range_eq.subset (mem_range_self _), (hαe _).trans ?_⟩
        rw [vertical, E.apply_symm_apply]
        exact hp
    rw [he]
    have : ConnectedSpace HeightInterval :=
      isConnected_iff_connectedSpace.1 (isConnected_Icc (by norm_num))
    exact (hC.prod isConnected_univ).image _ (hec.comp E.symm.continuous).continuousOn
  · -- its rim in the upper part
    refine isConnected_of_forall_attached (S := (fun p : γ.rPlus => e p) '' C)
      (hC.image _ (hec.comp continuous_subtype_val).continuousOn) ?_ fun x hx hxS => ?_
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨⟨hb (γ.rPlusToBoundary p), (hαe _).trans ?_⟩, hb (γ.rPlusToBoundary p),
        hδ.le.trans (hP _ p.2)⟩
      rw [vertical, show (p : M) = γ.rPlusToBoundary p from rfl, hE.proj_rPlus p.2]
      exact hp
    · obtain ⟨q, hq, rfl⟩ := hc.image_boundary.superset hx.1.1
      have h1 : g (e (vertical γ E q)) = 1 := (hαe q).symm.trans hx.1.2
      rcases γ.boundary_eq.subset hq with ((h | h) | h) | h
      · refine absurd ⟨⟨q, h⟩, ?_, rfl⟩ hxS
        rw [vertical, hE.proj_rPlus (y := ⟨q, hq⟩) h] at h1
        exact h1
      · linarith [hm _ h, hx.2.2]
      · exact absurd h (hc.tori_eq ▸ notMem_empty _)
      · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 h
        have ht0 : 0 ≤ t := (sign_collar_nonneg_iff hc i z t).1 hx.2.2
        have hz : g (e (γ.collarToBoundary i (z, 0))) = 1 := by
          rw [← hband i z t (abs_le.2 ⟨ht.1.le, ht.2.le⟩)]
          exact h1
        refine ⟨(fun s => e (γ.collarToBoundary i (z, s))) '' Icc 0 1, ?_,
          ⟨t, ⟨ht0, ht.2.le⟩, rfl⟩, ⟨_, ⟨_, hC1 i z hz, rfl⟩, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩,
          isPreconnected_Icc.image _ (hec.comp (continuous_subtype_val.comp
            ((γ.contMDiff_collarToBoundary i).continuous.comp
              (Continuous.prodMk_right z)))).continuousOn⟩
        rintro _ ⟨s, hs, rfl⟩
        refine ⟨⟨hb _, (hαe _).trans ?_⟩, hb _, (sign_collar_nonneg_iff hc i z s).2 hs.1⟩
        rw [hband i z s (abs_le.2 ⟨by linarith [hs.1], hs.2⟩), hz]
  · -- its rim in the lower part
    have hψ : ∀ p : γ.rPlus, vertical γ E (ψ (γ.rPlusToBoundary p)) =
        flatten γ (γ.rPlusToBoundary p) := fun p => by
      rw [vertical, hE.proj_rMinus ((hE.bottom_mem _).2 p.2), ψ.symm_apply_apply]
    refine isConnected_of_forall_attached
      (S := (fun p : γ.rPlus => e (ψ (γ.rPlusToBoundary p))) '' C)
      (hC.image _ (hec.comp (continuous_subtype_val.comp (ψ.continuous.comp
        γ.continuous_rPlusToBoundary))).continuousOn) ?_ fun x hx hxS => ?_
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨⟨hb _, (hαe _).trans ?_⟩, hb _, ?_⟩
      · rw [hψ]
        exact hp
      · linarith [hm _ ((hE.bottom_mem (γ.rPlusToBoundary p)).2 p.2)]
    · obtain ⟨q, hq, rfl⟩ := hc.image_boundary.superset hx.1.1
      have h1 : g (e (vertical γ E q)) = 1 := (hαe q).symm.trans hx.1.2
      rcases γ.boundary_eq.subset hq with ((h | h) | h) | h
      · linarith [hP _ h, hx.2.2]
      · have hu : (ψ.symm ⟨q, hq⟩ : M) ∈ γ.rPlus := by
          rw [← hE.bottom_mem, ψ.apply_symm_apply]
          exact h
        refine absurd ⟨⟨_, hu⟩, ?_, ?_⟩ hxS
        · rw [vertical, hE.proj_rMinus (y := ⟨q, hq⟩) h] at h1
          exact h1
        · exact congrArg (fun u : (𝓡∂ 3).boundary M => e u) (ψ.apply_symm_apply ⟨q, hq⟩)
      · exact absurd h (hc.tori_eq ▸ notMem_empty _)
      · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 h
        have hs0 : ∀ s ∈ Icc (-1 : ℝ) 1, P.sign (e (γ.collarToBoundary i (z, s))) = δ * s :=
          fun s hs => hA i z s hs
        have ht0 : t ≤ 0 := by
          by_contra h'
          have h2 := hx.2.2
          rw [show P.sign (e (γ.collar i (z, t))) = δ * t from hA i z t ⟨ht.1.le, ht.2.le⟩] at h2
          nlinarith
        have hz : g (e (γ.collarToBoundary i (z, 0))) = 1 := by
          rw [← hband i z t (abs_le.2 ⟨ht.1.le, ht.2.le⟩)]
          exact h1
        refine ⟨(fun s => e (γ.collarToBoundary i (z, s))) '' Icc (-1) 0, ?_,
          ⟨t, ⟨ht.1.le, ht0⟩, rfl⟩, ⟨_, ⟨_, hC1 i z hz, rfl⟩, -1, ⟨le_rfl, by norm_num⟩, ?_⟩,
          isPreconnected_Icc.image _ (hec.comp (continuous_subtype_val.comp
            ((γ.contMDiff_collarToBoundary i).continuous.comp
              (Continuous.prodMk_right z)))).continuousOn⟩
        · rintro _ ⟨s, hs, rfl⟩
          refine ⟨⟨hb _, (hαe _).trans ?_⟩, hb _, ?_⟩
          · rw [hband i z s (abs_le.2 ⟨hs.1, by linarith [hs.2]⟩), hz]
          · rw [hs0 s ⟨hs.1, by linarith [hs.2]⟩]
            exact mul_nonpos_of_nonneg_of_nonpos hδ.le hs.2
        · exact congrArg (fun u : (𝓡∂ 3).boundary M => e u)
            (hE.bottom_band i z 1 le_rfl (by norm_num)).symm

end FurtherTheorems.ZeroSurgery

end
