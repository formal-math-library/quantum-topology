/-
The signs of a character on inner pairs with one first family.
-/
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.Jumps
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.PairRule
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.CharacterDegrees
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.Moves
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.LowerRule

/-!
# The numbers of a character on inner pairs

On the diagrams that realise inner pairs with one first family the domains of a map to the circle
have the same jumps across this family.  So the signs that a character gives to the domains of all
these pairs come from one number for each circle of the family.

## Main results

* `FurtherNotions.SuturedTransfer.exists_pairDegrees`: the numbers.
-/

open Set Filter Function HeegaardFloer FloerAnalysis FarFloer.Sutured FarFloer.Sutured.Nodes
open Manifold3 (circleSet IsPeriodicDomain)
open _root_.Sutured (SuturedManifold BalancedDiagram)
open FarFloer.Based (cappedDiagram)
open FarFloer.Based.Isotopy (withCircles)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D E E' : BalancedDiagram γ} {K : Set D.Surface} {C : D.Capping K}
  {hs : 0 < D.size} {p q : CirclePair (cappedDiagram C hs)}

/-- A part of the surface of a diagram that lies in the manifold as a part of the capped surface
does, read there. -/
theorem mem_iff_map_mem {A : Set E.Surface} {B : Set C.Closed} (hB : B ⊆ C.map.target)
    (h : E.inclusion '' A = D.inclusion '' (C.map.symm '' B)) {x : E.Surface} {z : D.Surface}
    (hz : z ∈ C.map.source) (hxz : D.inclusion z = E.inclusion x) : x ∈ A ↔ C.map z ∈ B := by
  rw [← E.isEmbedding.injective.mem_set_image, h, ← hxz, D.isEmbedding.injective.mem_set_image]
  refine ⟨?_, fun h => ⟨_, h, C.map.left_inv hz⟩⟩
  rintro ⟨b, hb, rfl⟩
  rwa [C.map.right_inv (hB hb)]

/-- **The jumps of the domains of a map** across one circle of the first family, on a pair and on
the realisation of another pair with this family, agree up to sign. -/
theorem eq_or_eq_neg_of_jumps (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p)
    (hE : IsRealisedBy p E) (hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ q)
    (h1 : q.1 = p.1) (hE' : IsRealisedBy q E') {η : C(OnePoint ((𝓡∂ 3).interior M), Circle)}
    {P : E.Surface → ℤ} {P' : E'.Surface → ℤ} (hP : IsMapDomain E η P) (hP' : IsMapDomain E' η P')
    {F : C.Closed → ℤ} (hF : ∀ y ∈ offCurves (range ∘ q.1) (range ∘ q.2),
      F y = C.extend (extend E'.inclusion P' 0 ∘ D.inclusion) y)
    (hFc : ∀ y ∉ circleSet q.1 ∪ circleSet q.2, ∀ᶠ z in 𝓝 y, F z = F y)
    {e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface} (he : ∀ x, D.inclusion (e x) = E.inclusion x)
    {i : Fin E.size} {j : Fin D.size} (hij : range (readMap C e ∘ E.lower i) = range (p.1 j))
    {v a : ℤ} (hv : ∀ s, q.1 j (Circle.exp s) ∉ circleSet q.2 → HasJump F (q.1 j) s v)
    (ha : ∀ s, E.lower i (Circle.exp s) ∉ circleSet E.upper → HasJump P (E.lower i) s a) :
    a = v ∨ a = -v := by
  have hpc := (withCircles hp.lower hp.upper hp.crosses).isCurveFamily_lower
  have hpu := (withCircles hp.lower hp.upper hp.crosses).isCurveFamily_upper
  have hqc := (withCircles hq.lower hq.upper hq.crosses).isCurveFamily_lower
  have hqu := (withCircles hq.lower hq.upper hq.crosses).isCurveFamily_upper
  set ι := readMap C e with hι
  obtain ⟨hsub, -⟩ := exists_index_readMap (e := e) hp.subset_target.1 hp.lower.isSmoothEmbedding
    hp.lower.disjoint E.lower_isSmoothEmbedding E.lower_pairwise_disjoint
    (eq_readMap_symm he hE.lower)
  -- a point of the circle off both second families
  have hcross : CurveFamily.Crosses p.1 q.2 := by
    rw [← h1]
    exact hq.crosses
  obtain ⟨s', hs'⟩ : ∃ s', p.1 j (Circle.exp s') ∉ circleSet p.2 ∪ circleSet q.2 :=
    exists_exp_notMem hpc hpu hqu hp.crosses hcross j
  obtain ⟨t, ht⟩ : p.1 j (Circle.exp s') ∈ range (ι ∘ E.lower i) := hij ▸ mem_range_self _
  obtain ⟨s, rfl⟩ := Circle.exp_surjective t
  set x := E.lower i (Circle.exp s) with hx
  have hxs : x ∈ ι.source := (hsub i).1 (mem_range_self _)
  -- the identification of the two realisations
  obtain ⟨e₁, -, he₁⟩ := BalancedDiagram.exists_diffeomorph_of_range_eq E E'
    (hE'.range_inclusion.trans hE.range_inclusion.symm)
  have hl₁ : e₁ '' circleSet E.lower = circleSet E'.lower :=
    E'.isEmbedding.injective.image_injective (by
      rw [image_image, hE'.lower, h1, ← hE.lower]
      exact image_congr fun z _ => he₁ z)
  have hlow : ∀ {z}, z ∈ ι.source → (z ∈ circleSet E.lower ↔ ι z ∈ circleSet p.1) := fun hz =>
    mem_iff_map_mem hp.subset_target.1 hE.lower hz.2 (he _)
  have hupp : ∀ {z}, z ∈ ι.source → (z ∈ circleSet E.upper ↔ ι z ∈ circleSet p.2) := fun hz =>
    mem_iff_map_mem hp.subset_target.2 hE.upper hz.2 (he _)
  have hupp' : ∀ {z}, z ∈ ι.source → (e₁ z ∈ circleSet E'.upper ↔ ι z ∈ circleSet q.2) := fun hz =>
    mem_iff_map_mem hq.subset_target.2 hE'.upper hz.2 ((he _).trans (he₁ _).symm)
  -- the domain read back
  have hFι : ∀ {z}, z ∈ ι.source → z ∉ circleSet E.lower → e₁ z ∉ circleSet E'.upper →
      F (ι z) = P' (e₁ z) := fun {z} hz hzl hzu => by
    have hoff : ι z ∈ offCurves (range ∘ q.1) (range ∘ q.2) := by
      rw [hlow hz, ← h1] at hzl
      rw [hupp' hz] at hzu
      exact not_or.2 ⟨hzl, hzu⟩
    rw [hF _ hoff]
    refine (C.extend_map _ hz.2).trans ?_
    rw [comp_apply]
    exact (congrArg _ ((he z).trans (he₁ z).symm)).trans
      (E'.isEmbedding.injective.extend_apply P' 0 (e₁ z))
  -- the two domains differ by a locally constant function near the point
  obtain ⟨θ, hθ, hη, hPd⟩ := hP
  obtain ⟨θ', hθ', hη', hPd'⟩ := hP'
  obtain rfl : θ' = θ := ContinuousMap.ext fun m => by
    by_cases hm : m ∈ (𝓡∂ 3).interior M
    · exact (hη' ⟨m, hm⟩).trans (hη ⟨m, hm⟩).symm
    · rw [← (𝓡∂ 3).compl_boundary, notMem_compl_iff] at hm
      rw [hθ m hm, hθ' m hm]
  obtain ⟨k, hk, hPk⟩ := hPd.exists_sub hPd' e₁.toHomeomorph he₁ hl₁
  have hup : x ∉ circleSet E.upper := fun h => hs' (Or.inl (ht ▸ (hupp hxs).1 h))
  have hup' : e₁ x ∉ circleSet E'.upper := fun h => hs' (Or.inr (ht ▸ (hupp' hxs).1 h))
  have hjump : HasJump (F ∘ ι) (E.lower i) s a := by
    have hclosed : ∀ A : BalancedDiagram γ, IsClosed (circleSet A.upper) := fun A =>
      isClosed_iUnion_of_finite A.isCurveFamily_upper.isClosed_range
    have hside := eventually_sidePoint_notMem E.isCurveFamily_lower
      ((hclosed E).union ((hclosed E').preimage e₁.continuous)) (i := i) (s := s)
      (not_or.2 ⟨hup, hup'⟩)
    have ht₀ := tendsto_sidePoint (E.lower i) s
    have ht₁ := ht₀.comp (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero)
    have hnear : ∀ᶠ z in 𝓝 x, z ∈ ι.source ∧ k z = k x :=
      (ι.open_source.eventually_mem hxs).and (hk x (not_or.2 ⟨hup, hup'⟩))
    have hval : ∀ {z}, z ∉ circleSet E.lower ∪ (circleSet E.upper ∪ e₁ ⁻¹' circleSet E'.upper) →
        z ∈ ι.source ∧ k z = k x → F (ι z) = P z + k x := fun {z} hz hzk => by
      obtain ⟨hzl, hzu⟩ := not_or.1 hz
      obtain ⟨hzu, hzu'⟩ := not_or.1 hzu
      rw [hFι hzk.1 hzl hzu', ← hzk.2]
      exact hPk z (not_or.2 ⟨not_or.2 ⟨hzl, hzu⟩, hzu'⟩)
    filter_upwards [ha s hup, hside, (ht₀.mono_left nhdsWithin_le_nhds).eventually hnear,
      (ht₁.mono_left nhdsWithin_le_nhds).eventually hnear] with r h₁ h₂ h₃ h₄
    rw [comp_apply, comp_apply, hval h₂.1 h₃, hval h₂.2 h₄]
    omega
  refine (hasJump_comp_or_neg contMDiffOn_readMap.1 contMDiffOn_readMap.2
    (E.lower_isSmoothEmbedding i) (hsub i).2 (hp.lower.isSmoothEmbedding j) hij.symm hxs ht ?_
    (h1 ▸ hv s' fun h => hs' (Or.inr (h1 ▸ h)))).imp hjump.unique hjump.unique
  -- near the point only this circle of the pair is present
  have hrest : IsClosed ((⋃ k ∈ {k | k ≠ j}, range (p.1 k)) ∪ circleSet q.2) :=
    ((Set.toFinite _).isClosed_biUnion fun k _ => hpc.isClosed_range k).union
      (isClosed_iUnion_of_finite hqu.isClosed_range)
  have hoff : p.1 j (Circle.exp s') ∉ ⋃ k ∈ {k | k ≠ j}, range (p.1 k) := fun h => by
    obtain ⟨k, hkj, hk⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (hp.lower.disjoint hkj) hk (mem_range_self _)
  filter_upwards [hrest.isOpen_compl.eventually_mem (not_or.2 ⟨hoff, fun h => hs' (Or.inr h)⟩)]
    with y hy hyj
  refine hFc y (not_or.2 ⟨fun h => ?_, fun h => hy (Or.inr h)⟩)
  rw [h1] at h
  obtain ⟨k, hk⟩ := mem_iUnion.1 h
  by_cases hkj : k = j
  · exact hyj (hkj ▸ hk)
  · exact hy (Or.inl (mem_iUnion₂.2 ⟨k, hkj, hk⟩))

/-- **The numbers of a character on inner pairs**: one for each circle of the first family. -/
theorem exists_pairDegrees (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p)
    (hE : IsRealisedBy p E) (χ : Character M) :
    ∃ n : Fin D.size → ℤ, ∀ {q : CirclePair (cappedDiagram C hs)}
      (hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ q), q.1 = p.1 →
      ∀ {F : C.Closed → ℤ} {b : Set C.Closed} {ε ε' : ℤˣ},
        IsPeriodicDomain univ (circleSet q.1) (circleSet q.2) b F → pairRule hq χ F ε →
          lowerRule (withCircles hq.lower hq.upper hq.crosses) n F ε' → ε = ε' := by
  obtain ⟨n, hn⟩ := exists_characterDegrees E χ
  obtain ⟨e, -, he⟩ := BalancedDiagram.exists_diffeomorph_of_range_eq E D hE.range_inclusion.symm
  obtain ⟨-, π, hπ⟩ := exists_index_readMap (e := e) hp.subset_target.1 hp.lower.isSmoothEmbedding
    hp.lower.disjoint E.lower_isSmoothEmbedding E.lower_pairwise_disjoint
    (eq_readMap_symm he hE.lower)
  refine ⟨n ∘ π.symm, fun {q} hq h1 F b ε ε' hFp ⟨E', P', hE', ⟨η, hη, hε⟩, hF⟩ ⟨v, hv, hε'⟩ => ?_⟩
  obtain ⟨P, hP⟩ := exists_isMapDomain E η
  obtain ⟨θ, -, -, hPθ⟩ := id hP
  obtain ⟨a, ha⟩ := hPθ.exists_jumps
  -- periodic domains are locally constant off the circles
  have hFc : ∀ y ∉ circleSet q.1 ∪ circleSet q.2, ∀ᶠ z in 𝓝 y, F z = F y := fun y hy => by
    have : LocallyConnectedSpace C.Closed := ChartedSpace.locallyConnectedSpace ℂ C.Closed
    have hopen : IsOpen (univ \ (circleSet q.1 ∪ circleSet q.2)) := isOpen_univ.sdiff
      ((isClosed_iUnion_of_finite (withCircles hq.lower hq.upper
        hq.crosses).isCurveFamily_lower.isClosed_range).union (isClosed_iUnion_of_finite
          (withCircles hq.lower hq.upper hq.crosses).isCurveFamily_upper.isClosed_range))
    filter_upwards [(hopen.connectedComponentIn (x := y)).mem_nhds
      (mem_connectedComponentIn ⟨mem_univ y, hy⟩)] with z hz
    exact hFp.1 y ⟨mem_univ y, hy⟩ z hz
  have key : ∀ i, a i = v (π i) ∨ a i = -v (π i) := fun i =>
    eq_or_eq_neg_of_jumps hp hE hq h1 hE' hP hη hF hFc he (hπ i) (hv (π i)) (ha i)
  -- the exponents have the same parity
  have hev : Even (∑ i, n i * a i - ∑ i, n i * v (π i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.even_sum _ fun i _ => ?_
    rcases key i with h | h
    · simp [h]
    · exact ⟨-(n i * v (π i)), by rw [h]; ring⟩
  have hsum : ∑ j, (n ∘ π.symm) j * v j = ∑ i, n i * v (π i) := by
    rw [← Equiv.sum_comp π]
    simp
  rw [hε, hε', hn η P a hP ha, hsum, ← sub_add_cancel (∑ i, n i * a i) (∑ i, n i * v (π i)),
    zpow_add, hev.neg_one_zpow, one_mul]

end FurtherNotions.SuturedTransfer

end
