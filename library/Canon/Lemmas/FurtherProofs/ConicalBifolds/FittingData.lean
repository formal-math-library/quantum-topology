/-
Radial data and local equations of a foam which fit to given bifolds.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.BifoldField
import Canon.Lemmas.FurtherProofs.ConicalBifolds.ConicalEquations
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FacetEquations
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamStrata
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FrameChange
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Germs
import Canon.Lemmas.FurtherProofs.ConicalBifolds.LiftedField
import Canon.Lemmas.FurtherProofs.ConicalBifolds.SeamEquations

/-!
# Data of a foam which fit to given bifolds

Let bifolds in normal coordinates be given near disjoint closed sets.  The seams of a foam have
radial data, and its facets have local equations, which near these sets belong to the bifolds.

## Main result

* `FoamBifolds.exists_isRadialData_isEquationSystem`
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb Manifold

noncomputable section

namespace FoamBifolds

variable {S S' Z : Set SpaceTime} {E E' : SpaceTime → SpaceTime}
  {G G' : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ} {ψ : SpaceTime → SpaceTime}
  {m : ℝ → Fin 3 → Space} {z : SpaceTime}

/-- Tangent vectors are only seen near the point. -/
private theorem IsTangentAt.congr {v : SpaceTime} (h : IsTangentAt S z v)
    (hS : ∀ᶠ p in 𝓝 z, p ∈ S' ↔ p ∈ S) : IsTangentAt S' z v := fun g hg h0 =>
  h g hg (by filter_upwards [hS, h0] with p h1 h2 h3 using h2 (h1.2 h3))

/-- Points of a seam are only seen near the point. -/
private theorem IsSeamAt.congr (h : IsSeamAt S Z z) (hS : ∀ᶠ p in 𝓝 z, p ∈ S' ↔ p ∈ S) :
    IsSeamAt S' Z z := by
  obtain ⟨κ, d, h0, hd, hd', hκ, h⟩ := h
  refine ⟨κ, d, h0, hd, hd', hκ, ?_⟩
  filter_upwards [h, hS] with p h1 h2 using ⟨h2.trans h1.1, h1.2⟩

/-- Radial data are only seen near the point. -/
private theorem IsRadialData.congr_set (h : IsRadialData S Z E G z)
    (hS : ∀ᶠ p in 𝓝 z, p ∈ S' ↔ p ∈ S) : IsRadialData S' Z E G z := by
  refine ⟨h.smooth, h.eq_zero, ?_, h.inner⟩
  filter_upwards [h.isTangentAt, hS.eventually_nhds] with p h1 h2 h3
  exact (h1 (h2.self_of_nhds.1 h3)).congr h2

/-- Coordinates along a seam are only seen near the point. -/
private theorem IsNormalFrame.congr (h : IsNormalFrame S Z E G ψ m)
    (hS : ∀ᶠ p in 𝓝 (ψ 0), p ∈ S' ↔ p ∈ S) (hE : ∀ᶠ p in 𝓝 (ψ 0), E' p = E p ∧ G' p = G p) :
    IsNormalFrame S' Z E' G' ψ m := by
  have hψ := h.isLocalDiffeomorphAt.contMDiffAt.continuousAt
  have hs : Tendsto (fun s : ℝ => (s, (0 : Space))) (𝓝 0) (𝓝 0) :=
    (Continuous.prodMk_left (0 : Space)).tendsto' _ _ rfl
  refine ⟨⟨h.isLocalDiffeomorphAt, h.directions, ?_⟩, ?_, ?_⟩
  · filter_upwards [h.mem_iff, hψ.eventually hS] with q h1 h2 using ⟨h2.trans h1.1, h1.2⟩
  · filter_upwards [h.radial, hψ.eventually hE] with q h1 h2 using h2.1.trans h1
  · filter_upwards [h.inner, hs.eventually (hψ.eventually hE)] with s h1 h2 v w
    rw [h2.2, h1]

/-- Maps on disjoint sets are parts of one map. -/
private theorem exists_eqOn {J X Y : Type*} [Nonempty Y] {Ω : J → Set X}
    (hΩ : Pairwise fun i j => Disjoint (Ω i) (Ω j)) (F : J → X → Y) :
    ∃ F₀ : X → Y, ∀ j, EqOn F₀ (F j) (Ω j) := by
  classical
  refine ⟨fun p => if h : ∃ j, p ∈ Ω j then F h.choose p else Classical.arbitrary _,
    fun j p hp => ?_⟩
  have h : ∃ j, p ∈ Ω j := ⟨j, hp⟩
  have h1 : h.choose = j := by_contra fun h2 => disjoint_left.1 (hΩ h2) h.choose_spec hp
  simp only [dif_pos h, h1]

/-- **Radial data and equations of a foam** which fit to given bifolds. -/
theorem exists_isRadialData_isEquationSystem {J : Type} [Finite J] {S' C : J → Set SpaceTime}
    (B : ∀ j, BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime (S' j)) (hS : IsClosed S) (hZ : IsClosed Z)
    (hf : ∀ p ∈ S, p ∉ Z → IsSurfaceAt S p) (hC : ∀ j, IsClosed (C j))
    (hd : Pairwise fun i j => Disjoint (C i) (C j))
    (hS' : ∀ j, ∀ p ∈ C j, ∀ᶠ q in 𝓝 p, q ∈ S' j ↔ q ∈ S) {R : Set SpaceTime} (hR : IsCompact R)
    (hRC : S \ ⋃ j, C j ⊆ R)
    (hB : ∀ j, ∀ p ∈ C j ∩ R, ∀ᶠ q in 𝓝 p, q ∈ S → (B j).IsConicalAt q)
    (hs : ∀ p ∈ R, ∀ᶠ q in 𝓝 p, q ∈ Z → IsSeamAt S Z q) :
    ∃ (E : SpaceTime → SpaceTime) (G : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ) (ι : Type)
      (U : ι → Set SpaceTime) (f : ι → SpaceTime → ℂ), IsEquationSystem 𝓘(ℝ, SpaceTime) S U f ∧
        (∀ i, Disjoint (U i) Z) ∧ (S ∩ R) \ Z ⊆ ⋃ i, U i ∧ (∀ z ∈ Z ∩ R, IsRadialData S Z E G z) ∧
        (∀ ψ m, ψ 0 ∈ Z ∩ R → IsNormalFrame S Z E G ψ m →
          ∀ᶠ q in 𝓝 0, q.2 ≠ 0 → IsCoverAt S U f (seamChart ψ m) q) ∧
        ∀ j, ∀ p ∈ C j, ∀ᶠ q in 𝓝 p, q ∈ R →
          (∀ ψ m, ψ 0 = q → q ∈ Z → IsNormalFrame S Z E G ψ m → IsFoldedAt (B j) ψ m) ∧
          ∀ i, ∀ x ∈ (B j).domain i, (B j).chart i x = q → IsCoverAt S U f ((B j).chart i) x := by
  -- neighbourhoods
  let H (j : J) : Set SpaceTime := {p | ∀ᶠ q in 𝓝 p, q ∈ S' j ↔ q ∈ S}
  let L (j : J) : Set SpaceTime := {p | ∀ᶠ q in 𝓝 p, q ∈ S → (B j).IsConicalAt q}
  have hH (j) : IsOpen (H j) := isOpen_setOfPred_eventually_nhds
  have hL (j) : IsOpen (L j) := isOpen_setOfPred_eventually_nhds
  obtain ⟨K, hK, hRK, hKF⟩ := exists_compact_between hR
    ((isOpen_setOfPred_eventually_nhds (p := fun q => q ∈ Z → IsSeamAt S Z q)).inter
      (isOpen_iInter_of_finite fun j => (hL j).union (hC j).isOpen_compl)) fun p hp =>
        ⟨hs p hp, mem_iInter.2 fun j => or_iff_not_imp_right.2 fun h => hB j p ⟨not_not.1 h, hp⟩⟩
  obtain ⟨K₀, hK₀, hRK₀, hK₀K⟩ := exists_compact_between hR isOpen_interior hRK
  have hΩ : ∃ Ω : J → Set SpaceTime, (∀ j, IsOpen (Ω j) ∧ C j ⊆ Ω j ∧ Ω j ⊆ H j ∩ (L j ∪ Kᶜ)) ∧
      Pairwise fun i j => Disjoint (Ω i) (Ω j) := by
    obtain ⟨Ω, hΩ, hΩd⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun j => 𝓝ˢ (C j))
      fun i j hij => disjoint_nhdsSet_nhdsSet (hC i) (hC j) (hd hij)
    refine ⟨fun j => interior (Ω j) ∩ (H j ∩ (L j ∪ Kᶜ)), fun j => ⟨isOpen_interior.inter
      ((hH j).inter ((hL j).union hK.isClosed.isOpen_compl)), fun p hp =>
        ⟨subset_interior_iff_mem_nhdsSet.2 (hΩ j) hp, hS' j p hp, or_iff_not_imp_right.2 fun h =>
          (mem_iInter.1 (hKF (not_not.1 h)).2 j).resolve_right fun h => h hp⟩, inter_subset_right⟩,
      fun i j hij => (hΩd hij).mono (inter_subset_left.trans interior_subset)
        (inter_subset_left.trans interior_subset)⟩
  obtain ⟨Ω, hΩ, hΩd⟩ := hΩ
  choose hΩo hCΩ hΩH using hΩ
  have hΩS (j p) (hp : p ∈ Ω j) : ∀ᶠ q in 𝓝 p, q ∈ S' j ↔ q ∈ S := (hΩH j hp).1
  have hΩB (j p) (hp : p ∈ Ω j) (hpK : p ∈ K) : ∀ᶠ q in 𝓝 p, q ∈ S → (B j).IsConicalAt q :=
    (hΩH j hp).2.resolve_right fun h => h hpK
  choose W hW hCW hWΩ using fun j => normal_exists_closure_subset (hC j) (hΩo j) (hCΩ j)
  choose W₀ hW₀ hCW₀ hW₀W using fun j => normal_exists_closure_subset (hC j) (hW j) (hCW j)
  -- radial data
  have h1 (j : J) := exists_isRadialData_isFoldedAt (E := 0) (G := 0) (A := B j) hZ
    (hK.inter_right (isClosed_closure (s := W j))) isClosed_empty
    (fun z hz => ((hKF hz.2.1).1.self_of_nhds hz.1).congr (hΩS j z (hWΩ j hz.2.2)))
    (fun z hz => by
      filter_upwards [hΩS j z (hWΩ j hz.2.2), hΩB j z (hWΩ j hz.2.2) hz.2.1] with p h1 h2 hp
        using h2 (h1.1 hp)) fun z hz => hz.2.elim
  choose E₁ G₁ hE₁ _ using h1
  obtain ⟨E₀, hE₀⟩ := exists_eqOn hΩd fun j p => (E₁ j p, G₁ j p)
  have h2 {j p} (hp : p ∈ Ω j) :
      ∀ᶠ q in 𝓝 p, (E₀ q).1 = E₁ j q ∧ (E₀ q).2 = G₁ j q := by
    filter_upwards [(hΩo j).mem_nhds hp] with q hq
    rw [hE₀ j hq]
    exact ⟨rfl, rfl⟩
  obtain ⟨E, G, hE, hE'⟩ := exists_isRadialData (S := S) (E := fun p => (E₀ p).1)
    (G := fun p => (E₀ p).2) hZ hK (isClosed_iUnion_of_finite fun j => isClosed_closure (s := W j))
    (fun z hz => (hKF hz.2).1.self_of_nhds hz.1) fun z hz => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hz.2
      refine ((hE₁ j z ⟨hz.1.1, hz.1.2, hj⟩).1.congr_set ?_).congr (h2 (hWΩ j hj))
      filter_upwards [hΩS j z (hWΩ j hj)] with q hq using hq.symm
  have hfold {j ψ m} (hz : ψ 0 ∈ Z ∩ K) (hj : ψ 0 ∈ closure (W j))
      (h : IsNormalFrame S Z E G ψ m) : IsFoldedAt (B j) ψ m := by
    obtain ⟨-, ψ', m', h0, h3, h4⟩ := hE₁ j _ ⟨hz.1, hz.2, hj⟩
    have h5 : IsNormalFrame S Z E G ψ' m' := h3.congr (by
      filter_upwards [h0 ▸ hΩS j _ (hWΩ j hj)] with q hq using hq.symm) (by
      filter_upwards [h0 ▸ hE' _ ⟨hz, mem_iUnion.2 ⟨j, hj⟩⟩, h0 ▸ h2 (hWΩ j hj)] with q h5 h6
        using ⟨h5.1.trans h6.1, h5.2.trans h6.2⟩)
    exact h4.of_isFoldMap (h.isFoldMap_id h5 h0.symm)
  -- equations near the given bifolds
  have hWΩ' (j) : W j ⊆ Ω j := subset_closure.trans (hWΩ j)
  have h3 (j : J) := exists_isEquationSystem_of_isConicalAt (A := B j)
    (((hW j).inter isOpen_interior).inter hZ.isOpen_compl) fun p (hp : p ∈ S' j ∩
      (W j ∩ interior K ∩ Zᶜ)) => by
    have h3 := hΩS j p (hWΩ' j hp.2.1.1)
    have h4 := h3.self_of_nhds.1 hp.1
    exact ⟨(isSurfaceAt_iff (κ := id) ((Diffeomorph.refl _ _ _).isLocalDiffeomorph p) h3).2
      (hf p h4 hp.2.2),
      (hΩB j p (hWΩ' j hp.2.1.1) (interior_subset hp.2.1.2)).self_of_nhds h4⟩
  choose ι U f hU hUO hUS hUB using h3
  have hUΩ {j k} : U j k ⊆ Ω j := fun p hp => hWΩ' j (hUO j k hp).1.1
  have hΩj {j j' p} (hp : p ∈ Ω j) (hp' : p ∈ Ω j') : j = j' :=
    by_contra fun h => disjoint_left.1 (hΩd h) hp hp'
  have hV : IsEquationSystem 𝓘(ℝ, SpaceTime) S (fun a : Σ j, ι j => U a.1 a.2)
      fun a => f a.1 a.2 := by
    refine ⟨fun a => (hU a.1).isOpen a.2, fun a => (hU a.1).contMDiffOn a.2, fun {a x} hx =>
      ((hU a.1).eq_zero_iff hx).trans (hΩS a.1 x (hUΩ hx)).self_of_nhds, fun {a x} hx hxS =>
      (hU a.1).surjective hx ((hΩS a.1 x (hUΩ hx)).self_of_nhds.2 hxS), fun {a b x} hx hx' => ?_⟩
    obtain ⟨j, k⟩ := a
    obtain ⟨j', k'⟩ := b
    obtain rfl := hΩj (hUΩ hx) (hUΩ hx')
    exact (hU j).isConformalAt hx hx'
  have hVB {j i x} (hx : x ∈ (B j).domain i) (hxΩ : (B j).chart i x ∈ Ω j) :
      IsCoverAt S (fun a : Σ j, ι j => U a.1 a.2) (fun a => f a.1 a.2) ((B j).chart i) x := by
    rintro hxS ⟨j', k⟩ hk
    obtain rfl := hΩj hxΩ (hUΩ hk)
    exact hUB j i x hx ((hΩS j _ hxΩ).self_of_nhds.2 hxS) k hk
  -- equations along the seams
  have hC₀ : IsClosed ((⋃ j, closure (W₀ j)) ∩ K₀) :=
    (isClosed_iUnion_of_finite fun j => isClosed_closure).inter hK₀.isClosed
  have hCW' : (⋃ j, closure (W₀ j)) ∩ K₀ ⊆ ⋃ j, W j ∩ interior K := by
    rintro p ⟨hp, hpK⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    exact mem_iUnion.2 ⟨j, hW₀W j hj, hK₀K hpK⟩
  have hSV : (S ∩ ⋃ j, W j ∩ interior K) \ Z ⊆ ⋃ a : Σ j, ι j, U a.1 a.2 := by
    rintro p ⟨⟨hpS, hp⟩, hpZ⟩
    obtain ⟨j, hj, hpK⟩ := mem_iUnion.1 hp
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hUS j ⟨(hΩS j p (hWΩ' j hj)).self_of_nhds.2 hpS,
      ⟨hj, hpK⟩, hpZ⟩)
    exact mem_iUnion.2 ⟨⟨j, k⟩, hk⟩
  obtain ⟨O, ι₁, U₁, f₁, hO, hCO, hU₁, hUZ₁, hSU₁, hψ₁, hc₁⟩ := exists_isEquationSystem_seam hZ hK
    hC₀ (fun z hz => ⟨(hKF hz.2).1.self_of_nhds hz.1, hE z hz⟩) hV
    (fun a => disjoint_left.2 fun p hp => (hUO a.1 a.2 hp).2)
    ⟨_, isOpen_iUnion fun j => (hW j).inter isOpen_interior, hCW', hSV⟩ fun ψ m hψ h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hψ.2.1
      obtain ⟨i, φ, hi, hφ, he⟩ := hfold hψ.1 (subset_closure (hW₀W j hj)) h
      have h4 : ContinuousAt φ 0 := hφ.contMDiffAt.continuousAt
      have h5 : (B j).chart i (φ 0) ∈ Ω j := by
        rw [he.self_of_nhds, seamChart_zero]
        exact hWΩ' j (hW₀W j hj)
      obtain ⟨Φ, h0, hΦ⟩ := hφ
      filter_upwards [he.eventually_nhds, Φ.open_source.mem_nhds h0,
        h4.eventually (((B j).isOpen_domain i).mem_nhds hi),
        h4.eventually (((B j).continuousAt_chart hi).eventually ((hΩo j).mem_nhds h5))]
        with q h6 h7 h8 h9 _
      exact (hVB h8 h9).of_isGermEquiv ⟨φ, rfl, ⟨Φ, h7, hΦ⟩, h6⟩
  -- equations along the facets
  obtain ⟨P, hP, hRP, hPK, hPc⟩ := exists_open_between_and_isCompact_closure (hR.diff hO)
    ((isOpen_interior (s := K₀).inter hZ.isOpen_compl).inter hC₀.isOpen_compl) fun p hp =>
      ⟨⟨hRK₀ hp.1, fun h => hp.2 (hCO (.inr ⟨h, interior_subset (hRK hp.1)⟩))⟩,
        fun h => hp.2 (hCO (.inl h))⟩
  have h4 : closure (S \ Pᶜ) ⊆ S ∩ closure P := closure_minimal
    (fun p hp => ⟨hp.1, subset_closure (not_not.1 hp.2)⟩) (hS.inter isClosed_closure)
  have hSO : (S ∩ (O ∪ Rᶜ)) \ (Z ∪ (interior K₀)ᶜ) ⊆ ⋃ i, U₁ i := by
    rintro p ⟨⟨hpS, hp⟩, hpZ⟩
    rw [mem_union, not_or, notMem_compl_iff] at hpZ
    refine hSU₁ ⟨⟨hpS, hp.elim id fun h => hCO (.inl ⟨?_, interior_subset hpZ.2⟩)⟩, hpZ.1⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (by_contra fun h' => h (hRC ⟨hpS, h'⟩) : p ∈ ⋃ j, C j)
    exact mem_iUnion.2 ⟨j, subset_closure (hCW₀ j hj)⟩
  obtain ⟨ι₂, U₂, f₂, hU₂, hUZ₂, hSU₂, hc₂⟩ := exists_isEquationSystem_extension
    (Z := Z ∪ (interior K₀)ᶜ) (D := Pᶜ) hS (hZ.union isOpen_interior.isClosed_compl)
    hP.isClosed_compl (hPc.of_isClosed_subset isClosed_closure (h4.trans inter_subset_right))
    (fun p hp => ⟨fun h => h.elim (hPK (h4 hp).2).1.2 fun h => h (hPK (h4 hp).2).1.1,
      hf p (h4 hp).1 (hPK (h4 hp).2).1.2⟩) hU₁ ⟨O ∪ Rᶜ, hO.union hR.isClosed.isOpen_compl,
        fun p hp => or_iff_not_imp_left.2 fun h h' => hp (hRP ⟨h', h⟩), hSO⟩
  refine ⟨E, G, ι₂, U₂, f₂, hU₂, fun i => (hUZ₂ i).mono_right subset_union_left, ?_,
    fun z hz => hE z ⟨hz.1, interior_subset (hRK hz.2)⟩, fun ψ m hψ h => ?_, fun j p hp => ?_⟩
  · exact fun p hp => hSU₂ ⟨hp.1.1, fun h => h.elim hp.2 fun h => h (hRK₀ hp.1.2)⟩
  · filter_upwards [hψ₁ ψ m ⟨hψ.1, interior_subset (hRK hψ.2)⟩ h, h.tendsto_seamChart.eventually
      (isClosed_closure.isOpen_compl.mem_nhds fun h6 => (hPK h6).1.2 hψ.1)] with q h6 h7 h8
    exact hc₂ _ _ (fun h9 => h7 (subset_closure h9)) (h6 h8)
  · filter_upwards [(hW₀ j).mem_nhds (hCW₀ j hp)] with q hq hqR
    have hqK : q ∈ K := interior_subset (hRK hqR)
    have hqW : q ∈ closure (W₀ j) := subset_closure hq
    have hqC : q ∈ (⋃ j, closure (W₀ j)) ∩ K₀ :=
      ⟨mem_iUnion.2 ⟨j, hqW⟩, interior_subset (hRK₀ hqR)⟩
    refine ⟨?_, ?_⟩
    · rintro ψ m rfl hqZ h
      exact hfold ⟨hqZ, hqK⟩ (subset_closure (hW₀W j hqW)) h
    · rintro i x hx rfl
      exact hc₂ _ _ (fun h => (hPK (subset_closure h)).2 hqC)
        (hc₁ _ _ hqC (hVB hx (hWΩ' j (hW₀W j hqW))))

end FoamBifolds
