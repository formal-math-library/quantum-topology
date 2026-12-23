/-
Connections on bundles over a four-orbifold which are changed in small holes.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Equations
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Fillings
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.GluedConnections
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Reglued

/-!
# Connections on bundles which are changed in small holes

A bundle arises from another one by a change in small holes.  Its connections are pairs of
connections on the given bundle, one off the holes and one near them.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsPair F' F C K D A w B B'`: the connection `A` of `F'`
  is the pair of `B` and `B'`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsGlued.mono`: smaller parts of a glued bundle.
* `FurtherProofs.Orbifold.QuaternionBundle.IsReglued.exists_isPair`: **the pairs**.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_pair_of_isReglued`: a sequence of bundles which
  are changed in smaller and smaller holes.
-/

open scoped Manifold Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T T₁ : MetricFrame I M 4} {F : QuaternionBundle T}
  {F₁ : QuaternionBundle T₁} {C K D Q S : Set M}

/-- **Parts of glued bundles** which cover the orbifold. -/
theorem IsGlued.mono {O O' P P' : Set M} {v : M → ℍ[ℝ]}
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b b' : M → FormSpace} (h : F₁.IsGlued F O O' v U b b')
    (hP : IsOpen P) (hP' : IsOpen P') (hPO : P ⊆ O) (hPO' : P' ⊆ O') (hPP' : P ∪ P' = univ) :
    F₁.IsGlued F P P' v U b b' := by
  have h1 {O P : Set M} (hO : IsOpen O) (hP : IsOpen P) (hPO : P ⊆ O) :
      (OpenPartialHomeomorph.ofSet O hO).restrOpen P hP = .ofSet P hP :=
    OpenPartialHomeomorph.ext _ _ (fun _ => rfl) (fun _ => rfl) (inter_eq_right.2 hPO)
  exact ⟨hP, hP', hPP', h1 h.isOpen hP hPO ▸ h.isBundleMap.restrOpen hP,
    h1 h.isOpen' hP' hPO' ▸ h.isBundleMap'.restrOpen hP', fun q hx hx' =>
      h.apply_eq q (hPO hx) (hPO' hx')⟩

variable [I.Boundaryless] [T2Space M]

/-- The bundle `F₁` is glued from `F` off `K` and `F` over the interior of `D` by the section `w`.
Its connection `A` consists of `B` off `K` and `B'` over the interior of `D`, and on `C` it is `B`.
-/
structure IsPair (F₁ : QuaternionBundle T₁) (F : QuaternionBundle T) (C K D : Set M)
    (A : M → FormSpace) (w : M → ℍ[ℝ]) (B B' : M → FormSpace) : Prop where
  exists_isGlued : ∃ U b b', F₁.IsGlued F Kᶜ (interior D) w U b b'
  apply_eq {x : M} : x ∈ Kᶜ ∩ interior D →
    (F.IsSmoothAt w x ∧ ‖w x‖ = 1) ∧ B' x = F.gaugeTransform w B x
  eqOn : EqOn A B C
  curvature_eq {x : M} : x ∈ Kᶜ → ∀ i j, F₁.curvature A i j x = F.curvature B i j x
  hasSameCurvature {x : M} : x ∈ interior D → F₁.HasSameCurvature F A B' x

/-- **Connections of a bundle which is changed in a small hole** are pairs of connections. -/
theorem IsReglued.exists_isPair (h : F₁.IsReglued F Q (interior K))
    (hF : F₁.IsRelative F C) (hCK : C ⊆ Kᶜ) (hK : IsClosed K) (hKD : K ⊆ interior D)
    (hD : IsClosed D) (hDQ : D ⊆ Q) {A : M → FormSpace} (hA : F₁.IsConnection A) :
    ∃ y : (M → ℍ[ℝ]) × (M → FormSpace) × (M → FormSpace),
      (F.IsConnection y.2.1 ∧ F.IsConnection y.2.2) ∧ F₁.IsPair F C K D A y.1 y.2.1 y.2.2 := by
  obtain ⟨O, w, U, b, b', hO, hw, hg⟩ := h
  have hO' : (interior K)ᶜ ⊆ O := compl_subset_comm.1 hO
  have hKO : Kᶜ ⊆ O := (compl_subset_compl.2 interior_subset).trans hO'
  have hDQ' : interior D ⊆ Q := interior_subset.trans hDQ
  obtain ⟨B, B', hB, hB', hBB, hAB, hc, hc'⟩ := hg.exists_pair hw hA
  obtain ⟨X, hX, hXB⟩ := exists_isConnection_eqOn isOpen_interior.isClosed_compl hg.isOpen hO' hB
  obtain ⟨X', hX', hXB'⟩ := exists_isConnection_eqOn hD hg.isOpen' hDQ hB'
  have h1 {x : M} (hx : x ∈ Kᶜ) : X =ᶠ[𝓝 x] B :=
    eventually_of_mem (hK.isOpen_compl.mem_nhds hx) fun y hy => hXB fun h => hy (interior_subset h)
  have h2 {x : M} (hx : x ∈ interior D) : X' =ᶠ[𝓝 x] B' :=
    eventually_of_mem (isOpen_interior.mem_nhds hx) fun y hy => hXB' (interior_subset hy)
  refine ⟨(w, X, X'), ⟨hX, hX'⟩, ⟨U, b, b', hg.mono hK.isOpen_compl isOpen_interior hKO hDQ'
    (compl_subset_iff_union.1 (by rwa [compl_compl]))⟩, fun {x} hx =>
      ⟨hw x ⟨hKO hx.1, hDQ' hx.2⟩, ?_⟩, fun x hx => ?_, fun {x} hx i j => ?_, fun {x} hx =>
        ⟨(U x).symm, fun i j => ?_⟩⟩
  · exact ((h2 hx.2).self_of_nhds.trans (hBB x ⟨hKO hx.1, hDQ' hx.2⟩)).trans
      (gaugeTransform_apply_congr w (h1 hx.1).self_of_nhds.symm)
  · rw [hAB x, hg.shift_eq_zero hF ⟨hKO (hCK hx), hx⟩, add_zero]
    exact (h1 (hCK hx)).self_of_nhds.symm
  · rw [hc x (hKO hx), curvature_congr (h1 hx)]
  · rw [hc' x (hDQ' hx), curvature_congr (h2 hx)]

/-- **Connections on bundles which are changed in smaller and smaller holes** at the points of `S`
are connections `A₁ n` on the given bundle off the holes, and connections `A₂ n` near any finite
set which contains `S`. -/
theorem exists_pair_of_isReglued {ι : Type*} {l : Filter ι} {ρ : ι → ℝ} (hρ : Tendsto ρ l atTop)
    {T' : ι → MetricFrame I M 4} {F' : ∀ n, QuaternionBundle (T' n)}
    (hF : ∀ n, (F' n).IsRelative F C) (hC : IsClosed C) {S' : Set M} (hS' : S'.Finite)
    (hSS' : S ⊆ S') (hSC : Disjoint S C) (hQ : IsOpen Q) (hSQ : S ⊆ Q)
    (hQF : ∀ B ∈ 𝓝ˢ S, ∀ᶠ n in l, (F' n).IsReglued F Q B) {A : ι → M → FormSpace}
    (hA : ∀ n, (F' n).IsConnection (A n)) :
    ∃ (A₁ A₂ : ι → M → FormSpace) (w : ι → M → ℍ[ℝ]) (N : Set M), N ∈ 𝓝ˢ S' ∧
      (∀ n, F.IsConnection (A₁ n)) ∧ (∀ n, F.IsConnection (A₂ n)) ∧
      (∀ᶠ n in l, ∀ x ∈ C, A n x = A₁ n x ∧ A₂ n =ᶠ[𝓝 x] A₁ n) ∧
      (∀ᶠ n in l, ∀ x ∈ N, (F' n).HasSameCurvature F (A n) (A₂ n) x) ∧
      ∀ V ∈ 𝓝ˢ S, ∀ᶠ n in l,
        (∀ x ∉ V, ∀ i j, (F' n).curvature (A n) i j x = F.curvature (A₁ n) i j x) ∧
        ∀ x ∈ N \ V, (F.IsSmoothAt (w n) x ∧ ‖w n x‖ = 1) ∧
          A₂ n x = F.gaugeTransform (w n) (A₁ n) x := by
  have : SecondCountableTopology M := secondCountableTopology_quotient I M
  have : LocallyCompactSpace M := locallyCompactSpace_quotient I M
  have hS := hS'.subset hSS'
  have hSC' : S ⊆ Cᶜ := fun x hx => disjoint_left.1 hSC hx
  -- neighbourhoods of `S`
  obtain ⟨D, hD, hSD, hDQ⟩ := exists_compact_between hS.isCompact ((hQ.inter hC.isOpen_compl).sdiff
    (hS'.subset sdiff_subset).isClosed (t := S' \ S)) fun x hx =>
      ⟨⟨hSQ hx, hSC' hx⟩, fun h => h.2 hx⟩
  obtain ⟨K, hK, hSK, hKD⟩ := exists_compact_between hS.isCompact isOpen_interior hSD
  have hSK' := subset_interior_iff_mem_nhdsSet.1 hSK
  have hDC {x : M} (hx : x ∈ C) : x ∉ D := fun h => (hDQ h).1.2 hx
  obtain ⟨V, hV, hV', -⟩ := PropertyP.exists_seq_nhdsSet hS
  choose L hL hSL hLV using fun j => exists_compact_between hS.isCompact
    (isOpen_interior.inter isOpen_interior) (subset_inter (subset_interior_iff_mem_nhdsSet.2 (hV j))
      hSK)
  have hLK (j : ℕ) : L j ⊆ K := fun x hx => interior_subset (hLV j hx).2
  obtain ⟨j, hj, hjn⟩ := exists_tendsto_atTop hρ fun j => (hQF (interior (L j))
    (isOpen_interior.mem_nhdsSet.2 (hSL j))).mono fun n hn => hn.exists_isPair (hF n)
      (fun x hx h => hDC hx (interior_subset (hKD (hLK j h)))) (hL j).isClosed
        ((hLK j).trans hKD) hD.isClosed (fun x hx => (hDQ hx).1.1) (hA n)
  obtain ⟨y, hy, hn⟩ := exists_forall_and_eventually (p := fun y : (M → ℍ[ℝ]) × (M → FormSpace) ×
    (M → FormSpace) => F.IsConnection y.2.1 ∧ F.IsConnection y.2.2)
      ⟨0, isConnection_zero, isConnection_zero⟩ hjn
  have hLW {W : Set M} (hW : W ∈ 𝓝ˢ S) : ∀ᶠ n in l, L (j n) ⊆ W :=
    (hj.eventually (hV' W hW)).mono fun n hn x hx => hn (interior_subset (hLV _ hx).1)
  -- one connection near `S'`
  choose B w hB hB₁ hB₂ using fun n => exists_isConnection_eventuallyEq hK.isClosed
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hKD) (hy n).2 (hy n).1
      (y n).1 1
  have hD' {x : M} (hx : x ∉ D) : x ∈ (interior D)ᶜ := fun h => hx (interior_subset h)
  refine ⟨fun n => (y n).2.1, B, w, K ∪ Dᶜ, mem_nhdsSet_iff_forall.2 fun x hx => ?_,
    fun n => (hy n).1, hB, hn.mono fun n hn x hx => ⟨hn.eqOn hx, (hB₂ n x (hD' (hDC hx))).1⟩, ?_,
    fun W hW => ?_⟩
  · by_cases hxS : x ∈ S
    · exact mem_of_superset (mem_nhdsSet_iff_forall.1 hSK' x hxS) subset_union_left
    · exact mem_of_superset (hD.isClosed.isOpen_compl.mem_nhds fun h => (hDQ h).2 ⟨hx, hxS⟩)
        subset_union_right
  · filter_upwards [hn, hLW hSK'] with n h2 h3 x hx
    by_cases hxK : x ∈ K
    · exact (h2.hasSameCurvature (hKD hxK)).trans (.of_eventuallyEq (hB₁ n x hxK).1.symm)
    · exact .trans ⟨.refl ℝ ℍ[ℝ], h2.curvature_eq fun h => hxK (h3 h)⟩
        (.of_eventuallyEq (hB₂ n x (hD' (hx.resolve_left hxK))).1.symm)
  · filter_upwards [hn, hLW hW] with n h2 h3
    refine ⟨fun x hx => h2.curvature_eq fun h => hx (h3 h), fun x hx => ?_⟩
    by_cases hxK : x ∈ K
    · obtain ⟨h4, h5⟩ := h2.apply_eq ⟨fun h => hx.2 (h3 h), hKD hxK⟩
      obtain ⟨h6, h7⟩ := hB₁ n x hxK
      exact ⟨⟨h4.1.congr_of_eventuallyEq h7, (congrArg norm h7.eq_of_nhds).trans h4.2⟩,
        h6.eq_of_nhds.trans (h5.trans (gaugeTransform_congr h7).symm)⟩
    · obtain ⟨h6, h7⟩ := hB₂ n x (hD' (hx.1.resolve_left hxK))
      refine ⟨⟨(isSmooth_one.isSmoothAt x).congr_of_eventuallyEq h7, (congrArg norm
        h7.eq_of_nhds).trans norm_one⟩, h6.eq_of_nhds.trans ?_⟩
      rw [gaugeTransform_congr h7, gaugeTransform_one]

end FurtherProofs.Orbifold.QuaternionBundle
