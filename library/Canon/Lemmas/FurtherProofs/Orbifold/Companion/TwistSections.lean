/-
Twists of bundles over a four-orbifold which have a section of norm one off a small set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Frame.Core
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.LocalDegree
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.EndSections
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.GluedIsomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateEnds

/-!
# Sections of twists

A bundle which is glued from two parts of another bundle is a twist of it.  Where a twist has a
section of norm one, it is isomorphic to the given bundle.  If there is such a section off a small
set, the twist is isomorphic to each bundle which the section glues from two parts of the given one.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsGlued.exists_isTwist`: glued bundles are twists.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTwist.exists_isBundleMap_of_isGlued`: **twists are
  glued bundles**.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTwist.exists_ne_zero`: sections without zeros on a
  closed set.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTwist.exists_section`: sections of norm one from
  sections which have no zeros until some time of the ends.
-/

open scoped Manifold Quaternion Topology
open Set Filter
open FarTopology.Excision.ParallelFrame (unit_mul_star)
open FurtherProofs.InstantonKnot.Official (conjugation)
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T T' T'' : MetricFrame I M 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {O Q : Set M} {w : M → ℍ[ℝ]}
  {W : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b b' : M → FormSpace}

/-- **Glued bundles are twists** of the given bundle. -/
theorem IsGlued.exists_isTwist (h : F'.IsGlued F O Q w W b b')
    (hw : ∀ x ∈ O ∩ Q, F.IsSmoothAt w x ∧ ‖w x‖ = 1) : ∃ v : Option Unit → M → ℍ[ℝ],
      F'.IsTwist F (fun i => i.elim O fun _ => Q) v ∧ ∀ x, v none x = 1 := by
  classical
  have hW (x : M) : ∃ u : ℍ[ℝ], ‖u‖ = 1 ∧ (∀ q, W x q = u * q * u⁻¹) ∧
      (x ∈ O ∩ Q → u = (w x)⁻¹) := by
    by_cases hx : x ∈ O ∩ Q
    · exact ⟨(w x)⁻¹, by simp [(hw x hx).2], fun q => by rw [h.apply_eq q hx.1 hx.2, inv_inv],
        fun _ => rfl⟩
    · obtain ⟨u, -, hu⟩ := InstantonKnot.exists_conj_of_map_mul (P := ℝ) isOpen_univ convex_univ
        (τ := fun _ => W x) (fun _ => h.isBundleMap'.map_mul x) fun _ => contDiffOn_const
      exact ⟨u 0, (hu 0 (mem_univ 0)).1, (hu 0 (mem_univ 0)).2, fun h => absurd h hx⟩
  choose u hu huW huw using hW
  have hu0 (x : M) : u x ≠ 0 := norm_ne_zero_iff.1 (by simp [hu])
  have hO := h.isOpen.inter h.isOpen'
  have h1 (x : M) : F.IsSmoothAt 1 x := isSmooth_one.isSmoothAt x
  refine ⟨fun i => i.elim 1 fun _ => u, ⟨?_, fun x => ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · rintro (_ | _)
    exacts [h.isOpen, h.isOpen']
  · obtain hx | hx := h.union_eq.ge (mem_univ x)
    exacts [⟨none, hx⟩, ⟨some (), hx⟩]
  · rintro (_ | _) x
    exacts [norm_one, hu x]
  · rintro (_ | _) (_ | _) x hx hx'
    · exact (h1 x).congr_of_eventuallyEq (.of_forall fun y => by simp)
    · refine (hw x ⟨hx, hx'⟩).1.congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds ⟨hx, hx'⟩] with y hy
      simp [huw y hy]
    · refine (isSmoothAt_inv (hw x ⟨hx', hx⟩).1 (norm_ne_zero_iff.1 (by
        simp [(hw x ⟨hx', hx⟩).2]))).congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds ⟨hx', hx⟩] with y hy
      simp [huw y hy]
    · exact (h1 x).congr_of_eventuallyEq (.of_forall fun y => by simp [hu0])
  · rintro (_ | _)
    exacts [⟨_, b, fun x q => by simp, h.isBundleMap⟩, ⟨W, b', huW, h.isBundleMap'⟩]

variable [I.Boundaryless] {α : Type*}

/-- **Twists are glued bundles.**  A twist of the bundle `F` with a section of norm one off a small
set `V` is isomorphic to each bundle which is glued from `F` off this set and `F` over a
neighbourhood of it, if the section is the one which glues. -/
theorem IsTwist.exists_isBundleMap_of_isGlued {s : α → Set M} {v : α → M → ℍ[ℝ]}
    (h : F'.IsTwist F s v) (hG : F''.IsGlued F O Q w W b b') {k : M → α}
    (hk : ∀ x ∈ Q, x ∈ s (k x) ∧ ∀ᶠ y in 𝓝 x, k y = k x) {V : Set M} (hV : IsClosed V)
    (hVO : Vᶜ ⊆ O) (hVQ : V ⊆ Q) {g : M → ℍ[ℝ]}
    (hg : ∀ x ∉ V, ‖g x‖ = 1 ∧ ∀ i, x ∈ s i → F.IsSmoothAt (fun y => v i y * g y) x)
    (hw : ∀ x ∈ Q \ V, w x = (v (k x) x * g x)⁻¹) :
    ∃ (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (c : M → FormSpace),
      F'.IsBundleMap F'' (.refl M) U (fun _ => 1) c ∧
        (∀ x ∉ V, ∀ q, U x q = (g x)⁻¹ * q * g x) ∧
          ∀ x ∈ Q, ∀ q, W x (U x q) = v (k x) x * q * (v (k x) x)⁻¹ := by
  choose U c hU hUc using h.exists_isBundleMap
  classical
  let Ψ (x : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    if hx : x ∈ V then (U (k x) x).trans (W x).symm else (conjugation (g x) (hg x hx).1).symm
  have hΨ {x : M} (hx : x ∉ V) (q : ℍ[ℝ]) : Ψ x q = (g x)⁻¹ * q * g x := by
    simp only [Ψ, dif_neg hx]
    show star (g x) * q * g x = _
    rw [inv_eq_of_mul_eq_one_right (unit_mul_star (hg x hx).1).1]
  have hΨQ {x : M} (hx : x ∈ Q) : Ψ x = (U (k x) x).trans (W x).symm := by
    by_cases hxV : x ∈ V
    · exact dif_pos hxV
    refine LinearIsometryEquiv.ext fun q => ?_
    have h3 : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [(hg x hxV).1])
    refine (hΨ hxV q).trans ((LinearIsometryEquiv.eq_symm_apply _).2 (Eq.trans ?_ (hU _ _ _).symm))
    rw [hG.apply_eq _ (hVO hxV) hx, hw x ⟨hx, hxV⟩]
    simp [mul_assoc, h3]
  have h4 (x : M) : ∃ i W B b, F'.IsBundleMap F'' i W B b ∧ x ∈ i.source ∧ B x = 1 ∧
      ∀ y ∈ i.source, i y = y ∧ Ψ y = W y := by
    by_cases hx : x ∈ V
    · obtain ⟨h5, h6⟩ := hk x (hVQ hx)
      obtain ⟨O', hO, hO', hxO⟩ := eventually_nhds_iff.1 (h6.and (hG.isOpen'.mem_nhds (hVQ hx)))
      have h7 := ((hUc (k x)).trans (hG.isBundleMap'.symm hG.isBundleMap'.isPositive)).restrOpen hO'
      refine ⟨_, _, _, _, h7, ⟨⟨h5, hVQ hx⟩, hxO⟩, by simp, fun y hy => ⟨rfl, ?_⟩⟩
      obtain ⟨h8, h9⟩ := hO y hy.2
      rw [hΨQ h9, h8]
      rfl
    · obtain ⟨i, hi⟩ := h.exists_mem x
      obtain ⟨X, a, hX, hXg⟩ := exists_isBundleMap_conj (F := F)
        (hV.isOpen_compl.inter (h.isOpen i)) (g := fun y => v i y * g y)
        fun y hy => ⟨(hg y hy.1).2 i hy.2, by rw [norm_mul, h.norm_eq, (hg y hy.1).1, one_mul]⟩
      refine ⟨_, _, _, _, (hUc i).trans (hX.trans (hG.isBundleMap.symm hG.isBundleMap.isPositive)),
        ⟨hi, ⟨hx, hi⟩, hVO hx⟩, by simp, fun y hy => ⟨rfl, LinearIsometryEquiv.ext fun q => ?_⟩⟩
      refine (hΨ hy.2.1.1 q).trans (Eq.symm ?_)
      show X y (U i y q) = _
      have h6 : v i y ≠ 0 := norm_ne_zero_iff.1 (by simp [h.norm_eq])
      rw [hXg y hy.2.1, hU]
      simp [mul_assoc, h6]
  obtain ⟨a, ha⟩ := exists_isBundleMap_of_forall (F := F') (G := F'') (j := .refl M) (U := Ψ)
    (fun x p q => by
      obtain ⟨i, W, B, b, h5, hx, -, h6⟩ := h4 x
      simp only [(h6 x hx).2, h5.map_mul]) fun x _ => by
      obtain ⟨i, W, B, b, h5, hx, hB, h6⟩ := h4 x
      exact ⟨i, W, B, b, h5, hx, hB, fun y hy => ⟨mem_univ y, (h6 y hy).1.symm, (h6 y hy).2⟩⟩
  exact ⟨Ψ, a, ha, fun x hx => hΨ hx, fun x hx q => by
    rw [hΨQ hx, ← hU]
    exact (W x).apply_symm_apply _⟩

omit [I.Boundaryless] in
/-- Where a twist is the given bundle, sections of the one are sections of the other. -/
private theorem IsTwist.isSmoothAt_mul {s : Option α → Set M} {v : Option α → M → ℍ[ℝ]}
    (h : F'.IsTwist F s v) (hv : ∀ x, v none x = 1) {f : M → ℍ[ℝ]} {x : M} (hx : x ∈ s none)
    (hf : F.IsSmoothAt f x) (i) (hi : x ∈ s i) : F.IsSmoothAt (fun y => v i y * f y) x :=
  QuaternionBundle.isSmoothAt_mul ((h.isSmoothAt hi hx).congr_of_eventuallyEq
    (.of_forall fun y => by simp [hv])) hf

/-- **Sections without zeros on a closed set** over which the twist is the given bundle. -/
theorem IsTwist.exists_ne_zero [T2Space M] {s : Option α → Set M} {v : Option α → M → ℍ[ℝ]}
    (h : F'.IsTwist F s v) (hv : ∀ x, v none x = 1) {D : Set M} (hD : IsClosed D)
    (hDs : D ⊆ s none) : ∃ f : M → ℍ[ℝ],
      (∀ i, ∀ x ∈ s i, F.IsSmoothAt (fun y => v i y * f y) x) ∧ ∀ x ∈ D, f x ≠ 0 := by
  have := locallyCompactSpace_quotient I M
  obtain ⟨χ, hχ, hχ0, hχ1, -⟩ := exists_isSmoothFunction_zero_one_nhds I
    (h.isOpen none).isClosed_compl hD (disjoint_left.2 fun x hx hx' => hx (hDs hx'))
  rw [eventually_nhdsSet_iff_forall] at hχ0 hχ1
  refine ⟨fun x => (χ x : ℍ[ℝ]), fun i x hi => ?_, fun x hx => by simp [(hχ1 x hx).self_of_nhds]⟩
  by_cases hx : x ∈ s none
  · exact h.isSmoothAt_mul hv hx (((isSmooth_one.isSmoothAt x).smul
      (hχ.isSmoothFunctionAt x)).congr_of_eventuallyEq
        (.of_forall fun y => by simp [Algebra.smul_def])) i hi
  · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
    filter_upwards [hχ0 x hx] with y hy
    simp [hy]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- **Sections of norm one** off the set `V`, if the twist has a section with zeros in `V` and after
the time `3 * r` of the ends only. -/
theorem IsTwist.exists_section {s : Option α → Set M} {v : Option α → M → ℍ[ℝ]}
    (h : F'.IsTwist F s v) (hv : ∀ x, v none x = 1) (W : F.Ends N ε) {V : Set M} {r : ℝ}
    (hr : 0 < r) (hVr : ∀ x ∈ V, W.time x ≤ r) (hs : ∀ x, r ≤ W.time x → x ∈ s none) {f : M → ℍ[ℝ]}
    (hf : ∀ i, ∀ x ∈ s i, F.IsSmoothAt (fun y => v i y * f y) x)
    (hf0 : ∀ x, f x = 0 → x ∈ V ∨ 3 * r < W.time x) :
    ∃ g : M → ℍ[ℝ], ∀ x ∉ V, ‖g x‖ = 1 ∧ ∀ i, x ∈ s i →
      F.IsSmoothAt (fun y => v i y * g y) x := by
  have hτ := W.isEndSystem.contMDiff.continuous
  have hf1 {x : M} (hx : x ∉ V) (hx' : W.time x < 3 * r) : f x ≠ 0 := fun h1 =>
    (hf0 x h1).elim hx hx'.not_gt
  have hg {x : M} (hx : f x ≠ 0) : ‖‖f x‖⁻¹ • f x‖ = 1 ∧ ∀ i, x ∈ s i →
      F.IsSmoothAt (fun y => v i y * (‖f y‖⁻¹ • f y)) x := by
    refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)],
      fun i hi => ?_⟩
    have hvi : v i x ≠ 0 := norm_ne_zero_iff.1 (by simp [h.norm_eq])
    refine (isSmoothAt_normalize (hf i x hi) (mul_ne_zero hvi hx)).congr_of_eventuallyEq
      (.of_forall fun y => ?_)
    simp [h.norm_eq]
  obtain ⟨g, hg1, hg2⟩ := (W.late hr.le).exists_extension hr (lt_two_mul_self hr)
    (O := {x | r < W.time x}) (fun x hx => sub_pos.1 hx) (g := fun x => ‖f x‖⁻¹ • f x)
    fun x hx hx' => by
      have h1 := hg (hf1 (fun h1 => (hVr x h1).not_gt hx) (by
        linarith [show W.time x - r < 2 * r from hx']))
      exact ⟨(h1.2 none (hs x (le_of_lt hx))).congr_of_eventuallyEq
        (.of_forall fun y => by simp [hv]), h1.1⟩
  have hgf {x : M} (hx : W.time x ≤ 2 * r) : g x = ‖f x‖⁻¹ • f x :=
    hg2 x (by linarith [show (W.late hr.le).time x = W.time x - r from rfl])
  refine ⟨g, fun x hx => ?_⟩
  rcases lt_or_ge (W.time x) (2 * r) with h1 | h1
  · have h2 := hg (hf1 hx (by linarith))
    refine ⟨(congrArg _ (hgf h1.le)).trans h2.1, fun i hi => (h2.2 i hi).congr_of_eventuallyEq ?_⟩
    filter_upwards [(isOpen_lt hτ continuous_const).mem_nhds h1] with y hy
    rw [hgf (le_of_lt hy)]
  · have h2 : r < W.time x := by linarith
    exact ⟨(hg1 x h2).2, h.isSmoothAt_mul hv (hs x h2.le) (hg1 x h2).1⟩

end FurtherProofs.Orbifold.QuaternionBundle
