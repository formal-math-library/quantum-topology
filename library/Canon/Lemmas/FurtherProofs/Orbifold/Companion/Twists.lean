/-
Twists of bundles over an orbifold which are the same off a compact set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Isomorphic
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Lifts
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Patches
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Global

/-!
# Finitely many bundles up to twists

Bundles of quaternion algebras over a four-orbifold are the same off a compact set, and locally they
are isomorphic.  The compact set is covered by finitely many cells, over which the bundles are
isomorphic to a fixed one.  The changes of these isomorphisms are conjugations with quaternions,
which multiply up to signs.  There are finitely many possibilities for the signs.  If they agree for
two bundles, then one of the bundles is a twist of the other one.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isTwist_of_cocycle`: twists from sections.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isTwist`: almost all bundles of a sequence are
  twists of each other.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open FarTopology.Excision.ParallelFrame (unit_mul_star)
open FurtherProofs.InstantonKnot.Official (conjugation)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- **Small cells**: a compact set is covered by finitely many connected open sets `s i`.  Those
which meet `s i` lie in a set `B i` with the property `p`, and `B i` lies in the neighbourhoods
`O (o k)` which belong to them. -/
private theorem exists_cells {M : Type*} [TopologicalSpace M] [TopologicalSpace.MetrizableSpace M]
    [LocallyConnectedSpace M] {D : Set M} (hD : IsCompact D) {O : M → Set M} (hO : ∀ x, O x ∈ 𝓝 x)
    {p : Set M → Prop} (hp : ∀ x, ∀ N ∈ 𝓝 x, ∃ B, IsOpen B ∧ x ∈ B ∧ B ⊆ N ∧ p B) :
    ∃ (r : ℕ) (s B : Fin r → Set M) (o : Fin r → M), D ⊆ ⋃ i, s i ∧ ∀ i, IsOpen (s i) ∧
      IsPreconnected (s i) ∧ (s i).Nonempty ∧ p (B i) ∧
        ∀ k, (s i ∩ s k).Nonempty → s k ⊆ B i ∧ B i ⊆ O (o k) := by
  let := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨ε, hε, h1⟩ := lebesgue_number_lemma_of_metric hD (c := fun x => interior (O x))
    (fun _ => isOpen_interior) fun x _ => mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hO x)⟩
  choose! o ho using h1
  choose B hB hxB hBε hpB using fun x => hp x _ (Metric.ball_mem_nhds x (by positivity : 0 < ε / 4))
  obtain ⟨δ₁, hδ₁, h2⟩ := lebesgue_number_lemma_of_metric hD hB fun x _ => mem_iUnion.2 ⟨x, hxB x⟩
  choose! β hβ using h2
  set δ := min δ₁ (ε / 4)
  have hδ : 0 < δ := lt_min hδ₁ (by positivity)
  let s (x : M) : Set M := connectedComponentIn (Metric.ball x (δ / 4)) x
  have hs (x : M) : IsOpen (s x) := Metric.isOpen_ball.connectedComponentIn
  have hxs (x : M) : x ∈ s x := mem_connectedComponentIn (Metric.mem_ball_self (by positivity))
  have hsδ (x : M) : s x ⊆ Metric.ball x (δ / 4) := connectedComponentIn_subset _ _
  obtain ⟨t, htD, ht⟩ := hD.elim_nhds_subcover s fun x _ => (hs x).mem_nhds (hxs x)
  let e := t.equivFin.symm
  refine ⟨t.card, fun i => s (e i), fun i => B (β (e i)), fun i => o (e i), fun x hx => ?_,
    fun i => ⟨hs _, isPreconnected_connectedComponentIn, ⟨_, hxs _⟩, hpB _, ?_⟩⟩
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨t.equivFin ⟨y, hy⟩, by simpa [e] using hxy⟩
  · rintro k ⟨z, hz, hz'⟩
    have h3 := Metric.mem_ball'.1 (hsδ _ hz)
    have h4 := Metric.mem_ball.1 (hsδ _ hz')
    have h5 : dist (e i : M) (e k) < δ / 2 := by
      linarith [dist_triangle (e i : M) z (e k)]
    have hδε : δ ≤ ε / 4 := min_le_right _ _
    refine ⟨fun u hu => hβ _ (htD _ (e i).2) ?_, fun u hu => interior_subset
      (ho _ (htD _ (e k).2) ?_)⟩
    · have h6 := Metric.mem_ball.1 (hsδ _ hu)
      have h7 := dist_triangle u (e k) (e i)
      rw [dist_comm (e k : M)] at h7
      exact Metric.mem_ball.2 (by linarith [min_le_left δ₁ (ε / 4)])
    · have h6 := Metric.mem_ball.1 (hBε _ hu)
      have h7 := Metric.mem_ball'.1 (hBε _ (hβ _ (htD _ (e i).2) (Metric.mem_ball_self hδ₁)))
      refine Metric.mem_ball.2 ?_
      linarith [dist_triangle u (β (e i)) (e i), dist_triangle u (e i : M) (e k)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T T' : MetricFrame I M 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'}

namespace QuaternionBundle

omit [I.Boundaryless] in
/-- Sections which agree up to signs on a connected set agree there if they agree at one point. -/
private theorem eqOn_of_eq_or_neg {S : Set M} (hS : IsPreconnected S) {f g : M → ℍ[ℝ]}
    (hf : ∀ x ∈ S, F.IsSmoothAt f x) (hg : ∀ x ∈ S, F.IsSmoothAt g x ∧ ‖g x‖ = 1)
    (h : ∀ x ∈ S, f x = g x ∨ f x = -g x) {y : M} (hy : y ∈ S) (hfg : f y = g y) : EqOn f g S := by
  intro x hx
  have h1 := hS.constant_of_mapsTo (T := {0, 2}) (toFinite _).isDiscrete
    (f := fun y => ‖f y - g y‖)
    (fun x hx => (MetricBundle.continuousAt_norm_sub (hf x hx) (hg x hx).1).continuousWithinAt)
    (fun x hx => (h x hx).imp (fun h => by simp [h]) fun h => by
      show ‖f x - g x‖ = 2
      rw [h, ← neg_add', norm_neg, ← two_smul ℝ, norm_smul, (hg x hx).2]
      simp) hx hy
  simpa [hfg, sub_eq_zero] using h1

/-- **Twists from sections** which satisfy the cocycle condition.  Over the set `V` the functions of
the twist are given functions `w`. -/
theorem exists_isTwist_of_cocycle {κ : Type} {s : Option κ → Set M} (hs : ∀ x, ∃ k, x ∈ s k)
    {R : Option κ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hR : ∀ k, F'.IsIsoOver F (s k) (R k))
    (hR0 : ∀ x q, R none x q = q) {S : κ → Option κ → M → ℍ[ℝ]}
    (hS : ∀ {i k x}, x ∈ s (some i) → x ∈ s k → F.IsSmoothAt (S i k) x ∧ ‖S i k x‖ = 1 ∧
      ∀ q, R (some i) x q = S i k x * R k x q * (S i k x)⁻¹)
    (hSS : ∀ {i j k x}, x ∈ s (some i) → x ∈ s (some j) → x ∈ s k →
      S i (some j) x * S j k x = S i k x) {V : Set M} {w : Option κ → M → ℍ[ℝ]}
    (hw : ∀ x ∈ V, w none x = 1 ∧ ∀ k, x ∈ s k → ‖w k x‖ = 1 ∧
      (∀ q, R k x q = w k x * q * (w k x)⁻¹) ∧
        ∀ i, x ∈ s (some i) → S i k x * w k x = w (some i) x) :
    ∃ v : Option κ → M → ℍ[ℝ], F'.IsTwist F s v ∧ (∀ x, v none x = 1) ∧
      ∀ k, ∀ x ∈ s k ∩ V, v k x = w k x := by
  classical
  have h1 (x : M) : ∃ (k : Option κ) (u : ℍ[ℝ]), x ∈ s k ∧ ‖u‖ = 1 ∧
      (∀ q, R k x q = u * q * u⁻¹) ∧ (x ∈ s none → k = none ∧ u = 1) ∧ (x ∈ V → u = w k x) := by
    by_cases hx : x ∈ s none
    · exact ⟨none, 1, hx, norm_one, fun q => by simp [hR0], fun _ => ⟨rfl, rfl⟩,
        fun hxV => (hw x hxV).1.symm⟩
    obtain ⟨k, hk⟩ := hs x
    by_cases hxV : x ∈ V
    · exact ⟨k, w k x, hk, ((hw x hxV).2 k hk).1, ((hw x hxV).2 k hk).2.1, fun h => absurd h hx,
        fun _ => rfl⟩
    · obtain ⟨u, -, hu⟩ := InstantonKnot.exists_conj_of_map_mul (P := ℝ) isOpen_univ convex_univ
        (τ := fun _ => R k x) (fun _ => (hR k).map_mul x) fun _ => contDiffOn_const
      exact ⟨k, u 0, hk, (hu 0 (mem_univ 0)).1, (hu 0 (mem_univ 0)).2, fun h => absurd h hx,
        fun h => absurd h hxV⟩
  choose k u hk hu huR hu0 huw using h1
  have hu' (x : M) : u x ≠ 0 := norm_ne_zero_iff.1 (by simp [hu])
  let v : Option κ → M → ℍ[ℝ]
    | none, _ => 1
    | some i, x => if x ∈ s (some i) then S i (k x) x * u x else 1
  have hv {i : κ} {x : M} (hx : x ∈ s (some i)) : v (some i) x = S i (k x) x * u x := if_pos hx
  have hv1 (i : Option κ) (x : M) : ‖v i x‖ = 1 := by
    obtain _ | i := i
    · exact norm_one
    · by_cases hx : x ∈ s (some i)
      · rw [hv hx, norm_mul, (hS hx (hk x)).2.1, hu, one_mul]
      · rw [show v (some i) x = 1 from if_neg hx, norm_one]
  have hv2 {i : κ} {j : Option κ} {x : M} (hi : x ∈ s (some i)) (hj : x ∈ s j) :
      v (some i) x * (v j x)⁻¹ = S i j x := by
    obtain _ | j := j
    · show v (some i) x * (1 : ℍ[ℝ])⁻¹ = _
      rw [hv hi, (hu0 x hj).1, (hu0 x hj).2]
      simp
    · have h0 : S j (k x) x ≠ 0 := norm_ne_zero_iff.1 (by simp [(hS hj (hk x)).2.1])
      rw [hv hi, hv hj, ← hSS hi hj (hk x)]
      simp [mul_assoc, hu' x, h0]
  have hv3 {i : Option κ} {x : M} (hx : x ∈ s i) (q : ℍ[ℝ]) :
      R i x q = v i x * q * (v i x)⁻¹ := by
    obtain _ | i := i
    · show R none x q = 1 * q * (1 : ℍ[ℝ])⁻¹
      simp [hR0]
    · rw [(hS hx (hk x)).2.2, huR, hv hx]
      simp [mul_assoc]
  have hso (i : Option κ) : IsOpen (s i) := (hR i).choose
  refine ⟨v, ⟨hso, hs, hv1, fun {i j x} hi hj => ?_, fun i => ?_⟩, fun _ => rfl, fun i x hx => ?_⟩
  · obtain _ | i := i
    · obtain _ | j := j
      · refine (isSmooth_one.isSmoothAt x).congr_of_eventuallyEq (.of_forall fun y => ?_)
        exact mul_inv_cancel₀ (one_ne_zero' ℍ[ℝ])
      · have h2 := hS hj hi
        have h0 : S j none x ≠ 0 := norm_ne_zero_iff.1 (by simp [h2.2.1])
        refine (isSmoothAt_inv h2.1 h0).congr_of_eventuallyEq ?_
        filter_upwards [(hso _).mem_nhds hi, (hso _).mem_nhds hj] with y hy hy'
        rw [← hv2 hy' hy, mul_inv_rev, inv_inv]
    · refine (hS hi hj).1.congr_of_eventuallyEq ?_
      filter_upwards [(hso _).mem_nhds hi, (hso _).mem_nhds hj] with y hy hy' using hv2 hy hy'
  · have h1 (x : M) (q : ℍ[ℝ]) : conjugation (v i x) (hv1 i x) q = v i x * q * (v i x)⁻¹ := by
      show v i x * q * star (v i x) = _
      rw [inv_eq_of_mul_eq_one_right (unit_mul_star (hv1 i x)).1]
    obtain ⟨_, b, hb⟩ := (hR i).congr (U' := fun x => conjugation (v i x) (hv1 i x))
      (fun x p q => by
        have h0 : v i x ≠ 0 := norm_ne_zero_iff.1 (by simp [hv1])
        simp [h1, mul_assoc, h0]) fun x hx => LinearIsometryEquiv.ext fun q => by rw [h1, hv3 hx]
    exact ⟨_, b, h1, hb⟩
  · obtain _ | i := i
    · exact (hw x hx.2).1.symm
    · rw [hv hx.1, huw x hx.2, ((hw x hx.2).2 _ (hk x)).2.2 i hx.1]

/-- Connected open sets `s (some i)`, each of which lies in a set `B i` with lifts of automorphisms
together with those which it meets.  Over `O k` other bundles are isomorphic to `F`. -/
private structure IsCellSystem (F : QuaternionBundle T) {κ : Type} (O s : Option κ → Set M)
    (B : κ → Set M) (y : κ → M) (σ : κ → Finset (Move I M))
    (P : κ → Move I M → (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) → Prop)
    (Λ : κ → (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) → M → ℍ[ℝ]) : Prop where
  isOpen (k : Option κ) : IsOpen (s k)
  subset (k : Option κ) : s k ⊆ O k
  exists_mem (x : M) : ∃ k, x ∈ s k
  isPreconnected (i : κ) : IsPreconnected (s (some i))
  mem (i : κ) : y i ∈ s (some i)
  isOpen_ball (i : κ) : IsOpen (B i)
  hasLifts (i : κ) : F.HasLifts (B i) (σ i) (P i) (Λ i)
  ball_subset {i : κ} {k : Option κ} {x : M} : x ∈ s (some i) → x ∈ s k → B i ⊆ O k
  subset_ball {i j : κ} {x : M} : x ∈ s (some i) → x ∈ s (some j) → s (some j) ⊆ B i

/-- The change of two isomorphisms with `F`. -/
private def ratio {κ : Type} (U : Option κ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (i k : Option κ) (x : M) :
    ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := (U k x).symm.trans (U i x)

section Cells

variable {κ : Type} {O s : Option κ → Set M} {B : κ → Set M} {y : κ → M}
  {σ : κ → Finset (Move I M)} {P : κ → Move I M → (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) → Prop}
  {Λ : κ → (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) → M → ℍ[ℝ]} {U U' : Option κ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  (h : F.IsCellSystem O s B y σ P Λ)
include h

private theorem IsCellSystem.isIsoOver_ratio (hU : ∀ k, F'.IsIsoOver F (O k) (U k)) {i : κ}
    {k : Option κ} {x : M} (hi : x ∈ s (some i)) (hk : x ∈ s k) :
    F.IsIsoOver F (B i) (ratio U (some i) k) :=
  ((hU k).symm.trans (hU (some i))).mono (h.isOpen_ball i)
    (subset_inter (h.ball_subset hi hk) (h.ball_subset hi hi))

/-- The quaternions multiply up to signs. -/
private theorem IsCellSystem.mul_eq_or (hU : ∀ k, F'.IsIsoOver F (O k) (U k)) {i j : κ}
    {k : Option κ} {x z : M} (hi : x ∈ s (some i)) (hj : x ∈ s (some j)) (hk : x ∈ s k)
    (hz : z ∈ s (some i)) :
    Λ i (ratio U (some i) (some j)) z * Λ j (ratio U (some j) k) z = Λ i (ratio U (some i) k) z ∨
      Λ i (ratio U (some i) (some j)) z * Λ j (ratio U (some j) k) z =
        -Λ i (ratio U (some i) k) z := by
  have hij := h.isIsoOver_ratio hU hi hj
  have hjk := h.isIsoOver_ratio hU hj hk
  have hik := h.isIsoOver_ratio hU hi hk
  have hzi := h.subset_ball hi hi hz
  have hzj := h.subset_ball hj hi hz
  refine InstantonKnot.eq_or_eq_neg_of_forall_conj
    (by rw [norm_mul, (h.hasLifts i).norm_eq hij hzi, (h.hasLifts j).norm_eq hjk hzj, one_mul])
    ((h.hasLifts i).norm_eq hik hzi) fun q => ?_
  have h1 := (h.hasLifts i).apply_eq hij hzi (ratio U (some j) k z q)
  have h2 : ratio U (some i) (some j) z (ratio U (some j) k z q) = ratio U (some i) k z q := by
    simp [ratio]
  rw [h2, (h.hasLifts i).apply_eq hik hzi, (h.hasLifts j).apply_eq hjk hzj] at h1
  rw [h1]
  simp only [mul_inv_rev, mul_assoc]

/-- **Twists from lifts** whose signs agree. -/
private theorem IsCellSystem.exists_isTwist {T'' : MetricFrame I M 4} {F'' : QuaternionBundle T''}
    (hU : ∀ k, F'.IsIsoOver F (O k) (U k)) (hU' : ∀ k, F''.IsIsoOver F (O k) (U' k))
    (h0 : U none = U' none)
    (hP : ∀ i k, ∀ m ∈ σ i, P i m (ratio U (some i) k) ↔ P i m (ratio U' (some i) k))
    (hΛ : ∀ i j k, Λ i (ratio U (some i) (some j)) (y i) * Λ j (ratio U (some j) k) (y i) =
        Λ i (ratio U (some i) k) (y i) ↔
      Λ i (ratio U' (some i) (some j)) (y i) * Λ j (ratio U' (some j) k) (y i) =
        Λ i (ratio U' (some i) k) (y i)) :
    ∃ v : Option κ → M → ℍ[ℝ], F'.IsTwist F'' s v ∧ ∀ x, v none x = 1 := by
  let G (i : κ) (k : Option κ) (x : M) : ℍ[ℝ] :=
    Λ i (ratio U (some i) k) x * (Λ i (ratio U' (some i) k) x)⁻¹
  have hG {i : κ} {k : Option κ} {x z : M} (hi : x ∈ s (some i)) (hk : x ∈ s k) (hz : z ∈ B i) :
      F.IsSmoothAt (G i k) z ∧ ‖G i k z‖ = 1 := by
    have h1 := h.isIsoOver_ratio hU hi hk
    have h2 := h.isIsoOver_ratio hU' hi hk
    exact ⟨(h.hasLifts i).isSmoothAt h1 h2 (hP i k) hz, by
      simp [G, (h.hasLifts i).norm_eq h1 hz, (h.hasLifts i).norm_eq h2 hz]⟩
  refine (exists_isTwist_of_cocycle (R := fun k x => (U k x).trans (U' k x).symm)
    (S := fun i k x => (U' (some i) x).symm (G i k x)) h.exists_mem
    (fun k => ((hU k).trans (hU' k).symm).mono (h.isOpen k) (by simpa using h.subset k))
    (fun x q => by simp [h0]) (fun {i k x} hi hk => ⟨?_, ?_, fun q => ?_⟩)
    (fun {i j k x} hi hj hk => ?_) (V := ∅) (w := 1) fun _ => False.elim).imp
      fun _ hv => ⟨hv.1, hv.2.1⟩
  · exact (hU' (some i)).symm.isSmoothAt (h.subset _ hi) (hG hi hk (h.subset_ball hi hi hi)).1
  · rw [LinearIsometryEquiv.norm_map, (hG hi hk (h.subset_ball hi hi hi)).2]
  · have hx := h.subset_ball hi hi hi
    have h1 := (h.hasLifts i).apply_eq (h.isIsoOver_ratio hU hi hk) hx (U k x q)
    have h2 := (h.hasLifts i).apply_eq (h.isIsoOver_ratio hU' hi hk) hx (U k x q)
    have h3 : Λ i (ratio U' (some i) k) x ≠ 0 := norm_ne_zero_iff.1 (by
      simp [(h.hasLifts i).norm_eq (h.isIsoOver_ratio hU' hi hk) hx])
    have hm := (hU' (some i)).map_mul x
    refine (U' (some i) x).injective ?_
    rw [hm, hm, InstantonKnot.map_inv_of_map_mul hm]
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
    simp only [ratio, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
      at h1 h2
    rw [h1, h2]
    simp [G, mul_assoc, h3]
  · have hzi {z : M} (hz : z ∈ s (some i)) : z ∈ B i := h.subset_ball hi hi hz
    have hzj {z : M} (hz : z ∈ s (some i)) : z ∈ B j := h.subset_ball hj hi hz
    have hij := h.isIsoOver_ratio hU' hi hj
    have h1 {z : M} (hz : z ∈ s (some i)) :
        G i (some j) z * ratio U' (some i) (some j) z (G j k z) =
          Λ i (ratio U (some i) (some j)) z * Λ j (ratio U (some j) k) z *
            (Λ i (ratio U' (some i) (some j)) z * Λ j (ratio U' (some j) k) z)⁻¹ := by
      have h2 : Λ i (ratio U' (some i) (some j)) z ≠ 0 := norm_ne_zero_iff.1 (by
        simp [(h.hasLifts i).norm_eq hij (hzi hz)])
      rw [(h.hasLifts i).apply_eq hij (hzi hz)]
      simp [G, mul_assoc, h2]
    have h2 : EqOn (fun z => G i (some j) z * ratio U' (some i) (some j) z (G j k z)) (G i k)
        (s (some i)) := by
      refine eqOn_of_eq_or_neg (F := F) (h.isPreconnected i) (fun z hz => ?_)
        (fun z hz => hG hi hk (hzi hz)) (fun z hz => ?_) (h.mem i) ?_
      · exact isSmoothAt_mul (hG hi hj (hzi hz)).1
          (hij.isSmoothAt (hzi hz) (hG hj hk (hzj hz)).1)
      · rw [h1 hz]
        obtain h3 | h3 := h.mul_eq_or hU hi hj hk hz <;>
          obtain h4 | h4 := h.mul_eq_or hU' hi hj hk hz <;> simp [h3, h4, G]
      · show G i (some j) (y i) * ratio U' (some i) (some j) (y i) (G j k (y i)) = _
        rw [h1 (h.mem i)]
        obtain h3 | h3 := h.mul_eq_or hU hi hj hk (h.mem i)
        · rw [h3, (hΛ i j k).1 h3]
        · obtain h4 | h4 := h.mul_eq_or hU' hi hj hk (h.mem i)
          · rw [(hΛ i j k).2 h4, h4]
          · simp [h3, h4, G]
    have hm := (hU' (some i)).map_mul x
    refine (U' (some i) x).injective ?_
    rw [hm, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    exact h2 hi

end Cells

variable [T2Space M] {C : Set M} {ι : Type} {l : Ultrafilter ι} {S : ι → MetricFrame I M 4}
  {F' : ∀ n, QuaternionBundle (S n)}

/-- **Finitely many bundles up to twists**: if the bundles `F' n` are the same as `F` near `C`, then
almost all of them are twists of each other, by functions which are one near `C'`. -/
theorem exists_isTwist {C' D : Set M} (hC' : IsClosed C') (hCC : C' ⊆ interior C)
    (hD : IsCompact D) (hCD : C'ᶜ ⊆ D) (h : ∀ n, (F' n).IsRelative F C) :
    ∃ (α : Type) (_ : Countable α) (s : Option α → Set M), C' ⊆ s none ∧ ∀ᶠ m in l, ∀ᶠ n in l,
      ∃ v : Option α → M → ℍ[ℝ], (F' n).IsTwist (F' m) s v ∧ ∀ x, v none x = 1 := by
  classical
  have := secondCountableTopology_quotient I M
  have := locallyCompactSpace_quotient I M
  have := locallyConnectedSpace_quotient I M
  have := TopologicalSpace.metrizableSpace_of_t3_secondCountable M
  obtain ⟨W, hW, hCW, hWC⟩ := normal_exists_closure_subset hC' isOpen_interior hCC
  choose O₁ hO₁ hxO₁ hA using F.exists_isIsoOver
  let O (x : M) : Set M := if x ∈ closure W then O₁ x ∩ interior C else O₁ x ∩ (closure W)ᶜ
  have hO (x : M) : O x ∈ 𝓝 x := by
    by_cases hx : x ∈ closure W
    · simp only [O, if_pos hx]
      exact ((hO₁ x).inter isOpen_interior).mem_nhds ⟨hxO₁ x, hWC hx⟩
    · simp only [O, if_neg hx]
      exact ((hO₁ x).inter isClosed_closure.isOpen_compl).mem_nhds ⟨hxO₁ x, hx⟩
  have hOO (x : M) : O x ⊆ O₁ x := by
    simp only [O]
    split_ifs <;> exact inter_subset_left
  obtain ⟨r, s, B, o, hDs, hs⟩ := exists_cells hD hO
    (p := fun B => IsOpen B ∧ ∃ σ P Λ, F.HasLifts B σ P Λ) fun x N hN => by
      obtain ⟨B, σ, P, Λ, hB, hx, hBN, h1⟩ := F.exists_hasLifts hN
      exact ⟨B, hB, hx, hBN, hB, σ, P, Λ, h1⟩
  choose hso hsc hsn hp hsB using hs
  choose y hy using hsn
  choose σ P Λ hΛ using fun i => (hp i).2
  let O' (k : Option (Fin r)) : Set M := k.elim (interior C) fun i => O₁ (o i)
  have h1 : F.IsCellSystem O' (fun k => k.elim W s) B y σ P Λ :=
    { isOpen := fun k => by
        obtain _ | i := k
        exacts [hW, hso i]
      subset := fun k => by
        obtain _ | i := k
        exacts [subset_closure.trans hWC,
          ((hsB i i ⟨y i, hy i, hy i⟩).1.trans (hsB i i ⟨y i, hy i, hy i⟩).2).trans (hOO _)]
      exists_mem := fun x => by
        by_cases hx : x ∈ C'
        · exact ⟨none, hCW hx⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.1 (hDs (hCD hx))
          exact ⟨some i, hi⟩
      isPreconnected := hsc
      mem := hy
      isOpen_ball := fun i => (hp i).1
      hasLifts := hΛ
      ball_subset := fun {i k x} hi hk => by
        obtain _ | j := k
        · have h2 := hsB i i ⟨x, hi, hi⟩
          by_cases hc : o i ∈ closure W
          · simp only [O, if_pos hc] at h2
            exact h2.2.trans inter_subset_right
          · simp only [O, if_neg hc] at h2
            exact absurd (subset_closure hk) (h2.2 (h2.1 hi)).2
        · exact (hsB i j ⟨x, hi, hk⟩).2.trans (hOO _)
      subset_ball := fun {i j x} hi hj => (hsB i j ⟨x, hi, hj⟩).1 }
  have h2 (n : ι) (k : Option (Fin r)) : ∃ U, (F' n).IsIsoOver F (O' k) U ∧
      (k = none → U = fun _ => .refl ℝ ℍ[ℝ]) := by
    obtain _ | i := k
    · obtain ⟨K, hK, -, hKC, hF⟩ := (h n).exists_isIdentification
      exact ⟨_, IsIsoOver.mono ⟨hK.isOpen_compl, 0, isBundleMap_of_isIdentification hF⟩
        isOpen_interior fun x hx hxK => disjoint_left.1 hKC hxK (interior_subset hx), fun _ => rfl⟩
    · obtain ⟨O, hO, U, b, hx, hU⟩ := (h n).exists_isBundleMap (o i)
      obtain ⟨U', hU'⟩ := hA (o i) (S n) (F' n) (h n).isIdentification_frame ⟨O, U, hx, hO, b, hU⟩
      exact ⟨U', hU', fun h => by simp at h⟩
  choose U hU hU0 using h2
  have hl (p : ι → Prop) : ∀ᶠ m in (l : Filter ι), ∀ᶠ n in l, (p n ↔ p m) := by
    obtain hp | hp := l.em p <;> filter_upwards [hp] with m hm <;> filter_upwards [hp] with n hn
    exacts [iff_of_true hn hm, iff_of_false hn hm]
  refine ⟨Fin r, inferInstance, fun k => k.elim W s, hCW, ?_⟩
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun k =>
    (eventually_all_finset (σ i)).2 fun a _ => hl fun n => P i a (ratio (U n) (some i) k),
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k => hl fun n =>
      Λ i (ratio (U n) (some i) (some j)) (y i) * Λ j (ratio (U n) (some j) k) (y i) =
        Λ i (ratio (U n) (some i) k) (y i)] with m hm hm'
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun k =>
    (eventually_all_finset (σ i)).2 (hm i k), eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_all.2 (hm' i j)] with n hn hn'
  exact h1.exists_isTwist (hU n) (hU m) ((hU0 n none rfl).trans (hU0 m none rfl).symm) hn hn'

end QuaternionBundle

end FurtherProofs.Orbifold
