/-
Minimal cycles of triangles through two given triangles of a triangulated four-manifold.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.SmallSets
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.MinimalCycle
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Skeleton
import Mathlib.Data.Matrix.Mul

/-!
# Minimal cycles through two triangles

The boundary of a tetrahedron is a minimal cycle modulo two of triangles.  Let an open connected
part of a triangulated four-manifold be given, and let a space of cycles contain the boundaries of
all tetrahedra which meet it.  Then any two triangles which meet it lie in one minimal cycle: the
part stays connected without the triangles, and neighbouring tetrahedra have a common triangle.

## Main definitions

* `HandleCalculus.Gompf.incidence`: the incidence matrix of triangles and edges modulo two.

## Main results

* `HandleCalculus.Gompf.isMinimalCycle_boundary`: the boundary of a tetrahedron.
* `HandleCalculus.Gompf.exists_isMinimalCycle_of_isPreconnected`: the cycle through two triangles.
-/

open Set Function Topology
open HandleCalculus.Wall (ClosedFour)
open AbstractSimplicialComplex (closedFace closedFace_subset_realization)
open EulerVect (coords carrier mem_carrier_iff_pos mem_simplex_iff_carrier_subset
  carrier_subset_iff extendMap coords_extendMap)
open scoped Manifold ContDiff Matrix

noncomputable section

namespace HandleCalculus.Gompf

section Incidence

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- The incidence of triangles and edges modulo two. -/
def incidence (T : TriangulationB X) : Matrix (T.Simplex 2) (T.Simplex 1) (ZMod 2) :=
  fun s t => if t.1 ⊆ s.1 then 1 else 0

/-- A simplex with at least `k + 1` vertices has a face with `k + 1` vertices that contains a given
smaller face. -/
theorem exists_simplex_between {k : ℕ} {r u : Finset (Fin T.numVertices)} (hu : u ∈ T.faces)
    (hru : r ⊆ u) (hr : r.card ≤ k + 1) (hk : k + 1 ≤ u.card) :
    ∃ s : T.Simplex k, r ⊆ s.1 ∧ s.1 ⊆ u := by
  obtain ⟨s, h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq hru hr hk
  exact ⟨⟨s, T.down_closed u hu s h2 (Finset.card_pos.1 (by omega)), h3⟩, h1, h2⟩

/-- **The boundary of a tetrahedron is a minimal cycle.** -/
theorem isMinimalCycle_boundary {Z : Submodule (ZMod 2) (T.Simplex 2 → ZMod 2)}
    (hZ : ∀ z ∈ Z, z ᵥ* incidence T = 0) (τ : T.Simplex 3)
    (hτ : (fun s => if s.1 ⊆ τ.1 then 1 else 0) ∈ Z) :
    IsMinimalCycle Z fun s => if s.1 ⊆ τ.1 then 1 else 0 := by
  have hmem : ∀ s : T.Simplex 2, (if s.1 ⊆ τ.1 then (1 : ZMod 2) else 0) ≠ 0 ↔ s.1 ⊆ τ.1 :=
    fun s => by simp
  refine ⟨hτ, fun h => ?_, fun y hy hy0 hs => funext fun s => ?_⟩
  · obtain ⟨s, -, hs⟩ := exists_simplex_between (T := T) (k := 2) τ.2.1 (Finset.empty_subset _)
      (by simp) (by rw [τ.2.2]; omega)
    exact (hmem s).2 hs (congrFun h s)
  · obtain ⟨s₀, h0⟩ := Function.ne_iff.1 hy0
    have h0τ : s₀.1 ⊆ τ.1 := (hmem s₀).1 (hs h0)
    by_cases hsτ : s.1 ⊆ τ.1
    · rw [if_pos hsτ]
      by_cases hss : s = s₀
      · exact hss ▸ eq_one_of_ne_zero h0
      -- the common edge
      have hne : s.1 ≠ s₀.1 := fun h => hss (Subtype.ext h)
      have hu : (s.1 ∪ s₀.1).card ≤ 4 :=
        (Finset.card_le_card (Finset.union_subset hsτ h0τ)).trans_eq τ.2.2
      have hi := Finset.card_union_add_card_inter s.1 s₀.1
      rw [s.2.2, s₀.2.2] at hi
      have hi2 : (s.1 ∩ s₀.1).card = 2 := by
        refine le_antisymm (Nat.le_of_lt_succ (lt_of_le_of_ne
          ((Finset.card_le_card Finset.inter_subset_left).trans_eq s.2.2) fun h => hne ?_))
          (by omega)
        have h1 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := s.1)
          (s₂ := s₀.1)) (by rw [s.2.2, h])
        exact Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 h1) (by rw [s.2.2, s₀.2.2])
      have hτu : s.1 ∪ s₀.1 = τ.1 := Finset.eq_of_subset_of_card_le
        (Finset.union_subset hsτ h0τ) (by rw [τ.2.2]; omega)
      let t : T.Simplex 1 := ⟨s.1 ∩ s₀.1, T.down_closed _ s.2.1 _ Finset.inter_subset_left
        (Finset.card_pos.1 (by omega)), hi2⟩
      have h1 : ∑ r, y r * incidence T r t = 0 := congrFun (hZ y hy) t
      rw [Finset.sum_eq_add s s₀ hss (fun r _ hr => ?_) (by simp) (by simp),
        show incidence T s t = 1 from if_pos Finset.inter_subset_left,
        show incidence T s₀ t = 1 from if_pos Finset.inter_subset_right, mul_one, mul_one,
        eq_one_of_ne_zero h0] at h1
      · exact (CharTwo.add_eq_zero).1 h1
      · by_cases htr : t.1 ⊆ r.1
        · rw [show y r = 0 from by_contra fun hyr => ?_, zero_mul]
          have hrτ : r.1 ⊆ τ.1 := (hmem r).1 (hs hyr)
          obtain ⟨a, har, hat⟩ := Finset.exists_mem_notMem_of_card_lt_card
            (show t.1.card < r.1.card by rw [t.2.2, r.2.2]; omega)
          have hir : insert a t.1 = r.1 := Finset.eq_of_subset_of_card_le
            (Finset.insert_subset har htr) (by rw [Finset.card_insert_of_notMem hat, t.2.2, r.2.2])
          have hcase : ∀ u : T.Simplex 2, t.1 ⊆ u.1 → a ∈ u.1 → r = u := fun u htu hau =>
            Subtype.ext (Finset.eq_of_subset_of_card_le (hir ▸ Finset.insert_subset hau htu)
              (by rw [r.2.2, u.2.2]))
          rcases Finset.mem_union.1 (hτu ▸ hrτ har) with h | h
          · exact hr.1 (hcase s Finset.inter_subset_left h)
          · exact hr.2 (hcase s₀ Finset.inter_subset_right h)
        · rw [show incidence T r t = 0 from if_neg htr, mul_zero]
    · rw [if_neg hsτ]
      exact by_contra fun h => hsτ ((hmem s).1 (hs h))

/-- Near each point of a simplex there are points of its interior. -/
theorem exists_mem_carrier_eq {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) {x : X}
    (hx : x ∈ T.simplex s) {A : Set X} (hA : IsOpen A) (hxA : x ∈ A) :
    ∃ y ∈ A, carrier T y = s := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨b, hb⟩ := EulerVect.exists_carrier_eq (T := T) hs
  let c : ℝ → Fin T.numVertices → ℝ := fun t => (1 - t) • coords T x + t • coords T b
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ closedFace s := fun t ht =>
    AbstractSimplicialComplex.convex_closedFace s (carrier_subset_iff.1
      (mem_simplex_iff_carrier_subset.1 hx)) (carrier_subset_iff.1 hb.le) (sub_nonneg.2 ht.2) ht.1
      (by ring)
  have hcont : ContinuousOn (extendMap T ∘ c) (Icc 0 1) :=
    EulerVect.continuousOn_extendMap.comp (by fun_prop) fun t ht =>
      closedFace_subset_realization _ hs (hc t ht)
  have h0 : (extendMap T ∘ c) 0 = x := by
    simp [c, EulerVect.extendMap_coords]
  have h1 : ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), (extendMap T ∘ c) t ∈ A :=
    (hcont 0 ⟨le_rfl, zero_le_one⟩).eventually_mem (h0 ▸ hA.mem_nhds hxA)
  obtain ⟨t, ht, ht0, ht1⟩ : ∃ t, (extendMap T ∘ c) t ∈ A ∧ 0 < t ∧ t ≤ 1 := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
    obtain ⟨ε, hε, h⟩ := h1
    refine ⟨min (ε / 2) 1, h ?_ ⟨by positivity, min_le_right _ _⟩, by positivity, min_le_right _ _⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  refine ⟨_, ht, Finset.Subset.antisymm (carrier_subset_iff.2 ?_) fun i hi => ?_⟩
  · rw [comp_apply, coords_extendMap hs (hc t ⟨ht0.le, ht1⟩)]
    exact hc t ⟨ht0.le, ht1⟩
  · rw [mem_carrier_iff_pos, comp_apply, coords_extendMap hs (hc t ⟨ht0.le, ht1⟩)]
    have h2 := mem_carrier_iff_pos.1 (hb ▸ hi)
    have h3 := (EulerVect.coords_mem_stdSimplex (T := T) x).1 i
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht1) h3) (mul_pos ht0 h2)

end Incidence

variable {N : ClosedFour} {T : TriangulationB N.carrier} {A : Set N.carrier}

/-- Near each point of a triangle there are points of larger simplices. -/
theorem exists_mem_ssubset_carrier (hT : T.IsOfClass (𝓡∂ 4) ∞) (s : T.Simplex 2) (hA : IsOpen A)
    (hs : (T.simplex s.1 ∩ A).Nonempty) : ∃ y ∈ A, s.1 ⊂ carrier T y := by
  obtain ⟨x, hxs, hxA⟩ := hs
  obtain ⟨x, hxA, hx⟩ := exists_mem_carrier_eq s.2.1 hxs hA hxA
  obtain ⟨φ, h1, h2, h3, h4, -⟩ := exists_isCellTube_simplex hT s (l := 2) rfl
    (isOpen_compl_singleton (x := x)) fun y hy h => hy.ne (h ▸ hx)
  obtain ⟨⟨w, v⟩, ⟨-, hv : v = 0⟩, rfl⟩ :=
    (h4 (mem_simplex_iff_carrier_subset.2 hx.le)).resolve_left fun h => h rfl
  subst hv
  have hc : Continuous fun v => φ (w, v) :=
    h1.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)
  obtain ⟨v, hv, hv0⟩ := (dense_compl_singleton (0 : EuclideanSpace ℝ (Fin 2))).inter_open_nonempty
    _ (hA.preimage hc) ⟨0, hxA⟩
  exact ⟨_, hv, (h2 _).ssubset_of_not_subset fun h =>
    hv0 ((h3 _).1 (mem_simplex_iff_carrier_subset.2 h))⟩

/-- An open connected set stays connected without the triangles of a triangulation. -/
theorem isPreconnected_diff_skeleton (hT : T.IsOfClass (𝓡∂ 4) ∞) (hA : IsOpen A)
    (hAc : IsPreconnected A) : IsPreconnected (A \ skeleton T 3) := by
  let f : (Σ k : Fin 3, T.Simplex k) → EuclideanSpace ℝ (Fin 2) → N.carrier := fun i w =>
    simplexDisc i.2 (WithLp.toLp 2 fun j => w (Fin.castLE (Nat.le_of_lt_succ i.1.2) j))
  refine Goldman.CompactErgodicity.isPreconnected_sdiff_of_subset_iUnion_image (I := 𝓡∂ 4)
    (P := EuclideanSpace ℝ (Fin 2)) (f := f) (D := fun _ => univ) (by simp) hA hAc
    (fun x _ => HandleCalculus.Wall.isInteriorPoint x) (fun _ => isOpen_univ) (fun i => ?_) ?_
  · refine (((contMDiff_simplexDisc hT).of_le (by simp)).comp
      (ContDiff.contMDiff (contDiff_euclidean.2 fun j => ?_))).contMDiffOn
    exact (EuclideanSpace.proj (Fin.castLE _ j) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  · rintro x ⟨hx, -⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (EulerVect.carrier_nonempty (T := T) x).card_pos.ne'
    have hk3 : k < 3 := Nat.lt_of_succ_le (hk ▸ hx)
    let s : T.Simplex k := ⟨carrier T x, EulerVect.carrier_mem_faces x, hk⟩
    refine mem_iUnion.2 ⟨⟨⟨k, hk3⟩, s⟩, WithLp.toLp 2 fun j =>
      if h : (j : ℕ) < k then logCoords s x ⟨j, h⟩ else 0, trivial, ?_⟩
    refine Eq.trans ?_ (simplexDisc_logCoords (s := s) rfl)
    refine congrArg (simplexDisc s) (PiLp.ext fun j => ?_)
    exact dif_pos j.2

/-- **A minimal cycle through two triangles.**  Let an open connected part of a triangulated
four-manifold be given.  If a space of cycles contains the boundaries of all tetrahedra which meet
it, then any two triangles which meet it lie in a minimal cycle. -/
theorem exists_isMinimalCycle_of_isPreconnected (hT : T.IsOfClass (𝓡∂ 4) ∞) (hA : IsOpen A)
    (hAc : IsPreconnected A) {Z : Submodule (ZMod 2) (T.Simplex 2 → ZMod 2)}
    (hZ : ∀ z ∈ Z, z ᵥ* incidence T = 0)
    (hZA : ∀ τ : T.Simplex 3, (T.simplex τ.1 ∩ A).Nonempty →
      (fun s => if s.1 ⊆ τ.1 then 1 else 0) ∈ Z) {s s' : T.Simplex 2}
    (hs : (T.simplex s.1 ∩ A).Nonempty) (hs' : (T.simplex s'.1 ∩ A).Nonempty) :
    ∃ z, IsMinimalCycle Z z ∧ z s ≠ 0 ∧ z s' ≠ 0 := by
  let R (r r' : T.Simplex 2) : Prop := ∃ z, IsMinimalCycle Z z ∧ z r ≠ 0 ∧ z r' ≠ 0
  have hR : ∀ {r r' r''}, R r r' → R r' r'' → R r r'' := fun ⟨y, hy, h1, h2⟩ ⟨z, hz, h3, h4⟩ =>
    hy.exists_common hz h1 h2 h3 h4
  have hRτ : ∀ τ : T.Simplex 3, (T.simplex τ.1 ∩ A).Nonempty → ∀ r r' : T.Simplex 2, r.1 ⊆ τ.1 →
      r'.1 ⊆ τ.1 → R r r' := fun τ hτ r r' hr hr' =>
    ⟨_, isMinimalCycle_boundary hZ τ (hZA τ hτ), by simp [hr], by simp [hr']⟩
  have h5 : ∀ x, (carrier T x).card ≤ 5 := fun x => (skeleton_five hT).superset (mem_univ x)
  -- two tetrahedra of a simplex
  have hττ : ∀ (x : N.carrier) (τ τ' : T.Simplex 3), τ.1 ⊆ carrier T x → τ'.1 ⊆ carrier T x →
      ∃ r : T.Simplex 2, r.1 ⊆ τ.1 ∧ r.1 ⊆ τ'.1 := fun x τ τ' h h' => by
    have h1 := Finset.card_union_add_card_inter τ.1 τ'.1
    have h2 := (Finset.card_le_card (Finset.union_subset h h')).trans (h5 x)
    rw [τ.2.2, τ'.2.2] at h1
    obtain ⟨r, hr, hr3⟩ := Finset.exists_subset_card_eq (show 3 ≤ (τ.1 ∩ τ'.1).card by omega)
    exact ⟨⟨r, T.down_closed _ τ.2.1 _ (hr.trans Finset.inter_subset_left)
      (Finset.card_pos.1 (by omega)), hr3⟩, hr.trans Finset.inter_subset_left,
      hr.trans Finset.inter_subset_right⟩
  let P : N.carrier → Prop := fun x => ∃ τ : T.Simplex 3, τ.1 ⊆ carrier T x ∧
    (T.simplex τ.1 ∩ A).Nonempty ∧ ∀ r : T.Simplex 2, r.1 ⊆ τ.1 → R s r
  -- a point near a triangle
  have hnear : ∀ r : T.Simplex 2, (T.simplex r.1 ∩ A).Nonempty → ∃ y ∈ A \ skeleton T 3,
      ∃ τ : T.Simplex 3, r.1 ⊆ τ.1 ∧ τ.1 ⊆ carrier T y ∧ (T.simplex τ.1 ∩ A).Nonempty := by
    intro r hr
    obtain ⟨y, hy, hry⟩ := exists_mem_ssubset_carrier hT r hA hr
    have h4 := Finset.card_lt_card hry
    rw [r.2.2] at h4
    obtain ⟨τ, h1, h2⟩ := exists_simplex_between (k := 3) (EulerVect.carrier_mem_faces y) hry.1
      (by rw [r.2.2]; omega) h4
    obtain ⟨x, hx, hxA⟩ := hr
    exact ⟨y, ⟨hy, fun h => absurd (show (carrier T y).card ≤ 3 from h) (by omega)⟩, τ, h1, h2, x,
      mem_simplex_iff_carrier_subset.2 ((mem_simplex_iff_carrier_subset.1 hx).trans h1), hxA⟩
  -- the property is locally constant
  have hloc : ∀ x ∈ A \ skeleton T 3, ∀ y, carrier T x ⊆ carrier T y → P y → P x := by
    rintro x ⟨hxA, hx⟩ y hxy ⟨τ, h1, h2, h3⟩
    have hx3 : 3 < (carrier T x).card := not_le.1 hx
    by_cases hx4 : (carrier T x).card = 4
    · let τ' : T.Simplex 3 := ⟨carrier T x, EulerVect.carrier_mem_faces x, hx4⟩
      have hτ' : (T.simplex τ'.1 ∩ A).Nonempty :=
        ⟨x, mem_simplex_iff_carrier_subset.2 subset_rfl, hxA⟩
      obtain ⟨r, hr, hr'⟩ := hττ y τ τ' h1 hxy
      exact ⟨τ', subset_rfl, hτ', fun r' h => hR (h3 r hr) (hRτ τ' hτ' r r' hr' h)⟩
    · exact ⟨τ, (Finset.eq_of_subset_of_card_le hxy ((h5 y).trans (by omega))).symm ▸ h1, h2, h3⟩
  obtain ⟨y, hy, τ, h1, h2, h3⟩ := hnear s hs
  obtain ⟨y', hy', τ', h1', h2', h3'⟩ := hnear s' hs'
  have hPy : P y := ⟨τ, h2, h3, fun r hr => hRτ τ h3 s r h1 hr⟩
  have hPy' : P y' := by
    by_contra hn
    let U (Q : N.carrier → Prop) : Set N.carrier :=
      ⋃ x ∈ {x ∈ A \ skeleton T 3 | Q x}, {z | carrier T x ⊆ carrier T z}
    have hU : ∀ Q, IsOpen (U Q) := fun Q =>
      isOpen_biUnion fun x _ => EulerVect.isOpen_setOf_subset_carrier _
    have hmem : ∀ {Q : N.carrier → Prop} {x}, x ∈ A \ skeleton T 3 → Q x → x ∈ U Q :=
      fun hx h => mem_biUnion ⟨hx, h⟩ (mem_ofPred.2 subset_rfl)
    obtain ⟨z, -, hz, hz'⟩ := isPreconnected_diff_skeleton hT hA hAc (U P) (U fun x => ¬P x) (hU _)
      (hU _) (fun x hx => (em (P x)).imp (hmem hx) (hmem hx)) ⟨y, hy, hmem hy hPy⟩
      ⟨y', hy', hmem hy' hn⟩
    obtain ⟨x, ⟨-, τ, h4, h5⟩, hxz⟩ := mem_iUnion₂.1 hz
    obtain ⟨x', ⟨hx', hn'⟩, hxz'⟩ := mem_iUnion₂.1 hz'
    exact hn' (hloc x' hx' z hxz' ⟨τ, h4.trans hxz, h5⟩)
  obtain ⟨τ, h4, h5, h6⟩ := hPy'
  obtain ⟨r, hr, hr'⟩ := hττ y' τ τ' h4 h2'
  exact hR (h6 r hr) (hRτ τ' h3' r s' hr' h1')

end HandleCalculus.Gompf
