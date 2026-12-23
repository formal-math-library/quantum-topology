/-
Conical points of a combination along a tree.
-/
import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace
import Canon.Lemmas.Kleinian.Chords
import Canon.Lemmas.Kleinian.Gluing.Combination

/-!
# Conical points of a combination along a tree

Every point of the sphere at infinity is either outside all the sets of the edges leaving some
vertex or lies in the nested sets along a ray of the tree.  A geodesic ending at a point of the
second kind crosses the walls formed by the chords of the frontiers of these sets, closer and
closer to its end when the walls are locally finite.  If the walls are near the orbit away from
cusp regions and the frontiers of these regions are near the orbit, such a geodesic has points
near the orbit arbitrarily far out or finally stays in one region.

## Main results

* `Kleinian.exists_axis_lt_mem_chords`: nested sets give walls across a geodesic near its end.
* `Kleinian.exists_near_or_stays_of_frequently`: the criterion for one geodesic.
* `Kleinian.exists_axis_of_isTreePairing`: the theorem.
-/

open Filter Topology Matrix Complex KleinMaskitCombination SimpleGraph
open scoped MatrixGroups

noncomputable section

namespace Kleinian

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- A connected set that meets a set and its complement meets the frontier. -/
theorem exists_mem_frontier {X : Type*} [TopologicalSpace X] {S β : Set X} (hS : IsPreconnected S)
    {a b : X} (ha : a ∈ S) (haβ : a ∈ β) (hb : b ∈ S) (hbβ : b ∉ β) :
    ∃ p ∈ S, p ∈ frontier β := by
  by_contra hcon
  push Not at hcon
  have hsub : S ⊆ interior β ∪ (closure β)ᶜ := fun p hp => by
    by_cases hc : p ∈ closure β
    · exact Or.inl (by_contra fun hi => hcon p hp ⟨hc, hi⟩)
    · exact Or.inr hc
  rcases hS.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset_closure) hsub with h | h
  · exact hbβ (interior_subset (h hb))
  · exact h ha (subset_closure haβ)

/-- Along a geodesic, a set containing one point and not another has a frontier point between
them. -/
theorem exists_axis_mem_frontier {β : Set UpperHalfSpace} (g : SL(2, ℂ)) {t t' : ℝ} (ht' : 0 < t')
    (h : t' ≤ t) (hin : g • UpperHalfSpace.mk 0 t (ht'.trans_le h) ∈ β)
    (hout : g • UpperHalfSpace.mk 0 t' ht' ∉ β) :
    ∃ s, ∃ hs : 0 < s, s ≤ t ∧ g • UpperHalfSpace.mk 0 s hs ∈ frontier β := by
  have := Subtype.preconnectedSpace (isPreconnected_Icc (a := t') (b := t))
  let f : Set.Icc t' t → UpperHalfSpace := fun s =>
    g • UpperHalfSpace.mk 0 s.1 (ht'.trans_le s.2.1)
  have hf : Continuous f := (isometry_smul UpperHalfSpace g).continuous.comp
    (UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff.2
      (continuous_const.prodMk continuous_subtype_val))
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := exists_mem_frontier (isPreconnected_range hf)
    ⟨⟨t, h, le_rfl⟩, rfl⟩ hin ⟨⟨t', le_rfl, h⟩, rfl⟩ hout
  exact ⟨s.1, ht'.trans_le s.2.1, s.2.2, hs⟩

/-- **Nested sets give walls near the end of a geodesic**: let `g` carry `0` into the interiors
of the sets `S n`, contained in the first, and `∞` outside the closure of the first.  If only
finitely many of the walls `chords (frontier (S n))` meet any ball, then the geodesic meets one
arbitrarily far out. -/
theorem exists_axis_lt_mem_chords {g : SL(2, ℂ)} {S : ℕ → Set (OnePoint ℂ)}
    (h0 : ∀ n, SpecialLinearGroup.toGL g • ((0 : ℂ) : OnePoint ℂ) ∈ interior (S n))
    (hsub : ∀ n, S n ⊆ S 0)
    (hinf : SpecialLinearGroup.toGL g • (OnePoint.infty : OnePoint ℂ) ∉ closure (S 0))
    (hfin : ∀ R, {n | ∃ p ∈ chords (frontier (S n)), dist basePoint p ≤ R}.Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n t, ∃ ht : 0 < t, t < ε ∧ g • UpperHalfSpace.mk 0 t ht ∈ chords (frontier (S n)) := by
  have hc : Continuous fun x : OnePoint ℂ => SpecialLinearGroup.toGL g • x :=
    OnePoint.continuous_gl_smul _
  have hcross : ∀ n, ∃ t, ∃ ht : 0 < t,
      UpperHalfSpace.mk 0 t ht ∈ chords ((SpecialLinearGroup.toGL g • ·) ⁻¹' frontier (S n)) := by
    intro n
    refine exists_axis_mem_chords ?_ ?_ fun P hP hP0 hPi => ?_
    · exact fun h => h.2 (h0 n)
    · exact fun h => hinf (closure_mono (hsub n) h.1)
    · obtain ⟨_, ⟨x, hx, rfl⟩, hxS⟩ := exists_mem_frontier (hP.image _ hc.continuousOn)
        ⟨_, hP0, rfl⟩ (interior_subset (h0 n)) ⟨_, hPi, rfl⟩
        fun h => hinf (subset_closure (hsub n h))
      exact ⟨x, hx, hxS⟩
  choose T hT hTmem using hcross
  have hwall : ∀ n, g • UpperHalfSpace.mk 0 (T n) (hT n) ∈ chords (frontier (S n)) :=
    fun n => smul_mem_chords (hTmem n) fun _ hx => hx
  set K : Set (OnePoint ℂ) := (SpecialLinearGroup.toGL g • ·) ⁻¹' closure (S 0) with hK
  have hKinf : OnePoint.infty ∉ K := hinf
  obtain ⟨R, hR⟩ := ((OnePoint.isClosed_iff_of_notMem hKinf).1
    (isClosed_closure.preimage hc)).2.isBounded.exists_norm_le
  have hTR : ∀ n, T n ≤ |R| := by
    intro n
    have h := normSq_add_sq_le_of_mem_chords (R := R) (fun x hx => ?_) (hTmem n)
    · simp only [mk_z, mk_t, map_zero, zero_add] at h
      nlinarith [sq_abs R, abs_nonneg R, hT n]
    · have hxK : x ∈ K := closure_mono (hsub n) hx.1
      induction x using OnePoint.rec with
      | infty => exact absurd hxK hKinf
      | coe v => exact ⟨v, rfl, hR v hxK⟩
  by_contra hcon
  push Not at hcon
  have hlow : ∀ n, ε ≤ T n := fun n => not_lt.1 fun h => hcon n (T n) (hT n) h (hwall n)
  set D := dist basePoint (g • basePoint) + 2 * (1 + Real.sqrt |R| + (Real.sqrt ε)⁻¹) ^ 2 with hD
  refine Set.infinite_univ ((hfin D).subset fun n _ => ⟨_, hwall n, ?_⟩)
  refine (dist_triangle _ (g • basePoint) _).trans ?_
  rw [dist_smul, hD, ← rescale_zero_smul_basePoint]
  gcongr
  refine dist_le_of_norm_entry_le fun a b => ?_
  have h1 : Real.sqrt (T n) ≤ Real.sqrt |R| := Real.sqrt_le_sqrt (hTR n)
  have h2 : (Real.sqrt (T n))⁻¹ ≤ (Real.sqrt ε)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.2 hε) (Real.sqrt_le_sqrt (hlow n))
  have h3 : 0 ≤ (Real.sqrt ε)⁻¹ := by positivity
  have h4 := Real.sqrt_nonneg |R|
  have e : ∀ t ht, rescale 0 t ht 0 0 = (Real.sqrt t : ℂ) ∧
      rescale 0 t ht 0 1 = 0 / Real.sqrt t ∧ rescale 0 t ht 1 0 = 0 ∧
      rescale 0 t ht 1 1 = (Real.sqrt t : ℂ)⁻¹ := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
  fin_cases a <;> fin_cases b <;> simp [e, abs_of_nonneg (Real.sqrt_nonneg _)] <;> linarith

/-- **A geodesic with points near the orbit or in regions far out**: if the regions have their
frontiers near the orbit, the geodesic has points near the orbit arbitrarily far out or finally
stays in one region. -/
theorem exists_near_or_stays_of_frequently {Γ : Subgroup SL(2, ℂ)} {g : SL(2, ℂ)} {C : ℝ}
    {𝔅 : Set (Set UpperHalfSpace)}
    (hnear : ∀ ε > 0, ∃ t, ∃ ht : 0 < t, t < ε ∧
      ((∃ δ ∈ Γ, dist (δ • basePoint) (g • UpperHalfSpace.mk 0 t ht) ≤ C) ∨
        ∃ β ∈ 𝔅, g • UpperHalfSpace.mk 0 t ht ∈ β))
    (hexit : ∀ β ∈ 𝔅, ∀ p ∈ frontier β, ∃ δ ∈ Γ, dist (δ • basePoint) p ≤ C) :
    (∀ ε > 0, ∃ t, ∃ ht : 0 < t, t < ε ∧
      ∃ δ ∈ Γ, dist (δ • basePoint) (g • UpperHalfSpace.mk 0 t ht) ≤ C) ∨
    ∃ β ∈ 𝔅, ∃ t₀ > 0, ∀ t (ht : 0 < t), t ≤ t₀ → g • UpperHalfSpace.mk 0 t ht ∈ β := by
  refine or_iff_not_imp_right.2 fun hout ε hε => ?_
  obtain ⟨t, ht, htε, ⟨δ, hδ, hd⟩ | ⟨β, hβ, hmem⟩⟩ := hnear ε hε
  · exact ⟨t, ht, htε, δ, hδ, hd⟩
  obtain ⟨t', ht', htle, hnot⟩ : ∃ t', ∃ ht' : 0 < t', t' ≤ t ∧
      g • UpperHalfSpace.mk 0 t' ht' ∉ β := by
    by_contra hcon
    push Not at hcon
    exact hout ⟨β, hβ, t, ht, hcon⟩
  obtain ⟨s, hs, hsle, hfr⟩ := exists_axis_mem_frontier g ht' htle hmem hnot
  obtain ⟨δ, hδ, hd⟩ := hexit β hβ _ hfr
  exact ⟨s, hs, hsle.trans_lt htε, δ, hδ, hd⟩

/-- **Nested points of a combination along a tree**: if the walls lie near the orbit or in the
regions `𝔅` and are locally finite, and the frontiers of the regions are near the orbit, then a
point that is in some set at every vertex ends a geodesic which is near the orbit arbitrarily far
out or finally stays in one region. -/
theorem exists_axis_of_isTreePairing {V W G : Type*} [Group W] [MulAction W V] [Group G]
    [MulAction G (OnePoint ℂ)] {T : SimpleGraph V} {ρ : W →* G}
    {D : V → V → Set (OnePoint ℂ)} (hP : IsTreePairing T ρ D) {Γ : Subgroup SL(2, ℂ)}
    {C : ℝ} {𝔅 : Set (Set UpperHalfSpace)}
    (hW : ∀ x y, T.Adj x y → ∀ p ∈ chords (frontier (D x y)),
      (∃ δ ∈ Γ, dist (δ • basePoint) p ≤ C) ∨ ∃ β ∈ 𝔅, p ∈ β)
    (hfin : ∀ R, {e : V × V | T.Adj e.1 e.2 ∧
      ∃ p ∈ chords (frontier (D e.1 e.2)), dist basePoint p ≤ R}.Finite)
    (hexit : ∀ β ∈ 𝔅, ∀ p ∈ frontier β, ∃ δ ∈ Γ, dist (δ • basePoint) p ≤ C)
    {a : OnePoint ℂ} (ha : ∀ x, ∃ y, T.Adj x y ∧ a ∈ D x y) :
    ∃ g : SL(2, ℂ), moebiusAtInfinity g ((0 : ℂ) : OnePoint ℂ) = a ∧
      ((∀ ε > 0, ∃ t, ∃ ht : 0 < t, t < ε ∧
          ∃ δ ∈ Γ, dist (δ • basePoint) (g • UpperHalfSpace.mk 0 t ht) ≤ C) ∨
        ∃ β ∈ 𝔅, ∃ t₀ > 0, ∀ t (ht : 0 < t), t ≤ t₀ → g • UpperHalfSpace.mk 0 t ht ∈ β) := by
  choose next hnext hmem using ha
  -- the ray
  set v : ℕ → V := fun n => next^[n] hP.isTree.connected.nonempty.some with hv
  have hvs : ∀ n, v (n + 1) = next (v n) := fun n => Function.iterate_succ_apply' _ _ _
  have hadj : ∀ n, T.Adj (v n) (v (n + 1)) := fun n => hvs n ▸ hnext (v n)
  have hin : ∀ n, a ∈ D (v n) (v (n + 1)) := fun n => hvs n ▸ hmem (v n)
  have hback : ∀ n, v n ≠ v (n + 2) := fun n h => by
    have h' := hin (n + 1)
    rw [show v (n + 1 + 1) = v n from h.symm] at h'
    exact (hP.disjoint (hadj n)).notMem_of_mem_left (hin n) h'
  have hsub : ∀ {m n}, m ≤ n → D (v n) (v (n + 1)) ⊆ D (v m) (v (m + 1)) := by
    intro m n h
    induction h with
    | refl => rfl
    | @step k _ ih => exact (hP.subset (hadj k) (hadj (k + 1)) (hback k)).trans ih
  have hinj : Function.Injective fun n => (v n, v (n + 1)) := by
    intro m n (h : (v m, v (m + 1)) = (v n, v (n + 1)))
    by_contra hne
    wlog hlt : m < n generalizing m n with H
    · exact H h.symm (Ne.symm hne) (by omega)
    have h' := hsub (m := m + 1) (show m + 1 ≤ n by omega)
    rw [Prod.mk.injEq] at h
    rw [← h.1, ← h.2] at h'
    exact hP.not_subset_closure (hadj m) (hadj (m + 1)) (hback m) (h'.trans subset_closure)
  -- a point outside the first closure
  obtain ⟨w, hw⟩ := hP.nonempty (hadj 0).symm
  have hwout : w ∉ closure (D (v 0) (v 1)) :=
    ((hP.disjoint (hadj 0)).closure_left (hP.isOpen (hadj 0).symm)).notMem_of_mem_right hw
  have haw : w ≠ a := fun e => hwout (e ▸ subset_closure (hin 0))
  obtain ⟨g, hginf, hg0⟩ := exists_moebiusAtInfinity_eq haw
  refine ⟨g, hg0, exists_near_or_stays_of_frequently (fun ε hε => ?_) hexit⟩
  rw [moebiusAtInfinity] at hg0 hginf
  obtain ⟨n, t, ht, htε, hp⟩ := exists_axis_lt_mem_chords (g := g)
    (S := fun n => D (v n) (v (n + 1)))
    (fun n => by rw [hg0, (hP.isOpen (hadj n)).interior_eq]; exact hin n)
    (fun n => hsub (Nat.zero_le n))
    (by rw [hginf]; exact hwout)
    (fun R => ((hfin R).preimage hinj.injOn).subset fun n hn => ⟨hadj n, hn⟩) hε
  exact ⟨t, ht, htε, hW _ _ (hadj n) _ hp⟩

end Kleinian
