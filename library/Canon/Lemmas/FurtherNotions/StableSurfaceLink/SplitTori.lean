/-
Two copies of a link in a thickened surface side by side, and the same with the second copy turned
over.
-/
import Canon.Lemmas.Knot.Concordance
import Canon.Lemmas.FurtherNotions.StableSurfaceLink.Handle
import Canon.Lemmas.FurtherNotions.StableSurfaceLink.SplitLinking
import Canon.Lemmas.Virtual.TwoMeridiansCoherent

/-!
# Two copies of a link side by side

The relation of stable equivalence of the library allows disconnected surfaces on the way, and on a
disconnected surface an oriented diffeomorphism of the thickened surface can turn over one component
alone.  This file shows that the stable equivalence through connected surfaces is finer, also for
links in connected thickened surfaces.

## Main definitions

* `double`: two copies of a link in a thickened surface side by side.
* `turnedDouble`: the same with the second copy turned over.

## Main results

* `exists_connected_handle`: a link in a thickened surface with two components is a destabilisation
  of one in a connected surface.
* `exists_orientedStablyDiffeomorphic_not_connected`: two links in connected thickened surfaces
  which are stably equivalent, but not through connected surfaces.
-/

open scoped Manifold ContDiff
open Set Topology Virtual Virtual.SurfaceLink

noncomputable section

namespace FurtherNotions.StableSurfaceLink

section Double

variable (P : SurfaceLink)

/-- The inclusion of the first or of the second copy of a thickened surface in the disjoint union
of the two. -/
def side (b : Bool) (p : P.S × unitInterval) : (P.S ⊕ P.S) × unitInterval :=
  (if b then Sum.inr p.1 else Sum.inl p.1, p.2)

/-- The inclusion of a copy is smooth. -/
theorem contMDiff_side (b : Bool) :
    ContMDiff (P.model.prod (𝓡∂ 1)) (P.model.prod (𝓡∂ 1)) ∞ (side P b) := by
  cases b
  · exact (ContMDiff.inl.comp contMDiff_fst).prodMk contMDiff_snd
  · exact (ContMDiff.inr.comp contMDiff_fst).prodMk contMDiff_snd

/-- The inclusion of a copy is an immersion. -/
theorem injective_mfderiv_side (b : Bool) (p : P.S × unitInterval) :
    Function.Injective (mfderiv (P.model.prod (𝓡∂ 1)) (P.model.prod (𝓡∂ 1)) (side P b) p) := by
  have hr : ContMDiff (P.model.prod (𝓡∂ 1)) (P.model.prod (𝓡∂ 1)) ∞
      (fun q : (P.S ⊕ P.S) × unitInterval => (Sum.elim id id q.1, q.2)) :=
    ((contMDiff_id.sumElim contMDiff_id).comp contMDiff_fst).prodMk contMDiff_snd
  refine Knot.Annulus.injective_mfderiv_of_leftInverse
    ((contMDiff_side P b).mdifferentiable (by simp) p) (hr.mdifferentiable (by simp) _) fun q => ?_
  cases b <;> rfl

/-- The copies of two points of the surface agree only in one copy and for one point. -/
theorem fst_side_inj {b b' : Bool} {p q : P.S × unitInterval}
    (h : (side P b p).1 = (side P b' q).1) : b = b' ∧ p.1 = q.1 := by
  cases b <;> cases b'
  · exact ⟨rfl, Sum.inl_injective h⟩
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact ⟨rfl, Sum.inr_injective h⟩

/-- The components of two copies of a link: those of the one and those of the other. -/
def doubleIndex (n : ℕ) : Fin (2 * n) ≃ Bool × Fin n :=
  finProdFinEquiv.symm.trans (finTwoEquiv.prodCongr (Equiv.refl _))

/-- Two copies of a link in a thickened surface side by side, on the disjoint union of two copies of
the surface. -/
def double : SurfaceLink where
  E := P.E
  H := P.H
  model := P.model
  finrank_eq := P.finrank_eq
  S := P.S ⊕ P.S
  orientation := P.orientation.sum P.orientation
  n := 2 * P.n
  link :=
    { toFun := fun k t => side P (doubleIndex P.n k).1 (P.link (doubleIndex P.n k).2 t)
      contMDiff' := fun k => P.link.contMDiff_comp_left (contMDiff_side P _) _
      periodic' := fun k => P.link.periodic_comp_left _ _
      mfderiv_ne_zero' := fun k =>
        P.link.mfderiv_comp_left_ne_zero (contMDiff_side P _) (injective_mfderiv_side P _) _
      injective' := fun k l s t h => by
        have h0 := congrArg Prod.snd h
        obtain ⟨h1, h2⟩ := fst_side_inj P (congrArg Prod.fst h)
        obtain ⟨h3, h4⟩ := P.link.injective (Prod.ext h2 h0)
        exact ⟨(doubleIndex P.n).injective (Prod.ext h1 h3), h4⟩ }
  mem_interior k t := P.mem_interior _ t
  meets := by
    rintro ⟨x, s⟩
    obtain ⟨b, y, rfl⟩ : ∃ (b : Bool) (y : P.S), x = if b then Sum.inr y else Sum.inl y := by
      rcases x with y | y
      exacts [⟨false, y, rfl⟩, ⟨true, y, rfl⟩]
    obtain ⟨i, t, hit⟩ := P.meets (y, s)
    refine ⟨(doubleIndex P.n).symm (b, i), t, ?_⟩
    show side P (doubleIndex P.n ((doubleIndex P.n).symm (b, i))).1
      (P.link (doubleIndex P.n ((doubleIndex P.n).symm (b, i))).2 t) ∈ _
    rw [Equiv.apply_symm_apply]
    exact (isPreconnected_connectedComponent.image _
      (contMDiff_side P b).continuous.continuousOn).subset_connectedComponent
        ⟨_, mem_connectedComponent, rfl⟩ ⟨_, hit, rfl⟩

/-- The component of two copies of a link that belongs to the copy `b`. -/
theorem double_link (b : Bool) (i : Fin P.n) (t : ℝ) :
    (double P).link ((doubleIndex P.n).symm (b, i)) t = side P b (P.link i t) := by
  show side P (doubleIndex P.n ((doubleIndex P.n).symm (b, i))).1
      (P.link (doubleIndex P.n ((doubleIndex P.n).symm (b, i))).2 t) = _
  rw [Equiv.apply_symm_apply]

/-- Two copies of a link in a thickened surface side by side, the second one turned over. -/
def turnedDouble : SurfaceLink :=
  (double P).flipOn (U := range (Sum.inr : P.S → P.S ⊕ P.S)) isClopen_range_inr

/-- Turning the second copy over is an oriented diffeomorphism. -/
theorem isOrientedDiffeomorphic_turnedDouble :
    (double P).IsOrientedDiffeomorphic (turnedDouble P) :=
  ⟨(double P).flipDiffeo isClopen_range_inr, Equiv.refl _,
    (double P).preserves_flipDiffeo isClopen_range_inr, fun _ _ => rfl⟩

/-- The components of two copies of a link, the second one turned over. -/
theorem turnedDouble_link (b : Bool) (i : Fin P.n) (t : ℝ) :
    (turnedDouble P).link ((doubleIndex P.n).symm (b, i)) t =
      side P b (if b then turn P.S (P.link i t) else P.link i t) := by
  show (double P).flipMap _ ((double P).link ((doubleIndex P.n).symm (b, i)) t) = _
  rw [double_link]
  cases b
  · exact flipMap_of_notMem _ (by rintro ⟨x, hx⟩; exact Sum.inr_ne_inl hx)
  · exact flipMap_of_mem _ ⟨_, rfl⟩

end Double

variable {P : SurfaceLink}

/-- A curve which passes over `α` has a point above, or on, a point of `α`. -/
theorem PassesOver.exists_le {S : Type*} [TopologicalSpace S] {α γ : ℝ → S × unitInterval}
    (h : PassesOver α γ) (hγ : Continuous γ) (hper : Function.Periodic γ (2 * Real.pi)) :
    ∃ u t, (α u).1 = (γ t).1 ∧ (α u).2 ≤ (γ t).2 := by
  by_contra h0
  refine not_passesOver_of_lowered hγ hper ?_ h
  rintro t s hs ⟨u, hu⟩
  have h1 : (α u).1 = (γ t).1 := by rw [hu]
  have h2 : (α u).2 = s := by rw [hu]
  exact h0 ⟨u, t, h1, h2.trans_le hs⟩

/-- Suppose that every crossing of a link has the component `i₀` below.  Two copies of the link, of
which one is seen from below and the other from above, do not have two components under two
others each. -/
theorem not_hasTwoLow_of_split {i₀ : Fin P.n}
    (hlow : ∀ i j t u, (P.link i u).1 = (P.link j t).1 → (P.link i u).2 ≤ (P.link j t).2 →
      i = i₀ ∨ i = j) (ε : Bool) {L : Fin (2 * P.n) → ℝ → (P.S ⊕ P.S) × unitInterval}
    (hc : ∀ k, Continuous (L k)) (hper : ∀ k, Function.Periodic (L k) (2 * Real.pi))
    (hL : ∀ b i t, L ((doubleIndex P.n).symm (b, i)) t =
      side P b (if b = ε then P.link i t else turn P.S (P.link i t))) : ¬ HasTwoLow L := by
  have key : ∀ k, IsLow L k → k = (doubleIndex P.n).symm (ε, i₀) := by
    rintro k ⟨j, j', hj, hj', hjj, h, h'⟩
    obtain ⟨⟨b, i⟩, rfl⟩ := (doubleIndex P.n).symm.surjective k
    have hover : ∀ j, j ≠ (doubleIndex P.n).symm (b, i) →
        PassesOver (L ((doubleIndex P.n).symm (b, i))) (L j) →
          b = ε ∧ i = i₀ ∨ b ≠ ε ∧ j = (doubleIndex P.n).symm (b, i₀) := by
      intro j hj h
      obtain ⟨⟨c, l⟩, rfl⟩ := (doubleIndex P.n).symm.surjective j
      obtain ⟨u, t, h1, h2⟩ := h.exists_le (hc _) (hper _)
      rw [hL, hL] at h1 h2
      obtain ⟨rfl, h3⟩ := fst_side_inj P h1
      have hil : i ≠ l := fun h => hj (h ▸ rfl)
      by_cases hb : b = ε
      · simp only [if_pos hb] at h2 h3
        exact Or.inl ⟨hb, (hlow i l t u h3 h2).resolve_right hil⟩
      · simp only [if_neg hb] at h2 h3
        refine Or.inr ⟨hb, ?_⟩
        rw [(hlow l i u t h3.symm (unitInterval.symm_le_symm.1 h2)).resolve_right hil.symm]
    rcases hover j hj h with ⟨rfl, rfl⟩ | ⟨hb, h1⟩
    · rfl
    · rcases hover j' hj' h' with ⟨hb', -⟩ | ⟨-, h2⟩
      · exact absurd hb' hb
      · exact absurd (h1.trans h2.symm) hjj
  rintro ⟨k, k', hk, h, h'⟩
  exact hk ((key k h).trans (key k' h').symm)

/-- If every crossing of a link has the component `i₀` below, then two copies of the link, the
second one turned over, do not have two components under two others each, from whichever side they
are seen. -/
theorem not_isTwiceLow_turnedDouble {i₀ : Fin P.n}
    (hlow : ∀ i j t u, (P.link i u).1 = (P.link j t).1 → (P.link i u).2 ≤ (P.link j t).2 →
      i = i₀ ∨ i = j) : ¬ IsTwiceLow (turnedDouble P) := by
  have hc : ∀ k, Continuous ((turnedDouble P).link k) := fun k =>
    ((turnedDouble P).link.contMDiff k).continuous
  have hper := (turnedDouble P).link.periodic
  rintro (h | h)
  · refine not_hasTwoLow_of_split hlow false hc hper (fun b i t => ?_) h
    refine (turnedDouble_link P b i t).trans ?_
    cases b <;> rfl
  · refine not_hasTwoLow_of_split hlow true (fun k => (turn _).continuous.comp (hc k))
      (fun k t => congrArg (turn _) (hper k t)) (fun b i t => ?_) h
    refine (congrArg (turn (P.S ⊕ P.S)) (turnedDouble_link P b i t)).trans ?_
    cases b
    · rfl
    · exact congrArg (side P true) (turn_turn (P.link i t))

/-- If the component `i₀` of a link lies under two others, then two copies of the link have two
components under two others each. -/
theorem isTwiceLow_double {i₀ : Fin P.n} (h : IsLow (fun i => P.link i) i₀) :
    IsTwiceLow (double P) := by
  have hside : ∀ b i j, PassesOver (P.link i) (P.link j) →
      PassesOver ((double P).link ((doubleIndex P.n).symm (b, i)))
        ((double P).link ((doubleIndex P.n).symm (b, j))) := by
    intro b i j hij
    rw [funext (double_link P b i), funext (double_link P b j)]
    have : Nonempty P.S := ⟨(P.link i 0).1⟩
    have hcl : ∀ i, IsClosed (range (P.link i)) := fun i =>
      (P.link.isCompact_range_component i).isClosed
    have h0 : ∀ i t, (P.link i t).2 ≠ 0 := fun i t h0 => by
      have h1 := (P.mem_interior i t).1
      rw [h0] at h1
      exact lt_irrefl _ h1
    cases b
    · exact hij.image_openPartialHomeomorph (hcl i) (hcl j) (h0 i) (h0 j)
        (IsOpenEmbedding.inl.toOpenPartialHomeomorph (Sum.inl : P.S → P.S ⊕ P.S))
        (fun _ => mem_univ _) fun _ => mem_univ _
    · exact hij.image_openPartialHomeomorph (hcl i) (hcl j) (h0 i) (h0 j)
        (IsOpenEmbedding.inr.toOpenPartialHomeomorph (Sum.inr : P.S → P.S ⊕ P.S))
        (fun _ => mem_univ _) fun _ => mem_univ _
  obtain ⟨j, j', hj, hj', hjj, h₁, h₂⟩ := h
  have hne : ∀ b {i j : Fin P.n}, i ≠ j →
      (doubleIndex P.n).symm (b, i) ≠ (doubleIndex P.n).symm (b, j) := fun b i j hij h =>
    hij (congrArg Prod.snd ((doubleIndex P.n).symm.injective h))
  have hlow : ∀ b, IsLow (fun i => (double P).link i) ((doubleIndex P.n).symm (b, i₀)) := fun b =>
    ⟨_, _, hne b hj, hne b hj', hne b hjj, hside b _ _ h₁, hside b _ _ h₂⟩
  exact Or.inl ⟨_, _, fun h => Bool.false_ne_true
    (congrArg Prod.fst ((doubleIndex P.n).symm.injective h)), hlow false, hlow true⟩

open Witnesses

/-- Every crossing of two parallel meridians over the longitude has the longitude below. -/
theorem eq_zero_or_eq_of_le (i j : Fin 3) (t u : ℝ)
    (h : (twoMeridiansPair.link i u).1 = (twoMeridiansPair.link j t).1)
    (hle : (twoMeridiansPair.link i u).2 ≤ (twoMeridiansPair.link j t).2) : i = 0 ∨ i = j := by
  have h10 : ¬ twoThirds ≤ third := not_le.2 third_lt_twoThirds
  fin_cases i
  · exact Or.inl rfl
  · fin_cases j
    · exact absurd hle h10
    · exact Or.inr rfl
    · exact absurd (congrArg Prod.snd h) circle_one_ne_neg_one
  · fin_cases j
    · exact absurd hle h10
    · exact absurd (congrArg Prod.snd h).symm circle_one_ne_neg_one
    · exact Or.inr rfl

/-- The longitude lies under the two meridians. -/
theorem isLow_twoMeridiansPair : IsLow (fun i : Fin 3 => twoMeridiansPair.link i) 0 := by
  obtain ⟨i, f, hf, hf0, hf1, hw⟩ := isCoherentlyOverLinked_twoMeridiansPair
  have hover : ∀ j : Fin 3, j ≠ i →
      PassesOver (twoMeridiansPair.link i) (twoMeridiansPair.link j) := fun j hj =>
    ⟨f, 1, hf, hf0, hf1, one_ne_zero, hw j hj⟩
  have hi : i = (0 : Fin 3) := by
    obtain ⟨j, hj⟩ := exists_ne (α := Fin 3) i
    obtain ⟨u, t, h1, h2⟩ := (hover j hj).exists_le (twoMeridiansPair.link.contMDiff j).continuous
      (twoMeridiansPair.link.periodic j)
    exact (eq_zero_or_eq_of_le i j t u h1 h2).resolve_right hj.symm
  subst hi
  exact ⟨1, 2, by decide, by decide, by decide, hover 1 (by decide), hover 2 (by decide)⟩

/-- Connected thickened surfaces which a destabilisation cuts into two copies of the two meridians
over the longitude, and into the same two copies with the second one turned over: the two links are
stably equivalent through a disconnected surface, but not through connected ones. -/
theorem orientedStablyDiffeomorphic_and_not_connected {P Q : SurfaceLink}
    (hP : P.IsVerticalDestabilisation (double twoMeridiansPair))
    (hQ : Q.IsVerticalDestabilisation (turnedDouble twoMeridiansPair)) :
    P.OrientedStablyDiffeomorphic Q ∧ ¬ ConnectedStablyDiffeomorphic P Q := by
  refine ⟨?_, fun h => ?_⟩
  · exact .trans _ _ _ (.rel _ _ (Or.inr (Or.inr hP))) (.trans _ _ _
      (.rel _ _ (Or.inr (Or.inl (isOrientedDiffeomorphic_turnedDouble _))))
        (.symm _ _ (.rel _ _ (Or.inr (Or.inr hQ)))))
  · refine not_isTwiceLow_turnedDouble (P := twoMeridiansPair) (i₀ := (0 : Fin 3))
      eq_zero_or_eq_of_le ?_
    rw [← isTwiceLow_iff_of_isVerticalDestabilisation hQ, ← h.isTwiceLow_iff,
      isTwiceLow_iff_of_isVerticalDestabilisation hP]
    exact isTwiceLow_double isLow_twoMeridiansPair

/-- **Joining.**  If two points off the projection of a link in a thickened surface meet every
component of the surface, then the link is a destabilisation of one in a connected surface. -/
theorem exists_connected_handle (Q : SurfaceLink) {x y : Q.S} (hxy : x ≠ y)
    (hx : ∀ i t, (Q.link i t).1 ≠ x) (hy : ∀ i t, (Q.link i t).1 ≠ y)
    (hC : ∀ C : Set Q.S, IsClopen C → C.Nonempty → x ∈ C ∨ y ∈ C) :
    ∃ P : SurfaceLink, ConnectedSpace P.S ∧ P.IsVerticalDestabilisation Q := by
  have hK : IsClosed (Prod.fst '' Q.link.carrier) :=
    (Q.link.isCompact_carrier.image continuous_fst).isClosed
  have hmem : ∀ {z : Q.S}, (∀ i t, (Q.link i t).1 ≠ z) → z ∉ Prod.fst '' Q.link.carrier := by
    rintro z hz ⟨p, hp, h⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    exact hz i t h
  obtain ⟨P, c, g, hn, hcut, hc, hl, -, hx', hy'⟩ := exists_handle Q hK
    (fun i t => ⟨_, mem_iUnion_of_mem i (mem_range_self t), rfl⟩) (hmem hx) (hmem hy) hxy
  refine ⟨P, ?_, c, g, hn, hcut, hc, hl⟩
  have key : ∀ C : Set P.S, IsClopen C → Disjoint C c.carrier → C = ∅ := by
    intro C hC' hd
    by_contra h
    have hs : C ⊆ g.source := hcut.1 ▸ subset_compl_iff_disjoint_right.2 hd
    have ho : IsOpen (g '' C) :=
      g.toOpenPartialHomeomorph.isOpen_image_of_subset_source hC'.isOpen hs
    have hcl : IsClosed (g '' C) := (hC'.isClosed.isCompact.image_of_continuousOn
      (g.toOpenPartialHomeomorph.continuousOn.mono hs)).isClosed
    have ht : g '' C ⊆ g.target :=
      (image_mono hs).trans g.toOpenPartialHomeomorph.image_source_eq_target.subset
    rcases hC _ ⟨hcl, ho⟩ ((nonempty_iff_ne_empty.2 h).image g) with h' | h'
    exacts [hx' (ht h'), hy' (ht h')]
  have : Nonempty P.S := ⟨c 0 0⟩
  have : PreconnectedSpace P.S := preconnectedSpace_iff_clopen.2 fun s hs => by
    by_cases h : (c.carrier ∩ s).Nonempty
    · refine Or.inr (compl_empty_iff.1 (key _ hs.compl ?_))
      exact disjoint_compl_left_iff_subset.2
        ((isPreconnected_carrier_of_one c).subset_isClopen hs h)
    · exact Or.inl (key _ hs (disjoint_iff_inter_eq_empty.2
        (inter_comm s c.carrier ▸ not_nonempty_iff_eq_empty.1 h)))
  exact ⟨inferInstance⟩

/-- A point of the torus off the projection of the two meridians and the longitude. -/
def offPoint : Circle × Circle :=
  (-1, Circle.exp (Real.pi / 2))

/-- The projection of the link misses that point. -/
theorem fst_link_ne_offPoint (i : Fin 3) (t : ℝ) : (twoMeridiansPair.link i t).1 ≠ offPoint := by
  have hI : ((Circle.exp (Real.pi / 2) : Circle) : ℂ).im = 1 := by
    rw [Circle.coe_exp]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I, Complex.I_im]
  have key : ∀ c : Circle, (c : ℂ).im = 0 → c ≠ Circle.exp (Real.pi / 2) := by
    rintro c hc rfl
    exact one_ne_zero (hI.symm.trans hc)
  intro h
  fin_cases i
  · exact circle_one_ne_neg_one (congrArg Prod.fst h)
  · exact key 1 (by simp) (congrArg Prod.snd h)
  · exact key (-1) (by simp) (congrArg Prod.snd h)

/-- A nonempty clopen subset of two copies of a connected space contains one of two points which
lie in different copies. -/
theorem mem_or_mem_of_isClopen {S : Type*} [TopologicalSpace S] [ConnectedSpace S] (z : S)
    (C : Set (S ⊕ S)) (hC : IsClopen C) (hne : C.Nonempty) : Sum.inl z ∈ C ∨ Sum.inr z ∈ C := by
  obtain ⟨x | x, hx⟩ := hne
  · refine Or.inl (eq_univ_iff_forall.1 ((isClopen_iff.1 (hC.preimage continuous_inl)).resolve_left
      (nonempty_iff_ne_empty.1 ⟨x, hx⟩)) z)
  · refine Or.inr (eq_univ_iff_forall.1 ((isClopen_iff.1 (hC.preimage continuous_inr)).resolve_left
      (nonempty_iff_ne_empty.1 ⟨x, hx⟩)) z)

/-- **Disconnected surfaces matter.**  There are links in connected thickened surfaces which are
stably equivalent, but not through connected surfaces. -/
theorem exists_orientedStablyDiffeomorphic_not_connected :
    ∃ P Q : SurfaceLink, ConnectedSpace P.S ∧ ConnectedSpace Q.S ∧
      P.OrientedStablyDiffeomorphic Q ∧ ¬ ConnectedStablyDiffeomorphic P Q := by
  have hT : ConnectedSpace twoMeridiansPair.S := inferInstanceAs (ConnectedSpace (Circle × Circle))
  have hside : ∀ (b : Bool) (p : (Circle × Circle) × unitInterval), p.1 ≠ offPoint →
      (side twoMeridiansPair b p).1 ≠ Sum.inl offPoint ∧
        (side twoMeridiansPair b p).1 ≠ Sum.inr offPoint := by
    rintro (_ | _) p hp
    exacts [⟨Sum.inl_injective.ne hp, Sum.inl_ne_inr⟩, ⟨Sum.inr_ne_inl, Sum.inr_injective.ne hp⟩]
  have h1 : ∀ k t, ((double twoMeridiansPair).link k t).1 ≠ Sum.inl offPoint ∧
      ((double twoMeridiansPair).link k t).1 ≠ Sum.inr offPoint := fun k t =>
    hside _ _ (fst_link_ne_offPoint _ t)
  have h2 : ∀ k t, ((turnedDouble twoMeridiansPair).link k t).1 ≠ Sum.inl offPoint ∧
      ((turnedDouble twoMeridiansPair).link k t).1 ≠ Sum.inr offPoint := fun k t => by
    obtain ⟨⟨b, i⟩, rfl⟩ := (doubleIndex twoMeridiansPair.n).symm.surjective k
    rw [turnedDouble_link]
    refine hside b _ ?_
    cases b
    exacts [fst_link_ne_offPoint i t, fst_link_ne_offPoint i t]
  obtain ⟨P, hP, hP'⟩ := exists_connected_handle (double twoMeridiansPair) Sum.inl_ne_inr
    (fun k t => (h1 k t).1) (fun k t => (h1 k t).2) (mem_or_mem_of_isClopen offPoint)
  obtain ⟨Q, hQ, hQ'⟩ := exists_connected_handle (turnedDouble twoMeridiansPair) Sum.inl_ne_inr
    (fun k t => (h2 k t).1) (fun k t => (h2 k t).2) (mem_or_mem_of_isClopen offPoint)
  exact ⟨P, Q, hP, hQ, orientedStablyDiffeomorphic_and_not_connected hP' hQ'⟩

end FurtherNotions.StableSurfaceLink
