/-
Chains of moves between links in connected thickened surfaces.
-/
import Canon.Lemmas.FurtherNotions.StableSurfaceLink.Basic
import Canon.Lemmas.FurtherNotions.StableSurfaceLink.CommonStabilisation
import Canon.Lemmas.FurtherNotions.StableSurfaceLink.SmallIsotopy
import Canon.Lemmas.Virtual.ExampleIsotopies

/-!
# Chains through connected surfaces suffice

Two links in connected thickened surfaces which are stably equivalent are so by a chain of moves
in which every surface is connected.  Every link of the given chain is replaced by one on a
connected surface from which destabilisations lead to it.  Two such links have a common
stabilisation, and the replacements of neighbours in the chain can be chosen equivalent: an isotopy
is cut into short pieces, each of which runs on one connected surface.

## Main definitions

* `IsConnectedAbove`: a link on a connected surface from which destabilisations lead to a given one.
* `IsLinked`: links above which there are equivalent links on connected surfaces.

## Main results

* `connectedStablyEquivalent_iff`: for links in connected thickened surfaces the relation with
  connected surfaces all the way is the relation without this condition.
-/

open scoped Manifold ContDiff Topology
open Set Virtual Relation

noncomputable section

namespace FurtherNotions.StableSurfaceLink

/-! ### Connected surfaces above a link -/

/-- `P` is a link in a connected thickened surface from which destabilisations lead to `Q`. -/
def IsConnectedAbove (P Q : SurfaceLink) : Prop :=
  ConnectedSpace P.S ∧ ReflTransGen SurfaceLink.IsVerticalDestabilisation P Q

/-- A surface from which destabilisations lead to a connected surface is connected, and so are
all surfaces on the way. -/
theorem IsConnectedAbove.of_reflTransGen {P R : SurfaceLink} (hP : ConnectedSpace P.S)
    (h : ReflTransGen SurfaceLink.IsVerticalDestabilisation R P) :
    ConnectedSpace R.S ∧ ConnectedStablyEquivalent R P := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨hP, .refl P⟩
  | head h _ ih =>
    have := ih.1
    have hc := connectedSpace_of_isVerticalDestabilisation h
    exact ⟨hc, .trans _ _ _ (.rel _ _ ⟨hc, ih.1, .inr (.inr h)⟩) ih.2⟩

/-- Two links in connected thickened surfaces from which destabilisations lead to the same link
are stably equivalent through connected surfaces. -/
theorem IsConnectedAbove.connectedStablyEquivalent {P P' Q : SurfaceLink}
    (h : IsConnectedAbove P Q) (h' : IsConnectedAbove P' Q) : ConnectedStablyEquivalent P P' := by
  obtain ⟨R, hR, hR'⟩ := church_rosser (r := Function.swap SurfaceLink.IsVerticalDestabilisation)
    (fun _ _ _ h₁ h₂ => (exists_common_stabilisation h₁ h₂).imp fun _ hd =>
      ⟨.single hd.1, .single hd.2⟩) (reflTransGen_swap.2 h.2) (reflTransGen_swap.2 h'.2)
  exact .trans _ _ _ (.symm _ _ (IsConnectedAbove.of_reflTransGen h.1 (reflTransGen_swap.1 hR)).2)
    (IsConnectedAbove.of_reflTransGen h'.1 (reflTransGen_swap.1 hR')).2

/-- Some links in connected thickened surfaces above `Q` and `Q'` are stably equivalent through
connected surfaces. -/
def IsLinked (Q Q' : SurfaceLink) : Prop :=
  ∃ P P', IsConnectedAbove P Q ∧ IsConnectedAbove P' Q' ∧ ConnectedStablyEquivalent P P'

/-- Being linked is symmetric. -/
theorem IsLinked.symm {Q Q' : SurfaceLink} (h : IsLinked Q Q') : IsLinked Q' Q :=
  let ⟨P, P', h₁, h₂, h₃⟩ := h
  ⟨P', P, h₂, h₁, .symm _ _ h₃⟩

/-- Being linked is transitive, as any two links on connected surfaces above the same link are
equivalent. -/
theorem IsLinked.trans {Q Q' Q'' : SurfaceLink} (h : IsLinked Q Q') (h' : IsLinked Q' Q'') :
    IsLinked Q Q'' :=
  let ⟨P, _, h₁, h₂, h₃⟩ := h
  let ⟨_, P', h₁', h₂', h₃'⟩ := h'
  ⟨P, P', h₁, h₂', .trans _ _ _ h₃ (.trans _ _ _ (h₂.connectedStablyEquivalent h₁') h₃')⟩

open Knot.Link in
/-- The members of a smooth family of links in the interior of a thickened surface are linked. -/
theorem isLinked_of_isSmoothFamily (Q : SurfaceLink) [Nonempty Q.S] {n : ℕ}
    {F : ℝ → Knot.Link (Q.model.prod (𝓡∂ 1)) (Q.S × unitInterval) n} (hF : IsSmoothFamily F)
    (h₁ : ∀ u i t, ((F u i t).2 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (h₂ : ∀ u (x : Q.S × unitInterval), ∃ i t, F u i t ∈ connectedComponent x) (a b : ℝ) :
    IsLinked (onSurface Q (F a) (h₁ a) (h₂ a)) (onSurface Q (F b) (h₁ b) (h₂ b)) := by
  let A : ℝ → SurfaceLink := fun u => onSurface Q (F u) (h₁ u) (h₂ u)
  have : Std.Symm fun a b => IsLinked (A a) (A b) := ⟨fun _ _ => IsLinked.symm⟩
  refine PreconnectedSpace.induction₂ (fun a b => IsLinked (A a) (A b)) (fun u₀ => ?_)
    ⟨fun _ _ _ => IsLinked.trans⟩ a b
  -- near the parameter `u₀` the projections miss a finite set which meets every component
  obtain ⟨s, hs, hsU⟩ := exists_finset_forall_ne Q (F u₀) (h₂ u₀)
  obtain ⟨N, W, hN, hW, hsN, hCW, hNW⟩ := SeparatedNhds.of_isCompact_isCompact
    s.finite_toSet.isCompact (isCompact_iUnion fun i => (((F u₀).periodic i).compact_of_continuous
      (by positivity) ((F u₀).contMDiff i).continuous).image continuous_fst)
    (disjoint_left.2 fun x hx hx' => by
      obtain ⟨i, _, ⟨t, rfl⟩, he⟩ := mem_iUnion.1 hx'
      exact hs x hx i t he)
  have hev : ∀ᶠ u in 𝓝 u₀, ∀ i t, (F u i t).1 ∈ W := by
    refine Filter.eventually_all.2 fun i => ?_
    have hI : IsCompact (Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc
    filter_upwards [hI.eventually_forall_of_forall_eventually (P := fun u t => (F u i t).1 ∈ W)
      (x₀ := u₀) fun t _ => (continuous_fst.comp (hF i).continuous).continuousAt.eventually
        (hW.mem_nhds (hCW (mem_iUnion_of_mem i ⟨_, ⟨t, rfl⟩, rfl⟩)))] with u hu t
    obtain ⟨t', ht', he⟩ := ((F u).periodic i).exists_mem_Ico₀ (by positivity) t
    rw [he]
    exact hu t' (Ico_subset_Icc_self ht')
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  let χ : ℝ → ℝ := fun v => u₀ + ε / 2 * Real.sin v
  have hχ : ∀ v, χ v ∈ Metric.ball u₀ ε := fun v => by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (half_pos hε)]
    nlinarith [Real.abs_sin_le_one v]
  obtain ⟨P, G, g₁, g₂, hP, hG, hd⟩ := exists_connected_family s.card Q (fun v => F (χ v)) s Nᶜ
    (Nat.le_succ _) hN.isClosed_compl (fun x hx h => h (hsN hx)) hsU
    (hF.comp (contDiff_const.add (contDiff_const.mul Real.contDiff_sin)))
    (fun v i t h => disjoint_left.1 hNW h (hball _ (hχ v) i t)) (fun v => h₁ (χ v))
    fun v => h₂ (χ v)
  filter_upwards [Metric.ball_mem_nhds u₀ (half_pos hε)] with u hu
  have h0 : χ 0 = u₀ := by simp [χ]
  obtain ⟨v, rfl⟩ : ∃ v, χ v = u := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
    refine ⟨Real.arcsin ((u - u₀) / (ε / 2)), ?_⟩
    show u₀ + ε / 2 * Real.sin (Real.arcsin ((u - u₀) / (ε / 2))) = u
    rw [Real.sin_arcsin (by rw [le_div_iff₀ (half_pos hε)]; linarith)
      (by rw [div_le_iff₀ (half_pos hε)]; linarith)]
    field_simp
    ring
  exact ⟨onSurface P (G 0) (g₁ 0) (g₂ 0), onSurface P (G v) (g₁ v) (g₂ v), ⟨hP, h0 ▸ hd 0⟩,
    ⟨hP, hd v⟩, .rel _ _ ⟨hP, hP, .inl ⟨G v, g₁ v, g₂ v,
      (isotopic_of_isSmoothFamily hG 0 v).equivalent, rfl⟩⟩⟩

/-- Above every link in a nonempty thickened surface there is one in a connected surface. -/
theorem exists_isConnectedAbove (Q : SurfaceLink) [Nonempty Q.S] : ∃ P, IsConnectedAbove P Q := by
  obtain ⟨P, P', h, -, -⟩ := isLinked_of_isSmoothFamily Q (Knot.Link.isSmoothFamily_const Q.link)
    (fun _ => Q.mem_interior) (fun _ => Q.meets) 0 0
  exact ⟨P, h⟩

/-- The pair with the components of the link relabelled. -/
def relabel (P : SurfaceLink) (σ : Equiv.Perm (Fin P.n)) : SurfaceLink :=
  P.withLink (P.link.reindex σ) (fun i t => P.mem_interior (σ i) t) fun x =>
    let ⟨i, t, h⟩ := P.meets x
    ⟨σ.symm i, t, by
      show P.link (σ (σ.symm i)) t ∈ _
      rwa [Equiv.apply_symm_apply]⟩

/-- Relabelling the components is an isotopy. -/
theorem isIsotopic_relabel (P : SurfaceLink) (σ : Equiv.Perm (Fin P.n)) :
    P.IsIsotopic (relabel P σ) :=
  ⟨_, _, _, ⟨σ, .refl _⟩, rfl⟩

/-- Relabellings are carried back along destabilisations. -/
theorem exists_relabel {P Q : SurfaceLink}
    (h : ReflTransGen SurfaceLink.IsVerticalDestabilisation P Q) (σ : Equiv.Perm (Fin Q.n)) :
    ∃ τ : Equiv.Perm (Fin P.n),
      ReflTransGen SurfaceLink.IsVerticalDestabilisation (relabel P τ) (relabel Q σ) := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨σ, .refl⟩
  | @head P R h _ ih =>
    obtain ⟨τ, hτ⟩ := ih
    obtain ⟨c, g, hn, hcut, hmiss, hlink⟩ := h
    refine ⟨((finCongr hn).trans τ).trans (finCongr hn).symm, .head ?_ hτ⟩
    refine ⟨c, g, hn, hcut, fun i t => hmiss _ t, fun i t => ?_⟩
    exact hlink ((finCongr hn).symm (τ (finCongr hn i))) t

/-- Isotopic links are linked. -/
theorem isLinked_of_isIsotopic {P Q : SurfaceLink} [hP : Nonempty P.S] (h : P.IsIsotopic Q) :
    IsLinked P Q := by
  obtain ⟨L, h₁, h₂, ⟨σ, hiso⟩, rfl⟩ := h
  obtain ⟨P', hP', hd⟩ := exists_isConnectedAbove P
  obtain ⟨τ, hτ⟩ := exists_relabel hd σ
  have h₃ : IsLinked P (relabel P σ) := ⟨P', relabel P' τ, ⟨hP', hd⟩, ⟨hP', hτ⟩,
    .rel _ _ ⟨hP', hP', .inl (isIsotopic_relabel P' τ)⟩⟩
  obtain ⟨F, hF, h0, rfl, hI⟩ := Witnesses.exists_interior_family
    (fun i t => P.mem_interior (σ i) t) h₁ hiso
  have h₄ : ∀ u (x : P.S × unitInterval), ∃ i t, F u i t ∈ connectedComponent x := fun u =>
    SurfaceLink.exists_mem_connectedComponent_of_isotopicB
      (Knot.Link.isotopic_of_isSmoothFamily hF 0 u) (h0 ▸ (relabel P σ).meets)
  have h₅ := isLinked_of_isSmoothFamily P hF hI h₄ 0 1
  simp only [h0] at h₅
  exact h₃.trans h₅

/-- A destabilisation followed by a diffeomorphism of product form is a destabilisation. -/
theorem isVerticalDestabilisation_trans {P Q Q' : SurfaceLink} (h : P.IsVerticalDestabilisation Q)
    (h' : Q.IsProductIsomorphic Q') : P.IsVerticalDestabilisation Q' := by
  obtain ⟨c, g, hn, hcut, hmiss, hlink⟩ := h
  obtain ⟨f, hn', hf, hl⟩ := h'
  refine ⟨c, g.trans f.toPartialDiffeomorph, hn.trans hn', isCutAlong_trans hcut f hf, hmiss,
    fun i t => ?_⟩
  have h1 := hl (Fin.cast hn i) t
  rw [hlink] at h1
  exact h1

/-- Links which differ by a diffeomorphism of product form are linked. -/
theorem isLinked_of_isProductIsomorphic {P Q : SurfaceLink} [Nonempty P.S]
    (h : P.IsProductIsomorphic Q) : IsLinked P Q := by
  obtain ⟨P', hP', hd⟩ := exists_isConnectedAbove P
  rcases ReflTransGen.cases_tail hd with rfl | ⟨R, hR, hRP⟩
  · have hQ : ConnectedSpace Q.S := by
      obtain ⟨f, -⟩ := id h
      exact f.surjective.connectedSpace f.continuous
    exact ⟨P, Q, ⟨hP', .refl⟩, ⟨hQ, .refl⟩, .rel _ _ ⟨hP', hQ, .inr (.inl h)⟩⟩
  · exact ⟨P', P', ⟨hP', hd⟩, ⟨hP', hR.tail (isVerticalDestabilisation_trans hRP h)⟩, .refl _⟩

/-- A link and its destabilisation are linked. -/
theorem isLinked_of_isVerticalDestabilisation {P Q : SurfaceLink}
    (h : P.IsVerticalDestabilisation Q) : IsLinked P Q := by
  have : Nonempty P.S := by
    obtain ⟨c, -⟩ := h
    exact ⟨c 0 0⟩
  obtain ⟨P', hP', hd⟩ := exists_isConnectedAbove P
  exact ⟨P', P', ⟨hP', hd⟩, ⟨hP', hd.tail h⟩, .refl _⟩

/-- Stably equivalent links in nonempty thickened surfaces are linked. -/
theorem isLinked_of_orientedStablyEquivalent {P Q : SurfaceLink}
    (h : P.OrientedStablyEquivalent Q) :
    (Nonempty P.S ↔ Nonempty Q.S) ∧ (Nonempty P.S → IsLinked P Q) := by
  induction h with
  | rel P Q h =>
    rcases h with h | h | h
    · refine ⟨?_, fun _ => isLinked_of_isIsotopic h⟩
      obtain ⟨L, h₁, h₂, -, rfl⟩ := h
      exact Iff.rfl
    · refine ⟨?_, fun _ => isLinked_of_isProductIsomorphic h⟩
      obtain ⟨f, -⟩ := h
      exact f.toEquiv.nonempty_congr
    · refine ⟨?_, fun _ => isLinked_of_isVerticalDestabilisation h⟩
      obtain ⟨c, g, -⟩ := h
      exact ⟨fun _ => ⟨g (c 0 0)⟩, fun _ => ⟨c 0 0⟩⟩
  | refl P =>
    exact ⟨Iff.rfl, fun _ => let ⟨P', h⟩ := exists_isConnectedAbove P; ⟨P', P', h, h, .refl _⟩⟩
  | symm P Q _ ih => exact ⟨ih.1.symm, fun h => (ih.2 (ih.1.2 h)).symm⟩
  | trans P Q R _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun h => (ih.2 h).trans (ih'.2 (ih.1.1 h))⟩

/-- **Chains through connected surfaces suffice** for the moves that keep the lower boundary
surface below. -/
theorem connectedStablyEquivalent_iff {P Q : SurfaceLink} [hP : ConnectedSpace P.S]
    [hQ : ConnectedSpace Q.S] : ConnectedStablyEquivalent P Q ↔ P.OrientedStablyEquivalent Q := by
  refine ⟨fun h => h.orientedStablyEquivalent, fun h => ?_⟩
  obtain ⟨P', Q', hP', hQ', h⟩ := (isLinked_of_orientedStablyEquivalent h).2 inferInstance
  exact .trans _ _ _ (IsConnectedAbove.connectedStablyEquivalent ⟨hP, .refl⟩ hP')
    (.trans _ _ _ h (IsConnectedAbove.connectedStablyEquivalent hQ' ⟨hQ, .refl⟩))

end FurtherNotions.StableSurfaceLink
