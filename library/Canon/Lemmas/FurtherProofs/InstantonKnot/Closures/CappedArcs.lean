/-
The curve in which a capped Seifert surface meets the surface of a closure.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CurveArcs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CappedTrace
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SuturedDiffeo

/-!
# The curve of a capped Seifert surface

A Seifert surface that is capped off inside a closure of a knot crosses each annulus in a line over
an end of the arc of the auxiliary surface. It meets `R₊` and `R₋` in arcs which, with the arc at
the top and at the bottom, make up its intersection with the surface of the closure.

## Main results

* `InstantonKnot.IsCappedFibre.eq_one_iff_of_lt`: the capped surface in the product piece.
* `InstantonKnot.IsCappedFibre.exists_arcs`: the arcs in `R₊` and in `R₋`.
-/

open Set Topology Filter Function
open Jordan (IsArc)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {C : γ.Closure oY}
  {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {K : Knot.Link (𝓡 3) Z 1} {T : Knot.Tube K} {j : M → Z} {F : Set Z}
  {a : C(unitInterval, C.T)} {θ : Y → ℂ}

omit [T2Space Y] in
/-- Strictly between the top and the bottom the pieces are glued in the annuli only. -/
theorem exists_edge_of_lt {x : M} {t : Icc (-1 : ℝ) 1} (ht : |(t : ℝ)| < 1) {y : C.T}
    (h : C.inclM x = C.inclT (t, y)) : ∃ i z, y = C.edge i z ∧ x = γ.collar i (z, (t : ℝ)) := by
  by_cases hx : x ∈ γ.rPlus
  · exact C.meet_plus x (disjoint_left.1 γ.disjoint_rPlus_rMinus hx) t (abs_lt.1 ht).1.ne' y h
  · exact C.meet_minus x hx t (abs_lt.1 ht).2.ne y h

omit [T2Space Y] in
/-- An inner point of an annulus is glued to no other point of the sutured manifold. -/
theorem eq_of_inclM_collar {i : Fin γ.numAnnuli} {z : Circle} {t : ℝ} (ht : |t| < 1) {x : M}
    (h : C.inclM x = C.inclM (γ.collar i (z, t))) : x = γ.collar i (z, t) := by
  have h1 : γ.collar i (z, t) ∉ γ.rPlus := fun h =>
    (abs_lt.1 ht).2.not_ge ((γ.mem_rPlus_iff i _).1 h)
  have h2 : γ.collar i (z, t) ∉ γ.rMinus := fun h =>
    (abs_lt.1 ht).1.not_ge ((γ.mem_rMinus_iff i _).1 h)
  by_cases h3 : x ∈ γ.rPlus
  · exact C.injOn_inclM_plus (disjoint_left.1 γ.disjoint_rPlus_rMinus h3) h2 h
  · exact C.injOn_inclM_minus h3 h1 h

omit [T2Space Y] in
/-- A point of the product piece strictly between the top and the bottom is glued to no other
one. -/
theorem eq_of_inclT_eq {t : Icc (-1 : ℝ) 1} (ht : |(t : ℝ)| < 1) {y : C.T}
    {p : Icc (-1 : ℝ) 1 × C.T} (h : C.inclT p = C.inclT (t, y)) : p = (t, y) := by
  by_cases h3 : (p.1 : ℝ) = 1
  · exact C.injOn_inclT_plus (by rw [mem_ofPred_eq, h3]; norm_num) (abs_lt.1 ht).1.ne' h
  · exact C.injOn_inclT_minus h3 (abs_lt.1 ht).2.ne h

namespace IsCappedFibre

/-- The capped surface crosses the open annuli in the lines over the ends of the arc only. -/
theorem edge_mem_range (h : IsCappedFibre C T j F a θ) {i : Fin γ.numAnnuli} {z : Circle} {t : ℝ}
    (ht : |t| < 1) (hx : j (γ.collar i (z, t)) ∈ F) : C.edge i z ∈ range a := by
  obtain ⟨x | ⟨s, y⟩, hxF, hne, he⟩ :=
    h.exists_ne_of_mem_boundary (γ.collar_subset i ⟨(z, t), rfl⟩) hx
  · exact absurd (congrArg Sum.inl (eq_of_inclM_collar ht he)) hne
  · have h3 : ∃ i' z', y = C.edge i' z' ∧ γ.collar i (z, t) = γ.collar i' (z', (s : ℝ)) := by
      by_cases h4 : (s : ℝ) = -1
      · exact C.meet_minus _ (fun h => (abs_lt.1 ht).2.not_ge ((γ.mem_rPlus_iff i _).1 h)) s
          (by rw [h4]; norm_num) y he.symm
      · exact C.meet_plus _ (fun h => (abs_lt.1 ht).1.not_ge ((γ.mem_rMinus_iff i _).1 h)) s h4 y
          he.symm
    obtain ⟨i', z', rfl, h5⟩ := h3
    obtain ⟨rfl, h6⟩ := collar_eq_collar h5
    obtain rfl : z = z' := (Prod.mk.inj h6).1
    exact hxF

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Z] [T2Space Z] in
/-- The ends of the arc are its points on the boundary. -/
theorem eq_zero_or_one_of_edge (h : IsCappedFibre C T j F a θ) {i : Fin γ.numAnnuli} {z : Circle}
    {s : unitInterval} (hs : a s = C.edge i z) : s = 0 ∨ s = 1 :=
  (h.arc_mem_boundary_iff s).1 (C.boundary_eq ▸ mem_iUnion.2 ⟨i, z, hs.symm⟩)

omit [IsManifold (𝓡 3) ∞ Z] in
/-- The capped surface contains the lines of the annuli over the ends of the arc. -/
theorem collar_mem (h : IsCappedFibre C T j F a θ) {i : Fin γ.numAnnuli} {z : Circle} {t : ℝ}
    (ht : |t| ≤ 1) (hz : C.edge i z ∈ range a) : j (γ.collar i (z, t)) ∈ F := by
  have h1 : ∀ t ∈ Ioo (-1 : ℝ) 1, j (γ.collar i (z, t)) ∈ F := fun t ht => by
    obtain ⟨s, hs⟩ := hz
    have ht' : |t| < 1 := abs_lt.2 ht
    obtain ⟨x | p, hx, hne, he⟩ := h.exists_ne_of_mem_edge (t := ⟨t, Ioo_subset_Icc_self ht⟩)
      (.inr (.inr (h.eq_zero_or_one_of_edge hs)))
    · rw [hs, C.glue] at he
      rw [← eq_of_inclM_collar ht' he]
      exact hx
    · exact absurd (congrArg Sum.inr (eq_of_inclT_eq ht' he)) hne
  have h2 : IsClosed {t : ℝ | j (γ.collar i (z, t)) ∈ F} := by
    have := (γ.collar i).contMDiff.continuous
    exact h.isSeifertSurface.isClosed.preimage (h.isEmbedding_incl.continuous.comp (by fun_prop))
  have h3 := h2.closure_subset_iff.2 h1
  rw [closure_Ioo (by norm_num)] at h3
  exact h3 (abs_le.1 ht)

/-- **The capped surface in the product piece** is the product with the arc, off the top and the
bottom. -/
theorem eq_one_iff_of_lt (h : IsCappedFibre C T j F a θ) {t : Icc (-1 : ℝ) 1} (ht : |(t : ℝ)| < 1)
    (y : C.T) : θ (C.inclT (t, y)) = 1 ↔ y ∈ range a := by
  refine (h.eq_one_iff _).trans ⟨?_, fun hy => ⟨.inr (t, y), hy, rfl⟩⟩
  rintro ⟨x | p, hx, he⟩
  · obtain ⟨i, z, rfl, rfl⟩ := exists_edge_of_lt ht he
    exact h.edge_mem_range ht hx
  · have hp : p.2 = y := (Prod.mk.inj (eq_of_inclT_eq ht he)).2
    exact hp ▸ hx

/-- **The capped surface on the surface of the closure** is seen from above and from below. -/
theorem exists_height_eq (h : IsCappedFibre C T j F a θ) {f : M → ℝ} {g : ℝ → ℝ}
    (hh : IsHeight γ f g) {x : M ⊕ Icc (-1 : ℝ) 1 × C.T} (hx : x ∈ cappedPieces C j F a)
    (hx1 : piecesHeight f g x = 1 ∨ piecesHeight f g x = -1) {c : ℝ} (hc : c = 1 ∨ c = -1) :
    ∃ x' ∈ cappedPieces C j F a, piecesHeight f g x' = c ∧
      pieces C (.refl C.T) x' = pieces C (.refl C.T) x := by
  have := C.isOfType.compactSpace
  by_cases hxc : piecesHeight f g x = c
  · exact ⟨x, hx, hxc, rfl⟩
  have hd : -c ∈ Icc (-1 : ℝ) 1 := by rcases hc with rfl | rfl <;> norm_num
  have hxd : piecesHeight f g x = -c := by
    rcases hc with rfl | rfl <;> rcases hx1 with h1 | h1
    exacts [absurd h1 hxc, h1, by rw [h1, neg_neg], absurd h1 hxc]
  have hg : ∀ t ∈ Icc (-1 : ℝ) 1, g t = -c ↔ t = -c := fun t ht => by
    rcases hc with rfl | rfl
    · exact hh.eq_neg_one_iff' t ht
    · rw [neg_neg]
      exact hh.eq_one_iff' t ht
  have hfold : ∀ x x' : M ⊕ Icc (-1 : ℝ) 1 × C.T, pieces C (.refl C.T) x' = pieces C (.refl C.T) x →
      piecesHeight f g x = -c → piecesHeight f g x' = c ∨ Glued C (.refl C.T) x' x := by
    intro x x' he hx
    rcases (isFolding_pieces hh C (.refl C.T)).height _ _ he with h1 | h1 | h1
    · exact .inr ((pieces_eq_iff hh C _ h1).1 he)
    · rcases hc with rfl | rfl
      · exact .inl h1.1
      · rw [hx] at h1
        norm_num at h1
    · rcases hc with rfl | rfl
      · rw [hx] at h1
        norm_num at h1
      · exact .inl h1.1
  let E := pieces C (.refl C.T) '' (cappedPieces C j F a ∩ {x | piecesHeight f g x = c})
  have hE : IsClosed E := ((h.isClosed_cappedPieces.inter (isClosed_singleton.preimage
    (continuous_piecesHeight hh))).isCompact.image (continuous_pieces C)).isClosed
  suffices hxE : pieces C (.refl C.T) x ∈ E by
    obtain ⟨x', ⟨h1, h2⟩, h3⟩ := hxE
    exact ⟨x', h1, h2, h3⟩
  -- the arc at this height
  have h1 : ∀ s ∈ Ioo (0 : unitInterval) 1, C.inclT (⟨-c, hd⟩, a s) ∈ E := fun s hs => by
    obtain ⟨x', hx', hne, he⟩ := h.exists_ne_of_mem_edge (t := ⟨-c, hd⟩) (s := s) (by
      rcases hc with rfl | rfl
      · exact .inr (.inl rfl)
      · exact .inl (neg_neg _))
    rcases hfold (.inr (⟨-c, hd⟩, a s)) x' he ((hg _ hd).2 rfl) with h2 | h2
    · exact ⟨x', ⟨hx', h2⟩, he⟩
    · rcases x' with m | p
      · obtain ⟨i, z, h3, -⟩ := h2
        rcases h.eq_zero_or_one_of_edge h3 with rfl | rfl
        exacts [absurd hs.1 (lt_irrefl _), absurd hs.2 (lt_irrefl _)]
      · exact absurd (congrArg Sum.inr h2) hne
  have h2 : ∀ s, C.inclT (⟨-c, hd⟩, a s) ∈ E := fun s => by
    have h3 : IsClosed {s : unitInterval | C.inclT (⟨-c, hd⟩, a s) ∈ E} :=
      hE.preimage (C.inclT.continuous.comp (by fun_prop))
    have h4 := h3.closure_subset_iff.2 h1
    rw [closure_Ioo zero_ne_one] at h4
    exact h4 ⟨s.2.1, s.2.2⟩
  have h3 : ∀ t y, g (t : Icc (-1 : ℝ) 1) = -c → y ∈ range a → C.inclT (t, y) ∈ E := by
    rintro t _ ht ⟨s, rfl⟩
    rw [show t = ⟨-c, hd⟩ from Subtype.ext ((hg t t.2).1 ht)]
    exact h2 s
  rcases x with m | ⟨t, y⟩
  · have hm : m ∈ (𝓡∂ 3).boundary M := γ.boundary_eq.superset (.inl (.inl (by
      rcases hc with rfl | rfl
      · exact .inr ((hh.eq_neg_one_iff m).1 hxd)
      · exact .inl ((hh.eq_one_iff m).1 (hxd.trans (neg_neg _))))))
    obtain ⟨x', hx', hne, he⟩ := h.exists_ne_of_mem_boundary hm hx
    rcases hfold (.inl m) x' he hxd with h4 | h4
    · exact ⟨x', ⟨hx', h4⟩, he⟩
    · rcases x' with m' | p
      · exact absurd (congrArg Sum.inl h4) hne
      · rw [show pieces C (.refl C.T) (.inl m) = C.inclT p from he.symm]
        exact h3 p.1 p.2 ((h4.apply_eq hh).1.trans hxd) hx'
  · exact h3 t y hxd hx

omit [T2Space Y] in
/-- The boundary of the Seifert surface on the torus of the tube is a closed curve. -/
theorem exists_boundaryCurve (h : IsCappedFibre C T j F a θ) :
    ∃ l : ℝ → M, Continuous l ∧ Periodic l (2 * Real.pi) ∧
      (∀ s t, l s = l t → ∃ n : ℤ, s = t + n * (2 * Real.pi)) ∧
        range l = j ⁻¹' F ∩ (𝓡∂ 3).boundary M := by
  obtain ⟨σ, hσ, hσp, hσF⟩ := h.exists_radius
  have hr : ∀ t, ∃ x, j x = T 0 (t, σ t) := fun t => by
    rw [← mem_range, h.range_incl, T.apply_mem_exterior_iff, (σ t).norm_coe]
  choose l hl using hr
  have hj := h.isEmbedding_incl
  refine ⟨l, hj.continuous_iff.2 ?_, fun t => hj.injective ?_, fun s t hst => ?_, ?_⟩
  · rw [show j ∘ l = fun t => T 0 (t, σ t) from funext hl]
    exact (T.continuous 0).comp (by fun_prop)
  · rw [hl, hl, hσp, T.periodic]
  · obtain ⟨-, -, n, hn⟩ := T.injective ((hl s).symm.trans ((congrArg j hst).trans (hl t)))
    exact ⟨n, by linarith⟩
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨?_, (h.mem_boundary_iff _).2 ⟨t, σ t, hl t⟩⟩
      rw [mem_preimage, hl, hσF t _ (σ t).norm_coe.le, (σ t).norm_coe]
      simp
    · rintro ⟨hx, hx'⟩
      obtain ⟨t, w, hq⟩ := (h.mem_boundary_iff x).1 hx'
      rw [mem_preimage, hq, hσF _ _ w.norm_coe.le, w.norm_coe] at hx
      refine ⟨t, hj.injective ((hl _).trans (Eq.trans ?_ hq.symm))⟩
      rw [hx]
      simp

/-- **The arcs of a Seifert surface** in `R₊` and in `R₋`. -/
theorem exists_arcs (h : IsCappedFibre C T j F a θ) (hγ : γ.tori = ∅) {i k : Fin γ.numAnnuli}
    (hik : i ≠ k) {z w : Circle} (h0 : a 0 = C.edge i z) (h1 : a 1 = C.edge k w) :
    (∃ α : C(unitInterval, M), Injective α ∧ α 0 = γ.collar i (z, 1) ∧ α 1 = γ.collar k (w, 1) ∧
        range α = j ⁻¹' F ∩ γ.rPlus) ∧
      ∃ α : C(unitInterval, M), Injective α ∧ α 0 = γ.collar i (z, -1) ∧
        α 1 = γ.collar k (w, -1) ∧ range α = j ⁻¹' F ∩ γ.rMinus := by
  obtain ⟨l, hl, hlp, hli, hlr⟩ := h.exists_boundaryCurve
  have hne : ∀ (p p' : Circle × ℝ), γ.collar i p ≠ γ.collar k p' := fun p p' hp =>
    hik (collar_eq_collar hp).1
  -- the curve crosses the annuli over the ends of the arc
  have hends : ∀ (i' : Fin γ.numAnnuli) (z' : Circle) (t : ℝ), |t| < 1 →
      γ.collar i' (z', t) ∈ range l → γ.collar i' (z', t) = γ.collar i (z, t) ∨
        γ.collar i' (z', t) = γ.collar k (w, t) := fun i' z' t ht hx => by
    obtain ⟨s, hs⟩ := h.edge_mem_range ht (hlr.subset hx).1
    have hed : ∀ (i : Fin γ.numAnnuli) (z : Circle), C.edge i z = C.edge i' z' →
        γ.collar i' (z', t) = γ.collar i (z, t) := fun i z he => by
      obtain rfl : i = i' := by_contra fun hi =>
        disjoint_left.1 (C.edge_disjoint hi) ⟨z, rfl⟩ ⟨z', he.symm⟩
      rw [(C.edge_isEmbedding i).injective he]
    rcases h.eq_zero_or_one_of_edge hs with rfl | rfl
    exacts [.inl (hed i z (h0.symm.trans hs)), .inr (hed k w (h1.symm.trans hs))]
  have hmem : ∀ t : ℝ, |t| ≤ 1 → γ.collar i (z, t) ∈ range l ∧ γ.collar k (w, t) ∈ range l :=
    fun t ht => by
      rw [hlr]
      exact ⟨⟨h.collar_mem ht ⟨0, h0⟩, γ.collar_subset i ⟨_, rfl⟩⟩,
        ⟨h.collar_mem ht ⟨1, h1⟩, γ.collar_subset k ⟨_, rfl⟩⟩⟩
  have hlb : ∀ t, l t ∈ (𝓡∂ 3).boundary M := fun t => (hlr.subset (mem_range_self t)).2
  have hopen : ∀ {U V : Set M}, IsClosed V → (∀ x ∈ (𝓡∂ 3).boundary M, x ∈ U ↔ x ∉ V) →
      IsOpen (l ⁻¹' U) := fun {U V} hV hUV => by
    rw [show l ⁻¹' U = (l ⁻¹' V)ᶜ from ext fun t => hUV _ (hlb t)]
    exact (hV.preimage hl).isOpen_compl
  have hsides := fun x hx => (mem_boundary_iff_sutures (γ := γ) hγ (x := x)).1 hx
  have hoff : ∀ (i : Fin γ.numAnnuli) (z : Circle),
      γ.collar i (z, 0) ∉ aboveSutures γ ∪ belowSutures γ := fun i z hx => by
    rcases hx with hx | hx
    exacts [(collar_mem_aboveSutures.1 hx).false, (collar_mem_belowSutures.1 hx).false]
  have hU : IsOpen (l ⁻¹' aboveSutures γ) := hopen (isClosed_below_or_on (γ := γ)) fun x hx => by
    refine ⟨fun h1 h2 => ?_, fun h1 => (hsides x hx).resolve_right h1⟩
    rcases h2 with h2 | ⟨i', z', rfl⟩
    exacts [disjoint_left.1 disjoint_sutures h1 h2, hoff _ _ (.inl h1)]
  have hV : IsOpen (l ⁻¹' belowSutures γ) := hopen (isClosed_above_or_on (γ := γ)) fun x hx => by
    refine ⟨fun h1 h2 => ?_, fun h1 => ?_⟩
    · rcases h2 with h2 | ⟨i', z', rfl⟩
      exacts [disjoint_left.1 disjoint_sutures h2 h1, hoff _ _ (.inr h1)]
    · rcases hsides x hx with h2 | h2 | h2
      exacts [absurd (.inl h2) h1, h2, absurd (.inr h2) h1]
  obtain ⟨hA, hB⟩ := isArc_of_periodic hl hlp hli Real.two_pi_pos hU hV disjoint_sutures
    (hmem 0 (by simp)).1 (hmem 0 (by simp)).2 (hne _ _) (hoff _ _) (hoff _ _)
    (by
      rintro _ ⟨t, rfl⟩
      rcases hsides _ (hlb t) with h2 | h2 | ⟨i', z', h2⟩
      · exact .inr (.inl h2)
      · exact .inr (.inr h2)
      · rw [← h2]
        exact .inl (hends i' z' 0 (by simp) (h2 ▸ mem_range_self t)))
    ⟨γ.collar i (z, 1), (hmem 1 (by simp)).1, collar_mem_aboveSutures.2 one_pos⟩
    ⟨γ.collar i (z, -1), (hmem (-1) (by simp)).1, collar_mem_belowSutures.2 (by norm_num)⟩
  -- the arcs are cut short at the annuli
  have key : ∀ (R U : Set M) (c : ℝ), |c| = 1 →
      IsArc ({γ.collar i (z, 0), γ.collar k (w, 0)} ∪ range l ∩ U) (γ.collar i (z, 0))
        (γ.collar k (w, 0)) → (∀ i p, γ.collar i p ∈ U ↔ 0 < c * p.2) →
      (∀ i p, γ.collar i p ∈ R ↔ 1 ≤ c * p.2) → R ⊆ U → R ⊆ (𝓡∂ 3).boundary M →
      (∀ x ∈ U, x ∈ R ∨ ∃ i p, γ.collar i p = x) →
      ∃ α : C(unitInterval, M), Injective α ∧ α 0 = γ.collar i (z, c) ∧ α 1 = γ.collar k (w, c) ∧
        range α = j ⁻¹' F ∩ R := fun R U c hc hA hU hR hRU hRb hUR => by
    have hseg : ∀ (i : Fin γ.numAnnuli) (z : Circle), IsArc ((fun t => γ.collar i (z, c * t)) ''
        Icc 0 1) (γ.collar i (z, 0)) (γ.collar i (z, c)) := fun i z => by
      have h2 := IsArc.of_Icc zero_lt_one (γ := fun t => γ.collar i (z, c * t))
        ((γ.collar i).contMDiff.continuous.comp (by fun_prop)).continuousOn fun s _ t _ hst => by
          have h3 := (Prod.mk.inj ((γ.collar_isEmbedding i).injective hst)).2
          exact mul_left_cancel₀ (fun h => by simp [h] at hc) h3
      simpa using h2
    have hcc : ∀ t, c * (c * t) = t := fun t => by
      rw [← mul_assoc, ← abs_mul_abs_self, hc, one_mul, one_mul]
    have hct : ∀ t ∈ Icc (0 : ℝ) 1, |c * t| ≤ 1 := fun t ht => by
      rw [abs_mul, hc, one_mul, abs_of_nonneg ht.1]
      exact ht.2
    have hsub : ∀ (i' : Fin γ.numAnnuli) (z' : Circle), γ.collar i' (z', 0) ∈
        ({γ.collar i (z, 0), γ.collar k (w, 0)} : Set M) →
        (∀ t : ℝ, |t| ≤ 1 → γ.collar i' (z', t) ∈ range l) →
        (fun t => γ.collar i' (z', c * t)) '' Icc 0 1 ⊆
          {γ.collar i (z, 0), γ.collar k (w, 0)} ∪ range l ∩ U := fun i' z' h2 h3 => by
      rintro _ ⟨t, ht, rfl⟩
      rcases ht.1.eq_or_lt with rfl | h4
      · exact .inl (by simpa using h2)
      · exact .inr ⟨h3 _ (hct t ht), (hU _ _).2 (h4.trans_eq (hcc t).symm)⟩
    obtain ⟨α, h2, h3, h4, h5⟩ := exists_middle hA (hseg i z) (hseg k w)
      (hsub i z (.inl rfl) fun t ht => (hmem t ht).1)
      (hsub k w (.inr rfl) fun t ht => (hmem t ht).2)
      (disjoint_left.2 (by
        rintro _ ⟨s, -, rfl⟩ ⟨t, -, hst⟩
        exact hne _ _ hst.symm))
    refine ⟨α, h2, h3, h4, h5.trans (subset_antisymm ?_ ?_)⟩
    · have hcR : 1 ≤ c * c := by simpa using (hcc 1).ge
      rintro x ((rfl | rfl) | ⟨(hx | hx) | ⟨hx, hxU⟩, hx'⟩)
      · exact ⟨(hlr.subset (hmem c hc.le).1).1, (hR _ _).2 hcR⟩
      · exact ⟨(hlr.subset (hmem c hc.le).2).1, (hR _ _).2 hcR⟩
      · exact absurd (.inl ⟨0, by simp, by simpa using hx.symm⟩) hx'
      · exact absurd (.inr ⟨0, by simp, by simpa using hx.symm⟩) hx'
      · refine ⟨(hlr.subset hx).1, ?_⟩
        rcases hUR x hxU with h6 | ⟨i', p, rfl⟩
        · exact h6
        · refine (hR _ _).2 (not_lt.1 fun h6 => hx' ?_)
          have h7 := (hU _ _).1 hxU
          have h8 : c * p.2 ∈ Icc (0 : ℝ) 1 := ⟨h7.le, h6.le⟩
          have h9 : |p.2| < 1 := by
            rw [← hcc p.2, abs_mul, hc, one_mul, abs_of_pos h7]
            exact h6
          rcases hends i' p.1 p.2 h9 hx with h10 | h10
          · exact .inl ⟨c * p.2, h8,
              (congrArg (fun s => γ.collar i (z, s)) (hcc _)).trans h10.symm⟩
          · exact .inr ⟨c * p.2, h8,
              (congrArg (fun s => γ.collar k (w, s)) (hcc _)).trans h10.symm⟩
    · rintro x ⟨hxF, hxR⟩
      by_cases h6 : x ∈ (fun t => γ.collar i (z, c * t)) '' Icc 0 1 ∪
        (fun t => γ.collar k (w, c * t)) '' Icc 0 1
      · have h7 : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ c * (c * t) → c * t = c := fun t ht h => by
          rw [hcc] at h
          rw [le_antisymm ht.2 h, mul_one]
        rcases h6 with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
        · exact .inl (.inl (congrArg (fun s => γ.collar i (z, s)) (h7 t ht ((hR _ _).1 hxR))))
        · exact .inl (.inr (congrArg (fun s => γ.collar k (w, s)) (h7 t ht ((hR _ _).1 hxR))))
      · exact .inr ⟨.inr ⟨hlr.superset ⟨hxF, hRb hxR⟩, hRU hxR⟩, h6⟩
  have hb := γ.boundary_eq.superset
  refine ⟨key γ.rPlus (aboveSutures γ) 1 (by simp) hA (fun i p => ?_) (fun i p => ?_)
      (fun x hx => .inl hx) (fun x hx => hb (.inl (.inl (.inl hx)))) fun x hx => ?_,
    key γ.rMinus (belowSutures γ) (-1) (by simp) hB (fun i p => ?_) (fun i p => ?_)
      (fun x hx => .inl hx) (fun x hx => hb (.inl (.inl (.inr hx)))) fun x hx => ?_⟩
  · rw [one_mul, collar_mem_aboveSutures]
  · rw [one_mul, γ.mem_rPlus_iff]
  · exact hx.imp id fun ⟨i, p, _, h⟩ => ⟨i, p, h⟩
  · rw [neg_one_mul, collar_mem_belowSutures, neg_pos]
  · rw [neg_one_mul, γ.mem_rMinus_iff, le_neg]
  · exact hx.imp id fun ⟨i, p, _, h⟩ => ⟨i, p, h⟩

end IsCappedFibre

end FurtherProofs.InstantonKnot
