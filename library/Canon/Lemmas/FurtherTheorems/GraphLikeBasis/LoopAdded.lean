/-
Small colourings of a lollipop tree with one more loop.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatPresentation
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.HalfStick
import Canon.Lemmas.WRT.LollipopShape

/-!
# A loop at the univalent vertex of a lollipop tree

A lollipop tree with a single univalent vertex becomes a closed one when a loop is added at this
vertex.

## Main definitions and results

* `FurtherTheorems.GraphLikeBasis.IsLoopAdded`: the incidences of the graph with one more loop.
* `FurtherTheorems.GraphLikeBasis.IsLoopAdded.isClosedLollipopShape`: they are those of a closed
  lollipop tree.
* `FurtherTheorems.GraphLikeBasis.IsLoopAdded.snoc_mem_lollipopColourings_iff`,
  `FurtherTheorems.GraphLikeBasis.IsLoopAdded.exists_equiv_lollipopColourings`: its small colourings.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F F' : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [TopologicalSpace F'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']
  {nV nE g : ℕ} {G : Skein.StripGraph F nV nE} {G' : Skein.StripGraph F' nV (nE + 1)}
  {h : Fin nE × Bool}

/-- With one coloured point there is one univalent vertex. -/
theorem IsFlatPresentation.card_halfEdges_eq_one_iff [T2Space F] [IsManifold (𝓡 2) ∞ F]
    {S E : BordismB.ExtendedSurface} {P : WRT.BandedPoints S}
    {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ} {H : BordismB.ExtendedBordismB E S}
    {κ : H.toBordismB.carrier → F × ℝ} (hκ : IsFlatPresentation G o point P H κ)
    (hP : P.count = 1) (hh : h ∈ G.pointEnds) (v : Fin nV) :
    (G.halfEdges v).card = 1 ↔ v = G.ends h.1 h.2 := by
  refine ⟨fun hv => ?_, fun hv => hv ▸ (Finset.mem_filter.1 hh).2⟩
  obtain ⟨h', hh'⟩ := Finset.card_eq_one.1 hv
  have hm : h' ∈ G.halfEdges v := hh' ▸ Finset.mem_singleton_self h'
  have he : G.ends h'.1 h'.2 = v := (Finset.mem_filter.1 hm).2
  obtain ⟨i, hi⟩ := hκ.points h hh
  obtain ⟨j, hj⟩ := hκ.points h' (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [he]⟩)
  have hij : i = j := Fin.ext (by omega)
  rw [← hij, hi] at hj
  have hb : ∀ b : Bool, (if b then (1 : ℝ) else 0, (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    intro b
    cases b <;> simp
  obtain ⟨h1, h2⟩ := G.strip_injective _ _ _ (hb _) _ (hb _) (congrArg Prod.fst hj)
  have h3 : h.2 = h'.2 := by
    have := congrArg Prod.fst h2
    cases h4 : h.2 <;> cases h5 : h'.2 <;> simp_all
  rw [h1, h3, he]

/-- Only the colours at the univalent vertices count. -/
theorem lollipopColourings_congr {loop : Fin g → Fin nE} {p : ℕ} {point point' : Fin nV → ℕ}
    (hp : ∀ v, (G.halfEdges v).card = 1 → point v = point' v) :
    WRT.lollipopColourings G loop p point = WRT.lollipopColourings G loop p point' := by
  refine Set.ext fun σ => and_congr_right fun _ => and_congr_left fun _ => forall₂_congr
    fun v hv => ?_
  rw [hp v hv]

/-- The banded graph `G'` has the incidences of `G` with a loop added at the end of the half-edge
`h`, the only one at a univalent vertex. -/
structure IsLoopAdded (G : Skein.StripGraph F nV nE) (h : Fin nE × Bool)
    (G' : Skein.StripGraph F' nV (nE + 1)) : Prop where
  card_eq_one_iff : ∀ v, (G.halfEdges v).card = 1 ↔ v = G.ends h.1 h.2
  ends_castSucc : ∀ e b, G'.ends (Fin.castSucc e) b = G.ends e b
  ends_last : ∀ b, G'.ends (Fin.last nE) b = G.ends h.1 h.2

/-- The loops with one more. -/
def addLoop (loop : Fin g → Fin nE) : Fin (g + 1) → Fin (nE + 1) :=
  Fin.snoc (α := fun _ => Fin (nE + 1)) (fun i => (loop i).castSucc) (Fin.last nE)

@[simp]
theorem addLoop_castSucc (loop : Fin g → Fin nE) (i : Fin g) :
    addLoop loop i.castSucc = (loop i).castSucc :=
  Fin.snoc_castSucc (α := fun _ => Fin (nE + 1)) ..

@[simp]
theorem addLoop_last (loop : Fin g → Fin nE) : addLoop loop (Fin.last g) = Fin.last nE :=
  Fin.snoc_last (α := fun _ => Fin (nE + 1)) ..

theorem addLoop_injective {loop : Fin g → Fin nE} (hi : Injective loop) :
    Injective (addLoop loop) := fun i j hij => by
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rfl
    | cast j =>
      rw [addLoop_last, addLoop_castSucc] at hij
      exact (Fin.castSucc_ne_last _ hij.symm).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      rw [addLoop_last, addLoop_castSucc] at hij
      exact (Fin.castSucc_ne_last _ hij).elim
    | cast j =>
      rw [addLoop_castSucc, addLoop_castSucc] at hij
      rw [hi (Fin.castSucc_injective _ hij)]

/-- The old half-edges among the new ones. -/
def oldHalfEdge : Fin nE × Bool ↪ Fin (nE + 1) × Bool := Fin.castSuccEmb.prodMap (.refl Bool)

namespace IsLoopAdded

variable (hl : IsLoopAdded G h G')
include hl

theorem halfEdges_of_ne {v : Fin nV} (hv : v ≠ G.ends h.1 h.2) :
    G'.halfEdges v = (G.halfEdges v).map oldHalfEdge := by
  ext ⟨e, b⟩
  simp only [Skein.StripGraph.halfEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_map]
  induction e using Fin.lastCases with
  | last =>
    refine iff_of_false (fun h' => hv ((hl.ends_last b).symm.trans h').symm) ?_
    rintro ⟨x, -, hx⟩
    exact Fin.castSucc_ne_last _ (congrArg Prod.fst hx)
  | cast e =>
    rw [hl.ends_castSucc]
    refine ⟨fun h' => ⟨(e, b), h', rfl⟩, ?_⟩
    rintro ⟨⟨e', b'⟩, hx, hx'⟩
    obtain rfl : e' = e := Fin.castSucc_injective _ (congrArg Prod.fst hx')
    obtain rfl : b' = b := congrArg Prod.snd hx'
    exact hx

theorem halfEdges_old : G.halfEdges (G.ends h.1 h.2) = {h} := by
  obtain ⟨h', hh⟩ := Finset.card_eq_one.1 ((hl.card_eq_one_iff _).2 rfl)
  have h1 : h ∈ G.halfEdges (G.ends h.1 h.2) := by simp [Skein.StripGraph.halfEdges]
  rw [hh, Finset.mem_singleton] at h1
  rw [hh, h1]

theorem halfEdges_self : G'.halfEdges (G.ends h.1 h.2) =
    {oldHalfEdge h, (Fin.last nE, false), (Fin.last nE, true)} := by
  ext ⟨e, b⟩
  simp only [Skein.StripGraph.halfEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  induction e using Fin.lastCases with
  | last =>
    refine iff_of_true (hl.ends_last b) (Or.inr ?_)
    cases b <;> simp
  | cast e =>
    rw [hl.ends_castSucc]
    have h1 : (e, b) ∈ G.halfEdges (G.ends h.1 h.2) ↔ (e, b) = h := by
      rw [hl.halfEdges_old, Finset.mem_singleton]
    simp only [Skein.StripGraph.halfEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    rw [h1, ← oldHalfEdge.injective.eq_iff]
    refine ⟨Or.inl, fun h' => h'.resolve_right ?_⟩
    rintro (h' | h') <;> exact Fin.castSucc_ne_last e (congrArg Prod.fst h')

theorem card_halfEdges_self : (G'.halfEdges (G.ends h.1 h.2)).card = 3 := by
  have h1 : ∀ b, oldHalfEdge h ≠ (Fin.last nE, b) := fun b h' =>
    Fin.castSucc_ne_last h.1 (congrArg Prod.fst h')
  rw [hl.halfEdges_self, Finset.card_insert_of_notMem (by simp [h1]), Finset.card_pair (by simp)]

/-- The new graph has no univalent vertices. -/
theorem card_halfEdges_ne_one (v : Fin nV) : (G'.halfEdges v).card ≠ 1 := by
  by_cases hv : v = G.ends h.1 h.2
  · rw [hv, hl.card_halfEdges_self]
    norm_num
  · rw [hl.halfEdges_of_ne hv, Finset.card_map]
    exact fun h' => hv ((hl.card_eq_one_iff v).1 h')

variable {loop : Fin g → Fin nE}

/-- **The new graph has the incidences of a closed lollipop tree.** -/
theorem isClosedLollipopShape (hG : WRT.IsLollipopShape G loop) (hg : 0 < g) :
    WRT.IsClosedLollipopShape G' (addLoop loop) := by
  obtain ⟨hi, he, hv, -⟩ := hG
  refine ⟨addLoop_injective hi, fun e => ?_, Or.inr ⟨by omega, fun v => ?_⟩⟩
  · induction e using Fin.lastCases with
    | last =>
      exact iff_of_true ((hl.ends_last _).trans (hl.ends_last _).symm) ⟨Fin.last g, addLoop_last _⟩
    | cast e =>
      rw [hl.ends_castSucc, hl.ends_castSucc, he]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.castSucc, addLoop_castSucc _ _⟩
      · rintro ⟨i, hie⟩
        induction i using Fin.lastCases with
        | last =>
          rw [addLoop_last] at hie
          exact (Fin.castSucc_ne_last _ hie.symm).elim
        | cast i =>
          rw [addLoop_castSucc] at hie
          exact ⟨i, Fin.castSucc_injective _ hie⟩
  · by_cases h' : v = G.ends h.1 h.2
    · rw [h', hl.card_halfEdges_self]
    · rw [hl.halfEdges_of_ne h', Finset.card_map]
      rcases hv with ⟨-, rfl, -⟩ | ⟨-, hv⟩
      · exact (h' (Subsingleton.elim _ _)).elim
      · exact (hv v).resolve_right fun h1 => h' ((hl.card_eq_one_iff v).1 h1)

theorem ends_loop_ne (he : ∀ i, G.ends (loop i) false = G.ends (loop i) true) (i : Fin g) :
    G.ends (loop i) false ≠ G.ends h.1 h.2 := fun h' => by
  have h1 : ∀ b, (loop i, b) = h := fun b => by
    have : (loop i, b) ∈ G.halfEdges (G.ends h.1 h.2) := by
      cases b <;> simp [Skein.StripGraph.halfEdges, ← h', he]
    rwa [hl.halfEdges_old, Finset.mem_singleton] at this
  simpa using (h1 false).trans (h1 true).symm

/-- The old loops keep the colours of their sticks. -/
theorem stickColour_castSucc (he : ∀ i, G.ends (loop i) false = G.ends (loop i) true)
    (τ : Fin (nE + 1) → ℕ) (i : Fin g) : WRT.stickColour G' (addLoop loop) τ i.castSucc =
      WRT.stickColour G loop (fun e => τ e.castSucc) i := by
  rw [WRT.stickColour, WRT.stickColour, addLoop_castSucc, hl.ends_castSucc,
    hl.halfEdges_of_ne (hl.ends_loop_ne he i), Finset.filter_map, Finset.sum_map]
  refine Finset.sum_congr (Finset.filter_congr fun x _ => ?_) fun x _ => rfl
  exact (Fin.castSucc_injective nE).ne_iff

/-- The stick of the new loop is the edge at the univalent vertex. -/
theorem stickColour_last (τ : Fin (nE + 1) → ℕ) :
    WRT.stickColour G' (addLoop loop) τ (Fin.last g) = τ h.1.castSucc := by
  have h1 : (G'.halfEdges (G.ends h.1 h.2)).filter (fun x => x.1 ≠ Fin.last nE) =
      {oldHalfEdge h} := by
    rw [hl.halfEdges_self]
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hx⟩
      · rfl
      · exact (hx rfl).elim
      · exact (hx rfl).elim
    · rintro rfl
      exact ⟨Or.inl rfl, Fin.castSucc_ne_last _⟩
  rw [WRT.stickColour, addLoop_last, hl.ends_last, h1, Finset.sum_singleton]
  rfl

/-- **The small colourings of the new graph** are those of the old one together with the colour of
the new loop. -/
theorem snoc_mem_lollipopColourings_iff
    (he : ∀ i, G.ends (loop i) false = G.ends (loop i) true) {p a : ℕ} {σ : Fin nE → ℕ} :
    Fin.snoc (α := fun _ => ℕ) σ a ∈ WRT.lollipopColourings G' (addLoop loop) p ↔
      ∃ c ≤ a, a + 1 ≤ (p - 1) / 2 ∧ σ ∈ WRT.lollipopColourings G loop p fun _ => 2 * c := by
  set τ : Fin (nE + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) σ a with hτ
  have hτ1 : ∀ e, τ (Fin.castSucc e) = σ e := fun e => Fin.snoc_castSucc (α := fun _ => ℕ) ..
  have hτ2 : τ (Fin.last nE) = a := Fin.snoc_last (α := fun _ => ℕ) ..
  have hst : ∀ i : Fin g, WRT.stickColour G' (addLoop loop) τ i.castSucc =
      WRT.stickColour G loop σ i := fun i => by
    rw [hl.stickColour_castSucc he]
    exact congrArg (fun σ => WRT.stickColour G loop σ i) (funext hτ1)
  have hold : ∀ v, v ≠ G.ends h.1 h.2 → ∀ x ∈ G.halfEdges v, oldHalfEdge x ∈ G'.halfEdges v :=
    fun v hv x hx => hl.halfEdges_of_ne hv ▸ Finset.mem_map_of_mem _ hx
  constructor
  · rintro ⟨h1, -, h3⟩
    obtain ⟨c, hc, hca, hap⟩ := h1 (Fin.last g)
    rw [hl.stickColour_last, hτ1] at hc
    rw [addLoop_last, hτ2] at hca hap
    refine ⟨c, hca, hap, fun i => ?_, fun v hv x hx => ?_,
      fun v hv x hx y hy z hz hxy hyz hzx => ?_⟩
    · have := h1 i.castSucc
      rwa [hst, addLoop_castSucc, hτ1] at this
    · obtain rfl := (hl.card_eq_one_iff v).1 hv
      rw [hl.halfEdges_old, Finset.mem_singleton] at hx
      rw [hx, hc]
    · have hv' : v ≠ G.ends h.1 h.2 := fun h' => by
        rw [(hl.card_eq_one_iff v).2 h'] at hv
        omega
      have := h3 v (by rw [hl.halfEdges_of_ne hv', Finset.card_map, hv]) _ (hold v hv' x hx) _
        (hold v hv' y hy) _ (hold v hv' z hz) (oldHalfEdge.injective.ne hxy)
        (oldHalfEdge.injective.ne hyz) (oldHalfEdge.injective.ne hzx)
      simpa [oldHalfEdge, hτ1] using this
  · rintro ⟨c, hca, hap, h1, h2, h3⟩
    have hc : σ h.1 = 2 * c := h2 _ ((hl.card_eq_one_iff _).2 rfl) h (by simp [hl.halfEdges_old])
    refine ⟨fun i => ?_, fun v hv => ?_, fun v hv x hx y hy z hz hxy hyz hzx => ?_⟩
    · induction i using Fin.lastCases with
      | last => exact ⟨c, by rw [hl.stickColour_last, hτ1, hc], by rwa [addLoop_last, hτ2],
          by rwa [addLoop_last, hτ2]⟩
      | cast i =>
        rw [hst, addLoop_castSucc, hτ1]
        exact h1 i
    · by_cases h' : v = G.ends h.1 h.2
      · rw [h', hl.card_halfEdges_self] at hv
        omega
      · rw [hl.halfEdges_of_ne h', Finset.card_map] at hv
        exact (h' ((hl.card_eq_one_iff v).1 hv)).elim
    · by_cases h' : v = G.ends h.1 h.2
      · have e1 : τ (oldHalfEdge h).1 = 2 * c := (hτ1 _).trans hc
        rw [h', hl.halfEdges_self] at hx hy hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          rcases hz with rfl | rfl | rfl <;>
          first
          | exact absurd rfl hxy
          | exact absurd rfl hyz
          | exact absurd rfl hzx
          | simp only [e1, hτ2, TuraevViro.Admissible, Nat.even_iff]
            omega
      · rw [hl.halfEdges_of_ne h'] at hx hy hz hv
        obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 hx
        obtain ⟨y, hy', rfl⟩ := Finset.mem_map.1 hy
        obtain ⟨z, hz', rfl⟩ := Finset.mem_map.1 hz
        have := h3 v (by rwa [Finset.card_map] at hv) x hx' y hy' z hz' (ne_of_apply_ne _ hxy)
          (ne_of_apply_ne _ hyz) (ne_of_apply_ne _ hzx)
        simpa [oldHalfEdge, hτ1] using this

/-- The small colourings of the new graph, for `m = (p - 1) / 2`: half the colour `2 c` of the edge
at the old univalent vertex, a small colouring of the old graph, and the excess `j < m - c` of the
colour of the new loop. -/
theorem exists_equiv_lollipopColourings
    (he : ∀ i, G.ends (loop i) false = G.ends (loop i) true) (p : ℕ) :
    ∃ e : (Σ c : Fin ((p - 1) / 2), WRT.lollipopColourings G loop p (fun _ => 2 * (c : ℕ)) ×
        Fin ((p - 1) / 2 - c)) ≃ WRT.lollipopColourings G' (addLoop loop) p,
      ∀ c σ j, (e ⟨c, σ, j⟩ : Fin (nE + 1) → ℕ) =
        Fin.snoc (α := fun _ => ℕ) (σ : Fin nE → ℕ) (c + j : ℕ) := by
  refine ⟨Equiv.ofBijective (fun x => ⟨Fin.snoc (α := fun _ => ℕ) (x.2.1 : Fin nE → ℕ)
    (x.1 + x.2.2 : ℕ), (hl.snoc_mem_lollipopColourings_iff he).2
      ⟨x.1, by omega, by omega, x.2.1.2⟩⟩) ⟨?_, ?_⟩, fun _ _ _ => rfl⟩
  · rintro ⟨c, ⟨σ, hσ⟩, j⟩ ⟨c', ⟨σ', hσ'⟩, j'⟩ hx
    obtain ⟨hx1, hx2⟩ := Fin.snoc_injective2 (α := fun _ => ℕ) (congrArg Subtype.val hx)
    obtain rfl : σ = σ' := hx1
    have hu := (hl.card_eq_one_iff _).2 rfl
    have hm : h ∈ G.halfEdges (G.ends h.1 h.2) := by simp [hl.halfEdges_old]
    have hcc : 2 * (c : ℕ) = 2 * c' := (hσ.2.1 _ hu h hm).symm.trans (hσ'.2.1 _ hu h hm)
    obtain rfl : c = c' := Fin.ext (by omega)
    obtain rfl : j = j' := Fin.ext (Nat.add_left_cancel hx2)
    rfl
  · rintro ⟨τ, hτ⟩
    rw [← Fin.snoc_init_self (α := fun _ => ℕ) τ] at hτ
    obtain ⟨c, hca, hap, hσ⟩ := (hl.snoc_mem_lollipopColourings_iff he).1 hτ
    have hj : τ (Fin.last nE) - c < (p - 1) / 2 - c := by omega
    refine ⟨⟨⟨c, by omega⟩, ⟨_, hσ⟩, ⟨_, hj⟩⟩, Subtype.ext ?_⟩
    show Fin.snoc (α := fun _ => ℕ) (Fin.init τ) (c + (τ (Fin.last nE) - c)) = τ
    rw [Nat.add_sub_cancel' hca, Fin.snoc_init_self]

/-- The old loops keep their exponents. -/
theorem loopExponent_castSucc (he : ∀ i, G.ends (loop i) false = G.ends (loop i) true)
    (σ : Fin nE → ℕ) (a : ℕ) (i : Fin g) :
    WRT.loopExponent G' (addLoop loop) (Fin.snoc (α := fun _ => ℕ) σ a) i.castSucc =
      WRT.loopExponent G loop σ i := by
  simp [WRT.loopExponent, hl.stickColour_castSucc he]

/-- The exponent of the new loop. -/
theorem loopExponent_last (σ : Fin nE → ℕ) (a : ℕ) :
    WRT.loopExponent G' (addLoop loop) (Fin.snoc (α := fun _ => ℕ) σ a) (Fin.last g) =
      a - σ h.1 / 2 := by
  simp [WRT.loopExponent, hl.stickColour_last]

/-- With halved sticks on the loops, the new loop has half the colour of the edge at the old
univalent vertex. -/
theorem halfStickColouring_snoc (hi : Injective loop)
    (he : ∀ i, G.ends (loop i) false = G.ends (loop i) true) (σ : Fin nE → ℕ) (a : ℕ) :
    WRT.halfStickColouring G' (addLoop loop) (Fin.snoc (α := fun _ => ℕ) σ a) =
      Fin.snoc (α := fun _ => ℕ) (WRT.halfStickColouring G loop σ) (σ h.1 / 2) := by
  funext e
  induction e using Fin.lastCases with
  | last =>
    have h1 := halfStickColouring_loop (G := G') (σ := Fin.snoc (α := fun _ => ℕ) σ a)
      (addLoop_injective hi) (Fin.last g)
    rw [addLoop_last, hl.stickColour_last] at h1
    simpa using h1
  | cast e =>
    rw [Fin.snoc_castSucc (α := fun _ => ℕ)]
    by_cases h' : ∃ i, loop i = e
    · obtain ⟨i, rfl⟩ := h'
      have h1 := halfStickColouring_loop (G := G') (σ := Fin.snoc (α := fun _ => ℕ) σ a)
        (addLoop_injective hi) i.castSucc
      rw [addLoop_castSucc, hl.stickColour_castSucc he] at h1
      rw [h1, halfStickColouring_loop hi]
      simp
    · push Not at h'
      rw [halfStickColouring_of_ne h', halfStickColouring_of_ne fun i hie => ?_]
      · simp
      · induction i using Fin.lastCases with
        | last => exact Fin.castSucc_ne_last _ (hie.symm.trans (addLoop_last _))
        | cast i =>
          exact h' i (Fin.castSucc_injective _ ((addLoop_castSucc _ _).symm.trans hie))

end IsLoopAdded

end FurtherTheorems.GraphLikeBasis
