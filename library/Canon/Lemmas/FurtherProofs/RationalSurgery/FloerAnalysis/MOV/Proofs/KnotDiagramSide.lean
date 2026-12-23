/-
A Heegaard diagram of a knot is placed at a side of the knot.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotDiagramPlaced
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotNodeOfCharts.Main
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlacedMap
import Canon.Lemmas.Knot.CarrierRange
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.ArcNormalChart
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.KnotDiagramDiscs
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.KnotDiagramStraight
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.FamilyInverse

/-!
# Diagrams of a knot are placed at sides

The straight knot of a diagram has one arc in each side of a node, with normal charts over
parametrisations of the surface which share the feet, so that the low side is a side of the knot.
There the diagram is placed, its discs pushed off the knot.  The diffeomorphism which straightened
the knot carries all of this back.

## Main results

* `FloerAnalysis.MOV.exists_sideCharts`: the two normal charts with common feet.
* `FloerAnalysis.MOV.exists_family_isKnotSide_isKnotPlaced`,
  `FloerAnalysis.MOV.exists_isKnotSide_isKnotPlaced`.
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV
open FurtherProofs.RationalSurgery
open Canon

variable {M : ClosedOrientedManifold 3} {g : ℕ} {H₁ H₂ : Set M.carrier}

/-- The closed half plane at the left or right of the unit circle as a point of the disc. -/
private def endPoint (c : ℂ) (hc : ‖c‖ = 1) : closedBall (0 : ℂ) 1 :=
  ⟨c, by rw [mem_closedBall_zero_iff, hc]⟩

/-- The reflection of the disc in the imaginary axis. -/
private def mirror (x : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨-starRingEnd ℂ (x : ℂ), mem_closedBall_zero_iff.2
    (by rw [norm_neg, Complex.norm_conj]; exact mem_closedBall_zero_iff.1 x.2)⟩

private theorem mirror_mirror (x : closedBall (0 : ℂ) 1) : mirror (mirror x) = x :=
  Subtype.ext (by simp [mirror])

/-- Two maps of the disc with the same two values at the ends of its diameter can be made equal
there by a reflection of the second. -/
private theorem exists_sameEnds {X : Type*} [TopologicalSpace X] {D D' : closedBall (0 : ℂ) 1 → X}
    (hD : Injective D) (hD' : IsEmbedding D')
    (h : ∀ x, D x ∈ ({D' (endPoint (-1) (by simp)), D' (endPoint 1 (by simp))} : Set X) ↔
      (x : ℂ) = -1 ∨ (x : ℂ) = 1) :
    ∃ E, IsEmbedding E ∧ range E = range D' ∧
      (∀ x : closedBall (0 : ℂ) 1, ∃ y : closedBall (0 : ℂ) 1, E x = D' y ∧ ‖(y : ℂ)‖ = ‖(x : ℂ)‖ ∧
        (y : ℂ).im = (x : ℂ).im) ∧
      E (endPoint (-1) (by simp)) = D (endPoint (-1) (by simp)) ∧
      E (endPoint 1 (by simp)) = D (endPoint 1 (by simp)) := by
  have hne : D (endPoint (-1) (by simp)) ≠ D (endPoint 1 (by simp)) := fun he => by
    have := congrArg (fun x : closedBall (0 : ℂ) 1 => (x : ℂ).re) (hD he)
    simp [endPoint] at this
    linarith
  have ha := (h (endPoint (-1) (by simp))).2 (Or.inl rfl)
  have hb := (h (endPoint 1 (by simp))).2 (Or.inr rfl)
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (ha.trans hb.symm) hne
  · exact ⟨D', hD', rfl, fun x => ⟨x, rfl, rfl, rfl⟩, ha.symm, hb.symm⟩
  · have hm : Continuous mirror := Continuous.subtype_mk
      (Complex.continuous_conj.comp continuous_subtype_val).neg _
    refine ⟨D' ∘ mirror, hD'.comp (Homeomorph.mk
      ⟨mirror, mirror, mirror_mirror, mirror_mirror⟩ hm hm).isEmbedding,
      Surjective.range_comp (fun x => ⟨mirror x, mirror_mirror x⟩) D',
      fun x => ⟨mirror x, rfl, by simp [mirror], by simp [mirror]⟩, ?_, ?_⟩
    · rw [ha]
      exact congrArg D' (Subtype.ext (by simp [mirror, endPoint]))
    · rw [hb]
      exact congrArg D' (Subtype.ext (by simp [mirror, endPoint]))
  · exact absurd (ha.trans hb.symm) hne

/-- The frontier of a side of a splitting by a node. -/
theorem frontier_sides {H : HeegaardFlow M} (m : H.MiddleSurface)
    (h₁ : closure m.lowSide = H₁) (h₂ : m.lowSideᶜ = H₂) :
    frontier H₁ = H₁ ∩ H₂ ∧ frontier H₂ = H₁ ∩ H₂ := by
  rw [← h₁, ← h₂, Bridge.frontier_closure_lowSide, frontier_compl,
    ← Bridge.closure_lowSide_inter_compl]
  exact ⟨rfl, rfl⟩

/-- A straight knot with one arc in each side of a node has normal charts of the two arcs over
parametrisations of the surface with the same feet. -/
theorem exists_sideCharts (N : SplittingNode M) {k : ℕ} (hk : k = 1)
    (h₁ : closure N.middle.lowSide = H₁) (h₂ : N.middle.lowSideᶜ = H₂)
    {α β : Fin (g + k - 1) → Circle → M.carrier} {w z : Fin k → M.carrier}
    {K : Knot.Link (𝓡 3) M.carrier 1} (hK : Manifold3.IsKnotDiagram g k H₁ H₂ α β w z K)
    (hst : ∀ p, N.middle.collar (p, 0) ∈ range (K 0) →
      IsStraightAt N.middle.collar (range (K 0)) p) :
    ∃ (σ₁ σ₂ : EuclideanSpace ℝ (Fin 2) → N.middle.surface.carrier) (η₁ η₂ : ℝ)
      (a₁ a₂ : Set M.carrier) (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 3) → M.carrier),
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ σ₁ ∧ Injective σ₁ ∧
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ σ₂ ∧ Injective σ₂ ∧
      MOV.IsNormalChart N.middle.collar (closure N.middle.lowSide) σ₁ η₁ a₁ ψ₁ ∧
      MOV.IsNormalChart (fun q => N.middle.collar (q.1, -q.2)) N.middle.lowSideᶜ σ₂ η₂ a₂ ψ₂ ∧
      σ₂ !₂[1, 0] = σ₁ !₂[1, 0] ∧ σ₂ !₂[-1, 0] = σ₁ !₂[-1, 0] ∧
      range (K.toCircle 0) = a₁ ∪ a₂ := by
  subst hk
  obtain ⟨D₁, hD₁, -, hD₁s, hD₁K, hD₁cov⟩ := hK.lower_arcs
  obtain ⟨D₂, hD₂, -, hD₂s, hD₂K, hD₂cov⟩ := hK.upper_arcs
  obtain ⟨hf₁, hf₂⟩ := frontier_sides N.middle h₁ h₂
  have hcar : K.carrier = range (K 0) := K.carrier_eq_range
  -- the points of the knot on the surface
  have hends : ∀ (D : closedBall (0 : ℂ) 1 → M.carrier),
      (∀ x, D x ∈ H₁ ∩ H₂ ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) →
      (∀ x, D x ∈ K.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) →
      ∀ x, D x ∈ range w ∪ range z ↔ (x : ℂ) = -1 ∨ (x : ℂ) = 1 := by
    intro D hs hk x
    rw [← hK.carrier_inter, mem_inter_iff, hk, hs]
    constructor
    · rintro ⟨⟨hn, hle⟩, -, hge⟩
      have him : (x : ℂ).im = 0 := le_antisymm hle hge
      have hre : (x : ℂ).re ^ 2 = 1 := by
        have := Complex.sq_norm (x : ℂ)
        rw [hn, Complex.normSq_apply, him] at this
        linarith
      rcases mul_eq_zero.1 (show ((x : ℂ).re - 1) * ((x : ℂ).re + 1) = 0 by linarith) with h | h
      · exact Or.inr (Complex.ext (by simp; linarith) (by simp [him]))
      · exact Or.inl (Complex.ext (by simp; linarith) (by simp [him]))
    · rintro (h | h) <;> simp [h]
  have hs₁ : ∀ x, D₁ 0 x ∈ H₁ ∩ H₂ ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im := fun x => by
    rw [mem_inter_iff, and_iff_right ((hD₁ 0).2 (mem_range_self x)).1, hD₁s]
  have hs₂ : ∀ x, D₂ 0 x ∈ H₁ ∩ H₂ ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im := fun x => by
    rw [mem_inter_iff, and_iff_left ((hD₂ 0).2 (mem_range_self x)).1, hD₂s]
  have hpair : range w ∪ range z =
      {D₂ 0 (endPoint (-1) (by simp)), D₂ 0 (endPoint 1 (by simp))} := by
    refine (eq_of_subset_of_ncard_le ?_ ?_ ((finite_range w).union (finite_range z))).symm
    · rintro x (rfl | rfl)
      exacts [(hends _ hs₂ (hD₂K 0) _).2 (Or.inl rfl), (hends _ hs₂ (hD₂K 0) _).2 (Or.inr rfl)]
    · rw [ncard_pair ((hD₂ 0).1.injective.ne fun h => by
        have := congrArg (fun x : closedBall (0 : ℂ) 1 => (x : ℂ).re) h
        simp [endPoint] at this; linarith)]
      refine (ncard_union_le _ _).trans (le_of_eq ?_)
      rw [range_unique, range_unique, ncard_singleton, ncard_singleton]
  obtain ⟨E₂, hE₂, hE₂r, hE₂y, hE₂a, hE₂b⟩ := exists_sameEnds (hD₁ 0).1.injective (hD₂ 0).1
    fun x => by rw [← hpair]; exact hends _ hs₁ (hD₁K 0) x
  have hE₂K : ∀ x, E₂ x ∈ range (K 0) ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0 := fun x => by
    obtain ⟨y, hy, hn, hi⟩ := hE₂y x
    rw [hy, ← hcar, hD₂K, hn, hi]
  -- the charts
  obtain ⟨σ₁, η₁, ψ₁, hσ₁, hσ₁i, hψ₁, -, hc₁⟩ := exists_arcNormalChart
    (Bridge.isSideBicollar_closure_lowSide N.middle) K (hD₁ 0).1
    (fun x hx => h₁.ge ((hD₁ 0).2 hx).1)
    (fun x => by rw [h₁, hf₁]; exact hs₁ x) (fun x => by rw [← hcar]; exact hD₁K 0 x)
    hst isOpen_univ (subset_univ _)
  obtain ⟨σ₂, η₂, ψ₂, hσ₂, hσ₂i, hψ₂, -, hc₂⟩ := exists_arcNormalChart
    (Bridge.isSideBicollar_compl_lowSide N.middle) K hE₂
    (fun x hx => h₂.ge ((hD₂ 0).2 (hE₂r.le hx)).1)
    (fun x => by
      obtain ⟨y, hy, hn, hi⟩ := hE₂y x
      rw [h₂, hf₂, hy, hs₂, hn, hi]) hE₂K
    (fun p hp => (hst p (by simpa using hp)).reverse) isOpen_univ (subset_univ _)
  have hcollar : ∀ p q, N.middle.collar (p, 0) = N.middle.collar (q, 0) → p = q := fun p q h =>
    (Prod.ext_iff.1 (N.middle.injective h)).1
  refine ⟨σ₁, σ₂, η₁, η₂, _, _, ψ₁, ψ₂, hσ₁, hσ₁i, hσ₂, hσ₂i, hψ₁, hψ₂, hcollar _ _ ?_,
    hcollar _ _ ?_, ?_⟩
  · have h := (hc₂ (endPoint 1 (by simp))).2 rfl
    simp only [neg_zero] at h
    exact h.trans (hE₂b.trans ((hc₁ (endPoint 1 (by simp))).2 rfl).symm)
  · have h := (hc₂ (endPoint (-1) (by simp))).1 rfl
    simp only [neg_zero] at h
    exact h.trans (hE₂a.trans ((hc₁ (endPoint (-1) (by simp))).1 rfl).symm)
  · rw [Knot.Link.range_toCircle]
    refine subset_antisymm (fun x hx => ?_) (union_subset ?_ ?_)
    · rcases (hK.isPointed.1.isHeegaardSplitting.union_eq_univ.ge (mem_univ x)) with h | h
      · obtain ⟨i, y, rfl⟩ := mem_iUnion.1 (hD₁cov ⟨hcar.ge hx, h⟩)
        obtain rfl := Subsingleton.elim i 0
        exact Or.inl ⟨y, (hD₁K 0 y).1 (hcar.ge hx), rfl⟩
      · obtain ⟨i, hy⟩ := mem_iUnion.1 (hD₂cov ⟨hcar.ge hx, h⟩)
        obtain rfl := Subsingleton.elim i 0
        obtain ⟨y, rfl⟩ := hE₂r.ge hy
        exact Or.inr ⟨y, (hE₂K y).1 hx, rfl⟩
    · rintro - ⟨y, hy, rfl⟩
      exact hcar.le ((hD₁K 0 y).2 hy)
    · rintro - ⟨y, hy, rfl⟩
      exact (hE₂K y).2 hy

/-- The circles of a diagram with a straight knot bound discs off the knot in their sides. -/
theorem exists_discs_of_straight (N : SplittingNode M) {k : ℕ}
    (h₁ : closure N.middle.lowSide = H₁) (h₂ : N.middle.lowSideᶜ = H₂)
    {α β : Fin (g + k - 1) → Circle → M.carrier} {w z : Fin k → M.carrier}
    {K : Knot.Link (𝓡 3) M.carrier 1} (hK : Manifold3.IsKnotDiagram g k H₁ H₂ α β w z K)
    (hst : ∀ p, N.middle.collar (p, 0) ∈ range (K 0) →
      IsStraightAt N.middle.collar (range (K 0)) p) :
    (∀ i, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ H₁ \ range (K.toCircle 0) ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = α i u) ∧
    ∀ i, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ H₂ \ range (K.toCircle 0) ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = β i u := by
  obtain ⟨hf₁, hf₂⟩ := frontier_sides N.middle h₁ h₂
  have hp := hK.isPointed.1
  rw [Knot.Link.range_toCircle]
  constructor <;> intro i
  · obtain ⟨D, hD, hdis, hDs, hDK, hcov⟩ := hK.lower_arcs
    obtain ⟨F, hF, hFA, -, hFrim⟩ := hp.lower_bounds i
    obtain ⟨F', hF', heq⟩ := exists_disc_off_straight (A := H₁) (R := range (K 0)) (D := D)
      (fun j U hU hEU => by
        obtain ⟨σ, η, ψ, -, -, h, hr, -⟩ := exists_arcNormalChart
          (h₁ ▸ Bridge.isSideBicollar_closure_lowSide N.middle) K (hD j).1
          ((hD j).2.trans sdiff_subset)
          (fun x => by rw [hf₁, mem_inter_iff, and_iff_right ((hD j).2 (mem_range_self x)).1, hDs])
          (fun x => K.carrier_eq_range ▸ hDK j x) hst hU hEU
        exact ⟨σ, η, ψ, h, hr⟩)
      (fun j => (hD j).1) hdis (fun j x => K.carrier_eq_range ▸ hDK j x)
      (K.carrier_eq_range ▸ hcov)
      (isCompact_iUnion fun j =>
        isCompact_range (hp.lower_isEmbedding j).continuous).isClosed
      (fun j => subset_compl_iff_disjoint_right.1 fun x hx => ((hD j).2 hx).2)
      ⟨F, hF.continuous⟩ hFA fun ζ hζ => mem_iUnion.2 ⟨i, ⟨ζ, mem_sphere_zero_iff_norm.2 hζ⟩,
        (hFrim ζ ⟨ζ, mem_sphere_zero_iff_norm.2 hζ⟩ rfl).symm⟩
    exact ⟨F', hF', fun ζ u hu => (heq ζ (by rw [hu, Circle.norm_coe])).trans (hFrim ζ u hu)⟩
  · obtain ⟨D, hD, hdis, hDs, hDK, hcov⟩ := hK.upper_arcs
    obtain ⟨F, hF, hFA, -, hFrim⟩ := hp.upper_bounds i
    obtain ⟨F', hF', heq⟩ := exists_disc_off_straight (A := H₂) (R := range (K 0)) (D := D)
      (u := fun q => N.middle.collar (q.1, -q.2))
      (fun j U hU hEU => by
        obtain ⟨σ, η, ψ, -, -, h, hr, -⟩ := exists_arcNormalChart
          (h₂ ▸ Bridge.isSideBicollar_compl_lowSide N.middle) K (hD j).1
          ((hD j).2.trans sdiff_subset)
          (fun x => by rw [hf₂, mem_inter_iff, and_iff_left ((hD j).2 (mem_range_self x)).1, hDs])
          (fun x => K.carrier_eq_range ▸ hDK j x)
          (fun p hp' => (hst p (by simpa using hp')).reverse) hU hEU
        exact ⟨σ, η, ψ, h, hr⟩)
      (fun j => (hD j).1) hdis (fun j x => K.carrier_eq_range ▸ hDK j x)
      (K.carrier_eq_range ▸ hcov)
      (isCompact_iUnion fun j =>
        isCompact_range (hp.upper_isEmbedding j).continuous).isClosed
      (fun j => subset_compl_iff_disjoint_right.1 fun x hx => ((hD j).2 hx).2)
      ⟨F, hF.continuous⟩ hFA fun ζ hζ => mem_iUnion.2 ⟨i, ⟨ζ, mem_sphere_zero_iff_norm.2 hζ⟩,
        (hFrim ζ ⟨ζ, mem_sphere_zero_iff_norm.2 hζ⟩ rfl).symm⟩
    exact ⟨F', hF', fun ζ u hu => (heq ζ (by rw [hu, Circle.norm_coe])).trans (hFrim ζ u hu)⟩

/-- A diagram of a knot on its surface in a connected manifold is placed at a side of the knot
by the end of a family from the identity, supported in a given open set about the basepoints, which
fixes the basepoints. -/
theorem exists_family_isKnotSide_isKnotPlaced [ConnectedSpace M.carrier]
    {K : Knot.Link (𝓡 3) M.carrier 1} {D : PointedDiagram} {z : Fin D.k → D.Surface}
    (hk : D.k = 1) {ι : D.Surface → M.carrier}
    (hD : HeegaardFloer.IsComplexHeegaardDiagram (Manifold.Orientation.ofOther M.orientation)
      D.genus D.k H₁ H₂ (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι)
    (hK : Manifold3.IsKnotDiagram D.genus D.k H₁ H₂
      (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) (ι ∘ z) K)
    {O : Set M.carrier} (hO : IsOpen O) (hpts : range (ι ∘ D.w) ∪ range (ι ∘ z) ⊆ O) :
    ∃ Ψ : ℝ → M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M.carrier => Ψ p.1 p.2) ∧
      (∀ x, Ψ 0 x = x) ∧ (∀ t, ∀ x ∉ O, Ψ t x = x) ∧ (∀ i, Ψ 1 (ι (D.w i)) = ι (D.w i)) ∧
      IsKnotSide (K.toCircle 0) (Ψ 1 '' interior H₁) ∧
      IsKnotPlaced D (range z) (K.toCircle 0) (Ψ 1 '' interior H₁) (Ψ 1 ∘ ι) := by
  obtain ⟨N, Φ, T, K', h₁, h₂, hmove, hK', hdia, hst⟩ :=
    exists_straightDiagram_within hD hK hO hpts
  obtain ⟨hlower, hupper⟩ := exists_discs_of_straight N h₁ h₂ hdia hst
  have hback : ∀ {i : Fin (D.genus + D.k - 1)} {j : Fin D.d},
      i = Fin.cast D.genus_add_k_sub_one.symm j → Fin.cast D.genus_add_k_sub_one i = j := by
    rintro i j rfl; simp
  have hpl := isKnotPlaced_of_isKnotDiagram hk hD hdia
    (fun j => by simpa [hback rfl] using hlower (Fin.cast D.genus_add_k_sub_one.symm j))
    (fun j => by simpa [hback rfl] using hupper (Fin.cast D.genus_add_k_sub_one.symm j))
  have hside : IsKnotSide (K'.toCircle 0) (interior H₁) := by
    have hlow : N.middle.lowSide = interior H₁ := by
      rw [interior_fst_eq hD.complexStructure.isHeegaardSplitting, ← h₂, compl_compl]
    rw [← hlow]
    obtain ⟨σ₁, σ₂, η₁, η₂, a₁, a₂, ψ₁, ψ₂, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ :=
      exists_sideCharts N hk h₁ h₂ hdia hst
    exact isKnotSide_of_normalCharts N.middle (K'.isSmoothEmbedding_toCircle 0) k1 k2 k3 k4 k7 k8
      k5 k6 k9
  have hΦ : IsOrientationPreserving M.orientation M.orientation Φ.symm := fun p => by
    have h' : PreservesOrientationAt M.orientation M.orientation Φ (Φ.symm p) := hmove.preserves _
    refine h'.of_comp_left ?_ (Φ.contMDiff.mdifferentiableAt (by simp))
      (Φ.symm.contMDiff.mdifferentiableAt (by simp))
    exact (preservesOrientationAt_id p).congr (.of_forall Φ.apply_symm_apply)
  have hcomp : Φ.symm ∘ K'.toCircle 0 = K.toCircle 0 := by
    funext c
    obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = c := ⟨_, Circle.exp_arg c⟩
    simp [hK']
  obtain ⟨ψ, hψ, hψ0, hψ1, hψO⟩ := hmove.isotopic
  refine ⟨fun t => (ψ t).symm, fun q => Manifold.contMDiffAt_symm_family hψ
    BoundarylessManifold.isInteriorPoint, fun x => ?_, fun t x hx => ?_, fun i => ?_, ?_, ?_⟩
  · exact (congrArg (ψ 0).symm (hψ0 x).symm).trans ((ψ 0).symm_apply_apply x)
  · exact (congrArg (ψ t).symm (hψO t x fun h => hx h.2).symm).trans ((ψ t).symm_apply_apply x)
  · obtain ⟨hs, hw⟩ := hK.carrier_inter.ge (Or.inl (mem_range_self (f := ι ∘ D.w) i))
    obtain ⟨s, hs⟩ := K.carrier_eq_range.le hs
    have h := hmove.apply_of_mem (s := s) (hs ▸ hw)
    rw [hs] at h
    show (ψ 1).symm (ι (D.w i)) = ι (D.w i)
    rw [hψ1]
    exact (congrArg Φ.symm h.symm).trans (Φ.symm_apply_apply _)
  · simp only [hψ1]; exact hcomp ▸ hside.map Φ.symm hΦ
  · simp only [hψ1]; exact hcomp ▸ hpl.map Φ.symm hΦ

/-- A diagram of a knot on its surface in a connected manifold is placed at a side of the knot
by a diffeomorphism which is smoothly isotopic to the identity. -/
theorem exists_isotopic_isKnotSide_isKnotPlaced [ConnectedSpace M.carrier]
    {K : Knot.Link (𝓡 3) M.carrier 1} {D : PointedDiagram} {z : Fin D.k → D.Surface}
    (hk : D.k = 1) {ι : D.Surface → M.carrier}
    (hD : HeegaardFloer.IsComplexHeegaardDiagram (Manifold.Orientation.ofOther M.orientation)
      D.genus D.k H₁ H₂ (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι)
    (hK : Manifold3.IsKnotDiagram D.genus D.k H₁ H₂
      (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) (ι ∘ z) K) :
    ∃ Φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier, Manifold.IsSmoothlyIsotopicRefl Φ ∧
      IsKnotSide (K.toCircle 0) (Φ '' interior H₁) ∧
      IsKnotPlaced D (range z) (K.toCircle 0) (Φ '' interior H₁) (Φ ∘ ι) := by
  obtain ⟨Ψ, hΨ, h0, -, -, h⟩ :=
    exists_family_isKnotSide_isKnotPlaced hk hD hK isOpen_univ (subset_univ _)
  exact ⟨Ψ 1, .of_family hΨ h0 fun _ => rfl, h⟩

/-- A diagram of a knot in a connected manifold is placed at a side of the knot. -/
theorem exists_isKnotSide_isKnotPlaced [ConnectedSpace M.carrier]
    (K : Knot.Link (𝓡 3) M.carrier 1) (D : PointedDiagram)
    (z : Fin D.k → D.Surface) (hk : D.k = 1)
    (h : D.IsKnotDiagramOf (Manifold.Orientation.ofOther M.orientation) z K) :
    ∃ (U : Set M.carrier) (e : D.Surface → M.carrier),
      IsKnotSide (K.toCircle 0) U ∧ IsKnotPlaced D (range z) (K.toCircle 0) U e := by
  obtain ⟨H₁, H₂, ι, hD, hK⟩ := h
  obtain ⟨Φ, -, hside, hpl⟩ := exists_isotopic_isKnotSide_isKnotPlaced hk hD hK
  exact ⟨_, _, hside, hpl⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV

end
