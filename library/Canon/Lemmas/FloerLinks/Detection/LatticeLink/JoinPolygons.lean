/-
Lemmas only: a grid diagram presents the link near join polygons of all its components.
-/
import Canon.Lemmas.FloerLinks.Detection.LatticeLink.PolygonFamily
import Canon.Lemmas.Grid.CubicalKnot.GridPolygon

/-!
# From join polygons of all components to the link of the grid

Through one column on each component of a grid diagram run a join polygon and a bent polygon.
Those of different components are disjoint: above the plane they stay over the columns of their
component and below it under its rows.  So the bending and the straight motion to the standard
curves of `Canon.Lemmas.Grid.CubicalKnot.GridPolygon` work for all components at once, and the
diagram presents every link in the class of the join polygons.

## Main results

* `FloerLinks.Detection.LatticeLink.presentsAt_toSphere_of_nearIso_joinSeq`: the diagram
  presents the link of the join polygons, component by component.
-/

open Set

open scoped Manifold ContDiff RealInnerProductSpace

namespace FloerLinks.Detection.LatticeLink

open Grid.Diagram

variable {n l : ℕ} (G : Grid.Diagram n) {start : Fin l → Fin n} {m : Fin l → ℕ}

/-- A column reached from a start lies on the component of the start. -/
theorem sameCycle_zpow (i : Fin n) (q : ℤ) : G.next.SameCycle i ((G.next ^ q) i) := ⟨q, rfl⟩

/-- A point of the bent polygon is over a column of its component or under a row of it. -/
theorem bendSeq_point_over_or_under (i : Fin n) (a b : Fin n → ℝ) (s : ℝ) (r : ℤ) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    let p := AffineMap.lineMap (bendSeq G i a b s r) (bendSeq G i a b s (r + 1)) t
    (0 ≤ p 2 ∧ ∃ c, G.next.SameCycle i c ∧ p 0 = (1 + (1 - s) * p 2) * a c) ∨
      (p 2 < 0 ∧ ∃ c, G.next.SameCycle i c ∧ p 1 = (1 + (1 - s) * -p 2) * b (G.O c)) := by
  dsimp only
  obtain ⟨q, d, hd0, hd4, rfl⟩ : ∃ q d : ℤ, 0 ≤ d ∧ d < 4 ∧ r = 4 * q + d :=
    ⟨r / 4, r % 4, by omega, by omega, by omega⟩
  obtain ⟨e₀, e₁, e₂, e₃, e₄⟩ := bendSeq_eq G i a b s q
  obtain ⟨ht0, ht1⟩ := ht
  interval_cases d
  · refine Or.inl ⟨?_, _, sameCycle_zpow G i q, ?_⟩ <;>
      simp [e₀, e₁, AffineMap.lineMap_apply_module] <;> linarith
  · rcases ht0.eq_or_lt with rfl | ht0'
    · exact Or.inl ⟨by simp [e₁], _, sameCycle_zpow G i q, by simp [e₁]⟩
    · refine Or.inr ⟨?_, _, sameCycle_zpow G i q, ?_⟩ <;>
        simp [show 4 * q + 1 + 1 = 4 * q + 2 by ring, e₁, e₂,
          AffineMap.lineMap_apply_module] <;> linarith
  · refine Or.inr ⟨?_, _, sameCycle_zpow G i q, ?_⟩ <;>
      simp [show 4 * q + 2 + 1 = 4 * q + 3 by ring, e₂, e₃,
        AffineMap.lineMap_apply_module] <;> linarith
  · refine Or.inl ⟨?_, _, sameCycle_zpow G i (q + 1), ?_⟩ <;>
      simp [show 4 * q + 3 + 1 = 4 * q + 4 by ring, e₃, e₄,
        AffineMap.lineMap_apply_module] <;> linarith

/-- **The bent polygons of different components are disjoint simple polygons.** -/
theorem injOn_polygonPoint_bendSeq (hstart : Function.Injective (G.comp ∘ start))
    {a b : Fin n → ℝ} (ha : Function.Injective a) (hb : Function.Injective b) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1)
    (hm : ∀ k, (m k : ℤ) + 1 = 4 * Function.minimalPeriod G.next (start k)) :
    InjOn (Diagram.polygonPoint fun k (r : Fin (m k + 1)) =>
      bendSeq G (start k) a b s ((r : ℕ) : ℤ)) (univ ×ˢ Ico (0 : ℝ) 1) := by
  rintro ⟨⟨k, r⟩, t⟩ ⟨-, ht⟩ ⟨⟨k', r'⟩, t'⟩ ⟨-, ht'⟩ h
  have key : ∀ c c', G.next.SameCycle (start k) c → G.next.SameCycle (start k') c' → c = c' →
      k = k' := fun c c' hc hc' e =>
    hstart (G.comp_eq_comp_iff.2 ((e ▸ hc).trans hc'.symm))
  have hper : ∀ j, Function.Periodic (bendSeq G (start j) a b s) ((m j : ℤ) + 1) := fun j =>
    hm j ▸ periodic_bendSeq G (start j) a b s
  have h' : AffineMap.lineMap (bendSeq G (start k) a b s ((r : ℕ) : ℤ))
        (bendSeq G (start k) a b s (((r : ℕ) : ℤ) + 1)) t =
      AffineMap.lineMap (bendSeq G (start k') a b s ((r' : ℕ) : ℤ))
        (bendSeq G (start k') a b s (((r' : ℕ) : ℤ) + 1)) t' := by
    have e := h
    simp only [Diagram.polygonPoint, Knot.polygonPath, Knot.periodic_apply_add_one (hper _)] at e
    exact e
  have hk : k = k' := by
    have hpos : ∀ z : ℝ, 0 ≤ z → (1 + (1 - s) * z) ≠ 0 := fun z hz => by
      have := mul_nonneg (sub_nonneg.2 hs.2) hz
      linarith
    rcases bendSeq_point_over_or_under G (start k) a b s ((r : ℕ) : ℤ) ht with
        ⟨hz, c, hc, he⟩ | ⟨hz, c, hc, he⟩ <;>
      rcases bendSeq_point_over_or_under G (start k') a b s ((r' : ℕ) : ℤ) ht' with
        ⟨hz', c', hc', he'⟩ | ⟨hz', c', hc', he'⟩ <;>
      rw [← h'] at hz' he'
    · exact key c c' hc hc' (ha (mul_left_cancel₀ (hpos _ hz) (he.symm.trans he')))
    · linarith
    · linarith
    · exact key c c' hc hc' (G.O.injective (hb (mul_left_cancel₀
        (hpos _ (neg_nonneg.2 hz.le)) (he.symm.trans he'))))
  subst hk
  have hp := injOn_bendSeq G (start k) ha hb hs (hm k) (mk_mem_prod (mem_univ r) ht)
    (mk_mem_prod (mem_univ r') ht') h
  simp only [Prod.mk.injEq] at hp
  rw [hp.1, hp.2]

/-- **Join polygons have the class of the bent polygons** at the middles of the squares. -/
theorem nearIso_joinSeq_iff_bendSeq_family (hstart : Function.Injective (G.comp ∘ start))
    {a b : Fin n → ℝ} (ha : StrictMono a) (hb : StrictMono b) {m' : Fin l → ℕ}
    (hm : ∀ k, (m k : ℤ) + 1 = 2 * Function.minimalPeriod G.next (start k))
    (hm' : ∀ k, (m' k : ℤ) + 1 = 4 * Function.minimalPeriod G.next (start k))
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l} :
    Knot.NearIso (fun k => Diagram.polygonLoop
        fun r : Fin (m k + 1) => joinSeq G (start k) a b ((r : ℕ) : ℤ)) L ↔
      Knot.NearIso (fun k => Diagram.polygonLoop fun r : Fin (m' k + 1) =>
        bendSeq G (start k) squareMiddle squareMiddle 1 ((r : ℕ) : ℤ)) L := by
  have hcases : ∀ r : ℤ, ∃ q, r = 2 * q ∨ r = 2 * q + 1 := fun r => ⟨r / 2, by omega⟩
  have hj : ∀ i q, joinSeq G i a b (2 * q) = !₂[2 * a ((G.next ^ q) i), 0, 1] ∧
      joinSeq G i a b (2 * q + 1) = !₂[0, 2 * b (G.O ((G.next ^ q) i)), -1] := fun i q => by
    constructor <;> unfold joinSeq
    · rw [if_pos (by omega), show 2 * q / 2 = q by omega]
    · rw [if_neg (by omega), show (2 * q + 1) / 2 = q by omega]
  have hsub : ∀ k, Diagram.polygonLoop (fun r : Fin (m k + 1) =>
        joinSeq G (start k) a b ((r : ℕ) : ℤ)) =
      Diagram.polygonLoop fun r : Fin (m' k + 1) =>
        bendSeq G (start k) a b 0 ((r : ℕ) : ℤ) := by
    intro k
    refine (Knot.polygonLoop_subdivide (show m' k + 1 = 2 * (m k + 1) by
        have := hm k; have := hm' k; omega)
      (hm k ▸ periodic_joinSeq G (start k) a b) (hm' k ▸ periodic_bendSeq G (start k) a b 0)
      (fun r => ?_) (fun r => ?_)).symm
    · obtain ⟨q, rfl | rfl⟩ := hcases r
      · rw [(hj _ q).1, show 2 * (2 * q) = 4 * q by ring, (bendSeq_eq G (start k) a b 0 q).1]
        simp
      · rw [(hj _ q).2, show 2 * (2 * q + 1) = 4 * q + 2 by ring,
          (bendSeq_eq G (start k) a b 0 q).2.2.1]
        simp
    · obtain ⟨q, rfl | rfl⟩ := hcases r
      · rw [(hj _ q).1, (hj _ q).2, show 2 * (2 * q) + 1 = 4 * q + 1 by ring,
          (bendSeq_eq G (start k) a b 0 q).2.1]
        ext j
        fin_cases j <;> simp
      · rw [(hj _ q).2, show 2 * q + 1 + 1 = 2 * (q + 1) by ring, (hj _ (q + 1)).1,
          show 2 * (2 * q + 1) + 1 = 4 * q + 3 by ring, (bendSeq_eq G (start k) a b 0 q).2.2.2.1]
        ext j
        fin_cases j <;> simp
  rw [funext hsub]
  have hstd : StrictMono (squareMiddle (n := n)) := fun x y h => by
    have : ((x : ℕ) : ℝ) < (y : ℕ) := by exact_mod_cast h
    simpa [squareMiddle]
  have hinj : ∀ f : Fin n → ℝ, StrictMono f → ∀ s ∈ Icc (0 : ℝ) 1,
      Function.Injective ((1 - s) • f + s • squareMiddle) := by
    intro f hf s hs
    refine StrictMono.injective fun x y h => ?_
    have h₁ := hf h
    have h₂ := hstd h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases hs.2.eq_or_lt with rfl | hs'
    · linarith
    · linarith [mul_lt_mul_of_pos_left h₁ (sub_pos.2 hs'), mul_le_mul_of_nonneg_left h₂.le hs.1]
  have h := nearIso_iff_of_continuousOn (L := L)
    (v := fun s k (r : Fin (m' k + 1)) => bendSeq G (start k) ((1 - s) • a + s • squareMiddle)
      ((1 - s) • b + s • squareMiddle) s ((r : ℕ) : ℤ))
    (fun k => continuousOn_pi.2 fun r => by
      apply Continuous.continuousOn
      simp only [bendSeq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> fun_prop)
    (fun s hs => injOn_polygonPoint_bendSeq G hstart (hinj a ha s hs) (hinj b hb s hs) hs hm')
  simpa using h

/-- The segment to the standard curve is over a column of its component or under a row of it. -/
theorem bentSegment_over_or_under (i : Fin n) {M : ℕ}
    (hM : (M : ℤ) + 1 = 4 * Function.minimalPeriod G.next i) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (t : ℝ) :
    (0 ≤ bentSegment G i M a t 2 ∧
        ∃ c, G.next.SameCycle i c ∧ bentSegment G i M a t 0 = squareMiddle c) ∨
      (bentSegment G i M a t 2 < 0 ∧
        ∃ c, G.next.SameCycle i c ∧ bentSegment G i M a t 1 = squareMiddle (G.O c)) := by
  set q := ⌊(t + 1) / 4⌋
  have h₁ := Int.floor_le ((t + 1) / 4)
  have h₂ := Int.lt_floor_add_one ((t + 1) / 4)
  obtain ⟨hx, hz, -⟩ := bentSegment_upper G i hM ha q
  obtain ⟨hy, hz', -⟩ := bentSegment_lower G i hM ha q
  obtain ⟨eX, eO⟩ := bentSegment_square G i hM a q
  rcases le_or_gt t (4 * (q : ℝ) + 1) with h | h
  · refine Or.inl ⟨?_, _, sameCycle_zpow G i q, hx t ⟨by linarith, h⟩⟩
    rcases (show 4 * (q : ℝ) - 1 ≤ t by linarith).eq_or_lt with e | e
    · rw [← e, eX]
      simp
    · rcases h.eq_or_lt with e' | e'
      · rw [e', eO]
        simp
      · exact (hz t ⟨e, e'⟩).le
  · exact Or.inr ⟨hz' t ⟨h, by linarith⟩, _, sameCycle_zpow G i q,
      hy t ⟨h.le, by linarith⟩⟩

/-- **The standard link is in the class of the bent polygons.** -/
theorem nearIso_bendSeq_gridLink (hstart : Function.Injective (G.comp ∘ start))
    (hm : ∀ k, (m k : ℤ) + 1 = 4 * Function.minimalPeriod G.next (start k))
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
    (hK : ∀ k θ, K k θ = G.gridCurve (start k)
      (θ + Real.pi / Function.minimalPeriod G.next (start k) / 2)) :
    Knot.NearIso (fun k => Diagram.polygonLoop fun r : Fin (m k + 1) =>
      bendSeq G (start k) squareMiddle squareMiddle 1 ((r : ℕ) : ℤ)) K := by
  have hp : ∀ k, (0 : ℝ) < Function.minimalPeriod G.next (start k) := fun k =>
    Nat.cast_pos.2 (minimalPeriod_pos G.next (start k))
  have hm' : ∀ k, (m k : ℝ) + 1 = 4 * (Function.minimalPeriod G.next (start k) : ℝ) := fun k => by
    exact_mod_cast hm k
  have e : ∀ k a θ, (1 - a) • Diagram.polygonLoop (fun r : Fin (m k + 1) =>
        bendSeq G (start k) squareMiddle squareMiddle 1 ((r : ℕ) : ℤ)) θ + a • K k θ =
      bentSegment G (start k) (m k) a (θ * ((m k : ℝ) + 1) / (2 * Real.pi)) := fun k a θ => by
    rw [bentSegment, hK]
    congr 3
    rw [bentParameter, hm']
    have := hp k
    field_simp
    ring
  refine nearIso_of_segment_link (fun a ha k k' s t h => ?_) (fun k x => ?_)
  · rw [e, e] at h
    obtain rfl : k = k' := by
      have key : ∀ c c', G.next.SameCycle (start k) c → G.next.SameCycle (start k') c' →
          c = c' → k = k' := fun c c' hc hc' e =>
        hstart (G.comp_eq_comp_iff.2 ((e ▸ hc).trans hc'.symm))
      rcases bentSegment_over_or_under G (start k) (hm k) ha
          (s * ((m k : ℝ) + 1) / (2 * Real.pi)) with ⟨hz, c, hc, he⟩ | ⟨hz, c, hc, he⟩ <;>
        rcases bentSegment_over_or_under G (start k') (hm k') ha
          (t * ((m k' : ℝ) + 1) / (2 * Real.pi)) with ⟨hz', c', hc', he'⟩ | ⟨hz', c', hc', he'⟩ <;>
        rw [← h] at hz' he'
      · exact key c c' hc hc' (squareMiddle_injective (he.symm.trans he'))
      · linarith
      · linarith
      · exact key c c' hc hc' (G.O.injective (squareMiddle_injective (he.symm.trans he')))
    obtain ⟨z, hz⟩ := bentSegment_eq G (start k) (hm k) ha h
    refine ⟨rfl, z, ?_⟩
    rw [← hm', div_sub_div_same, div_eq_iff Real.two_pi_pos.ne'] at hz
    exact mul_right_cancel₀ (show (m k : ℝ) + 1 ≠ 0 by positivity) (by linarith)
  · obtain ⟨w, μ, hμ, r, hr, h₁, h₂⟩ := exists_direction_bendSeq G (start k) (hm k) x
    refine ⟨w, μ, hμ, r, hr, h₁, ?_⟩
    rw [funext (hK k), deriv_comp_add_const]
    exact h₂

/-- **A grid diagram presents the link of join polygons of its components** with increasing
positions of its columns and of its rows. -/
theorem presentsAt_toSphere_of_nearIso_joinSeq (hstart : Function.Bijective (G.comp ∘ start))
    {a b : Fin n → ℝ} (ha : StrictMono a) (hb : StrictMono b)
    (hm : ∀ k, (m k : ℤ) + 1 = 2 * Function.minimalPeriod G.next (start k))
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
    (hL : Knot.NearIso (fun k => Diagram.polygonLoop fun r : Fin (m k + 1) =>
      joinSeq G (start k) a b ((r : ℕ) : ℤ)) L) :
    G.PresentsAt start L.toSphere := by
  have hm₂ : ∀ k, ((2 * m k + 1 : ℕ) : ℤ) + 1 =
      4 * Function.minimalPeriod G.next (start k) := fun k => by
    have := hm k
    push_cast
    linarith
  have hL' := (nearIso_joinSeq_iff_bendSeq_family G hstart.1 ha hb hm hm₂).1 hL
  set K := (G.gridLink start hstart.1).reparam
    (fun k θ => θ + Real.pi / (Function.minimalPeriod G.next (start k) : ℝ) / 2)
    (fun k => contDiff_id.add contDiff_const)
    (fun k θ => by rw [deriv_add_const, deriv_id'']; exact one_pos) (fun k θ => by ring)
  have hKL : K.IsotopicB L := isotopic_of_nearIso
    (injOn_polygonPoint_bendSeq G hstart.1 squareMiddle_injective squareMiddle_injective
      ⟨zero_le_one, le_rfl⟩ hm₂)
    (nearIso_bendSeq_gridLink G hstart.1 hm₂ fun k θ => rfl) hL'
  exact (presentsAt_toSphere hstart (isGridCurve_gridLink G _ hstart.1)).of_isotopic
    ((Knot.Link.isotopic_reparam _ _ _ _ _).trans hKL).toSphere

end FloerLinks.Detection.LatticeLink
