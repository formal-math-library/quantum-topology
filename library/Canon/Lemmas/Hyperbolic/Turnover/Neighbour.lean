/-
Rigid neighbouring tetrahedra do not fold.
-/
import Canon.Lemmas.Hyperbolic.Turnover.Centraliser
import Canon.Lemmas.Hyperbolic.Turnover.Displacement
import Canon.Lemmas.Hyperbolic.Turnover.FoldedNormal

/-!
# Neighbouring blocks

Let isometries `Φ`, `Φ'` carry the six isometries of two blocks to the rotations about the edges
of truncated tetrahedra `T`, `T'`, let the blocks share the three isometries at one corner and let
`G` match the triangles there.  Then `Φ' = G Φ`, unless the tetrahedra fold; and then the axes of
two corresponding far edges have a small product, so some point is moved little by both.  Also,
the six rotations of a tetrahedron have a trivial centraliser.

## Main results

* `UpperHalfSpace.TruncatedTetrahedron.exists_radius_neighbour`: no fold.
* `UpperHalfSpace.TruncatedTetrahedron.eq_one_of_commute_rotations`: uniqueness.
-/

open Matrix Real Finset Hyperbolic
open scoped MatrixGroups

noncomputable section

namespace UpperHalfSpace.TruncatedTetrahedron

open Hyperbolic.UpperHalfSpace Hyperbolic.Turnover

/-- The rotation about the edge which joins the corners `a ≠ b`: the product of the reflections in
the two faces through this edge, `faceThird a b` and `faceFourth a b`. -/
abbrev edgeRotation (T : TruncatedTetrahedron) (a b : Fin 4) : SL(2, ℂ) :=
  normalRotation T.unitNormal T.minkowskiPairing_unitNormal_self a b

/-- Any two faces meet in an edge. -/
theorem exists_edge_of_faces {p q : Fin 4} (h : p ≠ q) :
    ∃ a b, a ≠ b ∧ faceThird a b = p ∧ faceFourth a b = q := by
  revert h
  revert p q
  decide

/-- The two faces through an edge are different. -/
theorem faceThird_ne_faceFourth {a b : Fin 4} (h : a ≠ b) : faceThird a b ≠ faceFourth a b := by
  revert h
  revert a b
  decide

/-- The trace of an edge rotation and its traceless part. -/
theorem edgeRotation_trace {n : Fin 4 → Fin 4 → ℝ}
    (hn : ∀ i, minkowskiPairing (n i) (n i) = -1) (a b : Fin 4) :
    (normalRotation n hn a b : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 * (normalCos n a b : ℂ) ∧
      (normalRotation n hn a b : Matrix (Fin 2) (Fin 2) ℂ) - (normalCos n a b : ℂ) • 1 =
        normalAxis n a b := by
  rw [coe_normalRotation]
  refine ⟨?_, add_sub_cancel_left _ _⟩
  rw [trace_add, trace_smul, trace_one, trace_normalAxis]
  simp [mul_comm]

variable {T T' : TruncatedTetrahedron}

/-- Isometries commuting with the three rotations at a corner are `1` or the reflection in its
truncation plane. -/
theorem eq_one_or_eq_reflection (hcos : ∀ k l, k ≠ l →
      9 / 10 < minkowskiPairing (T.unitNormal k) (T.unitNormal l))
    {i : Fin 4} {Λ ρ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hρ : ρ ≠ 1) (hρc : ∀ X j, j ≠ i → T.faceCoord (ρ X) j = T.faceCoord X j)
    (hΛ : ∀ a b, a ≠ b → faceThird a b ≠ i → faceFourth a b ≠ i →
      Λ * moebius (T.edgeRotation a b) = moebius (T.edgeRotation a b) * Λ) :
    Λ = 1 ∨ Λ = ρ := by
  refine or_iff_not_imp_left.2 fun h1 => ?_
  obtain ⟨j, k, l, hj, hk, hl, hjk, hjl, hkl⟩ : ∃ j k l : Fin 4,
      j ≠ i ∧ k ≠ i ∧ l ≠ i ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
    clear hρc hΛ
    revert i
    decide
  obtain ⟨a, b, hab, ha, hb⟩ := exists_edge_of_faces hjl
  obtain ⟨a', b', hab', ha', hb'⟩ := exists_edge_of_faces hkl
  have hcomm : ∀ a b, a ≠ b → faceThird a b ≠ i → faceFourth a b ≠ i →
      ρ * moebius (T.edgeRotation a b) = moebius (T.edgeRotation a b) * ρ := fun a b _ h3 h4 =>
    mul_inv_eq_iff_eq_mul.1 (conj_normalRotation T.minkowskiPairing_unitNormal_self
      T.minkowskiPairing_unitNormal_self (fun X => hρc X _ h3) (fun X => hρc X _ h4) rfl)
  obtain ⟨t1, e1⟩ := edgeRotation_trace T.minkowskiPairing_unitNormal_self a b
  obtain ⟨t2, e2⟩ := edgeRotation_trace T.minkowskiPairing_unitNormal_self a' b'
  have c1 : 9 / 10 < normalCos T.unitNormal a b := by rw [normalCos, ha, hb]; exact hcos _ _ hjl
  have c2 : 9 / 10 < normalCos T.unitNormal a' b' := by
    rw [normalCos, ha', hb']; exact hcos _ _ hkl
  refine eq_of_commute (MA := T.edgeRotation a b) (MB := T.edgeRotation a' b')
    (a := (normalCos T.unitNormal a b : ℂ)) (b := (normalCos T.unitNormal a' b' : ℂ))
    (by exact_mod_cast (by linarith : (0 : ℝ) < normalCos T.unitNormal a b).ne')
    (by exact_mod_cast (by linarith : (0 : ℝ) < normalCos T.unitNormal a' b').ne') t1 t2 ?_
    ⟨hΛ a b hab (ha ▸ hj) (hb ▸ hl), hΛ a' b' hab' (ha' ▸ hk) (hb' ▸ hl)⟩
    ⟨hcomm a b hab (ha ▸ hj) (hb ▸ hl), hcomm a' b' hab' (ha' ▸ hk) (hb' ▸ hl)⟩ h1 hρ
  have hB := isBlockSystem_normalAxis T.minkowskiPairing_unitNormal_self
  rw [edgeRotation, edgeRotation, e1, e2,
    dot_normalAxis_of_common T.minkowskiPairing_unitNormal_self (by rw [hb, hb']),
    hB.dot_self hab, hB.dot_self hab', ha, ha']
  intro e
  have e' : (-(minkowskiPairing (T.unitNormal j) (T.unitNormal k) +
      normalCos T.unitNormal a b * normalCos T.unitNormal a' b')) ^ 2 =
      (1 - normalCos T.unitNormal a b ^ 2) * (1 - normalCos T.unitNormal a' b' ^ 2) := by
    exact_mod_cast e
  have := hcos j k hjk
  have hle : ∀ {p q}, p ≠ q → minkowskiPairing (T.unitNormal p) (T.unitNormal q) ≤ 1 :=
    fun {p q} h => by
      have := (abs_le.1 (T.abs_normalGram_le_one h)).1
      simp only [normalGram, of_apply] at this
      linarith
  have : normalCos T.unitNormal a b ≤ 1 := by rw [normalCos, ha, hb]; exact hle hjl
  have : normalCos T.unitNormal a' b' ≤ 1 := by rw [normalCos, ha', hb']; exact hle hkl
  have : 81 / 100 ≤ normalCos T.unitNormal a b * normalCos T.unitNormal a' b' := by nlinarith
  nlinarith

/-- **Uniqueness**: only the identity commutes with all six rotations. -/
theorem eq_one_of_commute_rotations (hV : IsNearRegular T.vertexGram)
    (hcos : ∀ k l, k ≠ l → 9 / 10 < minkowskiPairing (T.unitNormal k) (T.unitNormal l))
    {Λ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hΛ : ∀ a b, a ≠ b → Λ * moebius (T.edgeRotation a b) = moebius (T.edgeRotation a b) * Λ) :
    Λ = 1 := by
  obtain ⟨ρ, hρ, hρc⟩ := T.exists_truncation_reflection hV 0
  obtain ⟨σ, hσ, hσc⟩ := T.exists_truncation_reflection hV 1
  rcases eq_one_or_eq_reflection hcos hρ (fun X => (hρc X).1) fun a b h _ _ => hΛ a b h with h | h
  · exact h
  rcases eq_one_or_eq_reflection hcos hσ (fun X => (hσc X).1) fun a b h _ _ => hΛ a b h with h' | h'
  · exact h'
  exfalso
  obtain ⟨o, s, hs, -, -, ho, -⟩ := T.exists_centre hV
  have hkeep : T.faceCoord (ρ o) = T.faceCoord o := funext fun j => by
    rcases eq_or_ne j 0 with rfl | hj
    · rw [← h, h', (hσc o).1 0 (by decide)]
    · exact (hρc o).1 j hj
  have h2 := (hρc o).2
  rw [hkeep, mulVec, dotProduct] at h2
  simp only [ho, ← sum_mul] at h2
  nlinarith [mul_pos (show (0 : ℝ) < ∑ j, T.vertexGram 0 j by
    linarith [(T.row_sum_bounds hV 0).1]) hs]

/-- **No fold**: neighbouring rigid blocks differ by the matching of their triangles. -/
theorem exists_radius_neighbour {τ : ℝ} (hτ : 0 < τ) :
    ∃ η > 0, ∀ T T' : TruncatedTetrahedron, IsNearRegular T.vertexGram →
      (∀ k l, k ≠ l → 1 - η < minkowskiPairing (T.unitNormal k) (T.unitNormal l) ∧
        1 - η < minkowskiPairing (T'.unitNormal k) (T'.unitNormal l)) →
      ∀ (γ : Equiv.Perm (Fin 4)) (i : Fin 4)
        (G : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace),
      (∀ j k, j ≠ i → k ≠ i → minkowskiPairing (T'.unitNormal (γ j)) (T'.unitNormal (γ k)) =
        minkowskiPairing (T.unitNormal j) (T.unitNormal k)) →
      (∀ X j, j ≠ i → T'.faceCoord (G X) (γ j) = T.faceCoord X j) →
      (∀ X, (T'.vertexGram *ᵥ T'.faceCoord (G X)) (γ i) / √(-T'.vertexGram (γ i) (γ i)) =
        -((T.vertexGram *ᵥ T.faceCoord X) i / √(-T.vertexGram i i))) →
      ∀ (M M' : Fin 4 → Fin 4 → SL(2, ℂ))
        (Φ Φ' : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace),
      (∀ a b, a ≠ b → Φ * moebius (M a b) * Φ⁻¹ = moebius (T.edgeRotation a b)) →
      (∀ a b, a ≠ b → Φ' * moebius (M' a b) * Φ'⁻¹ = moebius (T'.edgeRotation a b)) →
      (∀ a b a' b', a ≠ b → a' ≠ b' → faceThird a b ≠ i → faceFourth a b ≠ i →
        faceThird a' b' = γ (faceThird a b) → faceFourth a' b' = γ (faceFourth a b) →
          moebius (M' a' b') = moebius (M a b)) →
      (∃ a b a' b', a ≠ b ∧ a' ≠ b' ∧ faceThird a b = i ∧ faceThird a' b' = γ i ∧
        faceFourth a' b' = γ (faceFourth a b) ∧ ¬ ∃ p : Hyperbolic.UpperHalfSpace,
          Real.sinh (dist p (M a b • p) / 2) < τ ∧ Real.sinh (dist p (M' a' b' • p) / 2) < τ) →
      Φ' = G * Φ := by
  refine ⟨min (1 / 20) (τ ^ 2 / 6), by positivity, ?_⟩
  intro T T' hV hcos γ i G hang hGc hGt M M' Φ Φ' hΦ hΦ' hshared hfar
  set η := min (1 / 20 : ℝ) (τ ^ 2 / 6) with hη
  have hη1 : η ≤ 1 / 20 := min_le_left _ _
  have hη2 : η ≤ τ ^ 2 / 6 := min_le_right _ _
  have hη0 : 0 < η := by positivity
  have hle : ∀ (S : TruncatedTetrahedron) {p q}, p ≠ q →
      minkowskiPairing (S.unitNormal p) (S.unitNormal q) ≤ 1 := fun S {p q} h => by
    have := (abs_le.1 (S.abs_normalGram_le_one h)).1
    simp only [normalGram, of_apply] at this
    linarith
  set Λ := G⁻¹ * Φ' * Φ⁻¹ with hΛ
  have hcommΛ : ∀ a b, a ≠ b → faceThird a b ≠ i → faceFourth a b ≠ i →
      Λ * moebius (T.edgeRotation a b) = moebius (T.edgeRotation a b) * Λ := fun a b hab h3 h4 => by
    have hne := faceThird_ne_faceFourth hab
    obtain ⟨a', b', hab', ha', hb'⟩ := exists_edge_of_faces (γ.injective.ne hne)
    have hR : G * moebius (T.edgeRotation a b) * G⁻¹ = moebius (T'.edgeRotation a' b') :=
      conj_normalRotation _ _ (fun X => by rw [ha']; exact hGc X _ h3)
        (fun X => by rw [hb']; exact hGc X _ h4)
        (by rw [normalCos, normalCos, ha', hb', hang _ _ h3 h4])
    rw [← hΦ' a' b' hab', hshared a b a' b' hab hab' h3 h4 ha' hb'] at hR
    rw [← hΦ a b hab] at hR ⊢
    calc Λ * (Φ * moebius (M a b) * Φ⁻¹)
        = G⁻¹ * (Φ' * moebius (M a b) * Φ'⁻¹) * (Φ' * Φ⁻¹) := by rw [hΛ]; group
      _ = (Φ * moebius (M a b) * Φ⁻¹) * Λ := by rw [← hR, hΛ]; group
  obtain ⟨ρ, hρ, hρc⟩ := T.exists_truncation_reflection hV i
  rcases eq_one_or_eq_reflection (fun k l h => by linarith [(hcos k l h).1]) hρ
    (fun X => (hρc X).1) hcommΛ with h | h
  · rw [hΛ, mul_inv_eq_one, inv_mul_eq_iff_eq_mul] at h
    exact h
  exfalso
  obtain ⟨y, hyy, hside, hyn, hyX⟩ := T.exists_folded_normal i γ hang
    (H := fun X => G (ρ X)) (fun X j hj => (hGc (ρ X) j hj).trans ((hρc X).1 j hj)) (fun X => by
      show (T'.vertexGram *ᵥ T'.faceCoord (G (ρ X))) (γ i) / _ = _
      rw [hGt (ρ X), (hρc X).2, neg_div, neg_neg])
  obtain ⟨a, b, a', b', hab, hab', ha, ha', hb', hno⟩ := hfar
  have hne : faceFourth a b ≠ i := ha ▸ (faceThird_ne_faceFourth hab).symm
  set n₂ := Function.update T.unitNormal i y with hn₂
  have hn₂i : n₂ i = y := Function.update_self ..
  have hn₂j : ∀ j, j ≠ i → n₂ j = T.unitNormal j := fun j hj => Function.update_of_ne hj ..
  have hnn : ∀ j, minkowskiPairing (n₂ j) (n₂ j) = -1 := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · rw [hn₂i, hyy]
    · rw [hn₂j j hj, T.minkowskiPairing_unitNormal_self]
  have hc2 : normalCos n₂ a b =
      minkowskiPairing (T'.unitNormal (γ i)) (T'.unitNormal (γ (faceFourth a b))) := by
    rw [normalCos, ha, hn₂i, hn₂j _ hne, hyn _ hne]
  have hconj : (G * ρ) * moebius (normalRotation n₂ hnn a b) * (G * ρ)⁻¹ =
      moebius (T'.edgeRotation a' b') :=
    conj_normalRotation _ _
      (fun X => by rw [ha', ha, hn₂i]; exact hyX X)
      (fun X => by rw [hb', hn₂j _ hne]; exact (hGc (ρ X) _ hne).trans ((hρc X).1 _ hne))
      (by rw [hc2, normalCos, ha', hb'])
  obtain ⟨t1, e1⟩ := edgeRotation_trace T.minkowskiPairing_unitNormal_self a b
  obtain ⟨t2, e2⟩ := edgeRotation_trace hnn a b
  have hB := isBlockSystem_normalAxis T.minkowskiPairing_unitNormal_self
  have hB2 := isBlockSystem_normalAxis hnn
  have hc1 : normalCos T.unitNormal a b =
      minkowskiPairing (T.unitNormal i) (T.unitNormal (faceFourth a b)) := by rw [normalCos, ha]
  have b1 := (hcos i (faceFourth a b) (Ne.symm hne)).1
  have b2 := (hcos (γ i) (γ (faceFourth a b)) (γ.injective.ne (Ne.symm hne))).2
  have l1 := hle T (Ne.symm hne)
  have l2 := hle T' (γ.injective.ne (Ne.symm hne))
  rw [← hc1] at b1 l1
  rw [← hc2] at b2 l2
  have hy1 := T.abs_pairing_add_one_le hV i hyy hside (ε := η) (by linarith) fun j hj => by
    rw [hyn j hj, abs_le]
    have := (hcos i j (Ne.symm hj)).1
    have := (hcos (γ i) (γ j) (γ.injective.ne (Ne.symm hj))).2
    have := hle T (Ne.symm hj)
    have := hle T' (γ.injective.ne (Ne.symm hj))
    constructor <;> linarith
  have hdot : ‖dot (normalAxis T.unitNormal a b) (normalAxis n₂ a b)‖ ≤ 3 * η := by
    rw [dot_normalAxis_of_common T.minkowskiPairing_unitNormal_self (hn₂j _ hne), norm_neg,
      Complex.norm_real, Real.norm_eq_abs, ha, hn₂i, minkowskiPairing_comm _ y, abs_le]
    have := abs_le.1 hy1
    have h10 : 10 * η ^ 2 ≤ η / 2 := by nlinarith
    constructor <;> nlinarith
  obtain ⟨p, p1, p2⟩ := exists_point_sinh_le (trace_normalAxis T.unitNormal a b)
    (trace_normalAxis n₂ a b) (hB.1 a b hab).2.2.2 (hB2.1 a b hab).2.2.2 (by nlinarith)
    (by nlinarith) (coe_normalRotation T.minkowskiPairing_unitNormal_self a b)
    (coe_normalRotation hnn a b) (ε := τ ^ 2 / 4) (by positivity)
  obtain ⟨q, rfl⟩ := Φ.surjective p
  have hΦ'eq : Φ' = G * ρ * Φ := by rw [← h, hΛ]; group
  have hq1 : dist q (M a b • q) = dist (Φ q) (T.edgeRotation a b • Φ q) := by
    rw [← moebius_apply (T.edgeRotation a b), ← hΦ a b hab]
    simp [moebius_apply, Φ.dist_eq]
  have hq2 : dist q (M' a' b' • q) = dist (Φ q) (normalRotation n₂ hnn a b • Φ q) := by
    have h2 : moebius (M' a' b') = Φ⁻¹ * moebius (normalRotation n₂ hnn a b) * Φ := by
      have h3 := hΦ' a' b' hab'
      rw [← hconj, hΦ'eq] at h3
      calc moebius (M' a' b') = (G * ρ * Φ)⁻¹ * (G * ρ * Φ * moebius (M' a' b') * (G * ρ * Φ)⁻¹) *
            (G * ρ * Φ) := by group
        _ = _ := by rw [h3]; group
    rw [← moebius_apply (M' a' b'), h2]
    simp only [IsometryEquiv.mul_apply, moebius_apply]
    conv_lhs => rw [← Φ.dist_eq, IsometryEquiv.apply_inv_self]
  refine hno ⟨q, lt_of_pow_lt_pow_left₀ 2 hτ.le ?_, lt_of_pow_lt_pow_left₀ 2 hτ.le ?_⟩
  · rw [hq1]; nlinarith
  · rw [hq2]; nlinarith

end UpperHalfSpace.TruncatedTetrahedron
