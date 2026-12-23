/-
The discs with two positive ends at a point near a straight piece of a knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.HalfTurnRegular
import Canon.Lemmas.FurtherProofs.KnotContact.Point.HalfTurnUnique
import Canon.Lemmas.FurtherProofs.KnotContact.Point.HalfTurnWord
import Canon.Lemmas.FurtherProofs.KnotContact.Point.NearKnot
import Canon.Lemmas.FurtherProofs.KnotContact.Point.NearPoint
import Canon.Lemmas.FurtherProofs.KnotContact.Point.StraightKnot

/-!
# The half turns at a point near a knot

Every knot is isotopic to one for which all discs with two positive ends, at the shortest chords
from a near point and back, are known for the standard structure: the two half turns over the chord.

## Main results

* `KnotContact.exists_halfTurns`
-/

open Set Topology
open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

open StructureModels (standard)

/-- There is a direction normal to two others. -/
private theorem exists_normal (e τ : Space) : ∃ ν : Space, ‖ν‖ = 1 ∧ ⟪ν, e⟫ = 0 ∧ ⟪ν, τ⟫ = 0 := by
  obtain ⟨ν, hν, hν0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (innerₛₗ ℝ e).prod (innerₛₗ ℝ τ)) (by simp))
  obtain ⟨h1, h2⟩ : ⟪e, ν⟫ = 0 ∧ ⟪τ, ν⟫ = 0 := Prod.ext_iff.1 hν
  refine ⟨‖ν‖⁻¹ • ν, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hν0)]
  · rw [real_inner_smul_left, real_inner_comm, h1, mul_zero]
  · rw [real_inner_smul_left, real_inner_comm, h2, mul_zero]

/-- The dimension of a disc with two positive ends. -/
theorem LinkDisc.HasTwoTops.dimension_eq {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    {a b : LinkChord K p} {D : LinkDisc K p J} (hD : D.HasTwoTops a b) :
    D.dimension = a.degree + b.degree := by
  have h (i : Fin D.arity) : (if D.isPositive i then ((D.chord i).degree : ℤ) else
      -((D.chord i).degree : ℤ)) = b.degree := by
    rw [(hD.2.2 i).1, (hD.2.2 i).2, if_pos rfl]
  simp [LinkDisc.dimension, h, hD.1, hD.2.1]

/-- **The discs for a point near a straight piece** with two positive ends, at the shortest chords
`a` to the knot and `b` back: they are two half turns, which are regular, and their classes differ
by a meridian. -/
theorem exists_halfTurns (K : SpaceKnot) : ∃ (K' : SpaceKnot) (p : Space) (a b : LinkChord K' p)
    (D : Fin 2 → LinkDisc K' p standard), K'.IsotopicB K ∧ HasMorseLinkChords K' p ∧
      HasSimpleLines (unitConormal K' ∪ unitFibre p) ∧ (a.IsToKnot ∧ a.degree = 0) ∧
      (b.IsFromKnot ∧ b.degree = 1) ∧
      (∀ d : LinkChord K' p, a.length ≤ d.length ∧ b.length ≤ d.length) ∧
      (∀ d : LinkChord K' p, d.IsPure → a.length + b.length < d.length) ∧
      (∀ i, (D i).HasTwoTops a b ∧ (D i).IsRegular) ∧
      (∀ E : LinkDisc K' p standard, E.HasTwoTops a b → ∃ i, E.IsSame (D i)) ∧
      ∀ N coord, IsSeifertNormal K' N → IsEndCoordinates K' N p coord →
        ∃ γ : Fin 2 → Multiplicative (ℤ × ℤ),
          (γ 1 = γ 0 * .ofAdd (0, 1) ∨ γ 0 = γ 1 * .ofAdd (0, 1)) ∧
            ∀ i, (D i).HasKnotWord N coord 0 (fun _ : Fin (0 + 1) => γ i) Fin.elim0 := by
  obtain ⟨K', s₀, U, hi, h, hl, hU, hs₀, hK⟩ := exists_isotopicB_isStraightIn K
  obtain ⟨V, hV, hVU⟩ := exists_nhds_mapsTo h (hU.mem_nhds hs₀)
  obtain ⟨p, a, b, s, hpV, hsV, hnd, hlp, ⟨ha, ha0, has⟩, ⟨hb, hb1, hbs⟩, hmin, hpure⟩ :=
    exists_nearPoint h hl (Filter.inter_mem hV (hU.mem_nhds hs₀)) fun s hs => by
      obtain ⟨-, -, l, -, -, h1⟩ := hK s hs.2
      exact ⟨l, h1⟩
  obtain ⟨r₁, m₁, l, h2, h3, h4⟩ := hK s hsV.2
  set τ := deriv (K' 0) s₀
  have hKU : IsStraightIn K' U a.finish.1 τ := fun t ht => by
    obtain ⟨r, m, -, h5, h6, -⟩ := hK t ht
    exact ⟨r - r₁, m, by rw [has, h5, h2]; module, h6⟩
  obtain ⟨ν, hν1, hνa, hντ⟩ := exists_normal a.start.2 τ
  have hν : ν ≠ 0 := norm_ne_zero_iff.1 (hν1.trans_ne one_ne_zero)
  have hνK : ⟪ν, deriv (K' 0) s⟫ = 0 := by rw [h3, real_inner_smul_right, hντ, mul_zero]
  have hνa' : ⟪-ν, a.start.2⟫ = 0 := by rw [inner_neg_left, hνa, neg_zero]
  have hνK' : ⟪-ν, deriv (K' 0) s⟫ = 0 := by rw [inner_neg_left, hνK, neg_zero]
  have hν' := neg_ne_zero.2 hν
  obtain ⟨D₀, h0, h0p, h0b⟩ := exists_hasTwoTops ha has hb hbs hν hνa hνK
  obtain ⟨D₁, h1, h1p, h1b⟩ := exists_hasTwoTops ha has hb hbs hν' hνa' hνK'
  refine ⟨K', p, a, b, ![D₀, D₁], hi, hnd, hlp, ⟨ha, ha0⟩, ⟨hb, hb1⟩, hmin, hpure, ?_,
    fun E hE => ?_, fun N coord hN hcoord => ?_⟩
  · have hdim {D : LinkDisc K' p standard} (hD : D.HasTwoTops a b) : D.dimension = 1 := by
      rw [hD.dimension_eq, ha0, hb1]
      rfl
    exact Fin.forall_fin_two.2
      ⟨⟨h0, LinkDisc.isRegular_of_halfTurn ha has ⟨l, h4⟩ hν hνa hνK h0 h0p h0b hnd (hdim h0)⟩,
        h1, LinkDisc.isRegular_of_halfTurn ha has ⟨l, h4⟩ hν' hνa' hνK' h1 h1p h1b hnd (hdim h1)⟩
  · obtain ⟨b', hb0, hab, hτb, h5⟩ := LinkDisc.exists_isSame_of_isStraightIn hnd.notMem ha hb
      (hbs.trans has.symm) hE (hVU p E a b s hpV.1 hnd.notMem hsV.1 ha has hb hbs hE)
        (has ▸ hsV.2) hKU
    have h6 := eq_smul_of_inner_eq_zero hν1 (norm_ne_zero_iff.1
      (a.norm_start.trans_ne one_ne_zero)) (K'.deriv_ne_zero 0 s₀) hνa hντ
        (hKU.inner_eq_zero ha (has ▸ hsV.2)).2 (x := b') (by rwa [real_inner_comm])
          (by rwa [real_inner_comm])
    generalize ⟪b', ν⟫ = t at h6
    have ht : t ≠ 0 := by
      rintro rfl
      exact hb0 (h6.trans (zero_smul ℝ ν))
    rcases ht.lt_or_gt with h7 | h7
    · exact ⟨1, h5 (-t⁻¹) D₁ (by simpa using h7) h1 h1p (by
        rw [h1b, h6, smul_smul, neg_mul, inv_mul_cancel₀ ht, neg_one_smul])⟩
    · exact ⟨0, h5 t⁻¹ D₀ (by simpa using h7) h0 h0p (by
        rw [h0b, h6, smul_smul, inv_mul_cancel₀ ht, one_smul])⟩
  · obtain ⟨γ, γ', hγ, h2, h3⟩ := exists_hasKnotWord_halfTurn hN hcoord ha h0 h1 h0p h1p
      (fun z _ => congrFun h0b z) fun z _ => congrFun h1b z
    exact ⟨![γ, γ'], hγ, Fin.forall_fin_two.2 ⟨h2, h3⟩⟩

end KnotContact

end
