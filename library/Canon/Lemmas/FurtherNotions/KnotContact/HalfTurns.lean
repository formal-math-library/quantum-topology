/-
Two discs with signs and classes, near a knot.
-/
import Canon.KnotContact.Enhanced
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MeridianProduct
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.SeifertNormal

/-!
# Two discs near a knot

A point near a straight piece of a knot has a shortest chord to it and one back.  For the standard
structure the product of the two counts two discs, which turn to the two sides of the chord.  They
are regular and have one sign each, and the one to the left has one meridian more.

## Main results

* `KnotContact.exists_leftRight`: the two discs.
* `KnotContact.exists_hasCappingOperators`: operators that give them signs.
* `KnotContact.IsSeifertNormal.not_turned`: other framings give no classes.
-/

open Set Topology
open Complex (I)
open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

open StructureModels (standard)

variable {K : SpaceKnot} {p : Space}

/-- **A Seifert normal field that is turned about the knot** `k` times is none. -/
theorem IsSeifertNormal.not_turned {N : ℝ → Space} (hN : IsSeifertNormal K N) {k : ℤ} (hk : k ≠ 0) :
    ¬ IsSeifertNormal K fun s => (torusPoint K N s (k * s)).2 := fun h => by
  obtain ⟨φ, hφ, hper, h1⟩ := hN.exists_periodic_angle h
  have h2 (s : ℝ) : ∃ n : ℤ, (k * s - φ s) / (2 * Real.pi) = n := by
    have h3 : torusPoint K N s (k * s) = torusPoint K N s (φ s) := by
      rw [← zero_add (φ s), ← h1]
      simp [torusPoint]
    obtain ⟨-, n, -, hn⟩ := exists_int_of_torusPoint_eq hN h3
    exact ⟨n, by rw [hn, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']⟩
  have h3 := eq_of_isPreconnected_of_integer isPreconnected_univ
    (f := fun s => (k * s - φ s) / (2 * Real.pi)) (by have := hφ.continuous; fun_prop)
    (fun s _ => h2 s) (mem_univ (2 * Real.pi)) (mem_univ 0)
  have h4 := hper 0
  rw [zero_add] at h4
  simp only [h4, mul_zero, zero_sub] at h3
  have h5 := (div_left_inj' Real.two_pi_pos.ne').1 h3
  exact hk (by simpa [Real.pi_ne_zero] using (sub_eq_neg_self.1 h5))

/-- A chord to the knot is normal to it. -/
theorem LinkChord.IsToKnot.inner_deriv {a : LinkChord K p} (ha : a.IsToKnot) {s : ℝ}
    (hs : a.finish.1 = K 0 s) : ⟪a.start.2, deriv (K 0) s⟫ = 0 := by
  obtain ⟨s', hs', -, h⟩ := ha.2
  obtain ⟨-, k, hk⟩ := K.injective (hs'.trans hs)
  have hper : Function.Periodic (deriv (K 0)) (2 * Real.pi) := fun s => by
    rw [← deriv_comp_add_const, funext (K.periodic 0)]
  rwa [show s' = s + k * (2 * Real.pi) by linarith, hper.int_mul k] at h

/-- **The two discs near a knot** for the standard structure: `L` turns to the left of the chord `a`
to the knot, as seen along the knot, and `R` to the right.  The class of `L` is that of `R` and a
meridian. -/
theorem exists_leftRight (K : SpaceKnot) : ∃ (K' : SpaceKnot) (p : Space) (a b : LinkChord K' p)
    (L R : LinkDisc K' p standard), K'.IsotopicB K ∧ HasMorseLinkChords K' p ∧
      (a.IsToKnot ∧ a.degree = 0) ∧ (b.IsFromKnot ∧ b.degree = 1) ∧
      (IsProductDisc a b L ∧ L.IsRegular) ∧ (IsProductDisc a b R ∧ R.IsRegular) ∧
      (∀ s, K' 0 s = a.finish.1 →
        0 < ⟪(L.toFun I).2, cross (unitTangent K' s) a.start.2⟫ ∧
        ⟪(R.toFun I).2, cross (unitTangent K' s) a.start.2⟫ < 0) ∧
      ∀ N coord, IsSeifertNormal K' N → IsEndCoordinates K' N p coord →
        ∃ γ : Multiplicative (ℤ × ℤ), L.HasArcClass N coord 0 (γ * .ofAdd (0, 1)) ∧
          R.HasArcClass N coord 0 γ := by
  obtain ⟨K', s₀, U, hi, h, hl, hU, hs₀, hK⟩ := exists_isotopicB_isStraightIn K
  obtain ⟨p, a, b, s, hpU, hsU, hnd, -, ⟨ha, ha0, has⟩, ⟨hb, hb1, hbs⟩, -⟩ :=
    exists_nearPoint h hl (hU.mem_nhds hs₀) fun s hs => by
      obtain ⟨-, -, l, -, -, h1⟩ := hK s hs
      exact ⟨l, h1⟩
  obtain ⟨-, -, l, -, -, hl⟩ := hK s hsU
  -- the unit vector to the left of the chord
  have hper : Function.Periodic (deriv (K' 0)) (2 * Real.pi) := fun s => by
    rw [← deriv_comp_add_const, funext (K'.periodic 0)]
  have hTs (t) (ht : K' 0 t = a.finish.1) : unitTangent K' t = unitTangent K' s := by
    obtain ⟨-, k, hk⟩ := K'.injective (ht.trans has)
    rw [unitTangent, show t = s + k * (2 * Real.pi) by linarith, hper.int_mul k, ← unitTangent]
  have hpair : IsUnitPair (unitTangent K' s) a.start.2 := by
    refine ⟨?_, a.norm_start, ?_⟩
    · rw [unitTangent, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (K'.deriv_ne_zero 0 s))]
    · rw [unitTangent, real_inner_smul_right, ha.inner_deriv has, mul_zero]
  obtain ⟨pp, ee, pe⟩ := hpair.inner_self
  set ν := cross (unitTangent K' s) a.start.2
  have hνν : ⟪ν, ν⟫ = 1 := by
    rw [inner_cross_cross, pp, ee, pe]
    ring
  have hν : ν ≠ 0 := fun h => by simp [h] at hνν
  have hνa : ⟪ν, a.start.2⟫ = 0 := (real_inner_comm _ _).trans (inner_self_cross _ _).2
  have hνK : ⟪ν, deriv (K' 0) s⟫ = 0 := by
    have h1 : ⟪ν, unitTangent K' s⟫ = 0 := (real_inner_comm _ _).trans (inner_self_cross _ _).1
    rwa [unitTangent, real_inner_smul_right, mul_eq_zero, or_iff_right
      (inv_ne_zero (norm_ne_zero_iff.2 (K'.deriv_ne_zero 0 s)))] at h1
  have hνa' : ⟪-ν, a.start.2⟫ = 0 := by rw [inner_neg_left, hνa, neg_zero]
  have hνK' : ⟪-ν, deriv (K' 0) s⟫ = 0 := by rw [inner_neg_left, hνK, neg_zero]
  obtain ⟨L, h0, h0p, h0b⟩ := exists_hasTwoTops ha has hb hbs hν hνa hνK
  obtain ⟨R, h1, h1p, h1b⟩ := exists_hasTwoTops ha has hb hbs (neg_ne_zero.2 hν) hνa' hνK'
  have hdim {D : LinkDisc K' p standard} (hD : D.HasTwoTops a b) : D.dimension = 1 := by
    rw [hD.dimension_eq, ha0, hb1]
    rfl
  refine ⟨K', p, a, b, L, R, hi, hnd, ⟨ha, ha0⟩, ⟨hb, hb1⟩,
    ⟨h0.isProductDisc ha hb (hdim h0), LinkDisc.isRegular_of_halfTurn ha has ⟨l, hl⟩ hν hνa hνK h0
      h0p h0b hnd (hdim h0)⟩,
    ⟨h1.isProductDisc ha hb (hdim h1), LinkDisc.isRegular_of_halfTurn ha has ⟨l, hl⟩
      (neg_ne_zero.2 hν) hνa' hνK' h1 h1p h1b hnd (hdim h1)⟩, fun t ht => ?_,
    fun N coord hN hcoord => ?_⟩
  · have hI (b : Space) : (a.halfTurn b I).2 = b := by simp [LinkChord.halfTurn]
    rw [hTs t ht, h0b, h1b, hI, hI, inner_neg_left, show ⟪ν, cross _ _⟫ = 1 from hνν]
    norm_num
  · obtain ⟨γ, ⟨_, -, h2⟩, _, -, h3⟩ := exists_hasKnotWord_halfTurn_of_pos hN hcoord ha h0 h1 h0p
      h1p (fun z _ => congrFun h0b z) (fun z _ => congrFun h1b z) has.symm (hνν ▸ one_pos)
    exact ⟨γ, h2 0, h3 0⟩

/-- There are capping operators for all discs. -/
theorem exists_hasCappingOperators {J : Phase → Phase →L[ℝ] Phase} (hJ : IsCylindrical J)
    (h : HasMorseLinkChords K p) : ∃ cap cocap : LinkChord K p → EndOperator,
      ∀ D : LinkDisc K p J, D.HasCappingOperators cap cocap := by
  choose cap cocap h using fun c : LinkChord K p => c.exists_areCoherent hJ h
  exact ⟨cap, cocap, fun D => ⟨(h _).1, fun i => ⟨(h _).1, fun _ => (h _).2⟩⟩⟩

end KnotContact

end
