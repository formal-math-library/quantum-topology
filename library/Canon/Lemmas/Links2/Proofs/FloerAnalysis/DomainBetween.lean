import Canon.Lemmas.FloerAnalysis.HS.Acyclic
import Canon.Lemmas.Links2.Domains.Endpoints

/-!
# Domains between generators

In the proof that admissible diagrams allow no cycles of domains, the corners of a domain are read
off in one chart at every crossing, and the charts may reverse the orientation.  The official
domains of two families of curves have the same corners.

## Main results

* `Published2.Links.Domains.isDomainBetween_iff`: the domains of the proof are the official ones.
-/

noncomputable section

open Set Metric Complex ComplexConjugate

open FloerAnalysis FloerAnalysis.CornerChart Manifold3

namespace Published2.Links.Domains

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {A B : Set S} {p : S}

/-- A crossing chart that reverses the orientation becomes one that keeps it by reflection in the
real axis. -/
theorem exists_reflected_chart {c : OpenPartialHomeomorph (univ : Set S) ℂ}
    (hc : IsCrossingChart univ A B p c) {L : ℂ →L[ℝ] ℂ}
    (hL : HasFDerivAt (fun z => chartAt ℂ p (c.symm z : S)) L 0) (hd : L.det < 0) :
    ∃ c', IsCrossingChart univ A B p c' ∧
      (∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => chartAt ℂ p (c'.symm z : S)) L 0 ∧ 0 < L.det) ∧
        ∀ j, quadrantPoint c' j = quadrantPoint c (3 - j) := by
  set c' := c.trans conjCLE.toHomeomorph.toOpenPartialHomeomorph with hc'
  have hsymm : ∀ z, c'.symm z = c.symm (conj z) := fun _ => rfl
  have hball : ∀ z : ℂ, conj z ∈ ball (0 : ℂ) 1 ↔ z ∈ ball (0 : ℂ) 1 := fun z => by simp
  refine ⟨c', ⟨?_, ?_, fun z hz => ?_⟩, ⟨L.comp (conjCLE : ℂ →L[ℝ] ℂ), ?_, ?_⟩, fun j => ?_⟩
  · ext z
    have : z ∈ c'.target ↔ conj z ∈ c.target := by
      rw [hc', OpenPartialHomeomorph.trans_target]
      exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
    rw [this, hc.1, hball]
  · rw [hsymm, map_zero, hc.2.1]
  · have := hc.2.2 _ ((hball z).2 hz)
    rw [hsymm, this.1, this.2]
    simp
  · exact HasFDerivAt.comp (0 : ℂ) (f := fun z => conj z)
      (g := fun z => chartAt ℂ p (c.symm z : S)) (by rw [map_zero]; exact hL)
      (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
  · show 0 < LinearMap.det ((L : ℂ →ₗ[ℝ] ℂ) ∘ₗ ((conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ))
    rw [LinearMap.det_comp]
    refine mul_pos_of_neg_of_neg hd ?_
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  · have h : ∀ j : ZMod 4, conj I ^ j.val = I * I ^ (3 - j).val := fun j => by
      fin_cases j
      · change conj I ^ 0 = I * I ^ 3
        rw [← pow_succ', I_pow_four, pow_zero]
      · change conj I ^ 1 = I * I ^ 2
        simp
      · change conj I ^ 2 = I * I ^ 1
        simp [pow_two]
      · change conj I ^ 3 = I * I ^ 0
        simp [pow_succ]
    unfold quadrantPoint
    rw [hsymm, map_mul, map_pow, h, ← mul_assoc, map_div₀, map_add, map_one, conj_I, map_ofNat]
    congr 3
    linear_combination (-1 / 2 : ℂ) * I_mul_I

open Classical SymmetricProductSpace in
/-- Let `ch p` be a chart at every crossing `p` of the two families of curves, and `ε p` the sign
`1` or `-1` by which it respects the orientation.  When the corners at a tuple of crossings are
counted with these signs, the domains between two tuples which the proofs use are the official
ones.  Their values on the curves, which are zero for an official domain, do not matter, except at
basepoints there. -/
theorem isDomainBetween_iff {d : ℕ} {a b : Fin d → Set S} {w : Set S}
    {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {ε : S → ℤ}
    (hch : ∀ p ∈ curveUnion a ∩ curveUnion b,
      IsCrossingChart univ (curveUnion a) (curveUnion b) p (ch p) ∧ (ε p = 1 ∨ ε p = -1) ∧
        ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => chartAt ℂ p ((ch p).symm z : S)) L 0 ∧
          0 < ε p * L.det)
    {x y : SymmetricProductSpace S d} (hx : ∀ p ∈ points x, p ∈ curveUnion a ∩ curveUnion b)
    (hy : ∀ p ∈ points y, p ∈ curveUnion a ∩ curveUnion b) (f : S → ℤ) :
    HS.IsDomainBetween (curveUnion a) (curveUnion b) w ch
        (fun z p => ε p * (points z).count p) x y f ↔ (∀ p ∈ w, f p = 0) ∧
      Published2.Domains.IsConnectingDomain a b w x y
        ((curveUnion a ∪ curveUnion b)ᶜ.indicator f) := by
  set A := curveUnion a
  set B := curveUnion b
  have hpos : ∀ p ∈ A ∩ B, ∃ c, IsCrossingChart univ A B p c ∧
      (∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => chartAt ℂ p (c.symm z : S)) L 0 ∧ 0 < L.det) ∧
        alternatingSum f c = ε p * alternatingSum f (ch p) := by
    intro p hp
    obtain ⟨hc, h | h, L, hL, hd⟩ := hch p hp
    · exact ⟨ch p, hc, ⟨L, hL, by simpa [h] using hd⟩, by rw [h, one_mul]⟩
    · obtain ⟨c', hc', hL', hq⟩ := exists_reflected_chart hc hL (by simpa [h] using hd)
      refine ⟨c', hc', hL', ?_⟩
      simp only [alternatingSum, hq, h, show (3 - 0 : ZMod 4) = 3 from rfl,
        show (3 - 1 : ZMod 4) = 2 from rfl, show (3 - 2 : ZMod 4) = 1 from rfl,
        show (3 - 3 : ZMod 4) = 0 from rfl]
      ring
  rw [HS.IsDomainBetween, Published2.Domains.isConnectingDomain_indicator_iff,
    ← compl_eq_univ_sdiff, and_left_comm (a := ∀ p ∈ w, f p = 0)]
  refine and_congr_right fun hf => and_congr_right fun hw => ?_
  rw [and_iff_right fun p hp _ => hw p hp]
  have hsum (p) (hp : p ∈ A ∩ B) (q : ZMod 4 → S)
      (hq : ∀ j, q j ∈ HeegaardFloer.cornerSet (ch p) j) :
      ∑ j : ZMod 4, (-1) ^ j.val * f (q j) = alternatingSum f (ch p) := by
    have e (j : ZMod 4) : f (q j) = f (quadrantPoint (ch p) j) := by
      obtain ⟨z, hz, hzq⟩ := hq j
      rw [← hzq]
      exact apply_eq_quadrantPoint hf (hch p hp).1 hz
    simp only [e]
    refine (Fin.sum_univ_four fun j : Fin 4 =>
      (-1) ^ (ZMod.val (n := 4) j) * f (quadrantPoint (ch p) j)).trans ?_
    change (-1) ^ 0 * f (quadrantPoint (ch p) 0) + (-1) ^ 1 * f (quadrantPoint (ch p) 1) +
      (-1) ^ 2 * f (quadrantPoint (ch p) 2) + (-1) ^ 3 * f (quadrantPoint (ch p) 3) = _
    rw [alternatingSum]
    ring
  have hε (p) (hp : p ∈ A ∩ B) : ε p * ε p = 1 := by
    rcases (hch p hp).2.1 with h | h <;> rw [h] <;> rfl
  constructor
  · refine fun h => ⟨fun p hp => ?_, fun p hp => ?_⟩
    · show ((points y).count p : ℤ) - (points x).count p = 0
      rw [Multiset.count_eq_zero_of_notMem (mt (hy p) hp),
        Multiset.count_eq_zero_of_notMem (mt (hx p) hp), sub_self]
    · obtain ⟨c, hc, hL, he⟩ := hpos p hp
      have hq (j) : quadrantPoint (ch p) j ∈ HeegaardFloer.cornerSet (ch p) j :=
        ⟨_, middle_mem_sector j, rfl⟩
      have h' := (hsum p hp _ hq).symm.trans (h p hp _ hq)
      rw [h', alternatingSum] at he
      refine ⟨c, hc, hL, ?_⟩
      linear_combination he + ((points x).count p - (points y).count p : ℤ) * hε p hp
  · intro h p hp q hq
    obtain ⟨c, hc, hL, he⟩ := hpos p hp
    have h' := ((Published2.Domains.hasEndpoints_iff_forall hf fun p hp =>
      let ⟨c, hc, hL, _⟩ := hpos p hp; ⟨c, hc, hL⟩).1 h).2 p hp c hc hL
    have h'' : alternatingSum f c = (points x).count p - (points y).count p := by
      rw [alternatingSum]
      linear_combination h'
    rw [hsum p hp q hq]
    linear_combination -alternatingSum f (ch p) * hε p hp - ε p * he + ε p * h''

end Published2.Links.Domains
