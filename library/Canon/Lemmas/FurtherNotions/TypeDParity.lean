/-
The numbers of generators of the holomorphic type D invariant of a torus boundary modulo two.
-/
import Canon.BorderedFloer.Invariants
import Canon.Lemmas.BorderedFloer.CurveArcs
import Canon.Lemmas.BorderedFloer.GenericStructure
import Canon.Lemmas.BorderedFloer.GeneratorCount.DiagramGenerators
import Canon.Lemmas.BorderedFloer.GeneratorCount.Parity
import Canon.Lemmas.BorderedFloer.TorusPart.TypeD
import Canon.Lemmas.FurtherNotions.TypeDParity.CrossingRelation

/-!
# The Euler characteristic of the holomorphic type D invariant

The generators of a bordered diagram of genus one boundary are the transversals of its table of
crossings, so modulo two their number is a determinant, and a map of the manifold to the circle
gives a relation of the columns of this table.  So the numbers of generators in the two idempotents
satisfy a relation with the degrees of the map along the closed cores of the two handles, and these
numbers modulo two depend on the homotopy type only.

## Main results

* `BorderedFloer.GeneratorCount.sum_occupied_eq_zero`: the relation for a diagram.
* `BorderedFloer.GeneratorCount.sum_idem_eq_zero_of_isTypeDRepresentative`: the relation for the
  invariant of a bordered manifold.
-/

open Set BorderedFloer BorderedFloer.PointedMatchedCircle
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open scoped Manifold ContDiff Real

noncomputable section

namespace BorderedFloer.GeneratorCount

/-- **Relations of crossing numbers count the generators of a diagram.**  If a combination `y` of
the β-circles crosses every α-circle evenly and the two arcs `w 0` and `w 1` times, the numbers of
generators on the two arcs satisfy a relation modulo two. -/
theorem sum_occupied_eq_zero {W : PointedMatchedCircle 1} (H : AnalyticBorderedDiagram W)
    [Fintype H.Generator] (w : Fin 2 → ZMod 2) {y : Fin H.genus → ZMod 2}
    (ha : ∀ i, ∑ j, y j * (range (H.beta j) ∩ range (H.alpha i)).ncard = 0)
    (hl : ∀ s : Fin 2, ∑ j, y j * (range (H.beta j) ∩ range (H.arc s)).ncard = w s) :
    ∑ x : H.Generator, (if (0 : Fin 2) ∈ H.occupied x then w 1 else w 0) = 0 := by
  classical
  have := ((finite_crossings H).insert H.puncture).to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥(insert H.puncture (H.alphaSet ∩ H.betaSet))
  let pt : Fin m → H.Surface := fun p => (e.symm p).1
  have hinj : Function.Injective pt := Subtype.val_injective.comp e.symm.injective
  let p₀ : Fin m := e ⟨H.puncture, mem_insert _ _⟩
  have hp₀ : pt p₀ = H.puncture := by simp [pt, p₀]
  have hne : ∀ p ≠ p₀, pt p ≠ H.puncture := fun p hp h => hp (hinj (h.trans hp₀.symm))
  have hmem : ∀ p ≠ p₀, pt p ∈ H.alphaSet ∩ H.betaSet := fun p hp =>
    (e.symm p).2.resolve_left (hne p hp)
  have hsurj : ∀ x ∈ H.alphaSet ∩ H.betaSet, ∃ p ≠ p₀, pt p = x := fun x hx => by
    refine ⟨e ⟨x, .inr hx⟩, fun h => ?_, by simp [pt]⟩
    have h' : x = H.puncture := congrArg Subtype.val (e.injective h)
    exact puncture_notMem_betaSet H (h' ▸ hx.2)
  -- the names of the circles and arcs through a point
  let β : Fin (H.alphaCount + 1) ≃ Fin (1 + H.alphaCount) := finCongr (add_comm _ _)
  let A : Fin H.alphaCount ⊕ Fin 2 → Circle → H.Surface := Sum.elim H.alpha H.arc
  have hA : ∀ a, range (A a) ⊆ H.alphaSet := by
    rintro (i | s) x hx
    exacts [.inl (.inr (mem_iUnion.2 ⟨i, hx⟩)), .inr (mem_iUnion.2 ⟨s, hx⟩)]
  have hAA : ∀ a a' x, x ∈ range (A a) → x ∈ range (A a') → x ≠ H.puncture → a = a' := by
    rintro (i | s) (i' | s') x hx hx' hxp
    · exact congrArg Sum.inl (by_contra fun h =>
        disjoint_left.1 (H.circle_spec.2.2.2 h) hx hx')
    · exact (disjoint_left.1 ((H.arc_spec.1 s').2.2.2 i) hx' hx).elim
    · exact (disjoint_left.1 ((H.arc_spec.1 s).2.2.2 i') hx hx').elim
    · exact congrArg Sum.inr (by_contra fun h => hxp ((H.arc_spec.2 s s' h).subset ⟨hx, hx'⟩))
  choose! up hup using fun p (hp : p ≠ p₀) => β.surjective.exists.1 (mem_iUnion.1 (hmem p hp).2)
  choose! low hlow using fun p (hp : p ≠ p₀) => show ∃ a, pt p ∈ range (A a) by
    rcases (hmem p hp).1 with (h | h) | h
    · exact (hne p hp h).elim
    · exact (mem_iUnion.1 h).imp' Sum.inl fun i hi => hi
    · exact (mem_iUnion.1 h).imp' Sum.inr fun i hi => hi
  have hup' : ∀ p ≠ p₀, ∀ j, pt p ∈ range (H.beta (β j)) ↔ up p = j := fun p hp j =>
    ⟨fun h => β.injective (by_contra fun hne => disjoint_left.1 (H.circle_spec.2.2.1 hne)
      (hup p hp) h), fun h => h ▸ hup p hp⟩
  have hlow' : ∀ p ≠ p₀, ∀ a, pt p ∈ range (A a) ↔ low p = a := fun p hp a =>
    ⟨fun h => hAA _ _ _ (hlow p hp) h (hne p hp), fun h => h ▸ hlow p hp⟩
  have hcard : ∀ a j, (range (H.beta (β j)) ∩ range (A a)).ncard =
      (Finset.univ.filter fun p => p ≠ p₀ ∧ low p = a ∧ up p = j).card := fun a j => by
    rw [← ncard_coe_finset, ← ncard_image_of_injective _ hinj]
    congr 1
    ext x
    constructor
    · rintro ⟨hxj, hxa⟩
      obtain ⟨p, hp, rfl⟩ := hsurj x ⟨hA a hxa, mem_iUnion.2 ⟨_, hxj⟩⟩
      exact ⟨p, by simp [hp, (hlow' p hp a).1 hxa, (hup' p hp j).1 hxj], rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨-, hp, ha, hj⟩ := Finset.mem_filter.1 hp
      exact ⟨(hup' p hp j).2 hj, (hlow' p hp a).2 ha⟩
  obtain ⟨φ, -, hφ⟩ := exists_generatorEquiv_of_points (H := H) (α := Equiv.refl _) (β := β)
    (σ := Equiv.refl _) hinj hp₀ (fun x => ⟨fun hx => hsurj x ⟨hx.1.1, hx.2⟩, by
      rintro ⟨p, hp, rfl⟩
      exact ⟨⟨(hmem p hp).1, hne p hp⟩, (hmem p hp).2⟩⟩) hup'
    fun p hp => ⟨fun i => hlow' p hp (.inl i), fun s => hlow' p hp (.inr s)⟩
  have key := sum_generator_eq_zero (p₀ := p₀) (low := low) (up := up) w (y := y ∘ β)
    (fun i => by
      rw [← ha i, ← β.sum_comp]
      exact Finset.sum_congr rfl fun j _ => by rw [← hcard]; rfl)
    fun s => by
      rw [← hl s, ← β.sum_comp]
      exact Finset.sum_congr rfl fun j _ => by rw [← hcard]; rfl
  rw [← key, ← φ.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : (0 : Fin 2) ∈ H.occupied (φ x) ↔ generatorIdem low x.1 = 0 := by
    refine (hφ x 0).trans ?_
    unfold generatorIdem
    split_ifs with h <;> simp [h]
  simp only [h]

open TorusPart in
/-- The numbers of generators in the idempotents of one arc, read on the part with one strand. -/
theorem sum_typeDPart (N : TypeDStructure (borderedDGA torusCircle.reverse)) (w : Fin 2 → ZMod 2) :
    ∑ x, (if (typeDPart N).idem x = 0 then w 1 else w 0) =
      ∑ x, if N.idem x = {1} then w 1 else if N.idem x = {0} then w 0 else 0 := by
  have key : ∀ s : Finset (Fin 2), s.card = 1 ∧ (s = {1} ∨ s ≠ {1} ∧ s = {0}) ∨
      s.card ≠ 1 ∧ s ≠ {1} ∧ s ≠ {0} := by decide
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun x hx => ?_) fun x => ?_
  · rcases key (N.idem x) with h | ⟨-, h1, h0⟩
    · exact (hx ⟨⟨x, h.1⟩, rfl⟩).elim
    · rw [if_neg h1, if_neg h0]
  · show (if partIdem (N.idem x.1) = 0 then w 1 else w 0) = _
    rcases key (N.idem x.1) with ⟨-, h | ⟨h1, h0⟩⟩ | h
    · rw [partIdem, if_pos h, if_pos rfl, if_pos h]
    · rw [partIdem, if_neg h1, if_neg one_ne_zero, if_neg h1, if_pos h0]
    · exact (h.1 x.2).elim

open TorusPart in
/-- **The Euler characteristic of the holomorphic type D invariant.**  If a map of the manifold to
the circle has degrees `w 0` and `w 1` along the closed cores of the two handles, the numbers of
generators in the two idempotents satisfy a relation modulo two. -/
theorem sum_idem_eq_zero_of_isTypeDRepresentative
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M} {ψ : torusCircle.Surface → M}
    {N : TypeDStructure (borderedDGA torusCircle.reverse)} (h : IsTypeDRepresentative o ψ N)
    (f : C(M, Circle)) (w : Fin 2 → ℤ)
    (hw : ∀ (s : Fin 2) (γ : C(Circle, M)), (∀ r ∈ Icc (0 : ℝ) 1,
      γ (Circle.exp (π * r)) = ψ (Surface.polar torusCircle r ((2 * (s : ℝ) + 1) / 8)) ∧
        γ (Circle.exp (-(π * r))) = ψ (Surface.polar torusCircle r ((2 * (s : ℝ) + 5) / 8))) →
      Circle.degree (f.comp γ) = w s) :
    ∑ x, (if N.idem x = {1} then (w 1 : ZMod 2) else if N.idem x = {0} then (w 0 : ZMod 2)
      else 0) = 0 := by
  obtain ⟨H, hrep, -, hgen⟩ := h
  obtain ⟨V, -, -, -, J, -, N', ⟨-, e, hid, -⟩, hN⟩ := exists_of_holdsForGenericStructure H hgen
  obtain ⟨y, ha, hl⟩ := exists_crossing_relation hrep f
  rw [← sum_typeDPart N fun s => (w s : ZMod 2), sum_idem_eq_of_isHomotopyEquivalent
    (isHomotopyEquivalent_typeDPart hN) fun i => if i = 0 then (w 1 : ZMod 2) else w 0,
    sum_typeDPart N' fun s => (w s : ZMod 2)]
  let _ : Fintype H.Generator := Fintype.ofEquiv _ e
  rw [← sum_occupied_eq_zero H (fun s => (w s : ZMod 2)) ha fun s => ?_, ← e.sum_comp]
  · refine Finset.sum_congr rfl fun x _ => ?_
    have key : ∀ s : Finset (Fin 2), s.card = 1 → (0 ∈ s ∧ sᶜ = {1}) ∨
        0 ∉ s ∧ sᶜ ≠ {1} ∧ sᶜ = {0} := by decide
    rw [hid]
    rcases key _ (CurveArcs.card_occupied (e x)) with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · rw [if_pos h1, if_pos h2]
    · rw [if_neg h1, if_neg h2, if_pos h3]
  · have h0 : ∀ s : Fin 2, ∃ q : Fin (4 * 1), torusCircle.matching q = s ∧ (q : ℕ) = s ∧
        (torusCircle.partner q : ℕ) = s + 2 := by decide
    obtain ⟨q, hq, h1, h2⟩ := h0 s
    have e1 : pointTurn q = (2 * (s : ℝ) + 1) / 8 := by
      rw [pointTurn, h1]
      push_cast
      ring
    have e2 : pointTurn (torusCircle.partner q) = (2 * (s : ℝ) + 5) / 8 := by
      rw [pointTurn, h2]
      push_cast
      ring
    obtain ⟨γ, hγ⟩ := exists_isClosedCore hrep.1.isEmbedding_boundary.1.continuous q
    rw [← hw s γ fun r hr => by rw [← e1, ← e2]; exact hγ r hr, ← hl q γ hγ, hq]

end BorderedFloer.GeneratorCount
