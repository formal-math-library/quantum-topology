/-
Dots on a cable are injective two above the lowest line.
-/
import Canon.Lemmas.Khovanov.DotLevels
import Canon.Lemmas.Kirby.ExoticTrace.LeeBound.Symmetry

/-!
# Dots on the cables of a knot

Let the cable of a diagram of a knot with `2r + 1` copies, oriented with as many negative
crossings as with `r` reversed copies, have in homological degree zero nothing below the quantum
degree `a`, at most a line in degree `a`, nothing in degree `a + 1`, at most `2r + 1` dimensions
in degree `a + 2`, and fewer than `2 * C(2r+1, r)` above `a`.  The canonical classes of the middle
orientations all have the level `a`, so a class of degree `a + 2` that is killed by a dot on every
component is zero.

## Main results

* `KhovanovB.mem_leeFiltration_of_forall_finrank_eq_zero`: nothing below a degree, so every class
  lies in the filtration from that degree on.
* `Kirby.ExoticTrace.exists_differential_eq_of_basepointMap_parallels`: dots on any code of
  parallels are injective.
* `Kirby.ExoticTrace.exists_differential_eq_of_basepointMap_cable`: those on a cable.
-/

open Set Diagram Diagram.PD Module
open scoped Manifold

noncomputable section

namespace KhovanovB

open FilteredRank EulerPoincare

/-- If the rational homology of degree `i` vanishes in all quantum degrees below `a`, every Lee
class of degree `i` lies in the term `a` of the filtration. -/
theorem mem_leeFiltration_of_forall_finrank_eq_zero {D : PD} (o : D.Orientation) {i a : ℤ}
    (h : ∀ j < a, finrank ℚ (homology ℚ D o i j) = 0) {v : LeeHomology D}
    (hv : v ∈ leeHomologyDegree D o i) : v ∈ leeFiltration D o a := by
  obtain ⟨z, hz, rfl⟩ := (mem_leeHomologyDegree_iff o i v).1 hv
  set k := i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)
  set s := -((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
    2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)
  let cls : LinearMap.ker (leeDifferential D) → LeeHomology D := Submodule.Quotient.mk
  suffices key : ∀ (m : ℕ) (f : LinearMap.ker (leeDifferential D)),
      (f : EnhancedState D → ℚ) ∈ levelAtLeast D k (a + s - m) →
        cls f ∈ leeFiltration D o a by
    obtain ⟨B, hB⟩ := (Set.finite_range fun x : EnhancedState D => x.qDegree).bddBelow
    refine key (a + s - B).toNat z fun x hx => ⟨by linarith [hz x hx], ?_⟩
    have h1 : B ≤ x.qDegree := hB ⟨x, rfl⟩
    dsimp only
    omega
  intro m
  induction m with
  | zero =>
    intro f hf
    refine Submodule.mem_map.2 ⟨f, (mem_qFiltration_iff D o a _).2 fun x hx => ?_, rfl⟩
    have := (hf x hx).2
    dsimp only at this
    omega
  | succ m ih =>
    intro f hf
    have h0 : finrank ℚ (LevelClasses D k (a + s - (m + 1 : ℕ))) = 0 := by
      have e := h (a - (m + 1 : ℕ)) (by omega)
      rw [finrank_homology, show a - ((m + 1 : ℕ) : ℤ) + s = a + s - (m + 1 : ℕ) by ring] at e
      exact e
    have : Subsingleton (LevelClasses D k (a + s - (m + 1 : ℕ))) := finrank_zero_iff.1 h0
    obtain ⟨u, hu⟩ := exists_sub_of_leadClass_eq_zero D.isPlanar
      (⟨f.1, f.2, hf⟩ : cycles (leeDifferential D) (levelAtLeast D k (a + s - (m + 1 : ℕ))))
      (Subsingleton.elim _ _)
    rw [show a + s - ((m + 1 : ℕ) : ℤ) + 1 = a + s - m by push_cast; ring] at hu
    have e : cls ⟨_, hu.1⟩ = cls f := (Submodule.Quotient.eq _).2
      (Submodule.mem_comap.2 ⟨-u, by simp⟩)
    rw [← e]
    exact ih ⟨_, hu.1⟩ hu.2

end KhovanovB

namespace Kirby.ExoticTrace

open KhovanovB

/-- **Dots on parallels are injective two above the lowest line.**  The code `Q` is that of
parallels as in `exists_canonical_levels_of_parallels`.  The dimensions are over the rationals,
the cycle over any field of characteristic zero, and there is one marked arc on each component. -/
theorem exists_differential_eq_of_basepointMap_parallels (F : Type*) [Field F] [CharZero F]
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    {r n : ℕ} (hn : n = 2 * r + 1) {q : Fin n → ℂ} (hq : Function.Injective q) {Q : PD}
    {oE : Q.Orientation} {D : PlaneDiagram n} {comp : Q.Dart → Fin n} {par : Q.Dart → ℝ}
    (hm : Q.IsMarking oE D comp par)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {l : ℤ}
    (hlk : ∀ i j, i ≠ j → L.linkingNumber i j = l)
    (hL : ∀ (ε : Fin n → Bool)
      (L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      (∀ i t, (L' i t : EuclideanSpace ℝ (Fin 4)) =
        Knot.sphereMirrorMap (T 0 (bif ε i then -t else t, q i))) →
      L'.IsotopicB (L.reorient ε).toSphere ∧ (D.reorient ε).IsDiagramOf (L.reorient ε))
    (od : Q.Orientation)
    (hneg : ((Finset.univ.filter fun c => Q.sign od c = -1).card : ℤ) =
      (Finset.univ.filter fun c => Q.sign oE c = -1).card + 2 * l * r * (r + 1))
    {a : ℤ} (hlow : ∀ j < a, finrank ℚ (homology ℚ Q od 0 j) = 0)
    (h0 : finrank ℚ (homology ℚ Q od 0 a) ≤ 1)
    (h1 : finrank ℚ (homology ℚ Q od 0 (a + 1)) = 0)
    (h2 : finrank ℚ (homology ℚ Q od 0 (a + 2)) ≤ 2 * r + 1)
    (hsum : ∀ M : ℤ, ∑ j ∈ Finset.Icc (a + 1) M,
      finrank ℚ (homology ℚ Q od 0 j) < 2 * Nat.choose (2 * r + 1) r)
    (f : Q.Component → Q.Edge) (hf : ∀ C, Q.edgeComponent (f C) = C) {k N : ℤ}
    (hk : k = ((Finset.univ.filter fun c => Q.sign od c = -1).card : ℤ))
    (hN : N = a + (-((Finset.univ.filter fun c => Q.sign od c = 1).card : ℤ) +
      2 * ((Finset.univ.filter fun c => Q.sign od c = -1).card : ℤ)))
    {z : EnhancedState Q → F} (hz : z ∈ bracketPiece F Q k (N + 2))
    (hdz : differential F Q z = 0)
    (hx : ∀ C, ∃ u ∈ bracketPiece F Q (k - 1) N,
      differential F Q u = basepointMap F Q (f C) z) :
    ∃ u ∈ bracketPiece F Q (k - 1) (N + 2), differential F Q u = z := by
  classical
  subst hn
  obtain ⟨e, -⟩ := hm.exists_componentEquiv
  obtain ⟨S, hcard, hdeg, hlevel, hind⟩ :=
    exists_canonical_levels_of_parallels T hq hm hlk hL od hneg
  obtain ⟨M, hM⟩ := (Set.finite_range fun x : EnhancedState Q =>
    x.qDegree + ((Finset.univ.filter fun c =>
        Q.sign od c = 1).card : ℤ)
      - 2 * ((Finset.univ.filter fun c =>
        Q.sign od c = -1).card : ℤ)).bddAbove
  have hnot : ∀ x ∈ S, leeCanonical Q.isPlanar x ∉
      leeFiltration Q od (a + 1) := fun x hx' hmem => by
    have h := card_le_sum_finrank_homology_of_leeCanonical S hdeg
      (fun y hy => (hlevel x hx' y hy _).1 hmem) fun y => hM ⟨y, rfl⟩
    have := hsum M
    omega
  refine exists_differential_eq_of_basepointMap_of_charZero F
    Q.isPlanar od (i := 0) (fun j => f (e.symm j)) h0 h1 h2 (↑S)
    (fun x hx' => ⟨hdeg x hx', mem_leeFiltration_of_forall_finrank_eq_zero od hlow (hdeg x hx')⟩)
    hnot ?_ (by rw [hk, zero_add]) hN hz hdz fun j => hx (e.symm j)
  intro c hc
  obtain ⟨x₁, hx₁⟩ : S.Nonempty := Finset.card_pos.1 (by
    rw [hcard]
    have := Nat.choose_pos (n := 2 * r + 1) (k := r) (by omega)
    omega)
  have hsg : ∀ x : {x : EnhancedState Q // x.IsAlternating},
      ∑ j, c j * LeeCube.sg (x.1.label (Q.circleOf x.1.state
          (f (e.symm j)))) =
        ∑ C, if x.1.colour (f C) then LeeCube.sg true * c (e C) else -(LeeCube.sg true * c (e C)) :=
    fun x => (Fintype.sum_equiv e _ _ fun C => by
      rw [e.symm_apply_apply]
      change _ = c (e C) * LeeCube.sg (x.1.colour (f C))
      cases x.1.colour (f C) <;> simp [LeeCube.sg]).symm
  have hsg0 : (LeeCube.sg true : ℚ) ≠ 0 := by simp [LeeCube.sg]
  have h := (hind f hf (-∑ C, (if x₁.1.colour (f C) then LeeCube.sg true * c (e C)
      else -(LeeCube.sg true * c (e C)))) (fun C => LeeCube.sg true * c (e C)) fun x hx' => by
    rw [← hsg, ← hsg, hc x₁ hx₁ x hx', neg_add_cancel]).2
  funext j
  have hj := congrFun h (e.symm j)
  simp only [e.apply_symm_apply, Pi.zero_apply, mul_eq_zero, hsg0, false_or] at hj
  exact hj

/-- **Dots on a cable are injective two above the lowest line.**  The dimensions are over the
rationals, the cycle over any field of characteristic zero, and there is one marked arc on each
component. -/
theorem exists_differential_eq_of_basepointMap_cable (F : Type*) [Field F] [CharZero F]
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    {P : PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K.sphereMirror)
    (hw : P.writhe o = -(T.corePair 0).sphereLinkingNumber 0 1) (r : ℕ)
    (od : (P.cable fun _ => 2 * r + 1).Orientation)
    (hneg : ((Finset.univ.filter fun c => (P.cable fun _ => 2 * r + 1).sign od c = -1).card : ℤ) =
      (2 * r + 1) ^ 2 * (Finset.univ.filter fun c => P.sign o c = -1).card +
        2 * P.writhe o * r * (r + 1))
    {a : ℤ} (hlow : ∀ j < a, finrank ℚ (homology ℚ (P.cable fun _ => 2 * r + 1) od 0 j) = 0)
    (h0 : finrank ℚ (homology ℚ (P.cable fun _ => 2 * r + 1) od 0 a) ≤ 1)
    (h1 : finrank ℚ (homology ℚ (P.cable fun _ => 2 * r + 1) od 0 (a + 1)) = 0)
    (h2 : finrank ℚ (homology ℚ (P.cable fun _ => 2 * r + 1) od 0 (a + 2)) ≤ 2 * r + 1)
    (hsum : ∀ M : ℤ, ∑ j ∈ Finset.Icc (a + 1) M,
      finrank ℚ (homology ℚ (P.cable fun _ => 2 * r + 1) od 0 j) < 2 * Nat.choose (2 * r + 1) r)
    (f : (P.cable fun _ => 2 * r + 1).Component → (P.cable fun _ => 2 * r + 1).Edge)
    (hf : ∀ C, (P.cable fun _ => 2 * r + 1).edgeComponent (f C) = C) {k N : ℤ}
    (hk : k = ((Finset.univ.filter fun c =>
      (P.cable fun _ => 2 * r + 1).sign od c = -1).card : ℤ))
    (hN : N = a + (-((Finset.univ.filter fun c =>
        (P.cable fun _ => 2 * r + 1).sign od c = 1).card : ℤ) +
      2 * ((Finset.univ.filter fun c =>
        (P.cable fun _ => 2 * r + 1).sign od c = -1).card : ℤ)))
    {z : EnhancedState (P.cable fun _ => 2 * r + 1) → F}
    (hz : z ∈ bracketPiece F (P.cable fun _ => 2 * r + 1) k (N + 2))
    (hdz : differential F (P.cable fun _ => 2 * r + 1) z = 0)
    (hx : ∀ C, ∃ u ∈ bracketPiece F (P.cable fun _ => 2 * r + 1) (k - 1) N,
      differential F (P.cable fun _ => 2 * r + 1) u =
        basepointMap F (P.cable fun _ => 2 * r + 1) (f C) z) :
    ∃ u ∈ bracketPiece F (P.cable fun _ => 2 * r + 1) (k - 1) (N + 2),
      differential F (P.cable fun _ => 2 * r + 1) u = z := by
  obtain ⟨q, oE, D, comp, par, L, hq, hlk, hoE, hm, hL⟩ :=
    exists_cable_of_parallels T hP hw (2 * r + 1)
  refine exists_differential_eq_of_basepointMap_parallels F T rfl hq hm hlk hL od ?_ hlow h0 h1 h2
    hsum f hf hk hN hz hdz hx
  rw [hneg, P.card_negative_cable_const o _ oE hoE, hw]
  push_cast
  ring

end Kirby.ExoticTrace

end
