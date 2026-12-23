/-
The closed Milnor fibre of `Z₁ ^ p - Z₂ ^ q` is a surface of genus `(p - 1)(q - 1) / 2` with one
boundary circle, so the torus knot has a Seifert surface of that genus.
-/
import Canon.Lemmas.Knot.TorusKnotFibration
import Canon.Lemmas.Knot.MilnorFibreDiscs
import Canon.Lemmas.Knot.SeifertDiscParam
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Surface.DiscSystemCount
import Canon.Lemmas.Surface.BoundaryCount

/-!
# The genus of the Milnor fibre of a torus knot

For coprime positive `p` and `q` every closed Milnor fibre of `Z₁ ^ p - Z₂ ^ q` is a connected
orientable surface of genus `(p - 1)(q - 1) / 2` with one boundary circle; hence it is a Seifert
surface of that genus of the torus knot `T(p, q)` of the three-sphere
(`Knot.Milnor.isSeifertSurface_closedFibre`).

The fibre over `1` is a union of `p + q` discs glued along `p q` arcs
(`Knot.Milnor.exists_discs_closedFibre`), so it is a compact orientable surface with
`2 g + n + p + q = p q + 2` (`Surface.exists_isOfType_iUnion_discs`); its non-planar points are
the points of the knot, which is connected, so `n = 1`
(`Surface.card_connectedComponents_not_isPlanarAt_of_homeomorph`) and `2 g = (p - 1)(q - 1)`.
The weighted rotations carry the fibre over `1` onto every other fibre
(`Knot.Milnor.isOfType_closedFibre_of_isOfType`).

* `Knot.Milnor.not_isPlanarAt_closedFibre_iff`,
  `Knot.Milnor.card_connectedComponents_not_isPlanarAt_closedFibre`: the non-planar points of a
  closed fibre are the points of the knot, one connected set;
* `Knot.Milnor.isOfType_closedFibre_of_coprime`: the type of the closed fibres;
* `Knot.exists_isSeifertSurface_torusKnot`: the torus knot `T(p, q)` has a Seifert surface of
  genus `(p - 1)(q - 1) / 2`.
-/

open scoped Manifold

namespace Knot.Milnor

/-- For coprime positive `p` and `q` the zero set of `Z₁ ^ p - Z₂ ^ q` on the three-sphere is
connected: it is the torus knot `T(p, q)`, the image of a circle. -/
theorem isConnected_zeroSet_of_coprime {p q : ℕ} (hp : 0 < p)
    (h : Int.gcd (p : ℤ) (q : ℤ) = 1) : IsConnected (zeroSet p q) := by
  rw [← carrier_torusKnot hp h]
  refine ⟨Knot.carrier_nonempty _, ?_⟩
  have hrange : (Knot.torusKnot (p : ℤ) (q : ℤ) h).carrier =
      Set.range (Knot.torusKnot (p : ℤ) (q : ℤ) h 0) := by
    ext x
    rw [Knot.Link.mem_carrier]
    constructor
    · rintro ⟨i, t, rfl⟩
      rw [Subsingleton.elim i 0]
      exact Set.mem_range_self t
    · rintro ⟨t, rfl⟩
      exact ⟨0, t, rfl⟩
  rw [hrange]
  exact isPreconnected_range ((Knot.torusKnot (p : ℤ) (q : ℤ) h).contMDiff 0).continuous

/-- The points at which a closed Milnor fibre of `Z₁ ^ p - Z₂ ^ q`, with the subspace topology,
has no neighbourhood homeomorphic to an open subset of the plane are the points of the zero
set. -/
theorem not_isPlanarAt_closedFibre_iff {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (θ : Circle)
    (s : ↥(closedFibre p q θ)) : ¬ Surface.IsPlanarAt s ↔
      (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ zeroSet p q := by
  constructor
  · intro hs
    by_contra hz
    exact hs (isSurfaceAt_closedFibre hp hq θ ⟨s.2, hz⟩).isPlanarAt
  · intro hz
    exact (isSurfaceWithEdgeAt_closedFibre hp θ hz).not_isPlanarAt hz

/-- For coprime positive `p` and `q` the points at which a closed Milnor fibre of
`Z₁ ^ p - Z₂ ^ q` is not planar form a connected non-empty subspace, a copy of the torus knot:
the set of its connected components has one element. -/
theorem card_connectedComponents_not_isPlanarAt_closedFibre {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : Int.gcd (p : ℤ) (q : ℤ) = 1) (θ : Circle) :
    Nat.card (ConnectedComponents {s : ↥(closedFibre p q θ) // ¬ Surface.IsPlanarAt s}) = 1 := by
  have hzero := isConnected_zeroSet_of_coprime hp h
  have hind : Topology.IsInducing
      (fun s : {s : ↥(closedFibre p q θ) // ¬ Surface.IsPlanarAt s} =>
        ((s : ↥(closedFibre p q θ)) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  have himage : (fun s : {s : ↥(closedFibre p q θ) // ¬ Surface.IsPlanarAt s} =>
      ((s : ↥(closedFibre p q θ)) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ''
        Set.univ = zeroSet p q := by
    ext x
    constructor
    · rintro ⟨s, -, rfl⟩
      exact (not_isPlanarAt_closedFibre_iff hp hq θ s.1).1 s.2
    · intro hx
      exact ⟨⟨⟨x, zeroSet_subset_closedFibre p q θ hx⟩,
        (not_isPlanarAt_closedFibre_iff hp hq θ _).2 hx⟩, Set.mem_univ _, rfl⟩
  have hpre : PreconnectedSpace {s : ↥(closedFibre p q θ) // ¬ Surface.IsPlanarAt s} :=
    ⟨hind.isPreconnected_image.1 (himage ▸ hzero.isPreconnected)⟩
  have hne : Nonempty {s : ↥(closedFibre p q θ) // ¬ Surface.IsPlanarAt s} := by
    obtain ⟨x, hx⟩ := hzero.nonempty
    exact ⟨⟨⟨x, zeroSet_subset_closedFibre p q θ hx⟩,
      (not_isPlanarAt_closedFibre_iff hp hq θ _).2 hx⟩⟩
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩

/-- **The closed Milnor fibres of `Z₁ ^ p - Z₂ ^ q`, for coprime positive `p` and `q`, are
surfaces of genus `(p - 1)(q - 1) / 2` with one boundary circle.** -/
theorem isOfType_closedFibre_of_coprime {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : Int.gcd (p : ℤ) (q : ℤ) = 1) (θ : Circle) :
    Surface.IsOfType ↥(closedFibre p q θ) ((p - 1) * (q - 1) / 2) 1 0 := by
  -- the fibre over `1`, from the count of discs and common sides
  have key : Surface.IsOfType ↥(closedFibre p q 1) ((p - 1) * (q - 1) / 2) 1 0 := by
    obtain ⟨P, lP, Q, lQ, hP, hQ, hPP, hQQ, hPQ, hadj, hcard, hunion, hconn⟩ :=
      exists_discs_closedFibre hp hq
    obtain ⟨g, n, htype, hcount⟩ := Surface.exists_isOfType_iUnion_discs P lP Q lQ hP hQ hPP hQQ
      hPQ hadj (hunion ▸ hconn)
    rw [hunion] at htype
    have hsum : (∑ j, {c | c ∈ lQ j ∧ ∃ i, Surface.reverseArc c ∈ lP i}.ncard) = q * p := by
      simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hsum, Fintype.card_fin, Fintype.card_fin] at hcount
    -- there is one boundary circle: the points which are not planar form a connected set
    have hn : n = 1 := by
      obtain ⟨D, Pt, hD, hdisj, hDP, -, ⟨e⟩⟩ := htype
      have hM : ∀ x : Surface.standard g, Surface.IsPlanarAt x := fun x =>
        Surface.StandardModel.exists_chart g x
      rw [← Surface.card_connectedComponents_not_isPlanarAt_of_homeomorph
        (M := Surface.standard g) D (Pt : Set (Surface.standard g)) hM
        (fun j => (hD j).continuous) (fun j => (hD j).injective) hdisj Pt.finite_toSet hDP e]
      exact card_connectedComponents_not_isPlanarAt_closedFibre hp hq h 1
    subst hn
    -- the genus, from the count
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    have h2g : a * b = 2 * g := by
      have e : (b + 1) * (a + 1) = a * b + a + b + 1 := by ring
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, e] at hcount
      omega
    have hg : (a + 1 - 1) * (b + 1 - 1) / 2 = g := by
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, h2g, Nat.mul_div_cancel_left g two_pos]
    rw [hg]
    exact htype
  exact isOfType_closedFibre_of_isOfType hp hq key θ

end Knot.Milnor

namespace Knot

/-- **The torus knot `T(p, q)` has a Seifert surface of genus `(p - 1)(q - 1) / 2`**, for coprime
positive `p` and `q`: a closed Milnor fibre of `Z₁ ^ p - Z₂ ^ q`. -/
theorem exists_isSeifertSurface_torusKnot {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : Int.gcd (p : ℤ) (q : ℤ) = 1) :
    ∃ F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsSeifertSurface (Knot.torusKnot (p : ℤ) (q : ℤ) h) F ∧
        Surface.IsOfType F ((p - 1) * (q - 1) / 2) 1 0 :=
  ⟨Milnor.closedFibre p q 1,
    Milnor.isSeifertSurface_closedFibre hp hq h (Milnor.isOfType_closedFibre_of_coprime hp hq h 1),
    Milnor.isOfType_closedFibre_of_coprime hp hq h 1⟩

end Knot
