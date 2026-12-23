/-
Rasmussen's invariant and the slice genus of a knot of the three-sphere: the bound, positive
knots and torus knots.
-/
import Canon.Khovanov.Rasmussen
import Canon.Knot.Positive
import Canon.Knot.Seifert
import Canon.Knot.Slice
import Canon.Knot.Torus
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.PlaneMovieReverse
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Khovanov.DiagramIndependence
import Canon.Lemmas.Knot.MilnorFibreType
import Canon.Lemmas.Knot.SeifertAlgorithm.Positive
import Canon.Lemmas.Knot.SeifertExistence
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.SeifertSlice
import Canon.Lemmas.Knot.SliceMovie
import Canon.Lemmas.Knot.TorusKnotDiagram
import Canon.Lemmas.Lee.ConnectSumKnot
import Canon.Lemmas.Lee.PlaneMovieInvariance
import Canon.Lemmas.Lee.Positive

/-!
# Rasmussen's invariant and the slice genus: bound and values

The lemmas of this file put together, for a knot of the three-sphere, what the files on movies
of slice surfaces, on positive diagrams and on the Milnor fibre prove, in a form that tests of
definitions can use.

* `KhovanovB.abs_rasmussenS_le_of_isDiagramOfSphere`: Rasmussen's invariant of a diagram of a
  knot is at most twice the slice genus of the knot in absolute value.
* `KhovanovB.rasmussenS_eq_of_isPositive_of_isDiagramOfSphere`: for a positive knot it is twice
  the slice genus, and the slice genus is the genus.
* `Knot.two_mul_sliceGenus_torusKnot`: twice the slice genus of the torus knot `T(p, q)` is
  `(p - 1)(q - 1)`.
* `Knot.sliceGenus_torusKnot_two_three`: the slice genus of the trefoil `T(2, 3)` is one.
-/

open scoped Manifold

namespace KhovanovB

open Diagram Diagram.PD

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {D : Diagram.PD} {o : D.Orientation}

/-- **Rasmussen's bound.**  Rasmussen's invariant of an oriented diagram of a knot of the
three-sphere is at most twice the slice genus of the knot in absolute value.  A slice surface
of the least genus is read as a movie of plane diagrams between a curve without crossings and
a diagram of the knot; along the movie, and along the movie read backwards, the invariant
changes by at most the Euler characteristic of the surface. -/
theorem abs_rasmussenS_le_of_isDiagramOfSphere (hD : D.IsDiagramOfSphere o K) :
    |rasmussenS D o| ≤ 2 * (Knot.sliceGenus K : ℤ) := by
  -- a slice surface of the least genus
  obtain ⟨S, hS⟩ : ∃ S, Knot.IsSliceSurface K S (Knot.sliceGenus K) :=
    Nat.sInf_mem (s := {g | ∃ S, Knot.IsSliceSurface K S g})
      (by obtain ⟨S, g, h⟩ := Knot.exists_isSliceSurface K; exact ⟨g, S, h⟩)
  -- its movie, from a curve without crossings to a diagram of the knot, and the movie backwards
  obtain ⟨k, M, D₀, D₁, hK, hD₁, hD₀, h0, hN, he, hc⟩ := hS.exists_planeMovie
  obtain ⟨M', h0', hN', he', hc'⟩ := M.exists_reverse
  have hM : M.IsConnected :=
    M.isConnected_of_forall_eq hc (Fin.cast (congrArg Sigma.fst h0).symm 0)
  have hM' : M'.IsConnected :=
    M'.isConnected_of_forall_eq (hc' hc) (Fin.cast (congrArg Sigma.fst (h0'.trans hN)).symm 0)
  -- codes of the levels, followed along the two movies
  obtain ⟨X₀, hX₀⟩ := D₀.exists_isCodeOf (ℓ := fun _ => (0 : ℕ))
    (Function.injective_of_subsingleton _)
  obtain ⟨ℓ, X, hX, hle⟩ := rasmussenS_add_euler_le_of_planeMovie M hM h0 hN hX₀
  obtain ⟨ℓ', X₀', hX₀', hle'⟩ :=
    rasmussenS_add_euler_le_of_planeMovie M' hM' (h0'.trans hN) (hN'.trans h0) hX
  -- the curve without crossings has invariant zero
  have e₀ : rasmussenS X₀.code X₀.orient = 0 :=
    rasmussenS_of_numCrossings_eq_zero _ hX₀.isPlanar
      (hX₀.presents.numCrossings_eq.trans (D₀.crossingNumber_eq_zero_iff.2 hD₀))
      hX₀.numComponents_eq
  have e₀' : rasmussenS X₀'.code X₀'.orient = 0 :=
    rasmussenS_of_numCrossings_eq_zero _ hX₀'.isPlanar
      (hX₀'.presents.numCrossings_eq.trans (D₀.crossingNumber_eq_zero_iff.2 hD₀))
      hX₀'.numComponents_eq
  -- the last level is a diagram of the knot
  rw [rasmussenS_eq_of_isDiagramOfSphere hD ⟨k, hK, hX.isDiagramOf hD₁⟩, abs_le]
  rw [e₀, he] at hle
  rw [e₀', he', he] at hle'
  constructor <;> linarith

/-- **Rasmussen's invariant of a positive knot.**  For a positive knot of the three-sphere,
Rasmussen's invariant of any oriented diagram of the knot is twice the slice genus, and the
slice genus is the genus: the invariant of a positive diagram is the number of crossings minus
the number of Seifert circles plus one, which is twice the genus of the surface of Seifert's
algorithm, and the genus is at least the slice genus, which is at least half the invariant. -/
theorem rasmussenS_eq_of_isPositive_of_isDiagramOfSphere (hK : Knot.IsPositive K)
    (hD : D.IsDiagramOfSphere o K) :
    rasmussenS D o = 2 * (Knot.sliceGenus K : ℤ) ∧ Knot.sliceGenus K = Knot.genus K := by
  obtain ⟨P, oP, hP, hpos⟩ := hK
  -- the invariant of the positive diagram
  have hs : rasmussenS D o = (P.numCrossings : ℤ) - (P.numCircles fun _ => false : ℕ) + 1 := by
    rw [rasmussenS_eq_of_isDiagramOfSphere hD hP]
    exact rasmussenS_of_isPositive oP hP.isPlanar hP.numComponents_eq hpos
  -- the Seifert surface of the positive diagram
  obtain ⟨L, F, g, hiso, hF, hg, hcount⟩ :=
    Knot.exists_isSeifertSurface_of_isPositive K P oP hP hpos
  have hgen : Knot.genus K ≤ g := by
    rw [Knot.genus_eq_of_isotopic_sphere hiso, Knot.genus_toSphere]
    exact Knot.genus_le hF hg
  have hsl : Knot.sliceGenus K ≤ Knot.genus K :=
    Knot.sliceGenus_le_genus (Knot.exists_isSeifertSurface_sphere K)
  have hb := (le_abs_self _).trans (abs_rasmussenS_le_of_isDiagramOfSphere hD)
  have hcount' : (2 * g : ℤ) + (P.numCircles fun _ => false : ℕ) = P.numCrossings + 1 := by
    exact_mod_cast hcount
  have h1 : (Knot.genus K : ℤ) ≤ g := by exact_mod_cast hgen
  have h2 : (Knot.sliceGenus K : ℤ) ≤ Knot.genus K := by exact_mod_cast hsl
  refine ⟨by linarith, ?_⟩
  have h3 : (Knot.genus K : ℤ) ≤ Knot.sliceGenus K := by linarith
  exact le_antisymm hsl (by exact_mod_cast h3)

end KhovanovB

namespace Knot

/-- **The slice genus of a torus knot.**  For coprime positive `p` and `q`, twice the slice
genus of the torus knot `T(p, q)` is `(p - 1)(q - 1)`.  The closed Milnor fibre, pushed into the
ball, is a slice surface of genus `(p - 1)(q - 1) / 2`; the closure of the positive braid word
`(σ₁ ⋯ σ_{q-1}) ^ p` is a positive diagram whose invariant `(p - 1)(q - 1)` is at most twice the
slice genus. -/
theorem two_mul_sliceGenus_torusKnot {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : Int.gcd (p : ℤ) (q : ℤ) = 1) :
    2 * sliceGenus (torusKnot (p : ℤ) (q : ℤ) h) = (p - 1) * (q - 1) := by
  -- the upper bound: the Milnor fibre, pushed into the ball
  obtain ⟨F, hF, hg⟩ := exists_isSeifertSurface_torusKnot hp hq h
  have hle : sliceGenus (torusKnot (p : ℤ) (q : ℤ) h) ≤ (p - 1) * (q - 1) / 2 :=
    sliceGenus_le_of_isSeifertSurface hF hg
  -- the lower bound: Rasmussen's invariant of the positive diagram
  have hge : (p - 1) * (q - 1) ≤ 2 * sliceGenus (torusKnot (p : ℤ) (q : ℤ) h) := by
    rcases Nat.lt_or_ge q 2 with hq2 | hq2
    · have : q - 1 = 0 := by omega
      rw [this, mul_zero]
      exact Nat.zero_le _
    · obtain ⟨P, o, hd, hpl, hc, hpos, hn, hO⟩ :=
        exists_isDiagramOfSphere_torusKnot_isPositive hp hq2 h
      have hs := KhovanovB.rasmussenS_of_isPositive o hpl hc hpos
      have hbound := KhovanovB.abs_rasmussenS_le_of_isDiagramOfSphere hd
      rw [hs, hn, hO] at hbound
      have h1 : ((((q - 1) * p : ℕ) : ℤ) - (q : ℤ) + 1) = (((p - 1) * (q - 1) : ℕ) : ℤ) := by
        obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
        obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
        push_cast
        ring
      rw [h1] at hbound
      have h2 := (le_abs_self _).trans hbound
      exact_mod_cast h2
  omega

/-- The slice genus of the trefoil `T(2, 3)` of the three-sphere is one. -/
theorem sliceGenus_torusKnot_two_three (h : Int.gcd 2 3 = 1) :
    sliceGenus (torusKnot 2 3 h) = 1 := by
  have := two_mul_sliceGenus_torusKnot (p := 2) (q := 3) (by norm_num) (by norm_num) h
  norm_num at this
  omega

end Knot
