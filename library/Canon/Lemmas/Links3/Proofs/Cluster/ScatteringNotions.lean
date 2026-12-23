import Canon.Bridge.Proofs.Cluster.ThetaScattering.Factor
import Canon.Lemmas.Cluster.Scattering.LineSum
import Canon.Lemmas.Links3.Cluster.FamilyWalls
import Canon.Lemmas.Links3.Cluster.FamilyWithoutWalls
import Canon.Lemmas.Links3.Cluster.GeneralPoint
import Canon.Lemmas.Links3.Proofs.Cluster.WallCrossing
import Canon.Published3.Cluster.CompatiblePair
import Canon.Published3.Cluster.Scattering
import Canon.Published3.Cluster.TruncatedTorus

/-!
# The notions of the scattering diagram of a seed

The proofs on theta functions use their own names for some notions of scattering diagrams. These
are the official ones. In place of consistent diagrams the proofs use consistent families of wall
functions.

* `Published3.Links.Scattering.isScalarCompatible_iff`: compatible pairs.
* `Published3.Links.Scattering.initialWall_eq`, `isGenericOn_iff`, `isGenericPath_iff`,
  `truncatedTorus_eq`: walls, general points, paths, the quantum torus to an order.
* `Published3.Links.Scattering.isConsistentFamily_iff`: the consistent families are the families of
  the wall functions of consistent diagrams; `exists_isConsistentFamily_zero` shows that the
  Injectivity Assumption is needed.
* `Published3.Links.Scattering.isLineTo_iff`: the lists of bends of quantum broken lines.
-/

namespace Published3.Links.Scattering

open Matrix _root_.Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- Two matrices form a compatible pair with the scalar `d` if they form a compatible pair with `d`
everywhere on the diagonal. -/
theorem isScalarCompatible_iff [DecidableEq ι] (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ) {d : ℤ}
    (hd : 0 < d) : IsScalarCompatible B Λ d ↔
      QuantumSeed.IsCompatiblePair B Λ ∧ ∀ j, QuantumSeed.compatDiagonal B Λ j = d := by
  constructor
  · rintro ⟨-, h, h'⟩
    have hj : ∀ j, QuantumSeed.compatDiagonal B Λ j = d := fun j => (h' j j).trans (if_pos rfl)
    exact ⟨⟨h, fun j => ⟨(hj j).symm ▸ hd, fun i hi => (h' i j).trans (if_neg hi)⟩⟩, hj⟩
  · rintro ⟨⟨h, h'⟩, hj⟩
    refine ⟨hd, h, fun i j => ?_⟩
    split_ifs with hi
    · rw [hi]
      exact hj j
    · exact (h' j).2 i hi

variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- The initial walls are the official ones. -/
theorem initialWall_eq (skew : ∀ i l : ex, B i l = -B l i) (injective : Function.Injective B.mulVec)
    (j : ex) :
    (initialWall skew injective j : Wall B k) = Cluster.initialWall skew injective j :=
  rfl

/-- A point on the hyperplane of a covector is generic on it exactly when it is a general point, and
a point is generic on the covector `0` exactly when it lies on no rational hyperplane. -/
theorem isGenericOn_iff (n : ι → ℤ) (x : ι → ℝ) :
    IsGenericOn n x ↔ intPairing n x = 0 ∧ Cluster.IsGeneral x ∧
      (n = 0 → ∀ c : ι → ℤ, c ≠ 0 → intPairing c x ≠ 0) := by
  constructor
  · exact fun h => ⟨h.1, Cluster.isGeneral_iff.2 ⟨n, h⟩, fun hn c hc h0 =>
      hc ((hn ▸ h : IsGenericOn 0 x).eq_zero h0)⟩
  · rintro ⟨h, hg, h0⟩
    rcases eq_or_ne n 0 with rfl | hn
    · exact isGenericOn_zero (h0 rfl)
    · exact (Cluster.isGeneral_iff_of_eq_zero hn h).1 hg

/-- The generic paths are the official ones. -/
theorem isGenericPath_iff (γ : ℝ → ι → ℝ) : IsGenericPath γ ↔ Cluster.IsGenericPath γ :=
  Cluster.isGenericPath_iff.symm

/-- **Consistent families.** For the fixed data of a seed, a family `F` of series is consistent
exactly when all its series have the constant term `1` and there is a consistent scattering diagram
whose wall functions are given by `F` at the general points of the hyperplanes. -/
theorem isConsistentFamily_iff [DecidableEq ι] (skew : ∀ i l : ex, B i l = -B l i)
    (injective : Function.Injective B.mulVec) (q : kˣ)
    (F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k) :
    IsConsistentFamily B q F ↔ (∀ n x, PowerSeries.constantCoeff (F n x) = 1) ∧
      ∃ 𝔇 : ScatteringDiagram B k, 𝔇.IsQuantumConsistent q ∧ ∀ n : ex →₀ ℕ,
        Finset.univ.gcd n = 1 → ∀ x ∈ wallHyperplane n, Cluster.IsGeneral x → ∀ N j : ℕ,
          j * n.degree ≤ N → PowerSeries.coeff j (F n x) =
            PowerSeries.coeff j (Cluster.wallProductAt 𝔇 N x) := by
  have hgen : ∀ {n : ex →₀ ℕ}, Finset.univ.gcd n = 1 → ∀ {x : ι → ℝ},
      intPairing (wallNormal n) x = 0 → (Cluster.IsGeneral x ↔ IsGenericOn (wallNormal n) x) :=
    fun {_} hn {_} hx =>
      Cluster.isGeneral_iff_of_eq_zero (wallNormal_ne_zero (ne_zero_of_gcd_eq_one hn)) hx
  constructor
  · intro hF
    obtain ⟨𝔇, h𝔇, h⟩ := hF.exists_scatteringDiagram skew injective
    refine ⟨hF.1, 𝔇, h𝔇, fun n hn x hx hg N j hj => ?_⟩
    have hx' := (hgen hn hx).1 hg
    rw [← h n hn x hx', 𝔇.coeff_wallFunctionAt hn hx' hj, WallCrossing.wallProductAt_eq]
  · rintro ⟨h1, 𝔇, h𝔇, h⟩
    refine (𝔇.isConsistentFamily_wallFunctionAt skew h𝔇).of_eq h1 fun n hn x hx => ?_
    ext j
    rw [𝔇.coeff_wallFunctionAt hn hx le_rfl, WallCrossing.wallProductAt_eq]
    exact h n hn x hx.1 ((hgen hn hx.1).2 hx) _ j le_rfl

/-- Without the Injectivity Assumption there are no walls, but there may be consistent families with
other functions than `1`. -/
theorem exists_isConsistentFamily_zero :
    IsEmpty (Wall (0 : Matrix (Fin 1) ↥(Finset.univ : Finset (Fin 1)) ℤ) ℚ) ∧
      IsConsistentFamily (0 : Matrix (Fin 1) ↥(Finset.univ : Finset (Fin 1)) ℤ) (1 : ℚˣ)
        fun _ _ => 1 + PowerSeries.X :=
  ⟨isEmpty_wall_zero, isConsistentFamily_line 0 1 (by simp)⟩

/-- The quantum torus to a finite order is the official one. -/
theorem truncatedTorus_eq (B : Matrix ι ex ℤ) {K : Type*} [Field K] (q : Kˣ) (N : ℕ) :
    RingCat.of (Trunc B q N) = Cluster.truncatedTorus B q N :=
  rfl

/-- **Broken lines.** At a point `Q` on no rational hyperplane the lists of bends of the lines to
`Q` are those of the quantum broken lines with end point `Q`. -/
theorem isLineTo_iff (𝔇 : ScatteringDiagram B k) (q : kˣ) {m₀ : ι → ℤ} (hm : m₀ ≠ 0) {Q : ι → ℝ}
    (hQ : IsGenericOn 0 Q) (l : List (ℝ × k × (ι → ℤ))) :
    IsLineTo 𝔇 q m₀ Q l ↔ ∃! γ : QuantumBrokenLine 𝔇 q m₀ Q, γ.bends = l := by
  constructor
  · intro h
    refine ⟨⟨l, hm, hQ.notMem_support 𝔇, h.1, h.2.1, h.2.2, fun t ht => ?_⟩, rfl, fun γ hγ =>
      ScatteringDiagram.bends_injective hγ⟩
    obtain ⟨_, hn⟩ := h.exists_isGenericOn (hQ.isArrivalPoint _) t ht
    exact hn.notMem_singularLocus 𝔇
  · rintro ⟨γ, rfl, -⟩
    exact ⟨γ.times_increasing, γ.times_neg, γ.bend_rule⟩

end Published3.Links.Scattering
