/-
The deformed cube of a planar code under relabellings and the first two Reidemeister moves.
-/
import Canon.Lemmas.Khovanov.DeformedMoves
import Canon.Lemmas.Khovanov.MergeSplit
import Canon.Lemmas.Khovanov.MoveCubes
import Canon.Lemmas.Khovanov.IsoInvariance

/-!
# Deformed cubes of planar codes under moves

The cube of resolutions of a planar code, deformed by numbers at its crossings, up to filtered
homotopy equivalence for the filtration by minus the degree.  A curl and a bigon may be removed,
whatever the numbers at their crossings, as soon as the deformed matrix of the larger code squares
to zero, and a code may be relabelled.

## Main results

* `KhovanovB.filteredHomotopyEquiv_deformed_of_curl`: curls.
* `KhovanovB.filteredHomotopyEquiv_deformed_of_bigon`: bigons.
* `KhovanovB.filteredHomotopyEquiv_deformed_of_isIsoVia`: relabellings.
-/

namespace KhovanovB

open FilteredComplex Diagram Diagram.PD CubeCommutes CubeFace ReidemeisterII

variable {R : Type*} [CommRing R] {D D' : PD}

/-- **The deformed cube of a code with a curl.**  Let `D` be the planar code `D'` with the
crossing of a curl at the dart `d` erased, with the same numbers at the common crossings.  The
deformed cubes are filtered homotopy equivalent, the degrees of `D'` being shifted by `2` if `d`
lies on the over strand and by `-1` otherwise. -/
theorem filteredHomotopyEquiv_deformed_of_curl (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    {d : D'.Dart} (hd : D'.edge d = D'.rot d) {f : D.Crossing → D'.Crossing}
    {r : D.Crossing → ZMod 4} (h : D'.ErasesVia [d.1] D f r) (a : D.Crossing → R)
    (a' : D'.Crossing → R) (ha : ∀ c, a' (f c) = a c)
    (hsq : deformedMatrix D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) a' *
      deformedMatrix D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) a' = 0)
    (k : ℤ) :
    FilteredHomotopyEquiv
      (deformedMatrix D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2))
        a').vecMulLinear
      (degreeFiltration (Pi.basisFun R (Σ s : D'.State, D'.Circle s → Bool))
        fun x => k + (if D'.isOver d then 2 else -1) - CubeDegree.qDegree x)
      (deformedMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
        a).vecMulLinear
      (degreeFiltration (Pi.basisFun R (Σ s : D.State, D.Circle s → Bool))
        fun x => k - CubeDegree.qDegree x) := by
  obtain ⟨ext, φ, Z, hC⟩ := exists_isCurl_of_erasesVia hd h
  exact hC.filteredHomotopyEquiv (isMergeSplit_of_isPlanar hD) (isMergeSplit_of_isPlanar hD')
    D'.circleOf_surjective a a' ha hsq k

/-- **The deformed cube of a code with a bigon.**  Let `D` be the planar code `D'` with the two
crossings of a bigon erased, with the same numbers at the common crossings.  The deformed cubes
are filtered homotopy equivalent, the degrees of `D'` being shifted by `1`. -/
theorem filteredHomotopyEquiv_deformed_of_bigon (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    {a b : D'.Dart} (hne : a.1 ≠ b.1) (hab : D'.edge (D'.rot a) = b)
    (hba : D'.edge (D'.rot b) = a) (hov : D'.isOver a ≠ D'.isOver b)
    {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}
    (h : D'.ErasesVia [a.1, b.1] D f r) (w : D.Crossing → R) (w' : D'.Crossing → R)
    (hw : ∀ c, w' (f c) = w c)
    (hsq : deformedMatrix D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) w' *
      deformedMatrix D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) w' = 0)
    (k : ℤ) :
    FilteredHomotopyEquiv
      (deformedMatrix D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2))
        w').vecMulLinear
      (degreeFiltration (Pi.basisFun R (Σ s : D'.State, D'.Circle s → Bool))
        fun x => k + 1 - CubeDegree.qDegree x)
      (deformedMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
        w).vecMulLinear
      (degreeFiltration (Pi.basisFun R (Σ s : D.State, D.Circle s → Bool))
        fun x => k - CubeDegree.qDegree x) := by
  obtain ⟨rep, hrep⟩ := h.exists_closed_representatives
    (List.nodup_cons.2 ⟨by simpa using hne, List.nodup_singleton b.1⟩)
  obtain ⟨a', b', W, A, B, ext, φ, hB, hF, hFa, hFb, hcases, -⟩ :=
    exists_isBigon_face_of_erasesVia hD' hne hab hba hov h rep hrep
  exact filteredHomotopyEquiv_of_isBigon hB hF hFa hFb hcases (isMergeSplit_of_isPlanar hD)
    (isMergeSplit_of_isPlanar hD') w w' hw hsq k

/-- **The deformed cube of a relabelled code.**  The deformed cubes of a planar code and of a
relabelling of it, with the same numbers at corresponding crossings, are filtered homotopy
equivalent. -/
theorem filteredHomotopyEquiv_deformed_of_isIsoVia (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4} (h : D.IsIsoVia D' e r)
    (a : D.Crossing → R) (a' : D'.Crossing → R) (ha : ∀ c, a' (e c) = a c) (k : ℤ) :
    FilteredHomotopyEquiv
      (deformedMatrix D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2))
        a').vecMulLinear
      (degreeFiltration (Pi.basisFun R (Σ s : D'.State, D'.Circle s → Bool))
        fun x => k - CubeDegree.qDegree x)
      (deformedMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
        a).vecMulLinear
      (degreeFiltration (Pi.basisFun R (Σ s : D.State, D.Circle s → Bool))
        fun x => k - CubeDegree.qDegree x) := by
  classical
  have hMS : ∀ (s s' : D.State) (c : D.Crossing), s c = false → s' = Function.update s c true →
      MergeOrSplit (D.circleOf s) (D.circleOf s') (D.edgeOf (c, 0)) (D.edgeOf (c, 2)) :=
    fun s s' c hc hs => hs ▸ isMergeSplit_of_isPlanar hD s c hc
  have hMS' : ∀ (s s' : D'.State) (c : D'.Crossing), s c = false →
      s' = Function.update s c true →
      MergeOrSplit (D'.circleOf s) (D'.circleOf s') (D'.edgeOf (c, 0)) (D'.edgeOf (c, 2)) :=
    fun s s' c hc hs => hs ▸ isMergeSplit_of_isPlanar hD' s c hc
  have hinc : ∀ x y : Σ s : D.State, D.Circle s → Bool,
      CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2))
          CubeCommutes.mulCoeff CubeCommutes.comulCoeff (PlanarCube.isoEquiv h x)
          (PlanarCube.isoEquiv h y) =
        CubeRelabel.reorderSign e x.1 * CubeRelabel.reorderSign e y.1 *
          CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
            (fun c => D.edgeOf (c, 2))
            CubeCommutes.mulCoeff CubeCommutes.comulCoeff x y := fun x y =>
    CubeRelabel.cubeIncidence_enhancedEquiv D.circleOf_surjective D'.circleOf_surjective
      h.edgeMap_surjective h.circleOf_edgeMap_eq_iff (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2))
      CubeCommutes.mulCoeff CubeCommutes.comulCoeff CubeRelabel.mulCoeff_comm
      CubeRelabel.comulCoeff_comm (fun s c => h.circleOf_marked_cases s c)
      (fun s c hs hne => by
        rcases hD.circleOf_merge_or_split s c hs with ⟨-, h2, -⟩ | ⟨h1, -, -⟩
        · exact h2
        · exact absurd h1 hne)
      x y
  have hflip : ∀ x : Σ s : D.State, D.Circle s → Bool,
      flipLabels (PlanarCube.isoEquiv h x) = PlanarCube.isoEquiv h (flipLabels x) := fun _ => rfl
  have hsum : ∀ x y : Σ s : D.State, D.Circle s → Bool,
      (∑ c ∈ Finset.univ.filter
          fun c => (PlanarCube.isoEquiv h x).1 c ≠ (PlanarCube.isoEquiv h y).1 c, a' c) =
        ∑ c ∈ Finset.univ.filter fun c => x.1 c ≠ y.1 c, a c := fun x y => by
    have hst : ∀ (z : Σ s : D.State, D.Circle s → Bool) (c : D.Crossing),
        (PlanarCube.isoEquiv h z).1 (e c) = z.1 c := fun z c => by
      show CubeRelabel.relabelState e z.1 (e c) = z.1 c
      simp [CubeRelabel.relabelState]
    refine (Finset.sum_equiv e (fun c => ?_) fun c _ => (ha c).symm).symm
    simp [hst]
  have hρ : ∀ s : D.State,
      (CubeRelabel.reorderSign e s : R) * (CubeRelabel.reorderSign e s : R) = 1 := fun s => by
    rw [← Int.cast_mul, CubeRelabel.reorderSign_mul_self, Int.cast_one]
  have key := filteredHomotopyEquiv_reindex
    (deformedMatrix D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) a')
    (deformedMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) a)
    (PlanarCube.isoEquiv h)
    (fun x => Units.mkOfMulEqOne (CubeRelabel.reorderSign e x.1 : R)
      (CubeRelabel.reorderSign e x.1 : R) (hρ x.1))
    (fun x y => by
      rw [deformedMatrix_eq_add hMS', deformedMatrix_eq_add hMS, hflip, hflip, hinc, hinc, hsum]
      simp only [flipLabels_fst, Units.val_mkOfMulEqOne]
      push_cast
      linear_combination
        (CubeRelabel.reorderSign e y.1 : R) *
          ((CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
            (fun c => D.edgeOf (c, 2))
              CubeCommutes.mulCoeff CubeCommutes.comulCoeff x y : R) +
            (∑ c ∈ Finset.univ.filter fun c => x.1 c ≠ y.1 c, a c) *
              (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
                (fun c => D.edgeOf (c, 2))
                CubeCommutes.mulCoeff CubeCommutes.comulCoeff (flipLabels y) (flipLabels x) : R)) *
          hρ x.1)
    (fun x => k - CubeDegree.qDegree x)
  simpa only [PlanarCube.qDegree_isoEquiv] using key

end KhovanovB
