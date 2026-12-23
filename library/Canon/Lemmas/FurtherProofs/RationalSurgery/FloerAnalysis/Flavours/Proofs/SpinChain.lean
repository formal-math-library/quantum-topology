/-
The hat and plus homology of a part of the generators along a chain of moves.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.DegreePassing
import Canon.Lemmas.FloerAnalysis.Flavours.SpinBlocks
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.PlusRelation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.PlusSquare

/-!
# The homology of a Spin^c structure along moves

For a diagram with one basepoint and a set of generators, the complexes of hat and `+` on the set
are given by the counts between its members.  Two diagrams with sets are plus equivalent on them
when at regular paths of any data these counts are equivalent up to every multiplicity by maps
that pass the relative degrees.  Moves
whose maps respect the sets give this relation, it passes along chains, and where the squares on
the sets vanish it gives isomorphic hat and plus homologies of the sets.  For the generators of a
Spin^c structure this is the invariance of the homology of that structure (Ozsváth and Szabó,
Theorem 1.1).

## Main definitions

* `FloerAnalysis.FlavourLevels.setCount D m J S`: the counts between the generators in `S`.
* `FloerAnalysis.FlavourLevels.IsClassClosed D S`: classes of discs join `S` only with `S`.
* `FloerAnalysis.FlavourLevels.ArePlusEquivalentOn D S D' S'`: equivalence at all regular paths.
* `FloerAnalysis.FlavourLevels.HasSquareZeroOn D S`: generic paths square to zero on `S`.

## Main results

* `FloerAnalysis.FlavourLevels.exists_isEquivUpTo_setCount`: maps that respect closed sets.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels

open _root_.FloerAnalysis _root_.FloerAnalysis.FlavourLevels
open FurtherProofs.RationalSurgery

variable {D D' D'' : PointedDiagram} {S : Set D.Generator} {S' : Set D'.Generator}
  {S'' : Set D''.Generator}

/-- The count of the discs of index one between two generators of `S` at a drop of levels. -/
@[reducible] def setCount (D : PointedDiagram) (m : Fin D.k) (J : PlusPath D) (S : Set D.Generator)
    (x y : S) (n : ℤ) : ZMod 2 :=
  DiscLevels.count D.lower D.upper (D.w m) J x.1 y.1 n

/-- The counts vanish for negative drops. -/
theorem setCount_of_neg (m : Fin D.k) (J : PlusPath D) (S : Set D.Generator) :
    ∀ x y n, n < 0 → setCount D m J S x y n = 0 :=
  fun x y _ hn => DiscLevels.count_of_neg x.1 y.1 hn

/-- A class of discs joins a generator of the set only with one of the set, and a generator
outside only with one outside. -/
def IsClassClosed (D : PointedDiagram) (S : Set D.Generator) : Prop :=
  ∀ x y : D.Generator, Nonempty (Degeneration.Cls D.lower D.upper x y) → (x ∈ S ↔ y ∈ S)

/-- A count that is not zero has a class. -/
theorem nonempty_cls_of_count_ne_zero {x y : D.Generator} {p : D.Surface} {J : PlusPath D} {n : ℤ}
    (h : DiscLevels.count D.lower D.upper p J x y n ≠ 0) :
    Nonempty (Degeneration.Cls D.lower D.upper x y) := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  refine h ?_
  rw [DiscLevels.count, levelCount]
  split_ifs
  · rfl
  · exact @finsum_of_isEmpty _ _ _ hemp _

/-- The counts respect a set that is closed under classes. -/
theorem IsClassClosed.respectsBlock (hS : IsClassClosed D S) (m : Fin D.k) (J : PlusPath D) :
    RespectsBlock (plusCount D m J) (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' S) :=
  fun x y _ h => hS x.1 y.1 (nonempty_cls_of_count_ne_zero h)

/-- At regular paths of any data the counts on the sets are equivalent up to every
multiplicity by maps that pass degrees. -/
def ArePlusEquivalentOn (D : PointedDiagram) (S : Set D.Generator) (D' : PointedDiagram)
    (S' : Set D'.Generator) : Prop :=
  ∀ (A : AnalyticData D) (A' : AnalyticData D') (J : PlusPath D) (J' : PlusPath D'),
    IsPlusRegular A J → IsPlusRegular A' J' → ∀ (m : Fin D.k) (m' : Fin D'.k) (N : ℕ),
      AreDegreeEquivalentUpTo N (setDegree D S) (setDegree D' S') (setCount D m J S)
        (setCount D' m' J' S')

/-- The relation is symmetric. -/
theorem ArePlusEquivalentOn.symm (h : ArePlusEquivalentOn D S D' S') :
    ArePlusEquivalentOn D' S' D S :=
  fun A' A J' J hJ' hJ m' m N => (h A A' J J' hJ hJ' m m' N).symm

/-- The relation is transitive. -/
theorem ArePlusEquivalentOn.trans (hk : 0 < D'.k) (h : ArePlusEquivalentOn D S D' S')
    (h' : ArePlusEquivalentOn D' S' D'' S'') : ArePlusEquivalentOn D S D'' S'' := by
  intro A A'' J J'' hJ hJ'' m m'' N
  have := D.finite_generator
  have := D'.finite_generator
  have := D''.finite_generator
  obtain ⟨A'⟩ := Diag.nonempty_analyticData D'
  obtain ⟨J', hJ'⟩ := exists_isPlusRegular A'
  exact (h A A' J J' hJ hJ' m ⟨0, hk⟩ N).trans (h' A' A'' J' J'' hJ' hJ'' ⟨0, hk⟩ m'' N)
    (setCount_of_neg m J S) (setCount_of_neg _ J' S') (setCount_of_neg m'' J'' S'')

/-- An equivalence of the counts on all generators that respects two closed sets is one on the
sets, and passes degrees there if it does. -/
theorem exists_isEquivUpTo_setCount (hS : IsClassClosed D S) (hS' : IsClassClosed D' S')
    {N : ℕ} {m : Fin D.k} {m' : Fin D'.k} {J : PlusPath D} {J' : PlusPath D'}
    {f : ↥(univ : Set D.Generator) → ↥(univ : Set D'.Generator) → ℤ → ZMod 2}
    (hf : RespectsBlock f (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' S'))
    (hd : PassesDegrees (setDegree D univ) (setDegree D' univ) f)
    (h : IsEquivUpTo N (plusCount D m J) (plusCount D' m' J') f) :
    ∃ g, IsEquivUpTo N (setCount D m J S) (setCount D' m' J' S') g ∧
      PassesDegrees (setDegree D S) (setDegree D' S') g := by
  have := D.finite_generator
  have := D'.finite_generator
  let ε : ∀ (E : PointedDiagram) (V : Set E.Generator),
      V ≃ ↥(Subtype.val ⁻¹' V : Set ↥(univ : Set E.Generator)) := fun E V =>
    ⟨fun x => ⟨⟨x.1, trivial⟩, x.2⟩, fun x => ⟨x.1.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hR := h.restrict (plusCount_of_neg m J) (plusCount_of_neg m' J') (hS.respectsBlock m J)
    (hS'.respectsBlock m' J') hf
  let deg : ∀ (E : PointedDiagram) (V : Set E.Generator),
      ↥(Subtype.val ⁻¹' V : Set ↥(univ : Set E.Generator)) →
        ↥(Subtype.val ⁻¹' V : Set ↥(univ : Set E.Generator)) → ℤ → Prop :=
    fun E V x y => setDegree E univ x.1 y.1
  have hl : ∀ E V, PassesDegrees (setDegree E V) (deg E V) (mapCoeff (ZMod 2) (ε E V)) :=
    fun E V => passesDegrees_mapCoeff fun _ _ _ => Iff.rfl
  have hr : ∀ E V, PassesDegrees (deg E V) (setDegree E V) (mapCoeff (ZMod 2) (ε E V).symm) :=
    fun E V => passesDegrees_mapCoeff fun _ _ _ => Iff.rfl
  have hmid : PassesDegrees (deg D S) (deg D' S')
      (restrictCoeff f (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' S')) :=
    fun x y n x' y' n' => hd x.1 y.1 n x'.1 y'.1 n'
  exact ⟨_, ((isEquivUpTo_mapCoeff (ε D S) fun _ _ _ _ _ => rfl).comp hR (setCount_of_neg m J S)
    (fun x y => plusCount_of_neg m J x.1 y.1) fun x y => plusCount_of_neg m' J' x.1 y.1).comp
    (isEquivUpTo_mapCoeff (c' := setCount D' m' J' S') (ε D' S').symm fun _ _ _ _ _ => rfl)
    (setCount_of_neg m J S) (fun x y => plusCount_of_neg m' J' x.1 y.1)
    (setCount_of_neg m' J' S'),
    ((hl D S).convolve hmid).convolve (hr D' S')⟩

/-- At a generic path of any data the differential of `+` on the set squares to zero. -/
def HasSquareZeroOn (D : PointedDiagram) (S : Set D.Generator) : Prop :=
  ∀ (A : AnalyticData D) (m : Fin D.k), A.HoldsForGenericPath fun J =>
    ∀ v, levelMap (setCount D m J S) Flavour.plus.levels
      (levelMap (setCount D m J S) Flavour.plus.levels v) = 0

/-- On an admissible diagram the square vanishes on every set closed under classes, given the
inputs for the vanishing of the parities. -/
theorem hasSquareZeroOn_of_isAdmissible (I : MinusParity.SystemInputs) (hk : D.k = 1)
    (hD : D.IsAdmissible) (hS : IsClassClosed D S) : HasSquareZeroOn D S := by
  intro A m
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have := D.finite_generator
  have hp : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨G, hG, hd, hGJ⟩ := A.holdsForGenericPath_isMinusRegular (p := 3) (by norm_num) hp
  refine ⟨G, hG, hd, fun J hJ v => ?_⟩
  obtain ⟨hpath, hreg⟩ := hGJ J hJ
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have hu := A.levelInputs_univ (by norm_num) hp hpath hreg hk m hw hD
    fun x => MinusParity.parity_eq_zero I D hk A hpath hreg x
  have h : DiscLevels.Inputs D.lower D.upper (D.w m) J.1 S :=
    { off := hu.off
      finite := fun x _ y _ n => hu.finite x trivial y trivial n
      nonneg := hu.nonneg
      even := hu.even
      parity_eq_zero := fun x _ => hu.parity_eq_zero x trivial
      closed := fun x y hx hc => (hS x y hc).1 hx }
  exact levelMap_plus_sq_eq_zero (setCount_of_neg m J.1 S) (fun x y n =>
    h.convolve_eq_zero D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x y n) v

end FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels
