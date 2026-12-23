import Canon.DerivedGeometry.QuasiSmooth.Basic
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.FurtherNotions.DerivedSchemes.DoubledScheme
import Canon.Lemmas.FurtherNotions.DerivedSchemes.ElementsParts
import Canon.Lemmas.FurtherNotions.DerivedSchemes.FiniteSubcover

/-!
# Charts of schemes covered by open sections

An open section of a scheme over `Spec k` gives a chart of its prestack with the ground ring as its
algebra, and sections that cover the scheme cover the prestack.  An example is the disjoint union
of countably many copies of `Spec k`, which over a field is not quasi-compact.

## Main results

* `FurtherTheory.QuasiSmoothSections.sectionChart`: the chart of an open section.
* `FurtherTheory.QuasiSmoothSections.isCoveredByCharts_range`: charts of a cover cover.
* `FurtherTheory.QuasiSmoothSections.manyPoints`: countably many points, with
  `FurtherTheory.QuasiSmoothSections.not_hasFiniteAffineOpenCover_manyPoints`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat
open FurtherNotions

noncomputable section

namespace FurtherTheory.QuasiSmoothSections

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- The points of a scheme on the components of animated algebras. -/
abbrev schemePrestack (X : Over (Spec (CommRingCat.of k))) : Prestack k :=
  elementsPrestack (largeSchemePoints X)

section Chart

variable (i : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)

/-- A section of the scheme gives one of the prestack. -/
abbrev prestackSection : animatedAlgebras k ⟶ (schemePrestack X).points :=
  elementsSection (animatedAlgebras.piZero k) (sectionPoint i) (map_sectionPoint i)

/-- The values of the section lie over their algebras. -/
theorem proj_prestackSection (v : (animatedAlgebras k) _⦋0⦌) :
    (schemePrestack X).proj.app _ ((prestackSection i).app _ v) = v :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (elementsSection_hom (animatedAlgebras.piZero k)
    (sectionPoint i) (map_sectionPoint i)) (op ⦋0⦌)) v

/-- The points at a section are its values. -/
theorem mem_elementsIn_sectionPoint (x : (schemePrestack X).points _⦋0⦌) :
    x ∈ elementsIn (fun R => {sectionPoint i R}) ↔
      (prestackSection i).app _ ((schemePrestack X).proj.app _ x) = x := by
  let r := animatedAlgebras.piZero k
  rw [elementsSection_app]
  refine ⟨fun h => (congrArg _ (show elementAt x = sectionPoint i _ from h).symm).trans
    (eq_elementsOverVertex x).symm, fun h => ?_⟩
  exact elementsOverVertex_injective r _ _ ((eq_elementsOverVertex x).symm.trans h.symm)

variable [Algebra ℚ k] [IsOpenImmersion i.left]

/-- The chart of an open section, with the ground ring as its algebra. -/
def sectionChart : Prestack.AffineChart (schemePrestack X) :=
  ⟨⟨((prestackSection i).app _ ((toAnimated k).app _ (algebraVertex (groundSemifree k))),
      algebraVertex (groundSemifree k)), proj_prestackSection i _⟩,
    elementsIn fun R => {sectionPoint i R}, isZariskiOpen_elementsIn (exists_opens_sectionPoint i),
    _, (isDiscreteLeftFibration_nerveElements _ _).isStronglyInitial_section
      (elementsSection_hom _ _ _) (isStronglyInitial_toAnimated_ground k)
        (mem_elementsIn_sectionPoint i)
        ((mem_elementsIn_sectionPoint i _).2 (congrArg _ (proj_prestackSection i _)))⟩

/-- The chart has the ground ring as its algebra. -/
theorem algebra_sectionChart : (sectionChart i).algebra = groundSemifree k :=
  rfl

omit [IsOpenImmersion i.left] in
/-- The points at the section are pushed forward from its value over the ground ring. -/
theorem nonempty_edge_prestackSection {x : (schemePrestack X).points _⦋0⦌}
    (hx : x ∈ elementsIn (fun R => {sectionPoint i R})) :
    Nonempty (SSet.Edge ((prestackSection i).app _
      ((toAnimated k).app _ (algebraVertex (groundSemifree k)))) x) := by
  obtain ⟨e⟩ := (isStronglyInitial_toAnimated_ground k).nonempty_edge
    ((schemePrestack X).proj.app _ x)
  exact ⟨(mem_elementsIn_sectionPoint i x).1 hx ▸ e.map (prestackSection i)⟩

end Chart

section Cover

variable {ι : Type*} (i : ι → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
  [∀ a, IsOpenImmersion (i a).left] (h : ∀ x : X.left, ∃ a, x ∈ Set.range (i a).left)
include h

/-- When open sections cover a scheme, every point over a field is at one of them. -/
theorem exists_mem_elementsIn (x : (schemePrestack X).points _⦋0⦌)
    (hx : IsField (pointRing (animatedAlgebras.piZero k) (schemePrestack X).proj x)) :
    ∃ a, x ∈ elementsIn (fun R => {sectionPoint (i a) R}) := by
  let R := pointRing (animatedAlgebras.piZero k) (schemePrestack X).proj x
  let := hx.toField
  let f : Spec (CommRingCat.of R) ⟶ X.left := (elementAt x).down.left
  obtain ⟨a, ha⟩ := h (f (IsLocalRing.closedPoint R))
  refine ⟨a, (eq_sectionPoint_iff _ _).2 ?_⟩
  rintro _ ⟨y, rfl⟩
  exact (Subsingleton.elim (α := PrimeSpectrum R) y (IsLocalRing.closedPoint R)) ▸ ha

/-- When open sections cover a scheme, their charts cover its prestack. -/
theorem isCoveredByCharts_range [Algebra ℚ k] :
    (schemePrestack X).IsCoveredByCharts (Set.range fun a => sectionChart (i a)) := fun x hx =>
  let ⟨a, ha⟩ := exists_mem_elementsIn i h x hx
  ⟨_, ⟨a, rfl⟩, nonempty_edge_prestackSection (i a) ha⟩

end Cover

variable (k) in
/-- Countably many points: the disjoint union of copies of `Spec k`. -/
def manyPoints : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Sigma.desc fun _ : ℕ => 𝟙 (Spec (CommRingCat.of k)))

/-- The inclusion of a copy. -/
def copy (n : ℕ) : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ manyPoints k :=
  Over.homMk (Sigma.ι (fun _ : ℕ => Spec (CommRingCat.of k)) n) (Sigma.ι_desc _ _)

instance (n : ℕ) : IsOpenImmersion (copy (k := k) n).left :=
  inferInstanceAs (IsOpenImmersion (Sigma.ι (fun _ : ℕ => Spec (CommRingCat.of k)) n))

/-- The copies cover. -/
theorem exists_mem_range_copy (x : (manyPoints k).left) :
    ∃ n, x ∈ Set.range (copy (k := k) n).left :=
  let ⟨n, y, hy⟩ := (sigmaOpenCover fun _ : ℕ => Spec (CommRingCat.of k)).exists_eq x
  ⟨n, y, hy⟩

/-- Different copies have different points over every nonzero algebra. -/
theorem eq_of_sectionPoint_copy {R : CommAlgCat.{u} k} [Nontrivial R] {m n : ℕ}
    (h : sectionPoint (copy m) R = sectionPoint (copy n) R) : m = n := by
  obtain ⟨q⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  obtain ⟨a, ha⟩ := (eq_sectionPoint_iff (copy m) (sectionPoint (copy m) R)).1 rfl ⟨q, rfl⟩
  obtain ⟨b, hb⟩ := (eq_sectionPoint_iff (copy n) _).1 h ⟨q, rfl⟩
  exact congrArg Sigma.fst ((sigmaι_eq_iff (fun _ : ℕ => Spec (CommRingCat.of k)) m n a b).1
    (ha.trans hb.symm))

/-- Countably many points over a field are not covered by finitely many affine opens. -/
theorem not_hasFiniteAffineOpenCover_manyPoints (hk : IsField k) :
    ¬ HasFiniteAffineOpenCover (animatedAlgebras.piZero k) (schemePrestack (manyPoints k)).proj := by
  intro h
  let P (n : ℕ) : Set ((schemePrestack (manyPoints k)).points _⦋0⦌) :=
    elementsIn fun R => {sectionPoint (copy n) R}
  obtain ⟨V, hV, hfin, hcov⟩ := exists_finite_subcover h (𝒰 := Set.range P)
    (by rintro _ ⟨n, rfl⟩; exact isZariskiOpen_elementsIn (exists_opens_sectionPoint (copy n)))
    fun x hx => (exists_mem_elementsIn copy exists_mem_range_copy x hx).imp' P fun n hn =>
      ⟨⟨n, rfl⟩, hn⟩
  have := hk.nontrivial
  have hmem (m n : ℕ) : (classicalPoint (sectionPoint (copy (k := k) m) (CommAlgCat.of k k))).pt ∈
      P n ↔ m = n := by
    refine (classicalPoint_mem_elementsIn (fun R S f a ha => ?_) _).trans
      ⟨fun h => eq_of_sectionPoint_copy h, ?_⟩
    · obtain rfl : a = _ := ha
      exact map_sectionPoint _ f
    · rintro rfl
      rfl
  refine hfin.not_infinite (Set.infinite_of_injective_forall_mem (f := P) (fun m n h => ?_) fun n => ?_)
  · exact (hmem m n).1 (h ▸ (hmem m m).2 rfl)
  · obtain ⟨U, hU, hn⟩ := hcov (classicalPoint (sectionPoint (copy n) (CommAlgCat.of k k))).pt
      ((CommAlgCat.algEquivOfIso (classicalPoint _).ringIso).toMulEquiv.isField hk)
    obtain ⟨m, rfl⟩ := hV hU
    exact (hmem n m).1 hn ▸ hU

end FurtherTheory.QuasiSmoothSections

end
