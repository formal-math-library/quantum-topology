/-
The bidegrees of dotted discs in the cables of the great circle.
-/
import Canon.Lemmas.Lasagna.TwoHandle.CoreSlide.CoreDiscs
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Powers
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.DiscCut
import Canon.Models.StatementNotions.DotSlide.DiscFill
import Canon.Models.StatementNotions.Shapes.StrandDot

/-!
# Bidegrees of dotted discs

A dot on a strand of a cable raises the quantum degree by two in `KhR₂`, and the discs of the
strands have one unit of Euler characteristic each.

## Main results

* `Lasagna.Theory.exists_strandDot_of`: the degree of a dot.
* `FurtherNotions.eulerCharacteristic_discSet`: the discs.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function AlgebraicTopology
open Lasagna

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)} {R : Type} [CommRing R]

attribute [local instance] optionOrder

/-- **A dot on a strand** raises the quantum degree by two. -/
theorem Theory.exists_strandDot_of (A : Theory.{0} R 2) (a : Strand k)
    (x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)) (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    ∃ w, A.strandDot T a x (DirectSum.of (fun q => A.space (cable T k) q) d v) =
      DirectSum.of (fun q => A.space (cable T k) q) (d + (0, 2)) w := by
  obtain ⟨I, hb, hS, h, -, hn⟩ := (Shape.exists_strandDotting T a).choose_spec
  obtain ⟨U, hUc, hUf, hUn⟩ := exists_flatDiscDiagram
  have hI : eulerCharacteristic I.surface.carrier = 0 :=
    (Shape.isBraid_of_hasShape T ⟨1, _, TwistModel.isBraidPath_const⟩ hb
      hS).isBraidDiagram.eulerCharacteristic_eq_zero TwistModel.isBraidPath_const
  have hF := DotSlide.eulerCharacteristic_dotted h hn hUc hUf hUn
  rw [hI] at hF
  rw [strandDot, Theory.dotMap_of]
  have key : ∀ {i j : ℤ × ℤ}, i = j → ∀ y : A.space (cable T k) i,
      ∃ w, DirectSum.of (fun q => A.space (cable T k) q) i y =
        DirectSum.of (fun q => A.space (cable T k) q) j w := by
    rintro i _ rfl y
    exact ⟨y, rfl⟩
  refine key ?_ _
  rw [Surface.degree, Fintype.sum_option, hF]
  ext <;> simp
  ring

end Lasagna

namespace FurtherNotions

variable {c : (Fin 1 → ℕ) × (Fin 1 → ℕ)}

/-- **The discs have one unit of Euler characteristic for each strand.** -/
theorem eulerCharacteristic_discSet (c : (Fin 1 → ℕ) × (Fin 1 → ℕ)) :
    eulerCharacteristic (discSet c) = (Fintype.card (Strand c) : ℤ) := by
  let f : Strand c → ℂ → TubeNeck.Space := fun a z => discMap (z, a.point)
  have hinj : ∀ a b z z', f a z = f b z' → a = b ∧ z = z' := fun a b z z' e => by
    have e' := congrArg discCoord e
    simp only [f, discCoord_discMap, Prod.mk.injEq] at e'
    exact ⟨Strand.point_injective (Subsingleton.elim _ _) e'.2, e'.1⟩
  have hcont : ∀ a, Continuous (f a) := fun a =>
    contDiff_discMap.continuous.comp (by fun_prop)
  set P : Strand c → Set (discSet c) := fun a => Subtype.val ⁻¹' (f a '' closedBall 0 1)
  have hd : ∀ a b x, x ∈ P a → x ∈ P b → a = b := fun a b x ⟨z, _, h1⟩ ⟨z', _, h2⟩ =>
    (hinj a b z z' (h1.trans h2.symm)).1
  have hcov : ⋃ a, P a = univ := eq_univ_of_forall fun x => by
    obtain ⟨a, z, hz, e⟩ := x.2
    exact mem_iUnion.2 ⟨a, z, mem_closedBall_zero_iff.2 hz, e.symm⟩
  have hclosed : ∀ a, IsClosed (P a) := fun a =>
    ((isCompact_closedBall _ _).image (hcont a)).isClosed.preimage continuous_subtype_val
  have hopen : ∀ a, IsOpen (P a) := fun a => by
    have hc : (P a)ᶜ = ⋃ b : {b // b ≠ a}, P b := by
      ext x
      simp only [mem_compl_iff, mem_iUnion]
      constructor
      · intro hx
        obtain ⟨b, hb⟩ := mem_iUnion.1 (hcov.ge (mem_univ x))
        exact ⟨⟨b, fun e => hx (e ▸ hb)⟩, hb⟩
      · rintro ⟨⟨b, hba⟩, hb⟩ ha
        exact hba (hd b a x hb ha)
    rw [← isClosed_compl_iff, hc]
    exact isClosed_iUnion_of_finite fun b => hclosed b
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : ∀ a, ContractibleSpace (P a) := fun a => by
    let g : closedBall (0 : ℂ) 1 → P a := fun z =>
      ⟨⟨f a z, a, z, mem_closedBall_zero_iff.1 z.2, rfl⟩, z, z.2, rfl⟩
    have hbij : Bijective g := by
      refine ⟨fun z z' h => Subtype.ext (hinj a a z z'
        (congrArg (Subtype.val ∘ Subtype.val) h)).2, ?_⟩
      rintro ⟨x, z, hz, he⟩
      exact ⟨⟨z, hz⟩, Subtype.ext (Subtype.ext he)⟩
    have hc : Continuous g :=
      (((hcont a).comp continuous_subtype_val).subtype_mk _).subtype_mk _
    exact (hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hbij)).symm.contractibleSpace
  rw [eulerCharacteristic_eq_of_contractible_cover P P P hopen hopen hopen hd hd hd
    (by rw [hcov, union_self]) (inter_self _)]
  simp

end FurtherNotions

end
