/-
Neck cutting for `gl₂` Khovanov–Rozansky homology.
-/
import Canon.Lemmas.BarNatan.MovieMapDegree
import Canon.Lemmas.Lasagna.ShellLaw
import Canon.Lemmas.Lasagna.TwoHandle.KhR.DeathFrames
import Canon.Lemmas.Lasagna.TwoHandle.KhR.DeathHomology
import Canon.Lemmas.Lasagna.TwoHandle.KhR.EmptyUnit
import Canon.Lemmas.Lasagna.UnlinkValues

/-!
# Neck cutting for `gl₂` Khovanov–Rozansky homology

Over a field of characteristic zero the empty link has one class up to scalars, that of the empty
diagram, and the round unknot has two, in the bidegrees `(0, ±1)`.  The death of a circle is
homogeneous, so it kills the lower class; as it is not zero it sends the upper one to a nonzero
multiple of the empty diagram.  The mirrored death in a shell has the values of every cap, so a
multiple of the upper class is a dot.  These facts need the groups of diagrams and the law of shells
alone, so they serve in proofs that a lasagna algebra is one of `KhR₂`.

## Main results

* `Lasagna.Theory.IntegralReading.IsFunctorial.exists_isDot`: the dot.
* `Lasagna.Theory.IsKhRTwo.hasUnlinkValues`: the values of unlinks.
* `Lasagna.Theory.isNeckCutting_of_isKhRTwo`.
-/

open BarNatan CategoryTheory
open scoped Manifold ContDiff DirectSum TensorProduct
open Metric Set

noncomputable section

namespace Lasagna.DeathMovie

/-- A link without components is the vertical mirror of the empty link of the sphere. -/
theorem isVerticalMirror_empty {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hn : n = 0) : IsVerticalMirror emptySphereLink L := by
  subst hn
  exact ⟨Set.ext fun v => ⟨fun h => h.elim, fun ⟨i, _⟩ => i.elim0⟩,
    Set.ext fun v => ⟨fun h => h.elim, fun ⟨i, _⟩ => i.elim0⟩⟩

/-- A link that is the round unknot has the round unknot of the sphere as its vertical mirror. -/
theorem isVerticalMirror_round {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hn : n = 1) (h : HEq L Knot.unknot) : IsVerticalMirror roundUnknot L := by
  subst hn
  obtain rfl := eq_of_heq h
  exact isVerticalMirror_roundUnknot

/-- Every class of the empty record in homological degree `0` has bidegree `(0, 0)`. -/
theorem mem_khRTwoPart_empty (so : StateOrders) (z : khTotal so emptyRecord 0) :
    z ∈ khRTwoPart so emptyRecord (0, 0) := by
  obtain ⟨-, -, hn, hl⟩ := counts_records
  rw [khRTwoPart_of_crossingless so hn, neg_zero]
  obtain ⟨e, he⟩ := exists_linearEquiv_part
    (T := emptyRecord) hn Fin.instLinearOrder (so emptyRecord)
  have hE : IsEmpty (Fin emptyRecord.arcs.loops) := by rw [hl]; infer_instance
  refine (he 0 z).2 fun S _ => ?_
  have hc : S.card = 0 := Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty S)
  omega

/-- The death kills the classes of the circle of bidegree `(0, -1)`. -/
theorem deathMap_eq_zero (so : StateOrders) {b : khTotal so circleRecord 0}
    (hb : b ∈ khRTwoPart so circleRecord (0, -1)) :
    (deathMovie.homologyMap khFunctor so 0).hom b = 0 := by
  obtain ⟨hn, -, hn', -⟩ := counts_records
  rw [khRTwoPart_of_crossingless so hn] at hb
  have h := Movie.khovanovHomologyPart_map_le so deathMovie 0 (-(-1)) ⟨b, hb, rfl⟩
  have e : khRTwoPart so emptyRecord (0, -2) = ⊥ := khRTwoPart_empty_eq_bot so (by decide)
  rw [khRTwoPart_of_crossingless so hn'] at e
  exact (Submodule.mem_bot ℤ).1 (e.le h)

end Lasagna.DeathMovie

namespace Lasagna.Theory

open DeathMovie

variable {k : Type} [Field k]

/-- If the group `P` has one generator, every vector of `P ⊗ k` that is not zero spans it. -/
theorem exists_smul_eq_of_span_singleton {M V : Type} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup V] [Module k V] {P : Submodule ℤ M} {g : M} (hP : P = Submodule.span ℤ {g})
    (e : V ≃ₗ[k] P.baseChange k) {z : V} (hz : z ≠ 0) (y : V) : ∃ c : k, c • z = y := by
  have hspan : P.baseChange k = Submodule.span k {(1 : k) ⊗ₜ[ℤ] g} := by
    rw [hP, Submodule.baseChange_span, Set.image_singleton]
    rfl
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hspan.le (e y).2)
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (hspan.le (e z).2)
  have hs0 : s ≠ 0 := fun h => hz (e.map_eq_zero_iff.1 (Subtype.ext (by
    rw [← hs, h, zero_smul]
    rfl)))
  refine ⟨r / s, e.injective (Subtype.ext ?_)⟩
  rw [map_smul, SetLike.val_smul, ← hs, ← hr, smul_smul, div_mul_cancel₀ _ hs0]

variable {A : Theory.{0} k 2} {so : StateOrders}

namespace IntegralReading

section

variable (e : A.IntegralReading so)

include e

/-- The empty link has classes in the bidegree `(0, 0)` only. -/
theorem eq_zero_of_empty (p : ℤ × ℤ) (y : A.space emptySphereLink p) (hp : p ≠ (0, 0)) :
    y = 0 := by
  obtain ⟨F, G, S, -, hG, -, -, hGn, -, -⟩ := exists_frames
  let eG := e emptyRecord G hG emptySphereLink (isVerticalMirror_empty G.link hGn) p
  have hb : (khRTwoPart so emptyRecord p).baseChange k = ⊥ := by
    rw [khRTwoPart_empty_eq_bot so hp, Submodule.baseChange_bot]
  exact eG.map_eq_zero_iff.1 (Subtype.ext ((Submodule.mem_bot k).1 (hb.le (eG y).2)))

/-- The unknot has classes in the bidegrees `(0, ±1)` only. -/
theorem eq_zero_of_unknot (p : ℤ × ℤ) (y : A.space roundUnknot p) (hp : p ≠ (0, 1))
    (hp' : p ≠ (0, -1)) : y = 0 := by
  obtain ⟨F, G, S, hF, -, hFn, hFl, -, -, -⟩ := exists_frames
  let eF := e circleRecord F hF roundUnknot (isVerticalMirror_round F.link hFn hFl) p
  have hb : (khRTwoPart so circleRecord p).baseChange k = ⊥ := by
    rw [khRTwoPart_circle_eq_bot so hp hp', Submodule.baseChange_bot]
  exact eF.map_eq_zero_iff.1 (Subtype.ext ((Submodule.mem_bot k).1 (hb.le (eF y).2)))

/-- In every bidegree a class of the unknot that is not zero spans. -/
theorem exists_smul_eq_of_unknot (p : ℤ × ℤ) (z y : A.space roundUnknot p) (hz : z ≠ 0) :
    ∃ c : k, c • z = y := by
  obtain ⟨F, G, S, hF, -, hFn, hFl, -, -, -⟩ := exists_frames
  let eF := e circleRecord F hF roundUnknot (isVerticalMirror_round F.link hFn hFl) p
  obtain ⟨a, b, ha, hb, -⟩ := exists_generators so
  by_cases hp : p = (0, 1)
  · subst hp
    exact exists_smul_eq_of_span_singleton ha eF hz y
  by_cases hp' : p = (0, -1)
  · subst hp'
    exact exists_smul_eq_of_span_singleton hb eF hz y
  exact (hz (e.eq_zero_of_unknot p z hp hp')).elim

variable [CharZero k]

/-- The empty diagram is not zero. -/
theorem unitClass_ne_zero : A.unitClass ≠ 0 := by
  obtain ⟨F, G, S, -, hG, -, -, hGn, -, -⟩ := exists_frames
  let eG := e emptyRecord G hG emptySphereLink (isVerticalMirror_empty G.link hGn)
  obtain ⟨e₀⟩ := nonempty_khTotal_empty so
  have hz : e₀.symm 1 ≠ 0 := fun h => one_ne_zero (e₀.symm.map_eq_zero_iff.1 h)
  exact A.unitClass_ne_zero (p := ((0, 0) : ℤ × ℤ))
    (x := (eG (0, 0)).symm ⟨(1 : k) ⊗ₜ[ℤ] e₀.symm 1,
      Submodule.tmul_mem_baseChange_of_mem 1 (mem_khRTwoPart_empty so _)⟩) fun h =>
    one_tmul_ne_zero so k hz (congrArg Subtype.val ((eG (0, 0)).symm.map_eq_zero_iff.1 h))

/-- The classes of the empty link are multiples of that of the empty diagram. -/
theorem unitSpans : A.UnitSpans := by
  intro p y
  by_cases hp : p = (0, 0)
  · subst hp
    obtain ⟨F, G, S, -, hG, -, -, hGn, -, -⟩ := exists_frames
    let eG := e emptyRecord G hG emptySphereLink (isVerticalMirror_empty G.link hGn) (0, 0)
    obtain ⟨e₀⟩ := nonempty_khTotal_empty so
    have hP : khRTwoPart so emptyRecord (0, 0) = Submodule.span ℤ {e₀.symm 1} :=
      le_antisymm (fun z _ => Submodule.mem_span_singleton.2 ⟨e₀ z, by
        simpa using (e₀.symm.map_smul (e₀ z) 1).symm⟩)
        fun z _ => mem_khRTwoPart_empty so z
    have key : ∀ (q : ℤ × ℤ) (u : A.space emptySphereLink q),
        DirectSum.of (fun q => A.space emptySphereLink q) q u = A.unitClass →
          ∃ c : k, DirectSum.of (fun q => A.space emptySphereLink q) (0, 0) y =
            c • A.unitClass := by
      intro q u hu
      have hu0 : u ≠ 0 := fun h => e.unitClass_ne_zero (by rw [← hu, h, map_zero])
      obtain rfl : q = (0, 0) := not_not.1 fun h => hu0 (e.eq_zero_of_empty q u h)
      obtain ⟨c, rfl⟩ := exists_smul_eq_of_span_singleton hP eG hu0 y
      exact ⟨c, by simp only [← hu, ← DirectSum.lof_eq_of k, map_smul]⟩
    exact key _ _ rfl
  · exact ⟨0, by rw [zero_smul, e.eq_zero_of_empty p y hp, map_zero]⟩

end

variable [CharZero k]

/-- **There is a dot.**  The death of the unknot in a shell kills the lower class of the unknot and
is not zero, so a multiple of the upper class goes to the empty diagram. -/
theorem IsFunctorial.exists_isDot {e : A.IntegralReading so} (he : e.IsFunctorial) :
    ∃ x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1), A.IsDot x := by
  obtain ⟨F, G, S, hF, hG, hFn, hFl, hGn, hS, hrep⟩ := exists_frames
  have hK := isVerticalMirror_round F.link hFn hFl
  have hK' := isVerticalMirror_empty G.link hGn
  let eF : ∀ p, A.space roundUnknot p ≃ₗ[k] (khRTwoPart so circleRecord p).baseChange k :=
    e circleRecord F hF roundUnknot hK
  obtain ⟨D, ⟨hD₁, hD₂⟩, hDcap⟩ := exists_deathShell e.unitSpans
  have hshell : D.IsShellOf S := ⟨hD₁, by rw [hD₂, hS, Knot.LinkCobordism.reverse_surface]⟩
  have hiso : S.IsotopicB S := ⟨fun _ => Diffeomorph.refl _ _ ∞, contDiff_snd, fun _ => rfl,
    fun _ _ _ => rfl, Set.image_id _, fun _ _ h => h⟩
  obtain ⟨s, hs, hval⟩ := he circleRecord emptyRecord F G hF hG roundUnknot emptySphereLink hK hK'
    S S deathMovie [] D ⟨[], rfl, rfl, by simp⟩ hrep hiso hshell
  obtain ⟨a, b, ha, hb, hab⟩ := exists_generators so
  have hfa : (deathMovie.homologyMap khFunctor so 0).hom a ≠ 0 :=
    hab.resolve_right fun h => h (deathMap_eq_zero so (hb ▸ Submodule.mem_span_singleton_self b))
  let x₁ : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1) :=
    (eF _).symm ⟨(1 : k) ⊗ₜ[ℤ] a, Submodule.tmul_mem_baseChange_of_mem 1
      (show a ∈ khRTwoPart so circleRecord (0, ((2 : ℕ) : ℤ) - 1) from
        ha ▸ Submodule.mem_span_singleton_self a)⟩
  let u := A.evaluate D (fun _ => (0, ((2 : ℕ) : ℤ) - 1)) fun _ => x₁
  have hu : u ≠ 0 := by
    intro h
    have h' := hval (0, ((2 : ℕ) : ℤ) - 1) x₁
    rw [show A.evaluate D (fun _ => (0, ((2 : ℕ) : ℤ) - 1)) (fun _ => x₁) = 0 from h, map_zero,
      ZeroMemClass.coe_zero, map_zero] at h'
    have h'' : (deathMovie.homologyMap khFunctor so 0).hom.baseChange k
        (eF (0, ((2 : ℕ) : ℤ) - 1) x₁).val = 0 := by
      refine (map_eq_zero_iff _
        (DirectSum.of_injective (β := fun h => k ⊗[ℤ] khTotal so emptyRecord h) _)).1 ?_
      rw [← DirectSum.lof_eq_of k]
      rcases hs with rfl | rfl
      · rw [one_smul] at h'
        exact h'.symm
      · exact neg_eq_zero.1 ((neg_one_smul k _).symm.trans h'.symm)
    rw [LinearEquiv.apply_symm_apply] at h''
    exact one_tmul_ne_zero so k hfa (by rwa [LinearMap.baseChange_tmul] at h'')
  obtain ⟨c, hc⟩ := e.unitSpans (D.surface.degree 2 fun _ : Unit => (0, ((2 : ℕ) : ℤ) - 1)) u
  have hc0 : c ≠ 0 := fun h => hu ((map_eq_zero_iff _
    (DirectSum.of_injective (β := fun q => A.space emptySphereLink q) _)).1
      (by rw [hc, h, zero_smul]))
  obtain ⟨E, hE, -⟩ := CapDiagram.exists_cap
  refine ⟨c⁻¹ • x₁, isDot_of_evaluate e.unitSpans (E := E) hE ?_⟩
  rw [← hDcap E hE]
  have hlin := (A.evaluate D fun _ => (0, ((2 : ℕ) : ℤ) - 1)).map_smul_univ
    (fun _ => c⁻¹) fun _ => x₁
  rw [Fintype.prod_unique] at hlin
  rw [hlin, ← DirectSum.lof_eq_of k, map_smul, DirectSum.lof_eq_of]
  rw [show DirectSum.of (fun q => A.space emptySphereLink q) _ u = c • A.unitClass from hc,
    smul_smul, inv_mul_cancel₀ hc0, one_smul]

end IntegralReading

variable [CharZero k]

/-- `KhR₂` by integral Khovanov homology, for some orders of the states of diagrams. -/
theorem IsKhRTwo.exists_integralReading (hA : A.IsKhRTwo) :
    ∃ (so : StateOrders) (e : A.IntegralReading so), e.IsFunctorial := by
  classical
  exact ⟨fun Z => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _), hA.shellLaw _⟩

/-- **`gl₂` Khovanov–Rozansky homology over a field of characteristic zero has the values of
unlinks.** -/
theorem IsKhRTwo.hasUnlinkValues (hA : A.IsKhRTwo) : A.HasUnlinkValues := by
  obtain ⟨_, e, he⟩ := hA.exists_integralReading
  exact ⟨e.unitClass_ne_zero, e.unitSpans, e.eq_zero_of_empty, he.exists_isDot, e.eq_zero_of_unknot,
    e.exists_smul_eq_of_unknot, hA.bijective_totalEvaluate⟩

/-- The empty diagram is not zero in `KhR₂`. -/
theorem unitClass_ne_zero_of_isKhRTwo (hA : A.IsKhRTwo) : A.unitClass ≠ 0 :=
  hA.hasUnlinkValues.unitClass_ne_zero

/-- The unit, the dot and the vanishing in the negative degrees of `KhR₂`. -/
theorem exists_isDot_and_spans_of_isKhRTwo (hA : A.IsKhRTwo) :
    (∃ x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1), A.IsDot x ∧
      ∀ (p : ℤ × ℤ) (y : A.space roundUnknot p), (p.1 = 0 ∧ p.2 < ((2 : ℕ) : ℤ) - 1) ∨
        ∃ c : k, DirectSum.of (fun q => A.space roundUnknot q) p y =
          c • DirectSum.of (fun q => A.space roundUnknot q) (0, ((2 : ℕ) : ℤ) - 1) x) ∧
    ∀ (p : ℤ × ℤ) (y : A.space emptySphereLink p), p ≠ (0, 0) → y = 0 :=
  ⟨hA.hasUnlinkValues.exists_isDot_and_spans, hA.hasUnlinkValues.eq_zero_of_empty⟩

/-- `KhR₂` has a dot. -/
theorem exists_isDot_of_isKhRTwo (hA : A.IsKhRTwo) :
    ∃ x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1), A.IsDot x :=
  hA.hasUnlinkValues.exists_isDot

/-- **`gl₂` Khovanov–Rozansky homology over a field of characteristic zero has the properties
that the two-handle formula uses.** -/
theorem isNeckCutting_of_isKhRTwo (hA : A.IsKhRTwo) : A.IsNeckCutting :=
  hA.hasUnlinkValues.isNeckCutting

end Lasagna.Theory

end
