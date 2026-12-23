import Canon.Homfly.AnnulusClosure
import Canon.Lemmas.Homfly.PlaneValue.ClosedBraid
import Canon.Lemmas.LMOV.Cable.SkeinValue
import Canon.Lemmas.LMOV.Configuration.LevelOne
import Canon.Lemmas.Links2.Proofs.Braid.ParallelCopies
import Canon.Lemmas.Links2.Proofs.Homfly.PlaneValue
import Canon.Published2.HomflyPowerSum

/-!
# The setting of single strands and the framed Homfly polynomial

The setting `LMOV.Configuration.Setting.singleStrand s v` of the proofs fixes the parameters of the
values of words of crossings: the framing `v`, the value of a circle and the parameter of the trace.
Its circle is the official value of the unknot, and the value of a word on single strands is the
framed Homfly polynomial of the closed braid, with `x = 1` and `z = s - s⁻¹`.

## Main results

* `Published2.Links.SingleStrands.circle_eq_unknotValue`: the value of a circle.
* `Published2.Links.SingleStrands.value_eq_apply_braidClosure`: the value of a closed braid.
-/

noncomputable section

open Homfly LMOV.Cable LMOV.Configuration LMOV.Congruence

namespace Published2.Links.SingleStrands

variable {K : Type*} [Field K] (s v : Kˣ)

/-- **The value of a circle in the setting of single strands** is the official value of the unknot,
decorated by the first power sum, for all parameters. -/
theorem circle_eq_unknotValue :
    (Setting.singleStrand s v).circle = Published2.HomflyPowerSum.unknotValue v s 1 := by
  simp [Setting.singleStrand, Published2.HomflyPowerSum.unknotValue, skeinZ]

/-- The value of a word on single strands in the setting of single strands is the value of its braid
in the skein algebra. -/
theorem value_eq_skeinTrace {C : Config} {w : List (Fin (C.k - 1) × Bool)}
    (hw : C.word = CableWords.letters w) (hm : ∀ p < C.k, C.marked (C.lab p) = false) :
    C.value (Setting.singleStrand s v) C.k C.classes = skeinTrace 1 v s C.k
      (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.mk C.k (FreeGroup.mk w))) := by
  have hs : ∀ p < C.k, C.sizes 1 C.classes p = 1 := fun p hp => by
    have h : C.lab p ∈ C.classes := Finset.mem_image_of_mem _ (Finset.mem_range.2 hp)
    simp [Config.sizes, hp, h]
  have h1 : C.strands 1 C.classes = C.k :=
    (Finset.sum_congr rfl fun p hp => hs p (Finset.mem_range.1 hp)).trans (by simp)
  have hF : C.firstPositions = ∅ := Finset.filter_eq_empty_iff.2 fun p hp h => by
    simp [hm p (Finset.mem_range.1 hp)] at h
  have hd : C.decoProd (Setting.singleStrand s v) C.k C.classes ∅ = 1 := by
    simp [Config.decoProd]
  have hW : C.weightProd (Setting.singleStrand s v) C.classes = 1 :=
    Finset.prod_eq_one fun c _ => one_pow _
  have hb : wordBraid C.k C.word (C.sizes 1 C.classes) =
      Braid.BraidGroup.mk C.k (FreeGroup.mk w) := by
    refine (wordBraid_congr C.k (k := C.k) (fun l hl => ?_) hs).trans ?_
    · rw [hw] at hl
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hl
      have := x.1.isLt
      simp only [Prod.map_fst]
      omega
    · rw [hw, CableWords.wordBraid_one]
  have hc : (Setting.singleStrand s v).circle = circleValue v s := by
    simp [Setting.singleStrand, circleValue, skeinZ]
  have hp : (Setting.singleStrand s v).param = heckeParam v s := by
    simp [Setting.singleStrand, heckeParam, skeinZ]
  rw [skeinTrace_apply, skeinToHecke_ofBraid, skeinBraidHom_one_eq_crossHom, Config.value,
    Config.valueAt, hF, hd, hW, one_mul, one_mul, hc, hp]
  refine congrArg₂ (· * ·) (congrArg _ h1) (congrArg _ ?_)
  exact congrArg (fun b => (crossHom s C.k b : Hk s C.k)) hb

/-- **The setting of single strands has the values of the framed Homfly polynomial.**  If `s²` and
`v²` are not `1`, then the value of a word without marked classes is the framed Homfly polynomial,
with `x = 1` and `z = s - s⁻¹`, of the closure of its braid around the axis of an annulus. -/
theorem value_eq_apply_braidClosure (hs : (s : K) ^ 2 ≠ 1) (hv : (v : K) ^ 2 ≠ 1)
    {X : ClosedSkein (Set.univ : Set ℂ) 1 v ((s : K) - (s : K)⁻¹) →ₗ[K] K}
    (hX : IsFramedHomflyPolynomial 1 v ((s : K) - (s : K)⁻¹) X) {C : Config}
    {w : List (Fin (C.k - 1) × Bool)} (hw : C.word = CableWords.letters w)
    (hm : ∀ p < C.k, C.marked (C.lab p) = false) :
    C.value (Setting.singleStrand s v) C.k C.classes =
      X (ClosedSkein.pushMap (Homfly.isEmbeddingFamily_inclusion Annulus.region) 1 v _ fun _ =>
        Annulus.braidClosure 1 v _ (Braid.BraidGroup.mk C.k (FreeGroup.mk w))) := by
  have hz : IsUnit ((s : K) - (s : K)⁻¹) := by
    refine isUnit_iff_ne_zero.2 fun h => hs ?_
    rw [sq]
    nth_rw 2 [sub_eq_zero.1 h]
    exact mul_inv_cancel₀ s.ne_zero
  rw [value_eq_skeinTrace s v hw hm, ← Homfly.planeValue_eq_apply_pushMap 1 v hz hX]
  set β := Braid.BraidGroup.mk C.k (FreeGroup.mk w)
  obtain ⟨L, hL⟩ := Quot.exists_rep (Annulus.closureClass β)
  have h : Annulus.braidClosure 1 v ((s : K) - (s : K)⁻¹) β = ClosedSkein.mk 1 v _ L := by
    rw [Annulus.braidClosure, ← hL]
    rfl
  rw [h, planeValue_mk]
  exact (planeInvariant_of_mk_eq_braidClass 1 v s hz hv _ β
    (hL.trans (Annulus.closureClass_eq_braidClass β))).symm

end Published2.Links.SingleStrands
