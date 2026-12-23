/-
The Euler class of a line with a weight.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Fibre
import Canon.Lemmas.OpenCochains.PowerMap

/-!
# The Euler class of a line

The line bundle of the coordinate maps to the homotopy quotient of the line of weight `k` by the
power `k` on every fibre.  So the Euler class of that line is `k` times the class of the coordinate.

## Main definitions

* `GromovWitten.lineMap`: the power.

## Main results

* `GromovWitten.borelEuler_line`.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli OpenCochains

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

/-- The frame of the coordinate over a point. -/
abbrev pointFrame := coordinateFrame (P := Still Unit) (⊤ : Subgroup (Unit → ℂˣ)) ()

/-- The character of the coordinate. -/
abbrev pointCharacter : (⊤ : Subgroup (Unit → ℂˣ)) →* ℂˣ :=
  (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()).comp (⊤ : Subgroup (Unit → ℂˣ)).subtype

variable {w : Fin 1 → ℕ} (hw : ∀ i, 0 < w i)

/-- The power on the fibres of the line bundle of the coordinate. -/
def lineMap : C(CharacterLine ⊤ pointCharacter (Still Unit × (Unit → NonzeroSeq)),
    HomotopyQuotient Unit (pointBundle w hw).Total) :=
  ⟨Quotient.lift (fun a : (Still Unit × (Unit → NonzeroSeq)) × ℂ => toHomotopyQuotient
      (P := (pointBundle w hw).Total) (fun _ => a.2 ^ w 0, a.1.2)) (fun a b ⟨t, h1, h2⟩ => by
    refine toOrbitSpace_eq_iff.2 ⟨t, Prod.ext (funext fun i => ?_) (Prod.ext_iff.1 h1).2⟩
    rw [← h2, mul_pow, Subsingleton.elim i 0]
    rfl), Continuous.quotient_lift (toHomotopyQuotient.continuous.comp (by fun_prop)) _⟩

/-- The fibres of the line bundle of the coordinate lie over the points of the slices. -/
theorem exists_lineAtlas_fibre {k : ℕ} (y : ↥((pointFrame).lineAtlas.U k)) :
    ∃ n : Hyperplane k, y.1 = sliceMap (Still Unit) k ((), n) ∧ ∀ z,
      (pointFrame).lineAtlas.fibre k y z = characterLineMk
        ((((), fun _ => hyperplaneSeq n) : Still Unit × (Unit → NonzeroSeq)), z) := by
  obtain ⟨y, x, hx, hxy⟩ := y
  obtain rfl : sliceMap (Still Unit) k ((), (toSlice k ⟨x, hx⟩).2) = y :=
    (sliceMap_toSlice ⟨x, hx⟩).trans hxy
  refine ⟨(toSlice k ⟨x, hx⟩).2, rfl, fun z => ((pointFrame).chartFun_toOrbitSpace (i := k)
    (x := ((), fun _ => hyperplaneSeq (toSlice k ⟨x, hx⟩).2)) _ z).trans ?_⟩
  refine congrArg (fun c => characterLineMk (_, c)) ?_
  exact (congrArg (z * ·) (hyperplaneSeq_self _)).trans (mul_one z)

/-- The power respects the vectors other than zero. -/
theorem mapsTo_lineMap : MapsTo (lineMap hw) (offZero _ ⊤ pointCharacter)
    (range (pointBundle w hw).borelZero)ᶜ := by
  rintro _ ⟨a, ha, rfl⟩ ⟨z, hz⟩
  obtain ⟨⟨c, e⟩, rfl⟩ := Quotient.mk_surjective z
  obtain ⟨t, ht⟩ := toOrbitSpace_eq_iff.1 hz.symm
  have h := congrFun (Prod.ext_iff.1 ht).1 0
  refine pow_ne_zero (w 0) ha (h.symm.trans ?_)
  exact mul_zero _

/-- The power pulls the Thom class back to a multiple. -/
theorem map_lineMap_thomClass : relativeCohomology.map ℂ ℂ 2 (lineMap hw) (mapsTo_lineMap hw)
      ((pointBundle w hw).borelAtlas.thomClass ℂ) =
    (w 0 : ℂ) • (pointFrame).lineAtlas.thomClass ℂ := by
  refine (inv_smul_eq_iff₀ (Nat.cast_ne_zero.2 (hw 0).ne')).1
    ((pointFrame).lineAtlas.eq_thomClass fun k y => ?_)
  rw [map_smul, inv_smul_eq_iff₀ (Nat.cast_ne_zero.2 (hw 0).ne')]
  obtain ⟨n, -, hn⟩ := exists_lineAtlas_fibre y
  obtain ⟨j, x, hx, h⟩ := (pointBundle w hw).borelAtlas.cover
    (Orbibundle.baseSlice (fun _ => pointChart) () k (0, n))
  obtain ⟨A, hA⟩ := (pointBundle w hw).exists_linear_totalSlice (b := ()) (q := (0, n)) (mem_univ _)
    hx.1 h.symm
  let π : C(ℂ, Fin (0 + 1) → ℂ) := ⟨fun z _ => z ^ w 0, by fun_prop⟩
  have hπ : MapsTo π ({0}ᶜ : Set ℂ) ({0}ᶜ : Set (Fin (0 + 1) → ℂ)) := fun z hz h' =>
    pow_ne_zero (w 0) hz (congrFun h' 0)
  have hf : MapsTo ((lineMap hw).comp ((pointFrame).lineAtlas.fibre k y)) ({0}ᶜ : Set ℂ)
    (range (pointBundle w hw).borelZero)ᶜ := fun z hz =>
      mapsTo_lineMap hw ((pointFrame).lineAtlas.mapsTo_fibre k y hz)
  refine (relativeCohomology.map_map ℂ ℂ 2 (lineMap hw) _ (mapsTo_lineMap hw)
    ((pointFrame).lineAtlas.mapsTo_fibre k y) _ hf).trans ?_
  refine ((pointBundle w hw).borelAtlas.map_thomClass_of_fibre (i := j) (x := ⟨x, hx⟩) (π := π)
    (L := A) A.injective (fun z => ?_) hf hπ).trans ?_
  · refine (congrArg (lineMap hw) (hn z)).trans (hA _)
  · exact (relativeCohomology.map_map ℂ ℂ 2 oneCoord π mapsTo_oneCoord hπ _
      (mapsTo_powMap (w 0))).trans ((map_pow_complexClass ℂ (w 0)).trans
        (Nat.cast_smul_eq_nsmul ℂ _ _).symm)

/-- The power respects the zero sections. -/
theorem lineMap_comp_zeroSection :
    (lineMap hw).comp (pointFrame).lineAtlas.zeroSection = (pointBundle w hw).borelZero := by
  ext y
  obtain ⟨k, hk⟩ := mem_iUnion.1
    ((pointFrame).lineAtlas.cover.symm ▸ mem_univ y : y ∈ ⋃ i, (pointFrame).lineAtlas.U i)
  obtain ⟨n, hy, hn⟩ := exists_lineAtlas_fibre ⟨y, hk⟩
  refine (congrArg (lineMap hw) (((pointFrame).lineAtlas.zeroSection_apply k ⟨y, hk⟩).trans
    (hn 0))).trans (Eq.trans ?_ (congrArg (pointBundle w hw).borelZero hy).symm)
  refine congrArg (fun x => toHomotopyQuotient (P := (pointBundle w hw).Total)
    (x, fun _ => hyperplaneSeq n)) (funext fun _ => ?_)
  exact zero_pow (hw 0).ne'

/-- **The Euler class of a line** is the weight times the class of the coordinate. -/
theorem borelEuler_line :
    (pointBundle w hw).borelEuler = (w 0 : ℂ) • coordinateClass Unit (Still Unit) ℂ () := by
  have h := congrArg (fun c => singularCohomologyB.map ℂ ℂ 2 (pointFrame).lineAtlas.zeroSection
    (relativeCohomology.forget ℂ _ ℂ _ 2 c)) (map_lineMap_thomClass hw)
  rw [relativeCohomology.forget_map, singularCohomologyB.map_map, lineMap_comp_zeroSection,
    map_smul, map_smul, ← Quotient.out_eq ((pointFrame).lineAtlas.thomClass ℂ)] at h
  exact h

end GromovWitten
