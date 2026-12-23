/-
The classes with given homogeneous coordinates in genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Moduli
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ProjectiveTwist

/-!
# The classes with given homogeneous coordinates

The moduli space for `(2, 2, 0)` is a projective space: its points are the lines of the homogeneous
coordinates of the points of the total space.

## Main results

* `FurtherNotions.HitchinFormula.proj_eq_of_toFun_eq`: proportional coordinates belong to one class.
* `FurtherNotions.HitchinFormula.exists_classMap`: the class depends continuously on the coordinates.
* `FurtherNotions.HitchinFormula.exists_smul_of_classMap_eq`: coordinates of one class are proportional.
* `FurtherNotions.HitchinFormula.map_nhds_classMap`: the classes near a given one.
-/

open Filter FlatConnection FurtherTheory.Faithful QuantumRep.SUn Set Topology
open scoped MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinFormula

variable {Q : QuantumModuli 2 2 0} {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h} (F : ProjectiveFrame Q h hh 4)

/-- Points with proportional coordinates lie over one class. -/
theorem proj_eq_of_toFun_eq {p q : Q.Total} {a : ℂ} (hpq : F.toFun q = a • F.toFun p) :
    Q.proj q = Q.proj p := by
  have := nonempty_irrTotal Q
  choose A hA using fun χ => F.exists_twistMatrix rfl
    (nonempty_bundleLift_isTwist_genusTwo (Q := Q) χ).some
  exact F.proj_eq_of_smul hA hpq

/-- **The class of the points with given homogeneous coordinates** depends continuously on them. -/
theorem exists_classMap : ∃ κ : (Fin 4 → ℂ) → SpecialUnitaryModuli 2 2 0, ContinuousOn κ {0}ᶜ ∧
    ∀ (a : ℂ) p, a ≠ 0 → κ (a • F.toFun p) = Q.proj p := by
  have := nonempty_irrTotal Q
  choose a p hap using F.exists_eq_smul rfl
  have key : ∀ (b : ℂ) q, b ≠ 0 → Q.proj (p (b • F.toFun q)) = Q.proj q := fun b q hb => by
    have ha : a (b • F.toFun q) ≠ 0 := fun h0 => smul_ne_zero hb (F.ne_zero q) (by
      rw [hap (b • F.toFun q), h0, zero_smul])
    refine proj_eq_of_toFun_eq F (a := (a (b • F.toFun q))⁻¹ * b) ?_
    rw [mul_smul]
    exact (eq_inv_smul_iff₀ ha).2 (hap _).symm
  refine ⟨fun z => Q.proj (p z), fun z hz => ContinuousAt.continuousWithinAt ?_, key⟩
  refine tendsto_nhds.2 fun N hN hzN => ?_
  have hS := isClosedMap_smul F.continuous_toFun F.ne_zero _
    ((isClosed_univ (X := ℂ)).prod (hN.preimage Q.isQuotientMap_proj.continuous).isClosed_compl)
  refine mem_of_superset (hS.isOpen_compl.mem_nhds ?_) fun w hw => by_contra fun hwN => hw
    ⟨(a w, p w), ⟨mem_univ _, hwN⟩, (hap w).symm⟩
  rintro ⟨⟨b, q⟩, ⟨-, hq⟩, hbq⟩
  have hb : b ≠ 0 := fun h0 => hz (by rw [mem_singleton_iff, ← hbq]; simp [h0])
  have h1 : b • F.toFun q = z := hbq
  refine hq ?_
  rw [mem_preimage, ← key b q hb, h1]
  exact hzN

variable {κ : (Fin 4 → ℂ) → SpecialUnitaryModuli 2 2 0}
  (hκ : ∀ (a : ℂ) p, a ≠ 0 → κ (a • F.toFun p) = Q.proj p)
include hκ

/-- Vectors with one class are proportional. -/
theorem exists_smul_of_classMap_eq {z w : Fin 4 → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : κ z = κ w) :
    ∃ a : ℂ, w = a • z := by
  have := nonempty_irrTotal Q
  obtain ⟨a, p, rfl⟩ := F.exists_eq_smul rfl z
  obtain ⟨b, q, rfl⟩ := F.exists_eq_smul rfl w
  have ha : a ≠ 0 := fun h0 => hz (by rw [h0, zero_smul])
  have hb : b ≠ 0 := fun h0 => hw (by rw [h0, zero_smul])
  rw [hκ a p ha, hκ b q hb] at h
  obtain ⟨c, rfl⟩ := (Q.proj_eq_iff _ _).1 h.symm
  exact ⟨b * c * a⁻¹, by rw [smul_smul, inv_mul_cancel_right₀ ha, F.toFun_smul rfl c q, smul_smul]⟩

/-- The classes near that of a vector are those of the vectors near it. -/
theorem map_nhds_classMap (hκc : ContinuousOn κ {0}ᶜ) {z : Fin 4 → ℂ} (hz : z ≠ 0) :
    map κ (𝓝 z) = 𝓝 (κ z) := by
  have := nonempty_irrTotal Q
  refine le_antisymm (hκc.continuousAt (isOpen_compl_singleton.mem_nhds hz)) ?_
  obtain ⟨a, p, rfl⟩ := F.exists_eq_smul rfl z
  have ha : a ≠ 0 := fun h0 => hz (by rw [h0, zero_smul])
  rw [hκ a p ha]
  refine ((isOpenQuotientMap_proj Q).isOpenMap.nhds_le p).trans ?_
  refine fun s hs => mem_map.2 (mem_of_superset
    ((F.continuous_toFun.const_smul a).continuousAt.preimage_mem_nhds (mem_map.1 hs))
    fun q hq => ?_)
  rw [mem_preimage, ← hκ a q ha]
  exact hq

end FurtherNotions.HitchinFormula
