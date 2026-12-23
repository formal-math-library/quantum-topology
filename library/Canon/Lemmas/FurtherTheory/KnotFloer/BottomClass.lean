/-
Regions of a knot complex whose homology is a bare tower.
-/
import Canon.Lemmas.KnotFloer.PlusCone.TopLevel

/-!
# The bottom elements of a region

In a region closed upwards the basis elements over a generator `x` are the `[x, a]` with `β x ≤ a`.
The elements killed by `U` are the combinations of the bottom elements `[x, β x]`.  When one
generator spans the homology of these combinations, a finite question, the region has the homology
of the three-sphere, with its degrees counted from the degree of this generator.

## Main results

* `FurtherTheory.SurgeryCone.isSphereClass_of_isBottomClass`: the criterion.
-/

noncomputable section

open Finsupp KnotFloer KnotFloer.SurgeryFormula KnotFloer.PlusCone

namespace FurtherTheory.SurgeryCone

variable {G : Type*} [Fintype G] {C : KnotComplex G} {R : Set (ℤ × ℤ)} (hR : IsUpperSet R)
  (hbot : ∀ x, ∃ a : ℤ, ∀ b ≤ a, (x, b) ∉ regionBasis C.alexander R) {β : G → ℤ}
  (hβ : ∀ x a, (x, a) ∈ regionBasis C.alexander R ↔ β x ≤ a)

/-- The differential on the combinations of the bottom elements of a region, by coefficients. -/
def bottomDifferential (C : KnotComplex G) (β : G → ℤ) (f : G → ZMod 2) (y : G) : ZMod 2 :=
  ∑ x, f x * infinityDifferential C.differential (single (x, β x) 1) (y, β y)

/-- The combination of the bottom elements of a region with given coefficients. -/
def bottomChain (f : G → ZMod 2) : regionBasis C.alexander R →₀ ZMod 2 :=
  ∑ x, f x • single ⟨(x, β x), (hβ x _).2 le_rfl⟩ 1

/-- The coefficients of a combination of bottom elements. -/
theorem bottomChain_apply (f : G → ZMod 2) (p : regionBasis C.alexander R) :
    bottomChain hβ f p = if p.1.2 = β p.1.1 then f p.1.1 else 0 := by
  classical
  obtain ⟨⟨x, a⟩, hp⟩ := p
  rw [bottomChain, Finsupp.finsetSum_apply, Finset.sum_eq_single x]
  · rw [Finsupp.smul_apply, single_apply]
    by_cases h : a = β x
    · subst h; simp
    · rw [if_neg fun e => h (congrArg (fun q => q.1.2) e).symm, if_neg h, smul_zero]
  · intro y _ hy
    rw [Finsupp.smul_apply, single_apply, if_neg fun e => hy (congrArg (fun q => q.1.1) e),
      smul_zero]
  · simp

/-- The elements killed by `U` are the combinations of the bottom elements. -/
theorem U_eq_zero_iff (v : regionBasis C.alexander R →₀ ZMod 2) :
    (regionTower C hR hbot).U v = 0 ↔ ∃ f, v = bottomChain hβ f := by
  have hU : ∀ (x : G) (a : ℤ) (h : β x ≤ a),
      (regionTower C hR hbot).U v ⟨(x, a), (hβ x a).2 h⟩ =
        v ⟨(x, a + 1), (hβ x _).2 (by omega)⟩ := fun x a h => by
    have := projection_shift_apply 1 (regionBasis C.alexander R)
      (regionBasis C.alexander R) v ⟨(x, a + 1), (hβ x _).2 (by omega)⟩
      ((hβ x _).2 (by simpa using h))
    simp only [add_sub_cancel_right] at this
    exact this
  refine ⟨fun h => ⟨fun x => v ⟨(x, β x), (hβ x _).2 le_rfl⟩, Finsupp.ext fun p => ?_⟩, ?_⟩
  · obtain ⟨⟨x, a⟩, hp⟩ := p
    rw [bottomChain_apply]
    split_ifs with ha
    · obtain rfl : a = β x := ha
      rfl
    · have ha' : β x ≤ a - 1 := by
        have := (hβ x a).1 hp
        have : a ≠ β x := ha
        omega
      have := hU x (a - 1) ha'
      rw [h, Finsupp.zero_apply] at this
      simpa using this.symm
  · rintro ⟨f, rfl⟩
    refine Finsupp.ext fun p => ?_
    obtain ⟨⟨x, a⟩, hp⟩ := p
    have := hU x a ((hβ x a).1 hp)
    rw [bottomChain_apply, if_neg] at this
    · exact this
    · have := (hβ x a).1 hp
      show a + 1 ≠ β x
      omega

/-- Combinations of bottom elements with equal values have equal coefficients. -/
theorem bottomChain_injective : Function.Injective (bottomChain hβ) := fun f g h =>
  funext fun y => by
    have := DFunLike.congr_fun h ⟨(y, β y), (hβ y _).2 le_rfl⟩
    simpa only [bottomChain_apply, if_true] using this

/-- The differential of a combination of bottom elements. -/
theorem d_bottomChain (f : G → ZMod 2) :
    (regionTower C hR hbot).d (bottomChain hβ f) = bottomChain hβ (bottomDifferential C β f) := by
  obtain ⟨g, hg⟩ := (U_eq_zero_iff hR hbot hβ ((regionTower C hR hbot).d (bottomChain hβ f))).1 (by
    rw [Tower.U_d, (U_eq_zero_iff hR hbot hβ _).2 ⟨f, rfl⟩, map_zero])
  rw [hg]
  refine congrArg _ (funext fun y => ?_)
  have := DFunLike.congr_fun hg ⟨(y, β y), (hβ y _).2 le_rfl⟩
  rw [bottomChain_apply, if_pos rfl] at this
  rw [← this, bottomChain, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact congrArg _ (projection_apply_single _ _ _ _ _)

/-- The generator `x` spans the homology of the combinations of the bottom elements. -/
def IsBottomClass [DecidableEq G] (C : KnotComplex G) (β : G → ℤ) (x : G) : Prop :=
  bottomDifferential C β (Pi.single x 1) = 0 ∧ (∀ f, bottomDifferential C β f ≠ Pi.single x 1) ∧
    ∀ f, bottomDifferential C β f = 0 →
      ∃ (a : ZMod 2) (g : G → ZMod 2), f = a • Pi.single x 1 + bottomDifferential C β g

/-- **A bare tower**: a generator that spans the homology of the bottom elements of a region gives
the class of the sphere in the degrees counted from its own. -/
theorem isSphereClass_of_isBottomClass [DecidableEq G] {x : G} (hx : IsBottomClass C β x) {m : ℤ}
    (hm : C.maslov x + 2 * β x = m) :
    ((regionTower C hR hbot).shift m).IsSphereClass
      (single ⟨(x, β x), (hβ x _).2 le_rfl⟩ 1) := by
  have hsingle : single (⟨(x, β x), (hβ x _).2 le_rfl⟩ : regionBasis C.alexander R)
      (1 : ZMod 2) = bottomChain hβ (Pi.single x 1) := by
    rw [bottomChain, Finset.sum_eq_single x (fun y _ hy => by rw [Pi.single_eq_of_ne hy, zero_smul])
      (by simp), Pi.single_eq_same, one_smul]
  have hadd : ∀ (a : ZMod 2) f g, bottomChain hβ (a • f + g) =
      a • bottomChain hβ f + bottomChain hβ g := fun a f g => by
    simp only [bottomChain, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, Finset.smul_sum]
  have hinj := bottomChain_injective hβ
  have hd := d_bottomChain hR hbot hβ
  have hU := U_eq_zero_iff hR hbot hβ
  have h0 : bottomChain hβ 0 = 0 := by simp [bottomChain]
  refine ⟨single_mem_supported _ _ ?_, (hU _).2 ⟨_, hsingle⟩, ?_, fun w hw hwd => ?_,
    fun z hz hzd => ?_⟩
  · show C.maslov x + 2 * β x - m = 0
    omega
  · show (regionTower C hR hbot).d _ = 0
    rw [hsingle, hd, hx.1, h0]
  · obtain ⟨f, rfl⟩ := (hU w).1 hw
    have : (regionTower C hR hbot).d (bottomChain hβ f) = _ := hwd
    rw [hd, hsingle] at this
    exact hx.2.1 f (hinj this)
  · obtain ⟨f, rfl⟩ := (hU z).1 hz
    have : (regionTower C hR hbot).d (bottomChain hβ f) = 0 := hzd
    rw [hd, ← h0] at this
    obtain ⟨a, g, hg⟩ := hx.2.2 f (hinj this)
    refine ⟨a, bottomChain hβ g, (hU _).2 ⟨g, rfl⟩, ?_⟩
    show _ = _ + (regionTower C hR hbot).d (bottomChain hβ g)
    rw [hd, hsingle, ← hadd, ← hg]

end FurtherTheory.SurgeryCone
