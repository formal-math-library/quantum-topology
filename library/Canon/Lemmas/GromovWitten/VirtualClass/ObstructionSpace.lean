/-
The bundle of the spaces `H¹(C, f^* O(-1))` as a space in `Type` with an action.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.FibreVectors
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionAction

/-!
# The small copy of the bundle of the spaces `H¹(C, f^* O(-1))`

The equivariant cohomology is defined for spaces in `Type`.  There is a copy of the total space of
the bundle in `Type`, over that of the space of stable maps.  The multiplicative group acts on both.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.SmallObstruction`: the copy of the total space.
* `GromovWitten.FixedMaps.StableMap.SmallObstruction.proj`: its projection.

## Main results

* `GromovWitten.FixedMaps.StableMap.SmallObstruction.proj_smul`: the projection is equivariant.
-/

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {ι : Type} [Finite ι] {g n d : ℕ}

/-- **The bundle with the fibres `H¹(C, f^* O(-1)) ^ ι`** over the space of stable maps, as a space
in `Type`.  The multiplicative group acts with the weight `w i` on the fibre over `0` of the copy
`i` of `O(-1)`. -/
def SmallObstruction (_w : ι → ℤ) (g n d : ℕ) : Type :=
  Shrink.{0} (ObstructionBundle ι g n d)

namespace SmallObstruction

variable (w : ι → ℤ)

instance : TopologicalSpace (SmallObstruction w g n d) :=
  inferInstanceAs (TopologicalSpace (Shrink.{0} (ObstructionBundle ι g n d)))

instance : MulAction ℂ (SmallObstruction w g n d) :=
  inferInstanceAs (MulAction ℂ (Shrink.{0} (ObstructionBundle ι g n d)))

/-- The homeomorphism of the total space to the small copy. -/
def ofBundle : ObstructionBundle ι g n d ≃ₜ SmallObstruction w g n d :=
  Shrink.homeomorph _

instance : MulAction (Unit → ℂˣ) (SmallObstruction w g n d) where
  smul t x := ofBundle w (.dilate w (t ()) ((ofBundle w).symm x))
  one_smul x := (congrArg _ (ObstructionBundle.dilate_one w _)).trans
    ((ofBundle w).apply_symm_apply x)
  mul_smul s t _ := congrArg _ ((ObstructionBundle.dilate_mul w (s ()) (t ()) _).trans
    (congrArg _ ((ofBundle w).symm_apply_apply _).symm))

variable {w}

theorem ofBundle_smul (a : ℂ) (x : ObstructionBundle ι g n d) :
    ofBundle w (a • x) = a • ofBundle w x :=
  congrArg (fun y => ofBundle w (a • y)) ((ofBundle w).symm_apply_apply x).symm

theorem ofBundle_dilate (t : Unit → ℂˣ) (x : ObstructionBundle ι g n d) :
    ofBundle w (.dilate w (t ()) x) = t • ofBundle w x :=
  congrArg (fun y => ofBundle w (.dilate w (t ()) y)) ((ofBundle w).symm_apply_apply x).symm

instance : SMulCommClass (Unit → ℂˣ) ℂ (SmallObstruction w g n d) where
  smul_comm t a x := by
    obtain ⟨x, rfl⟩ := (ofBundle w).surjective x
    rw [← ofBundle_smul, ← ofBundle_dilate, ← ofBundle_dilate, ← ofBundle_smul,
      ObstructionBundle.dilate_smul]

/-- The projection to the space of stable maps. -/
def proj (hd : 0 < d) : C(SmallObstruction w g n d, SmallModuli g n d) where
  toFun x := toSmallModuli g n d ((ofBundle w).symm x).proj
  continuous_toFun := (toSmallModuli g n d).continuous.comp
    ((ObstructionBundle.continuous_proj hd).comp (ofBundle w).symm.continuous)

theorem proj_ofBundle (hd : 0 < d) (x : ObstructionBundle ι g n d) :
    proj hd (ofBundle w x) = toSmallModuli g n d x.proj :=
  congrArg (fun y => toSmallModuli g n d (ObstructionBundle.proj y))
    ((ofBundle w).symm_apply_apply x)

/-- The projection is equivariant. -/
theorem proj_smul (hd : 0 < d) (t : Unit → ℂˣ) (x : SmallObstruction w g n d) :
    proj hd (t • x) = t • proj hd x := by
  obtain ⟨x, rfl⟩ := (ofBundle w).surjective x
  rw [← ofBundle_dilate, proj_ofBundle, proj_ofBundle, ObstructionBundle.proj_dilate,
    toSmallModuli_smul]

theorem proj_number_smul (hd : 0 < d) (a : ℂ) (x : SmallObstruction w g n d) :
    proj hd (a • x) = proj hd x := by
  obtain ⟨x, rfl⟩ := (ofBundle w).surjective x
  rw [← ofBundle_smul, proj_ofBundle, proj_ofBundle, ObstructionBundle.proj_smul]

end SmallObstruction

end GromovWitten.FixedMaps.StableMap
