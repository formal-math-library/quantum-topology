import Canon.Lemmas.YangLeeNet.Model

/-!
# The two spaces of string nets on a honeycomb torus

`YangLeeNet.stringNets a b K` consists of the functions of all labellings of the edges of a torus
of `a × b` cells that vanish off the admissible labellings. In the published model the admissible
labellings of a torus of `L × L` cells are the type `YangLee.StringNet.Labelling L`, and the space
is `EuclideanSpace ℂ (YangLee.StringNet.Labelling L)`. So the published space is the one for
`a = b = L` and `K = ℂ`. There restriction of the functions to the admissible labellings is an
isomorphism between the two, for every `L`.

* `restrict`: the isomorphism; `restrict_apply` gives its values.
* `restrict_symm_single`: a basis vector comes from the indicator function of its labelling.
* `restrict_loop`: the loops around the faces correspond.
-/

namespace Published.Links.StringNets

open YangLee.StringNet

variable {L : ℕ}

open scoped Classical in
/-- Restriction to the admissible labellings, from `YangLeeNet.stringNets` to the space on
`YangLee.StringNet.Labelling`. -/
noncomputable def restrict (L : ℕ) :
    YangLeeNet.stringNets L L ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (Labelling L) where
  toFun φ := WithLp.toLp 2 fun c => φ.1 c.1
  invFun v := ⟨fun c => if h : IsAdmissible c then v ⟨c, h⟩ else 0,
    fun c h => dif_neg fun h' => h ((YangLeeNet.isAdmissible_iff c).1 h')⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := Subtype.ext <| funext fun c => by
    by_cases h : IsAdmissible c
    · exact dif_pos h
    · exact (dif_neg h).trans (φ.2 c fun h' => h ((YangLeeNet.isAdmissible_iff c).2 h')).symm
  right_inv v := PiLp.ext fun c => dif_pos c.2

/-- The restriction of a function in `YangLeeNet.stringNets` has the value of the function at each
labelling in `YangLee.StringNet.Labelling`. -/
@[simp]
theorem restrict_apply (φ : YangLeeNet.stringNets L L ℂ) (c : Labelling L) :
    restrict L φ c = φ.1 c.1 := rfl

/-- The basis vector of a labelling in `YangLee.StringNet.Labelling` is the restriction of its
indicator function, which is in `YangLeeNet.stringNets`. -/
theorem restrict_symm_single [NeZero L] (c : Labelling L) :
    ((restrict L).symm (EuclideanSpace.single c 1)).1 = Pi.single c.1 1 := by
  funext d
  by_cases h : IsAdmissible d
  · refine (dif_pos h).trans ?_
    rw [PiLp.single_apply, Pi.single_apply]
    simp only [Subtype.ext_iff]
  · refine (dif_neg h).trans ?_
    rw [Pi.single_apply, if_neg]
    rintro rfl
    exact h c.2

/-- The loop around a face on `YangLeeNet.stringNets` restricts to `YangLee.StringNet.loopOperator`
of the label `τ`. -/
theorem restrict_loop [NeZero L] (p : YangLeeNet.Param ℂ) (hL : L ≠ 1) (f : ZMod L × ZMod L)
    (φ : YangLeeNet.stringNets L L ℂ) :
    restrict L ⟨(YangLeeNet.face hL hL f).loop p φ,
        YangLeeNet.loop_mem_stringNets p hL hL f φ.2⟩ =
      loopOperator p.s true f (restrict L φ) := by
  rw [YangLeeNet.loopOperator_eq p hL, if_pos rfl, YangLeeNet.transport_apply,
    LinearEquiv.conj_apply_apply, LinearEquiv.eq_symm_apply]
  exact funext fun c => (YangLeeNet.entryMatrix_mulVec p hL hL f φ.2 c).symm

end Published.Links.StringNets
