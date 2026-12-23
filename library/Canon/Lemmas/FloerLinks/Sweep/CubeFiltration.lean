/-
The positive third move and the filtrations by its crossings.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdAlgebra

/-!
# The third move does not lower the crossing of the standing strands

In the third move of the word `a b c` to `a' b' c'` with positive crossings either `c` and `a'` or
`a` and `c'` are the crossing of the two strands that a moving strand passes.  The map of matched
cubes sends the corners without a thick edge at `c` to those without one at `a'`.  It does not so
for `a` and `c'`, but does after the boundaries of one homotopy are taken off, when the turn of
the second cube is invertible.  The same holds backwards, the matching read backwards.

* `FloerLinks.Sweep.matchMap`: the map of matched cubes.
* `FloerLinks.Sweep.matchMap_smooth_last`: it keeps `c` smooth as `a'`.
* `FloerLinks.Sweep.correctedMap_smooth_first`: the corrected map keeps `a` smooth as `c'`.
* `FloerLinks.Sweep.matchSymm`: the matching read backwards.
-/

open GlFoam GlFoam.BraidCube

namespace FloerLinks.Sweep

variable {R : Type*} [CommRing R] {Tabc Tab Tac Tbc Ta Tb Tc T₀ : Type*}
  [AddCommGroup Tabc] [Module R Tabc] [AddCommGroup Tab] [Module R Tab]
  [AddCommGroup Tac] [Module R Tac] [AddCommGroup Tbc] [Module R Tbc]
  [AddCommGroup Ta] [Module R Ta] [AddCommGroup Tb] [Module R Tb]
  [AddCommGroup Tc] [Module R Tc] [AddCommGroup T₀] [Module R T₀]
  {Sabc Sab Sac Sbc Sa Sb Sc S₀ : Type*}
  [AddCommGroup Sabc] [Module R Sabc] [AddCommGroup Sab] [Module R Sab]
  [AddCommGroup Sac] [Module R Sac] [AddCommGroup Sbc] [Module R Sbc]
  [AddCommGroup Sa] [Module R Sa] [AddCommGroup Sb] [Module R Sb]
  [AddCommGroup Sc] [Module R Sc] [AddCommGroup S₀] [Module R S₀]
  {K : BraidCube R Tabc Tab Tac Tbc Ta Tb Tc T₀}
  {L : BraidCube R Sabc Sab Sac Sbc Sa Sb Sc S₀}

/-- The map of matched cubes. -/
def matchMap (m : Match K L) :
    Whole Tabc Tab Tac Tbc Ta Tb Tc T₀ →ₗ[R] Whole Sabc Sab Sac Sbc Sa Sb Sc S₀ :=
  L.expand.comp (m.small.comp K.contract)

/-- **The last crossing.**  A corner without a thick edge at `c` goes to corners without one at
`a'`. -/
theorem matchMap_smooth_last (m : Match K L) (p : Tab) (u : Ta) (v : Tb) (o : T₀) :
    ∃ (r' : Sbc) (v' : Sb) (w' : Sc) (o' : S₀),
      matchMap m (0, (p, 0, 0), (u, v, 0), o) = (0, (0, 0, r'), (0, v', w'), o') :=
  ⟨m.ab p, m.c (K.acA (K.G u)), m.b v, m.none o, by
    simp [matchMap, contract, expand, Match.small, topPart]⟩

/-- The homotopy of the first crossing: into `{a', c'}` from `{b}` by the inverse of the turn and
the section. -/
def firstHomotopy (m : Match K L) (ρ : Sc →ₗ[R] Sa) :
    Whole Tabc Tab Tac Tbc Ta Tb Tc T₀ →ₗ[R] Whole Sabc Sab Sac Sbc Sa Sb Sc S₀ where
  toFun := fun ⟨_, _, ⟨_, v, _⟩, _⟩ => (0, (0, L.G (ρ (m.b v)), 0), (0, 0, 0), 0)
  map_add' y z := by ext <;> simp
  map_smul' s y := by ext <;> simp

/-- The map less the boundaries of that homotopy. -/
def correctedMap (m : Match K L) (ρ : Sc →ₗ[R] Sa) :
    Whole Tabc Tab Tac Tbc Ta Tb Tc T₀ →ₗ[R] Whole Sabc Sab Sac Sbc Sa Sb Sc S₀ :=
  matchMap m - (L.total.comp (firstHomotopy m ρ) + (firstHomotopy m ρ).comp K.total)

/-- **The first crossing.**  After the correction a corner without a thick edge at `a` goes to
corners without one at `c'`. -/
theorem correctedMap_smooth_first (m : Match K L) (ρ : Sc →ₗ[R] Sa)
    (hρ : ∀ u, ρ (L.acA (L.G u)) = u) (hρ' : ∀ w, L.acA (L.G (ρ w)) = w)
    (r : Tbc) (v : Tb) (w : Tc) (o : T₀) :
    ∃ (p' : Sab) (u' : Sa) (v' : Sb) (o' : S₀),
      correctedMap m ρ (0, (0, 0, r), (0, v, w), o) = (0, (p', 0, 0), (u', v', 0), o') := by
  have hr : ρ (m.b (K.bcC r)) = L.abB (m.bc r) := by rw [← m.bc_step.1, hρ]
  refine ⟨m.bc r, ρ (m.b v), m.c w, m.none o, ?_⟩
  simp [correctedMap, matchMap, firstHomotopy, contract, expand, Match.small, topPart, total,
    hρ', L.acC_G, hr]
  rfl

/-- **The matching read backwards.** -/
def matchSymm (m : Match K L) : Match L K where
  top := m.topInv
  topInv := m.top
  ab := m.bc.symm
  bc := m.ab.symm
  b := m.c.symm
  c := m.b.symm
  none := m.none.symm
  top_spec := ⟨m.top_spec.2.1, m.top_spec.1, m.top_spec.2.2.2, m.top_spec.2.2.1⟩
  top_step := by
    have hK : ∀ x, K.topPart (m.topInv x) = m.topInv x := fun x => by
      rw [← m.top_spec.2.1 x, K.topPart_topPart, m.top_spec.2.1]
    refine ⟨fun x => ?_, fun x => ?_⟩
    · apply m.bc.injective
      rw [m.bc.apply_symm_apply]
      conv_lhs => rw [← hK x, ← m.top_step.2, m.top_spec.2.2.2]
    · apply m.ab.injective
      rw [m.ab.apply_symm_apply]
      conv_lhs => rw [← hK x, ← m.top_step.1, m.top_spec.2.2.2]
  ab_step := by
    refine ⟨fun x => ?_, fun x => ?_⟩
    · apply m.c.injective
      rw [m.c.apply_symm_apply, ← m.bc_step.2, m.bc.apply_symm_apply]
    · apply m.b.injective
      rw [m.b.apply_symm_apply, ← m.bc_step.1, m.bc.apply_symm_apply]
  bc_step := by
    refine ⟨fun x => ?_, fun x => ?_⟩
    · apply m.c.injective
      rw [m.c.apply_symm_apply, ← m.ab_step.2, m.ab.apply_symm_apply]
    · apply m.b.injective
      rw [m.b.apply_symm_apply, ← m.ab_step.1, m.ab.apply_symm_apply]
  bot_step := by
    refine ⟨fun x => ?_, fun x => ?_⟩
    · apply m.none.injective
      rw [m.none.apply_symm_apply, ← m.bot_step.2, m.c.apply_symm_apply]
    · apply m.none.injective
      rw [m.none.apply_symm_apply, ← m.bot_step.1, m.b.apply_symm_apply]

/-- Read backwards, the small map is the map back. -/
theorem small_matchSymm (m : Match K L) : (matchSymm m).small = m.smallInv :=
  rfl

end FloerLinks.Sweep
