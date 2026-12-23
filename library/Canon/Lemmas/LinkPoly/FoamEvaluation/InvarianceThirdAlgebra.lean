/-
The algebra of a braid-like third Reidemeister move.
-/
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

/-!
# The algebra of a braid-like third move

Near three crossings `a`, `b`, `c` in the order of a braid word the complex over one choice
at the other crossings is a cube of eight modules, one for each set of crossings resolved by a
thick edge, with the steps between them.  If the middle corner `{a, c}` splits by maps `G` from `{a}` and
`H` to `{a, b, c}`, the cube contracts to a smaller one, in which the top is cut down to the
kernel of `H` after the step at `b`.  Cubes whose small forms agree, the two upper pairs and the
two lower corners changing places, are homotopy equivalent.

* `GlFoam.BraidCube`: the cube, with `total`, `homotopy`, `contract` and `expand`.
* `GlFoam.BraidCube.Match`: two cubes have the same small form.
* `GlFoam.BraidCube.Match.exists_maps`: the maps and homotopies of an equivalence.
-/

namespace GlFoam

variable (R : Type*) [CommRing R]

/-- A cube of modules at three crossings, with the maps that split its middle corner `{a, c}`.
Steps are named by their source and the crossing that loses its thick edge; they carry no signs. -/
structure BraidCube (Tabc Tab Tac Tbc Ta Tb Tc T₀ : Type*)
    [AddCommGroup Tabc] [Module R Tabc] [AddCommGroup Tab] [Module R Tab]
    [AddCommGroup Tac] [Module R Tac] [AddCommGroup Tbc] [Module R Tbc]
    [AddCommGroup Ta] [Module R Ta] [AddCommGroup Tb] [Module R Tb]
    [AddCommGroup Tc] [Module R Tc] [AddCommGroup T₀] [Module R T₀] where
  /-- The step at `a` from `{a, b, c}`. -/
  abcA : Tabc →ₗ[R] Tbc
  /-- The step at `b` from `{a, b, c}`. -/
  abcB : Tabc →ₗ[R] Tac
  /-- The step at `c` from `{a, b, c}`. -/
  abcC : Tabc →ₗ[R] Tab
  /-- The step at `a` from `{a, b}`. -/
  abA : Tab →ₗ[R] Tb
  /-- The step at `b` from `{a, b}`. -/
  abB : Tab →ₗ[R] Ta
  /-- The step at `a` from `{a, c}`. -/
  acA : Tac →ₗ[R] Tc
  /-- The step at `c` from `{a, c}`. -/
  acC : Tac →ₗ[R] Ta
  /-- The step at `b` from `{b, c}`. -/
  bcB : Tbc →ₗ[R] Tc
  /-- The step at `c` from `{b, c}`. -/
  bcC : Tbc →ₗ[R] Tb
  /-- The step from `{a}`. -/
  aA : Ta →ₗ[R] T₀
  /-- The step from `{b}`. -/
  bB : Tb →ₗ[R] T₀
  /-- The step from `{c}`. -/
  cC : Tc →ₗ[R] T₀
  /-- The part of the middle corner over `{a}`. -/
  G : Ta →ₗ[R] Tac
  /-- The part of the middle corner under `{a, b, c}`. -/
  H : Tac →ₗ[R] Tabc
  /-- The squares at the top commute. -/
  square_top : (∀ x, abA (abcC x) = bcC (abcA x)) ∧ (∀ x, abB (abcC x) = acC (abcB x)) ∧
    ∀ x, bcB (abcA x) = acA (abcB x)
  /-- The squares at the bottom commute. -/
  square_bot : (∀ x, bB (abA x) = aA (abB x)) ∧ (∀ x, cC (acA x) = aA (acC x)) ∧
    ∀ x, bB (bcC x) = cC (bcB x)
  /-- `G` is a section of the step at `c`. -/
  acC_G : ∀ x, acC (G x) = x
  /-- `G` is a section of the step at `a`, up to the names of the lower corners. -/
  acA_G : ∀ x, aA x = cC (acA (G x))
  /-- `H` vanishes on the part over `{a}`. -/
  H_G : ∀ x, H (G x) = 0
  /-- `H` is a retraction of the step at `b` on its image. -/
  H_abcB_H : ∀ x, H (abcB (H x)) = H x
  /-- The two parts make up the middle corner. -/
  complete : ∀ x, x - G (acC x) - abcB (H x) + G (acC (abcB (H x))) = 0

namespace BraidCube

variable {R} {Tabc Tab Tac Tbc Ta Tb Tc T₀ : Type*}
  [AddCommGroup Tabc] [Module R Tabc] [AddCommGroup Tab] [Module R Tab]
  [AddCommGroup Tac] [Module R Tac] [AddCommGroup Tbc] [Module R Tbc]
  [AddCommGroup Ta] [Module R Ta] [AddCommGroup Tb] [Module R Tb]
  [AddCommGroup Tc] [Module R Tc] [AddCommGroup T₀] [Module R T₀]
  (K : BraidCube R Tabc Tab Tac Tbc Ta Tb Tc T₀)

/-- The whole cube. -/
abbrev Whole (Tabc Tab Tac Tbc Ta Tb Tc T₀ : Type*) : Type _ :=
  Tabc × (Tab × Tac × Tbc) × (Ta × Tb × Tc) × T₀

/-- The small cube. -/
abbrev Small (Tabc Tab Tbc Tb Tc T₀ : Type*) : Type _ :=
  Tabc × (Tab × Tbc) × (Tb × Tc) × T₀

/-- The differential of the cube, with the signs of the order `a`, `b`, `c`. -/
def total : Whole Tabc Tab Tac Tbc Ta Tb Tc T₀ →ₗ[R] Whole Tabc Tab Tac Tbc Ta Tb Tc T₀ where
  toFun := fun ⟨x, ⟨p, q, r⟩, ⟨u, v, w⟩, _⟩ =>
    (0, (K.abcC x, -K.abcB x, K.abcA x),
      (-K.abB p - K.acC q, K.abA p - K.bcC r, K.acA q + K.bcB r),
      K.aA u + K.bB v + K.cC w)
  map_add' y z := by ext <;> simp <;> abel
  map_smul' s y := by ext <;> simp [smul_add, smul_sub]

/-- The homotopy that removes the middle corner. -/
def homotopy :
    Whole Tabc Tab Tac Tbc Ta Tb Tc T₀ →ₗ[R] Whole Tabc Tab Tac Tbc Ta Tb Tc T₀ where
  toFun := fun ⟨_, ⟨_, q, _⟩, ⟨u, _, _⟩, _⟩ => (-K.H q, (0, -K.G u, 0), (0, 0, 0), 0)
  map_add' y z := by ext <;> simp [add_comm]
  map_smul' s y := by ext <;> simp

/-- The idempotent onto the kernel at the top. -/
def topPart : Tabc →ₗ[R] Tabc :=
  LinearMap.id - K.H.comp K.abcB

/-- The differential of the small cube. -/
def smallTotal : Small Tabc Tab Tbc Tb Tc T₀ →ₗ[R] Small Tabc Tab Tbc Tb Tc T₀ where
  toFun := fun ⟨x, ⟨p, r⟩, ⟨v, w⟩, _⟩ =>
    (0, (K.abcC (K.topPart x), K.abcA (K.topPart x)),
      (K.abA p - K.bcC r, -(K.acA (K.G (K.abB p))) + K.bcB r), K.bB v + K.cC w)
  map_add' y z := by ext <;> simp <;> abel
  map_smul' s y := by ext <;> simp [smul_add, smul_sub]

/-- The projection of the cube onto the small one. -/
def contract : Whole Tabc Tab Tac Tbc Ta Tb Tc T₀ →ₗ[R] Small Tabc Tab Tbc Tb Tc T₀ where
  toFun := fun ⟨x, ⟨p, q, r⟩, ⟨u, v, w⟩, o⟩ =>
    (K.topPart x, (p + K.abcC (K.H q), r + K.abcA (K.H q)), (v, w + K.acA (K.G u)), o)
  map_add' y z := by ext <;> simp <;> abel
  map_smul' s y := by ext <;> simp [smul_add]

/-- The inclusion of the small cube. -/
def expand : Small Tabc Tab Tbc Tb Tc T₀ →ₗ[R] Whole Tabc Tab Tac Tbc Ta Tb Tc T₀ where
  toFun := fun ⟨x, ⟨p, r⟩, ⟨v, w⟩, o⟩ =>
    (K.topPart x, (p, -K.G (K.abB p), r), (0, v, w), o)
  map_add' y z := by ext <;> simp [add_comm]
  map_smul' s y := by ext <;> simp

/-- The idempotent fixes the kernel. -/
theorem topPart_topPart (x : Tabc) : K.topPart (K.topPart x) = K.topPart x := by
  simp [topPart, K.H_abcB_H]

/-- `H` vanishes on the kernel after the step at `b`. -/
theorem H_abcB_topPart (x : Tabc) : K.H (K.abcB (K.topPart x)) = 0 := by
  simp [topPart, K.H_abcB_H]

/-- The steps at `a` and `c` differ on the middle corner as on the part under `{a, b, c}`. -/
theorem acA_eq (q : Tac) :
    K.acA q - K.acA (K.G (K.acC q)) =
      K.bcB (K.abcA (K.H q)) - K.acA (K.G (K.abB (K.abcC (K.H q)))) := by
  rw [K.square_top.2.2, K.square_top.2.1]
  have h := congrArg K.acA (K.complete q)
  simp only [map_sub, map_add, map_zero] at h
  rw [← sub_eq_zero, ← h]
  abel

/-- The projection commutes with the differentials. -/
theorem contract_total (y : Whole Tabc Tab Tac Tbc Ta Tb Tc T₀) :
    K.contract (K.total y) = K.smallTotal (K.contract y) := by
  obtain ⟨x, ⟨p, q, r⟩, ⟨u, v, w⟩, o⟩ := y
  simp only [contract, smallTotal, total, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]
  refine ⟨map_zero _, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [K.topPart_topPart]
    simp [topPart]
    abel
  · rw [K.topPart_topPart]
    simp [topPart]
    abel
  · simp [K.square_top.1]
  · have h := K.acA_eq q
    rw [sub_eq_sub_iff_add_eq_add] at h
    simp only [map_add, map_sub, map_neg]
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel
  · rw [map_add, ← K.acA_G]
    abel

/-- The inclusion commutes with the differentials. -/
theorem total_expand (z : Small Tabc Tab Tbc Tb Tc T₀) :
    K.total (K.expand z) = K.expand (K.smallTotal z) := by
  obtain ⟨x, ⟨p, r⟩, ⟨v, w⟩, o⟩ := z
  simp only [expand, smallTotal, total, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]
  refine ⟨?_, ⟨trivial, ?_, trivial⟩, ⟨?_, trivial, ?_⟩, ?_⟩
  · rw [map_zero]
  · have h := K.complete (K.abcB (K.topPart x))
    rw [K.H_abcB_topPart, map_zero, map_zero, map_zero, sub_zero, add_zero, sub_eq_zero] at h
    simp only [K.square_top.2.1]
    rw [← h]
  · simp [K.acC_G]
  · simp
  · simp

/-- The composite is one less the boundaries of the homotopy. -/
theorem expand_contract (y : Whole Tabc Tab Tac Tbc Ta Tb Tc T₀) :
    K.expand (K.contract y) = y - K.total (K.homotopy y) - K.homotopy (K.total y) := by
  obtain ⟨x, ⟨p, q, r⟩, ⟨u, v, w⟩, o⟩ := y
  simp only [expand, contract, homotopy, total, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_sub_mk,
    Prod.mk.injEq]
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [K.topPart_topPart]
    simp [topPart]
  · simp
  · have h := K.complete q
    simp only [map_add, map_sub, map_neg, K.square_top.2.1]
    rw [← sub_eq_zero, ← neg_eq_zero]
    rw [← h]
    abel
  · simp
  · simp [K.acC_G]
  · simp
  · simp
  · simp [K.acA_G]

/-- The other composite is the idempotent at the top. -/
theorem contract_expand (z : Small Tabc Tab Tbc Tb Tc T₀) :
    K.contract (K.expand z) = (K.topPart z.1, z.2) := by
  obtain ⟨x, ⟨p, r⟩, ⟨v, w⟩, o⟩ := z
  simp [contract, expand, K.topPart_topPart, K.H_G]

/-- The differential of the small cube lands in the kernel at the top. -/
theorem topPart_smallTotal (z : Small Tabc Tab Tbc Tb Tc T₀) :
    K.topPart (K.smallTotal z).1 = (K.smallTotal z).1 := by
  simp [smallTotal]

/-- The inclusion sees only the kernel at the top. -/
theorem expand_topPart (z : Small Tabc Tab Tbc Tb Tc T₀) :
    K.expand (K.topPart z.1, z.2) = K.expand z := by
  obtain ⟨x, ⟨p, r⟩, ⟨v, w⟩, o⟩ := z
  simp [expand, K.topPart_topPart]

section Match

variable {Sabc Sab Sac Sbc Sa Sb Sc S₀ : Type*}
  [AddCommGroup Sabc] [Module R Sabc] [AddCommGroup Sab] [Module R Sab]
  [AddCommGroup Sac] [Module R Sac] [AddCommGroup Sbc] [Module R Sbc]
  [AddCommGroup Sa] [Module R Sa] [AddCommGroup Sb] [Module R Sb]
  [AddCommGroup Sc] [Module R Sc] [AddCommGroup S₀] [Module R S₀]
  (L : BraidCube R Sabc Sab Sac Sbc Sa Sb Sc S₀)

/-- Two cubes have the same small form, the upper pairs and the lower corners changing places. -/
structure Match where
  /-- The map at the top. -/
  top : Tabc →ₗ[R] Sabc
  /-- The map back at the top. -/
  topInv : Sabc →ₗ[R] Tabc
  /-- The first upper pair goes to the last. -/
  ab : Tab ≃ₗ[R] Sbc
  /-- The last upper pair goes to the first. -/
  bc : Tbc ≃ₗ[R] Sab
  /-- The middle lower corner goes to the last. -/
  b : Tb ≃ₗ[R] Sc
  /-- The last lower corner goes to the middle. -/
  c : Tc ≃ₗ[R] Sb
  /-- The bottom. -/
  none : T₀ ≃ₗ[R] S₀
  /-- The maps at the top live on the kernels and are inverse to each other there. -/
  top_spec : (∀ x, L.topPart (top (K.topPart x)) = top x) ∧
    (∀ x, K.topPart (topInv (L.topPart x)) = topInv x) ∧
    (∀ x, topInv (top x) = K.topPart x) ∧ ∀ x, top (topInv x) = L.topPart x
  /-- The steps from the top agree. -/
  top_step : (∀ x, L.abcA (top x) = ab (K.abcC (K.topPart x))) ∧
    ∀ x, L.abcC (top x) = bc (K.abcA (K.topPart x))
  /-- The steps from the first pair agree. -/
  ab_step : (∀ x, L.bcB (ab x) = b (K.abA x)) ∧ ∀ x, L.bcC (ab x) = c (K.acA (K.G (K.abB x)))
  /-- The steps from the last pair agree. -/
  bc_step : (∀ x, L.acA (L.G (L.abB (bc x))) = b (K.bcC x)) ∧ ∀ x, L.abA (bc x) = c (K.bcB x)
  /-- The last steps agree. -/
  bot_step : (∀ x, L.cC (b x) = none (K.bB x)) ∧ ∀ x, L.bB (c x) = none (K.cC x)

variable {K L} (m : Match K L)

/-- The map of small cubes. -/
def Match.small : Small Tabc Tab Tbc Tb Tc T₀ →ₗ[R] Small Sabc Sab Sbc Sb Sc S₀ where
  toFun := fun ⟨x, ⟨p, r⟩, ⟨v, w⟩, o⟩ => (m.top x, (m.bc r, m.ab p), (m.c w, m.b v), m.none o)
  map_add' y z := by ext <;> simp
  map_smul' s y := by ext <;> simp

/-- The map back. -/
def Match.smallInv : Small Sabc Sab Sbc Sb Sc S₀ →ₗ[R] Small Tabc Tab Tbc Tb Tc T₀ where
  toFun := fun ⟨x, ⟨p, r⟩, ⟨v, w⟩, o⟩ =>
    (m.topInv x, (m.ab.symm r, m.bc.symm p), (m.b.symm w, m.c.symm v), m.none.symm o)
  map_add' y z := by ext <;> simp
  map_smul' s y := by ext <;> simp

/-- The map of small cubes commutes with the differentials. -/
theorem Match.small_smallTotal (z : Small Tabc Tab Tbc Tb Tc T₀) :
    m.small (K.smallTotal z) = L.smallTotal (m.small z) := by
  obtain ⟨x, ⟨p, r⟩, ⟨v, w⟩, o⟩ := z
  have htop : L.topPart (m.top x) = m.top x := by
    rw [← m.top_spec.1 x, L.topPart_topPart, m.top_spec.1]
  simp only [Match.small, smallTotal, LinearMap.coe_mk, AddHom.coe_mk, htop, Prod.mk.injEq,
    map_zero, map_add, map_sub, map_neg, m.top_step.1, m.top_step.2, m.ab_step.1, m.ab_step.2,
    m.bc_step.1, m.bc_step.2, m.bot_step.1, m.bot_step.2]
  refine ⟨trivial, trivial, ⟨?_, ?_⟩, ?_⟩ <;> abel

/-- The map back lands in the kernel at the top. -/
theorem Match.top_smallInv (z : Small Sabc Sab Sbc Sb Sc S₀) :
    K.topPart (m.smallInv z).1 = (m.smallInv z).1 := by
  show K.topPart (m.topInv z.1) = m.topInv z.1
  rw [← m.top_spec.2.1 z.1, K.topPart_topPart, m.top_spec.2.1]

/-- The composite of the maps of small cubes is the idempotent at the top. -/
theorem Match.smallInv_small (z : Small Tabc Tab Tbc Tb Tc T₀) :
    m.smallInv (L.topPart (m.small z).1, (m.small z).2) = (K.topPart z.1, z.2) := by
  obtain ⟨x, ⟨p, r⟩, ⟨v, w⟩, o⟩ := z
  have htop : L.topPart (m.top x) = m.top x := by
    rw [← m.top_spec.1 x, L.topPart_topPart, m.top_spec.1]
  simp [Match.small, Match.smallInv, htop, m.top_spec.2.2.1]

/-- The other composite is the idempotent at the other top. -/
theorem Match.small_smallInv (z : Small Sabc Sab Sbc Sb Sc S₀) :
    m.small (K.topPart (m.smallInv z).1, (m.smallInv z).2) = (L.topPart z.1, z.2) := by
  obtain ⟨x, ⟨p, r⟩, ⟨v, w⟩, o⟩ := z
  have htop : K.topPart (m.topInv x) = m.topInv x := by
    rw [← m.top_spec.2.1 x, K.topPart_topPart, m.top_spec.2.1]
  simp [Match.small, Match.smallInv, htop, m.top_spec.2.2.2]

include m in
/-- **The equivalence.**  Matched cubes have maps in both directions that commute with the
differentials, with composites one less the boundaries of the homotopies. -/
theorem Match.exists_maps :
    ∃ (f : Whole Tabc Tab Tac Tbc Ta Tb Tc T₀ →ₗ[R] Whole Sabc Sab Sac Sbc Sa Sb Sc S₀)
      (g : Whole Sabc Sab Sac Sbc Sa Sb Sc S₀ →ₗ[R] Whole Tabc Tab Tac Tbc Ta Tb Tc T₀),
      f = L.expand.comp (m.small.comp K.contract) ∧
      g = K.expand.comp (m.smallInv.comp L.contract) ∧
      (∀ y, f (K.total y) = L.total (f y)) ∧ (∀ y, g (L.total y) = K.total (g y)) ∧
      (∀ y, g (f y) = y - K.total (K.homotopy y) - K.homotopy (K.total y)) ∧
      ∀ y, f (g y) = y - L.total (L.homotopy y) - L.homotopy (L.total y) := by
  refine ⟨_, _, rfl, rfl, fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · simp only [LinearMap.comp_apply, K.contract_total, m.small_smallTotal, L.total_expand]
  · simp only [LinearMap.comp_apply, L.contract_total]
    have hz : (L.topPart (L.contract y).1, (L.contract y).2) = L.contract y :=
      Prod.ext (L.topPart_topPart y.1) rfl
    generalize L.contract y = z at hz ⊢
    set w := m.smallInv z with hw
    have hwK : (K.topPart w.1, w.2) = w :=
      Prod.ext (by rw [hw]; exact m.top_smallInv z) rfl
    have hsmall : m.small w = z := by
      rw [← hwK, hw, m.small_smallInv, hz]
    have hfix : (K.topPart (K.smallTotal w).1, (K.smallTotal w).2) = K.smallTotal w :=
      Prod.ext (K.topPart_smallTotal w) rfl
    have h := m.smallInv_small (K.smallTotal w)
    rw [m.small_smallTotal, hsmall, hfix,
      show (L.topPart (L.smallTotal z).1, (L.smallTotal z).2) = L.smallTotal z from
        Prod.ext (L.topPart_smallTotal z) rfl] at h
    rw [h, K.total_expand]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      L.contract_expand, m.smallInv_small, K.expand_topPart, K.expand_contract]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      K.contract_expand, m.small_smallInv, L.expand_topPart, L.expand_contract]

end Match

end BraidCube

end GlFoam
