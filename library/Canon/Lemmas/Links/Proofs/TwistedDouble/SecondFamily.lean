import Canon.Lemmas.Links.TwistedDouble.SectorModule
import Canon.Lemmas.TensorCat.MignardSchauenburg.Objects

/-!
# The second family of central objects for a semidirect product of two cyclic groups

Let `G` be the semidirect product of `ZMod q` by `ZMod p` for two primes, in the coordinates of a
`TensorCat.MignardSchauenburg.Frame`, and let `ω` be a 3-cocycle inflated from the quotient
`ZMod p`. The objects `TensorCat.MignardSchauenburg.Frame.jObj` of the Drinfeld centre of `Vec_G^ω`
belong to pairs `(x, y)` of elements of `ZMod q`. The modules over the twisted quantum double
`D^ω G` that they give are the induced modules `Published.TwistedDouble.inducedModule` of the
element `(x, 0)` of `G`.

## Main results

* `Published.Links.SecondFamily.nonempty_iso_inducedModule`: for `x ≠ 0` the module is induced from
  the character `(z, 0) ↦ exp (2πi y z / q)` of the centralizer of `(x, 0)`.
* `Published.Links.SecondFamily.nonempty_iso_inducedModule_one`: for `x = 0` it is induced from the
  representation of `G` by the matrices `TensorCat.MignardSchauenburg.Frame.jRep`.
-/

open CategoryTheory groupCohomology TensorCat TensorCat.MignardSchauenburg

noncomputable section

namespace Published.Links.SecondFamily

open Published.TwistedDouble

/-- The module of a sector datum is induced from a projective representation `μ` of dimension one of
the centralizer of `g` if the degrees are the conjugates of `g`, only the basis vector `i₀` has the
degree `g`, and `μ` is given by the half-braiding at `i₀`. -/
theorem nonempty_iso_lineRep {p : ℕ} [NeZero p] {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {π : G →* Multiplicative (ZMod p)} {S : Sector π} {u : ℕ}
    (hω : IsNormalizedMulCocycle₃ fun a b c => (inflCocycle π u).1 a b c) {i₀ : S.ι} {g : G}
    (hg : S.deg i₀ = g) (h₀ : ∀ i, S.deg i = g → i = i₀) {μ : Subgroup.centralizer {g} → ℂˣ}
    (hμ : ∀ c, (μ c : ℂ) = (Sector.phase u S.k (c : G) π : ℂ) * S.N c i₀ i₀)
    (h : ∀ c d, μ c * μ d =
      stabilizerCocycle (onTriples (inflCocycle π u)) g c d * μ (c * d))
    (hdeg : ∀ i, IsConj g (S.deg i)) :
    Nonempty (centerModule hω (S.obj u) ≅ inducedModule g (lineRep μ h) hω) := by
  subst hg
  exact ⟨sectorIsoLine hω h₀ hμ hdeg⟩

variable {G : Type} [Group G] {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (F : Frame G p q)
  {x : ZMod q} (hx : x ≠ 0) (y : ZMod q) (u : ℕ)

include hx in
/-- For `x ≠ 0` the elements of the centralizer of `(x, 0)` have the second coordinate `0`. -/
theorem coord_snd_eq_zero (c : Subgroup.centralizer {F.elem x 0}) : (F.coord c).2 = 0 := by
  have h := congrArg (fun g => (F.coord g).1) (Subgroup.mem_centralizer_singleton_iff.1 c.2)
  simp only [F.coord_mul', F.coord_elem, F.act_zero, one_mul] at h
  by_contra h0
  refine F.act_ne_one h0 (mul_right_cancel₀ hx ?_)
  linear_combination h

variable (x) in
/-- The character `(z, 0) ↦ exp (2πi y z / q)` of the centralizer of `(x, 0)`. -/
def character (c : Subgroup.centralizer {F.elem x 0}) : ℂˣ :=
  rootChar q (y * (F.coord c).1)

include hx in
/-- The 2-cocycle of `(x, 0)` is trivial for `x ≠ 0`, and `character` is multiplicative. -/
theorem character_mul (c d : Subgroup.centralizer {F.elem x 0}) :
    character F x y c * character F x y d =
      stabilizerCocycle (onTriples (inflCocycle F.proj u)) (F.elem x 0) c d *
        character F x y (c * d) := by
  have h0 : F.proj (F.elem x 0) = 1 := congrArg Multiplicative.ofAdd (by rw [F.coord_elem])
  have hc (c : Subgroup.centralizer {F.elem x 0}) : F.proj (c : G) = 1 :=
    congrArg Multiplicative.ofAdd (coord_snd_eq_zero F hx c)
  have h : stabilizerCocycle (onTriples (inflCocycle F.proj u)) (F.elem x 0) c d = 1 := by
    simp only [stabilizerCocycle, onTriples, inflCocycle]
    rw [VecG.inflatedCocycle_of_map_eq_one_left _ _ _ h0,
      VecG.inflatedCocycle_of_map_eq_one_left _ _ _ (hc c),
      VecG.inflatedCocycle_of_map_eq_one_left _ _ _ (hc c), inv_one, one_mul, one_mul]
  rw [h, one_mul, character, character, character, ← AddChar.map_add_eq_mul, Subgroup.coe_mul,
    F.coord_mul', coord_snd_eq_zero F hx c, F.act_zero, one_mul, mul_add]

variable [Fintype G] [DecidableEq G] {u}
  (hω : IsNormalizedMulCocycle₃ fun a b c => (inflCocycle F.proj u).1 a b c)

/-- **The second family, for `x ≠ 0`.** The module over `D^ω G` of the central object
`TensorCat.MignardSchauenburg.Frame.jObj` of `x` and `y` is the module
`Published.TwistedDouble.inducedModule` induced from the character `(z, 0) ↦ exp (2πi y z / q)` of
the centralizer of `(x, 0)`. -/
theorem nonempty_iso_inducedModule : Nonempty (centerModule hω (F.jObj u x y) ≅
    inducedModule (F.elem x 0) (lineRep (character F x y) (character_mul F hx y u)) hω) := by
  refine nonempty_iso_lineRep (i₀ := (0 : ZMod p)) hω ?_ (fun i hi => ?_) (fun c => ?_)
    (character_mul F hx y u) fun i => ?_
  · change F.elem ((F.act 0 : ZMod q) * x) 0 = _
    rw [F.act_zero, one_mul]
  · by_contra h0
    refine F.act_ne_one h0 (mul_right_cancel₀ hx ?_)
    simpa using congrArg (fun g => (F.coord g).1) hi
  · rw [Sector.phase_zero, Units.val_one, one_mul, F.jSector_N_apply, coord_snd_eq_zero F hx c,
      if_pos (sub_zero 0), neg_zero, F.act_zero, one_mul, character]
  · refine isConj_iff.2 ⟨F.elem 0 i, mul_inv_eq_iff_eq_mul.2 (F.coord.injective ?_)⟩
    simp [F.coord_mul']

/-- **The second family, for `x = 0`.** The module over `D^ω G` of the central object
`TensorCat.MignardSchauenburg.Frame.jObj` of `0` and `y` is the module
`Published.TwistedDouble.inducedModule` induced from the representation of `G`, the centralizer of
`1`, by the matrices `TensorCat.MignardSchauenburg.Frame.jRep`. -/
theorem nonempty_iso_inducedModule_one : Nonempty (centerModule hω (F.jObj u 0 y) ≅
    inducedModule 1 (unitRep (F.jSector 0 y) hω) hω) :=
  ⟨sectorIsoUnit hω fun i => F.coord.injective (by rw [F.coord_elem, mul_zero, F.coord_one])⟩

end Published.Links.SecondFamily
