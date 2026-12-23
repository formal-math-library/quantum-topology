/-
The automorphisms of the vectors of a curve bundle.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Orbibundle
import Canon.Lemmas.GromovWitten.CurveBundle.Scalars
import Mathlib.GroupTheory.Index

/-!
# The automorphisms of the vectors of a curve bundle

An automorphism of a vector over a stable curve is an automorphism of the curve that fixes the
vector.  The automorphisms are as many as in the orbibundle.

## Main definitions

* `GromovWitten.CurveBundle.stabilizer`: the automorphisms of a vector.
* `GromovWitten.CurveBundle.Total.stabilizerCard`: their number.

## Main results

* `GromovWitten.CurveBundle.stabilizerCard_orbibundle`: the number in the orbibundle.
-/

open StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

/-- Two actions of a finite group for which a point has the same orbit have stabilisers of the same
order. -/
theorem card_stabilizer_eq_of_orbit_eq {G Y : Type*} [Group G] [Finite G]
    (ρ ρ' : G →* Equiv.Perm Y) {y : Y} (h : ∀ z, (∃ γ, ρ γ y = z) ↔ ∃ γ, ρ' γ y = z) :
    Nat.card {γ // ρ γ y = y} = Nat.card {γ // ρ' γ y = y} := by
  have key (ρ : G →* Equiv.Perm Y) :
      Nat.card {γ // ρ γ y = y} * {z | ∃ γ, ρ γ y = z}.ncard = Nat.card G := by
    let := MulAction.compHom Y ρ
    rw [← (MulAction.stabilizer G y).card_mul_index, MulAction.index_stabilizer]
    rfl
  have h1 := key ρ
  simp only [h] at h1
  have h2 := h1.trans (key ρ').symm
  refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero fun h0 => ?_) h2
  rw [h0, mul_zero] at h1
  exact Nat.card_pos.ne h1

namespace CurveBundle

variable {g n : ℕ} {C C' : StableNodalCurve g n}

section

variable {ι : Type} {w : ι → ℕ} (V : CurveBundle g n w)

/-- **The automorphisms of a vector** over a curve: those of the curve that fix it. -/
def stabilizer (v : V.fibre C) : Set (RiemannSurface.Biholomorph C.carrier C.carrier) :=
  {e | ∃ he : IsNodalIso C C e, V.map e he v = v}

/-- Isomorphic vectors have the same number of automorphisms. -/
theorem card_stabilizer_map {e : RiemannSurface.Biholomorph C.carrier C'.carrier}
    (he : IsNodalIso C C' e) (v : V.fibre C) :
    Nat.card (V.stabilizer (V.map e he v)) = Nat.card (V.stabilizer v) := by
  refine Nat.card_congr
    { toFun a := ⟨biholTrans (biholTrans e a.1) (biholSymm e),
        (he.trans a.2.choose).trans he.symm, ?_⟩
      invFun a := ⟨biholTrans (biholTrans (biholSymm e) a.1) e,
        (he.symm.trans a.2.choose).trans he, ?_⟩
      left_inv a := ?_
      right_inv a := ?_ }
  · rw [V.map_trans _ _ (he.trans a.2.choose) he.symm, V.map_trans _ _ he a.2.choose,
      a.2.choose_spec, V.map_symm_map]
  · rw [V.map_trans _ _ (he.symm.trans a.2.choose) he, V.map_trans _ _ he.symm a.2.choose,
      V.map_symm_map, a.2.choose_spec]
  all_goals
    refine Subtype.ext (biholomorph_toEquiv_injective (Equiv.ext fun x => ?_))
    simp [biholTrans, biholSymm]

variable {V} in
/-- **The number of automorphisms of a vector.** -/
def Total.stabilizerCard : V.Total → ℕ :=
  Quotient.lift (fun x => Nat.card (V.stabilizer x.2)) fun _ _ ⟨_, he, h⟩ => by
    rw [← h, V.card_stabilizer_map he]

variable {V} in
/-- The scalars respect the number of automorphisms. -/
theorem Total.stabilizerCard_smul {t : ℂ} (ht : t ≠ 0) (x : V.Total) :
    (t • x).stabilizerCard = x.stabilizerCard := by
  obtain ⟨C, v, rfl⟩ := x.exists_mk
  obtain ⟨φ, hφ⟩ := V.exists_frame C
  have h1 (u u' : V.fibre C) : V.dilate C t u = V.dilate C t u' ↔ u = u' := by
    rw [← φ.injective.eq_iff, ← φ.injective.eq_iff, funext_iff, funext_iff]
    exact forall_congr' fun i => by rw [hφ, hφ, mul_right_inj' (pow_ne_zero _ ht)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun e => exists_congr fun he => ?_)
  rw [V.map_dilate, h1]

end

variable {d r : ℕ} {c : OrbifoldChart d (StableNodalCurve.Moduli g n)} {w : Fin r → ℕ}
  (V : CurveBundle g n w) (X : CurveChart c) {v : V.fibre C}

/-- Over a chart of curves the automorphisms of a vector are the elements of the group that fix
it. -/
theorem card_cocycle_eq {y : Fin r → ℂ} (hy : V.ofChart X (0, y) = .mk v) :
    Nat.card {γ : c.G // V.cocycle X γ 0 y = y} = Nat.card (V.stabilizer v) := by
  have h0 := c.zero_mem
  obtain ⟨η, hη, rfl⟩ := Total.mk_eq_mk_iff.1 hy
  rw [card_stabilizer_map]
  have key {e : RiemannSurface.Biholomorph (X.curve 0).carrier (X.curve 0).carrier}
      (he : IsNodalIso _ _ e) : V.cocycle X (X.cls 0 0 e) 0 y = y ↔
        V.map e he ((V.frame X.discs X.normalises (X.param 0)).symm y) =
          (V.frame X.discs X.normalises (X.param 0)).symm y := by
    rw [← V.transition_eq_cocycle X h0 h0 he, transition_apply, ← LinearEquiv.eq_symm_apply]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun e => ⟨X.cls 0 0 e.1, (key e.2.choose).2 e.2.choose_spec⟩)
    ⟨fun e e' h => Subtype.ext (X.eq_of_cls_eq 0 h0 0 h0 _ _ e.2.choose e'.2.choose
      (congrArg Subtype.val h)), fun γ => ?_⟩)).symm
  have h1 := X.exists_iso γ.1 0 h0
  rw [map_zero] at h1
  obtain ⟨e, he, hγ⟩ := h1
  exact ⟨⟨e, he, (key he).1 (hγ ▸ γ.2)⟩, Subtype.ext hγ⟩

/-- In a chart of the total space they are as many. -/
theorem card_stabilizer_eq {K : OrbibundleChart (Total.proj : V.Total → _) c r}
    (hK : ∀ z, K.toFun (0, z) = V.ofChart X (0, z)) {y : Fin r → ℂ} (hy : K.toFun (0, y) = .mk v) :
    Nat.card {γ // K.rep γ y = y} = Nat.card (V.stabilizer v) := by
  rw [← V.card_cocycle_eq X ((hK y).symm.trans hy)]
  let perm (ρ : c.G →* ((Fin r → ℂ) ≃L[ℂ] (Fin r → ℂ))) : c.G →* Equiv.Perm (Fin r → ℂ) :=
    ⟨⟨fun γ => (ρ γ).toEquiv, Equiv.ext fun y => DFunLike.congr_fun (map_one ρ) y⟩,
      fun γ δ => Equiv.ext fun y => DFunLike.congr_fun (map_mul ρ γ δ) y⟩
  refine card_stabilizer_eq_of_orbit_eq (perm K.rep) (perm (V.rep X)) fun z => ?_
  have h1 := K.eq_iff 0 K.zero_mem 0 K.zero_mem y z
  rw [hK, hK, V.ofChart_eq_ofChart_iff X c.zero_mem c.zero_mem] at h1
  simp only [map_zero, true_and] at h1
  exact h1.symm

/-- **The number of automorphisms of a vector** is that in the orbibundle. -/
theorem stabilizerCard_orbibundle (hw : ∀ i, 0 < w i) (hg : 2 < 2 * g + n) (x : V.Total) :
    (V.orbibundle hw hg).stabilizerCard x = x.stabilizerCard := by
  obtain ⟨C, v, rfl⟩ := x.exists_mk
  obtain ⟨-, A, hA, hA'⟩ := (V.exists_orbibundleChart (curveChart hg (.mk C))).choose_spec 0
    (V.exists_orbibundleChart (curveChart hg (.mk C))).choose.zero_mem
  refine V.card_stabilizer_eq (curveChart hg (.mk C)) (fun z => (hA' z).trans ?_)
    ((V.orbibundle hw hg).exists_eq (.mk v)).choose_spec
  exact congrArg (fun z => V.ofChart _ (0, z))
    (A.symm_apply_eq.2 (DFunLike.congr_fun (hA.trans (V.average_zero _)) z).symm)

end CurveBundle

end GromovWitten
