import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Surface.GenusTwo.TwistKernel

/-!
# Trivial classes among the words in six plumbed twists

A word in the twists along six plumbed bands on a surface of genus two whose half twists are the
conjugation by an element of the orbifold group has trivial mapping class exactly when that
element is even.  So words with the same half twists have the same class.

## Main results

* `FurtherProofs.DInvariant.Surface.GenusTwo.IsPlumbed.mk_twistWord_eq_one`: even conjugations.
* `FurtherProofs.DInvariant.Surface.GenusTwo.IsPlumbed.mk_twistWord_eq`: the same half twists.
* `FurtherProofs.DInvariant.Surface.GenusTwo.IsPlumbed.mk_twistWord_ne_one`: odd conjugations.
-/

open scoped Manifold ContDiff

open Set Function

open Canon (SimpleClosedCurve IsTransverseChain)

noncomputable section

namespace FurtherProofs.DInvariant.Surface.GenusTwo.IsPlumbed

open _root_.Surface _root_.Surface.GenusTwo

open FurtherProofs.DInvariant

variable {T : Canon.ClosedOrientedManifold 2} {b : ℕ → ℝ × ℝ → T.carrier} {t : ℕ → ℝ} {ε : ℝ}
  (H : IsPlumbed b t ε 5) {c : ℕ → SimpleClosedCurve (𝓡 2) T.carrier}
  (hc : IsTransverseChain c 4) (hb : ∀ i ≤ 5, range (fun x => b i (x, 0)) = (c i).range)
  (hS : Canon.IsSurfaceOfType 2 0 T.carrier)

include hc hb hS

/-- A word that acts as the conjugation by an even element has trivial class. -/
theorem mk_twistWord_eq_one {w : FreeGroup (Fin 6)} {u : SphereOrbifold 5}
    (hu : SphereOrbifold.parity u = 1) (h : halfTwistWord w = MulAut.conj u) :
    Canon.MappingClassGroup.mk T.orientation ∅ (H.twistWord w) = 1 := by
  obtain ⟨ι, hinj, hran, hι⟩ := H.exists_hom_orbifold hS hc hb
  obtain ⟨v, rfl⟩ := hran.ge hu
  refine mk_eq_one_of_conj (by norm_num) hS _ (H.twistWord_base w) v fun a => hinj ?_
  refine (H.map_wordAct hι w a).trans ?_
  rw [h, MulAut.conj_apply, map_mul, map_mul, map_inv]

/-- Words with the same half twists have the same class. -/
theorem mk_twistWord_eq {v w : FreeGroup (Fin 6)} (h : halfTwistWord v = halfTwistWord w) :
    Canon.MappingClassGroup.mk T.orientation ∅ (H.twistWord v) =
      Canon.MappingClassGroup.mk T.orientation ∅ (H.twistWord w) := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_inv, ← map_mul, ← map_mul]
  exact H.mk_twistWord_eq_one hc hb hS (u := 1) (map_one _)
    (by rw [map_mul, map_inv, h, mul_inv_cancel, map_one])

/-- A word that acts as the conjugation by an odd element has a class other than one. -/
theorem mk_twistWord_ne_one {w : FreeGroup (Fin 6)} {u : SphereOrbifold 5}
    (hu : SphereOrbifold.parity u ≠ 1) (h : halfTwistWord w = MulAut.conj u) :
    Canon.MappingClassGroup.mk T.orientation ∅ (H.twistWord w) ≠ 1 := by
  intro hw
  obtain ⟨ι, -, hran, hι⟩ := H.exists_hom_orbifold hS hc hb
  obtain ⟨F⟩ := Canon.MappingClassGroup.homotopic_of_mk_eq_mk (hw.trans (map_one _).symm)
  obtain ⟨δ, hδ⟩ := MapOfEq.exists_mapOfEq_eq_conj F (H.twistWord_base w) rfl
  have hone : (ι δ)⁻¹ * u = 1 := by
    refine SphereOrbifold.eq_one_of_commute_even le_rfl (by decide) fun y hy => ?_
    obtain ⟨a, rfl⟩ := hran.ge hy
    have h1 : ι (H.wordAct w a) = ι δ * ι a * (ι δ)⁻¹ := by
      rw [← map_inv, ← map_mul, ← map_mul]
      exact congrArg ι ((hδ a).trans (congrArg (fun e => δ * e * δ⁻¹) (MapOfEq.mapOfEq_id a)))
    rw [H.map_wordAct hι, h, MulAut.conj_apply] at h1
    show (ι δ)⁻¹ * u * ι a = ι a * ((ι δ)⁻¹ * u)
    calc (ι δ)⁻¹ * u * ι a = (ι δ)⁻¹ * (u * ι a * u⁻¹) * u := by group
      _ = ι a * ((ι δ)⁻¹ * u) := by rw [h1]; group
  exact hu (eq_of_inv_mul_eq_one hone ▸ hran.le ⟨δ, rfl⟩)

end FurtherProofs.DInvariant.Surface.GenusTwo.IsPlumbed
