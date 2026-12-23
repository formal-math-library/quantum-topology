import Canon.Lemmas.GukovManolescu.TrefoilSum.Caps
import Canon.Lemmas.GukovManolescu.TrefoilSum.StarKnot

/-!
# Surgery on a star in a cap

The surgery on a star of circles that hangs on the great circle inside a cap of the 3-sphere can be
done inside a larger cap: the surgery map is the identity outside it.  It carries the great circle
to a trefoil.

## Main results

* `GukovManolescu.TrefoilSum.exists_isSurgeryMap_eq_self`

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Metric Knot Knot.SphereTube Plumbing Manifold3
open Disproofs.GukovManolescu (starWeight twinParent)

noncomputable section

namespace GukovManolescu.TrefoilSum

/-- A diffeomorphism that is isotopic to the identity moves a link by an isotopy. -/
theorem isotopicB_mapDiffeo {n : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    {Ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hΨ : Manifold.IsSmoothlyIsotopicRefl Ψ) :
    L.IsotopicB (L.mapDiffeo Ψ) := by
  obtain ⟨F, hF, h0, h1⟩ := hΨ.exists_family
  exact ⟨fun u => L.mapDiffeo (F u), fun i => hF.comp (contMDiff_fst.prodMk
    ((L.contMDiff i).comp contMDiff_snd)), Link.ext fun i t => h0 _, Link.ext fun i t => h1 _⟩

/-- **Surgery on a star in a cap.**  The star lies above the level `b`, the map is the identity up
to the level `a`, and the knot stays above the level `0` where the great circle does. -/
theorem exists_isSurgeryMap_eq_self (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 4}
    (h : IsMeridianTree L twinParent) (h0 : ∀ t, L 0 t = greatCircle 0 t) {T : Tube L}
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hw : ∀ i : Fin 3, (T.corePair i.succ).sphereLinkingNumber 0 1 = starWeight i)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hLb : ∀ (i : Fin 3) t, b ≤ ⟪(v : EuclideanSpace ℝ (Fin 4)), L i.succ t⟫) :
    ∃ (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      IsSurgeryMap (Manifold.sphereOrientation 3) (T.sublink (Fin.succEmb 3)) 0 1
        (Manifold.sphereOrientation 3) g ∧
      (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ⟪(v : EuclideanSpace ℝ (Fin 4)), x⟫ ≤ a → g x = x) ∧
      (torusKnot 2 3 (by decide)).IsotopicB K ∧ (∀ t, K 0 t = g (greatCircle 0 t)) ∧
      ∀ t, 0 < ⟪(v : EuclideanSpace ℝ (Fin 4)), greatCircle 0 t⟫ →
        0 < ⟪(v : EuclideanSpace ℝ (Fin 4)), K 0 t⟫ := by
  obtain ⟨g, hg, hgk⟩ := exists_isSurgeryMap_torusKnot h h0 hT hw
  have hc : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ⟪(v : EuclideanSpace ℝ (Fin 4)), x⟫ < b →
      x ∈ (L.sublink (Fin.succEmb 3)).complement := fun x hx =>
    (Link.mem_complement _ _).2 fun i t e => hx.not_ge (e ▸ hLb i t)
  obtain ⟨Ψ, hΨ, hΨg⟩ := exists_isSmoothlyIsotopicRefl_eq_self v (by linarith) hab hb
    (fun x hx => hg.contMDiffAt_preservesAt (hc x hx)) (hg.injOn.mono fun x hx => hc x hx)
  have hK : ∀ t, (torusKnot 2 3 (by decide)).mapDiffeo Ψ 0 t = Ψ (g (greatCircle 0 t)) :=
    fun t => by rw [← h0, hgk]; rfl
  refine ⟨_, _, hg.comp_diffeomorph Ψ (Export.SphereGluing.preserves_of_isotopicRefl hΨ _), hΨg,
    isotopicB_mapDiffeo _ hΨ, hK, fun t ht => ?_⟩
  by_contra hn
  rw [not_lt] at hn
  have h1 := hΨg _ (hn.trans ha.le)
  have h2 := hg.injOn (hc _ (by linarith)) (h0 t ▸ T.core 0 t ▸ mem_complement_sublink T
    (e := Fin.succEmb 3) (b := 0) Fin.succ_ne_zero (t, 0)) (Ψ.injective (h1.trans (hK t)))
  rw [h2] at hn
  exact ht.not_ge hn

end GukovManolescu.TrefoilSum

end
