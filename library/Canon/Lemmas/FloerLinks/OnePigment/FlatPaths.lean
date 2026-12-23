/-
Flat pieces with one pigment: the map depends on the ends only.
-/
import Canon.Lemmas.FloerLinks.OnePigment.FlatValue

/-!
# Flat pieces with one pigment between the same links

With one pigment two chain maps with powers of the value of a sphere as their values agree on
homology up to a sign.  The signs of link cobordisms make up for it, so all flat pieces between the
same drawn links have one map, and flat pieces that follow each other have it too.

## Main results

* `FloerLinks.OnePigment.homologyMap_eq_smul`: two maps with values.
* `FloerLinks.OnePigment.flatEvent_unique`: one map for all flat pieces.
* `FloerLinks.OnePigment.flatEvent_comp_eq`: two flat pieces against one.
-/

open GlFoam FoamCat Knot AlgebraicTopology
open FloerLinks.RootValue FloerLinks.Monochrome FloerLinks.TangleMaps
open FurtherNotions FurtherNotions.CobordismSign

namespace FloerLinks.OnePigment

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- With one pigment maps with the values of two powers of a sphere agree on homology, up to the
sign that is the quotient of these powers of minus one. -/
theorem homologyMap_eq_smul (k : Type) [CommRing k] {D D' : DrawnDiagram} (hD : D.IsUncoloured)
    (hD' : D'.IsUncoloured) {d e p q : ℤ} {F : GradedChainMap 1 D D' d}
    {G : GradedChainMap 1 D D' e} (hF : IsRootNormal p F) (hG : IsRootNormal q G) :
    F.homologyMap k = (p - q).negOnePow • G.homologyMap k := by
  have hv : monochromeValue hD 0 (F.toFun 0) =
      (-1) ^ (p - q) * monochromeValue hD 0 (G.toFun 0) := by
    rw [hF hD 0, hG hD 0, rootFactor, rootFactor, sphereRoot_eq, ← mul_assoc, ← mul_assoc,
      ← zpow_add₀ (by norm_num), sub_add_cancel]
  rcases Int.even_or_odd (p - q) with h | h
  · rw [h.neg_one_zpow, one_mul] at hv
    rw [Int.negOnePow_even _ h, one_smul, homologyMap_eq_of_monochromeValue_eq k hD hD' hv]
  · rw [h.neg_one_zpow, neg_one_mul] at hv
    have e' : extendedMap (RatFunInt 1) ((FoamKom.compose G (scalarMap 1 D' (-1))).toFun 0) =
        -extendedMap (RatFunInt 1) (G.toFun 0) := by
      rw [show (FoamKom.compose G (scalarMap 1 D' (-1))).toFun 0 = -G.toFun 0 from
        LinearMap.ext fun x => neg_one_zsmul _]
      exact LinearMap.baseChange_neg _
    rw [Int.negOnePow_odd _ h, homologyMap_eq_of_monochromeValue_eq k hD hD'
      (G := FoamKom.compose G (scalarMap 1 D' (-1))), FoamKom.homologyMap_compose,
      homologyMap_scalarMap]
    · ext x
      simp [Units.smul_def]
    · rw [hv, monochromeValue, monochromeValue, e', LinearMap.neg_apply, map_neg]

/-- **One map.**  With one pigment all flat pieces from `X` to `Y` have the same map. -/
theorem flatEvent_unique (k : Type) [CommRing k] {X Y : DrawnLink}
    {E E' : LinkCobordism X.link Y.link} {f g : KhR 1 k X.diagram →ₗ[k] KhR 1 k Y.diagram}
    (hf : IsFlatEvent 1 k X Y E f) (hg : IsFlatEvent 1 k X Y E' g) : f = g := by
  obtain ⟨p, d, F, hF, hp, hn⟩ := exists_isRootNormal_of_isFlatEvent hf
  obtain ⟨q, e, G, hG, hq, hm⟩ := exists_isRootNormal_of_isFlatEvent hg
  obtain ⟨a, ha⟩ := even_eulerCharacteristic_add E
  obtain ⟨b, hb⟩ := even_eulerCharacteristic_add E'
  have key := homologyMap_eq_smul k X.uncoloured Y.uncoloured hn hm
  have hs : sign E = (p - q).negOnePow * sign E' := by
    rw [sign, sign, ← Int.negOnePow_add]
    congr 1
    omega
  rw [← hF, ← hG, hs, smul_smul] at key
  exact smul_left_cancel _ key

/-- **Two flat pieces against one.**  With one pigment flat pieces from `X` to `Y` and from `Y` to
`Z` compose to the map of every flat piece from `X` to `Z`. -/
theorem flatEvent_comp_eq (k : Type) [CommRing k] {X Y Z : DrawnLink}
    {E : LinkCobordism X.link Y.link} {E' : LinkCobordism Y.link Z.link}
    {E'' : LinkCobordism X.link Z.link} {f : KhR 1 k X.diagram →ₗ[k] KhR 1 k Y.diagram}
    {g : KhR 1 k Y.diagram →ₗ[k] KhR 1 k Z.diagram} {h : KhR 1 k X.diagram →ₗ[k] KhR 1 k Z.diagram}
    (hf : IsFlatEvent 1 k X Y E f) (hg : IsFlatEvent 1 k Y Z E' g)
    (hh : IsFlatEvent 1 k X Z E'' h) : g.comp f = h := by
  obtain ⟨p, d, F, hF, hp, hn⟩ := exists_isRootNormal_of_isFlatEvent hf
  obtain ⟨q, e, G, hG, hq, hm⟩ := exists_isRootNormal_of_isFlatEvent hg
  obtain ⟨r, c, H, hH, hr, hl⟩ := exists_isRootNormal_of_isFlatEvent hh
  obtain ⟨a, ha⟩ := even_eulerCharacteristic_add E
  obtain ⟨b, hb⟩ := even_eulerCharacteristic_add E'
  obtain ⟨m, hm'⟩ := even_eulerCharacteristic_add E''
  have key := homologyMap_eq_smul k X.uncoloured Z.uncoloured
    ((isRootBalanced_of_isRootNormal hn).compose_isRootNormal Y.uncoloured Z.uncoloured hm) hl
  have hs : sign E' * sign E = (p + q - r).negOnePow * sign E'' := by
    rw [sign, sign, sign, ← Int.negOnePow_add, ← Int.negOnePow_add]
    congr 1
    omega
  rw [FoamKom.homologyMap_compose, ← hF, ← hG, ← hH, smul_comp_smul, hs, smul_smul] at key
  exact smul_left_cancel _ key

end FloerLinks.OnePigment
