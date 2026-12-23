/-
Isotopic framed tangles plugged into a web.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.GermMove
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionInteriorMove
import Canon.Lemmas.FurtherTheorems.SLnInjective.RelationsContext
import Canon.Lemmas.FurtherTheorems.SLnInjective.RelationsPicture
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.RibbonIsotopy
import Canon.Lemmas.Tangle.FramedClass
import Canon.Lemmas.Tangle.FramedEndSets

/-!
# Isotopic tangles in a web

A framed tangle plugged into a web is replaced by an isotopic one: an isotopy of framed tangles
that fixes the end points is carried out inside the box, and the web moves with it.

## Main results

* `FurtherTheorems.SLnInjective.image_tanglePicture`: the picture of a moved framed tangle.
* `FurtherTheorems.SLnInjective.IsPlugged.exists_isotopic`: the web with the other tangle.
* `FurtherTheorems.SLnInjective.IsPlugged.exists_isotopic_of_isMember`: the web with another member of
  the class of the tangle.
-/

open scoped Manifold ContDiff
open Set Function Skein TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- Framed tangles with the same end points in the same box have the same set of end points. -/
theorem SameEnds.range_endPoint_eq {a c a' c' : ℕ} {T : FramedTangleB a c}
    {T' : FramedTangleB a' c'} (h : SameEnds T T') :
    range T.toTangleB.endPoint = range T'.toTangleB.endPoint := by
  ext ⟨x, y, z⟩
  by_cases hp : y = 0 ∧ (z = 0 ∨ z = T.height)
  · obtain ⟨rfl, rfl | rfl⟩ := hp
    · exact (T.toTangleB.exists_endPoint_eq_iff (Or.inl rfl)).trans ((exists_congr (h.bot x)).trans
        (T'.toTangleB.exists_endPoint_eq_iff (Or.inl rfl)).symm)
    · exact (T.toTangleB.exists_endPoint_eq_iff (Or.inr rfl)).trans ((exists_congr fun v =>
        (h.top x v).trans (by rw [h.height])).trans
          (T'.toTangleB.exists_endPoint_eq_iff (Or.inr h.height)).symm)
  · refine iff_of_false ?_ ?_ <;> rintro ⟨e, he⟩ <;> refine hp ?_
    · exact (he ▸ T.toTangleB.endPoint_mem_endLines e).2.2
    · have h1 := (he ▸ T'.toTangleB.endPoint_mem_endLines e).2.2
      rwa [← show T.height = T'.toTangleB.height from h.height] at h1

variable {a c : ℕ} {T T' : FramedTangleB a c}

/-- The picture of a framed tangle is carried to that of another one by a map that carries the
oriented curves and the framing vectors of the first to those of the second. -/
theorem image_tanglePicture {X : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hX : Differentiable ℝ X)
    (hinj : Injective X) (hc : pushPair X '' T.orientedCarrier = T'.orientedCarrier)
    (hf : pushPair X '' T.framing = T'.framing) :
    tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (boxMap X) '' tanglePicture T = tanglePicture T' := by
  have hm (z v f : ℝ × ℝ × ℝ) (b r : ℝ) : tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (boxMap X)
      ⟨boxCoord z, boxCoord v, b • boxCoord f + r • boxCoord v⟩ = ⟨boxCoord (X z),
        boxCoord (fderiv ℝ X z v),
        b • boxCoord (fderiv ℝ X z f) + r • boxCoord (fderiv ℝ X z v)⟩ := by
    have e (g h : ℝ × ℝ × ℝ) : b • boxCoord g + r • boxCoord h = boxCoord (b • g + r • h) := by
      rw [map_add, map_smul, map_smul]
    refine tangentPair_ext (boxMap_boxCoord z) (mfderiv_boxMap hX z v)
      ((congrArg (mfderiv (𝓡 3) (𝓡 3) (boxMap X) (boxCoord z)) (e f v)).trans
        ((mfderiv_boxMap hX z _).trans ?_))
    rw [map_add, map_smul, map_smul, e]
  ext x
  constructor
  · rintro ⟨_, ⟨p, v, f, hv, hf', b, r, hb, rfl⟩, rfl⟩
    exact ⟨X p, fderiv ℝ X p v, fderiv ℝ X p f, hc ▸ mem_image_of_mem (pushPair X) hv,
      hf ▸ mem_image_of_mem (pushPair X) hf', b, r, hb, hm p v f b r⟩
  · rintro ⟨p, v, f, hv, hf', b, r, hb, rfl⟩
    rw [← hc] at hv
    rw [← hf] at hf'
    obtain ⟨⟨z, v'⟩, hv', e₁⟩ := hv
    obtain ⟨⟨z', f'⟩, hf', e₂⟩ := hf'
    obtain rfl : X z = p := congrArg Prod.fst e₁
    obtain rfl : z' = z := hinj (congrArg Prod.fst e₂)
    obtain rfl : fderiv ℝ X z' v' = v := congrArg Prod.snd e₁
    obtain rfl : fderiv ℝ X z' f' = f := congrArg Prod.snd e₂
    exact ⟨_, ⟨z', v', f', hv', hf', b, r, hb, rfl⟩, hm z' v' f' b r⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {Q : Set (EuclideanSpace ℝ (Fin 3))}

/-- **Isotopic tangles in a web.**  A web with a framed tangle plugged into oriented coordinates is
isotopic to a web with any tangle plugged in that is isotopic to the first with fixed ends; the two
webs agree outside the box of the tangles. -/
theorem IsPlugged.exists_isotopic [T2Space S] (hφ : IsOrientedChart o φ Q)
    (hQ : tangleBox T.width T.height ⊆ Q) (hT : IsPlain T) (hT' : IsPlain T')
    (h : T.FixedEndIsotopic T') {W : FramedWeb (𝓡∂ 2) S n} (hW : IsPlugged φ T W) :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' ∧ IsPlugged φ T' W' ∧
      FramedWeb.AgreeOutside (φ '' tangleBox T.width T.height) W W' := by
  have hi := FramedTangleB.IsInnerIsotopic.of_fixedEndIsotopic h hT.vertical hT'.vertical
    hT.blackboard hT'.blackboard
  obtain ⟨Θ, -, hΘ, -, hc, hf, -⟩ :=
    FurtherNotions.RelativeHandlebody.exists_supportedFamily_of_isInnerIsotopic hi
  set B : Set (EuclideanSpace ℝ (Fin 3)) := tangleBox T.width T.height with hB
  have hB' : tangleBox T'.width T'.height = B := by rw [hB, hi.1, hi.2.1]
  have hBc : IsCompact B :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image boxCoord.continuous
  have hO := (interior_closedBox T.width T.height ▸ isOpen_interior : IsOpen
    (openBox T.width T.height)).preimage boxCoord.symm.continuous
  have hOB : boxCoord.symm ⁻¹' openBox T.width T.height ⊆ B := fun q hq =>
    ⟨_, openBox_subset_closedBox _ _ hq, boxCoord.apply_symm_apply q⟩
  have hΞ : Manifold.IsSupportedFamily _ fun t => boxMap (Θ t) := hΘ.comp_equiv boxCoord.symm
  obtain ⟨-, -, -, C, hC, hCO, hid⟩ := id hΞ
  obtain ⟨W', h1, -, h2, h3⟩ := exists_isotopic_germ hφ hO (hBc.isBounded.subset hOB)
    ((closure_minimal hOB hBc.isClosed).trans hQ) hC.isClosed hCO W isOpen_univ
    (fun _ _ _ => mem_univ _) hΞ.1.contDiffOn (fun p _ => hΞ.2.1 p) hid
    (fun s _ => (hΞ.bijective s).1.injOn) (fun s _ p _ _ => hΞ.bijective_fderiv s p)
    fun s _ p hp _ => hΞ.mapsTo s (hCO hp)
  refine ⟨W', h1, ?_, agreeOutside_mono h2 (image_mono hOB)⟩
  have h4 := h3 B hOB hQ _ _ hW
  have h5 : tangentPairMap (J' := 𝓡 3) (boxMap (Θ 1)) '' (tanglePicture T ∩ pairsOver B) =
      tanglePicture T' ∩ pairsOver B := by
    rw [← image_tanglePicture ((hΘ.contDiff 1).differentiable (by simp)) (hΘ.bijective 1).1 hc hf,
      ← image_inter_preimage]
    congr 2
    ext x
    exact ((hΞ.mono hOB).mem_iff 1 x.1).symm
  rw [h5, empty_inter, image_empty] at h4
  rw [IsPlugged, hB']
  exact ⟨h4.1.trans (by rw [inter_assoc, inter_self]), h4.2⟩

/-- **Members of one class in a web.**  A web with a framed tangle plugged into oriented coordinates
is isotopic to a web with any other member of its class plugged in, if that has the same ends in the
same box; the two webs agree outside the box and have the same states. -/
theorem IsPlugged.exists_isotopic_of_isMember [T2Space S] (hφ : IsOrientedChart o φ Q)
    (hQ : tangleBox T.width T.height ⊆ Q) {a' c' : ℕ} {T' : FramedTangleB a' c'} (hT : IsPlain T)
    (hT' : IsPlain T') (he : SameEnds T T') {v w : FT} {f : v ⟶ w} (hf : FT.IsMember f T)
    (hf' : FT.IsMember f T') {W : FramedWeb (𝓡∂ 2) S n} (hW : IsPlugged φ T W) :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' ∧ IsPlugged φ T' W' ∧
      FramedWeb.AgreeOutside (φ '' tangleBox T.width T.height) W W' ∧
      ∀ k, W'.states k = W.states k := by
  obtain ⟨rfl, rfl⟩ := FramedHom.IsClassOf.components hf hf'
  obtain ⟨W', h1, h2, h3⟩ := hW.exists_isotopic hφ hQ hT hT'
    ((FramedHom.IsClassOf.freeEndIsotopic hf hf').fixedEndIsotopic_of_endPoints_eq he.width
      he.height he.range_endPoint_eq)
  refine ⟨W', h1, h2, h3, fun k => ?_⟩
  have h4 := h2.2.2 k
  have h5 := hW.2.2 k
  rw [empty_inter, image_empty] at h4 h5
  rw [← he.width, ← he.height] at h4
  rw [← sdiff_eq_left.2 (disjoint_iff_inter_eq_empty.2 h4), ← h3.2.2 k,
    sdiff_eq_left.2 (disjoint_iff_inter_eq_empty.2 h5)]

end FurtherTheorems.SLnInjective
