/-
A knot cobordism with Morse height as an embedded Morse surface in Euclidean space.
-/
import Canon.Lemmas.Bordism.MorseSurface
import Canon.Lemmas.Bordism.MorseTwoLevels
import Canon.Lemmas.Bordism.MorseValues
import Canon.Lemmas.Knot.Cobordism.SurfaceBordism
import Canon.Lemmas.Knot.SphereCobordismOffPoint
import Canon.Lemmas.Surface.BordismModel

/-!
# A knot cobordism as an embedded Morse surface

A connected knot cobordism in `S³ × [0, 1]` of genus `g` with Morse height misses a point of the
sphere, so it becomes a link cobordism in `ℝ³ × [0, 1]`
(`Knot.SphereCobordism.exists_linkCobordism`).
Its surface is a bordism from the circle to the circle embedded in `ℝ³ × ℝ`
(`Knot.LinkCobordism.exists_bordism`), and small vertical moves make the critical values pairwise
different without new critical points.

## Main results

* `Knot.SphereCobordism.exists_isMorseEmbedding`: the embedded Morse surface, with at most as
  many critical points of index `2` as the cobordism has local maxima.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-- A critical point of index `2` of a Morse function on a surface is a local maximum. -/
theorem IsMorseOn.isLocalMax_of_morseIndex_eq_two {W : BordismB M N} {f : W.carrier → ℝ}
    {a b : ℝ} (h : IsMorseOn W f a b) {p : W.carrier} (hp : p ∈ criticalSet W f)
    (hidx : Manifold.morseIndexB (𝓡∂ 2) f p = 2) : IsLocalMax f p := by
  by_contra hmax
  by_cases hmin : IsLocalMin f p
  · rw [h.morseIndex_eq_zero_of_isLocalMin hp hmin] at hidx
    exact absurd hidx (by norm_num)
  · rw [h.morseIndex_eq_one_of_not_isLocalMin hp hmin hmax] at hidx
    exact absurd hidx (by norm_num)

end BordismB

namespace Knot.SphereCobordism

variable {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **A knot cobordism as an embedded Morse surface.**  For a connected knot cobordism of genus
`g` with Morse height there is a connected bordism of genus `g` from the circle to the circle,
embedded in `ℝ³ × ℝ` by a map which is constant along the collar lines near the two ends and
runs there over knots isotopic to the two given ones, with a Morse height that has pairwise
different critical values and at most as many critical points of index `2` as the cobordism has
local maxima. -/
theorem exists_isMorseEmbedding (C : SphereCobordism K K') {g : ℕ} (hC : C.HasGenus g)
    (hM : C.IsMorse) :
    ∃ (k₀ k₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (W : BordismB BordismB.circle BordismB.circle) (f : W.carrier → ℝ)
      (Φ : W.carrier → EuclideanSpace ℝ (Fin 3)) (ε : ℝ), 0 < ε ∧
      K.IsotopicB k₀.toSphere ∧ K'.IsotopicB k₁.toSphere ∧ W.IsMorseEmbedding f Φ ∧
      ConnectedSpace W.carrier ∧
      (∀ p : EuclideanHalfSpace 1 × BordismB.circle.carrier, p.1.1 0 < ε →
        Φ (W.inCollar p) = Φ (W.inCollar (Manifold.halfLineMk 0, p.2))) ∧
      (∀ p : EuclideanHalfSpace 1 × BordismB.circle.carrier, p.1.1 0 < ε →
        Φ (W.outCollar p) = Φ (W.outCollar (Manifold.halfLineMk 0, p.2))) ∧
      (∀ θ : ℝ, Φ (W.inCollar (Manifold.halfLineMk 0, Circle.exp θ)) = k₀ 0 θ) ∧
      (∀ θ : ℝ, Φ (W.outCollar (Manifold.halfLineMk 0, Circle.exp θ)) = k₁ 0 θ) ∧
      (∀ x, BordismB.genus W (ConnectedComponents.mk x) = g) ∧
      {x ∈ BordismB.criticalSet W f | Manifold.morseIndexB (𝓡∂ 2) f x = 2}.encard ≤
        C.maxima.encard := by
  obtain ⟨k, k', S, hk, hk', ⟨eS⟩, hnd, -, hmax⟩ := C.exists_linkCobordism
  have hg : Surface.IsOfType S.surface g 2 0 :=
    (show Surface.IsOfType C.surface g 2 0 from hC).of_homeomorph eS.symm
  obtain ⟨W, e, δ, hδ, hW, hin, hout, hmorse⟩ := S.exists_bordism hg
  have hMo := hmorse (hnd hM)
  obtain ⟨f', h', hfst, -, hM', hinj, hcrit⟩ := hW.exists_injOn_criticalSet hMo
  have : ConnectedSpace W.carrier := (hg.of_homeomorph e.symm).connectedSpace
  have h0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hin' : ∀ (a : EuclideanHalfSpace 1) (θ : ℝ), Manifold.halfLineCoord a ≤ δ →
      (f' (W.inCollar (a, Circle.exp θ))).1 = k 0 θ := fun a θ ha => by
    rw [hfst, hin a θ ha]
  have hout' : ∀ (a : EuclideanHalfSpace 1) (θ : ℝ), Manifold.halfLineCoord a ≤ δ →
      (f' (W.outCollar (a, Circle.exp θ))).1 = k' 0 θ := fun a θ ha => by
    rw [hfst, hout a θ ha]
  refine ⟨k, k', W, fun x => (f' x).2, fun x => (f' x).1, δ, hδ, hk, hk',
    ⟨hM', hinj,
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).contMDiff.comp h'.contMDiff,
      h'.injective, h'.injective_mfderiv⟩,
    inferInstance, ?_, ?_, fun θ => hin' _ θ (by rw [h0]; exact hδ.le),
    fun θ => hout' _ θ (by rw [h0]; exact hδ.le),
    fun x => (BordismB.isOfType_carrier_of_connectedSpace W _).genus_unique
      (hg.of_homeomorph e.symm), ?_⟩
  · rintro ⟨a, w⟩ hp
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    exact (hin' a θ (le_of_lt hp)).trans (hin' _ θ (by rw [h0]; exact hδ.le)).symm
  · rintro ⟨a, w⟩ hp
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    exact (hout' a θ (le_of_lt hp)).trans (hout' _ θ (by rw [h0]; exact hδ.le)).symm
  -- a critical point of index two is a local maximum of the height of the cobordism
  rw [← hmax]
  refine Set.encard_le_encard_of_injOn (f := fun x => (e x : EuclideanSpace ℝ (Fin 3) × ℝ))
    (fun x hx => ?_) ((Subtype.val_injective.comp e.injective).injOn)
  obtain ⟨hxc, c, hc⟩ := hcrit x hx.1
  have hidx : Manifold.morseIndexB (𝓡∂ 2) (fun y => (e y : EuclideanSpace ℝ (Fin 3) × ℝ).2) x =
      2 := (Manifold.morseIndex_congr_add_const hc).symm.trans hx.2
  have hpos : 0 < (e x).1.2 ∧ (e x).1.2 < 1 :=
    hMo.mem_Ioo x (hMo.not_mem_boundary_of_mem_criticalSet hxc)
  have hloc : IsLocalMax (fun y : S.surface => y.1.2) (e x) := by
    have h := (e.symm_apply_apply x).symm ▸ hMo.isLocalMax_of_morseIndex_eq_two hxc hidx
    have h2 := h.comp_continuous (g := e.symm) (b := e x) e.symm.continuous.continuousAt
    simpa [Function.comp_def] using h2
  refine ⟨(e x).2.1, hpos.1, hpos.2, ?_⟩
  have h1 : ∀ᶠ z in 𝓝[S.surface] (e x).1, z.2 ≤ (e x).1.2 := by
    rw [← map_nhds_subtype_val (e x), Filter.eventually_map]
    exact hloc
  have hslab : {z : EuclideanSpace ℝ (Fin 3) × ℝ | 0 ≤ z.2 ∧ z.2 ≤ 1} ∈ 𝓝 (e x).1 :=
    mem_of_superset (((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const)).mem_nhds hpos) fun z hz => ⟨hz.1.le, hz.2.le⟩
  have h2 : 𝓝[S.surface] (e x).1 = 𝓝[S.carrier] (e x).1 :=
    nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hslab)
  rw [h2] at h1
  exact h1

end Knot.SphereCobordism
