/-
The index over a four-orbifold and the bundle near a point.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.TrajectoryLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CarriedChange
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Twin
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.LocalChange
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.RegluedHole

/-!
# The index and the bundle near a point

A bundle of quaternion algebras over a four-orbifold with cylindrical ends is changed near a point.
The same change is made over a cylinder, of which a neighbourhood of the point is a part.  There the
new bundle is isomorphic to the old one, since gauge transformations extend along the cylinder.  So
the change does not affect the part of the index which does not depend on the limits.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.along`: ends of a bundle which is the same there.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_forall_innerPart_eq`: the theorem.
-/

open scoped Manifold Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T T' : MetricFrame I M 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The ends of a bundle are those of a bundle which is the same on them. -/
def Ends.along (W : F.Ends N ε) {K : Set M} (hK : IsClosed K)
    (h : F.toMetricBundle.IsIdentification F'.toMetricBundle (.ofSet Kᶜ hK.isOpen_compl))
    (hW : ∀ x ∈ K, W.time x ≤ 0) : F'.Ends N ε where
  endAt k :=
    { map := (W.endAt k).map
      mem_source_map := (W.endAt k).mem_source_map
      isIdentification := (W.endAt k).isIdentification.trans_ofSet h fun x hx hxK =>
        (hW x hxK).not_gt (W.isEndSystem.iUnion_target.subset (mem_iUnion.2 ⟨k, hx⟩)) }
  sign_mul_self := W.sign_mul_self
  time := W.time
  isEndSystem := ⟨W.isEndSystem.contMDiff, W.isEndSystem.isCompact_le, W.isEndSystem.apply_map,
    W.isEndSystem.iUnion_target, W.isEndSystem.disjoint⟩

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [J.Boundaryless] [Finite κ]

/-- **The index does not depend on the bundle near a point**: near `x` the bundle `F₁` is `F`, and
`F'` is glued from `F₁` off a small hole `B` around `x` and from `F₁` over `Q`. -/
theorem Ends.exists_forall_innerPart_eq (W : F.Ends N ε) (hM : IsSharp I M)
    {C : Set M} (hC : IsClosed C) (hW : ∀ x, 0 < W.time x → x ∈ C) {x : M} (hxC : x ∉ C)
    (hx : ¬IsClopenOnStrata I {x}) (hx' : HasSignChart 4 I x) :
    ∃ O₀ ∈ 𝓝 x, ∀ O ⊆ O₀, IsOpen O → ∀ Q ⊆ O, IsOpen Q → x ∈ Q → ∃ B ∈ 𝓝 x,
      ∀ (T₁ T' : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (F' : QuaternionBundle T')
        (h₁ : F₁.IsRelative F (C ∪ O)) (h : F'.IsRelative F₁ (C ∪ Oᶜ)), F'.IsReglued F₁ Q B →
          ∀ᶠ δ in 𝓝[>] 0, (h.ends (h₁.ends W fun y hy => .inl (hW y hy))
            fun y hy => .inl (hW y hy)).innerPart δ =
              (h₁.ends W fun y hy => .inl (hW y hy)).innerPart δ := by
  have := locallyCompactSpace_quotient I M
  obtain ⟨Y, _, _, _, _, _, T₀, F₀, S, G, K, hK, j, hKc, e, hxj, hj⟩ := F.exists_twin hM hx hx'
  borelize Y
  let N₀ : SliceDatum (𝓡 3) := { Slice := Y, frame := T₀, bundle := F₀, term := 0 }
  obtain ⟨D₀, hD₀, hD₀j, hD₀c⟩ := local_compact_nhds
    ((j.open_source.inter hC.isOpen_compl).mem_nhds ⟨hxj, hxC⟩)
  have h0 : IsCompact (K ∪ j '' D₀) := hKc.union
    (hD₀c.image_of_continuousOn (j.continuousOn.mono fun y hy => (hD₀j hy).1))
  obtain ⟨R, hR⟩ := h0.bddAbove_image N₀.cylinder.isEndSystem.contMDiff.continuous.continuousOn
  replace hR (y) (hy : y ∈ K ∪ j '' D₀) : N₀.cylinder.time y ≤ max R 0 :=
    (hR (mem_image_of_mem _ hy)).trans (le_max_left R 0)
  set V := (N₀.cylinder.late (le_max_right R 0)).along hK e fun y hy =>
    sub_nonpos.2 (hR y (.inl hy))
  have hV (y) (hy : 0 < V.time y) : y ∈ (j '' D₀)ᶜ := fun h =>
    (sub_nonpos.2 (hR y (.inr h))).not_gt hy
  have hE : G.ExtendsFrom (j x) := (V.isEndSystem.hasOuterExtension (fun U hU hU' =>
    (N₀.cylinder.isEndSystem.exists_lt_of_isClopenOnStrata hU (N₀.exists_time_pos U hU hU')
      (max R 0)).imp fun _ h => ⟨h.1, sub_pos.2 h.2⟩)
        (fun k => (V.endAt k).isIdentification) (j x)).exists_extension
  refine ⟨D₀, hD₀, fun O hO hOo Q hQ hQo hxQ => ?_⟩
  obtain ⟨B₁, hB₁, h1⟩ := hE.exists_forall_innerPart_eq V hV
    (j.image_mem_nhds hxj (hQo.mem_nhds hxQ))
  obtain ⟨B, hB, hBQ, hBc⟩ := local_compact_nhds
    (inter_mem (hQo.mem_nhds hxQ) (j.continuousAt hxj hB₁))
  refine ⟨B, hB, fun T₁ T' F₁ F' h₁ h hg => ?_⟩
  obtain ⟨K₁, hK₁, -, hK₁O, e₁⟩ := h₁.exists_isIdentification
  obtain ⟨K', hK', hK'c, hK'O, e'⟩ := h.exists_isIdentification
  have hD : IsCompact (K' ∪ B) := hK'c.union hBc
  have hDO : K' ∪ B ⊆ O := union_subset
    (fun y hy => by_contra fun h => disjoint_left.1 hK'O hy (.inr h)) fun y hy => hQ (hBQ hy).1
  have h2 : F'.IsRelative F₁ (K' ∪ B)ᶜ := ⟨h.isIdentification_frame, ⟨K', hK', hK'c,
    disjoint_compl_right_iff_subset.2 subset_union_left, e'⟩, h.exists_isBundleMap⟩
  have hj₁ := e₁.trans hj
  have hOj : O ⊆ ((OpenPartialHomeomorph.ofSet K₁ᶜ hK₁.isOpen_compl).trans j).source :=
    fun y hy => ⟨fun h => disjoint_left.1 hK₁O h (.inr hy), (hD₀j (hO hy)).1⟩
  obtain ⟨S', G', r, i, hr⟩ := h2.exists_isIdentification_map hD (hDO.trans hOj) hj₁
  filter_upwards [eventually_all.2 fun k => (N k).eventually_hasGap, N₀.eventually_hasGap]
    with δ h3 h4
  have hN₀ (k : Fin 1 ⊕ Fin 1) : (Sum.elim (fun _ => N₀) (fun _ => N₀) k).HasGap δ := by
    rcases k with k | k <;> exact h4
  have hDD₀ : (OpenPartialHomeomorph.ofSet K₁ᶜ hK₁.isOpen_compl).trans j '' (K' ∪ B) ⊆ j '' D₀ :=
    image_mono (hDO.trans hO)
  have h5 := Ends.innerPart_sub_innerPart (W := h₁.ends W fun y hy => .inl (hW y hy)) (V := V) hD
    (hDO.trans hOj) h2 (fun y hy h => (hD₀j (hO (hDO h))).2 (hW y hy)) r
    (fun y hy h => hV y hy (hDD₀ h)) hj₁ i h3 hN₀
  have h6 := h1 S' G' (r.mono (compl_subset_compl.2 hDD₀)) ((hr Q (hQ.trans hOj) B
    subset_union_right hg).mono (image_subset_iff.2 fun y hy => (hBQ hy).2)) δ hN₀
  exact sub_eq_zero.1 (h5.trans (sub_eq_zero.2 h6))

end FurtherProofs.Orbifold.QuaternionBundle
