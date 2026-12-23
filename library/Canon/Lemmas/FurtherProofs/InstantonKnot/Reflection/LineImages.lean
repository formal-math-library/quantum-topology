/-
Images of data which are joined in long necks, under reflections in lines of the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.UniversalSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LongerGlueing
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.StretchedFamilies
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.JoinedImages
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.OnCircuit

/-!
# Joined data and the reflections in lines

A four-manifold with a long neck is a part of the closed four-manifold of a surgery triangle, and
one half contains a line of the projective plane.  The reflections of this half and of the whole
manifold in this line correspond.  So two data which are joined from a datum on the half and its
image are a datum on the whole manifold and its image.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.subset_target_trans`: a set in a part of a part.
* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.exists_image_left`,
  `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.exists_image_right`: **images of joined data**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot.Circuit

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

/-- **A set in a part** of a part of a space. -/
theorem subset_target_trans {L M Z : Type*} [TopologicalSpace L] [TopologicalSpace M]
    [TopologicalSpace Z] {f : OpenPartialHomeomorph L M} {j : OpenPartialHomeomorph M Z}
    (hj : j.source = univ) {A : Set Z} (hA : A ⊆ j.target) {D : Set L} (hD : D ⊆ f.source)
    (h : ∀ x, j x ∈ A → ∃ z ∈ D, f z = x) :
    A ⊆ (f.trans j).target ∧ (f.trans j).source ∩ f.trans j ⁻¹' A ⊆ D := by
  refine ⟨fun y hy => ?_, fun x hx => ?_⟩
  · obtain ⟨x, -, rfl⟩ := j.image_source_eq_target.superset (hA hy)
    obtain ⟨z, hz, rfl⟩ := h x hy
    exact (f.trans j).map_source ⟨hD hz, hj.ge trivial⟩
  · obtain ⟨z, hz, hzx⟩ := h (f x) hx.2
    exact f.injOn (hD hz) hx.1.1 hzx ▸ hz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L] [T2Space L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R] [T2Space R]
  {T : MetricFrame I M 4} {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4} {s : L → ℝ}
  {s' : R → ℝ} {r : ℝ}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {G : T.Stretch} {X : LongNeck T' s T'' s' (T.stretch G) r}
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {Q : Perturbation F} {𝒟 𝒟' : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}
  {K : Set M} {hK : IsCompact K} {hGK : ∀ y ∉ K, G.toFun y = 1}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {τ : Circle × ℂ → Y} {hτ : IsTube τ}
  {j : OpenPartialHomeomorph M (Circuit hτ)} {f : OpenPartialHomeomorph L M} {k : Fin 3}
  {β γ δ : ℝ} {i : Equiv.Perm M} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {i' : Equiv.Perm L}
  {U' : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {D : Set L} {n : ℤ} {d e : Family F Unit} {p p₁ : Family F' Unit}
  {q : Family F'' Unit}

/-- **The image of a joined datum** under the reflection in a line which lies in the left half. -/
theorem IsJoinedAt.exists_image_of_isReflectionOn
    (hd' : X.IsJoinedAt (d.stretch hK hGK) () p () q ())
    (he : X.IsJoinedAt (e.stretch hK hGK) () p₁ () q ()) (hd : d.IsRegularIn W Q 𝒟 n)
    (hX : F'.toMetricBundle.IsIdentification (F.stretch G).toMetricBundle X.left)
    (hX' : F''.toMetricBundle.IsIdentification (F.stretch G).toMetricBundle X.right)
    (hj : j.source = univ) (hγδ : γ < δ) (hδβ : δ < β) (hδ : IsClosed (nearLine hτ k δ))
    (hC : IsCompact (j ⁻¹' nearLine hτ k β))
    (h : F.IsSymmetry (fun _ : ℝ => i) (fun _ => U) (j ⁻¹' nearLine hτ k β))
    (hi : IsReflectionOn j k β i)
    (hC' : IsClosed ((f.trans j).source ∩ f.trans j ⁻¹' nearLine hτ k β))
    (h' : F'.IsSymmetry (fun _ : ℝ => i') (fun _ => U')
      ((f.trans j).source ∩ f.trans j ⁻¹' nearLine hτ k β))
    (hi' : IsReflectionOn (f.trans j) k β i')
    (hD : ∀ z ∈ D, s z < 0 ∧ z ∈ f.source ∧ X.left z = f z)
    (hG : ∀ x, s x < 0 → G.toFun (X.left x) = 1)
    (hQ : ∀ x, j x ∈ nearLine hτ k γ → x ∉ Q.support ∧ ∃ z ∈ D, f z = x)
    (h𝒟 : ∀ {G τ τ'}, (G, τ) ∈ 𝒟 → (∀ A, F.IsConnection A → τ' A = τ A) → (G, τ') ∈ 𝒟)
    (h𝒟' : ∀ z ∈ 𝒟, F.IsTermOff (j ⁻¹' nearLine hτ k δ) z.2 → h.image z ∈ 𝒟')
    (hp : F'.IsTermOff {z ∈ D | j (f z) ∈ nearLine hτ k γ} (p.term ()))
    (hp' : ∀ x, ((p.metric ()).toFun x).PosDef)
    (hp₁ : (p₁.metric (), p₁.term ()) = h'.image (p.metric (), p.term ())) :
    ∃ g g' : Family F Unit,
      g.IsRegularIn W Q {z ∈ 𝒟 | F.IsTermOff (j ⁻¹' nearLine hτ k δ) z.2} n ∧
        g'.IsRegularIn W Q 𝒟' n ∧ (g'.metric (), g'.term ()) = h.image (g.metric (), g.term ()) ∧
          d.CoincidesAt () g () ∧ e.CoincidesAt () g' () := by
  have hjc : Continuous j := continuousOn_univ.1 (hj ▸ j.continuousOn)
  have hγβ := nearLine_subset (hτ := hτ) (i := k) (hγδ.trans hδβ).le
  have h1 {z : L} (hz : z ∈ (f.trans j).source ∩ f.trans j ⁻¹' nearLine hτ k β) : z ∈ D := by
    obtain ⟨w, hw, hwz⟩ := (hQ (f z) (hγβ hz.2)).2
    exact f.injOn (hD w hw).2.1 hz.1.1 hwz ▸ hw
  have h2 : j ⁻¹' nearLine hτ k γ ⊆ X.left '' {z ∈ D | j (f z) ∈ nearLine hτ k γ} := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := (hQ x hx).2
    exact ⟨z, ⟨hz, hx⟩, (hD z hz).2.2⟩
  have h3 {b b' : ℝ} (hb : b < b') :
      j ⁻¹' nearLine hτ k b' ⊆ interior (j ⁻¹' nearLine hτ k b) :=
    (preimage_mono (nearLine_subset_interior k hb)).trans
      (preimage_interior_subset_interior_preimage hjc)
  refine hd'.exists_image he hd hX hX' h h' hC hC' (fun x hx => ?_) (fun z hz => ?_)
    (S' := {z ∈ D | j (f z) ∈ nearLine hτ k γ}) (fun z hz => ⟨h1 hz, hγβ hz.2⟩)
    (fun z hz => (hD z hz.1).1) hG (h3 hδβ) (hδ.preimage hjc)
    ((h3 hγδ).trans (interior_mono h2)) (disjoint_right.2 ?_) h𝒟 h𝒟' hp hp' hp₁
  · obtain ⟨z, hz, rfl⟩ := (hQ x (hγβ hx)).2
    exact ⟨z, ⟨⟨(hD z hz).2.1, hj.ge trivial⟩, hx⟩, (hD z hz).2.2⟩
  · have h4 : i' z ∈ (f.trans j).source ∩ f.trans j ⁻¹' nearLine hτ k β := by_contra fun h0 => h0 <|
      (i'.injective (h'.apply_eq 0 h0 : i' (i' z) = i' z)).symm ▸ hz
    rw [(hD z (h1 hz)).2.2, (hD _ (h1 h4)).2.2]
    exact hi.apply_comm hi' hz.1
  · rintro _ ⟨z, hz, rfl⟩
    exact ((hD z hz.1).2.2 ▸ hQ (f z) hz.2).1

section JoinsEnds

variable {η κ₁ κ₂ : Type} {K₀ : η → SliceDatum J} {N₁ : κ₁ → SliceDatum J} {N₂ : κ₂ → SliceDatum J}
  {ε₁ : κ₁ → ℝ} {ε₂ : κ₂ → ℝ} {X : LongNeck T' s T'' s' T r}
  {W' : F'.Ends (Sum.elim K₀ N₁) (Sum.elim (fun _ => 1) ε₁)}
  {W'' : F''.Ends (Sum.elim K₀ N₂) (Sum.elim (fun _ => -1) ε₂)}
  {V : F.Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)} (hX : X.JoinsEnds F W' W'')
  (hX' : X.HasOuterEnds W' W'' V) (S : Slab r) {a : ℝ} (ha : 0 ≤ a) {Q' : Perturbation F'}
  {𝒟' : Set (T'.Stretch × ((L → FormSpace) → L → FormSpace))}

/-- **The image of a datum which is joined in a longer neck** under the reflection in a line which
lies in the left half. -/
theorem JoinsEnds.exists_image_left
    (hd' : (hX.lengthened S ha).IsJoinedAt (hX.longerFrames hX' S ha d) () p () q ())
    (he : (hX.lengthened S ha).IsJoinedAt (hX.longerFrames hX' S ha e) () p₁ () q ())
    (hd : d.IsRegularIn W Q 𝒟 n) (hj : j.source = univ) (hγδ : γ < δ) (hδβ : δ < β)
    (hδ : IsClosed (nearLine hτ k δ)) (hC : IsCompact (j ⁻¹' nearLine hτ k β))
    (h : F.IsSymmetry (fun _ : ℝ => i) (fun _ => U) (j ⁻¹' nearLine hτ k β))
    (hi : IsReflectionOn j k β i)
    (hC' : IsClosed ((X.left.trans j).source ∩ X.left.trans j ⁻¹' nearLine hτ k β))
    (h' : F'.IsSymmetry (fun _ : ℝ => i') (fun _ => U')
      ((X.left.trans j).source ∩ X.left.trans j ⁻¹' nearLine hτ k β))
    (hi' : IsReflectionOn (X.left.trans j) k β i')
    (hQ : ∀ x, j x ∈ nearLine hτ k γ → x ∉ Q.support ∧ ∃ z, W'.time z ≤ 0 ∧ X.left z = x)
    (h𝒟 : ∀ {G τ τ'}, (G, τ) ∈ 𝒟 → (∀ A, F.IsConnection A → τ' A = τ A) → (G, τ') ∈ 𝒟)
    {𝒟₁ : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))} (h𝒟' : ∀ z ∈ 𝒟, h.image z ∈ 𝒟₁)
    (hp : F'.IsTermOff {z | W'.time z ≤ 0} (p.term ())) (hp' : ∀ x, ((p.metric ()).toFun x).PosDef)
    (hp₁ : (p₁.metric (), p₁.term ()) = h'.image (p.metric (), p.term ())) :
    ∃ g g' : Family F Unit,
      g.IsRegularIn W Q {z ∈ 𝒟 | F.IsTermOff (j ⁻¹' nearLine hτ k δ) z.2} n ∧
        g'.IsRegularIn W Q 𝒟₁ n ∧ (g'.metric (), g'.term ()) = h.image (g.metric (), g.term ()) ∧
          d.CoincidesAt () g () ∧ e.CoincidesAt () g' () := by
  have h1 {x : L} (hx : s x < 0) := hX.lengthened_left_eq S ha (hx.le.trans S.nonneg)
  have h2 := hX.joinsEnds_lengthened S ha
  refine hd'.exists_image_of_isReflectionOn he hd h2.isIdentification_left h2.isIdentification_right
    hj hγδ hδβ hδ hC h hi hC' h' hi' (D := {z | W'.time z ≤ 0}) (fun z hz => ?_)
    (fun x hx => (h1 hx).1 ▸ (h1 hx).2) hQ h𝒟 (fun z hz _ => h𝒟' z hz) ?_ hp' hp₁
  · have h3 := hX.isEndTime_left.neg_of_nonpos hz
    exact ⟨h3, X.isNeckHalf_left.source_eq.ge (show s z < 2 * r by linarith [X.pos]), (h1 h3).1⟩
  · exact ⟨fun A x hx => hp.eq_zero A hx.1,
      fun hA hB hAB => hp.congr hA hB fun x hx => hAB x fun h => hx h.1⟩

/-- **The image of a datum which is joined in a longer neck** under the reflection in a line which
lies in the right half. -/
theorem JoinsEnds.exists_image_right {k : Fin 3} {i' : Equiv.Perm R} {U' : R → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {p : Family F' Unit} {q q₁ : Family F'' Unit}
    (hd' : (hX.lengthened S ha).IsJoinedAt (hX.longerFrames hX' S ha d) () p () q ())
    (he : (hX.lengthened S ha).IsJoinedAt (hX.longerFrames hX' S ha e) () p () q₁ ())
    (hd : d.IsRegularIn W Q 𝒟 n) (hj : j.source = univ) (hγδ : γ < δ) (hδβ : δ < β)
    (hδ : IsClosed (nearLine hτ k δ)) (hC : IsCompact (j ⁻¹' nearLine hτ k β))
    (h : F.IsSymmetry (fun _ : ℝ => i) (fun _ => U) (j ⁻¹' nearLine hτ k β))
    (hi : IsReflectionOn j k β i)
    (hC' : IsClosed ((X.right.trans j).source ∩ X.right.trans j ⁻¹' nearLine hτ k β))
    (h' : F''.IsSymmetry (fun _ : ℝ => i') (fun _ => U')
      ((X.right.trans j).source ∩ X.right.trans j ⁻¹' nearLine hτ k β))
    (hi' : IsReflectionOn (X.right.trans j) k β i')
    (hQ : ∀ x, j x ∈ nearLine hτ k γ → x ∉ Q.support ∧ ∃ z, W''.time z ≤ 0 ∧ X.right z = x)
    (h𝒟 : ∀ {G τ τ'}, (G, τ) ∈ 𝒟 → (∀ A, F.IsConnection A → τ' A = τ A) → (G, τ') ∈ 𝒟)
    {𝒟₁ : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))} (h𝒟' : ∀ z ∈ 𝒟, h.image z ∈ 𝒟₁)
    (hq : F''.IsTermOff {z | W''.time z ≤ 0} (q.term ()))
    (hq' : ∀ x, ((q.metric ()).toFun x).PosDef)
    (hq₁ : (q₁.metric (), q₁.term ()) = h'.image (q.metric (), q.term ())) :
    ∃ g g' : Family F Unit,
      g.IsRegularIn W Q {z ∈ 𝒟 | F.IsTermOff (j ⁻¹' nearLine hτ k δ) z.2} n ∧
        g'.IsRegularIn W Q 𝒟₁ n ∧ (g'.metric (), g'.term ()) = h.image (g.metric (), g.term ()) ∧
          d.CoincidesAt () g () ∧ e.CoincidesAt () g' () := by
  have h1 {x : R} (hx : s' x < 0) := hX.lengthened_right_eq S ha (x := x) (by linarith [S.le])
  have h2 := hX.joinsEnds_lengthened S ha
  refine hd'.swap.exists_image_of_isReflectionOn he.swap hd h2.isIdentification_right
    h2.isIdentification_left hj hγδ hδβ hδ hC h hi hC' h' hi' (D := {z | W''.time z ≤ 0})
    (fun z hz => ?_) (fun x hx => (h1 hx).1 ▸ (h1 hx).2) hQ h𝒟 (fun z hz _ => h𝒟' z hz) ?_ hq' hq₁
  · have h3 := hX.isEndTime_right.neg_of_nonpos hz
    exact ⟨h3, X.isNeckHalf_right.source_eq.ge (show s' z < 2 * r by linarith [X.pos]), (h1 h3).1⟩
  · exact ⟨fun A x hx => hq.eq_zero A hx.1,
      fun hA hB hAB => hq.congr hA hB fun x hx => hAB x fun h => hx h.1⟩

end JoinsEnds

end FurtherProofs.InstantonKnot.LongNeck
