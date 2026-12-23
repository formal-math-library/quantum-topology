/-
The bundle of a passage and that of the official orbifold are isomorphic.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.InnerMap
import Canon.Lemmas.FurtherProofs.SingularCube.LastTimes
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialPassage
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialSlices
import Canon.Lemmas.FurtherProofs.SingularCube.PassageBundle

/-!
# The bundle of a passage is the official one

The part of the orbifold of all changes between the walls of two vertices is isometric to the
orbifold of this pair of vertices.  The bundles are isomorphic too, and on the ends the isomorphism
is that of the slices.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.exists_isCovered_official`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Metric SingularInstanton TranslationFamily

noncomputable section

namespace FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics

open Orbifold OrbifoldSpace
open InstantonKnot (Slab)

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A short cut for the search of instances. -/
private local instance : IsManifold (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  inferInstance

section End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [OrbifoldSpace I' M'] {T' : MetricFrame I' M' 4} {F' : QuaternionBundle T'}
  {Y : Type*} [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y] {S : MetricFrame (𝓡 3) Y 3}
  {B B' : QuaternionBundle S}

/-- An isomorphism of bundles on an end which over a dense part of the slices is one of the slices
is so at all regular points. -/
private theorem apply_map_eq {V : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hV : B.IsCovered B'.toMetricBundle (.refl Y) V) {c : OpenPartialHomeomorph (ℝ × Y) M}
    (hc : B.cylinder.toMetricBundle.IsIdentification F.toMetricBundle c) {Q : T.Stretch}
    {c' : OpenPartialHomeomorph (ℝ × Y) M'}
    (hc' : B'.cylinder.toMetricBundle.IsIdentification F'.toMetricBundle c') {j : M ≃ₜ M'}
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : (F.stretch Q).IsCovered F'.toMetricBundle j.toOpenPartialHomeomorph U) {O : Set ℝ}
    (hO : IsOpen O) (hOc : ∀ z : ℝ × Y, z.1 ∈ O → z ∈ c.source ∧ z ∈ c'.source ∧ j (c z) = c' z)
    {A : Set Y} (hA : Dense (proj ⁻¹' A : Set (Cover (𝓡 3) Y))) {φ : M' → ℍ[ℝ]} {k : Y → ℍ[ℝ]}
    (hUφ : ∀ z : ℝ × Y, z.1 ∈ O → z.2 ∈ A → φ (j (c z)) = k z.2 ∧
      ∀ q, U (c z) q = (φ (j (c z)))⁻¹ * q * φ (j (c z)))
    (hVk : ∀ y ∈ A, ∀ q, V y q = (k y)⁻¹ * q * k y) {z : ℝ × Y} (hz : z.1 ∈ O)
    (hr : (lift z.2 : Cover (𝓡 3) Y) ∈ regular) : U (c z) = V z.2 := by
  have hO' : IsOpen (Prod.fst ⁻¹' O : Set (ℝ × Y)) := hO.preimage continuous_fst
  have hcQ : B.cylinder.toMetricBundle.IsCovered (F.stretch Q).toMetricBundle c
      fun _ => .refl ℝ ℍ[ℝ] := fun x hx => by
    obtain ⟨e, W, he⟩ := hc.isCovered x hx
    exact ⟨e, W, he.toIsLift, he.isCovered, he.apply_eq⟩
  let i := (c.trans j.toOpenPartialHomeomorph).restrOpen _ hO'
  have h1 : B.cylinder.toMetricBundle.IsCovered F'.toMetricBundle i fun z => U (c z) :=
    .of_forall fun x hx => ⟨_, .rfl, _, hx.1, .rfl, hcQ.trans hU⟩
  have h2 : B.cylinder.toMetricBundle.IsCovered F'.toMetricBundle i fun z => V z.2 :=
    .of_forall fun x hx => ⟨_, .rfl, ((OpenPartialHomeomorph.refl ℝ).prod (.refl Y)).trans c',
      ⟨⟨trivial, trivial⟩, (hOc x hx.2).2.1⟩,
      (hO'.eventually_mem hx.2).mono fun y hy => (hOc y hy).2.2.symm,
      (hV.prod contDiffOn_id contDiffOn_id).trans hc'.isCovered⟩
  have h3 : Dense (proj ⁻¹' (Prod.snd ⁻¹' A) : Set (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y))) := by
    have h4 := (dense_univ (X := ℝ)).prod hA
    rwa [univ_prod] at h4
  refine h1.apply_eq_of_dense h2 h3 (fun x hx => LinearIsometryEquiv.ext fun q => ?_)
    ⟨⟨(hOc z hz).1, trivial⟩, hz⟩ ⟨trivial, hr⟩
  obtain ⟨h4, h5⟩ := hUφ x hx.1.2 hx.2
  rw [h5, h4, hVk _ hx.2]

/-- An isomorphism of bundles may be changed by a gauge transformation. -/
private theorem exists_isCovered_conj {V : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hV : B.IsCovered B'.toMetricBundle (.refl Y) V) {m : Y → ℍ[ℝ]} (hm : m ∈ B'.gaugeGroup) :
    ∃ V' : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], B.IsCovered B'.toMetricBundle (.refl Y) V' ∧
      ∀ y q, V' y q = m y * V y q * (m y)⁻¹ := by
  choose M hM using fun y => exists_forall_eq_mul_mul_inv (hm.2 y)
  have h1 := hV.trans (QuaternionBundle.isBundleMap_of_mem_gaugeGroup hm (U := M) fun y q => by
    rw [LinearIsometryEquiv.symm_apply_eq, hM]
    simp [mul_assoc, QuaternionBundle.ne_zero_of_mem_gaugeGroup hm]).isCovered
  rw [OpenPartialHomeomorph.refl_trans] at h1
  exact ⟨_, h1, fun y q => hM y (V y q)⟩

end End

/-- The ratio of two sections which fit to the same lifts is continuous. -/
private theorem continuousOn_inv_mul {Y : Type*} [TopologicalSpace Y] {J : Set ℝ} {A : Set Y}
    {ι : Type*} {O : ι → Set Y} (hO : ∀ i, IsOpen (O i)) (hA : A ⊆ ⋃ i, O i) {l : ι → Y → ℍ[ℝ]}
    (hl : ∀ i y, ‖l i y‖ = 1) {f : ℝ × Y → ℍ[ℝ]} (hf1 : ∀ z, ‖f z‖ = 1)
    (hf : ∀ i, ContinuousOn (fun z => (l i z.2)⁻¹ * f z) (J ×ˢ O i)) {g : Y → ℍ[ℝ]}
    (hg : ∀ i, ContinuousOn (fun y => (l i y)⁻¹ * g y) (O i)) :
    ContinuousOn (fun z => (f z)⁻¹ * g z.2) (J ×ˢ A) := by
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hA hy)
  have hl0 (y) : l i y ≠ 0 := norm_ne_zero_iff.1 (by simp [hl])
  have hf0 (z) : f z ≠ 0 := norm_ne_zero_iff.1 (by simp [hf1])
  have h1 : ContinuousWithinAt (fun z => (f z)⁻¹ * g z.2) (J ×ˢ O i) (t, y) := by
    refine (((hf i _ ⟨ht, hi⟩).inv₀ (mul_ne_zero (inv_ne_zero (hl0 _)) (hf0 _))).mul
      ((hg i).comp continuousOn_snd (fun _ hz => hz.2) _ ⟨ht, hi⟩)).congr_of_eventuallyEq
        (.of_forall fun z => ?_) ?_ <;> simp [mul_assoc, hl0]
  refine h1.mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (((hO i).preimage continuous_snd).mem_nhds (x := (t, y)) hi)] with z hz hz'
  exact ⟨hz.1, hz'⟩

variable {P : Diagram.PD} {o : P.Orientation} {Z : SaddleCube P.numCrossings} {R : Z.Realization 5}
  {X : ResolutionCubeData P o}
  {Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
    𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : R.HasMetrics X Ψ χ)
  {w : Set S3} {f₁ : R.ground.Space → ℍ[ℝ]}
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
include h

/-- Where the balls show the pictures of a vertex, an isometry with the official orbifold carries
the complement of its link and arc to that of the surface and the sheet. -/
private theorem mem_pairSlices (hw : ∀ v, (Z.link v).arc '' Icc 0 1 = w) {G : R.frame.Stretch}
    [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
    [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
    {r : ℝ} (hr : 0 ≤ r) {v u : P.Crossing → Fin 2} (huv : u < v) {N N' : FloerSlice}
    {K : Wall ((R.bundle.stretch G).remodel c₀) N.datum r}
    {K' : Wall ((R.bundle.stretch G).remodel c₀) N'.datum r} (p : Passage K K')
    {Q : p.frame.Stretch} {τ : P.Crossing → ℝ} {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × S3)}
    {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
    (hD : IsStructureOf D (movedSurface (pieceBall X) (differing v u) (pairSurface X huv) τ)
      (pairMetrics X huv τ)) {j : p.part ≃ₜ ConeManifold D}
    (hj : (p.frame.stretch Q).IsIsometry T j.toOpenPartialHomeomorph)
    (hjΨ : ∀ x : p.part, (j x : ℝ × S3).2 = (Ψ x.1).2) {a : P.Crossing → Fin 2} {x : p.part}
    (hx : x.1 ∈ stillRegion Z.ball (embed (raise _ a))) {y : (R.vertex (raise _ a)).Space}
    (hy : toQuaternion (χ a (R.homeo _ y)) ∈ (X.ball a).arcLink.complement)
    (hxy : (j x : ℝ × S3).2 = χ a (R.homeo _ y)) :
    toQuaternion (j x : ℝ × S3).2 ∈ pairSlices X huv τ (j x : ℝ × S3).1 := by
  obtain ⟨hs, hw'⟩ := not_or.1 ((h.setOf_mem_complement a hw).subset hy)
  have h1 : ((x.1 : ℝ × S3).1, R.homeo _ y) = (x.1 : ℝ × S3) := Prod.ext rfl ((χ a).injective
    ((congrArg Prod.snd (h.apply_of_mem_stillRegion a hx)).symm.trans
      ((hjΨ x).symm.trans hxy))).symm
  have key : j x ∈ _ᶜ → _ := fun h2 => (compl_singularSet_union_pair X huv τ hD).subset h2
  refine key ?_
  rintro (h2 | h2)
  · obtain ⟨e, he, -⟩ := hj x trivial
    have h3 := he.mem_singularSet_iff.1 h2
    obtain ⟨i, hxi, hi, hi'⟩ := p.isPiece.agreesAt_coe hr x
    obtain ⟨e, he, -⟩ := hi'.isPositive x hxi
    have h4 := he.mem_singularSet_iff.2 h3
    rw [hi.self_of_nhds] at h4
    obtain ⟨e, he⟩ := R.bundle.isIdentification_remodel c₀ x.1 trivial
    have h5 := he.toIsLift.mem_singularSet_iff.1 h4
    obtain ⟨e, he⟩ := R.isStill (embed (raise _ a)) ((x.1 : ℝ × S3).1, y)
      ⟨trivial, (congrArg (· ∈ stillRegion Z.ball (embed (raise _ a))) h1).mpr hx⟩
    have h6 := he.toIsLift.mem_singularSet_iff.1 ((congrArg (· ∈ singularSet
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold (R.equations.surface Z.isSaddleCube 5)))
        h1).mpr h5)
    rw [singularSet_prod] at h6
    exact hs h6.2
  · refine hw' ((h.apply_mem_iff hw a _).1 ?_)
    rwa [← hxy, ← hw, (h.isCubeOfData.eq_arcLink u).2]

variable {s : Fin P.numCrossings → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯} {hs : Z.AreSteps s} {β : ℝ × S3 → ℝ}
  {G : R.frame.Stretch}
  [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  {r : ℝ} {g : ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {L : Slab r} {K : ∀ v : lastLinks P.numCrossings 5,
    Wall ((R.bundle.stretch G).remodel c₀) (R.slice (pictures v.1)).datum r}
  {v u : P.Crossing → Fin 2} (hr : 0 < r) (hf : L.IsNeckClock g f)
  (hK : IsClockCube (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))
    (S := fun v => R.slice (pictures v)) β g ((R.withSteps hs).place r) K)
  (hKm : ∀ v (p : ℝ × (R.slice (pictures v.1)).Space), (K v).map p =
    ((R.withSteps hs).graph v.1 (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2))
  (huv : u < v) {hv : embed (raise _ v) ∈ lastLinks P.numCrossings 5}
  {hu : embed (raise _ u) ∈ lastLinks P.numCrossings 5} {p : Passage (K ⟨_, hv⟩) (K ⟨_, hu⟩)}
  {τ : parameterSpace (differing v u)} {Q : p.frame.Stretch}
include hr hf hK hKm

/-- **The bundle of a passage is the official one.**  On the ends the isomorphism is that of the
slices, up to a gauge transformation of the last one.  Where and when the balls show the pictures of
a vertex `a`, it differs from the isomorphism of its slice by the conjugation by continuous unit
quaternions. -/
theorem exists_isCovered_official (hf₁ : R.ground.IsMarkedBy w f₁)
    (hw : ∀ v, (Z.link v).arc '' Icc 0 1 = w) {ψ : P.Crossing → ℍ[ℝ] → ℝ}
    (hψ : IsPartition (pieceBall X) (differing v u) ψ)
    {S : ∀ v : P.Crossing → Fin 2, VertexSlice X (R.vertex (raise _ v)) v}
    {k : ∀ v : P.Crossing → Fin 2, (R.vertex (raise _ v)).Space → ℍ[ℝ]}
    (hS : ∀ v, (S v).IsLiftedBy w f₁ (R.homeo _) (χ v) (k v))
    {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
    {F : QuaternionBundle T}
    (Y : F.Cobordism (fun _ : Fin 1 => (S v).datum) fun _ : Fin 1 => (S u).datum)
    {j : p.part ≃ₜ ConeManifold D}
    (hD : IsStructureOf D (movedSurface (pieceBall X) (differing v u) (pairSurface X huv) τ)
      (pairMetrics X huv τ))
    (hF : IsCobordism (pairSlices X huv τ) (pairMetrics X huv τ) (movedModel X huv ψ τ)
      (fun t x => orthonormalMatrix (pairMetrics X huv τ t x)) F
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)))
    (hY₁ : ∀ t y, t < 0 → (Y.endAt (.inl 0)).map (t, y) =
      (-lastTime (differing v u) (-τ) + t, χ v (R.homeo _ y)))
    (hY₀ : ∀ t y, 0 < t → (Y.endAt (.inr 0)).map (t, y) =
      (lastTime (differing v u) τ + 1 + t, χ u (R.homeo _ y)))
    (hj : (p.frame.stretch Q).IsIsometry T j.toOpenPartialHomeomorph)
    (hjΨ : ∀ x : p.part, j x = (officialTime Ψ β g f ((R.withSteps hs).place r) r _ _
      (pieceTimes huv.le τ) x.1, (Ψ x.1).2)) :
    ∃ (U : p.part → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (m : (R.vertex (raise _ u)).Space → ℍ[ℝ]) (c : ℝ),
      (∀ x p q, U x (p * q) = U x p * U x q) ∧
      (p.bundle.stretch Q).IsCovered F.toMetricBundle j.toOpenPartialHomeomorph U ∧
      (∀ t y, t < -c → (lift y : Cover (𝓡 3) (R.vertex (raise _ v)).Space) ∈ regular →
        U ((p.ends.endAt (.inl ())).map (t, y)) = (S v).turn y) ∧
      m ∈ (S u).bundle.gaugeGroup ∧
      (∀ t y, c < t → (lift y : Cover (𝓡 3) (R.vertex (raise _ u)).Space) ∈ regular → ∀ q,
        U ((p.ends.endAt (.inr ())).map (t, y)) q = m y * (S u).turn y q * (m y)⁻¹) ∧
      ∀ (a : P.Crossing → Fin 2) (J : Set ℝ),
        (∀ x : p.part, (j x : ℝ × S3).1 ∈ J → x.1 ∈ stillRegion Z.ball (embed (raise _ a))) →
        ∃ n : ℝ × (R.vertex (raise _ a)).Space → ℍ[ℝ],
          ContinuousOn n (J ×ˢ {y | (S a).point y ∈ (X.ball a).arcLink.complement}) ∧
          ∀ x : p.part, ∀ t ∈ J, ∀ y, (S a).point y ∈ (X.ball a).arcLink.complement →
            j x = (t, χ a (R.homeo _ y)) → ‖n (t, y)‖ = 1 ∧ ∀ q,
              U x (((S a).turn y).symm q) = n (t, y) * q * (n (t, y))⁻¹ := by
  -- the last times of the changes
  have hL (σ : parameterSpace (differing v u)) :
      softMax (changes (embed (raise _ v)) (embed (raise _ u))) (pieceTimes huv.le σ).1 =
        lastTime (differing v u) σ := by
    have h1 : changes (embed (raise _ v)) (embed (raise _ u)) = differing v u ×ˢ {(0 : Fin 5)} := by
      ext x
      rw [mem_changes_raise huv.le, Finset.mem_product, Finset.mem_singleton, and_comm]
    rw [lastTime, ← h1]
    refine (softMax_eq_add (changes_nonempty (embed_raise_lt.2 huv)) fun x hx => ?_).trans
      (add_zero _)
    exact (if_pos ((mem_changes_raise huv.le).1 hx).1).trans (add_zero _).symm
  have hL' : softMax (changes (embed (raise _ v)) (embed (raise _ u))) (-(pieceTimes huv.le τ).1) =
      lastTime (differing v u) (-τ) := by
    exact (congrArg (fun l : Times _ => softMax _ l.1) ((pieceTimes huv.le).map_neg τ)).symm.trans
      (hL (-τ))
  -- the ends
  have hj₁ (x : ℝ × (R.vertex (raise _ v)).Space) (hx : x.1 < 0) :
      j ((p.ends.endAt (.inl ())).map x) =
        (-lastTime (differing v u) (-τ) - 9 / 8 + x.1, χ v (R.homeo _ x.2)) := by
    have h1 := h.officialTime_inl hr hf hK huv (p := p) (pieceTimes huv.le τ) hKm hx
    refine (hjΨ _).trans (Prod.ext (h1.1.trans ?_) h1.2)
    rw [hL']
    ring
  have hj₀ (x : ℝ × (R.vertex (raise _ u)).Space) (hx : 0 < x.1) :
      j ((p.ends.endAt (.inr ())).map x) =
        (lastTime (differing v u) τ + 17 / 8 + x.1, χ u (R.homeo _ x.2)) := by
    have h1 := h.officialTime_inr hr hf hK huv (p := p) (pieceTimes huv.le τ) hKm hx
    refine (hjΨ _).trans (Prod.ext (h1.1.trans ?_) h1.2)
    rw [hL]
    ring
  have hab : -lastTime (differing v u) (-τ) - 9 / 8 < lastTime (differing v u) τ + 17 / 8 := by
    obtain ⟨i, hi⟩ := differing_nonempty huv
    have h1 := le_lastTime (τ := (τ : P.Crossing → ℝ)) hi
    have h2 := le_lastTime (τ := ((-τ : parameterSpace (differing v u)) : P.Crossing → ℝ)) hi
    rw [Submodule.coe_neg, Pi.neg_apply] at h2
    linarith
  let W := Y.late (R := 9 / 8) (by norm_num)
  have hW₁ (x : ℝ × (R.vertex (raise _ v)).Space) (hx : x.1 < 0) : (W.endAt (.inl 0)).map x =
      (-lastTime (differing v u) (-τ) - 9 / 8 + x.1, χ v (R.homeo _ x.2)) := by
    refine (hY₁ (x.1 + -1 * (9 / 8)) x.2 (by linarith)).trans (Prod.ext ?_ rfl)
    ring
  have hW₀ (x : ℝ × (R.vertex (raise _ u)).Space) (hx : 0 < x.1) : (W.endAt (.inr 0)).map x =
      (lastTime (differing v u) τ + 17 / 8 + x.1, χ u (R.homeo _ x.2)) := by
    refine (hY₀ (x.1 + 1 * (9 / 8)) x.2 (by linarith)).trans (Prod.ext ?_ rfl)
    ring
  -- near the walls the balls show the pictures of the vertices
  have hKs {a : P.Crossing → Fin 2} (ha : embed (raise _ a) ∈ lastLinks P.numCrossings 5) (x)
      (hx : x ∈ (K ⟨_, ha⟩).map.source) : ∃ t, (K ⟨_, ha⟩).map x = (t, R.homeo _ x.2) ∧
        (t, R.homeo _ x.2) ∈ stillRegion Z.ball (embed (raise _ a)) := by
    refine ⟨_, hKm _ x, (R.withSteps hs).mem_stillRegion _ _ ?_⟩
    rw [(K _).source_eq] at hx
    have h1 : (0 : ℝ) < 4 * (r + 4) := by linarith
    rw [add_sub_cancel_left, one_div_mul_eq_div, abs_div, abs_of_pos h1, div_le_iff₀ h1]
    linarith [abs_lt.2 hx.1]
  have hE₀ : IsSphere (X.ball u).arcLink.complement (X.aux u).metric (X.model u) (S u).matrix
      (S u).bundle fun y => toQuaternion (χ u (R.homeo _ y)) := by
    have h1 := (S u).isCarriedFrom.isSphere
    rwa [funext (hS u).point_eq] at h1
  have hφ := h.exists_isConjugation hf₁ hw hr huv (hKs hv) (hKs hu) p Q hψ hD hF hE₀
    (e₁ := W.endAt (.inl 0)) (e₀ := W.endAt (.inr 0)) hab hW₁ hW₀ hj
    (fun x => (congrArg Prod.snd (hjΨ x) : _)) hj₁ hj₀ (hS v).isConjugation (hS u).isConjugation
    (hS v).continuousOn (hS u).continuousOn
  obtain ⟨φ, hφ, ⟨c₁, hc₁⟩, ⟨m, hm, c₂, hc₂⟩, hφJ⟩ := hφ
  have hφ1 (x : ℝ × S3) : ‖φ x‖ = 1 := hφ.norm_eq_one x
  have hU := hφ.symm.exists_isCovered
  obtain ⟨U, hU, hmul, hUφ⟩ := hU
  have hUq {a : P.Crossing → Fin 2} {x : p.part} (hx : x.1 ∈ stillRegion Z.ball (embed (raise _ a)))
      {y : (R.vertex (raise _ a)).Space}
      (hy : toQuaternion (χ a (R.homeo _ y)) ∈ (X.ball a).arcLink.complement)
      (hxy : (j x : ℝ × S3).2 = χ a (R.homeo _ y)) (q : ℍ[ℝ]) :
      U x q = (φ (j x))⁻¹ * q * φ (j x) := by
    refine (hUφ x ⟨trivial, ?_⟩ q).trans (congrArg (_ * ·) (inv_inv _))
    exact h.mem_pairSlices hw hr.le huv p hD hj (fun x => (congrArg Prod.snd (hjΨ x) : _)) hx hy hxy
  have hd (a : P.Crossing → Fin 2) : Dense (proj ⁻¹' {y | toQuaternion (χ a (R.homeo _ y)) ∈
      (X.ball a).arcLink.complement} : Set (Cover (𝓡 3) (R.vertex (raise _ a)).Space)) := by
    have h1 := (S a).isCarriedFrom.isSphere
    rw [funext (hS a).point_eq] at h1
    exact h1.dense
  -- the ends
  have hs₁ (z : ℝ × (R.vertex (raise _ v)).Space) (hz : z.1 < 0) :
      ((p.ends.endAt (.inl ())).map z).1 ∈ stillRegion Z.ball (embed (raise _ v)) := by
    have h1 : 0 < -1 * z.1 := by linarith
    have h2 := hKs hv _ ((K ⟨_, hv⟩).sign_mul_mem_source hr.le (ε := -1) (by norm_num) h1 z.2)
    obtain ⟨t, ht, h2⟩ := h2
    exact (congrArg (· ∈ stillRegion Z.ball (embed (raise _ v)))
      ((p.isPiece.coe_map (.inl ()) z h1).trans ht)).mpr h2
  have hs₀ (z : ℝ × (R.vertex (raise _ u)).Space) (hz : 0 < z.1) :
      ((p.ends.endAt (.inr ())).map z).1 ∈ stillRegion Z.ball (embed (raise _ u)) := by
    have h1 : 0 < 1 * z.1 := by linarith
    have h2 := hKs hu _ ((K ⟨_, hu⟩).sign_mul_mem_source hr.le (ε := 1) (by norm_num) h1 z.2)
    obtain ⟨t, ht, h2⟩ := h2
    exact (congrArg (· ∈ stillRegion Z.ball (embed (raise _ u)))
      ((p.isPiece.coe_map (.inr ()) z h1).trans ht)).mpr h2
  have hV := exists_isCovered_conj (S u).isTurn.isBundleMap.isCovered
    (QuaternionBundle.inv_mem_gaugeGroup hm)
  obtain ⟨V, hV, hVm⟩ := hV
  have hC : ∃ C, 0 ≤ C ∧ -lastTime (differing v u) (-τ) - 9 / 8 - c₁ ≤ C ∧
      c₂ - (lastTime (differing v u) τ + 17 / 8) ≤ C :=
    ⟨_, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨C, hC0, hC₁, hC₀⟩ := hC
  refine ⟨U, fun y => (m y)⁻¹, C, hmul, hU, fun t y ht hy => ?_,
    QuaternionBundle.inv_mem_gaugeGroup hm, fun t y ht hy q => ?_, fun a J hJ => ?_⟩
  · refine apply_map_eq (z := (t, y)) (S v).isTurn.isBundleMap.isCovered
      (p.ends.endAt (.inl ())).isIdentification (W.endAt (.inl 0)).isIdentification hU
      (isOpen_Iio (a := -C)) (fun z hz => ?_) (hd v) (φ := φ) (k := k v)
      (fun z hz hzA => ?_) (fun z hz => (hS v).turn_eq hz) ht hy
    all_goals have hz0 : z.1 < 0 := (mem_Iio.1 hz).trans_le (neg_nonpos.2 hC0)
    · have h1 : 0 < -1 * z.1 := by linarith
      exact ⟨((p.ends.endAt (.inl ())).mem_source_map z).2 h1,
        ((W.endAt (.inl 0)).mem_source_map z).2 h1, (hj₁ z hz0).trans (hW₁ z hz0).symm⟩
    · have h1 := hj₁ z hz0
      refine ⟨(congrArg φ h1).trans (hc₁ _ _ ?_), hUq (hs₁ z hz0) hzA (congrArg Prod.snd h1)⟩
      linarith [mem_Iio.1 hz]
  · have h0 := apply_map_eq (z := (t, y)) hV (p.ends.endAt (.inr ())).isIdentification
      (W.endAt (.inr 0)).isIdentification hU (isOpen_Ioi (a := C)) (fun z hz => ?_) (hd u) (φ := φ)
      (k := fun y => k u y * m y) (fun z hz hzA => ?_) (fun z hz q => ?_) ht hy
    · exact (DFunLike.congr_fun h0 q).trans (hVm _ _)
    · have hz0 : 0 < z.1 := hC0.trans_lt hz
      have h1 : 0 < 1 * z.1 := by linarith
      exact ⟨((p.ends.endAt (.inr ())).mem_source_map z).2 h1,
        ((W.endAt (.inr 0)).mem_source_map z).2 h1, (hj₀ z hz0).trans (hW₀ z hz0).symm⟩
    · have hz0 : 0 < z.1 := hC0.trans_lt hz
      have h1 := hj₀ z hz0
      refine ⟨(congrArg φ h1).trans (hc₂ _ _ ?_ hzA), hUq (hs₀ z hz0) hzA (congrArg Prod.snd h1)⟩
      linarith [mem_Ioi.1 hz]
    · have h1 : (m z)⁻¹ * ((S u).turn z q) * ((m z)⁻¹)⁻¹ = (k u z * m z)⁻¹ * q * (k u z * m z) := by
        rw [(hS u).turn_eq hz, inv_inv, mul_inv_rev]
        simp only [mul_assoc]
      exact (hVm _ _).trans h1
  · have hJφ := (hφJ a J hJ).2
    have hl := R.isSlice (pictures (embed (raise _ a)))
    obtain ⟨S', B', hB', hSB⟩ := hl
    have hl := (hB'.isMarked R.base_ground hf₁ hSB).isUnitLift
    refine ⟨fun z => (φ (z.1, χ a (R.homeo _ z.2)))⁻¹ * k a z.2,
      continuousOn_inv_mul hl.isOpen (fun y hy => ?_) (fun i => (hl.isUnitFrame i).1)
        (fun z => hφ1 _) hJφ (hS a).continuousOn, fun x t ht y hy hxy => ?_⟩
    · rw [mem_ofPred_eq, (hS a).point_eq] at hy
      exact hl.iUnion_eq.superset ((h.setOf_mem_complement a hw).subset hy)
    · rw [(hS a).point_eq] at hy
      refine ⟨?_, fun q => ?_⟩
      · rw [norm_mul, norm_inv, hφ1, (hS a).isConjugation.norm_eq_one, inv_one, mul_one]
      · have h1 : ((S a).turn y).symm q = k a y * q * (k a y)⁻¹ := by
          rw [LinearIsometryEquiv.symm_apply_eq, (hS a).turn_eq hy]
          simp [mul_assoc, (hS a).isConjugation.ne_zero]
        refine (hUq (hJ x (hxy ▸ ht)) hy (congrArg Prod.snd hxy) _).trans ?_
        refine (congrArg₂ (fun a b => (φ a)⁻¹ * b * φ a) hxy h1).trans ?_
        simp only [mul_assoc, mul_inv_rev, inv_inv]

end FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics
