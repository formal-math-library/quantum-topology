/-
The official orbifold over a passage between the walls of two vertices.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.PrescribedEnds
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialSlices
import Canon.Lemmas.FurtherProofs.SingularCube.PairCobordism
import Canon.Lemmas.FurtherProofs.SingularCube.PassageFrames
import Canon.Lemmas.FurtherProofs.SingularCube.StillPassages

/-!
# The official orbifold over a passage

The part of the orbifold of all changes between the walls of two vertices is isometric to the
orbifold of this pair of vertices, for each translation of the pieces.  The latter has the given
bundles of the vertices at its ends, and off the changes it has the frames of the passage.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.exists_official`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Metric SingularInstanton TranslationFamily

noncomputable section

namespace FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics

open Orbifold OrbifoldSpace
open InstantonKnot (Slab)

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- An end of an orbifold is also one of an isometric orbifold, with the same slice. -/
private theorem isIdentification_end {M : Type*} [TopologicalSpace M]
    [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
    {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
    {N : SliceDatum (𝓡 3)} {ε c : ℝ} (E : F.EndAt N ε) {j : M ≃ₜ ConeManifold D}
    {r : M → ℝ × S3} (hj : ∀ x, j x = r x) {e : OpenPartialHomeomorph (ℝ × N.Slice) M}
    (he : N.frame.cylinder.IsIdentification T' e) {b : N.Slice → S3}
    (hs : ∀ z, z ∈ e.source ↔ 0 < ε * (z.1 - c)) (hr : ∀ z ∈ e.source, r (e z) = (z.1, b z.2))
    (hE : ∀ p : ℝ × N.Slice, 0 < ε * p.1 → E.map p = (c + p.1, b p.2)) :
    N.frame.cylinder.IsIdentification T' (E.map.trans j.symm.toOpenPartialHomeomorph) := by
  have h1 (p : ℝ × N.Slice) : (p.1 + c, p.2) ∈ e.source ↔ 0 < ε * p.1 := by
    rw [hs, add_sub_cancel_right]
  refine ((N.frame.isIdentification_translate c).trans he).of_eqOnSource ⟨?_, fun p hp => ?_⟩
  · ext p
    exact (and_iff_left trivial).trans ((E.mem_source_map p).trans
      ((h1 p).symm.trans (and_iff_right trivial).symm))
  · have hp := (E.mem_source_map p).1 hp.1
    refine j.symm_apply_eq.2 ((hE p hp).trans ?_)
    rw [add_comm]
    exact ((hj _).trans (hr _ ((h1 p).2 hp))).symm

variable {P : Diagram.PD} {o : P.Orientation} {Z : SaddleCube P.numCrossings} {R : Z.Realization 5}
  {X : ResolutionCubeData P o}
  {Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
    𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : R.HasMetrics X Ψ χ)
  {w : Set S3} {f₁ : R.ground.Space → ℍ[ℝ]} {v u : P.Crossing → Fin 2}

include h

/-- A slice with the bundle of the vertex, over the sphere with the metric of the vertex. -/
private theorem exists_coneSphere {s : P.Crossing → Fin 3}
    (hs : s = raise _ v) {S : VertexSlice X (R.slice s) v} {k : (R.slice s).Space → ℍ[ℝ]}
    (hS : S.IsLiftedBy w f₁ (R.homeo _) (χ v) k) :
    ∃ (ζ : SimpleFunction) (g : ConeMetric ζ), IsDefiningFunction (X.ball v).arcLink ζ.toFun ∧
      g.gram = (X.aux v).metric ∧
      (∀ x, ∃ e, OrbifoldSpace.IsLift (I := 𝓡 3) (I' := 𝓡 3) (((R.homeo s).trans
        (χ v).toHomeomorph).trans (toConeSphere ζ)).toOpenPartialHomeomorph x e) ∧
      IsSphere (X.ball v).arcLink.complement (X.aux v).metric (X.model v) g.frameMatrix S.bundle
        fun x => (toConeSphere ζ (χ v (R.homeo s x))).1 := by
  subst hs
  obtain ⟨-, -, hG, -, -, hA, -⟩ := (X.aux v).isAdmissible
  obtain ⟨ζ, hζ, g, hg⟩ := hG.exists_coneMetric
  obtain ⟨T, F, hF⟩ := DoubleCover.exists_isSphere (hζ := hζ) g (hg ▸ hG) hA
  have hgR : g.frameMatrix = S.matrix := by
    rw [funext hS.matrix_eq, ← hg]
    rfl
  have h1 := S.isCarriedFrom.isSphere
  rw [funext hS.point_eq, ← hgR] at h1
  refine ⟨hζ.simpleFunction, g, hζ, hg, fun x => ?_, h1⟩
  obtain ⟨e, he, -⟩ := h.isIsometry_slice v hζ hg (hg ▸ hF) x trivial
  exact ⟨e, he⟩

/-- **The official orbifold of a pair of vertices** has given slices at its ends. -/
private theorem exists_ends (huv : u < v) {ψ : P.Crossing → ℍ[ℝ] → ℝ}
    (hψ : IsPartition (pieceBall X) (differing v u) ψ) (τ : P.Crossing → ℝ)
    {s₁ s₀ : P.Crossing → Fin 3} (hs₁ : s₁ = raise _ v) (hs₀ : s₀ = raise _ u)
    {S₁ : VertexSlice X (R.slice s₁) v} {S₀ : VertexSlice X (R.slice s₀) u}
    {k₁ : (R.slice s₁).Space → ℍ[ℝ]} {k₀ : (R.slice s₀).Space → ℍ[ℝ]}
    (h₁ : S₁.IsLiftedBy w f₁ (R.homeo _) (χ v) k₁) (h₀ : S₀.IsLiftedBy w f₁ (R.homeo _) (χ u) k₀) :
    ∃ (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (F : QuaternionBundle T)
      (Y : F.Cobordism (fun _ : Fin 1 => S₁.datum) fun _ : Fin 1 => S₀.datum),
      IsStructureOf D (movedSurface (pieceBall X) (differing v u) (pairSurface X huv) τ)
        (pairMetrics X huv τ) ∧
      IsCobordism (pairSlices X huv τ) (pairMetrics X huv τ) (movedModel X huv ψ τ)
        (fun t x => orthonormalMatrix (pairMetrics X huv τ t x)) F
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) ∧
      (∀ p : ℝ × (R.slice s₁).Space, p.1 < 0 → (Y.endAt (.inl 0)).map p =
        (-lastTime (differing v u) (-τ) + p.1, χ v (R.homeo _ p.2))) ∧
      ∀ p : ℝ × (R.slice s₀).Space, 0 < p.1 → (Y.endAt (.inr 0)).map p =
        (lastTime (differing v u) τ + 1 + p.1, χ u (R.homeo _ p.2)) := by
  obtain ⟨ζ₁, g₁, hζ₁, hg₁, hq₁, hS₁⟩ := h.exists_coneSphere hs₁ h₁
  obtain ⟨ζ₀, g₀, hζ₀, hg₀, hq₀, hS₀⟩ := h.exists_coneSphere hs₀ h₀
  obtain ⟨D, T, F, Y, hD, hF, hY₁, hY₀⟩ := exists_cobordism_pair X huv hψ τ hζ₁ hζ₀ hg₁ hg₀
    (N₁ := S₁.datum) (N₀ := S₀.datum) hq₁ hq₀ hS₁ hS₀ (a := -lastTime (differing v u) (-τ))
    (b := lastTime (differing v u) τ + 1)
    (Finset.le_inf' _ _ fun i hi => neg_le.1 (le_lastTime (τ := -τ) hi))
    (add_le_add_left (Finset.sup'_le _ _ fun i hi => le_lastTime hi) 1)
  exact ⟨D, T, F, Y, hD, hF, fun p hp => (hY₁ p hp).trans
    (congrArg (Prod.mk _) ((toConeSphere ζ₁).symm_apply_apply _)), fun p hp => (hY₀ p hp).trans
      (congrArg (Prod.mk _) ((toConeSphere ζ₀).symm_apply_apply _))⟩

/-- An orbifold which is isometric to that of a pair of vertices has its frames off a closed set, if
they fit to the metric there. -/
private theorem exists_cobordism_isIdentification (huv : u < v) {ψ : P.Crossing → ℍ[ℝ] → ℝ}
    (hψ : IsPartition (pieceBall X) (differing v u) ψ) (τ : P.Crossing → ℝ)
    {s₁ s₀ : P.Crossing → Fin 3} (hs₁ : s₁ = raise _ v) (hs₀ : s₀ = raise _ u)
    {S₁ : VertexSlice X (R.slice s₁) v} {S₀ : VertexSlice X (R.slice s₀) u}
    {k₁ : (R.slice s₁).Space → ℍ[ℝ]} {k₀ : (R.slice s₀).Space → ℍ[ℝ]}
    (h₁ : S₁.IsLiftedBy w f₁ (R.homeo _) (χ v) k₁) (h₀ : S₀.IsLiftedBy w f₁ (R.homeo _) (χ u) k₀)
    {M : Type} [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
    {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {r : M → ℝ × S3}
    (hj : ∀ {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
      {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
      {F : QuaternionBundle T} {A : PairPath} {B : Gram4},
      IsStructureOf D (movedSurface (pieceBall X) (differing v u) (pairSurface X huv) τ)
        (pairMetrics X huv τ) → IsCobordism (pairSlices X huv τ) (pairMetrics X huv τ) A B F
          (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) →
      ∃ j : M ≃ₜ ConeManifold D, T'.IsIsometry T j.toOpenPartialHomeomorph ∧ ∀ x, j x = r x)
    {C : Set M} (hC : IsClosed C)
    (hT' : T'.IsGivenOver sphereFrame.cylinder
      (fun q => orthonormalMatrix (pairMetrics X huv τ q.1 (toQuaternion q.2))) r
      {x | x ∉ C ∧ toQuaternion (r x).2 ∈ pairSlices X huv τ (r x).1})
    (he₁ : ∃ e : OpenPartialHomeomorph (ℝ × (R.slice s₁).Space) M,
      (R.slice s₁).frame.cylinder.IsIdentification T' e ∧
      (∀ z, z ∈ e.source ↔ 0 < -1 * (z.1 - -lastTime (differing v u) (-τ))) ∧
      ∀ z ∈ e.source, r (e z) = (z.1, χ v (R.homeo _ z.2)))
    (he₀ : ∃ e : OpenPartialHomeomorph (ℝ × (R.slice s₀).Space) M,
      (R.slice s₀).frame.cylinder.IsIdentification T' e ∧
      (∀ z, z ∈ e.source ↔ 0 < 1 * (z.1 - (lastTime (differing v u) τ + 1))) ∧
      ∀ z ∈ e.source, r (e z) = (z.1, χ u (R.homeo _ z.2))) :
    ∃ (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (F : QuaternionBundle T)
      (Y : F.Cobordism (fun _ : Fin 1 => S₁.datum) fun _ : Fin 1 => S₀.datum)
      (j : M ≃ₜ ConeManifold D),
      IsStructureOf D (movedSurface (pieceBall X) (differing v u) (pairSurface X huv) τ)
        (pairMetrics X huv τ) ∧
      IsCobordism (pairSlices X huv τ) (pairMetrics X huv τ) (movedModel X huv ψ τ)
        (fun t x => orthonormalMatrix (pairMetrics X huv τ t x)) F
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) ∧
      (∀ t y, t < 0 → (Y.endAt (.inl 0)).map (t, y) =
        (-lastTime (differing v u) (-τ) + t, χ v (R.homeo _ y))) ∧
      (∀ t y, 0 < t → (Y.endAt (.inr 0)).map (t, y) =
        (lastTime (differing v u) τ + 1 + t, χ u (R.homeo _ y))) ∧
      T'.IsIsometry T j.toOpenPartialHomeomorph ∧
      T'.IsIdentification T (j.toOpenPartialHomeomorph.restr Cᶜ) ∧ ∀ x, j x = r x := by
  obtain ⟨D, T₀, F₀, Y₀, hD, hF₀, hY₁, hY₀⟩ := h.exists_ends huv hψ τ hs₁ hs₀ h₁ h₀
  obtain ⟨j, hj, hjx⟩ := hj hD hF₀
  have hjZ (k) : (Sum.elim (fun _ : Fin 1 => S₁.datum) (fun _ : Fin 1 => S₀.datum)
      k).frame.cylinder.IsIdentification T'
      ((Y₀.endAt k).map.trans j.symm.toOpenPartialHomeomorph) := by
    rcases k with k | k <;> obtain rfl : k = 0 := Subsingleton.elim _ _
    · obtain ⟨e, he, hs, hr⟩ := he₁
      exact isIdentification_end (Y₀.endAt (.inl 0)) hjx he (b := fun y => χ v (R.homeo _ y)) hs hr
        fun p hp => hY₁ p (by simpa using hp)
    · obtain ⟨e, he, hs, hr⟩ := he₀
      exact isIdentification_end (Y₀.endAt (.inr 0)) hjx he (b := fun y => χ u (R.homeo _ y)) hs hr
        fun p hp => hY₀ p (by simpa using hp)
  obtain ⟨T, F, Y, hF, h1, h2, -, h3⟩ := hF₀.exists_ends_isIdentification hD
    (fun t x hx => hx.2.1) Y₀ hj hjZ hC hjx hT'
  refine ⟨D, T, F, Y, j, hD, hF, fun t y ht => ?_, fun t y ht => ?_, h2, h1, hjx⟩
  · rw [h3]
    exact hY₁ (t, y) ht
  · rw [h3]
    exact hY₀ (t, y) ht

variable
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  {s : Fin P.numCrossings → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯} {hs : Z.AreSteps s} {β : ℝ × S3 → ℝ}
  {G : R.frame.Stretch} (hβ : Z.IsBaseClock β)
  (hG : ∀ p : ℝ × S3, (R.withSteps hs).graph 1 p.2 ≤ p.1 + 3 →
    G.toFun p = 1 + ((deriv (fun t => β (t, p.2)) p.1)⁻¹ - 1) • Matrix.single 0 0 1)
  [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  {r : ℝ} {g : ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {L : Slab r} {K : ∀ v : lastLinks P.numCrossings 5,
    Wall ((R.bundle.stretch G).remodel c₀) (R.slice (pictures v.1)).datum r}
  (hr : 0 < r) (hf : L.IsNeckClock g f)
  (hK : IsClockCube (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))
    (S := fun v => R.slice (pictures v)) β g ((R.withSteps hs).place r) K)
  (hKm : ∀ v (p : ℝ × (R.slice (pictures v.1)).Space), (K v).map p =
    ((R.withSteps hs).graph v.1 (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2))
  (huv : u < v) {hv : embed (raise _ v) ∈ lastLinks P.numCrossings 5}
  {hu : embed (raise _ u) ∈ lastLinks P.numCrossings 5} {p : Passage (K ⟨_, hv⟩) (K ⟨_, hu⟩)}
  {τ : parameterSpace (differing v u)} {Q : p.frame.Stretch}
  (hQ : p.HasClock (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5))) β
    (cubeClock β f ((R.withSteps hs).place r) _ _ (pieceTimes huv.le τ)) Q)
include hβ hG hr hf hK hKm hQ

/-- The first end of a passage at official times. -/
private theorem exists_first : ∃ e : OpenPartialHomeomorph
    (ℝ × (R.slice (pictures (embed (raise _ v)))).Space) p.part,
      (R.slice (pictures (embed (raise _ v)))).frame.cylinder.IsIdentification
        (p.frame.stretch Q) e ∧
      (∀ z, z ∈ e.source ↔ 0 < -1 * (z.1 - -lastTime (differing v u) (-τ))) ∧
      ∀ z ∈ e.source, (officialTime Ψ β g f ((R.withSteps hs).place r) r _ _
        (pieceTimes huv.le τ) (e z).1, (Ψ (e z).1).2) = (z.1, χ v (R.homeo _ z.2)) := by
  have ha (i) (hi : i ∈ differing v u) : -lastTime (differing v u) (-τ) ≤ τ.1 i :=
    neg_le.1 (le_lastTime (τ := -τ) hi)
  obtain ⟨e, he, hs, hr'⟩ := h.exists_isIdentification_first hβ hG hr hf hK hKm huv hQ ha
  refine ⟨e, he.toIsIdentification, fun z => ?_, fun z hz => ?_⟩
  · rw [hs]
    simp
  · rw [hs] at hz
    obtain ⟨h1, h2⟩ := hr' z hz
    have h3 := h.mem_stillRegion hβ hG hr hf hK huv hQ huv.le le_rfl (x := e z)
      (fun i hi => by simp [differing] at hi) fun i hi => h1.trans_lt (hz.trans_le (ha i hi))
    rw [h1, h.apply_of_mem_stillRegion v h3, h2]

/-- The last end of a passage at official times. -/
private theorem exists_last : ∃ e : OpenPartialHomeomorph
    (ℝ × (R.slice (pictures (embed (raise _ u)))).Space) p.part,
      (R.slice (pictures (embed (raise _ u)))).frame.cylinder.IsIdentification
        (p.frame.stretch Q) e ∧
      (∀ z, z ∈ e.source ↔ 0 < 1 * (z.1 - (lastTime (differing v u) τ + 1))) ∧
      ∀ z ∈ e.source, (officialTime Ψ β g f ((R.withSteps hs).place r) r _ _
        (pieceTimes huv.le τ) (e z).1, (Ψ (e z).1).2) = (z.1, χ u (R.homeo _ z.2)) := by
  have hb (i) (hi : i ∈ differing v u) : τ.1 i + 1 ≤ lastTime (differing v u) τ + 1 :=
    add_le_add_left (le_lastTime hi) 1
  obtain ⟨e, he, hs, hr'⟩ := h.exists_isIdentification_last hβ hG hr hf hK hKm huv hQ hb
  refine ⟨e, he.toIsIdentification, fun z => ?_, fun z hz => ?_⟩
  · rw [hs]
    simp
  · rw [hs] at hz
    obtain ⟨h1, h2⟩ := hr' z hz
    have h3 := h.mem_stillRegion hβ hG hr hf hK huv hQ le_rfl huv.le (x := e z)
      (fun i hi => ((hb i hi).trans_lt hz).trans_eq h1.symm) fun i hi => by simp [differing] at hi
    rw [h1, h.apply_of_mem_stillRegion u h3, h2]

/-- **The official orbifold over a passage**, with given slices at its ends.  Off the changes it has
the frames of the passage, for the metric of the official time. -/
theorem exists_official {ψ : P.Crossing → ℍ[ℝ] → ℝ}
    (hψ : IsPartition (pieceBall X) (differing v u) ψ)
    {S₁ : VertexSlice X (R.vertex (raise _ v)) v} {S₀ : VertexSlice X (R.vertex (raise _ u)) u}
    {k₁ : (R.vertex (raise _ v)).Space → ℍ[ℝ]} {k₀ : (R.vertex (raise _ u)).Space → ℍ[ℝ]}
    (h₁ : S₁.IsLiftedBy w f₁ (R.homeo _) (χ v) k₁) (h₀ : S₀.IsLiftedBy w f₁ (R.homeo _) (χ u) k₀) :
    ∃ (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (F : QuaternionBundle T)
      (Y : F.Cobordism (fun _ : Fin 1 => S₁.datum) fun _ : Fin 1 => S₀.datum)
      (j : p.part ≃ₜ ConeManifold D),
      IsStructureOf D (movedSurface (pieceBall X) (differing v u) (pairSurface X huv) τ)
        (pairMetrics X huv τ) ∧
      IsCobordism (pairSlices X huv τ) (pairMetrics X huv τ) (movedModel X huv ψ τ)
        (fun t x => orthonormalMatrix (pairMetrics X huv τ t x)) F
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) ∧
      (∀ t y, t < 0 → (Y.endAt (.inl 0)).map (t, y) =
        (-lastTime (differing v u) (-τ) + t, χ v (R.homeo _ y))) ∧
      (∀ t y, 0 < t → (Y.endAt (.inr 0)).map (t, y) =
        (lastTime (differing v u) τ + 1 + t, χ u (R.homeo _ y))) ∧
      (p.frame.stretch Q).IsIsometry T j.toOpenPartialHomeomorph ∧
      (p.frame.stretch Q).IsIdentification T
        (j.toOpenPartialHomeomorph.restr {x : p.part | x.1 ∈ changeSet Z}ᶜ) ∧
      ∀ x : p.part, j x = (officialTime Ψ β g f ((R.withSteps hs).place r) r _ _
        (pieceTimes huv.le τ) x.1, (Ψ x.1).2) := by
  have hC : IsClosed (changeSet Z) := isClosed_iUnion_of_finite fun i => isClosed_Icc.prod
    ((isCompact_closedBall 0 1).image
      (Z.isSaddleCube.isLocalDiffeomorph i).contMDiff.continuous).isClosed
  exact h.exists_cobordism_isIdentification huv hψ τ (pictures_embed _) (pictures_embed _) h₁ h₀
    (fun hD hF => h.exists_isIsometry hβ hG hr hf hK huv hKm hQ hD hF)
    (hC.preimage continuous_subtype_val)
    (h.isGivenOver_passage hβ hG hr hf hK hKm huv hQ) (h.exists_first hβ hG hr hf hK hKm huv hQ)
    (h.exists_last hβ hG hr hf hK hKm huv hQ)

end FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics
