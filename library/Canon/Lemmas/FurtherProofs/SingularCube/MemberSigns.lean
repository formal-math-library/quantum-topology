/-
The orientations of the families between two vertices which belong to the almost complex structure.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.FormNeckSigns
import Canon.Lemmas.FurtherProofs.SingularCobordism.CarriedForm
import Canon.Lemmas.FurtherProofs.SingularCube.FamilyBetween
import Canon.Lemmas.FurtherProofs.SingularCube.PairMember
import Canon.Lemmas.FurtherProofs.SingularCube.SliceSigns
import Canon.Lemmas.FurtherProofs.SingularCube.VertexFamilies
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismStructure

/-!
# Orientations which belong to the almost complex structure

Between two vertices of a cube of resolutions the pieces of the cobordism are moved in time.  The
cobordisms have almost complex structures, and these choose orientations of the equations of the
singular connections.  Let a two-form over a passage between the walls of the vertices be that of
the almost complex structure, along the map to the cobordism.  Then the orientations of the passage
which belong to this two-form are the chosen ones.

## Main definitions

* `FurtherProofs.SingularCube.PairMember.IsOrientedBy`: the orientations of a family are the
  chosen ones.
* `FurtherProofs.SingularCube.PairMember.LiesOver`: the orbifold of the singular connections lies
  over the passage.

## Main result

* `FurtherProofs.SingularCube.PairMember.LiesOver.isOrientedBy`: **the orientations of a two-form
  are the chosen ones.**
-/

open Set SingularInstanton TranslationFamily Manifold
open scoped Manifold NNReal Quaternion
open Metric (sphere)
open FurtherProofs.InstantonKnot (IsThin)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace Bordism

attribute [local instance] PairMember.measurableSpace PairMember.borelSpace

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o}
  {v u : P.Crossing → Fin 2} {K₁ K₀ : FloerSlice} {S₁ : VertexSlice X K₁ v}
  {S₀ : VertexSlice X K₀ u} {h : u < v} {f : (P.Crossing → ℝ) → ℝ → Form → ℝ}
  {χ ψ : P.Crossing → ℍ[ℝ] → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {W : F.Ends (slice (fun _ : Unit => K₁) fun _ : Unit => K₀) (endSign Unit Unit)}
  {Q : Family F (Times (changes (embed (raise _ v)) (embed (raise _ u))))}
  {τ : parameterSpace (differing v u)}

/-- The orientations `σ` of the family `Q` are those of the singular connections which belong to the
almost complex structure of the cobordism, and to the signs `D₁` and `D₀` of the limits. -/
def PairMember.IsOrientedBy (m : PairMember S₁ S₀ h f χ ψ W Q τ)
    (D₁ : S₁.datum.NormalSigns) (D₀ : S₀.datum.NormalSigns) (σ : ∀ x, Q.Signs (W.withLimits x)) :
    Prop :=
  ∃ (w : m.bundle.TwoForm)
    (σ' : ∀ x, m.family.Signs (QuaternionBundle.Ends.withLimits m.ends x)),
    w.IsOf (pairSlices X h τ) (pairMetrics X h τ) m.matrix
      (fun q : ConeManifold m.cone => (q.1, toQuaternion q.2)) (movedComplex X h τ) ∧
    QuaternionBundle.Ends.IsAtEnds m.ends (fun | .inl _ => D₁.unitForm | .inr _ => D₀.unitForm) w ∧
    QuaternionBundle.Ends.IsOrientedBy m.ends
      (LongNeck.bothSigns (fun _ => D₁) fun _ => D₀) (fun _ => 0) w σ' ∧
    ∀ x₁ x₀, m.iso.IsTurned (σ' fun
      | .inl _ => x₁
      | .inr _ => x₀) (σ (limits (fun _ => S₁.classes x₁) fun _ => S₀.classes x₀)) 1

/-- The orbifold of the singular connections is isometric to that of the family `Q`, along the map
`r` to `ℝ × S³`, and the orientations which belong to two-forms correspond. -/
def PairMember.LiesOver (m : PairMember S₁ S₀ h f χ ψ W Q τ)
    (r : M → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  ∃ (j : M ≃ₜ ConeManifold m.cone) (V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (B : M → Matrix (Fin 4) (Fin 4) ℝ)
    (b : M → FormSpace), (∀ x, j x = r x) ∧
    (T.stretch (Q.metric (pieceTimes h.le τ))).IsIsometry m.frame j.toOpenPartialHomeomorph ∧
    (F.stretch (Q.metric (pieceTimes h.le τ))).IsBundleMap m.bundle j.toOpenPartialHomeomorph V B
      b ∧
    ∀ {σ : ∀ x, Q.Signs (W.withLimits x)},
      W.IsCoherent (Sum.elim (fun _ => 0) fun _ => 0)
        (fun e => (Sum.elim (fun _ : Unit => K₁) (fun _ : Unit => K₀) e).degree)
        (fun e => (Sum.elim (fun _ : Unit => K₁) (fun _ : Unit => K₀) e).signs) Q σ →
      ∃ σ' : ∀ x, m.family.Signs (QuaternionBundle.Ends.withLimits m.ends x),
        (∀ x₁ x₀, m.iso.IsTurned (σ' fun
          | .inl _ => x₁
          | .inr _ => x₀) (σ (limits (fun _ => S₁.classes x₁) fun _ => S₀.classes x₀)) 1) ∧
        CarriesForms S₁ S₀ W m.ends j B σ σ'

/-- The almost complex structure of the cobordism has a two-form. -/
private theorem exists_twoForm (m : PairMember S₁ S₀ h f χ ψ W Q τ) {D₁ : S₁.datum.NormalSigns}
    {D₀ : S₀.datum.NormalSigns}
    (hv₁ : ∀ x, S₁.point x ∈ (X.ball v).arcLink.complement → D₁.unitForm.toFun x =
      -readField (X.aux v).metric S₁.matrix S₁.point (unitField (X.aux v).metric (X.field v).toFun)
        x)
    (hv₀ : ∀ x, S₀.point x ∈ (X.ball u).arcLink.complement → D₀.unitForm.toFun x =
      -readField (X.aux u).metric S₀.matrix S₀.point (unitField (X.aux u).metric (X.field u).toFun)
        x) :
    ∃ w : m.bundle.TwoForm, w.IsOf (pairSlices X h τ) (pairMetrics X h τ) m.matrix
        (fun q : ConeManifold m.cone => (q.1, toQuaternion q.2)) (movedComplex X h τ) ∧
      QuaternionBundle.Ends.IsAtEnds m.ends (fun | .inl _ => D₁.unitForm | .inr _ => D₀.unitForm)
        w ∧
      m.frame.IsFormOver sphereFrame.cylinder (fun q =>
        pairMetrics X h τ q.1 (toQuaternion q.2) * movedComplex X h τ q.1 (toQuaternion q.2))
        (fun q => q) w.toFun {q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          toQuaternion q.2 ∈ pairSlices X h τ q.1} := by
  -- the ends begin before and after all pieces
  have ht₁ {t : ℝ} (ht : t < -lastTime (differing v u) (-τ)) : ∀ i ∈ differing v u, t ≤ τ.1 i :=
    fun i hi => by
      have h1 := le_lastTime (τ := (-τ : P.Crossing → ℝ)) hi
      rw [Pi.neg_apply] at h1
      linarith
  have ht₀ {t : ℝ} (ht : lastTime (differing v u) τ + 1 < t) : ∀ i ∈ differing v u, τ.1 i + 1 ≤ t :=
    fun i hi => by linarith [le_lastTime (τ := (τ : P.Crossing → ℝ)) hi]
  have hc : -lastTime (differing v u) (-τ) ≤ lastTime (differing v u) τ + 1 := by
    obtain ⟨i, hi⟩ := differing_nonempty h
    have h1 := le_lastTime (τ := (τ : P.Crossing → ℝ)) hi
    have h2 := le_lastTime (τ := (-τ : P.Crossing → ℝ)) hi
    rw [Pi.neg_apply] at h2
    linarith
  have hJ {t : ℝ} {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {g : Gram}
      {a : Fin 3 → ℍ[ℝ] → ℝ} {J₀ : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ}
      (h1 : IsStructureOfField Γ.link g a J₀)
      (h2 : ∀ x ∈ Γ.complement, movedComplex X h τ t x = J₀ x) (x) (hx : x ∈ Γ.complement)
      (u : Pair) :
      (applyMatrix (fun y => -(movedComplex X h τ t y).transpose) u).1 x =
          (complexStructure g (unitField g a) u).1 x ∧
        ∀ k, (applyMatrix (fun y => -(movedComplex X h τ t y).transpose) u).2 k x =
          (complexStructure g (unitField g a) u).2 k x := by
    have h3 := h1 x hx.1 (fun i θ e => hx.2 (.inl ⟨i, θ, e⟩)) u
    simp only [applyMatrix, h2 x hx]
    exact h3
  exact m.isStructureOf.exists_twoForm m.isCobordism
    (fun t x hx => hx.2.1) (isAlmostComplex_movedComplex X h τ).isOrbifoldComplex
    (fun _ x hx hS => X.complex_isOrthogonal v u h.le _ x hx hS) hc m.isReadAt₁ m.isReadAt₀
    (fun t ht x hx => by
      have h1 := sliceVertex_of_le (ht₁ ht)
      rw [pairMetrics, movedGram_eq X h (fun i hi => .inl (ht₁ ht i hi)) (by rwa [h1]), h1])
    (fun t ht x hx => by
      have h1 := sliceVertex_of_lt fun i hi => (lt_add_one _).trans_le (ht₀ ht i hi)
      rw [pairMetrics, movedGram_eq X h (fun i hi => .inr (ht₀ ht i hi)) (by rwa [h1]), h1])
    hv₁ hv₀
    (fun t ht => hJ ((X.complex_isOrthogonal v u h.le).ends.1 0 le_rfl) fun x hx =>
      (movedComplex_ends X h τ t).1 (ht₁ (by linarith)) x (mem_sphere_zero_iff_norm.2 hx.1))
    fun t ht => hJ ((X.complex_isOrthogonal v u h.le).ends.2 1 le_rfl) fun x hx =>
      (movedComplex_ends X h τ t).2 (ht₀ (by linarith)) x (mem_sphere_zero_iff_norm.2 hx.1)

/-- **The orientations which belong to a two-form are the chosen ones**, if it is the two-form of
the almost complex structure of the cobordism. -/
theorem PairMember.LiesOver.isOrientedBy {m : PairMember S₁ S₀ h f χ ψ W Q τ}
    {r : M → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hm : m.LiesOver r)
    {σ : ∀ x, Q.Signs (W.withLimits x)}
    (hσ : W.IsCoherent (Sum.elim (fun _ => 0) fun _ => 0)
      (fun e => (Sum.elim (fun _ : Unit => K₁) (fun _ : Unit => K₀) e).degree)
      (fun e => (Sum.elim (fun _ : Unit => K₁) (fun _ : Unit => K₀) e).signs) Q σ)
    {D₁ : S₁.datum.NormalSigns} {D₀ : S₀.datum.NormalSigns} {D₁' : K₁.datum.NormalSigns}
    {D₀' : K₀.datum.NormalSigns} (h₁ : S₁.AreSigns D₁ D₁') (h₀ : S₀.AreSigns D₀ D₀')
    -- the two-form
    {w : F.TwoForm} (hw : W.IsAtEnds (fun k => (Passage.wallSigns D₁' D₀' k).unitForm) w)
    {C : Set M} {c : ℝ≥0} (hC : T.IsRoughTwoForm C c w.toFun)
    (hCt : ∀ K, IsCompact K → IsThin T.cover (proj ⁻¹' (K ∩ C)))
    (hr : (T.stretch (Q.metric (pieceTimes h.le τ))).IsFormOver sphereFrame.cylinder (fun q =>
        pairMetrics X h τ q.1 (toQuaternion q.2) * movedComplex X h τ q.1 (toQuaternion q.2))
      r w.toFun {x | ((r x).1, toQuaternion (r x).2) ∉
        movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ})
    (hσw : W.IsOrientedBy (Passage.wallSigns D₁' D₀') (Sum.elim (fun _ => 0) fun _ => 0) w σ) :
    m.IsOrientedBy D₁ D₀ σ := by
  have h0 : (Sum.elim (fun _ : Unit => 0) fun _ : Unit => 0) = fun _ => 0 :=
    funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  rw [h0] at hσw
  obtain ⟨j, V, B, b, hj, hi, hB, hs⟩ := hm
  obtain ⟨σ', hσ', hf⟩ := hs hσ
  obtain ⟨w', hw', hwe, hwf⟩ := exists_twoForm m h₁.unitForm_eq h₀.unitForm_eq
  refine ⟨w', σ', hw', hwe, hf h₁.gives h₀.gives h₁.hasNormalSigns h₀.hasNormalSigns
    h₁.carriesNormalSigns h₀.carriesNormalSigns hw hwe hC hCt ?_ hσw, hσ'⟩
  have h1 := (hi.measurePreserving rfl rfl).quasiMeasurePreserving.ae m.isCobordism.ae_mem
  refine ((F.isEquivalence_stretch Q.isCompact_core fun x hx =>
    Q.metric_eq_one (pieceTimes h.le τ) hx).ae_iff _).1 ?_
  filter_upwards [h1] with x hx
  have hx' : ((r x).1, toQuaternion (r x).2) ∉
      movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ := hj x ▸ hx.2.1
  obtain ⟨e, he, -⟩ := hi x trivial
  have h2 : ConeManifold.toManifold (e (lift x)) = r x :=
    (he.proj_apply he.lift_mem_source).trans ((congrArg j (proj_lift x)).trans (hj x))
  have h3 := hr.productMatrix_mul (x := x) hwf hi hB (fun x _ => (hj x).symm) trivial hx' hx
    ((he.mem_regular_iff he.lift_mem_source).1 (m.isStructureOf.mem_regular_iff.2 (h2 ▸ hx')))
    (ConeManifold.contMDiff_toManifold.mdifferentiable (by simp) (lift (j x)))
  exact h3

end FurtherProofs.SingularCube
