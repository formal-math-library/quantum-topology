/-
The circles of latitude of the projective plane in the bundle of three changes of a crossing.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.LevelDiscs
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.StepLatitudes
import Canon.Lemmas.FurtherProofs.SkeinTriangle.InnerMap
import Canon.Lemmas.FurtherProofs.SkeinTriangle.LineTimes
import Canon.Lemmas.FurtherProofs.SkeinTriangle.QuotientStep
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusCore
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusFloerSlice
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusTube
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusTwist
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TripleCover

/-!
# The circles of latitude in the bundle of three changes

The bundle of three changes of a crossing is, up to an equivalence, a quotient of the sum of the
cylinder over the flat three-torus and the projective plane.  So each bundle which is equivalent to
it has metrics and terms for all circles of latitude.  The changes tell where the lines opposite to
the first two vertices lie, and where there are discs about these vertices.

## Main result

* `FurtherProofs.SkeinTriangle.IsTripleStep.exists_latitudeSum`
-/

open scoped Manifold ContDiff Quaternion Topology
open Function Manifold Metric Set
open Kirby (ProjectivePlane)

noncomputable section

namespace FurtherProofs.SkeinTriangle

open SingularCube Orbifold OrbifoldSpace
open InstantonKnot (LatitudeSum)
open InstantonKnot.Circuit

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {κ : Type}
  {U : κ → Set (ℂ × EuclideanSpace ℝ (Fin 3))} {f : κ → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ}
  {Q : SaddleEquations} {B : EuclideanSpace ℝ (Fin 3) → CircleSphere}
  {S : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3} {τ : Fin 3 → ℝ}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere)}
  {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {G : QuaternionBundle R}
  {j : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D)}

/-- **The circles of latitude in the bundle of three changes.**  For each bundle which is equivalent
to that of the changes there is a quotient `P` of a sum whose bundle is equivalent to it too.  The
spaces and the map `q` to the product of the line, a circle and a sphere are always the same.  The
sum has metrics and terms `L` for all circles of latitude, which come from the quotient.  The line
opposite to the first vertex is passed during the last two changes, and that opposite to the second
vertex during the first two. -/
theorem IsTripleStep.exists_latitudeSum [MeasurableSpace ProjectivePlane]
    [BorelSpace ProjectivePlane] (hG : IsTripleStep Q B S τ G j) (hQ : IsAngular h U f Q)
    (hB : IsTorusBall B) (hBQ : ∀ q, IsConformalAt (𝓡 3) (torusEquation ∘ B) (Q.still 2) q)
    (hS : S.IsOriented torusOrientation) (h₁ : τ 2 + 1 < τ 1) (h₀ : τ 1 + 1 < τ 0) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (_ : PreconnectedSpace (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) X))
      (s : Finset (Move (𝓘(ℝ, ℝ).prod (𝓡 3)) X)) (m : Move (𝓘(ℝ, ℝ).prod (𝓡 3)) X)
      (q : X ≃ₜ ℝ × CircleSphere) (b : ℝ), OrbifoldSpace.IsInvolution s m ∧
      -- any bundle which is equivalent to that of the three changes
      ∀ {X' : Type} [TopologicalSpace X'] [T2Space X'] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) X']
        {R' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) X' 4} {G' : QuaternionBundle R'}
        {e : OpenPartialHomeomorph (ConeManifold D) X'} {V' : ConeManifold D → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
        {K' : Set (ConeManifold D)}, G.IsEquivalence G' e V' K' →
        ∃ (P : ConjugateStep torusSlice m) (L : LatitudeSum P.coverEnds)
          (V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (K : Set X),
          P.bundle.IsEquivalence G' ((D.part q isOpen_univ).trans e) V K ∧
          (∀ x ∈ K, |(q x).1| ≤ b ∨ q x ∈ K') ∧
          (∀ t y, b ≤ |t| → q (proj (P.sum.outer (t, y))) = (t, torusFold y)) ∧ L.IsThin ∧
          (∀ A, torusSlice.onCover.term.IsCritical A → torusSlice.onCover.bundle.HasTwist
            (L.sum.tube '' {p | ‖p.2‖ < L.sum.size 2}) A) ∧
          (∀ a > L.sum.size 2, ∀ y, ∀ z ∈ L.sum.leaf a L.width y,
            move m z ∈ L.sum.leaf a L.width (move m y)) ∧
          (∀ r > 0, ∃ (R : Family P.bundle ℝ) (C : Set X), IsClosed C ∧ Disjoint K C ∧
            R.IsWithin C ∧ R.fixedTerm = 0 ∧ R.IsCylindrical P.ends ∧
              (∀ l x, ((R.metric l).toFun x).PosDef) ∧
                (R.problem fun _ _ => ()).IsBelow ((L.family r).problem fun _ _ => ()) s) ∧
          -- the lines opposite to the first two vertices
          (∀ y ∈ L.line 0, (q (proj y)).1 ∈ Icc (τ 1) (τ 0 + 1) ∧
            (q (proj y)).2 ∈ B '' closedBall 0 1) ∧
          (∀ y ∈ L.line 1, (q (proj y)).1 ∈ Icc (τ 2) (τ 1 + 1) ∧
            (q (proj y)).2 ∈ B '' closedBall 0 1) ∧
          -- discs about these vertices
          (∀ Z : Set X, IsClosed Z →
            (∀ x ∈ Z, (q x).2 ∈ B '' closedBall 0 1 → τ 2 + 1 / 2 < (q x).1) →
              L.HasDiscsOff (L.line 0 ∪ proj ⁻¹' Z)) ∧
          ∀ Z : Set X, IsClosed Z →
            (∀ x ∈ Z, (q x).2 ∈ B '' closedBall 0 1 → (q x).1 < τ 0 + 1 / 2) →
              L.HasDiscsOff (L.line 1 ∪ proj ⁻¹' Z) := by
  have hh := hQ.isSaddleRadius
  -- the branched double cover
  obtain ⟨c, hc, hco⟩ := exists_isClock h₁.le h₀.le
  obtain ⟨n, hn⟩ := hc.exists_isInnerMap h₁.le h₀.le
  obtain ⟨Θ, β, hΘ⟩ := hn.exists_isTripleCover hc hh h₁.le h₀.le
  obtain ⟨σ, hσ, hσB, hσc, hσo⟩ := hΘ.exists_isTube hc hh h₁.le h₀.le hQ.subset_iUnion
    hQ.exists_isRootAt hB fun i q hi => (hBQ q).trans (hQ.isConformalAt_still hi)
  obtain ⟨χ, hχ, hχ'⟩ := hσ.exists_isFilling
  obtain ⟨l, k, hl, hk, hlσ, hlk⟩ := hΘ.exists_core hc hh h₁.le hB
    hσ.isLocalDiffeomorph.contMDiff.continuous hσB hσc
  have h1 := hΘ.exists_quotient hc hco hQ h₁ h₀ hB hBQ hσ hσB (fun z w => (hσc z w).symm) hσo hχ hχ'
    hG hS
  obtain ⟨X, _, _, _, s, m, a, q, hX, hXs, hs, has, hat, hac, hac', haq, h1⟩ := h1
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have h2 := ConjugateStep.exists_latitudeSum hXs hs
  obtain ⟨ρ, hρ₀, hρ₁, hρ₂, hρ, h2⟩ := h2
  obtain ⟨b, h1⟩ := h1 hρ₀ hρ₁ hρ₂ hρ
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hX, s, m, q,
    b, hs, fun {X'} _ _ _ {R' G' e V' K'} hG' => ?_⟩
  have h3 := h1 hG'
  obtain ⟨P, hPσ, hPρ, hPq, hPl, V, K, hV, hK, hKi⟩ := h3
  have h4 := h2 P hPρ rfl
  obtain ⟨r, hr, hr', hu, L, hL, hthin, hleaf, hR⟩ := h4
  have hLσ : L.sum.tube = σ := (congrArg _ hL).trans hPσ
  have hLl : IsLevelSum hσ χ 0 c a L.sum := hL ▸ hPl.shrink _ _ _ _ hu
  have hroot : root 0 = 1 := by simp [root]
  have hcut {x} {p : planePart} (hp : a x = plane hσ p) : (p : ProjectivePlane) ∈ cutPlane :=
    ⟨p.2, fun h5 => hat.le (a.map_source (has ▸ mem_univ x)) (by rw [hp, height_plane]; exact h5)⟩
  have hball {p : ProjectivePlane} (hp : p ∈ cutPlane) {i} (hi : share i p = 0) :
      B (tripleProj c Θ p).2 ∈ B '' closedBall 0 1 :=
    mem_image_of_mem _ (mem_closedBall_zero_iff.2 (hΘ.norm_lt_one hh hp hi).le)
  have hline {i : Fin 3} {y} (hy : y ∈ L.line i) : ∃ p ∈ cutPlane, share (2 - i) p = 0 ∧
      q (proj y) = ((tripleProj c Θ p).1, B (tripleProj c Θ p).2) := by
    obtain ⟨p, ⟨hp, hpi⟩, rfl⟩ := hy
    obtain ⟨t, ht⟩ := hLl.exists_apply_inner
    obtain ⟨p', hp', ht'⟩ := ht p hp
    refine ⟨p', hcut hp', ?_, haq _ p' hp'⟩
    rw [ht', share_monomial_eq_zero_iff, ← hpi]
    exact congrArg (share · p) (by simp)
  refine ⟨P, L, V, K, hV, hK, hPq, hthin, fun A hA => ?_, hleaf, fun r hr => ?_, fun y hy => ?_,
    fun y hy => ?_, fun Z hZ hZ' => ?_, fun Z hZ hZ' => ?_⟩
  · rw [hLσ]
    exact hasTwist_torusSlice hσ hl hk hlσ hlk hA
      (L.sum.size_pos.trans (L.sum.strictMono_size (by decide)))
  · obtain ⟨R, C, hC, hCi, hR⟩ := hR r hr
    refine ⟨R, C, hC, disjoint_left.2 fun x hx hxC => ?_, hR⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hCi hxC
    exact hKi p hp hx
  · obtain ⟨p, hp, hp0, hpy⟩ := hline hy
    rw [hpy]
    exact ⟨hc.symm_angle_mem_of_share_two h₁.le h₀.le hp.1 hp0, hball hp hp0⟩
  · obtain ⟨p, hp, hp0, hpy⟩ := hline hy
    rw [hpy]
    exact ⟨hc.symm_angle_mem_of_share_one h₁.le h₀.le hp.1 hp0, hball hp hp0⟩
  · refine L.hasDiscsOff (hLσ ▸ hχ) hLl has (hroot ▸ hat) hac hac' (by decide)
      (hZ.preimage continuous_proj) fun x hx p hp hp0 => ?_
    have h5 := hZ' _ hx
    rw [haq x p hp] at h5
    exact hc.share_two_le h₁.le h₀.le p.2 hp0 (h5 (hball (hcut hp) hp0))
  · refine L.hasDiscsOff (hLσ ▸ hχ) hLl has (hroot ▸ hat) hac hac' (by decide)
      (hZ.preimage continuous_proj) fun x hx p hp hp0 => ?_
    have h5 := hZ' _ hx
    rw [haq x p hp] at h5
    exact hc.share_one_le h₁.le h₀.le p.2 hp0 (h5 (hball (hcut hp) hp0))

end FurtherProofs.SkeinTriangle
