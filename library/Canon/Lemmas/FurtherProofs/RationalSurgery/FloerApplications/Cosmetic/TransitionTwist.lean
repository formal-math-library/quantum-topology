/-
The transition maps of two tuples read along the edges of the bands of the upper circles.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.Cosmetic.BandWindings
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.ClassCount
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.JoinedClass

/-!
# The transition of two tuples along upper edges

Let two tuples be given in bands of the lower and of the upper circles.  Their classes have fields
whose transition maps differ, up to a class of degree zero along the lower circles, by a class
whose degree along an upper circle is, up to the direction of that circle, the number of turns of
the exponential of the lower turning function along an edge of its band.

## Main results

* `FarFloer.Cosmetic.winds_edge_of_degree`: degrees read along edges.
* `FarFloer.Cosmetic.exists_twisted_fields`: the two fields.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect HeegaardFloer HeegaardFloer.IsGeneratorSpinClass
  FloerAnalysis FloerAnalysis.SpinClass FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

noncomputable section

namespace FurtherProofs.RationalSurgery.FarFloer.Cosmetic

open FurtherProofs.RationalSurgery

/-- **Degrees along edges.**  A function without zeros on the level turns along an edge of a band
as its direction along the circle, up to the direction of the angle. -/
theorem winds_edge_of_degree {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
    [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q} {F : LowerFlow w g}
    {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : LowerFlow.Bands F L) (i : Fin g)
    {P : Set M} (hP : B.band i ⊆ P) (γ : C(Circle, P)) {Φ : ℝ → ℝ} {ρ : ℤ} (hρ : ρ = 1 ∨ ρ = -1)
    (hsurj : Surjective Φ) (hper : ∀ θ (k : ℤ), Φ (θ + k * (2 * π)) = Φ θ + ρ * k * (2 * π))
    (hmono : StrictMono fun t => (ρ : ℝ) * Φ t)
    (hΦ : ∀ θ, (γ (Circle.exp (Φ θ)) : M) = B.param i (0, θ)) {f : M → ℂ}
    (hf : ContinuousOn f P) (hf0 : ∀ q ∈ P, f q ≠ 0) {v : C(P, Circle)}
    (hv : ∀ q : P, f q = ‖f q‖ * v q) {δ : ℝ} (hδ : |δ| ≤ B.ε i) :
    Winds (fun θ => f (B.param i (δ, θ))) (ρ * Circle.degree (v.comp γ)) := by
  have hρΦ : Continuous fun t => (ρ : ℝ) * Φ t := hmono.monotone.continuous_of_surjective
    fun y => (hsurj ((ρ : ℝ) * y)).imp fun t ht => by
      show (ρ : ℝ) * Φ t = y
      rw [ht, ← mul_assoc, show (ρ : ℝ) * ρ = 1 by rcases hρ with rfl | rfl <;> norm_num, one_mul]
  have hΦc : Continuous Φ := ((continuous_const (y := (ρ : ℝ))).mul hρΦ).congr fun t => by
    rcases hρ with rfl | rfl <;> simp
  have hm : ∀ θ, B.param i (0, θ) ∈ B.band i := fun θ =>
    mem_image_of_mem _ ⟨⟨by linarith [B.ε_pos i], (B.ε_pos i).le⟩, mem_univ _⟩
  refine winds_edge_of_core B i (hf.mono hP) (fun q hq => hf0 q (hP hq)) hδ
    (winds_of_degree hΦc (fun θ => by simpa using hper θ 1) (hf.comp_continuous
      ((B.continuousOn_param i).comp_continuous (by fun_prop)
        fun θ => ⟨⟨by linarith [B.ε_pos i], (B.ε_pos i).le⟩, mem_univ _⟩) fun θ => hP (hm θ))
      (fun θ => hf0 _ (hP (hm θ))) (fun θ => by simpa using congrArg f (B.param_add_int i 0 θ 1))
      fun θ => ?_)
  rw [show B.param i (0, θ) = γ (Circle.exp (Φ θ)) from (hΦ θ).symm]
  exact hv (γ (Circle.exp (Φ θ)))

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {g : ℕ} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M} {p : M} {x y : Fin g → M}
  {w v v' : ∀ q : M, TangentSpace (𝓡 3) q}

/-- **The fields of two tuples.**  Their classes have fields whose transition maps differ, up to
a class of degree zero along the lower circles, by the turns of the lower turning function along
the edges of the upper bands. -/
theorem exists_twisted_fields
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hw : IsCompatibleField H₁ H₂ α β w) (hp : p ∈ H₁ ∩ H₂)
    {F : LowerFlow w g} {G : LowerFlow (fun q => -w q) g} (hlev : G.level = F.level)
    (hFc : ∀ i, F.circle i = range (α i)) (hGc : ∀ j, G.circle j = range (β j))
    (hC : ∀ i, IsCompact (F.circle i)) (hC' : ∀ j, IsCompact (G.circle j))
    (B : LowerFlow.Bands F (frameMap he)) (B' : LowerFlow.Bands G fun q => -frameMap he q)
    {O₁ O₂ : Set M} (hO₁ : ∃ U, IsOpen U ∧ O₁ = U ∩ F.level) (hpO₁ : p ∈ O₁)
    (hOb : ∀ i, Disjoint O₁ (B.band i)) (hO₂ : ∃ U, IsOpen U ∧ O₂ = U ∩ G.level) (hpO₂ : p ∈ O₂)
    (hOb' : ∀ j, Disjoint O₂ (B'.band j))
    (hext₁ : ∀ (q : M → ℂ) (W : Set M), IsOpen W → (∀ i, F.circle i ⊆ W) →
      ContinuousOn q (F.level \ O₁) → (∀ r ∈ F.level \ O₁, q r ≠ 0) →
      (∀ r ∈ (F.level \ O₁) ∩ W, q r = 1) →
      ∃ A : M → ℂ, ContinuousOn A F.below ∧ (∀ r ∈ F.below, A r ≠ 0) ∧
        ∀ r ∈ F.level \ O₁, A r = q r)
    (hext₂ : ∀ (q : M → ℂ) (W : Set M), IsOpen W → (∀ j, G.circle j ⊆ W) →
      ContinuousOn q (G.level \ O₂) → (∀ r ∈ G.level \ O₂, q r ≠ 0) →
      (∀ r ∈ (G.level \ O₂) ∩ W, q r = 1) →
      ∃ A : M → ℂ, ContinuousOn A G.below ∧ (∀ r ∈ G.below, A r ≠ 0) ∧
        ∀ r ∈ G.level \ O₂, A r = q r)
    {η η' : ℝ} (hη0 : 0 < η) (hη : η < π) (hη'0 : 0 < η') (hη' : η' < π)
    (σ : Equiv.Perm (Fin g)) {θx θy θx' θy' : Fin g → ℝ}
    (hθx : ∀ k, B.param k (0, θx k) = x k) (hθy : ∀ k, B.param k (0, θy k) = y k)
    (hθx' : ∀ k, B'.param k (0, θx' k) = x (σ k)) (hθy' : ∀ k, B'.param k (0, θy' k) = y (σ k))
    (hedge : ∀ j δ θ, |δ| = B'.ε j → B'.param j (δ, θ) ∉ O₁ ∧
      ∀ i, B'.param j (δ, θ) ∉ B.openRect i (θx i) η ∧ B'.param j (δ, θ) ∉ B.openRect i (θy i) η)
    {Φ Φ' : Fin g → ℝ → ℝ} {ρ ρ' : Fin g → ℤ}
    (hρ : ∀ i, ρ i = 1 ∨ ρ i = -1) (hρ' : ∀ j, ρ' j = 1 ∨ ρ' j = -1)
    (hsurj : ∀ i, Surjective (Φ i)) (hsurj' : ∀ j, Surjective (Φ' j))
    (hper : ∀ i θ (k : ℤ), Φ i (θ + k * (2 * π)) = Φ i θ + ρ i * k * (2 * π))
    (hper' : ∀ j θ (k : ℤ), Φ' j (θ + k * (2 * π)) = Φ' j θ + ρ' j * k * (2 * π))
    (hmono : ∀ i, StrictMono fun t => (ρ i : ℝ) * Φ i t)
    (hmono' : ∀ j, StrictMono fun t => (ρ' j : ℝ) * Φ' j t)
    {a' b' : Fin g → C(Circle, F.level)}
    (hΦ : ∀ i θ, (a' i (Circle.exp (Φ i θ)) : M) = B.param i (0, θ))
    (hΦ' : ∀ j θ, (b' j (Circle.exp (Φ' j θ)) : M) = B'.param j (0, θ))
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (hv' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v')
    (h : SpinBalls.IsBallChange w p x v) (h' : SpinBalls.IsBallChange w p y v') :
    ∃ (u u' : ∀ q : M, TangentSpace (𝓡 3) q)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
      (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u'),
      Manifold.VectorFieldClass.mk u hu = Manifold.VectorFieldClass.mk v hv ∧
      Manifold.VectorFieldClass.mk u' hu' = Manifold.VectorFieldClass.mk v' hv' ∧
      ∀ {s₁ s₂ t₁ t₂ : M → ℂ × ℂ}, ContinuousOn s₁ F.below → ContinuousOn s₂ G.below →
        ContinuousOn t₁ F.below → ContinuousOn t₂ G.below →
        (∀ q ∈ F.below, IsSpinor (frameCoord he q (u q)) (s₁ q) ∧ s₁ q ≠ 0) →
        (∀ q ∈ G.below, IsSpinor (frameCoord he q (u q)) (s₂ q) ∧ s₂ q ≠ 0) →
        (∀ q ∈ F.below, IsSpinor (frameCoord he q (u' q)) (t₁ q) ∧ t₁ q ≠ 0) →
        (∀ q ∈ G.below, IsSpinor (frameCoord he q (u' q)) (t₂ q) ∧ t₂ q ≠ 0) →
        ∀ c c' : C(F.level, Circle),
          (∀ q : F.level, spinorFactor (s₁ q) (s₂ q) = ‖spinorFactor (s₁ q) (s₂ q)‖ * c q) →
          (∀ q : F.level, spinorFactor (t₁ q) (t₂ q) = ‖spinorFactor (t₁ q) (t₂ q)‖ * c' q) →
          ∃ xA ∈ degreeKer a', ∀ j δ, |δ| = B'.ε j →
            Winds (fun θ => Complex.exp (2 * π * Complex.I * B.turn θx θy (B'.param j (δ, θ))))
              (ρ' j * Bruschlinsky.degree (b' j)
                (Bruschlinsky.cls c - Bruschlinsky.cls c' - xA)) := by
  have hne : ∀ i, (F.circle i).Nonempty := fun i => hFc i ▸ range_nonempty _
  have hne' : ∀ j, (G.circle j).Nonempty := fun j => hGc j ▸ range_nonempty _
  have hLi : ∀ q, Injective (frameMap he q) := injective_frameMap he
  have hLc := continuous_frameMap he
  have hLi₂ : ∀ q, Injective (-frameMap he q) := fun q => neg_injective.comp (hLi q)
  have hL₂ : ∀ q (a : TangentSpace (𝓡 3) q), (-frameMap he q) (-a) = frameMap he q a :=
    fun q a => by simp
  have hpl : p ∈ F.level := by
    obtain ⟨U, -, e⟩ := hO₁
    exact (e ▸ hpO₁ : p ∈ U ∩ F.level).2
  have hpb : ∀ i, p ∉ B.band i := fun i hi => disjoint_left.1 (hOb i) hpO₁ hi
  have hpb' : ∀ j, p ∉ B'.band j := fun j hj => disjoint_left.1 (hOb' j) hpO₂ hj
  -- the two fields
  set K : (Fin g → ℝ) → (Fin g → ℝ) → Set M := fun θ₁ θ₂ =>
    ((⋃ i, B.caps i) ∪ F.level \ (O₁ ∪ ⋃ i, B.openRect i (θ₁ i) η)) ∪
      ((⋃ j, B'.caps j) ∪ G.level \ (O₂ ∪ ⋃ j, B'.openRect j (θ₂ j) η'))
  have hKc : ∀ θ₁ θ₂, IsCompact (K θ₁ θ₂) := fun θ₁ θ₂ =>
    (B.isCompact_liftSet hC hne hO₁ hη0 hη θ₁).union (B'.isCompact_liftSet hC' hne' hO₂ hη'0 hη' θ₂)
  have hoff : ∀ (θ₁ θ₂ : Fin g → ℝ) (r : Fin g → M), (∀ k, r k = B.param k (0, θ₁ k)) →
      (∀ k, r (σ k) = B'.param k (0, θ₂ k)) → ∀ γ : ℝ → M, IsMIntegralCurve γ w →
        (γ 0 = p ∨ ∃ k, γ 0 = r k) → Disjoint (K θ₁ θ₂) (closure (range γ)) := by
    intro θ₁ θ₂ r h₁ h₂ γ hγ h0
    refine (B.disjoint_trajectory_liftSet hC hne hpO₁ hpl hpb hη0 hγ
      (h0.imp id fun ⟨k, hk⟩ => ⟨k, hk.trans (h₁ k)⟩)).union_left ?_
    rw [← (neg_surjective (G := ℝ)).range_comp γ]
    exact B'.disjoint_trajectory_liftSet hC' hne' hpO₂ (hlev.ge hpl) hpb' hη'0
      (isMIntegralCurve_comp_neg hγ) (by
        simpa using h0.imp id fun ⟨k, hk⟩ => ⟨σ.symm k, by
          rw [hk, ← h₂, Equiv.apply_symm_apply]⟩)
  have hon : ∀ (θ₁ θ₂ : Fin g → ℝ) (r : Fin g → M), (∀ k, r k = B.param k (0, θ₁ k)) →
      (∀ k, r (σ k) = B'.param k (0, θ₂ k)) →
      (∀ k, r k ∈ range (α k)) ∧ ∀ k, r k ∈ range (β (σ.symm k)) := fun θ₁ θ₂ r h₁ h₂ =>
    ⟨fun k => by
      rw [← hFc, h₁]
      exact (B.mem_circle_iff_param hC hne).2 ⟨_, rfl⟩, fun k => by
      rw [← hGc, show r k = r (σ (σ.symm k)) by rw [Equiv.apply_symm_apply], h₂]
      exact (B'.mem_circle_iff_param hC' hne').2 ⟨_, rfl⟩⟩
  obtain ⟨hxα, hxβ⟩ := hon θx θx' x (fun k => (hθx k).symm) fun k => (hθx' k).symm
  obtain ⟨hyα, hyβ⟩ := hon θy θy' y (fun k => (hθy k).symm) fun k => (hθy' k).symm
  obtain ⟨u, hu, hueq, huK⟩ := SpinBalls.exists_eqOn_compact hw 1 σ.symm hxα hxβ hp hv h
    (hKc θx θx') (hoff θx θx' x (fun k => (hθx k).symm) fun k => (hθx' k).symm)
  obtain ⟨u', hu', hueq', huK'⟩ := SpinBalls.exists_eqOn_compact hw 1 σ.symm hyα hyβ hp hv' h'
    (hKc θy θy') (hoff θy θy' y (fun k => (hθy k).symm) fun k => (hθy' k).symm)
  refine ⟨u, u', hu, hu', hueq, hueq',
    fun {s₁ s₂ t₁ t₂} hs₁ hs₂ ht₁ ht₂ hs₁p hs₂p ht₁p ht₂p c c' hc hc' => ?_⟩
  set n : M → ℝ × ℂ := fun q => frameCoord he q (u q)
  set n' : M → ℝ × ℂ := fun q => frameCoord he q (u' q)
  have hn0 : ∀ q, n q ≠ 0 := fun q => frameCoord_ne_zero he (hu.2.1 q)
  have hn0' : ∀ q, n' q ≠ 0 := fun q => frameCoord_ne_zero he (hu'.2.1 q)
  have hn : ∀ q ∈ K θx θx', n q = frameMap he q (w q) := fun q hq => by
    show frameCoord he q (u q) = _
    rw [huK q hq]
    exact (frameMap_apply he q _).symm
  have hn' : ∀ q ∈ K θy θy', n' q = frameMap he q (w q) := fun q hq => by
    show frameCoord he q (u' q) = _
    rw [huK' q hq]
    exact (frameMap_apply he q _).symm
  have hFlb : F.level ⊆ F.below := fun q hq => F.mem_below_of_level hq
  have hGlb : F.level ⊆ G.below := fun q hq => G.mem_below_of_level (hlev.ge hq)
  have hsub₁ : ∀ θ : Fin g → ℝ,
      (⋃ i, B.caps i) ∪ F.level \ (O₁ ∪ ⋃ i, B.openRect i (θ i) η) ⊆ F.below := fun θ =>
    union_subset (iUnion_subset fun i q hq => ((B.caps_spec i (hC i) (hne i)).2 q hq).1)
      fun q hq => hFlb hq.1
  have hsub₂ : ∀ θ : Fin g → ℝ,
      (⋃ j, B'.caps j) ∪ G.level \ (O₂ ∪ ⋃ j, B'.openRect j (θ j) η') ⊆ G.below := fun θ =>
    union_subset (iUnion_subset fun j q hq => ((B'.caps_spec j (hC' j) (hne' j)).2 q hq).1)
      fun q hq => G.mem_below_of_level hq.1
  have hs₁' : ∀ q ∈ (⋃ i, B.caps i) ∪ F.level \ (O₁ ∪ ⋃ i, B.openRect i (θx i) η),
      IsSpinor (frameMap he q (w q)) (s₁ q) ∧ s₁ q ≠ 0 :=
    fun q hq => hn q (Or.inl hq) ▸ hs₁p q (hsub₁ θx hq)
  have ht₁' : ∀ q ∈ (⋃ i, B.caps i) ∪ F.level \ (O₁ ∪ ⋃ i, B.openRect i (θy i) η),
      IsSpinor (frameMap he q (w q)) (t₁ q) ∧ t₁ q ≠ 0 :=
    fun q hq => hn' q (Or.inl hq) ▸ ht₁p q (hsub₁ θy hq)
  have hs₂' : ∀ q ∈ (⋃ j, B'.caps j) ∪ G.level \ (O₂ ∪ ⋃ j, B'.openRect j (θx' j) η'),
      IsSpinor ((-frameMap he q) (-w q)) (s₂ q) ∧ s₂ q ≠ 0 := fun q hq => by
    rw [hL₂]; exact hn q (Or.inr hq) ▸ hs₂p q (hsub₂ θx' hq)
  have ht₂' : ∀ q ∈ (⋃ j, B'.caps j) ∪ G.level \ (O₂ ∪ ⋃ j, B'.openRect j (θy' j) η'),
      IsSpinor ((-frameMap he q) (-w q)) (t₂ q) ∧ t₂ q ≠ 0 := fun q hq => by
    rw [hL₂]; exact hn' q (Or.inr hq) ▸ ht₂p q (hsub₂ θy' hq)
  have hturns : ∀ (θ : Fin g → ℝ) {s : M → ℂ × ℂ}, ContinuousOn s F.below →
      (∀ q ∈ (⋃ i, B.caps i) ∪ F.level \ (O₁ ∪ ⋃ i, B.openRect i (θ i) η),
        IsSpinor (frameMap he q (w q)) (s q) ∧ s q ≠ 0) → ∀ i, B.HasEdgeTurns i s :=
    fun θ s hs hsp i => B.hasEdgeTurns_of_caps i hLc hLi
      (hs.mono (((subset_iUnion B.caps i).trans subset_union_left).trans (hsub₁ θ)))
      fun q hq => hsp q (Or.inl (mem_iUnion.2 ⟨i, hq⟩))
  have hturns' : ∀ (θ : Fin g → ℝ) {s : M → ℂ × ℂ}, ContinuousOn s G.below →
      (∀ q ∈ (⋃ j, B'.caps j) ∪ G.level \ (O₂ ∪ ⋃ j, B'.openRect j (θ j) η'),
        IsSpinor ((-frameMap he q) (-w q)) (s q) ∧ s q ≠ 0) → ∀ j, B'.HasEdgeTurns j s :=
    fun θ s hs hsp j => B'.hasEdgeTurns_of_caps j hLc.neg hLi₂
      (hs.mono (((subset_iUnion B'.caps j).trans subset_union_left).trans (hsub₂ θ)))
      fun q hq => hsp q (Or.inl (mem_iUnion.2 ⟨j, hq⟩))
  obtain ⟨A₁, h₁, hA₁, hA₁0, hh₁, he₁⟩ := B.exists_twist_extension hLc hLi hC hne hO₁ hOb hext₁
    hη0 hη θx θy (hs₁.mono (subset_union_right.trans (hsub₁ θx)))
    (ht₁.mono (subset_union_right.trans (hsub₁ θy))) (fun q hq => hs₁' q (Or.inr hq))
    (fun q hq => ht₁' q (Or.inr hq)) (hturns θx hs₁ hs₁') (hturns θy ht₁ ht₁')
  obtain ⟨A₂, h₂, hA₂, hA₂0, hh₂, he₂⟩ := B'.exists_twist_extension hLc.neg hLi₂ hC' hne' hO₂ hOb'
    hext₂ hη'0 hη' θx' θy' (hs₂.mono (subset_union_right.trans (hsub₂ θx')))
    (ht₂.mono (subset_union_right.trans (hsub₂ θy'))) (fun q hq => hs₂' q (Or.inr hq))
    (fun q hq => ht₂' q (Or.inr hq)) (hturns' θx' hs₂ hs₂') (hturns' θy' ht₂ ht₂')
  set φ : M → ℂ := fun q => spinorFactor (s₁ q) (s₂ q)
  set φ' : M → ℂ := fun q => spinorFactor (t₁ q) (t₂ q)
  have hφe : ∀ q ∈ F.level, s₂ q = (φ q * (s₁ q).1, φ q * (s₁ q).2) := fun q hq =>
    eq_spinorFactor (hn0 q) (hs₁p q (hFlb hq)).1 (hs₁p q (hFlb hq)).2 (hs₂p q (hGlb hq)).1
  have hφe' : ∀ q ∈ F.level, t₂ q = (φ' q * (t₁ q).1, φ' q * (t₁ q).2) := fun q hq =>
    eq_spinorFactor (hn0' q) (ht₁p q (hFlb hq)).1 (ht₁p q (hFlb hq)).2 (ht₂p q (hGlb hq)).1
  have hφ0 : ∀ q ∈ F.level, φ q ≠ 0 := fun q hq e =>
    (hs₂p q (hGlb hq)).2 (by rw [hφe q hq, e]; simp)
  have hφ0' : ∀ q ∈ F.level, φ' q ≠ 0 := fun q hq e =>
    (ht₂p q (hGlb hq)).2 (by rw [hφe' q hq, e]; simp)
  have hφc : ContinuousOn φ F.level :=
    continuousOn_spinorFactor (hs₁.mono hFlb) (hs₂.mono hGlb) fun q hq => (hs₁p q (hFlb hq)).2
  have hφc' : ContinuousOn φ' F.level :=
    continuousOn_spinorFactor (ht₁.mono hFlb) (ht₂.mono hGlb) fun q hq => (ht₁p q (hFlb hq)).2
  -- the class killed by the lower side
  let vA : C(F.level, Circle) := ⟨fun q => ⟨A₁ q / (‖A₁ q‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 (hA₁0 q (hFlb q.2)))])⟩, by
    have h := (hA₁.mono hFlb).domRestrict
    exact (h.div (Complex.continuous_ofReal.comp h.norm) fun q =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hA₁0 q (hFlb q.2)))).subtype_mk _⟩
  have hvA : ∀ q : F.level, A₁ q = ‖A₁ q‖ * vA q := fun q => (mul_div_cancel₀ _
    (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hA₁0 q (hFlb q.2))))).symm
  refine ⟨Bruschlinsky.cls vA, mem_degreeKer.2 fun i => ?_, fun j δ hδ => ?_⟩
  · have h1 := winds_edge_of_degree B i (B.band_spec i (θ := 0) hη0 hη).2.1 (a' i) (hρ i)
      (hsurj i) (hper i) (hmono i) (hΦ i) (hA₁.mono hFlb) (fun q hq => hA₁0 q (hFlb hq)) hvA
      (le_of_eq (abs_of_pos (B.ε_pos i)))
    have h2 := winds_edge_eq_zero B i (hC i) (hne i) hA₁ hA₁0 (abs_of_pos (B.ε_pos i))
    exact (mul_eq_zero.1 (Winds.unique h1 h2)).resolve_left (by rcases hρ i with e | e <;> simp [e])
  -- along an upper edge
  set γ : ℝ → M := fun θ => B'.param j (δ, θ)
  have hγc : Continuous γ := (B'.continuousOn_param j).comp_continuous (by fun_prop)
    fun θ => ⟨abs_le.1 hδ.le, mem_univ _⟩
  have hγp : Periodic γ (2 * π) := fun θ => by simpa using B'.param_add_int j δ θ 1
  have hγb : ∀ θ, γ θ ∈ B'.band j := fun θ => mem_image_of_mem _ ⟨abs_le.1 hδ.le, mem_univ _⟩
  have hblev : B'.band j ⊆ F.level := fun q hq =>
    hlev.le ((B'.band_spec j (θ := 0) hη'0 hη').2.1 hq)
  have hγ₁ : ∀ θ, γ θ ∈ F.level \ (O₁ ∪ ⋃ i, (B.openRect i (θx i) η ∪ B.openRect i (θy i) η)) :=
    fun θ => ⟨hblev (hγb θ), fun h => h.elim (hedge j δ θ hδ).1 fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hi.elim ((hedge j δ θ hδ).2 i).1 ((hedge j δ θ hδ).2 i).2⟩
  have hγ₂ : ∀ θ, γ θ ∈ G.level \
      (O₂ ∪ ⋃ k, (B'.openRect k (θx' k) η' ∪ B'.openRect k (θy' k) η')) :=
    fun θ => ⟨hlev.ge (hblev (hγb θ)), fun h => h.elim
      (fun h => disjoint_left.1 (hOb' j) h (hγb θ)) fun h => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 h
        obtain ⟨⟨δ', r⟩, ⟨hδ', -⟩, hq⟩ := hk.elim (fun h => (image_mono (Set.prod_mono le_rfl
          (subset_univ _)) h : γ θ ∈ B'.param k '' (Ioo (-B'.ε k) (B'.ε k) ×ˢ univ)))
          fun h => image_mono (Set.prod_mono le_rfl (subset_univ _)) h
        have hs : (δ', r) ∈ B'.strip k := ⟨Ioo_subset_Icc_self hδ', mem_univ _⟩
        obtain rfl : k = j := not_ne_iff.1 fun hkj =>
          disjoint_left.1 (B'.disjoint hkj) (mem_image_of_mem _ hs)
            (show B'.param k (δ', r) ∈ B'.band j by rw [hq]; exact hγb θ)
        have := (B'.eq_of_param k (p' := (δ, θ)) hs ⟨abs_le.1 hδ.le, mem_univ _⟩ hq).1
        simp only at this
        subst this
        exact (abs_lt.2 hδ').ne hδ⟩
  have hturn' : ∀ θ, B'.turn θx' θy' (γ θ) = 0 := fun θ => by
    rw [B'.turn_param j θx' θy' ⟨abs_le.1 hδ.le, mem_univ _⟩, bandTurn_edge _ _ _ _ (B'.ε_pos j) hδ]
  set f : M → ℂ := fun q => φ' q / φ q * A₁ q
  have hfc : ContinuousOn f F.level := (hφc'.div hφc hφ0).mul (hA₁.mono hFlb)
  have hf0 : ∀ q ∈ F.level, f q ≠ 0 := fun q hq =>
    mul_ne_zero (div_ne_zero (hφ0' q hq) (hφ0 q hq)) (hA₁0 q (hFlb hq))
  have hprod : ∀ θ, f (γ θ) * Complex.exp (2 * π * Complex.I * B.turn θx θy (γ θ)) =
      A₂ (γ θ) * Complex.exp (h₂ (γ θ) - h₁ (γ θ)) := fun θ => by
    set q := γ θ
    have hl : q ∈ F.level := hblev (hγb θ)
    have hq₁ := hγ₁ θ
    have hq := hγ₂ θ
    have hnq : n q = frameMap he q (w q) := hn q (Or.inr (Or.inr ⟨hq.1, fun h => hq.2 (h.imp id
      fun h => iUnion_mono (fun k => subset_union_left) h)⟩))
    have hnq' : n' q = frameMap he q (w q) := hn' q (Or.inr (Or.inr ⟨hq.1, fun h => hq.2 (h.imp id
      fun h => iUnion_mono (fun k => subset_union_right) h)⟩))
    have e₁ := eq_spinorFactor (hn0 q) (hs₁p q (hFlb hl)).1 (hs₁p q (hFlb hl)).2
      (show IsSpinor (n q) (t₁ q) by rw [hnq, ← hnq']; exact (ht₁p q (hFlb hl)).1)
    have e₂ := eq_spinorFactor (hn0 q) (hs₂p q (hGlb hl)).1 (hs₂p q (hGlb hl)).2
      (show IsSpinor (n q) (t₂ q) by rw [hnq, ← hnq']; exact (ht₂p q (hGlb hl)).1)
    rw [he₁ q hq₁] at e₁
    rw [he₂ q hq, hturn'] at e₂
    have h3 := hφe' q hl
    rw [e₁, e₂, hφe q hl] at h3
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ← mul_assoc] at h3
    have h4 := spinorFactor_mul (hs₁p q (hFlb hl)).2
    have key : A₂ q * Complex.exp (h₂ q) * φ q = φ' q * (A₁ q * Complex.exp (h₁ q) *
        Complex.exp (2 * π * Complex.I * B.turn θx θy q)) := by
      rw [← h4 (A₂ q * Complex.exp (h₂ q) * φ q), h3, ← mul_assoc, ← mul_assoc]
      exact h4 _
    have := hφ0 q hl
    have := Complex.exp_ne_zero (h₁ q)
    show φ' q / φ q * A₁ q * _ = _
    rw [Complex.exp_sub]
    field_simp
    linear_combination -key
  have hfγ : Continuous fun θ => f (γ θ) := hfc.comp_continuous hγc fun θ => hblev (hγb θ)
  have hEc : Continuous fun θ => Complex.exp (2 * π * Complex.I * B.turn θx θy (γ θ)) := by
    refine (((hA₂.mono hGlb).comp_continuous hγc fun θ => hblev (hγb θ)).mul
      (Complex.continuous_exp.comp ((hh₂.comp_continuous hγc hγ₂).sub
        (hh₁.comp_continuous hγc hγ₁)))).div hfγ
        (fun θ => hf0 _ (hblev (hγb θ))) |>.congr fun θ => ?_
    simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply, Pi.sub_apply]
    rw [← hprod θ, mul_div_cancel_left₀ _ (hf0 _ (hblev (hγb θ)))]
  obtain ⟨d, hd⟩ := exists_winds hEc (fun θ => Complex.exp_ne_zero _) fun θ => by
    simp only [hγp θ]
  have hm := winds_edge_of_degree B' j hblev (b' j) (hρ' j) (hsurj' j) (hper' j) (hmono' j) (hΦ' j)
    hfc hf0 (v := c' / c * vA) (fun q => by
      show φ' q / φ q * A₁ q = _
      simp only [f, ContinuousMap.mul_apply, ContinuousMap.div_apply, Circle.coe_mul,
        Circle.coe_div, norm_mul, norm_div, Complex.ofReal_mul, Complex.ofReal_div]
      conv_lhs => rw [show φ' q = ‖φ' q‖ * (c' q : ℂ) from hc' q,
        show φ q = ‖φ q‖ * (c q : ℂ) from hc q, hvA q]
      ring) hδ.le
  have h0 : Winds (fun θ => A₂ (γ θ) * Complex.exp (h₂ (γ θ) - h₁ (γ θ))) (0 + 0) := by
    refine (winds_edge_eq_zero B' j (hC' j) (hne' j) hA₂ hA₂0 hδ).mul
      ⟨fun θ => h₂ (γ θ) - h₁ (γ θ),
        (hh₂.comp_continuous hγc hγ₂).sub (hh₁.comp_continuous hγc hγ₁), fun θ => rfl, ?_⟩
    have e := hγp 0
    rw [zero_add] at e
    simp only [e]
    simp
  have hsum := Winds.unique (hm.mul hd) (by simpa only [← hprod] using h0)
  convert hd using 1
  rw [← Bruschlinsky.degree_cls, Bruschlinsky.cls_mul, Bruschlinsky.cls_div, map_add, map_sub]
    at hsum
  rw [map_sub, map_sub]
  linear_combination -hsum

end FurtherProofs.RationalSurgery.FarFloer.Cosmetic

end
