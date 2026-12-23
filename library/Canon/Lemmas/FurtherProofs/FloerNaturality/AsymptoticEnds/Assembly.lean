/-
Limits of triangles of families that equal one family on exhausting parts.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckCharts
import Canon.Lemmas.FurtherProofs.FloerNaturality.AsymptoticEnds.Breaking

/-!
# Triangles of families that exhaust

Let families over the triangle equal one family `J` of the data on exhausting parts of the triangle
without its vertices, and let their translates towards the vertices have limits.  Triangles of
these families with bounded energy have a subsequence that converges, off points of concentration,
to a triangle of `J` and, in windows at the three vertices, to discs of the limits.

## Main definitions

* `FurtherProofs.FloerNaturality.IsExhaustingSequence`: the triangles.
* `FurtherProofs.FloerNaturality.HasAsymptotics`: the conditions at a vertex.

## Main results

* `FurtherProofs.FloerNaturality.hasAsymptotics_of_tendstoPath`: the conditions for a path.
* `FurtherProofs.FloerNaturality.IsExhaustingSequence.exists_breaking`: the limit.
-/

open Complex Filter Set Metric MeasureTheory HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology NNReal ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Regions

variable {β : Type*} {F : ℕ → ℂ → β} {J : ℂ → β}

/-- Where families equal another one on exhausting parts of the punctured triangle, they do so, in
a turned chart, eventually about every point that the chart sends there with its neighbours. -/
theorem exists_closedBall_subset_of_exhausts
    (hFJ : ∀ C ⊆ puncturedTriangle, IsCompact C → ∀ᶠ n in atTop, ∀ z ∈ C, F n z = J z) {r : ℂ}
    {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hmem : ∀ p ∈ O ∩ Icc (0 : ℝ) 1 ×ˢ univ, discChart r (p.1 + p.2 * I) ∈ puncturedTriangle)
    {z : ℝ × ℝ} (hz : z ∈ O) :
    ∃ s > 0, ∀ᶠ n in atTop, closedBall z s ⊆ interior {p | p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      F n (discChart r (p.1 + p.2 * I)) = J (discChart r (p.1 + p.2 * I))} := by
  obtain ⟨s, hs, hsO⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hz)
  have hK : IsCompact (closedBall z s ∩ Icc (0 : ℝ) 1 ×ˢ univ) :=
    (isCompact_closedBall z s).inter_right (isClosed_Icc.prod isClosed_univ)
  refine ⟨s / 2, half_pos hs, (hFJ _ ?_ (hK.image_of_continuousOn fun p hp =>
    (contDiffAt_discChart_coord (r := r) hp.2.1).continuousAt.continuousWithinAt)).mono
      fun n hn => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hmem p ⟨hsO hp.1, hp.2⟩
  · exact (closedBall_subset_ball (half_lt_self hs)).trans (interior_maximal
      (fun p hp hpS => hn _ ⟨p, ⟨ball_subset_closedBall hp, hpS⟩, rfl⟩) isOpen_ball)

end Regions

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

/-- The maps `u n` are triangles of the classes `ψ n` for families `F n` of almost complex
structures that equal `J` on exhausting parts of the punctured triangle.  They are smooth off the
vertices, have bounded energy, are tamed with one constant and meet the diagonal at isolated
points. -/
structure IsExhaustingSequence
    (J : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    {i j l : Fin N} {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (ψ : ℕ → D.TriClass x y v)
    (u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) : Prop where
  /-- The structures are almost complex. -/
  sq : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ∀ (p : SymmetricProductSpace D.Surface D.d)
    (w : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p), F n z p (F n z p w) = -w
  /-- They equal `J` on exhausting parts. -/
  exhausts : ∀ C ⊆ puncturedTriangle, IsCompact C → ∀ᶠ n in atTop, ∀ z ∈ C, F n z = J z
  /-- The maps are triangles. -/
  mem : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) (ψ n)
  /-- They are smooth off the vertices. -/
  smooth : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension (u n)) puncturedTriangle
  /-- Their energy is bounded. -/
  energy_le : ∃ (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p) (A : ℝ≥0),
    ∀ n, energy g (ball 0 1) (diskExtension (u n)) ≤ A
  /-- One constant tames them. -/
  tamed : ∃ C > 0, ∀ n (r : ℂ), ‖r‖ = 1 → ∀ τ : ℝ, ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
    IsTamedAt Δ.metric C (Bubble.shiftTime (cornerForm r (diskExtension (u n))) τ) z ∧
      ∀ᶠ w in 𝓝[≠] z, (SymmetricProductSpace.points
        (Bubble.shiftTime (cornerForm r (diskExtension (u n))) τ w)).Nodup

/-- Towards the end `σ` of the chart turned by `r` the maps `u n` have bounded derivatives where
their energy is small, and the translates of the families `F n` subconverge to members of `G`, which
are the complex structure on the set of the data. -/
structure HasAsymptotics {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : SymmetricProductSpace D.Surface D.d → W) (a b : Fin N) (r : ℂ) (σ : ℝ)
    (F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) {κ : Type*}
    (G : κ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p) : Prop where
  /-- The derivatives are bounded where there is little energy. -/
  bound : ∃ R q : ℝ, 0 < q ∧ ∀ (k : ℕ), ∀ s > 0, ∃ C, ∀ n z, closedBall z s ⊆ {p | R < σ * p.2} →
    squareIntegral (e ∘ cornerForm r (diskExtension (u n))) z s < ENNReal.ofReal q →
      ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ univ) ∩ closedBall z (s / 4),
        ‖iteratedFDerivWithin ℝ k (e ∘ cornerForm r (diskExtension (u n)))
          (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ C
  /-- The limits satisfy the hypotheses of compactness. -/
  isStructureFamily : IsStructureFamily (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a)) G
  /-- They are the complex structure on the set of the data. -/
  standard : ∀ k, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ p ∈ Δ.nearDiagonal,
    ∀ w : Fin D.d → ℂ, G k z p w = Complex.I • w
  /-- They are the limits of the translates. -/
  hasTranslateLimits : HasTranslateLimits (atTop ×ˢ comap (σ * ·) atTop)
    (fun n p => F n (discChart r (p.1 + p.2 * I))) G

variable {Δ} {i j l : Fin N}
  {J : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {ψ : ℕ → D.TriClass x y v}
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

/-- The conditions at a vertex where the families tend to a path of the data. -/
theorem hasAsymptotics_of_tendstoPath {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W} {a b : Fin N} (hne : a ≠ b) {r : ℂ} {σ : ℝ}
    {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    (hbd : ∃ R q : ℝ, 0 < q ∧ ∀ (k : ℕ), ∀ s > 0, ∃ C, ∀ n z,
      closedBall z s ⊆ {p | R < σ * p.2} →
        squareIntegral (e ∘ cornerForm r (diskExtension (u n))) z s < ENNReal.ofReal q →
          ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ univ) ∩ closedBall z (s / 4),
            ‖iteratedFDerivWithin ℝ k (e ∘ cornerForm r (diskExtension (u n)))
              (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ C)
    (hF : TendstoPath σ (fun n p => F n (discChart r (p.1 + p.2 * I))) P) :
    HasAsymptotics Δ e a b r σ F u fun (_ : Unit) z => P z.1 where
  bound := hbd
  isStructureFamily := (Δ.pairData a b hne).toNearlySymmetricData.isStructureFamily_const hP Unit
  standard _ z hz p hp w := hP.2.1 z.1 hz.1 p hp w
  hasTranslateLimits := hF.hasTranslateLimits

/-- The conditions at a vertex pass to subsequences. -/
theorem HasAsymptotics.comp_tendsto {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W} {a b : Fin N} {r : ℂ} {σ : ℝ} {κ : Type*}
    {G : κ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (H : HasAsymptotics Δ e a b r σ F u G) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    HasAsymptotics Δ e a b r σ (fun n => F (φ n)) (fun n => u (φ n)) G where
  bound := H.bound.imp fun _ h => h.imp fun _ h => ⟨h.1, fun k s hs =>
    (h.2 k s hs).imp fun _ h n => h (φ n)⟩
  isStructureFamily := H.isStructureFamily
  standard := H.standard
  hasTranslateLimits := H.hasTranslateLimits.comp_tendsto hφ

namespace IsExhaustingSequence

/-- Subsequences are of the same kind. -/
theorem comp_tendsto (H : IsExhaustingSequence Δ J F ψ u) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    IsExhaustingSequence Δ J (fun n => F (φ n)) (fun n => ψ (φ n)) (fun n => u (φ n)) where
  sq n := H.sq (φ n)
  exhausts C hC hCc := hφ.eventually (H.exhausts C hC hCc)
  mem n := H.mem (φ n)
  smooth n := H.smooth (φ n)
  energy_le := H.energy_le.imp fun _ h => h.imp fun _ h n => h (φ n)
  tamed := H.tamed.imp fun _ h => ⟨h.1, fun n => h.2 (φ n)⟩

/-- The triangles solve the equations in the three charts. -/
theorem isStripSolution (H : IsExhaustingSequence Δ J F ψ u) (n : ℕ) :
    IsStripSolution (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i))
        (fun p => F n (discChart 1 (p.1 + p.2 * I))) upperDomain
        (cornerForm 1 (diskExtension (u n))) ∧
      IsStripSolution (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i))
        (fun p => F n (discChart 1 (p.1 + p.2 * I))) lowerDomain
        (cornerForm 1 (diskExtension (u n))) ∧
      IsStripSolution (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j))
        (fun p => F n (discChart (-I) (p.1 + p.2 * I))) cornerDomain
        (cornerForm (-I) (diskExtension (u n))) := by
  obtain ⟨⟨-, -, -, hα, hβ, hγ⟩, -, -, heq⟩ := H.mem n
  have hval : ∀ (z : ℂ) (hz : ‖z‖ = 1),
      diskExtension (u n) z = u n ⟨z, mem_closedBall_zero_iff.2 hz.le⟩ := fun z hz =>
    StripDisc.diskExtension_apply _
  exact ⟨isStripSolution_upper (H.sq n) (H.smooth n) heq (fun z h h' => hval z h ▸ hα _ h h')
      (fun z h h' h'' => hval z h ▸ hγ _ h h' h''),
    isStripSolution_lower (H.sq n) (H.smooth n) heq (fun z h h' => hval z h ▸ hα _ h h')
      (fun z h h' h'' => hval z h ▸ hβ _ h h' h''),
    isStripSolution_corner (H.sq n) (H.smooth n) heq (fun z h h' h'' => hval z h ▸ hβ _ h h' h'')
      (fun z h h' h'' => hval z h ▸ hγ _ h h' h'')⟩

/-- **The limit of triangles of exhausting families.**  A subsequence converges, off points of
concentration, to a triangle of `J` and breaks at the three vertices into discs for the limits of
the translated families. -/
theorem exists_breaking (H : IsExhaustingSequence Δ J F ψ u) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l)
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
    (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {κ₀ κ₁ κ₂ κ₃ : Type*} [Finite κ₀] (h : κ₀ → C(SymmetricProductSpace D.Surface D.d, Circle))
    {G₁ : κ₁ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    {G₂ : κ₂ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    {G₃ : κ₃ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (H₁ : HasAsymptotics Δ e i j 1 (-1) F u G₁) (H₂ : HasAsymptotics Δ e j l (-I) (-1) F u G₂)
    (H₃ : HasAsymptotics Δ e i l 1 1 F u G₃) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ (φ : ℕ → ℕ) (x' : D.Generator i j) (y' : D.Generator j l) (v' : D.Generator i l)
      (c₀ : D.TriClass x' y' v') (U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (B₀ : Set (ℝ × ℝ))
      (_ : AsymptoticBreaking Δ h e G₁ 1 (-1) ρ₀
        (fun n p => F (φ n) (discChart 1 (p.1 + p.2 * I))) (fun n => u (φ n)) x x')
      (_ : AsymptoticBreaking Δ h e G₂ (-I) (-1) ρ₀
        (fun n p => F (φ n) (discChart (-I) (p.1 + p.2 * I))) (fun n => u (φ n)) y y')
      (_ : AsymptoticBreaking Δ h e G₃ 1 1 ρ₀
        (fun n p => F (φ n) (discChart 1 (p.1 + p.2 * I))) (fun n => u (φ n)) v' v),
      StrictMono φ ∧ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J c₀ ∧
        Δ.IsBubbledCore (range D.w) e (fun n => u (φ n)) U B₀ := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨g, A, hA⟩ := H.energy_le
  obtain ⟨Cg, hCg⟩ := exists_forall_dirichletIntegral_cornerForm_le g (he i j hij).contMDiff
  set A' : ℝ := ((Cg * A : ℝ≥0) : ℝ)
  have hen : ∀ (r : Circle) n,
      dirichletIntegral (e ∘ cornerForm (r : ℂ) (diskExtension (u n))) univ ≤
        ENNReal.ofReal A' := fun r n => by
    obtain ⟨-, -, hsm, -⟩ := H.mem n
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]
    exact (hCg r (u n) hsm).trans (by gcongr; exact hA _)
  have hA₁ : ∀ n, dirichletIntegral (e ∘ cornerForm 1 (diskExtension (u n))) univ ≤
      ENNReal.ofReal A' := fun n => by simpa using hen 1 n
  have hA₂ : ∀ n, dirichletIntegral (e ∘ cornerForm (-I) (diskExtension (u n))) univ ≤
      ENNReal.ofReal A' := fun n => hen circleNegI n
  obtain ⟨C, hC, hgood⟩ := H.tamed
  obtain ⟨R₁, q₁, hq₁, hbd₁⟩ := H₁.bound
  obtain ⟨R₂, q₂, hq₂, hbd₂⟩ := H₂.bound
  obtain ⟨R₃, q₃, hq₃, hbd₃⟩ := H₃.bound
  -- the core
  obtain ⟨ε, hε, -, hε1, hεc⟩ := exists_regions_of_core 1 one_pos
  have hopen : IsOpen {p : ℝ × ℝ | p ≠ 0} := isOpen_ne
  set E : ℂ → ℕ → Set (ℝ × ℝ) := fun r n => interior {p | p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
    F n (discChart r (p.1 + p.2 * I)) = J (discChart r (p.1 + p.2 * I))}
  have hsol := fun n => H.isStripSolution n
  have hcongr : ∀ {a b : Fin N} {O : Set (ℝ × ℝ)} {r : ℂ} {n : ℕ},
      IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
        (fun p => F n (discChart r (p.1 + p.2 * I))) O (cornerForm r (diskExtension (u n))) →
      IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
        (fun p => J (discChart r (p.1 + p.2 * I))) (O ∩ E r n)
        (cornerForm r (diskExtension (u n))) := fun {a b O r n} h =>
    (h.mono (h.isOpen.inter isOpen_interior) inter_subset_left).congr_structure fun p hp =>
      (interior_subset hp.1.2 ⟨Ioo_subset_Icc_self hp.2.1, mem_univ _⟩).symm
  have hmem₁ : ∀ p ∈ {p : ℝ × ℝ | p ≠ 0} ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      discChart 1 (p.1 + p.2 * I) ∈ puncturedTriangle := fun p hp =>
    ⟨mem_closedBall_zero_iff.2 (norm_discChart_le norm_one (re_coord_mem hp.2)), by
      rw [discChart, one_mul]
      refine stripMap_notMem_vertices (re_coord_mem hp.2) fun h => hp.1 (Prod.ext ?_ ?_)
      · simpa using congrArg re h
      · simpa using congrArg im h⟩
  have hmem₂ : ∀ p ∈ cornerDomain ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      discChart (-I) (p.1 + p.2 * I) ∈ puncturedTriangle := fun p hp =>
    ⟨mem_closedBall_zero_iff.2 (norm_discChart_le (by simp) (re_coord_mem hp.2)),
      discChart_notMem_vertices (re_coord_mem hp.2) (by rw [im_coord]; exact hp.1)⟩
  obtain ⟨φ, x', y', v', c₀, U, q, B₁, B₂, B₃, hφ, hU, hP₁, hP₂, hP₃, hcore⟩ :=
    Δ.exists_bubbled_core hij hjl hil hfam he (E₁ := E 1) (E₂ := E (-I))
      (fun n => ⟨hcongr (hsol n).1, hcongr (hsol n).2.1, hcongr (hsol n).2.2⟩)
      (fun z _ hz0 => exists_closedBall_subset_of_exhausts H.exhausts hopen hmem₁ hz0)
      (fun z _ hz => exists_closedBall_subset_of_exhausts H.exhausts isOpen_cornerDomain hmem₂
        (show z.2 < 0 by linarith))
      hA₁ hA₂ hC (fun n r hr => hgood n r (by rcases hr with rfl | rfl <;> simp))
      one_pos hε hε1 hεc
  -- how far out the ends begin
  obtain ⟨M, hM⟩ := exists_forall_abs_snd_lt (hP₁.finite.union (hP₂.finite.union hP₃.finite))
  have hW := hU.choose
  set R₀ : ℝ := |R₁| + |R₂| + |R₃| with hR₀
  set R : ℝ := R₀ + |M| + ε + 3 with hR
  have hR₀₀ : 0 ≤ R₀ := by positivity
  have hRs : R₁ ≤ R₀ ∧ R₂ ≤ R₀ ∧ R₃ ≤ R₀ ∧ R₀ + 3 ≤ R ∧ M < R ∧ ε < R := by
    have := le_abs_self R₁
    have := le_abs_self R₂
    have := le_abs_self R₃
    have := le_abs_self M
    have := abs_nonneg R₁
    have := abs_nonneg R₂
    have := abs_nonneg R₃
    have := abs_nonneg M
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hopenσ : ∀ σ : ℝ, IsOpen {p : ℝ × ℝ | R₀ < σ * p.2} := fun σ =>
    isOpen_lt continuous_const (continuous_const.mul continuous_snd)
  have hwin : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ σ * z.2 →
      closedBall z 1 ⊆ {p | R₀ < σ * p.2} := fun {σ} hσ z _ hz p hp => by
    have hd := abs_le.1 ((le_max_right _ _).trans (mem_closedBall.1 hp) : |p.2 - z.2| ≤ 1)
    change R₀ < σ * p.2
    rcases hσ with rfl | rfl <;> linarith [hd.1, hd.2, hRs.2.2.2.1]
  have hsub : ∀ {R' σ : ℝ}, R' ≤ R₀ → {p : ℝ × ℝ | R₀ < σ * p.2} ⊆ {p | R' < σ * p.2} :=
    fun h p hp => h.trans_lt hp
  have hfar : ∀ {p : ℝ × ℝ}, ε < |p.2| → ε < dist p 0 := fun h =>
    lt_of_lt_of_le h (le_trans (by simp) (le_max_right _ _))
  have habs : ∀ {σ : ℝ} {p : ℝ × ℝ}, σ = 1 ∨ σ = -1 → R < σ * p.2 → R < |p.2| := fun hσ h => by
    rcases hσ with rfl | rfl
    · exact h.trans_le ((one_mul _).trans_le (le_abs_self _))
    · exact h.trans_le ((neg_one_mul _).trans_le (neg_le_abs _))
  -- the three vertices, one after another
  obtain ⟨φ₁, hφ₁, ⟨L₁⟩⟩ := exists_asymptoticBreaking Δ hij (he i j hij) h norm_one (Or.inr rfl)
    (hwin (Or.inr rfl)) (fun n => (hsol n).2.1.mono (hopenσ _) fun p (hp : R₀ < -1 * p.2) =>
      Or.inr (by linarith))
    hq₁ (fun k s hs => (hbd₁ k s hs).imp fun _ h n z hz => h n z (hz.trans (hsub hRs.1))) hC
    (fun n => hgood n 1 norm_one) hA₁ H₁.isStructureFamily H₁.standard H₁.hasTranslateLimits hφ hP₁
    (fun p hp => ⟨⟨⟨Or.inr (by linarith [hp.1.out]), hfar (hRs.2.2.2.2.2.trans
      (habs (Or.inr rfl) hp.1))⟩, hp.2⟩, fun hB => (hRs.2.2.2.2.1.trans
        (habs (Or.inr rfl) hp.1)).not_gt (hM p (Or.inl hB))⟩)
    (x := x) (x' := x') (x₀ := x) (x₁ := x')
    (fun n a ha => (H.mem n).choose.1 a (by rw [ha]; push_cast; ring))
    (fun a ha => hW.1 a (by rw [ha]; push_cast; ring)) (Or.inr ⟨rfl, rfl, rfl⟩) hρ₀
  obtain ⟨φ₂, hφ₂, ⟨L₂⟩⟩ := exists_asymptoticBreaking Δ hjl (he j l hjl) h
    (show ‖(-I : ℂ)‖ = 1 by simp) (Or.inr rfl) (hwin (Or.inr rfl))
    (fun n => (hsol n).2.2.mono (hopenσ _) fun p (hp : R₀ < -1 * p.2) =>
      show p.2 < 0 by linarith)
    hq₂ (fun k s hs => (hbd₂ k s hs).imp fun _ h n z hz => h n z (hz.trans (hsub hRs.2.1))) hC
    (fun n => hgood n (-I) (by simp)) hA₂ H₂.isStructureFamily H₂.standard H₂.hasTranslateLimits
    (hφ.comp hφ₁) (hP₂.comp_subseq hφ₁ le_rfl)
    (fun p hp => ⟨⟨show p.2 < -1 by linarith [hp.1.out], hp.2⟩, fun hB => (hRs.2.2.2.2.1.trans
      (habs (Or.inr rfl) hp.1)).not_gt (hM p (Or.inr (Or.inl hB)))⟩)
    (x := y) (x' := y') (x₀ := y) (x₁ := y')
    (fun n a ha => (H.mem n).choose.2.1 a (by
      rw [ha]
      push_cast
      linear_combination I_mul_I))
    (fun a ha => hW.2.1 a (by
      rw [ha]
      push_cast
      linear_combination I_mul_I)) (Or.inr ⟨rfl, rfl, rfl⟩) hρ₀
  obtain ⟨φ₃, hφ₃, ⟨L₃⟩⟩ := exists_asymptoticBreaking Δ hil (he i l hil) h norm_one (Or.inl rfl)
    (hwin (Or.inl rfl)) (fun n => (hsol n).1.mono (hopenσ _) fun p (hp : R₀ < 1 * p.2) =>
      Or.inr (by linarith))
    hq₃ (fun k s hs => (hbd₃ k s hs).imp fun _ h n z hz => h n z (hz.trans (hsub hRs.2.2.1))) hC
    (fun n => hgood n 1 norm_one) hA₁ H₃.isStructureFamily H₃.standard H₃.hasTranslateLimits
    ((hφ.comp hφ₁).comp hφ₂) (hP₃.comp_subseq (hφ₁.comp hφ₂) le_rfl)
    (fun p hp => ⟨⟨⟨Or.inr (by linarith [hp.1.out]), hfar (hRs.2.2.2.2.2.trans
      (habs (Or.inl rfl) hp.1))⟩, hp.2⟩, fun hB => (hRs.2.2.2.2.1.trans
        (habs (Or.inl rfl) hp.1)).not_gt (hM p (Or.inr (Or.inr hB)))⟩)
    (x := v) (x' := v') (x₀ := v') (x₁ := v)
    (fun n a ha => (H.mem n).choose.2.2.1 a (by rw [ha]; push_cast; ring))
    (fun a ha => hW.2.2.1 a (by rw [ha]; push_cast; ring)) (Or.inl ⟨rfl, rfl, rfl⟩) hρ₀
  exact ⟨fun n => φ (φ₁ (φ₂ (φ₃ n))), x', y', v', c₀, U, _, (L₁.compSubseq hφ₂).compSubseq hφ₃,
    L₂.compSubseq hφ₃, L₃, ((hφ.comp hφ₁).comp hφ₂).comp hφ₃, hU,
    hcore.comp_subseq (hφ₁.comp (hφ₂.comp hφ₃))⟩

end IsExhaustingSequence

end FurtherProofs.FloerNaturality
