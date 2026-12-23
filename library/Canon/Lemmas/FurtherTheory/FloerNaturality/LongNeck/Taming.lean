/-
Taming and energy of triangles with a long neck, with constants that do not depend on the neck.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Pieces
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Meets
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEnergyFamily

/-!
# Taming of triangles with a long neck

The family with a strip inserted at its top vertex takes the same values for every length of the
neck.  So one constant of taming and one energy bound serve all lengths.

## Main results

* `FloerAnalysis.exists_insertTop_eq`: the values.
* `FloerAnalysis.exists_taming_insertTop`: one constant of taming.
* `FloerAnalysis.MultiAnalyticData.exists_taming_cornerForm_insertTop`: the taming of triangles.
* `FloerAnalysis.MultiAnalyticData.exists_energy_le_insertTop`: the energy bound.
-/

open Complex Metric Set Filter Function HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal Real

noncomputable section

namespace FloerAnalysis

/-- **The values of the inserted family** do not depend on the length of the neck. -/
theorem exists_insertTop_eq {α : Type*} {R R₁ T T' : ℝ} {K : ℂ → α} {S : ℝ → ℝ → α} {J : ℝ → α}
    (hK : ∀ z ∈ puncturedTriangle, z ∈ outgoingEnd T → K z = J (stripCoordinate z))
    (hS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t < -T', S s t = J s) (hT0 : 0 ≤ T)
    (hT₁ : T < R₁) (hT'₁ : T' < R₁) {z : ℂ} (hz : z ∈ puncturedTriangle) :
    ∃ z' ∈ puncturedTriangle, insertTop R K S z = insertTop R₁ K S z' := by
  obtain ⟨h0, h₁, h₂⟩ := ne_of_mem_puncturedTriangle hz
  have hs := stripCoordinate_mem_Icc_of_norm_le h0 h₁ h₂
  -- the point of the coordinate `s` at a positive time
  have hpt : ∀ t > 0, trianglePoint (stripCoordinate z, t) ∈ puncturedTriangle ∧
      stripTime (trianglePoint (stripCoordinate z, t)) = t ∧
      stripCoordinate (trianglePoint (stripCoordinate z, t)) = stripCoordinate z := fun t ht =>
    ⟨trianglePoint_mem ⟨⟨hs, mem_univ _⟩, fun h => ht.ne' (congrArg Prod.snd h)⟩,
      stripTime_trianglePoint ⟨hs, mem_univ _⟩,
      IsTriangleEnd.stripCoordinate_trianglePoint ⟨hs, mem_univ _⟩⟩
  have hJ : ∃ z' ∈ puncturedTriangle, J (stripCoordinate z) = insertTop R₁ K S z' := by
    obtain ⟨h1, h2, h3⟩ := hpt R₁ (hT0.trans_lt hT₁)
    obtain ⟨-, h4, h5⟩ := ne_of_mem_puncturedTriangle h1
    refine ⟨_, h1, ?_⟩
    rw [insertTop, if_neg (by rw [h2]; exact lt_irrefl _),
      hK _ h1 ((mem_outgoingEnd_iff h4 h5).2 (by rwa [h2])), h3]
  by_cases h : R < stripTime z
  · rw [insertTop, if_pos h]
    rcases le_or_gt (stripTime z - 2 * R + 2 * R₁) T with ht | ht
    · rw [hS _ hs _ (by linarith)]
      exact hJ
    · obtain ⟨h1, h2, h3⟩ := hpt _ (hT0.trans_lt ht)
      exact ⟨_, h1, by rw [insertTop_eq_right hK hS hT'₁ h1 (by rwa [h2]), h2, h3,
        add_sub_cancel_right]⟩
  · rw [insertTop, if_neg h]
    rcases lt_or_ge (stripTime z) (2 * R₁ - T') with ht | ht
    · exact ⟨z, hz, (insertTop_eq_left hK hS hT₁.le hz ht).symm⟩
    · rw [hK z hz ((mem_outgoingEnd_iff h₁ h₂).2 (by linarith))]
      exact hJ

section Taming

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ} {a b c : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {Jab Jbc Jac J' : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {T T' : ℝ}
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {L : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- **One constant of taming** serves the families of all lengths of the neck. -/
theorem exists_taming_insertTop (hg : IsInvariantI g) (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hK : IsTriangleFamily a b c B V g Jab Jbc Jac T K)
    (hL : IsStripFamily a c B V g U Jac J' T' L) (hT1 : 1 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ R, ∀ z ∈ puncturedTriangle, ∀ p : Fin d → S, Injective p →
      ∀ v w : Fin d → ℂ,
        mkDeriv p w = insertTop R K L z (SymmetricProductSpace.mk p) (mkDeriv p v) →
          0 ≤ ∑ k, g.inner (p k) (Complex.I * v k) (w k) ∧
          ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤
            C * ∑ k, g.inner (p k) (Complex.I * v k) (w k) := by
  set R₁ := max T T' + 1
  have h₁ : T < R₁ := (le_max_left T T').trans_lt (lt_add_one _)
  have h₂ : T' < R₁ := (le_max_right T T').trans_lt (lt_add_one _)
  obtain ⟨C, hC, hCb⟩ := exists_taming_triangleFamily hg hV hdiag (ι := Unit)
    (K := fun _ => insertTop R₁ K L) continuous_const fun _ => hK.insertTop hL hT1 h₁ h₂
  refine ⟨C, hC, fun R z hz p hp v w hvw => ?_⟩
  obtain ⟨z', hz', he⟩ := exists_insertTop_eq (R := R) hK.2.2.2.2
    (fun s hs t ht => (hL.2 s hs t).2.1 ht) (zero_le_one.trans hT1) h₁ h₂ hz
  exact hCb () z' hz' p hp v w (he ▸ hvw)

end Taming

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {U : Set (EndomorphismField 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {Jij Jjl J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {F : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {L : StripFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T₀ T' : ℝ}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hJij : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jij)
  (hJjl : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jjl)
  (hJ' : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J')
  (hF : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl J T₀ F)
  (hL : IsStripFamily (range ∘ D.curve i) (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric U
    J J' T' L) (hT₀ : 1 ≤ T₀)
include hij hjl hil hJij hJjl hJ' hF hL hT₀

/-- **Taming of triangles with a long neck.**  In every turned and translated chart the triangles
are tamed with one constant and meet the diagonal at isolated points of the open strip. -/
theorem exists_taming_cornerForm_insertTop :
    ∃ C > 0, ∀ R, T₀ < R → T' < R → ∀ {x : D.Generator i j} {y : D.Generator j l}
      {v : D.Generator i l} {ψ : D.TriClass x y v}
      {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
      u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (insertTop R F L) ψ → ∀ {r : ℂ}, ‖r‖ = 1 → ∀ τ : ℝ,
      ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        IsTamedAt Δ.metric C (Bubble.shiftTime (cornerForm r (diskExtension u)) τ) z ∧
        ∀ᶠ w in 𝓝[≠] z, (SymmetricProductSpace.points
          (Bubble.shiftTime (cornerForm r (diskExtension u)) τ w)).Nodup := by
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  obtain ⟨C, hC, hCb⟩ := exists_taming_insertTop hg hV hdiag hF hL hT₀
  refine ⟨C, hC, fun R hR hR' {x y v ψ u} hu {r} hr τ z hz => ?_⟩
  have hM := hF.insertTop hL hT₀ hR hR'
  obtain ⟨_, _, h⟩ := Δ.exists_taming_cornerForm hij hjl hil hJij hJjl hJ' hM
  refine ⟨?_, (h hu hr τ z hz).2⟩
  have hsol := (Δ.isStripSolution_interior hM hu hr).translate_preimage τ
  have hfun : (fun p : ℝ × ℝ => cornerForm r (diskExtension u) (p + (0, τ))) =
      Bubble.shiftTime (cornerForm r (diskExtension u)) τ := funext fun p =>
    congrArg (cornerForm r (diskExtension u)) (Prod.ext (by simp) rfl)
  rw [hfun] at hsol
  have hmem := mem_puncturedTriangle_of_mem_ball
    (z := discChart r (((z + (0, τ)).1 : ℂ) + (z + (0, τ)).2 * I))
    (mem_ball_zero_iff.2 (norm_discChart_lt hr (by simpa using hz.1)))
  exact isTamedAt_of_equation (fun p hp a b hb => (hCb R _ hmem p hp a b hb).2)
    (eq_apply_of_add_apply_eq_zero _ ((hM.2.1 _ hmem).1.2.1.1 0 (left_mem_Icc.2 zero_le_one) _)
      (hsol.equation z ⟨⟨by simpa using hz.1, mem_univ _⟩, hz⟩))

/-- **The energy of triangles with a long neck** is at most a constant times a bound of the
multiplicities at the marked points, for every length of the neck. -/
theorem exists_energy_le_insertTop
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p) :
    ∃ C : ℝ≥0, ∀ R, T₀ < R → T' < R → ∀ (x : D.Generator i j) (y : D.Generator j l)
      (v : D.Generator i l) (ψ : D.TriClass x y v),
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (insertTop R F L) ψ, ∀ M : ℕ,
        (∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z ψ m → m ≤ (M : ℤ)) →
          energy G (ball 0 1) (diskExtension u) ≤ C * M := by
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  obtain ⟨C₁, hC₁, htame⟩ := exists_taming_insertTop hg hV hdiag hF hL hT₀
  obtain ⟨C, -, hC⟩ := exists_isTamedField_of_taming (g := Δ.metric) G hV hdiag hC₁
  obtain ⟨K₀, hK₀⟩ := Δ.exists_energy_le_of_isTamedField G (i := i) (j := j) (l := l)
  refine ⟨C.toNNReal * K₀, fun R hR hR' x y v ψ u hu M hM => ?_⟩
  have hfam := hF.insertTop hL hT₀ hR hR'
  rw [ENNReal.coe_mul]
  exact hK₀ _ C.toNNReal hfam
    (fun z hz => (hC _ fun p hp a b hab => htame R z hz p hp a b hab).mono
      (Real.le_coe_toNNReal C)) x y v ψ u hu
    (Δ.triangle_energy_ne_top G hij hjl hil hJij hJjl hJ' hfam hu) M hM

end MultiAnalyticData

end FloerAnalysis
