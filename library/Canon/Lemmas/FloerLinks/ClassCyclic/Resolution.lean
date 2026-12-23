/-
Every resolution has cyclic lattices on connected classes.
-/
import Canon.Lemmas.FloerLinks.ClassCyclic.Connected
import Canon.Lemmas.FloerLinks.ClassCyclic.Invariance
import Canon.Lemmas.FloerLinks.ClassCyclic.Merge
import Canon.Lemmas.FloerLinks.ClassCyclic.SlideLift
import Canon.Lemmas.FloerLinks.ClassCyclic.Switch
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingResolution

/-!
# Resolutions

The three properties pass through the moves of brick webs and are trace invariants, so every
resolution has them.

## Main results

* `FloerLinks.ClassCyclic.brickMoves_isRegularWeb`: the moves.
* `FloerLinks.ClassCyclic.isClassCyclicOver_resolution`,
  `FloerLinks.ClassCyclic.isClassCyclic_resolution`,
  `FloerLinks.ClassCyclic.hasConnectedClasses_resolution`: every resolution.
-/

open GlFoam GlFoam.FoamBetween GlFoam.Brick GlFoam.Witness LinkPoly.FoamEvaluation MvPolynomial

noncomputable section

namespace FloerLinks.ClassCyclic

variable {N : ℕ} {𝓡 : Fin N → Fin N → FunctionRing N}

/-- Cyclic lattices of a brick web are generators for the classes of its families. -/
theorem isClassCyclicOver_web_iff (H : ℤ × ℤ →₀ ℤ) :
    IsClassCyclicOver 𝓡 (web H) ↔ ∀ a b : Fin N, a ≠ b →
      ∀ h : HeightFamily H N, HasGeneratorOn (𝓡 a b) a b (brickClass a b h) := by
  refine ⟨fun h a b hab g => h a b hab _ g.2.isColouring, fun h a b hab γ hγ => ?_⟩
  obtain ⟨g, rfl⟩ := exists_familyColouring_eq hγ
  exact h a b hab g

/-- The empty web has cyclic lattices on its one colouring. -/
theorem isClassCyclicOver_empty (𝓡 : Fin N → Fin N → FunctionRing N) :
    IsClassCyclicOver 𝓡 PlaneWeb.empty := by
  classical
  intro a b _ γ₀ hγ₀
  have : IsEmpty (Fin PlaneWeb.empty.numEdges) := Fin.isEmpty
  have key : ∀ F : FoamBetween PlaneWeb.empty PlaneWeb.empty,
      colourVector N F γ₀ * colourCovector N emptyBetween γ₀ =
        algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)
          ((F.stack emptyBetween).toDecoratedFoam.polynomialValue N ℤ).1 := fun F =>
    (Fintype.sum_subsingleton (fun γ => colourVector N F γ * colourCovector N emptyBetween γ)
      γ₀).symm.trans (algebraMap_polynomialValue_int F emptyBetween).symm
  have hone : colourVector N emptyBetween γ₀ * colourCovector N emptyBetween γ₀ = 1 := by
    rw [key, polynomialValue_emptyBetween_stack, OneMemClass.coe_one, map_one]
  have hreg : ∀ v ∈ colourSpan (𝓡 a b) PlaneWeb.empty,
      v γ₀ * colourCovector N emptyBetween γ₀ ∈ 𝓡 a b := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨F, rfl⟩ := hv
      show colourVector N F γ₀ * colourCovector N emptyBetween γ₀ ∈ _
      rw [key F]
      exact (𝓡 a b).algebraMap_mem _
    | zero => simp [zero_mem]
    | add x y _ _ hx hy => rw [Pi.add_apply, add_mul]; exact add_mem hx hy
    | smul c x _ hx =>
      rw [Pi.smul_apply, Subalgebra.smul_def, smul_eq_mul, mul_assoc]
      exact mul_mem c.2 hx
  refine ⟨colourVector N emptyBetween, colourVector_mem _, fun γ _ h0 => ?_, fun v hv => ?_⟩
  · rw [Subsingleton.elim γ γ₀] at h0
    simp [h0] at hone
  · convert const_mem_classAlgebra (S := classOf a b γ₀) (hreg v hv) using 1
    funext γ
    rw [Subsingleton.elim γ.1 γ₀, div_eq_mul_inv, eq_inv_of_mul_eq_one_left hone, inv_inv]

/-- **The properties pass through the moves of brick webs.** -/
theorem brickMoves_isRegularWeb (h𝓡 : ∀ a b, a ≠ b → IsClassRing a b (𝓡 a b)) :
    ColumnWord.BrickMoves N fun H => IsRegularWeb 𝓡 (web H) where
  zero := by
    rw [web_zero]
    exact ⟨hasIntegralSplitting_empty N, isClassCyclicOver_empty 𝓡,
      web_zero ▸ hasConnectedClasses_web 0⟩
  lift H p hb hp := by
    simp only [IsRegularWeb, isClassCyclicOver_web_iff, hasConnectedClasses_web, and_true]
    rw [← hasIntegralSplitting_web_lift hb hp]
    refine and_congr_right fun hs => forall_congr' fun a => forall_congr' fun b =>
      forall_congr' fun hab => ?_
    have := h𝓡 a b hab
    exact hasGeneratorOn_lift_iff (hasStepFoams N) hb hp hab
      (Or.inl fun g => hs.isFillable g.2.isColouring)
  slide H i j hb hc := by
    by_cases hd : H (i, j) = H (i, j + 1)
    · rw [slid, copyValue, hd, sub_self, Finsupp.single_zero, add_zero]
    simp only [IsRegularWeb, isClassCyclicOver_web_iff, hasConnectedClasses_web, and_true]
    rw [← hasIntegralSplitting_slide (hasStepFoams N) hc]
    refine and_congr_right fun hs => forall_congr' fun a => forall_congr' fun b =>
      forall_congr' fun hab => ?_
    have := h𝓡 a b hab
    exact hasGeneratorOn_slid_iff (hasStepFoams N) hc hab hd
      (Or.inl fun g => hs.isFillable g.2.isColouring)
  merge H i j δ m _ hc h := ⟨hasIntegralSplitting_merge (hasStepFoams N) hc h.1,
    (isClassCyclicOver_web_iff _).2 fun a b hab g =>
      have := h𝓡 a b hab
      hasGeneratorOn_merged (hasStepFoams N) hc (fun g => h.1.isFillable g.2.isColouring) hab
        ((isClassCyclicOver_web_iff H).1 h.2.1 a b hab) g,
    hasConnectedClasses_web _⟩
  switch H p hb hw hl h := ⟨hasIntegralSplitting_switch (hasStepFoams N) hb hw
      (fun h1 h2 => (hl h1 h2).1) h.1,
    (isClassCyclicOver_web_iff _).2 fun a b hab g =>
      have := h𝓡 a b hab
      hasGeneratorOn_raised (hasStepFoams N) hw hab (fun g => h.1.isFillable g.2.isColouring)
        ((isClassCyclicOver_web_iff H).1 h.2.1 a b hab)
        (fun h1 h2 => ⟨fun g => (hl h1 h2).1.isFillable g.2.isColouring,
          (isClassCyclicOver_web_iff _).1 (hl h1 h2).2.1 a b hab⟩) g,
    hasConnectedClasses_web _⟩

open ColumnWord PlaneWeb in
/-- Every resolution has the three properties where its thicknesses allow colourings. -/
theorem isRegularWeb_resolution (h𝓡 : ∀ a b, a ≠ b → IsClassRing a b (𝓡 a b))
    (D : DrawnDiagram) (r : D.State) (hgl : (D.resolution r).IsGl N) :
    IsRegularWeb 𝓡 (D.resolution r) := by
  obtain ⟨ε, hε, hs⟩ := D.exists_isSweep_resolution r
  obtain ⟨es, hes⟩ := hs.exists_hasSweep
  exact (brickMoves_isRegularWeb h𝓡).of_hasSweep (isTraceInvariant_isRegularWeb h𝓡) hε hes hgl

/-- A web with a colouring is of thickness at most `N`. -/
theorem isGl_of_isColouring {Γ : PlaneWeb} {γ : Fin Γ.numEdges → Finset (Fin N)}
    (hγ : Γ.IsColouring γ) : Γ.IsGl N := fun e => by
  rw [← hγ.1 e]
  simpa using Finset.card_le_univ (γ e)

/-- **Every resolution is cyclic on classes.** -/
theorem isClassCyclicOver_resolution (h𝓡 : ∀ a b, a ≠ b → IsClassRing a b (𝓡 a b))
    (D : DrawnDiagram) (r : D.State) : IsClassCyclicOver 𝓡 (D.resolution r) :=
  fun a b hab γ hγ => (isRegularWeb_resolution h𝓡 D r (isGl_of_isColouring hγ)).2.1 a b hab γ hγ

/-- Every resolution is cyclic on classes over the functions regular along the diagonals. -/
theorem isClassCyclic_resolution (D : DrawnDiagram) (N : ℕ) (r : D.State) :
    IsClassCyclic N (D.resolution r) :=
  isClassCyclicOver_resolution (fun _ _ _ => inferInstance) D r

/-- **The classes of every resolution connect its colourings.** -/
theorem hasConnectedClasses_resolution (D : DrawnDiagram) (N : ℕ) (r : D.State) :
    HasConnectedClasses N (D.resolution r) := fun γ γ' hγ hγ' =>
  (isRegularWeb_resolution (𝓡 := regularRing) (fun _ _ _ => inferInstance) D r
    (isGl_of_isColouring hγ)).2.2 γ γ' hγ hγ'

end FloerLinks.ClassCyclic
