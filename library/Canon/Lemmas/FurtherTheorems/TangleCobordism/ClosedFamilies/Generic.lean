/-
General position of closed tangles.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Exterior.Points
import Canon.Lemmas.Tangle.CrossingMatch

/-!
# General position of closed tangles

A tangle closed by the mirror image of one in general position is in general position exactly when
the tangle is.

## Main results

* `FurtherTheorems.TangleCobordism.exists_isProjectionOf_closeLink_iff`.
-/

open Set Diagram

namespace FurtherTheorems.TangleCobordism

open TangleB (proj planeEquiv toDiagramSpace familyDomain)

variable {k l k₀ l₀ : ℕ} {T₀ : TangleB k₀ l₀} {T : TangleB k l} {a b : Fin k ≃ Fin k₀}
  {h₀ : HasRays T₀} {h : HasRays T} {he : EndsAgree T₀ T a b}
  {D : PlaneDiagram (numCyc (closePerm l l₀ a b))}

/-- A point and a direction of a tangle are those of the closed tangle. -/
theorem exists_deriv_eq (hD : D.IsProjectionOf (closeLink h₀ h he)) {x : Fin k ⊕ Fin l} {s : ℝ}
    (hs : s ∈ familyDomain x) : ∃ i θ, closeLink h₀ h he i θ = toDiagramSpace (T.curve x s) ∧
      ∃ r > (0 : ℝ), deriv (D i) θ = r • planeEquiv (proj (deriv (T.curve x) s)) := by
  obtain ⟨u, hu, -, h1⟩ := exists_innerPoint_eq l₀ a b hs
  refine ⟨_, _, (glueLink_par_of_mem _ (Sum.inl x) hu).trans ?_,
    len (closePerm l l₀ a b) (cyc (closePerm l l₀ a b) (Sum.inl x)) / (2 * Real.pi) *
      deriv (innerPar x) u, mul_pos (div_pos (Nat.cast_pos.2 (len_pos _ _)) Real.two_pi_pos)
      (deriv_innerPar_pos x u), ?_⟩
  · rw [closePiece, boxPiece_inl, T.curve_eq_of_sameParam h1]
  · have h2 : (D (cyc (closePerm l l₀ a b) (Sum.inl x)) : ℝ → _) =
        fun t => vertProj (closeLink h₀ h he (cyc (closePerm l l₀ a b) (Sum.inl x)) t) :=
      funext fun t => hD.1 _ t
    rw [h2, deriv_vertProj_comp (((closeLink h₀ h he).contDiff _).differentiable (by simp) _),
      closeLink, deriv_glueLink_par_of_mem _ _ hu, ← vertProjL_apply, map_smul, vertProjL_apply,
      vertProj_deriv_closePiece, deriv_boxPiece_inl T₀ h, T.deriv_curve_eq_of_sameParam h1,
      mul_smul]
    exact congrArg _ (map_smul planeEquiv (deriv (innerPar x) u) (proj (deriv (T.curve x) s)))

/-- The points and directions of a tangle. -/
theorem exists_eq_of_mem_jets {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) :
    ∃ x, ∃ s ∈ familyDomain x, j = (T.curve x s, deriv (T.curve x) s) := by
  rcases hj with ⟨i, s, hs, rfl⟩ | ⟨i, s, rfl⟩
  · exact ⟨Sum.inl i, s, hs, rfl⟩
  · exact ⟨Sum.inr i, s, trivial, rfl⟩

/-- A tangle is in general position if the closed tangle is. -/
theorem hasGenericProjection_of_isProjectionOf (hD : D.IsProjectionOf (closeLink h₀ h he)) :
    T.HasGenericProjection := by
  refine ⟨fun j hj h1 => ?_, fun j hj j' hj' hne e => ?_, fun p hp p' hp' p'' hp'' e e' => ?_⟩
  · obtain ⟨x, s, hs, rfl⟩ := exists_eq_of_mem_jets hj
    obtain ⟨i, θ, -, r, -, h2⟩ := exists_deriv_eq hD hs
    refine D.deriv_ne_zero i θ (h2.trans ?_)
    rw [show proj (deriv (T.curve x) s) = 0 from h1, map_zero, smul_zero]
  · obtain ⟨x, s, hs, rfl⟩ := exists_eq_of_mem_jets hj
    obtain ⟨x', s', hs', rfl⟩ := exists_eq_of_mem_jets hj'
    obtain ⟨i, θ, h1, r, hr, h2⟩ := exists_deriv_eq hD hs
    obtain ⟨i', θ', h1', r', hr', h2'⟩ := exists_deriv_eq hD hs'
    have h3 := D.planeDet_deriv_ne_zero (i := i) (j := i') (s := θ) (t := θ')
      (by rw [hD.1, hD.1, h1, h1', TangleB.vertProj_toDiagramSpace,
        TangleB.vertProj_toDiagramSpace]; exact congrArg planeEquiv e)
      fun h3 => hne (TangleB.toDiagramSpace_injective
        (h1.symm.trans ((PlaneDiagram.link_apply_eq_of_sameParam _ h3).trans h1')))
    rw [h2, h2', ← map_smul, ← map_smul, TangleB.planeDet_planeEquiv] at h3
    intro h4
    refine h3 ?_
    have h5 : TangleB.det2 (r • proj (deriv (T.curve x) s)) (r' • proj (deriv (T.curve x') s')) =
        r * r' * TangleB.det2 (proj (deriv (T.curve x) s)) (proj (deriv (T.curve x') s')) := by
      simp only [TangleB.det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    exact h5.trans (mul_eq_zero_of_right _ h4)
  · have key : ∀ {p}, p ∈ T.carrier → ∃ i θ, closeLink h₀ h he i θ = toDiagramSpace p ∧
        D i θ = planeEquiv (proj p) := by
      rintro p hp
      obtain ⟨x, s, hs, rfl⟩ := T.exists_curve_eq_of_mem_carrier hp
      obtain ⟨i, θ, h1, -⟩ := exists_deriv_eq hD hs
      exact ⟨i, θ, h1, by rw [hD.1, h1, TangleB.vertProj_toDiagramSpace]⟩
    obtain ⟨i, θ, h1, h2⟩ := key hp
    obtain ⟨i', θ', h1', h2'⟩ := key hp'
    obtain ⟨i'', θ'', h1'', h2''⟩ := key hp''
    have hc : ∀ {i j s t p q}, closeLink h₀ h he i s = toDiagramSpace p →
        closeLink h₀ h he j t = toDiagramSpace q → SameParam i j s t → p = q := fun h3 h4 h5 =>
      TangleB.toDiagramSpace_injective
        (h3.symm.trans ((PlaneDiagram.link_apply_eq_of_sameParam _ h5).trans h4))
    exact (D.no_triple (h2.trans ((congrArg planeEquiv e).trans h2'.symm))
      (h2'.trans ((congrArg planeEquiv e').trans h2''.symm))).imp (hc h1 h1')
        (Or.imp (hc h1' h1'') (hc h1 h1''))

/-- **A closed tangle is in general position exactly when the tangle is**, if the one outside is. -/
theorem exists_isProjectionOf_closeLink_iff (hg₀ : T₀.HasGenericProjection) :
    (∃ D : PlaneDiagram (numCyc (closePerm l l₀ a b)), D.IsProjectionOf (closeLink h₀ h he)) ↔
      T.HasGenericProjection :=
  ⟨fun ⟨_, hD⟩ => hasGenericProjection_of_isProjectionOf hD,
    fun hg => ⟨_, isProjectionOf_closeDiagram h₀ h he hg₀ hg⟩⟩

end FurtherTheorems.TangleCobordism
