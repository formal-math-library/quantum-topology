/-
Regular shapes on two copies of the figure-eight triangulation.
-/
import Canon.KnotResurgence.ShapeHolonomy
import Canon.Lemmas.KnotResurgence.FigureEightCusp
import Canon.Lemmas.StateIntegral.Volume
import Canon.Lemmas.TuraevViro.GluingExamples
import Canon.Skein.Cluster.FockGoncharov.Polygon

/-!
# Regular shapes on two copies of the figure-eight triangulation

Four regular tetrahedra solve the gluing and completeness equations of two disjoint copies of the
figure-eight triangulation and have positive volume, while what is left of the glued space without
its truncation triangles has two components.

## Main results

* `isCompleteShape_regular`: the regular shapes solve all the equations.
* `blochWigner_regular_pos`: a regular tetrahedron has positive volume.
* `not_preconnectedSpace_interior`: the complement of the cusp tori is not connected.
-/

noncomputable section

open Finset UpperHalfSpace

namespace TuraevViro.GluedTetrahedra.TwoCopies

open IdealExamples FigureEightCusp

/-- The loop of one copy under a loop of both. -/
@[reducible] def projectLoop (L : gluing.CuspLoop) : figureEight.CuspLoop where
  n := L.n
  step i := ((L.step i).1.2, (L.step i).2)
  ideal_step _ := trivial
  tet_step_succ i := congrArg (fun x => (x.1.2, x.2)) (L.tet_step_succ i)
  vertex_step_succ i := L.vertex_step_succ i

/-- The signed number of all corners of a loop is that of the loop under it. -/
theorem sum_cornerCount_projectLoop (L : gluing.CuspLoop) :
    ∑ t, ∑ j, L.cornerCount t j = ∑ t, ∑ j, (projectLoop L).cornerCount t j := by
  have h := FigureEightCusp.sum_cornerCount_mul gluing L fun _ _ => 1
  have h' := FigureEightCusp.sum_cornerCount_mul figureEight (projectLoop L) fun _ _ => 1
  simp only [mul_one] at h h'
  rw [h, h']

/-- The incidence numbers of two copies are those of each. -/
theorem edgeCount_gluing (e : Bool × figureEight.Edge) (t : Bool × Bool) (j : Fin 3) :
    gluing.edgeCount (edgeEquiv.symm e) t j =
      if t.1 = e.1 then figureEight.edgeCount e.2 t.2 j else 0 := by
  classical
  have key : ∀ s, gluing.edge t s = edgeEquiv.symm e ↔
      t.1 = e.1 ∧ figureEight.edge t.2 s = e.2 := fun s => by
    rw [← edgeEquiv.apply_eq_iff_eq, Equiv.apply_symm_apply, Prod.ext_iff]
    rfl
  simp only [edgeCount, key]
  split_ifs with h <;> simp [h]

/-- Four regular tetrahedra solve the gluing and completeness equations of the two copies. -/
theorem isCompleteShape_regular : gluing.IsCompleteShape fun _ => ω := by
  refine ⟨⟨fun _ _ => trivial, fun f => isOrientedIdeal_figureEight.2 f.2⟩,
    fun _ => ⟨ω_ne.1, ω_ne.2.1⟩, fun e => ?_, fun L => ?_⟩
  · obtain ⟨e, rfl⟩ := edgeEquiv.symm.surjective e
    have h := isCompleteShape_figureEight.2.2.1 e.2
    simp only [edgeCount_gluing, Fintype.prod_prod_type]
    obtain ⟨b, e⟩ := e
    cases b <;> simpa [Fintype.prod_bool] using h
  · have h := holonomy_figureEight (projectLoop L)
    have hs : ∀ {ι : Type} [Fintype ι] (c : ι → Fin 3 → ℤ),
        ∏ t, ∏ j, ω ^ c t j = ω ^ (∑ t, ∑ j, c t j) := fun {ι} _ c => by
      classical
      simp only [← Finset.sum_product', ← Finset.prod_product']
      induction (Finset.univ ×ˢ Finset.univ : Finset (ι × Fin 3)) using Finset.induction with
      | empty => simp
      | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ω_ne.1]
    simp only [CuspLoop.holonomy, (edgeParameters_ω _).1, hs] at h ⊢
    rw [sum_cornerCount_projectLoop]
    exact h

/-- A regular ideal tetrahedron has positive volume. -/
theorem blochWigner_regular_pos : 0 < Complex.blochWigner ω := by
  have hω : ω = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    apply Complex.ext <;> simp [ω]
  have h2 := Complex.two_mul_im_dilog_eq_figureEightVolume
  have h1 : ‖ω‖ = 1 := by rw [hω, Complex.norm_exp_ofReal_mul_I]
  have hb := Hyperbolic.figureEightVolume_zero_bounds.1
  rw [Complex.blochWigner, h1, Real.log_one, mul_zero, add_zero, hω]
  rw [Complex.dilog_exp_mul_I_im, show Real.pi / 3 / 2 = Real.pi / 6 by ring,
    Hyperbolic.lobachevsky_pi_div_six]
  rw [Hyperbolic.figureEightVolume_zero] at hb
  linarith

/-- The copy in which a point lies. -/
def copyAt : GluedSpace side (fun f => figureEightPerm f.2) (fun _ _ => True) → Bool :=
  Quot.lift (fun p => p.1.1) fun _ _ ⟨_, hp, _, hq, _⟩ =>
    (congrArg Prod.fst hp).trans (congrArg Prod.fst hq).symm

/-- The point is on a truncation triangle. -/
def IsTruncated : GluedSpace side (fun f => figureEightPerm f.2) (fun _ _ => True) → Prop :=
  Quot.lift (fun p => ∃ a, (p.2 : Fin 4 → ℝ) a = 2 / 3) fun p q ⟨f, _, _, _, hq⟩ => propext <| by
    rw [hq]
    exact ((figureEightPerm f.2).symm.surjective.exists
      (p := fun a => (p.2 : Fin 4 → ℝ) a = 2 / 3))

/-- What is left without the cusp tori is not connected. -/
theorem not_preconnectedSpace_interior :
    ¬PreconnectedSpace ↥(⋃ h, gluing.cuspTorus h)ᶜ := fun hc => by
  have hmem : (fun _ : Fin 4 => (1 / 4 : ℝ)) ∈ truncatedTetrahedron fun _ => True :=
    ⟨⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_four]⟩, fun _ _ => by norm_num⟩
  let x : Bool → GluedSpace side (fun f => figureEightPerm f.2) (fun _ _ => True) :=
    fun b => Quot.mk _ ⟨(b, false), ⟨_, hmem⟩⟩
  have hx : ∀ b, x b ∈ (⋃ h, gluing.cuspTorus h)ᶜ := fun b hb => by
    simp only [Set.mem_iUnion] at hb
    obtain ⟨h, t, p, a, -, -, ha, he⟩ := hb
    have h2 : IsTruncated (x b) := by
      rw [← he]
      exact ⟨a, ha⟩
    obtain ⟨c, hc⟩ := h2
    norm_num at hc
  have hcont : Continuous fun p : ↥(⋃ h, gluing.cuspTorus h)ᶜ => copyAt p.1 := by
    refine Continuous.comp ?_ continuous_subtype_val
    exact continuous_quot_lift _ (continuous_sigma fun t => (continuous_const : Continuous fun _ => t.1))
  have := PreconnectedSpace.constant hc hcont (x := ⟨x false, hx false⟩) (y := ⟨x true, hx true⟩)
  exact Bool.false_ne_true this

end TuraevViro.GluedTetrahedra.TwoCopies

end
