import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.ExactFamily
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.MovedPath

/-!
# Gradings along families of exact diffeomorphisms

A graded Lagrangian submanifold is moved by a family of exact diffeomorphisms into the members of a
tame family of submanifolds.  Its grading continues along the family, if the parameters form a
star-shaped set.

## Main results

* `FurtherTheory.SymplecticKhovanov.IsExactFamily.exists_grading`
-/

open Set Function EmbeddedKahler SeidelSmith SeidelSmith.Transport
open scoped ContDiff unitInterval

namespace FurtherTheory.SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {B W P : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [FiniteDimensional ℂ W] [NormedAddCommGroup P] [NormedSpace ℝ P] {G : B × E → W} {O : Set B}
  {d : ℕ} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {S : Set P} {Y L : Set E} {b : P → B} {g g' : P → E → E}

/-- The squared phases of the moved submanifold are continuous. -/
theorem IsExactFamily.exists_phase (h : IsExactFamily S (fun _ => Y) (fun p => level G (b p)) g g')
    (hG : IsTameFamily G O) (hη : IsVolumeFamily G O η) (hb : ∀ p ∈ S, b p ∈ O)
    (hL : IsExactPath d (fun _ => Y) L fun _ => id) :
    ∃ F : C(S × L, Circle), ∀ q, HasSquaredPhase (η (g q.1 q.2))
      (tangent (g q.1 '' L) (g q.1 q.2)) (F q) := by
  obtain ⟨k, hk, hke⟩ := h.exact
  obtain ⟨k₀, hk₀, hke₀⟩ := hL.exact
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hLY : L ⊆ Y := hL.mapsTo 0 h01
  have ht : ∀ {y v}, v ∈ tangent L y → v ∈ tangent Y y := fun hv =>
    Submodule.span_mono (tangentConeAt_mono hLY) hv
  have hkp : ∀ p, ContDiff ℝ ∞ fun y => k₀ 0 y + k p y := fun p =>
    (hk₀.comp (contDiff_prodMk_right 0)).add (hk.comp (contDiff_prodMk_right p))
  refine exists_continuousMap_phase_image (X := S) hL.isCompact hL.isSubmanifold (f := fun p => g p)
    (fun p => h.contDiff_map p) (fun p => (h.leftInverse p).injective.injOn)
    (fun p y _ v _ hv => by rw [← h.fderiv_fderiv p y v, hv, map_zero])
    (h.contDiff.continuous.comp (f := fun q : S × L => ((q.1 : P), (q.2 : E))) (by fun_prop))
    ?_ hη.continuousOn fun p y hy w hw hwt => ?_
  · exact h.continuous_fderiv.comp (f := fun q : S × L => ((q.1 : P), (q.2 : E))) (by fun_prop)
  · choose v hv hvw using hwt
    have h1 := h.mapsTo p p.2 (hLY hy)
    have h2 : ∀ i, slope G (b p, g p y) (w i) = 0 := fun i => by
      rw [← hvw]
      exact (hG.mem_tangent_iff (hb p p.2) h1 _).1 (h.fderiv_mem p.2 (ht (hv i)))
    refine ⟨⟨_, hb p p.2, h1, h2⟩, hη.ne_zero _ (hb p p.2) _ h1 _ hw h2 fun i j => ?_⟩
    rw [← hvw, ← hvw]
    refine symplecticForm_eq_zero_of_exact hL.isSubmanifold (h.contDiff_map p) (hkp p)
      (fun y hy v hv => ?_) hy (hv i) (hv j)
    have h3 := hke₀ 0 h01 y hy v hv
    rw [fderiv_id] at h3
    have h4 : DifferentiableAt ℝ (k p) y :=
      (hk.comp (contDiff_prodMk_right (p : P))).differentiable (by simp) y
    rw [hke p p.2 y (hLY hy) v (ht hv), fderiv_fun_add (differentiable_of_uncurry hk₀ 0 y) h4]
    exact congrArg (· + _) h3

omit [FiniteDimensional ℂ E] in
/-- A grading continues along a family of maps over a star-shaped set if the squared phases of the
images are continuous. -/
theorem exists_grading_of_phase {M : P → E → E} {F : C(S × L, Circle)}
    (hF : ∀ q, HasSquaredPhase (η (M q.1 q.2)) (tangent (M q.1 '' L) (M q.1 q.2)) (F q))
    (hS : StarConvex ℝ 0 S) (h0 : 0 ∈ S) {a : E → ℝ} (ha : ContinuousOn a L)
    (hap : ∀ y ∈ L, HasSquaredPhase (η (M 0 y)) (tangent (M 0 '' L) (M 0 y))
      (Circle.exp (2 * Real.pi * a y))) :
    ∃ Θ : E → P → ℝ, ContinuousOn (uncurry Θ) (L ×ˢ S) ∧ (∀ y ∈ L, Θ y 0 = a y) ∧
      ∀ y ∈ L, ∀ p ∈ S, HasSquaredPhase (η (M p y)) (tangent (M p '' L) (M p y))
        (Circle.exp (2 * Real.pi * Θ y p)) := by
  classical
  let m : C(I × (S × L), S × L) := ⟨fun q => (⟨(q.1 : ℝ) • (q.2.1 : P),
    hS.smul_mem q.2.1.2 q.1.2.1 q.1.2.2⟩, q.2.2), by fun_prop⟩
  have hm : ∀ (t : I) (q : S × L), (t : ℝ) • (q.1 : P) = 0 → m (t, q) = (⟨0, h0⟩, q.2) :=
    fun t q h => Prod.ext (Subtype.ext h) rfl
  obtain ⟨Θ, ⟨h1, h2⟩, -⟩ := exists_lift_homotopy (X := S × L) (F.comp m)
    ⟨fun q => a q.2, ha.comp_continuous (by fun_prop) fun q => q.2.2⟩ fun q =>
      phase_unique (hap q.2 q.2.2) (by
        rw [ContinuousMap.comp_apply, hm 0 q (zero_smul ℝ _)]
        exact hF (⟨0, h0⟩, q.2))
  obtain ⟨Θ', hΘ'⟩ : ∃ Θ' : E → P → ℝ, ∀ (y) (hy : y ∈ L) (p) (hp : p ∈ S),
      Θ' y p = Θ (1, ⟨p, hp⟩, ⟨y, hy⟩) :=
    ⟨fun y p => if hyp : y ∈ L ∧ p ∈ S then Θ (1, ⟨p, hyp.2⟩, ⟨y, hyp.1⟩) else 0,
      fun y hy p hp => dif_pos ⟨hy, hp⟩⟩
  refine ⟨Θ', ?_, fun y hy => ?_, fun y hy p hp => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h3 : Continuous fun q : ↥(L ×ˢ S) => Θ (1, ⟨q.1.2, q.2.2⟩, ⟨q.1.1, q.2.1⟩) := by fun_prop
    exact h3.congr fun q => (hΘ' _ q.2.1 _ q.2.2).symm
  · have h3 := Circle.isCoveringMap_exp.const_of_comp (A := I)
      (g := fun t => 2 * Real.pi * Θ (t, ⟨0, h0⟩, ⟨y, hy⟩)) (by fun_prop) (fun t t' => by
        rw [h1, h1, ContinuousMap.comp_apply, ContinuousMap.comp_apply, hm t _ (smul_zero _),
          hm t' _ (smul_zero _)]) 1 0
    rw [hΘ' y hy 0 h0]
    exact (mul_left_cancel₀ Real.two_pi_pos.ne' h3).trans (h2 _)
  · have h3 : m (1, ⟨p, hp⟩, ⟨y, hy⟩) = (⟨p, hp⟩, ⟨y, hy⟩) :=
      Prod.ext (Subtype.ext (one_smul ℝ p)) rfl
    rw [hΘ' y hy p hp, h1, ContinuousMap.comp_apply, h3]
    exact hF (⟨p, hp⟩, ⟨y, hy⟩)

/-- **The grading of a submanifold continues** along a family of exact diffeomorphisms over a
star-shaped set. -/
theorem IsExactFamily.exists_grading
    (h : IsExactFamily S (fun _ => Y) (fun p => level G (b p)) g g') (hG : IsTameFamily G O)
    (hη : IsVolumeFamily G O η) (hb : ∀ p ∈ S, b p ∈ O)
    (hL : IsExactPath d (fun _ => Y) L fun _ => id) (hS : StarConvex ℝ 0 S) (h0 : 0 ∈ S)
    {a : E → ℝ} (ha : ContinuousOn a L) (hap : ∀ y ∈ L, HasSquaredPhase (η (g 0 y))
      (tangent (g 0 '' L) (g 0 y)) (Circle.exp (2 * Real.pi * a y))) :
    ∃ Θ : E → P → ℝ, ContinuousOn (uncurry Θ) (L ×ˢ S) ∧ (∀ y ∈ L, Θ y 0 = a y) ∧
      ∀ y ∈ L, ∀ p ∈ S, HasSquaredPhase (η (g p y)) (tangent (g p '' L) (g p y))
        (Circle.exp (2 * Real.pi * Θ y p)) := by
  obtain ⟨F, hF⟩ := h.exists_phase hG hη hb hL
  exact exists_grading_of_phase hF hS h0 ha hap

end FurtherTheory.SymplecticKhovanov
