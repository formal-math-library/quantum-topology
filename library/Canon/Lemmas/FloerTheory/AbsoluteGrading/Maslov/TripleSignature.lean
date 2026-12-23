/-
The signature of a triple is minus the Maslov index of the spans of its circles in homology.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Maslov.MatrixSignature
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Maslov.RationalKernel
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.Periodic
import Canon.Lemmas.NegativeDefiniteFilling.Lattice.FreeSides
import Canon.Lemmas.NegativeDefiniteFilling.Lattice.TripleShift
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The signature of a triple as a Maslov index

Let `α`, `β`, `γ` be classes of the circles of a pointed triple in a symplectic space, such that
periodic domains are the integral relations among them.  A periodic domain is determined off the
circles by its jumps, and those across the circles of the last two families are read next to free
points, so the matrix of intersection numbers of spanning domains is that of spanning relations and
its signature is minus the Maslov index of the three spans.

## Main results

* `FloerTheory.AbsoluteGrading.hasFreeSides_of_isPointedTriple`: a pointed triple has free sides.
* `FloerTheory.AbsoluteGrading.isTripleSignature_iff_eq_neg_maslovIndexB`: the signature.
-/

open Set Filter Matrix Module FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily
  LinearMap.BilinForm
open scoped Manifold Topology

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S}

omit [RiemannSurface S] [Nonempty S] in
/-- A circle of a family has a point off the other circles of a pointed triple when the crossings
are finitely many. -/
theorem exists_notMem_otherCircles {g : Fin d → Circle → S} (hg : IsCurveFamily g) {T : Set S}
    (hT : (Manifold3.circleSet g ∩ T).Finite) (i : Fin d) :
    ∃ s, g i s ∉ otherCircles g T i ∧ velocity (g i) s ≠ 0 := by
  have hinf : (range (g i)).Infinite := by
    have : Infinite Circle := @Infinite.of_injective _ _
      (Ioc_infinite (neg_lt_self Real.pi_pos : -Real.pi < Real.pi)).to_subtype
      (fun t : Ioc (-Real.pi) Real.pi => Circle.exp t)
      fun s t h => Subtype.ext (Circle.exp_injOn_Ioc (by linarith) s.2 t.2 h)
    exact Set.infinite_range_of_injective (hg.injective i)
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (hinf.sdiff hT).nonempty
  refine ⟨s, fun h => ?_, hg.velocity_ne_zero i s⟩
  rcases h with h | h
  · exact hs ⟨mem_iUnion.2 ⟨i, mem_range_self s⟩, h⟩
  · obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (hg.disjoint (Ne.symm hj)) (mem_range_self s) hj'

omit [Nonempty S] in
/-- A family of attaching circles is a family of curves. -/
private theorem isCurveFamily_of_isAttachingFamily {g : Fin d → Circle → S} {z : S}
    (h : IsAttachingFamily g z) : IsCurveFamily g :=
  Diag.isCurveFamily_of_isSmoothEmbedding h.1 h.2.1

omit [RiemannSurface S] [Nonempty S] in
/-- Transverse families cross. -/
private theorem crosses_of_isTransversePair {g g' : Fin d → Circle → S}
    (h : IsTransversePair g g') : Crosses g g' :=
  fun i j s t e h0 => h i j s t e (by simp [crossingSign, h0])

/-- **A pointed triple has free sides.** -/
theorem hasFreeSides_of_isPointedTriple (h : IsPointedTriple a b c z) : HasFreeSides a b c := by
  obtain ⟨-, ha, hb, hc, hab, hac, hbc, -⟩ := h
  have ha' := isCurveFamily_of_isAttachingFamily ha
  have hb' := isCurveFamily_of_isAttachingFamily hb
  have hc' := isCurveFamily_of_isAttachingFamily hc
  have hab' := crosses_of_isTransversePair hab
  have hac' := crosses_of_isTransversePair hac
  have hbc' := crosses_of_isTransversePair hbc
  refine hasFreeSides_of_exists_point ha'.continuous hb'.continuous hc'.continuous hb'.injective
    hc'.injective (exists_notMem_otherCircles hb' ?_) (exists_notMem_otherCircles hc' ?_)
  · rw [inter_union_distrib_left, inter_comm (Manifold3.circleSet b) (Manifold3.circleSet a)]
    exact (finite_curves_inter ha' hb' hab').union (finite_curves_inter hb' hc' hbc')
  · rw [inter_union_distrib_left, inter_comm (Manifold3.circleSet c) (Manifold3.circleSet a),
      inter_comm (Manifold3.circleSet c) (Manifold3.circleSet b)]
    exact (finite_curves_inter ha' hc' hac').union (finite_curves_inter hb' hc' hbc')

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
  {α β γ : Fin d → V}

variable (α β γ a b c z) in
/-- The classes `α`, `β`, `γ` of the circles have their relations given by periodic domains:
every boundary of a domain is a relation and every real relation has its last two parts in the
real span of those of boundaries. -/
def HaveBoundaryRelations : Prop :=
  (∀ P ja jb jc, HasPeriodicBoundary a b c z P ja jb jc →
    ∑ i, (ja i : ℝ) • α i + ∑ i, (jb i : ℝ) • β i + ∑ i, (jc i : ℝ) • γ i = 0) ∧
  ∀ u v w : Fin d → ℝ, ∑ i, u i • α i + ∑ i, v i • β i + ∑ i, w i • γ i = 0 →
    (v, w) ∈ Submodule.span ℝ {p : (Fin d → ℝ) × (Fin d → ℝ) | ∃ P ja jb jc,
      HasPeriodicBoundary a b c z P ja jb jc ∧ p = (fun i => (jb i : ℝ), fun i => (jc i : ℝ))}

omit [Nonempty S] in
/-- Domains that span all periodic domains off the circles have the intersection numbers of
spanning relations, so their signature is minus the Maslov index. -/
theorem signature_eq_neg_maslovIndexB_of_spanning [FiniteDimensional ℝ V]
    (hS : HasFreeSides a b c) (hω : ω.IsAlt) (hα : ∀ i j, ω (α i) (α j) = 0)
    (hβ : ∀ i j, ω (β i) (β j) = 0) (hγ : ∀ i j, ω (γ i) (γ j) = 0)
    (hβγ : ∀ i j, ω (β i) (γ j) = (algebraicIntersection (b i) (c j) : ℝ))
    (hrel : HaveBoundaryRelations a b c z α β γ) {N : ℕ} {P : Fin N → S → ℤ}
    {M : Matrix (Fin N) (Fin N) ℤ} (hP : ∀ i, IsTriplyPeriodicDomain a b c z (P i))
    (hspan : ∀ R, IsTriplyPeriodicDomain a b c z R →
      ∃ (m : ℤ) (r : Fin N → ℤ), m ≠ 0 ∧ ∀ p ∈ offTriple a b c, m * R p = ∑ i, r i * P i p)
    (hM : ∀ i j, HasIntersectionPairing a b c z (P i) (P j) (M i j)) :
    (M.map (Int.cast : ℤ → ℝ)).signature =
      -maslovIndexB ω (Submodule.span ℝ (range α)) (Submodule.span ℝ (range β))
        (Submodule.span ℝ (range γ)) := by
  classical
  choose ja jb jc hb using hP
  set φa := Fintype.linearCombination ℝ α with hφa
  set φb := Fintype.linearCombination ℝ β with hφb
  set φc := Fintype.linearCombination ℝ γ with hφc
  have hbil : ∀ (σ τ : Fin d → V) (u u' : Fin d → ℝ),
      ω (Fintype.linearCombination ℝ σ u) (Fintype.linearCombination ℝ τ u') =
        ∑ i, ∑ j, u i * u' j * ω (σ i) (τ j) := fun σ τ u u' => by
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hiso : ∀ (σ : Fin d → V), (∀ i j, ω (σ i) (σ j) = 0) → ∀ u u',
      ω (Fintype.linearCombination ℝ σ u) (Fintype.linearCombination ℝ σ u') = 0 := fun σ h u u' =>
    by simp [hbil, h]
  set J : Fin N → (Fin d → ℝ) × (Fin d → ℝ) :=
    fun k => (fun i => (jb k i : ℝ), fun i => (jc k i : ℝ)) with hJ
  have hmat : M.map (Int.cast : ℤ → ℝ) =
      relationMatrix ω φb φc (fun k => (J k).1) (fun k => (J k).2) := by
    ext k l
    rw [Matrix.map_apply, relationMatrix, Matrix.of_apply,
      (hM k l).eq_sum hS (hb k) (hb l) (fun _ _ => rfl) (fun _ _ => rfl), hbil]
    simp [hJ, hβγ]
  have hzero : ∀ k, φa (fun i => (ja k i : ℝ)) + φb (J k).1 + φc (J k).2 = 0 := fun k => by
    simpa [hφa, hφb, hφc, hJ, Fintype.linearCombination_apply] using hrel.1 _ _ _ _ (hb k)
  have hle : Submodule.span ℝ {p : (Fin d → ℝ) × (Fin d → ℝ) | ∃ P ja jb jc,
      HasPeriodicBoundary a b c z P ja jb jc ∧ p = (fun i => (jb i : ℝ), fun i => (jc i : ℝ))} ≤
      Submodule.span ℝ (range J) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨R, ka, kb, kc, hR, rfl⟩
    obtain ⟨m, r, hm, hr⟩ := hspan R ⟨_, _, _, hR⟩
    have he : EqOn (fun p => ∑ _k : Fin 1, m * R p) (fun p => ∑ i, r i * P i p)
        (offTriple a b c) := fun p hp => by simpa using hr p hp
    have h1 := HasPeriodicBoundary.sum (fun _ : Fin 1 => m) (fun _ => hR)
    have h2 := HasPeriodicBoundary.sum r hb
    have eb : ∀ i, m * kb i = ∑ k, r k * jb k i := fun i => by
      simpa using (h1.2.2.2.1 i).eq_of_eqOn (hS.1 i) (h2.2.2.2.1 i) he
    have ec : ∀ i, m * kc i = ∑ k, r k * jc k i := fun i => by
      simpa using (h1.2.2.2.2 i).eq_of_eqOn (hS.2 i) (h2.2.2.2.2 i) he
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2
      ⟨fun k => (r k : ℝ) / (m : ℝ), ?_⟩
    have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
    have eb' : ∀ i, (m : ℝ) * kb i = ∑ k, (r k : ℝ) * jb k i := fun i => by exact_mod_cast eb i
    have ec' : ∀ i, (m : ℝ) * kc i = ∑ k, (r k : ℝ) * jc k i := fun i => by exact_mod_cast ec i
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp only [hJ, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        div_mul_eq_mul_div, ← Finset.sum_div]
      rw [← eb' i, mul_div_cancel_left₀ _ hm']
    · simp only [hJ, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        div_mul_eq_mul_div, ← Finset.sum_div]
      rw [← ec' i, mul_div_cancel_left₀ _ hm']
  rw [hmat, signature_relationMatrix hω (hiso α hα) (hiso β hβ) (hiso γ hγ) hzero ?_,
    Fintype.range_linearCombination, Fintype.range_linearCombination,
    Fintype.range_linearCombination]
  intro u v w huvw
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hle (hrel.2 u v w (by
    simpa [hφa, hφb, hφc, Fintype.linearCombination_apply] using huvw)))
  have hv : φb v = ∑ k, r k • φb (J k).1 := by
    refine (congrArg φb (congrArg Prod.fst hr).symm).trans ?_
    rw [Prod.fst_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul φb (r k) (J k).1
  have hw : φc w = ∑ k, r k • φc (J k).2 := by
    refine (congrArg φc (congrArg Prod.snd hr).symm).trans ?_
    rw [Prod.snd_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul φc (r k) (J k).2
  refine ⟨r, ?_, hv⟩
  have h0 : ∀ k, r k • φa (fun i => (ja k i : ℝ)) =
      -(r k • φb (J k).1 + r k • φc (J k).2) := fun k => by
    have h' : φa (fun i => (ja k i : ℝ)) = -(φb (J k).1 + φc (J k).2) :=
      eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hzero k)
    rw [h', smul_neg, smul_add]
  rw [Finset.sum_congr rfl fun k _ => h0 k, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← hv,
    ← hw]
  exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact huvw)

/-- **The signature of a pointed triple is minus the Maslov index** of the spans of the classes
of its three families. -/
theorem isTripleSignature_iff_eq_neg_maslovIndexB [FiniteDimensional ℝ V]
    (h : IsPointedTriple a b c z) (hω : ω.IsAlt) (hα : ∀ i j, ω (α i) (α j) = 0)
    (hβ : ∀ i j, ω (β i) (β j) = 0) (hγ : ∀ i j, ω (γ i) (γ j) = 0)
    (hβγ : ∀ i j, ω (β i) (γ j) = (algebraicIntersection (b i) (c j) : ℝ))
    (hrel : HaveBoundaryRelations a b c z α β γ) {σ : ℤ} :
    IsTripleSignature a b c z σ ↔
      σ = -maslovIndexB ω (Submodule.span ℝ (range α)) (Submodule.span ℝ (range β))
        (Submodule.span ℝ (range γ)) := by
  have hS := hasFreeSides_of_isPointedTriple h
  refine ⟨fun ⟨N, P, M, hP, hspan, hM, hσ⟩ => hσ ▸
    signature_eq_neg_maslovIndexB_of_spanning hS hω hα hβ hγ hβγ hrel hP hspan hM, ?_⟩
  rintro rfl
  obtain ⟨N, P, hP, hspan⟩ := h.exists_spanning
  have hspan' : ∀ R, IsTriplyPeriodicDomain a b c z R →
      ∃ (m : ℤ) (r : Fin N → ℤ), m ≠ 0 ∧ ∀ p ∈ offTriple a b c, m * R p = ∑ i, r i * P i p :=
    fun R hR => (hspan R hR).elim fun r hr =>
      ⟨1, r, one_ne_zero, fun p hp => by rw [one_mul, hr p hp]⟩
  choose ja jb jc hb using hP
  have hM : ∀ k l, HasIntersectionPairing a b c z (P k) (P l)
      ((Matrix.of fun k l => ∑ i, ∑ j, jb k i * jc l j * algebraicIntersection (b i) (c j)) k l) :=
    fun k l => ⟨_, _, _, _, _, _, hb k, hb l, rfl⟩
  exact ⟨N, P, _, fun i => ⟨_, _, _, hb i⟩, hspan', hM,
    (signature_eq_neg_maslovIndexB_of_spanning hS hω hα hβ hγ hβγ hrel
      (fun i => ⟨_, _, _, hb i⟩) hspan' hM).symm⟩

end FloerTheory.AbsoluteGrading
