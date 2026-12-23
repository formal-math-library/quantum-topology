/-
Smooth curves that cobound a topological annulus cobound a smooth one.
-/
import Canon.Lemmas.Checks.SurfaceCurves.TrivialCurves
import Canon.Lemmas.Links2.Proofs.Surface.AnnulusNeighbourhood
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.ClosedDomain.HomotopicClass
import Canon.Lemmas.Skein.ParallelCopy
import Canon.Lemmas.Surface.NormalCurve.FilledExists
import Canon.Lemmas.Surface.NormalCurve.Reverse
import Canon.Lemmas.Surface.NormalCurve.ReverseHomotopy
import Canon.Lemmas.Surface.Primitive
import Canon.Lemmas.Surface.SmoothIsotopyHomotopy
import Canon.Lemmas.Surface.SmoothPrimitiveTopology

/-!
# Smooth and topological annuli between smooth curves

On a smooth surface, orientable or not, two smooth simple closed curves that bound no discs
cobound a smoothly embedded annulus exactly when they cobound a topologically embedded one.  On
an oriented surface the second curve is freely homotopic to a parallel copy of the first, so the
pair of curves is isotopic to the pair formed by the first curve and its copy.

## Main results

* `Published2.Links.Surface.exists_loopHomotopic_of_coboundAnnulus`: curves that cobound an
  annulus are freely homotopic, up to the direction.
* `Published2.Links.Surface.coboundSmoothAnnulus_iff`: smooth and topological annuli.
-/

open scoped Manifold ContDiff
open Set Topology TopologicalSpace Surface

noncomputable section

namespace Published2.Links.Surface

/-- Two parametrised simple closed curves that cobound an annulus are freely homotopic, the second
one run forwards or backwards. -/
theorem exists_loopHomotopic_of_coboundAnnulus {X : Type*} [TopologicalSpace X] [T2Space X]
    {γ γ' : ℝ → X}
    (hγ : Continuous γ) (hp : Function.Periodic γ 1)
    (hi : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) (hγ' : Continuous γ')
    (hp' : Function.Periodic γ' 1) (hi' : ∀ t t', γ' t = γ' t' → ∃ k : ℤ, t' = t + k)
    (h : CoboundAnnulus (range γ) (range γ')) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic γ fun t => γ' (ε * t) := by
  obtain ⟨f, hf, h0, h1⟩ := h
  -- the level circles of the annulus
  let α : unitInterval → ℝ → X := fun u t => f (Circle.exp (2 * Real.pi * t), u)
  have hα : Continuous fun q : ℝ × ℝ => α (projIcc 0 1 zero_le_one q.1) q.2 :=
    hf.continuous.comp (by fun_prop)
  have hαp : ∀ u, Function.Periodic (α u) 1 := fun u t => by
    simp only [α, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
  have hαi : ∀ u t t', α u t = α u t' → ∃ k : ℤ, t' = t + k := fun u t t' h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst (hf.injective h))
    refine ⟨-m, ?_⟩
    have := Real.two_pi_pos.ne'
    field_simp at hm
    push_cast
    linarith
  have hαc : ∀ u, Continuous (α u) := fun u => hf.continuous.comp (by fun_prop)
  have hαh : LoopHomotopic (α 0) (α 1) :=
    ⟨_, hα, fun t => by simp, fun t => by simp, fun u t => hαp _ t⟩
  have hr : ∀ u, range (α u) = f '' {p | p.2 = u} := fun u => by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, rfl, rfl⟩
    · rintro ⟨⟨z, _⟩, rfl, rfl⟩
      obtain ⟨a, rfl⟩ := Circle.exp_surjective z
      exact ⟨a / (2 * Real.pi), by simp only [α, mul_div_cancel₀ a Real.two_pi_pos.ne']⟩
  obtain ⟨ε, hε, h2⟩ := LoopHomotopic.of_range_subset_range hγ hp hi (hαc 0) (hαp 0) (hαi 0)
    (by rw [hr, h0])
  obtain ⟨δ, hδ, h3⟩ := LoopHomotopic.of_range_subset_range (hαc 1) (hαp 1) (hαi 1) hγ' hp' hi'
    (by rw [hr, h1])
  refine ⟨δ * ε, ?_, ?_⟩
  · rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> norm_num
  · have h4 := (h2.trans (hαh.comp_mul hε)).trans (h3.comp_mul hε)
    simpa only [mul_assoc] using h4

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Pairwise disjoint smooth simple closed curves are swept out by a curve system, curve by
curve. -/
theorem exists_isCurveSystem_range_eq {n : ℕ} {c : Fin n → Set F}
    (hc : ∀ i, IsSmoothSimpleClosedCurve (c i)) (hd : Pairwise (Function.onFun Disjoint c)) :
    ∃ γ : Fin n → ℝ → F, IsCurveSystem γ ∧ ∀ i, range (γ i) = c i := by
  choose γ hsm hper hinj heq hint hr using hc
  refine ⟨γ, ⟨hsm, hper, fun i t h0 => ?_, fun i j t t' h => ?_, hint⟩, hr⟩
  · have h1 := hinj i t
    rw [h0] at h1
    exact one_ne_zero (α := ℝ) (h1 (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) rfl)
  · by_cases hij : i = j
    · subst hij
      exact ⟨rfl, heq i t t' h⟩
    · exact (disjoint_left.1 (hd hij) (hr i ▸ mem_range_self t)
        (h ▸ hr j ▸ mem_range_self t')).elim

/-- On an oriented surface, smooth simple closed curves which cobound a topological annulus and
bound no discs cobound a smooth annulus: up to an isotopy the second curve is a parallel copy of
the first. -/
theorem coboundSmoothAnnulus_of_orientation (o : _root_.Manifold.Orientation (𝓡∂ 2) F)
    {S S' : Set F} (hS : IsSmoothSimpleClosedCurve S) (hS' : IsSmoothSimpleClosedCurve S')
    (hd : ¬ BoundsSmoothDisk S) (h : CoboundAnnulus S S') : CoboundSmoothAnnulus S S' := by
  obtain ⟨T, hT, -⟩ := Skein.exists_parallel_copy o hS hd
  have hTs := hT.isSmoothSimpleClosedCurve_right
  have hdis : ∀ {A B : Set F}, Disjoint A B → Pairwise (Function.onFun Disjoint ![A, B]) :=
    fun {A B} h i j hij => by
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | exact h
        | exact h.symm
  obtain ⟨γ, hγ, hγr⟩ := exists_isCurveSystem_range_eq (c := ![S, T])
    (Fin.forall_fin_two.2 ⟨hS, hTs⟩) (hdis hT.disjoint)
  obtain ⟨δ, hδ, hδr⟩ := exists_isCurveSystem_range_eq (c := ![S, S'])
    (Fin.forall_fin_two.2 ⟨hS, hS'⟩) (hdis h.disjoint)
  have hsub : ∀ {n m : ℕ} {α : Fin n → ℝ → F} {β : Fin m → ℝ → F}, IsCurveSystem α →
      IsCurveSystem β → ∀ i j, CoboundAnnulus (range (α i)) (range (β j)) →
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic (α i) fun t => β j (ε * t) :=
    fun {n m α β} hα hβ i j => exists_loopHomotopic_of_coboundAnnulus (hα.contMDiff i).continuous
      (hα.periodic i) (fun t t' h => (hα.eq_imp i i t t' h).2) (hβ.contMDiff j).continuous
      (hβ.periodic j) fun t t' h => (hβ.eq_imp j j t t' h).2
  -- the curves of the two systems are freely homotopic, up to the directions
  obtain ⟨a, ha, h0⟩ := LoopHomotopic.of_range_subset_range (hγ.contMDiff 0).continuous
    (hγ.periodic 0) (fun t t' h => (hγ.eq_imp 0 0 t t' h).2) (hδ.contMDiff 0).continuous
    (hδ.periodic 0) (fun t t' h => (hδ.eq_imp 0 0 t t' h).2) (by rw [hγr, hδr]; rfl)
  obtain ⟨b, hb, h1⟩ := hsub hγ hγ 1 0 (by rw [hγr, hγr]; exact hT.coboundAnnulus.symm)
  obtain ⟨c, hc, h2⟩ := hsub hγ hδ 0 1 (by rw [hγr, hδr]; exact h)
  have hcb : c * b = 1 ∨ c * b = -1 := by
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num
  have h3 : LoopHomotopic (γ 1) fun t => δ 1 (c * b * t) := by
    simpa only [mul_assoc] using h1.trans (h2.comp_mul hb)
  obtain ⟨hδ', hδr'⟩ := hδ.comp_equiv_mul (Equiv.refl (Fin 2)) (ε := ![a, c * b])
    (Fin.forall_fin_two.2 ⟨ha, hcb⟩)
  -- neither curve of the first system is null-homotopic
  have hn0 : ∀ x, ¬ LoopHomotopic (γ 0) fun _ => x := fun x h => by
    have := (hγ.boundsSmoothDisk_range_iff o 0).2 ⟨x, h⟩
    rw [hγr] at this
    exact hd this
  have hn1 : ∀ x, ¬ LoopHomotopic (γ 1) fun _ => x := fun x h => hn0 x <| by
    have hbb : b * b = 1 := by rcases hb with rfl | rfl <;> norm_num
    simpa only [← mul_assoc, hbb, one_mul] using (h1.symm.trans h).comp_mul hb
  have hiso := (hγ.smoothIsotopic_of_forall_not_loopHomotopic o hδ'
    (Fin.forall_fin_two.2 ⟨hn0, hn1⟩) (Fin.forall_fin_two.2 ⟨h0, h3⟩)).2
  rw [hδr'] at hiso
  simp only [hγr, hδr] at hiso
  -- a diffeomorphism carries the first curve and its copy to the two curves
  obtain ⟨φ, hφ⟩ := hiso.exists_diffeomorph
  have hann := CoboundSmoothAnnulus.image hT φ
  have key : ∀ {K : Set F}, IsSmoothSimpleClosedCurve K → K ⊆ ⋃ i, ![S, T] i →
      ∃ j, φ '' K = ![S, S'] j := fun hK hKs =>
    (hK.image φ).exists_eq_of_subset_iUnion (Fin.forall_fin_two.2 ⟨hS, hS'⟩) (hdis h.disjoint)
      (hφ ▸ image_mono hKs)
  obtain ⟨i, hi⟩ := key hS (subset_iUnion ![S, T] 0)
  obtain ⟨j, hj⟩ := key hTs (subset_iUnion ![S, T] 1)
  rw [hi, hj] at hann
  fin_cases i <;> fin_cases j
  · exact absurd hann (not_coboundSmoothAnnulus_self _)
  · exact hann
  · exact hann.symm
  · exact absurd hann (not_coboundSmoothAnnulus_self _)

/-- Curves of an open subset of a surface which cobound a smooth annulus there cobound one in the
surface. -/
theorem coboundSmoothAnnulus_image_val {U : Opens F} {K K' : Set U}
    (h : CoboundSmoothAnnulus K K') :
    CoboundSmoothAnnulus (Subtype.val '' K : Set F) (Subtype.val '' K') := by
  obtain ⟨f, hf, hper, himm, hinj, rfl, rfl⟩ := h
  refine ⟨fun q => f q, contMDiff_subtype_val.comp hf, fun s t => congrArg _ (hper s t),
    fun s t ht => ?_, fun s s' t ht t' ht' hh => hinj s s' t ht t' ht' (Subtype.ext hh),
    range_comp Subtype.val fun s => f (s, 0), range_comp Subtype.val fun s => f (s, 1)⟩
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (f q : F)) (s, t) =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : U → F) (f (s, t))).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (s, t)) :=
    mfderiv_comp (s, t) ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      ((hf _).mdifferentiableAt (by simp))
  rw [hcomp, _root_.Manifold.mfderiv_opens_subtype_val]
  exact himm s t ht

/-- A smooth simple closed curve of a surface which lies in an open subset is a smooth simple
closed curve of the subset. -/
theorem isSmoothSimpleClosedCurve_preimage_val {U : Opens F} {S : Set F}
    (hS : IsSmoothSimpleClosedCurve S) (hSU : S ⊆ U) :
    IsSmoothSimpleClosedCurve (Subtype.val ⁻¹' S : Set U) := by
  obtain ⟨γ, hγ, hr⟩ := exists_isCurveSystem_range_eq (c := fun _ : Fin 1 => S) (fun _ => hS)
    fun i j hij => absurd (Subsingleton.elim i j) hij
  have hmem : ∀ i t, γ i t ∈ U := fun i t => hSU (hr i ▸ mem_range_self t)
  have h := (IsCurveSystem.of_coe_opens (γ := fun i t => (⟨γ i t, hmem i t⟩ : U)) hγ)
    |>.isSmoothSimpleClosedCurve 0
  rwa [show range (fun t => (⟨γ 0 t, hmem 0 t⟩ : U)) = Subtype.val ⁻¹' S by
    rw [← hr 0]
    ext x
    exact ⟨fun ⟨t, ht⟩ => ⟨t, congrArg Subtype.val ht⟩, fun ⟨t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩] at h

/-- **Smooth and topological annuli.**  On a smooth surface, orientable or not, compact or not,
with or without boundary, two smooth simple closed curves, the first of which bounds no disc,
cobound a smoothly embedded annulus exactly when they cobound a topologically embedded one. -/
theorem coboundSmoothAnnulus_iff {S S' : Set F} (hS : IsSmoothSimpleClosedCurve S)
    (hS' : IsSmoothSimpleClosedCurve S') (hd : ¬ BoundsSmoothDisk S) :
    CoboundSmoothAnnulus S S' ↔ CoboundAnnulus S S' := by
  refine ⟨CoboundSmoothAnnulus.coboundAnnulus, fun ⟨f, hf, h0, h1⟩ => ?_⟩
  -- an orientable neighbourhood of the annulus
  obtain ⟨U, hfU, ⟨o⟩⟩ := exists_isOrientableB_opens_annulus hf
  have hSU : S ⊆ U := h0 ▸ (image_subset_range _ _).trans hfU
  have hSU' : S' ⊆ U := h1 ▸ (image_subset_range _ _).trans hfU
  have himg : ∀ {T : Set F}, T ⊆ U → Subtype.val '' (Subtype.val ⁻¹' T : Set U) = T :=
    fun hT => image_preimage_eq_of_subset fun x hx => ⟨⟨x, hT hx⟩, rfl⟩
  have hpre : ∀ {A : Set (Circle × unitInterval)} {T : Set F}, f '' A = T →
      (fun p => (⟨f p, hfU (mem_range_self p)⟩ : U)) '' A = Subtype.val ⁻¹' T := by
    rintro A _ rfl
    ext x
    exact ⟨fun ⟨p, hp, hx⟩ => ⟨p, hp, congrArg Subtype.val hx⟩,
      fun ⟨p, hp, hx⟩ => ⟨p, hp, Subtype.ext hx⟩⟩
  have key := coboundSmoothAnnulus_image_val (coboundSmoothAnnulus_of_orientation o
    (isSmoothSimpleClosedCurve_preimage_val hS hSU)
    (isSmoothSimpleClosedCurve_preimage_val hS' hSU')
    (fun h => hd (himg hSU ▸ Export.boundsSmoothDisk_of_image_val_opens h))
    ⟨_, hf.codRestrict U fun p => hfU (mem_range_self p), hpre h0, hpre h1⟩)
  rwa [himg hSU, himg hSU'] at key

end Published2.Links.Surface
