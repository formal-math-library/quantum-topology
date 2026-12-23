/-
Dual systems of attaching circles.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Parity
import Canon.Bridge.Proofs.Surface.CutSystem.Transport
import Canon.Bridge.Proofs.Surface.CutSystem.Transport.Basic
import Canon.Lemmas.FloerTheory.GradingAgreement.DualSpan
import Canon.Lemmas.FloerTheory.GradingAgreement.Position
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.DiagramSystems
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.NodeCurves
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Dual systems of attaching circles

On a closed surface of genus `g` every system of `g` attaching circles has a dual one off the
basepoint: on a smooth model of the surface the curves have duals one after the other, each off
the curves before it and their duals.

## Main definitions

* `FloerTheory.GradingAgreement.IsDualCurves x y`: each curve crosses its partner once and misses
  the others.

## Main results

* `FloerTheory.GradingAgreement.exists_duals`: dual curves.
* `FloerTheory.GradingAgreement.exists_dual_system`: a dual system.
-/

noncomputable section

open Set Function Canon HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Surgery
open scoped Manifold ContDiff ComplexConjugate Real

namespace FloerTheory.GradingAgreement

section Curves

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {n : ℕ}

/-- Each curve crosses its partner once and misses the others. -/
structure IsDualCurves (x y : Fin n → SimpleClosedCurve (𝓡 2) F) : Prop where
  /-- Curves with different numbers are disjoint. -/
  disjoint : ∀ i j, i ≠ j → Disjoint (x i).range (y j).range
  /-- Partners cross once. -/
  meetsOnce : ∀ i, (x i).MeetsOnce (y i)

/-- Curves in an open set which they do not cut have disjoint duals there, which with them do
not cut it. -/
theorem exists_duals (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F) (s : Finset (Fin n)) :
    ∀ {U : Set F}, IsOpen U → (∀ i ∈ s, (x.curve i).range ⊆ U) →
      IsPreconnected (U \ ⋃ i ∈ s, (x.curve i).range) →
      ∃ d : Fin n → SimpleClosedCurve (𝓡 2) F, (∀ i ∈ s, (d i).range ⊆ U) ∧
        (∀ i ∈ s, (x.curve i).MeetsOnce (d i)) ∧
        (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (x.curve i).range (d j).range ∧
          Disjoint (d i).range (d j).range) ∧
        IsPreconnected ((U \ ⋃ i ∈ s, (x.curve i).range) \ ⋃ i ∈ s, (d i).range) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun {U} _ _ h => ⟨x.curve, by simp, by simp, by simp, by simpa using h⟩
  | @insert a s has ih =>
    intro U hU hsub hpre
    simp only [Finset.forall_mem_insert] at hsub
    set W := U \ ⋃ i ∈ s, (x.curve i).range
    have hW : IsOpen W :=
      hU.sdiff (s.finite_toSet.isClosed_biUnion fun i _ => (x.curve i).isCompact_range.isClosed)
    have haW : (x.curve a).range ⊆ W := subset_sdiff.2 ⟨hsub.1, disjoint_iUnion₂_right.2
      fun i hi => x.isCutSystem.1 fun e => has (e ▸ hi)⟩
    have hWa : IsPreconnected (W \ (x.curve a).range) := by
      rw [Finset.set_biUnion_insert, union_comm, ← Set.sdiff_sdiff] at hpre
      exact hpre
    obtain ⟨d₀, hd₀, ht, h1⟩ := exists_dual o hW haW hWa
    obtain ⟨hd₀U, hd₀x⟩ := subset_sdiff.1 hd₀
    rw [disjoint_iUnion₂_right] at hd₀x
    have hrest : ((U \ (x.curve a).range) \ d₀.range) \ ⋃ i ∈ s, (x.curve i).range =
        (W \ (x.curve a).range) \ d₀.range := by
      ext p
      simp only [W, Set.mem_sdiff]
      tauto
    obtain ⟨d, hdU, hdx, hdd, hdpre⟩ := ih (U := (U \ (x.curve a).range) \ d₀.range)
      ((hU.sdiff (x.curve a).isCompact_range.isClosed).sdiff d₀.isCompact_range.isClosed)
      (fun i hi => subset_sdiff.2 ⟨subset_sdiff.2 ⟨hsub.2 i hi,
        x.isCutSystem.1 fun e => has (e ▸ hi)⟩, (hd₀x i hi).symm⟩)
      (hrest ▸ isPreconnected_diff_diff_of_meetsOnce o hW haW hd₀ ht h1 hWa)
    have hne : ∀ i ∈ s, i ≠ a := fun i hi e => has (e ▸ hi)
    refine ⟨Function.update d a d₀, ?_, ?_, ?_, ?_⟩
    · simp only [Finset.forall_mem_insert, Function.update_self]
      exact ⟨hd₀U, fun i hi => by
        rw [Function.update_of_ne (hne i hi)]
        exact (hdU i hi).trans (sdiff_subset.trans sdiff_subset)⟩
    · simp only [Finset.forall_mem_insert, Function.update_self]
      exact ⟨⟨ht, h1⟩, fun i hi => by rw [Function.update_of_ne (hne i hi)]; exact hdx i hi⟩
    · intro i hi j hj hij
      rcases Finset.mem_insert.1 hi with rfl | hi' <;>
        rcases Finset.mem_insert.1 hj with rfl | hj'
      · exact absurd rfl hij
      · rw [Function.update_self, Function.update_of_ne hij.symm]
        obtain ⟨h₁, h₂⟩ := subset_sdiff.1 (hdU j hj')
        exact ⟨(subset_sdiff.1 h₁).2.symm, h₂.symm⟩
      · rw [Function.update_self, Function.update_of_ne hij]
        obtain ⟨-, h₂⟩ := subset_sdiff.1 (hdU i hi')
        exact ⟨(hd₀x i hi').symm, h₂⟩
      · rw [Function.update_of_ne (hne i hi'), Function.update_of_ne (hne j hj')]
        exact hdd i hi' j hj' hij
    · rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert, Function.update_self,
        show (⋃ i ∈ s, (Function.update d a d₀ i).range) = ⋃ i ∈ s, (d i).range from
          iUnion₂_congr fun i hi => by rw [Function.update_of_ne (hne i hi)]]
      convert hdpre using 1
      ext p
      simp only [Set.mem_sdiff, mem_union]
      tauto

end Curves

section Model

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {C : FloerAnalysis.MinusParity.Target} {g : ℕ}
  (e : F ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ C.Surface)

/-- Circles over transverse curves cross transversally. -/
theorem crossingSign_ne_zero_of_isTransverse [T2Space F] {a b : Circle → C.Surface}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b) {x y : SimpleClosedCurve (𝓡 2) F}
    (hx : range a = e '' x.range) (hy : range b = e '' y.range) (h : x.IsTransverse y)
    {s t : Circle} (hst : a s = b t) : crossingSign a b s t ≠ 0 := by
  have hr : ∀ {c : Circle → C.Surface} (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
      {z : SimpleClosedCurve (𝓡 2) F}, range c = e '' z.range →
      (FloerAnalysis.MinusParity.circleCurve e hc).range = z.range := fun hc _ hz =>
    e.injective.image_injective
      ((FloerAnalysis.MinusParity.image_range_circleCurve e hc).trans hz)
  set α := FloerAnalysis.MinusParity.circleCurve e ha
  set β := FloerAnalysis.MinusParity.circleCurve e hb
  have hαβ : α.IsTransverse β := h.of_range_eq (hr ha hx) (hr hb hy)
  have hexp : ∀ u : Circle, ∃ r : ℝ, Circle.exp (2 * π * r) = u := fun u => by
    obtain ⟨r, rfl⟩ := Circle.exp_surjective u
    exact ⟨r / (2 * π), congrArg Circle.exp (mul_div_cancel₀ _ (by positivity))⟩
  obtain ⟨p, rfl⟩ := hexp s
  obtain ⟨q, rfl⟩ := hexp t
  have hpq : α p = β q := congrArg e.symm hst
  have hu := FloerAnalysis.MinusParity.differential_velocity_circleCurve e ha p
  have hv := FloerAnalysis.MinusParity.differential_velocity_circleCurve e hb q
  rw [← hpq] at hv
  set A := differential (𝓡 2) 𝓘(ℝ, ℂ) e (α p)
  have hsurj : Surjective A :=
    ((e.isLocalDiffeomorph (α p)).bijective_mfderiv (n := ∞) (by simp)).2
  set P := velocity a (Circle.exp (2 * π * p))
  set Q := velocity b (Circle.exp (2 * π * q))
  have hspan : ∀ w : ℂ, ∃ c d : ℝ, (c : ℂ) * P + (d : ℂ) * Q = w := fun w => by
    obtain ⟨u, rfl⟩ := hsurj w
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 ((hαβ p q hpq).symm ▸ trivial :
      u ∈ Submodule.span ℝ {α.velocity p, β.velocity q})
    refine ⟨c * (2 * π), d * (2 * π), ?_⟩
    rw [map_add, map_smul, map_smul, hu, hv, smul_smul, smul_smul]
    simp [Complex.real_smul, P, Q]
  obtain ⟨c, d, h1⟩ := hspan 1
  obtain ⟨c', d', hI⟩ := hspan Complex.I
  have him : (c * d' - d * c') * (conj P * Q).im = (conj (1 : ℂ) * Complex.I).im := by
    rw [← h1, ← hI]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.add_re, Complex.add_im,
      Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hne : (conj P * Q).im ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at him
    simp at him
  show ((SignType.sign (conj P * Q).im : SignType) : ℤ) ≠ 0
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [sign_neg hlt]
    simp
  · rw [sign_pos hgt]
    simp

/-- Circles over dual curves are dual. -/
theorem isDualPair_of_isDualCurves [T2Space F] {a b : Fin g → Circle → C.Surface}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    {x y : Fin g → SimpleClosedCurve (𝓡 2) F} (hx : ∀ i, range (a i) = e '' (x i).range)
    (hy : ∀ i, range (b i) = e '' (y i).range) (h : IsDualCurves x y) : IsDualPair a b where
  disjoint i j hij := by
    rw [hx, hy]
    exact (disjoint_image_iff (f := ⇑e) e.injective).2 (h.disjoint i j hij)
  meet_once i := by
    obtain ⟨p, hp⟩ := ncard_eq_one.1 (h.meetsOnce i).2
    exact ⟨e p, by rw [hx, hy, ← image_inter (f := ⇑e) e.injective, hp, image_singleton]⟩
  transverse i j s t hst := by
    rcases eq_or_ne i j with rfl | hij
    · exact crossingSign_ne_zero_of_isTransverse e (ha i) (hb i) (hx i) (hy i)
        (h.meetsOnce i).1 hst
    · refine absurd (hy j ▸ mem_range_self t) (disjoint_left.1
        ((disjoint_image_iff (f := ⇑e) e.injective).2 (h.disjoint i j hij)) ?_)
      exact hst ▸ hx i ▸ mem_range_self s

/-- Attaching circles lie over a vertex of the model. -/
theorem exists_vertex [T2Space F] [CompactSpace F] [ConnectedSpace F]
    (o : ManifoldOrientation (𝓡 2) F) (hC : Surface.IsOfType C.Surface g 0 0)
    {a : Fin g → Circle → C.Surface} {z : C.Surface} (ha : IsAttachingFamily a z) :
    ∃ x : CutVertex g F, ∀ i, range (a i) = e '' (x.curve i).range := by
  set c : Fin g → SimpleClosedCurve (𝓡 2) F := fun i =>
    FloerAnalysis.MinusParity.circleCurve e (ha.1 i)
  have hr : ∀ i, e '' (c i).range = range (a i) := fun i =>
    FloerAnalysis.MinusParity.image_range_circleCurve e (ha.1 i)
  have hcompl : (⋃ i, (c i).range)ᶜ = e.symm '' (Manifold3.circleSet a)ᶜ := by
    rw [image_compl_eq (f := ⇑e.symm) e.symm.bijective, Manifold3.circleSet, image_iUnion]
    congr 1
    refine iUnion_congr fun i => ?_
    rw [← hr, image_image]
    simp
  have hcut : IsCutSystem c := by
    refine ⟨fun i j hij => ?_, ?_⟩
    · show Disjoint (c i).range (c j).range
      rw [← disjoint_image_iff (f := ⇑e) e.injective, hr, hr]
      exact ha.2.1 hij
    · rw [hcompl]
      exact ⟨⟨_, mem_image_of_mem e.symm ha.2.2.2⟩,
        ha.2.2.1.image _ e.symm.continuous.continuousOn⟩
  obtain ⟨h⟩ := (hC.of_homeomorph e.symm.toHomeomorph).nonempty_homeomorph_standardCollar
  exact ⟨⟨c, hcut, IsCutSystem.not_isPreconnected_compl_sdiff
    (S := { carrier := F, orientation := o }) (x := c) hcut
    ((StandardSurface.hasEulerChar_surface g).of_homeomorph h)⟩, fun i => (hr i).symm⟩

/-- A cut system of the model lies under attaching circles. -/
theorem exists_family [T2Space F] {x : Fin g → SimpleClosedCurve (𝓡 2) F} (hx : IsCutSystem x) :
    ∃ (a : Fin g → Circle → C.Surface) (w : C.Surface), IsAttachingFamily a w ∧
      ∀ i, range (a i) = e '' (x i).range := by
  choose c hc hcr using fun i => FloerAnalysis.MOV.exists_circle (x i)
  set a : Fin g → Circle → C.Surface := fun i => e ∘ c i
  have hr : ∀ i, range (a i) = e '' (x i).range := fun i => by
    rw [range_comp, hcr]
  have hcompl : (Manifold3.circleSet a)ᶜ = e '' (⋃ i, (x i).range)ᶜ := by
    rw [image_compl_eq (f := ⇑e) e.bijective, Manifold3.circleSet, image_iUnion]
    exact congrArg compl (iUnion_congr hr)
  obtain ⟨p, hp⟩ := hx.2.nonempty
  refine ⟨a, e p, ⟨fun i => ?_, fun i j hij => ?_, ?_, ?_⟩, hr⟩
  · refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp)
      (e.contMDiff.comp (hc i).contMDiff) (e.injective.comp (hc i).isEmbedding.injective) fun u => ?_
    rw [mfderiv_comp u (e.mdifferentiable (by simp) _)
      ((hc i).contMDiff.mdifferentiableAt (by simp))]
    exact ((e.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1.comp
      ((hc i).isImmersion.injective_mfderiv (by simp) u)
  · show Disjoint (range (a i)) (range (a j))
    rw [hr, hr]
    exact (disjoint_image_iff (f := ⇑e) e.injective).2 (hx.1 hij)
  · rw [hcompl]
    exact hx.2.isPreconnected.image _ e.continuous.continuousOn
  · rw [← mem_compl_iff, hcompl]
    exact mem_image_of_mem e hp

end Model

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {g : ℕ}

/-- **A dual system.**  A system of `g` attaching circles on a surface of genus `g` has a dual
system off the basepoint. -/
theorem exists_dual_system (hS : Surface.IsOfType S g 0 0) {a : Fin g → Circle → S} {z : S}
    (ha : IsAttachingFamily a z) :
    ∃ d : Fin g → Circle → S, IsAttachingFamily d z ∧ IsDualPair a d := by
  have : Nonempty S := ⟨z⟩
  let C : FloerAnalysis.MinusParity.Target := { Surface := S }
  obtain ⟨F, _, _, _, o, e, -⟩ := FloerAnalysis.MinusParity.exists_positive_model C
  have : T2Space F := e.toHomeomorph.symm.t2Space
  have : CompactSpace F := e.toHomeomorph.symm.compactSpace
  have : ConnectedSpace F := (hS.of_homeomorph e.toHomeomorph.symm).connectedSpace
  obtain ⟨x, hx⟩ := exists_vertex e o hS (C := C) ha
  obtain ⟨y, -, hy, hyy, hpre⟩ := exists_duals o x Finset.univ (U := univ) isOpen_univ
    (fun i _ => subset_univ _)
    (by simpa [← compl_eq_univ_sdiff] using x.isCutSystem.2.isPreconnected)
  simp only [Finset.mem_univ, true_imp_iff, iUnion_true] at hy hyy hpre
  have hcut : IsCutSystem y := by
    refine ⟨fun i j hij => (hyy i j hij).2, nonempty_compl.2 fun h => ?_, ?_⟩
    · have h0 := interior_eq_empty_of_subset_curves (I := 𝓡 2) (K := ⋃ i, (y i).range)
        (γ := fun i => (y i).toFun) (s := fun _ => univ) (by simp)
        (fun i t _ => ((y i).contMDiff_toFun t).of_le (by simp)) (by simp [SimpleClosedCurve.range])
      rw [h, interior_univ] at h0
      exact (univ_nonempty (α := F)).ne_empty h0
    · have hu : (⋃ k, (Sum.elim x.curve y k).range) =
          (⋃ i, (x.curve i).range) ∪ ⋃ i, (y i).range := iUnion_sum
      rw [compl_eq_univ_sdiff]
      refine isPreconnected_diff_of_subset_curves isOpen_univ (Sum.elim x.curve y) ?_
        (hu ▸ subset_union_right)
      rwa [hu, ← Set.sdiff_sdiff]
  have hxy : IsDualCurves x.curve y := ⟨fun i j hij => (hyy i j hij).1, hy⟩
  obtain ⟨c, w, hc, hcr⟩ := exists_family (C := C) e hcut
  have hdual : IsDualPair c a :=
    (isDualPair_of_isDualCurves e ha.1 hc.1 hx hcr hxy).symm
  obtain ⟨d, hd, -, -, hda, -⟩ := exists_generalPosition (K := Empty) (L := Unit) hc z
    (F := fun k => k.elim) (fun k => k.elim) (P := ∅) finite_empty (x := fun _ => a)
    (fun _ => ha.1) (fun _ => hdual)
  exact ⟨d, hd, (hda ()).symm⟩

end FloerTheory.GradingAgreement

end
