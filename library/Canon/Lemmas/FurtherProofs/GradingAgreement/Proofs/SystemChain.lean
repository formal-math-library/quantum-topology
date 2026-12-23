/-
Dual systems of attaching circles and chains of them.
-/
import Canon.Bridge.Proofs.Surface.StandardModel
import Canon.Lemmas.FloerTheory.GradingAgreement.DualSpan
import Canon.Lemmas.FloerTheory.GradingAgreement.Position
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.DiagramSystems
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.NodeCurves
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherProofs.GradingAgreement.Proofs.VertexChain

/-!
# Dual systems of attaching circles

On a closed surface of genus `g` every system of `g` attaching circles has a dual one off the
basepoint, and any two systems are the ends of a chain of systems in which neighbours are dual
after a renumbering.  Both are read from the graph of smooth cut systems of a smooth model of the
surface.

## Main results

* `FurtherProofs.GradingAgreement.exists_dual_system`: a dual system.
* `FurtherProofs.GradingAgreement.exists_dualChain`: chains of dual systems.
-/

noncomputable section

open Set Function Canon HeegaardFloer HeegaardFloer.CurveFamily FloerTheory.GradingAgreement
  FloerAnalysis FloerAnalysis.Surgery
open scoped Manifold ContDiff ComplexConjugate Real

namespace FurtherProofs.GradingAgreement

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
  obtain ⟨D, P, -, -, -, hP, ⟨d⟩⟩ := hC.of_homeomorph e.symm.toHomeomorph
  obtain rfl := Finset.card_eq_zero.1 hP
  obtain ⟨h⟩ := Surface.nonempty_homeomorph_closedModel_standard g
  have hF : F ≃ₜ Surface.standard g :=
    d.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))
  exact ⟨⟨c, hcut, IsCutSystem.not_isPreconnected_compl_sdiff
    (S := { carrier := F, orientation := o }) (x := c) hcut
    ((StandardSurface.hasEulerChar_surface g).of_homeomorph (h.trans hF.symm))⟩,
    fun i => (hr i).symm⟩

/-- A vertex of the model lies under attaching circles. -/
theorem exists_family [T2Space F] (x : CutVertex g F) :
    ∃ (a : Fin g → Circle → C.Surface) (w : C.Surface), IsAttachingFamily a w ∧
      ∀ i, range (a i) = e '' (x.curve i).range := by
  choose c hc hcr using fun i => FloerAnalysis.MOV.exists_circle (x.curve i)
  set a : Fin g → Circle → C.Surface := fun i => e ∘ c i
  have hr : ∀ i, range (a i) = e '' (x.curve i).range := fun i => by
    rw [range_comp, hcr]
  have hcompl : (Manifold3.circleSet a)ᶜ = e '' (⋃ i, (x.curve i).range)ᶜ := by
    rw [image_compl_eq (f := ⇑e) e.bijective, Manifold3.circleSet, image_iUnion]
    exact congrArg compl (iUnion_congr hr)
  obtain ⟨p, hp⟩ := x.isCutSystem.2.nonempty
  refine ⟨a, e p, ⟨fun i => ?_, fun i j hij => ?_, ?_, ?_⟩, hr⟩
  · refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp)
      (e.contMDiff.comp (hc i).contMDiff) (e.injective.comp (hc i).isEmbedding.injective) fun u => ?_
    rw [mfderiv_comp u (e.mdifferentiable (by simp) _)
      ((hc i).contMDiff.mdifferentiableAt (by simp))]
    exact ((e.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1.comp
      ((hc i).isImmersion.injective_mfderiv (by simp) u)
  · show Disjoint (range (a i)) (range (a j))
    rw [hr, hr]
    exact (disjoint_image_iff (f := ⇑e) e.injective).2 (x.isCutSystem.1 hij)
  · rw [hcompl]
    exact x.isCutSystem.2.isPreconnected.image _ e.continuous.continuousOn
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
  obtain ⟨y, hy⟩ := exists_dual_vertex o x
  obtain ⟨c, w, hc, hcr⟩ := exists_family e y
  have hdual : IsDualPair c a :=
    (isDualPair_of_isDualCurves e ha.1 hc.1 hx hcr hy).symm
  obtain ⟨d, hd, -, -, hda, -⟩ := exists_generalPosition (K := Empty) (L := Unit) hc z
    (F := fun k => k.elim) (fun k => k.elim) (P := ∅) finite_empty (x := fun _ => a)
    (fun _ => ha.1) (fun _ => hdual)
  exact ⟨d, hd, (hda ()).symm⟩

/-- **Chains of dual systems.**  Any two systems of `g` attaching circles on a surface of genus `g`
are the ends of a chain of systems in which each is dual to the next after a renumbering. -/
theorem exists_dualChain (hS : Surface.IsOfType S g 0 0) {b b' : Fin g → Circle → S} {z : S}
    (hb : IsAttachingFamily b z) (hb' : IsAttachingFamily b' z) :
    Relation.ReflTransGen (fun x y => ∃ σ : Equiv.Perm (Fin g),
      IsDualPair x (fun i => y (σ i)) ∧ ∃ w, IsAttachingFamily y w) b b' := by
  have : Nonempty S := ⟨z⟩
  let C : FloerAnalysis.MinusParity.Target := { Surface := S }
  obtain ⟨F, _, _, _, o, e, -⟩ := FloerAnalysis.MinusParity.exists_positive_model C
  have : T2Space F := e.toHomeomorph.symm.t2Space
  have : CompactSpace F := e.toHomeomorph.symm.compactSpace
  have : ConnectedSpace F := (hS.of_homeomorph e.toHomeomorph.symm).connectedSpace
  obtain ⟨x, hx⟩ := exists_vertex e o hS (C := C) hb
  obtain ⟨x', hx'⟩ := exists_vertex e o hS (C := C) hb'
  obtain ⟨w₀, hw₀⟩ := exists_dual_vertex o x
  suffices key : ∀ y, Relation.ReflTransGen IsDualVertex w₀ y →
      ∀ (c : Fin g → Circle → S) (w : S), IsAttachingFamily c w →
        (∀ i, range (c i) = e '' (y.curve i).range) →
        Relation.ReflTransGen (fun x y => ∃ σ : Equiv.Perm (Fin g),
          IsDualPair x (fun i => y (σ i)) ∧ ∃ w, IsAttachingFamily y w) b c from
    key x' (reflTransGen_isDualVertex o w₀ x') b' z hb' hx'
  intro y hy
  induction hy with
  | refl =>
    exact fun c w hc hcr => .single
      ⟨1, isDualPair_of_isDualCurves e hb.1 hc.1 hx hcr hw₀, w, hc⟩
  | @tail u v _ huv ih =>
    intro c w hc hcr
    obtain ⟨σ, hσ⟩ := huv
    obtain ⟨cu, wu, hcu, hcur⟩ := exists_family e u
    exact (ih cu wu hcu hcur).tail ⟨σ, isDualPair_of_isDualCurves e hcu.1
      (fun i => hc.1 (σ i)) hcur (fun i => hcr (σ i)) hσ, w, hc⟩

end FurtherProofs.GradingAgreement

end
