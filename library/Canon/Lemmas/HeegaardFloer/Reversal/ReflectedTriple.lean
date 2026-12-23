/-
Heegaard triples reflected in the orientation of the surface.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerAnalysis.CONT.DiagramPushforward
import Canon.Lemmas.HeegaardFloer.Conjugation.Diagram
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Reflected triples

If `(Σ, a, b, c, z)` is the triple of a two-handle cobordism from `(Σ, a, b)` to `(Σ, a, c)`, then
`(-Σ, a, c, b, z)` is the triple of the same four-manifold upside down, from `(-Σ, a, c)` to
`(-Σ, a, b)`.  Its triply periodic domains are the same functions, their intersection numbers are
those of the triple in the other order, and its signature is the same.

## Main definitions

* `FloerAnalysis.Reflection.conjFamily g`: the circles `g` on the conjugate surface.

## Main results

* `FloerAnalysis.Reflection.hasPeriodicBoundary_reflect_iff`: the periodic domains.
* `FloerAnalysis.Reflection.hasIntersectionPairing_reflect`: their intersection numbers.
* `FloerAnalysis.Reflection.isTripleSignature_reflect`: the signature.
* `FloerAnalysis.Reflection.isTwoHandleTriple_reflect`: the reflected triple.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set HeegaardFloer HeegaardFloer.Conjugation

noncomputable section

namespace FloerAnalysis.Reflection

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The circles of a family on the conjugate surface. -/
def conjFamily (g : Fin d → Circle → S) : Fin d → Circle → ConjSurface S :=
  fun i => toConj S ∘ g i

omit [ChartedSpace ℂ S] in
/-- The union of the circles on the conjugate surface. -/
theorem circleSet_conjFamily (g : Fin d → Circle → S) :
    Manifold3.circleSet (conjFamily g) = toConj S '' Manifold3.circleSet g := by
  simp only [Manifold3.circleSet, conjFamily, range_comp, image_iUnion]

omit [ChartedSpace ℂ S] in
/-- The other circles on the conjugate surface. -/
theorem otherCircles_conjFamily (g : Fin d → Circle → S) (T : Set S) (i : Fin d) :
    otherCircles (conjFamily g) (toConj S '' T) i = toConj S '' otherCircles g T i := by
  simp only [otherCircles, conjFamily, range_comp, image_union, image_iUnion]

omit [ChartedSpace ℂ S] in
/-- The points off the reflected triple. -/
theorem offTriple_reflect (a b c : Fin d → Circle → S) :
    offTriple (conjFamily a) (conjFamily c) (conjFamily b) = toConj S '' offTriple a b c := by
  rw [offTriple, offTriple, image_compl_eq (toConj S).bijective, image_union, image_union,
    circleSet_conjFamily, circleSet_conjFamily, circleSet_conjFamily, union_right_comm]

/-- Crossings change their signs on the conjugate surface. -/
theorem crossingSign_toConj (γ γ' : Circle → S) (s t : Circle) :
    crossingSign (toConj S ∘ γ) (toConj S ∘ γ') s t = -crossingSign γ γ' s t := by
  simp only [crossingSign, velocity_toConj, Complex.conj_conj]
  rw [show (velocity γ s * conj (velocity γ' t)).im = -(conj (velocity γ s) * velocity γ' t).im by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring, Left.sign_neg]
  exact SignType.coe_neg _

/-- Crossings change their signs with the order of the curves. -/
theorem crossingSign_swap (γ γ' : Circle → S) (s t : Circle) :
    crossingSign γ' γ t s = -crossingSign γ γ' s t := by
  simp only [crossingSign]
  rw [show (conj (velocity γ' t) * velocity γ s).im = -(conj (velocity γ s) * velocity γ' t).im by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring, Left.sign_neg]
  exact SignType.coe_neg _

/-- The intersection number of two curves read on the conjugate surface in the other order is
that of the curves. -/
theorem algebraicIntersection_reflect (γ γ' : Circle → S) :
    algebraicIntersection (toConj S ∘ γ') (toConj S ∘ γ) = algebraicIntersection γ γ' := by
  unfold algebraicIntersection
  refine (finsum_mem_eq_of_bijOn Prod.swap ⟨fun p hp => ?_, Prod.swap_injective.injOn,
    fun p hp => ⟨p.swap, ?_, Prod.swap_swap p⟩⟩ fun p _ => ?_).symm
  · exact congrArg (toConj S) (Eq.symm hp)
  · exact ((toConj S).injective hp).symm
  · rw [crossingSign_toConj]
    exact (neg_eq_iff_eq_neg.2 (crossingSign_swap _ _ _ _)).symm

/-- The two sides of a curve change places on the conjugate surface. -/
theorem chartAt_symm_side (γ : Circle → S) (s : Circle) (w : ℂ) :
    (chartAt ℂ ((toConj S ∘ γ) s)).symm
        (chartAt ℂ ((toConj S ∘ γ) s) ((toConj S ∘ γ) s) + conj w) =
      toConj S ((chartAt ℂ (γ s)).symm (chartAt ℂ (γ s) (γ s) + w)) := by
  rw [ConjSurface.chartAt_symm_apply, ConjSurface.chartAt_apply, ← map_add, Complex.conj_conj]
  rfl

/-- **Jumps change their signs on the conjugate surface.** -/
theorem hasCircleJump_toConj_iff {P : ConjSurface S → ℤ} {others : Set S} {γ : Circle → S}
    {k : ℤ} :
    HasCircleJump P (toConj S '' others) (toConj S ∘ γ) (-k) ↔
      HasCircleJump (P ∘ toConj S) others γ k := by
  have hp : ∀ (s : Circle) (r : ℝ), (chartAt ℂ ((toConj S ∘ γ) s)).symm
      (chartAt ℂ ((toConj S ∘ γ) s) ((toConj S ∘ γ) s) +
        r * (Complex.I * velocity (toConj S ∘ γ) s)) =
      toConj S ((chartAt ℂ (γ s)).symm (chartAt ℂ (γ s) (γ s) -
        r * (Complex.I * velocity γ s))) := fun s r => by
    rw [sub_eq_add_neg, ← chartAt_symm_side, velocity_toConj]
    simp
  have hm : ∀ (s : Circle) (r : ℝ), (chartAt ℂ ((toConj S ∘ γ) s)).symm
      (chartAt ℂ ((toConj S ∘ γ) s) ((toConj S ∘ γ) s) -
        r * (Complex.I * velocity (toConj S ∘ γ) s)) =
      toConj S ((chartAt ℂ (γ s)).symm (chartAt ℂ (γ s) (γ s) +
        r * (Complex.I * velocity γ s))) := fun s r => by
    rw [← chartAt_symm_side, velocity_toConj, sub_eq_add_neg]
    simp
  unfold HasCircleJump
  refine forall_congr' fun s => imp_congr
    (not_congr (toConj S).injective.mem_set_image) (Filter.eventually_congr ?_)
  filter_upwards with r
  rw [hp, hm]
  simp only [Function.comp_apply]
  omega

/-- **The periodic domains of the reflected triple** are those of the triple. -/
theorem hasPeriodicBoundary_reflect_iff {a b c : Fin d → Circle → S} {z : S}
    {P : ConjSurface S → ℤ} {ja jb jc : Fin d → ℤ} :
    HasPeriodicBoundary (conjFamily a) (conjFamily c) (conjFamily b) (toConj S z) P (-ja) (-jc)
        (-jb) ↔
      HasPeriodicBoundary a b c z (P ∘ toConj S) ja jb jc := by
  unfold HasPeriodicBoundary
  rw [offTriple_reflect]
  refine and_congr ⟨fun h x hx y hy => ?_, ?_⟩ (and_congr Iff.rfl (and_congr ?_ ?_))
  · refine h (toConj S x) (mem_image_of_mem _ hx) (toConj S y) ?_
    rw [← (toConj S).image_connectedComponentIn hx]
    exact mem_image_of_mem _ hy
  · rintro h _ ⟨x, hx, rfl⟩ y hy
    rw [← (toConj S).image_connectedComponentIn hx] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    exact h x hx y hy
  · refine forall_congr' fun i => ?_
    rw [circleSet_conjFamily, circleSet_conjFamily, ← image_union, otherCircles_conjFamily,
      union_comm (Manifold3.circleSet c)]
    exact hasCircleJump_toConj_iff
  · rw [and_comm]
    refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
    · rw [circleSet_conjFamily, circleSet_conjFamily, ← image_union, otherCircles_conjFamily]
      exact hasCircleJump_toConj_iff
    · rw [circleSet_conjFamily, circleSet_conjFamily, ← image_union, otherCircles_conjFamily]
      exact hasCircleJump_toConj_iff

variable [RiemannSurface S]

/-- The triply periodic domains of the reflected triple are those of the triple. -/
theorem isTriplyPeriodicDomain_reflect_iff {a b c : Fin d → Circle → S} {z : S}
    {P : ConjSurface S → ℤ} :
    IsTriplyPeriodicDomain (conjFamily a) (conjFamily c) (conjFamily b) (toConj S z) P ↔
      IsTriplyPeriodicDomain a b c z (P ∘ toConj S) := by
  refine ⟨fun ⟨ja, jc, jb, h⟩ => ⟨-ja, -jb, -jc, ?_⟩,
    fun ⟨ja, jb, jc, h⟩ => ⟨-ja, -jc, -jb, hasPeriodicBoundary_reflect_iff.2 h⟩⟩
  exact hasPeriodicBoundary_reflect_iff.1 (by simpa using h)

/-- **The intersection numbers on the reflected triple** are those of the triple in the other
order. -/
theorem hasIntersectionPairing_reflect {a b c : Fin d → Circle → S} {z : S}
    {P P' : ConjSurface S → ℤ} {q : ℤ}
    (h : HasIntersectionPairing a b c z (P ∘ toConj S) (P' ∘ toConj S) q) :
    HasIntersectionPairing (conjFamily a) (conjFamily c) (conjFamily b) (toConj S z) P' P q := by
  obtain ⟨ja, jb, jc, ja', jb', jc', hP, hP', rfl⟩ := h
  refine ⟨_, _, _, _, _, _, hasPeriodicBoundary_reflect_iff.2 hP',
    hasPeriodicBoundary_reflect_iff.2 hP, ?_⟩
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show algebraicIntersection (conjFamily c i) (conjFamily b j) =
    algebraicIntersection (b j) (c i) from algebraicIntersection_reflect _ _]
  simp only [Pi.neg_apply]
  ring

/-- **The signature of the reflected triple** is that of the triple. -/
theorem isTripleSignature_reflect {a b c : Fin d → Circle → S} {z : S} {σ : ℤ}
    (h : IsTripleSignature a b c z σ) :
    IsTripleSignature (conjFamily a) (conjFamily c) (conjFamily b) (toConj S z) σ := by
  obtain ⟨N, P, M, hP, hspan, hM, rfl⟩ := h
  refine ⟨N, fun i => P i ∘ (toConj S).symm, M.transpose,
    fun i => isTriplyPeriodicDomain_reflect_iff.2 (hP i), fun R hR => ?_,
    fun i j => hasIntersectionPairing_reflect (hM j i), ?_⟩
  · obtain ⟨m, r, hm, hr⟩ := hspan _ (isTriplyPeriodicDomain_reflect_iff.1 hR)
    refine ⟨m, r, hm, ?_⟩
    rw [offTriple_reflect]
    rintro _ ⟨p, hp, rfl⟩
    exact hr p hp
  · simp only [Matrix.signature, Matrix.posInertia, Matrix.negInertia, Matrix.transpose_map,
      Matrix.charpoly_transpose]

/-- Attaching circles stay attaching circles on the conjugate surface. -/
theorem isAttachingFamily_conjFamily {g : Fin d → Circle → S} {z : S}
    (h : IsAttachingFamily g z) : IsAttachingFamily (conjFamily g) (toConj S z) := by
  obtain ⟨hemb, hdis, hcon, hz⟩ := h
  refine ⟨fun i => isSmoothEmbedding_comp_surfaceDiffeomorph
      (surfaceDiffeomorph (isAntiBiholomorphic_toConj (S := S))) (hemb i),
    fun i j hij => ?_, ?_, ?_⟩
  · simp only [Function.onFun, Function.comp_apply, conjFamily, range_comp]
    exact (disjoint_image_iff (toConj S).injective).2 (hdis hij)
  · rw [circleSet_conjFamily, ← image_compl_eq (toConj S).bijective]
    exact hcon.image _ (toConj S).continuous.continuousOn
  · rw [circleSet_conjFamily, (toConj S).injective.mem_set_image]
    exact hz

omit [RiemannSurface S] in
/-- Transverse families stay transverse on the conjugate surface, in either order. -/
theorem isTransversePair_conjFamily {g g' : Fin d → Circle → S} (h : IsTransversePair g g') :
    IsTransversePair (conjFamily g) (conjFamily g') ∧
      IsTransversePair (conjFamily g') (conjFamily g) := by
  refine ⟨fun i j s t e => ?_, fun i j s t e => ?_⟩
  · rw [show crossingSign (conjFamily g i) (conjFamily g' j) s t = -crossingSign (g i) (g' j) s t
      from crossingSign_toConj _ _ _ _, neg_ne_zero]
    exact h i j s t ((toConj S).injective e)
  · rw [show crossingSign (conjFamily g' i) (conjFamily g j) s t = -crossingSign (g' i) (g j) s t
      from crossingSign_toConj _ _ _ _, crossingSign_swap, neg_neg]
    exact h j i t s ((toConj S).injective e).symm

omit [RiemannSurface S] in
/-- The third family is subordinate to the second one as the second is to the third. -/
theorem hasSubordinatePosition_reflect [T2Space S] {b c : Fin d → Circle → S} {z : S} {n : ℕ}
    (hb : ∀ i, Function.Injective (b i)) (hc : ∀ i, Continuous (c i) ∧ Function.Injective (c i))
    (h : HasSubordinatePosition b c z n) :
    HasSubordinatePosition (conjFamily c) (conjFamily b) (toConj S z) n := by
  classical
  obtain ⟨σ, L, hL, hdis, hone, htwo⟩ := h
  have hrange : ∀ (g : Fin d → Circle → S) i, range (conjFamily g i) = toConj S '' range (g i) :=
    fun g i => range_comp _ _
  refine ⟨σ.symm, L.map σ.toEmbedding, by rw [Finset.card_map, hL], fun i j hij => ?_,
    fun i hi => ?_, fun i hi => ?_⟩
  · rw [hrange, hrange]
    refine ((disjoint_image_iff (toConj S).injective).2 (hdis j i ?_)).symm
    exact fun e => hij (by rw [e, Equiv.symm_apply_apply])
  all_goals obtain ⟨k, rfl⟩ := σ.surjective i
  · rw [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hi
    rw [Equiv.symm_apply_apply, hrange, hrange, ← image_inter (toConj S).injective,
      ncard_image_of_injective _ (toConj S).injective, inter_comm]
    exact hone k hi
  · rw [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hi
    obtain ⟨hcard, F, hF, hF0, hinj, hrF, havoid⟩ := htwo k hi
    refine ⟨?_, ?_⟩
    · rw [Equiv.symm_apply_apply, hrange, hrange, ← image_inter (toConj S).injective,
        ncard_image_of_injective _ (toConj S).injective, inter_comm]
      exact hcard
    -- the end of the homotopy is a reparametrisation of the circle of `c`
    set e : Circle ≃ₜ range (c (σ k)) :=
      ((hc (σ k)).1.isClosedEmbedding (hc (σ k)).2).isEmbedding.toHomeomorph
    have hg : Continuous fun u => (⟨F (1, u), hrF ▸ mem_range_self u⟩ : range (c (σ k))) :=
      (hF.comp (continuous_const.prodMk continuous_id)).subtype_mk _
    have hbij : Function.Bijective fun u => (⟨F (1, u), hrF ▸ mem_range_self u⟩ :
        range (c (σ k))) := ⟨fun u u' he => hinj (congrArg Subtype.val he), fun p => by
      obtain ⟨u, hu⟩ : (p : S) ∈ range fun u => F (1, u) := hrF.symm ▸ p.2
      exact ⟨u, Subtype.ext hu⟩⟩
    have : CompactSpace Circle := inferInstance
    set φ : Circle ≃ₜ range (c (σ k)) :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij) hg
    have key : ∀ u, F (1, φ.symm (e u)) = c (σ k) u := fun u =>
      (congrArg Subtype.val (φ.apply_symm_apply (e u))).trans rfl
    refine ⟨fun p => toConj S (F (unitInterval.symm p.1, φ.symm (e p.2))), ?_, fun u => ?_, ?_, ?_,
      fun p hp => ?_⟩
    · exact (toConj S).continuous.comp (hF.comp ((unitInterval.continuous_symm.comp
        continuous_fst).prodMk ((φ.symm.continuous.comp e.continuous).comp continuous_snd)))
    · simp only [unitInterval.symm_zero, key]
      rfl
    · intro u u' he
      simp only [unitInterval.symm_one, hF0] at he
      have hbinj : b k (φ.symm (e u)) = b k (φ.symm (e u')) := (toConj S).injective he
      exact e.injective (φ.symm.injective (hb k hbinj))
    · rw [Equiv.symm_apply_apply, hrange]
      ext q
      simp only [unitInterval.symm_one, hF0, mem_range, mem_image]
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨_, ⟨_, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        exact ⟨e.symm (φ w), by simp; rfl⟩
    · refine havoid (unitInterval.symm p.1, φ.symm (e p.2)) ?_
      rw [Equiv.symm_apply_apply] at hp
      rw [← image_empty (toConj S), otherCircles_conjFamily, otherCircles_conjFamily, ← image_union,
        ← image_insert_eq, (toConj S).injective.mem_set_image] at hp
      rwa [union_comm]

/-- **The reflected triple** is a triple of as many components. -/
theorem isTwoHandleTriple_reflect {a b c : Fin d → Circle → S} {z : S} {n : ℕ}
    (h : IsTwoHandleTriple a b c z n) :
    IsTwoHandleTriple (conjFamily a) (conjFamily c) (conjFamily b) (toConj S z) n := by
  obtain ⟨⟨htype, ha, hb, hc, hab, hac, hbc, hinter⟩, hsub⟩ := h
  refine ⟨⟨htype.of_homeomorph (toConj S), isAttachingFamily_conjFamily ha,
    isAttachingFamily_conjFamily hc, isAttachingFamily_conjFamily hb,
    (isTransversePair_conjFamily hac).1, (isTransversePair_conjFamily hab).1,
    (isTransversePair_conjFamily hbc).2, ?_⟩,
    hasSubordinatePosition_reflect (fun i => (hb.1 i).isEmbedding.injective) (fun i => ⟨(hc.1 i).isEmbedding.continuous,
      (hc.1 i).isEmbedding.injective⟩) hsub⟩
  rw [circleSet_conjFamily, circleSet_conjFamily, circleSet_conjFamily,
    ← image_inter (toConj S).injective, ← image_inter (toConj S).injective, inter_right_comm,
    hinter, image_empty]

end FloerAnalysis.Reflection

end
