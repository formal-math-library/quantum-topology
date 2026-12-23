/-
The degree theorem for maps of curve bundles.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.EulerMap
import Canon.Lemmas.GromovWitten.CurveBundle.Integral
import Canon.Lemmas.GromovWitten.Orbibundle.Degree
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SmallCopy

/-!
# The degree theorem for curve bundles

The degree theorem for orbibundles passes from the small copies of the moduli spaces to the spaces
of stable curves.  A homogeneous map of fibres and homogeneous functions on a curve bundle, without
common zeros off the zero section, are a system of equations.  The number of its solutions, each
divided by the number of its automorphisms, is the integral of the quotient of two Euler classes.

## Main results

* `GromovWitten.integral_mapHomeomorph_curveAtlas`: the integral over the small copy.
* `GromovWitten.CurveBundle.integral_eq_sum_zeros`: the degree theorem.
* `GromovWitten.CurveBundle.integral_eq_sum_solutions`: the number of solutions.
-/

open Set Metric Topology AlgebraicTopology StableMappingClass StableMappingClass.Moduli Polynomial
open CategoryTheory Simplicial

universe u v

noncomputable section

namespace GromovWitten

open StableNodalCurve (Moduli)

section

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] [Subsingleton X]
  {weight : X → ℕ}

/-- The integral over a point. -/
private theorem integral_mul_weight {chart : X → OrbifoldChart 0 X}
    (h : IsOrbifoldAtlas weight chart) (x : X) (u : singularCocyclesB ℂ X ℂ 0)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌) :
    h.integral (ComplexCohomology.of 0 (Submodule.Quotient.mk u)) * weight x = u.1 s := by
  refine h.countsPoint_integral (φ := fun _ => x) (U := ball 0 1) (f := fun _ => 0)
    (.of_continuous_injective_isOpenMap continuous_const (Function.injective_of_subsingleton _)
      fun _ _ => isOpen_discrete _) isOpen_ball (mem_ball_self one_pos) subset_rfl
    (differentiableOn_const _) (fun _ _ => (chart x).zero_mem) (fun _ _ => h.apply_zero x)
    (fun _ => 0) ⟨fun _ => mem_ball_self one_pos, ⟨fun _ => 1, fun _ => one_pos, by simp,
      funext fun k => k.elim0⟩, by simp⟩ s (fun _ _ => Subsingleton.elim _ _) u
    (funext fun w => absurd (Subsingleton.elim _ _)
      ((TopCat.toSSetObjEquiv (TopCat.of _) _ w (stdSimplex.vertex 0)).2))

/-- The integral over a point does not depend on the model of the point. -/
private theorem integral_mapHomeomorph_of_subsingleton {d : ℕ} (hd : d = 0)
    {chart : X → OrbifoldChart d X} (h : IsOrbifoldAtlas weight chart) {Y : Type v}
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] (e : X ≃ₜ Y) (x : X) :
    (h.mapHomeomorph e).integral =
      h.integral.comp (cohomologyRingTransport ℂ (e : C(X, Y))).toLinearMap := by
  subst hd
  have := e.symm.injective.subsingleton
  refine DirectSum.linearMap_ext ℂ fun k => LinearMap.ext fun a => ?_
  have hT : cohomologyRingTransport ℂ (e : C(X, Y)) (ComplexCohomology.of k a) =
      ComplexCohomology.of k (cohomologyTransport ℂ (e : C(X, Y)) k a) :=
    cohomologyRingTransport_of _ k a
  refine Eq.trans ?_ (congrArg h.integral hT).symm
  by_cases hk : k = 0
  · subst hk
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    have hw : (weight x : ℂ) ≠ 0 := by
      rw [← h.natCard_group]
      exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
    let s : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ :=
      (TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ x)
    refine mul_right_cancel₀ hw (Eq.trans ?_ (integral_mul_weight h x _ s).symm)
    have h1 := integral_mul_weight (h.mapHomeomorph e) (e x) u
      (SingularSimplex.ofMap ((e : C(X, Y)).comp (SingularSimplex.toMap s)))
    rw [Function.comp_apply, e.symm_apply_apply] at h1
    exact h1
  · exact ((h.mapHomeomorph e).integral_of_ne hk _).trans (h.integral_of_ne hk _).symm

end

variable {g n : ℕ}

/-- **The integral over the small copy** of the moduli space. -/
theorem integral_mapHomeomorph_curveAtlas [T2Space (Moduli g n)] [CompactSpace (Moduli g n)]
    (hg : 2 < 2 * g + n) (a : ComplexCohomology (SmallModuli g n)) :
    ((isOrbifoldAtlas_curveAtlas hg).mapHomeomorph (toSmallModuli g n)).integral a =
      FurtherTheory.DeligneMumford.integral g n
        (cohomologyRingTransport ℂ (toSmallModuli g n : C(Moduli g n, SmallModuli g n)) a) := by
  rw [← integral_curveAtlas hg]
  by_cases hd : 3 * g + n - 3 = 0
  · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 3 := by omega
    have := subsingleton_moduli_zero_three
    exact LinearMap.congr_fun (integral_mapHomeomorph_of_subsingleton hd _ _
      (nonempty_moduli hg).some) a
  · exact LinearMap.congr_fun ((isOrbifoldAtlas_curveAtlas hg).integral_mapHomeomorph hd _) a

namespace CurveBundle

/-- The Euler class as the value at one of that of the small copy. -/
theorem euler_eq [Nonempty (SmallModuli g n)] {m : ℕ} {w : Fin (m + 1) → ℕ}
    (V : CurveBundle g n w) (hw : ∀ i, 0 < w i) (hg : 2 < 2 * g + n) : V.euler hw hg =
      cohomologyRingTransport ℂ (toSmallModuli g n : C(Moduli g n, SmallModuli g n))
        (atOne _ (V.smallOrbibundle hw hg).eulerPolynomial) := by
  rw [euler, eulerPolynomial_eq (Equiv.refl _), Polynomial.eval_map]
  refine Eq.trans ?_ (hom_eval₂ _ (RingHom.id _) (cohomologyRingTransport ℂ
    (toSmallModuli g n : C(Moduli g n, SmallModuli g n))).toRingHom 1).symm
  rw [map_one]
  rfl

variable {v r : ℕ} {w : Fin v → ℕ} {w' : Fin r → ℕ} {V : CurveBundle g n w} {W : CurveBundle g n w'}

/-- **The degree theorem.** -/
theorem integral_eq_sum_zeros (hg : 2 < 2 * g + n) (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i)
    (hv : v ≠ 0) (hr : r = 3 * g + n - 3 + v) (H : C(unitInterval × V.Total, W.Total))
    (hproj : ∀ x, Total.proj (H (0, x)) = Total.proj x)
    (hscale : ∀ (t : ℂ) x, H (0, t • x) = t • H (0, x))
    (hzero : ∀ x, H (0, x) ∈ range W.zeroSection → x ∈ range V.zeroSection) {Z : Finset V.Total}
    (hZ : ∀ x, H (1, x) ∈ range W.zeroSection ↔ x ∈ Z)
    (hcone : ∀ t x, t ≠ 0 → H (t, x) ∈ range W.zeroSection →
      ∃ s : unitInterval, ∃ z ∈ Z, x = ((s : ℝ) : ℂ) • z)
    (hreg : ∀ x ∈ Z, (V.orbibundle hw hg).IsRegularZero (W.orbibundle hw' hg)
      (fun x => H (1, x)) x)
    {a : ComplexCohomology (Moduli g n)} (ha : a * V.euler hw hg = W.euler hw' hg) :
    FurtherTheory.DeligneMumford.integral g n a =
      ∑ x ∈ Z, ((V.orbibundle hw hg).stabilizerCard x : ℂ)⁻¹ := by
  have := t2Space g n
  have := compactSpace_moduli g n
  have := nonempty_moduli hg
  have : Nonempty (SmallModuli g n) := (toSmallModuli g n).symm.nonempty
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv
  obtain rfl : r = 3 * g + n - 3 + m + 1 := hr
  obtain ⟨b, rfl⟩ := surjective_cohomologyRingTransport (toSmallModuli g n) a
  rw [← integral_mapHomeomorph_curveAtlas hg]
  let i := V.smallHomeomorph hw hg
  let j := W.smallHomeomorph hw' hg
  let H' : C(unitInterval × (V.smallOrbibundle hw hg).Total, (W.smallOrbibundle hw' hg).Total) :=
    ⟨fun p => j (H (p.1, i.symm p.2)), by fun_prop⟩
  have hH : ∀ t x, H' (t, i x) = j (H (t, x)) := fun t x =>
    congrArg (fun x => j (H (t, x))) (i.symm_apply_apply x)
  have h := Orbibundle.integral_eq_sum_zeros (E := V.smallOrbibundle hw hg)
    (F := W.smallOrbibundle hw' hg)
    ((isOrbifoldAtlas_curveAtlas hg).mapHomeomorph (toSmallModuli g n)) rfl H'
    ?_ ?_ ?_ (Z := Z.map i.toEquiv.toEmbedding) ?_ ?_ ?_ (a := b) ?_
  · rw [h, Finset.sum_map]
    exact Finset.sum_congr rfl fun x _ => congrArg (fun k : ℕ => (k : ℂ)⁻¹)
      ((V.orbibundle hw hg).stabilizerCard_mapHomeomorph (toSmallModuli g n) i x)
  · exact i.surjective.forall.2 fun x => by
      rw [hH, proj_smallHomeomorph, proj_smallHomeomorph, hproj]
  · exact fun t => i.surjective.forall.2 fun x => by
      rw [scale_smallHomeomorph, hH, hH, scale_smallHomeomorph, hscale]
  · exact i.surjective.forall.2 fun x => by
      rw [hH, smallHomeomorph_mem_range_zero, smallHomeomorph_mem_range_zero]
      exact hzero x
  · exact i.surjective.forall.2 fun x => by
      rw [hH, smallHomeomorph_mem_range_zero, hZ]
      exact (Finset.mem_map' i.toEquiv.toEmbedding).symm
  · refine fun t => i.surjective.forall.2 fun x ht hx => ?_
    rw [hH, smallHomeomorph_mem_range_zero] at hx
    obtain ⟨s, z, hz, rfl⟩ := hcone t x ht hx
    exact ⟨s, i z, Finset.mem_map_of_mem _ hz, (V.scale_smallHomeomorph hw hg _ z).symm⟩
  · exact (Finset.forall_mem_map (f := i.toEquiv.toEmbedding)).2 fun x hx =>
      (hreg x hx).mapHomeomorph (toSmallModuli g n) i j
  · refine DFinsupp.ext fun k => (bijective_cohomologyTransport (toSmallModuli g n) k).1 ?_
    rw [← cohomologyRingTransport_apply, ← cohomologyRingTransport_apply, map_mul, ← euler_eq,
      ← euler_eq, ha]

variable {k : ℕ} {ι' : Type} [Fintype ι'] {w' : ι' → ℕ} {V' : CurveBundle g n w'} {w'' : Fin k → ℕ}
  {f : ∀ C, V.fibre C → V'.fibre C}

/-- **The number of solutions** of a system of equations on a curve bundle: a homogeneous map of
fibres vanishes, and homogeneous functions take given values. -/
theorem integral_eq_sum_solutions (hg : 2 < 2 * g + n) (hw : ∀ i, 0 < w i) (hv : v ≠ 0)
    (e : Fin r ≃ ι' ⊕ Fin k) (hr : r = 3 * g + n - 3 + v) (hW : ∀ i, 0 < Sum.elim w' w'' i)
    (hf : ∀ (C C') (e) (he : IsNodalIso C C' e) (v), f C' (V.map e he v) = V'.map e he (f C v))
    (hc : ∀ {C} (F : CoverDiscs C) (hN), ContinuousOn (fun q : (Fin F.paramDim → ℂ) × _ =>
      V'.frame F hN q.1 (f _ ((V.frame F hN q.1).symm q.2)))
        ((V.base F hN ∩ V'.base F hN) ×ˢ univ))
    (hfs : ∀ C t v, f C (V.dilate C t v) = V'.dilate C t (f C v))
    {Φ : V.Total → Fin k → ℂ} (hΦ : Continuous Φ)
    (hΦs : ∀ (t : ℂ) x, Φ (t • x) = weightScale w'' t (Φ x))
    (h0 : ∀ x, Total.map f hf x ∈ range V'.zeroSection → Φ x = 0 → x ∈ range V.zeroSection)
    {b : Fin k → ℂ} {Z : Finset V.Total}
    (hZ : ∀ x, Total.map f hf x ∈ range V'.zeroSection ∧ Φ x = b ↔ x ∈ Z)
    (hreg : ∀ x ∈ Z, (V.orbibundle hw hg).IsRegularZero
      (((V'.sum (trivial g n w'')).reindex e).orbibundle (fun _ => hW _) hg)
      (Total.shift w'' e f hf Φ b) x)
    {a : ComplexCohomology (Moduli g n)}
    (ha : a * V.euler hw hg = (V'.sum (trivial g n w'')).euler hW hg) :
    FurtherTheory.DeligneMumford.integral g n a =
      ∑ x ∈ Z, ((V.orbibundle hw hg).stabilizerCard x : ℂ)⁻¹ := by
  obtain ⟨H, hproj, hscale, hzero, h1, hH1, hcone⟩ :=
    exists_homotopy hg hw e (fun _ => hW _) hf hc hfs hΦ hΦs h0 b
  refine integral_eq_sum_zeros hg hw (fun _ => hW _) hv hr H (hproj 0) hscale hzero
    (fun x => (hH1 x).trans (hZ x)) (fun t x ht hx => ?_) (fun x hx => ?_) (ha.trans ?_)
  · obtain ⟨z, hz, rfl⟩ := hcone t x (unitInterval.pos_iff_ne_zero.2 ht) hx
    exact ⟨t, z, (hZ z).1 ((hH1 z).1 hz), rfl⟩
  · exact Eq.subst (motive := fun Ψ => (V.orbibundle hw hg).IsRegularZero _ Ψ x)
      (funext h1).symm (hreg x hx)
  · exact (congrArg (Polynomial.eval 1) (eulerPolynomial_reindex _ hW hg e)).symm

end CurveBundle

end GromovWitten
