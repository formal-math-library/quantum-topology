/-
The chain group of the complex of the Hopf link with its arc without perturbation.
-/
import Canon.Lemmas.GaugeAnalysis.HopfFlat.Classes

/-!
# The chain group on one gauge class

With one gauge class of critical points the chain group of the singular Floer complex is infinite
cyclic as soon as there is one oriented critical point.  This is the case for the cone metric and
no perturbation on the disk of the unknot, whose `K♮` is the Hopf link with an arc.

## Main results

* `GaugeAnalysis.HopfFlat.exists_chain_equiv_int`: one class gives an infinite cyclic chain group.
-/

open scoped Quaternion ContDiff Manifold
open Metric SingularInstanton GaugeAnalysis.InstantonChain

noncomputable section

namespace GaugeAnalysis.HopfFlat

/-- With one gauge class of critical points each oriented critical point generates an infinite
cyclic chain group. -/
theorem exists_chain_equiv_int {U V : Set ℍ[ℝ]} {G : Gram} {A₀ : Form} {f : Form → ℝ}
    {v : Fin 3 → ℍ[ℝ] → ℝ} {θ : Form} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    (hG : ∀ a d, SmoothOn (fun y => G y a d) V) (hpos : ∀ x ∈ V, (G x).PosDef)
    (hf : IsHolonomyPerturbation V G A₀ f) (hv : ∀ a, SmoothOn (v a) V)
    (hθ : (cylinderData V G).IsClosable (endOperator V G f v θ))
    (hlin : ∀ β ∈ criticalSet V G A₀ f, (cylinderData V G).IsClosable (endOperator V G f v β))
    (hirr : ∀ β ∈ criticalSet V G A₀ f, IsIrreducible V β)
    (hsθ : (cylinderData V G).HasSteadySigns (endOperator V G f v θ))
    (hs : ∀ β ∈ criticalSet V G A₀ f,
      (cylinderData V G).HasSteadySigns (endOperator V G f v β))
    (hone : ∀ β ∈ criticalSet V G A₀ f, ∀ γ ∈ criticalSet V G A₀ f, GaugeRel V β γ)
    (p : Generator V G A₀ f v θ) :
    ∃ e : Chain V G A₀ f v θ ≃+ ℤ, e (QuotientAddGroup.mk (Finsupp.single p 1)) = 1 := by
  obtain ⟨φ, -, hq⟩ := exists_coefficient hU hV hG hpos hf hv hθ hlin hirr p
  set π : Chain V G A₀ f v θ := QuotientAddGroup.mk (Finsupp.single p 1)
  have hgen : ∀ z : Chain V G A₀ f v θ, ∃ k : ℤ, k • π = z := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    induction x using Finsupp.induction_linear with
    | zero => exact ⟨0, zero_zsmul _⟩
    | add x y hx hy =>
      obtain ⟨k, hk⟩ := hx
      obtain ⟨l, hl⟩ := hy
      exact ⟨k + l, by rw [QuotientAddGroup.mk_add, add_zsmul, hk, hl]⟩
    | single q k =>
      obtain ⟨s, -, h⟩ := ((hq q).1 (hone _ ⟨p.2.1, p.2.2.1⟩ _ ⟨q.2.1, q.2.2.1⟩)).2 hsθ
        (hs _ ⟨q.2.1, q.2.2.1⟩)
      refine ⟨k * s, ?_⟩
      rw [mul_zsmul, ← h, ← QuotientAddGroup.mk_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
  let e : ℤ ≃+ Chain V G A₀ f v θ := AddEquiv.ofBijective (zmultiplesHom _ π)
    ⟨(injective_iff_map_eq_zero _).2 fun k hk =>
      eq_zero_of_zsmul_eq_zero hU hV hG hpos hf hv hθ hlin hirr p hk, hgen⟩
  exact ⟨e.symm, e.symm_apply_eq.2 (one_zsmul π).symm⟩

/-- On the disk of the unknot any two oriented critical points lie over gauge equivalent
connections. -/
theorem gaugeRel_generator_greatDisk {v : Fin 3 → ℍ[ℝ] → ℝ} {θ : Form}
    (p q : Generator greatDisk.arcLink.complement (coneMetric hopfFn) hopfModel (fun _ => 0) v θ) :
    GaugeRel greatDisk.arcLink.complement p.1.1 q.1.1 :=
  gaugeRel_greatDisk.2 _ ⟨p.2.1, p.2.2.1⟩ _ ⟨q.2.1, q.2.2.1⟩

/-- Without perturbation the operators of the connections on the disk of the unknot that are smooth
are closable. -/
theorem isClosable_endOperator_greatDisk
    (hm : IsOrbifoldMetric greatDisk.arcLink (coneMetric hopfFn))
    (J : TangentField greatDisk.arcLink.link) {β : Form}
    (hβ : ∀ a, SmoothOn (β a) greatDisk.arcLink.complement) :
    (cylinderData greatDisk.arcLink.complement (coneMetric hopfFn)).IsClosable
      (endOperator greatDisk.arcLink.complement (coneMetric hopfFn) (fun _ => 0)
        (unitField (coneMetric hopfFn) J.toFun) β) :=
  isClosable_endOperator greatDisk.arcLink.isClosed_singularSet.isOpen_compl
    greatDisk.arcLink.complement_eq_inter (smoothOn_of_isOrbifoldMetric hm)
    (fun _ => posDef_of_isOrbifoldMetric hm) (smoothOn_unitField_of_isOrbifoldMetric hm J) hβ

end GaugeAnalysis.HopfFlat
