import Canon.Geometry.Manifold.LoopGroup.Correspondence
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceQuotient
import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicAction
import Mathlib.Algebra.Group.Conj

/-!
# The quotient of a loop group space by the based loops

The based loops are the kernel of the evaluation at `0`, which the constant loops split: the
quotient of a space by them carries exactly one action of the group through which the loops act,
and the holonomy of an equivariant moment map descends to it, equivariant for conjugation.  For
the connections themselves the quotient is the group, by the holonomy, and for one gauge orbit
it is a conjugacy class.

## Main results

* `LieGroup.existsUnique_smul_holonomyQuotient`: the descended action.
* `LieGroup.exists_momentMap_holonomyQuotient`: the descended holonomy.
* `LieGroup.exists_homeomorph_holonomyQuotient_loopConnection`: connections give the group.
* `LieGroup.exists_equiv_holonomyQuotient_orbit`: an orbit gives a conjugacy class.
* `LieGroup.IsHamiltonianLoopSpace.exists_chart_holonomyQuotient`: smoothness for a proper moment
  map.
-/

open Function Topology
open scoped Manifold ContDiff

universe v

noncomputable section

namespace LieGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]
  {N : Type v} [MulAction (SobolevLoop E G s) N]

/-- **The group acts on the quotient by the based loops** in exactly one way for which a loop
acts through its value at `0`. -/
theorem existsUnique_smul_holonomyQuotient :
    ∃! act : G → HolonomyQuotient E G s N → HolonomyQuotient E G s N,
      ∀ (γ : SobolevLoop E G s) (x : N),
        act (γ (0 : AddCircle (1 : ℝ))) (Quotient.mk _ x) = Quotient.mk _ (γ • x) := by
  obtain ⟨c, -, hc⟩ := SobolevLoop.exists_constLoop (E := E) (G := G) (s := s)
  refine ⟨fun k => Quotient.map (fun x : N => c k • x) fun x y hxy => ?_, fun γ x => ?_, ?_⟩
  · obtain ⟨⟨u, hu⟩, hux⟩ := hxy
    refine ⟨⟨c k * u * (c k)⁻¹, ?_⟩, ?_⟩
    · exact (MonoidHom.normal_ker _).conj_mem u hu (c k)
    · show (c k * u * (c k)⁻¹) • c k • y = c k • x
      rw [← mul_smul, inv_mul_cancel_right, mul_smul]
      exact congrArg _ hux
  · refine Quotient.sound ?_
    refine ⟨⟨c (γ 0) * γ⁻¹, ?_⟩, ?_⟩
    · show SobolevLoop.evalHom (0 : AddCircle (1 : ℝ)) (c (γ 0) * γ⁻¹) = 1
      simp [hc]
    · show (c (γ 0) * γ⁻¹) • γ • x = c (γ 0) • x
      rw [mul_smul, inv_smul_smul]
  · intro act hact
    funext k p
    induction p using Quotient.ind with
    | _ x => simpa [hc] using hact (c k) x

/-- **The holonomy of an equivariant moment map descends**, equivariant for conjugation. -/
theorem exists_momentMap_holonomyQuotient {Ψ : N → LoopConnection E s}
    (hΨ : ∀ (γ : SobolevLoop E G s) (x : N), Ψ (γ • x) = γ.gaugeAction (Ψ x)) :
    ∃ Φ : HolonomyQuotient E G s N → G,
      (∀ x, Φ (Quotient.mk _ x) = loopHolonomy (Ψ x) 1) ∧
        ∀ (γ : SobolevLoop E G s) (x : N), Φ (Quotient.mk _ (γ • x)) =
          γ (0 : AddCircle (1 : ℝ)) * Φ (Quotient.mk _ x) * (γ (0 : AddCircle (1 : ℝ)))⁻¹ := by
  refine ⟨Quotient.lift (fun x => (loopHolonomy (Ψ x) 1 : G)) fun x y hxy => ?_, fun _ => rfl,
    fun γ x => ?_⟩
  · obtain ⟨⟨u, hu⟩, hux⟩ := hxy
    have h1 : u (0 : AddCircle (1 : ℝ)) = 1 := MonoidHom.mem_ker.1 hu
    have hux' : u • y = x := hux
    rw [← hux', hΨ, loopHolonomy_gaugeAction, h1]
    simp
  · show (loopHolonomy (Ψ (γ • x)) 1 : G) = _
    rw [hΨ, loopHolonomy_gaugeAction]
    rfl

/-- **The connections modulo the based loops are the group**, by the holonomy. -/
theorem exists_homeomorph_holonomyQuotient_loopConnection [ConnectedSpace G] :
    letI := SobolevLoop.gaugeMulAction (E := E) (G := G) (s := s)
    ∃ f : HolonomyQuotient E G s (LoopConnection E s) ≃ₜ G,
      ∀ a, f (Quotient.mk _ a) = loopHolonomy a 1 := by
  let := SobolevLoop.gaugeMulAction (E := E) (G := G) (s := s)
  obtain ⟨U, σ, g, hc⟩ := SobolevLoop.exists_gaugeCover (E := E) (G := G) (s := s)
  let f : HolonomyQuotient E G s (LoopConnection E s) → G :=
    Quotient.lift (fun a => (loopHolonomy a 1 : G)) fun x y hxy => by
      obtain ⟨⟨u, hu⟩, hux⟩ := hxy
      have hux' : u • y = x := hux
      rw [← hux']
      exact hc.hol_smul u hu y
  have hf : Continuous f := hc.contMDiff_hol.continuous.quotient_lift _
  have hbij : Bijective f := by
    refine ⟨fun p q => ?_, fun k => ?_⟩
    · induction p using Quotient.ind with
      | _ a =>
        induction q using Quotient.ind with
        | _ b =>
          intro hab
          obtain ⟨u, hu, hub⟩ := hc.exists_smul_eq hab
          refine (Quotient.sound ?_).symm
          exact ⟨⟨u, hu⟩, hub⟩
    · obtain ⟨i, hi⟩ := hc.exists_mem k
      exact ⟨Quotient.mk _ (σ i k), hc.hol_section i k hi⟩
  refine ⟨⟨Equiv.ofBijective f hbij, hf, continuous_iff_continuousAt.2 fun k => ?_⟩, fun _ => rfl⟩
  obtain ⟨i, hi⟩ := hc.exists_mem k
  refine ((continuous_quotient_mk'.continuousAt.comp_continuousWithinAt
    ((hc.contMDiffOn_section i).continuousOn k hi)).continuousAt
    ((hc.isOpen i).mem_nhds hi)).congr ?_
  filter_upwards [(hc.isOpen i).mem_nhds hi] with l hl
  exact hbij.1 ((hc.hol_section i l hl).trans
    (Equiv.apply_symm_apply (Equiv.ofBijective f hbij) l).symm)

/-- **A gauge orbit modulo the based loops is the conjugacy class of its holonomy.** -/
theorem exists_equiv_holonomyQuotient_orbit [ConnectedSpace G] (a : LoopConnection E s) :
    letI := SobolevLoop.gaugeMulAction (E := E) (G := G) (s := s)
    ∃ f : HolonomyQuotient E G s (MulAction.orbit (SobolevLoop E G s) a) ≃
        conjugatesOf (loopHolonomy a 1 : G),
      ∀ x, (f (Quotient.mk _ x) : G) = loopHolonomy x.1 1 := by
  let := SobolevLoop.gaugeMulAction (E := E) (G := G) (s := s)
  obtain ⟨U, σ, g, hc⟩ := SobolevLoop.exists_gaugeCover (E := E) (G := G) (s := s)
  obtain ⟨c, -, hk⟩ := SobolevLoop.exists_constLoop (E := E) (G := G) (s := s)
  have hmem : ∀ x : MulAction.orbit (SobolevLoop E G s) a,
      (loopHolonomy x.1 1 : G) ∈ conjugatesOf (loopHolonomy a 1 : G) := fun x => by
    obtain ⟨γ, hγ⟩ := x.2
    exact isConj_iff.2 ⟨γ 0, by rw [← hγ]; exact (loopHolonomy_gaugeAction γ a).symm⟩
  let f : HolonomyQuotient E G s (MulAction.orbit (SobolevLoop E G s) a) →
      conjugatesOf (loopHolonomy a 1 : G) :=
    Quotient.lift (fun x => ⟨loopHolonomy x.1 1, hmem x⟩) fun x y hxy => Subtype.ext (by
      obtain ⟨⟨u, hu⟩, hux⟩ := hxy
      have hux' : u • y.1 = x.1 := congrArg Subtype.val hux
      show (loopHolonomy x.1 1 : G) = loopHolonomy y.1 1
      rw [← hux']
      exact hc.hol_smul u hu y.1)
  refine ⟨Equiv.ofBijective f ⟨fun p q => ?_, fun k => ?_⟩, fun _ => rfl⟩
  · induction p using Quotient.ind with
    | _ x =>
      induction q using Quotient.ind with
      | _ y =>
        intro hxy
        obtain ⟨u, hu, hux⟩ := hc.exists_smul_eq (congrArg Subtype.val hxy)
        refine (Quotient.sound ?_).symm
        exact ⟨⟨u, hu⟩, Subtype.ext hux⟩
  · obtain ⟨l, hl⟩ := isConj_iff.1 k.2
    refine ⟨Quotient.mk _ ⟨c l • a, MulAction.mem_orbit a (c l)⟩, Subtype.ext ?_⟩
    exact ((loopHolonomy_gaugeAction (c l) a).trans (by rw [hk])).trans hl

/-- **For a proper moment map the quotient is a compact manifold** of finite dimension near each
point, with the projection a smooth submersion. -/
theorem IsHamiltonianLoopSpace.exists_chart_holonomyQuotient [ConnectedSpace G] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace N] [T2Space N]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N] {m : OrthogonalStructure 𝓘(ℝ, E) G}
    {σ : (x : N) → TangentSpace 𝓘(ℝ, F) x [⋀^Fin 2]→L[ℝ] ℝ} {Ψ : N → LoopConnection E s}
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (h : IsHamiltonianLoopSpace 𝓘(ℝ, F) m σ Ψ)
    (hproper : IsProperMap Ψ) :
    T2Space (HolonomyQuotient E G s N) ∧ CompactSpace (HolonomyQuotient E G s N) ∧
      ∀ p : HolonomyQuotient E G s N, ∃ (d : ℕ) (U : Set (HolonomyQuotient E G s N))
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) U) (_ : IsManifold (𝓡 d) ∞ U)
        (V : TopologicalSpace.Opens N) (q : V → U), IsOpen U ∧ p ∈ U ∧
          (∀ x : N, x ∈ V ↔ Quotient.mk _ x ∈ U) ∧
          (∀ x : V, (q x : HolonomyQuotient E G s N) = Quotient.mk _ (x : N)) ∧
          ContMDiff 𝓘(ℝ, F) (𝓡 d) ∞ q ∧
          ∀ x, Surjective (mfderiv 𝓘(ℝ, F) (𝓡 d) q x) := by
  obtain ⟨-, -, hc, ht, act, Φ, U, -, -, ho, -, hU, hd⟩ := h.exists_holonomyManifold hm hproper
  refine ⟨ht, hc, fun p => ?_⟩
  obtain ⟨d, hp⟩ := Set.mem_iUnion.1 (hU.symm ▸ Set.mem_univ p)
  obtain ⟨V, aV, aU, ch, mf, q, τ, hV, -, -, hq, -, -, -, -, hH, -⟩ := hd d
  exact ⟨d, U d, ch, mf, V, q, ho d, hp, hV, hq, hH.contMDiff, hH.surjective_mfderiv⟩

end LieGroup
