/-
Characters of double covers are values on knots beside a surface.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CharacterLoop
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.FibrePush
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Label

/-!
# Labels with a given class

A character of the double covers of a 3-manifold that depends on their restrictions to a closed
surface is the value on a loop of the surface (`PathTransport.exists_loop_forall_toFun_eq`).  A
homotopy in the product of the surface with a line takes the loop to a knot off finitely many of the
lines, and a small push along the surface makes this knot transverse to a regular fibre of a map of
the surface to the circle (`InstantonKnot.exists_flow_transverse`).

## Main results

* `InstantonKnot.exists_isLabel`: the knot.
-/

open scoped Manifold ContDiff
open Set Topology Filter

namespace FurtherProofs.InstantonKnot

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S]

/-- A character of the double covers of a space that is trivial where they are trivial on a surface
is the value on a knot beside the surface. -/
theorem exists_isLabel [ConnectedSpace S] {Z : Type} [TopologicalSpace Z] (v : C(S, Z))
    {χ : PathTransport Z ℤˣ → ℤˣ} (hχ : ∀ ρ ρ', χ (ρ.mul ρ') = χ ρ * χ ρ')
    (h1 : ∀ ρ, (∀ c : C(Circle, S), ρ.toFun (FundamentalGroup.circleLoop (v.comp c)) = 1) →
      χ ρ = 1) {P : Set S} (hP : P.Finite) {e : S → ℂ} (he : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ e)
    (hn : ∀ p, ‖e p‖ = 1) (hreg : ∀ p, e p = 1 → mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e p ≠ 0) :
    ∃ η, IsLabel P e η ∧ ∀ (ρ : PathTransport Z ℤˣ) (c : C(Circle, S)), (∀ z, c z = (η z).1) →
      ρ.toFun (FundamentalGroup.circleLoop (v.comp c)) = χ ρ := by
  obtain ⟨d, hd⟩ := PathTransport.exists_loop_forall_toFun_eq (m := 2) v hχ h1
  obtain ⟨Θ, hΘ, hΘ0, hΘa, hΘt⟩ := exists_flow_transverse he hn hreg
  have : PathConnectedSpace S := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 2) S
  -- the closed curves of the product in the class of the given one
  let γ : C(Circle, S × ℝ) := d.prodMk (.const _ (1 / 2))
  obtain ⟨a, ha⟩ := FundamentalGroup.exists_representsLoop (γ 1) γ
  obtain ⟨N, hN, hγN, hNa⟩ :=
    Skein.Homotopy.exists_isOpen_forall_representsLoop ((𝓡 2).prod 𝓘(ℝ, ℝ)) ha
  have hval : ∀ κ ∈ N, ∀ (ρ : PathTransport Z ℤˣ) (c : C(Circle, S)), (∀ z, c z = (κ z).1) →
      ρ.toFun (FundamentalGroup.circleLoop (v.comp c)) = χ ρ := fun κ hκ ρ c hc => by
    rw [← hd, show c = ContinuousMap.fst.comp κ from ContinuousMap.ext hc,
      show d = ContinuousMap.fst.comp γ from rfl, ← ContinuousMap.comp_assoc,
      ← ContinuousMap.comp_assoc, ρ.toFun_circleLoop_comp _ (hNa κ hκ),
      ρ.toFun_circleLoop_comp _ ha]
  -- a knot off the lines
  obtain ⟨n, p, hp⟩ := hP.fin_embedding
  have hI : IsOpen (Ioo (1 / 4 : ℝ) (3 / 4)) := isOpen_Ioo
  obtain ⟨k, κ, hk, hκ, hκN, hmiss⟩ := Skein.Homotopy.exists_knot_mem_forall_ne
    (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) (by simp) γ (fun _ => BoundarylessManifold.isInteriorPoint)
    (hN.inter (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ (hI.preimage continuous_snd)))
    ⟨hγN, fun z _ => by norm_num [γ]⟩ (fun j s => (p j, s)) fun j =>
      contMDiff_const.prodMk contMDiff_id
  have hexp : ∀ z, ∃ t, Circle.exp t = z := fun z => ⟨_, Circle.exp_arg z⟩
  have hκe : κ ∘ Circle.exp = fun t => k (t / (2 * Real.pi)) := funext fun t => by
    rw [← hκ, mul_div_cancel₀ _ (by positivity)]
    rfl
  have hκs : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (κ ∘ Circle.exp) := by
    rw [hκe]
    exact (hk.1 0).comp (contDiff_id.div_const _).contMDiff
  -- push the knot along the surface
  let F : C(ℝ × Circle, S × ℝ) :=
    ⟨fun q => (Θ q.1 (κ q.2).1, (κ q.2).2), by
      have := hΘ.continuous
      fun_prop⟩
  have hF0 : F.curry 0 = κ := ContinuousMap.ext fun z => Prod.ext (hΘ0 _) rfl
  have hW : IsOpen {q : S × ℝ | q.1 ∉ P ∧ q.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4)} :=
    (hP.isClosed.isOpen_compl.preimage continuous_fst).inter (hI.preimage continuous_snd)
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), F.curry s ∈ N ∩ {κ | MapsTo κ univ
      {q : S × ℝ | q.1 ∉ P ∧ q.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4)}} := by
    refine F.curry.continuous.continuousAt.eventually_mem
      ((hN.inter (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hW)).mem_nhds ?_)
    rw [hF0]
    refine ⟨hκN.1, fun z hz => ⟨fun hzP => ?_, hκN.2 hz⟩⟩
    obtain ⟨j, hj⟩ := hp.ge hzP
    obtain ⟨t, rfl⟩ := hexp z
    exact hmiss j _ _ ((congrFun hκe t).symm.trans (Prod.ext hj.symm rfl))
  have hinv : ∀ s (q : S × ℝ), (Θ (-s) (Θ s q.1), q.2) = q := fun s q => by
    rw [← hΘa, neg_add_cancel, hΘ0]
  obtain ⟨s, hs, hsN, hsW⟩ := ((hΘt (fun t => (κ (Circle.exp t)).1)
    (contMDiff_fst.comp hκs)).and_eventually hev).exists
  refine ⟨F.curry s, ⟨?_, ?_, ?_, fun z => (hsW (mem_univ z)).1, fun z => (hsW (mem_univ z)).2, hs⟩,
    hval _ hsN⟩
  · have hκc := Manifold.contMDiff_circleDescent hκs fun t => congrArg κ (Circle.periodic_exp t)
    rw [Manifold.circleDescent_comp_exp] at hκc
    exact (hΘ.comp (contMDiff_const.prodMk (contMDiff_fst.comp hκc))).prodMk
      (contMDiff_snd.comp hκc)
  · intro z w hzw
    have h2 : κ z = κ w := by
      rw [← hinv s (κ z), ← hinv s (κ w)]
      exact congrArg (fun q : S × ℝ => (Θ (-s) q.1, q.2)) hzw
    obtain ⟨t, rfl⟩ := hexp z
    obtain ⟨u, rfl⟩ := hexp w
    obtain ⟨-, m, hm⟩ := hk.2.2.2.1 0 0 _ _
      ((congrFun hκe t).symm.trans (h2.trans (congrFun hκe u)))
    refine Circle.exp_eq_exp.2 ⟨-m, ?_⟩
    have hπ := Real.pi_pos
    field_simp at hm
    push_cast
    linarith
  · intro t ht
    have h2 : (fun q : S × ℝ => (Θ (-s) q.1, q.2)) ∘ (fun τ => F.curry s (Circle.exp τ)) =
        k ∘ fun t => t / (2 * Real.pi) := funext fun τ => (hinv s _).trans (congrFun hκe τ)
    have h3 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        fun q : S × ℝ => (Θ (-s) q.1, q.2) :=
      (hΘ.comp (contMDiff_const.prodMk contMDiff_fst)).prodMk contMDiff_snd
    have h4 : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ fun τ => F.curry s (Circle.exp τ) :=
      (hΘ.comp (contMDiff_const.prodMk (contMDiff_fst.comp hκs))).prodMk (contMDiff_snd.comp hκs)
    have h5 := mfderiv_comp_apply t (h3.mdifferentiableAt (by simp))
      (h4.mdifferentiableAt (by simp)) (1 : ℝ)
    rw [ht, map_zero, h2] at h5
    have h6 : HasDerivAt (fun t : ℝ => t / (2 * Real.pi)) (1 / (2 * Real.pi)) t :=
      (hasDerivAt_id t).div_const _
    have h7 := mfderiv_comp_apply (g := k) t ((hk.1 0).mdifferentiableAt (by simp))
      h6.differentiableAt.mdifferentiableAt (1 : ℝ)
    have h8 := hk.2.2.1 0 _ ((h7.symm.trans h5).trans (map_zero _).symm)
    rw [mfderiv_eq_fderiv] at h8
    exact one_div_ne_zero Real.two_pi_pos.ne' (h6.deriv.symm.trans h8)

end FurtherProofs.InstantonKnot
