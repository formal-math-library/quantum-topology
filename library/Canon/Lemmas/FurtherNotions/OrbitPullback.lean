/-
Pullbacks of an invariant two-form along two families of points in the same orbits.
-/
import Canon.Lemmas.Geometry.Manifold.Slice.OrbifoldForm

/-!
# Families of points in the same orbits

A two-form on a manifold that is invariant under a group and pairs orbit directions to zero with
the tangent vectors of an invariant subset has the same pullback along two smooth families of points
of the subset that lie, for each parameter, in one orbit, if the orbits have orbifold sections. The
element that carries one family to the other need not depend continuously on the parameter.

## Main result

* `FurtherNotions.ReducedAtlas.pullback_eq_of_orbit`.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace FurtherNotions.ReducedAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [MulAction G M] [ContMDiffSMul I J ∞ G M] {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {K : Subgroup G} {S : Set M} {σ : (y : M) → TangentSpace J y [⋀^Fin 2]→L[ℝ] ℝ}

/-- **Two smooth families of points of `S` in the same orbits** have the same pullback, when both
pullbacks depend continuously on the parameter and a section goes through one of the points. -/
theorem pullback_eq_of_orbit {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (hσ : KillsOrbits I J B K S σ) (hσ' : KillsOrbits I J W K S σ)
    (hinv : ∀ k ∈ K, Manifold.pullback J J (fun z : M => k • z) σ = σ)
    (hS : ∀ k ∈ K, ∀ z ∈ S, k • z ∈ S) (c : OrbifoldSection I J B K S) {O : Set W} (hO : IsOpen O)
    {p q : W → M} (hp : ContMDiffOn 𝓘(ℝ, W) J ∞ p O) (hq : ContMDiffOn 𝓘(ℝ, W) J ∞ q O)
    (horb : ∀ w ∈ O, p w ∈ S ∧ ∃ k ∈ K, k • p w = q w)
    (hcp : ContinuousOn (X := W) (Y := W [⋀^Fin 2]→L[ℝ] ℝ) (Manifold.pullback 𝓘(ℝ, W) J p σ) O)
    (hcq : ContinuousOn (X := W) (Y := W [⋀^Fin 2]→L[ℝ] ℝ) (Manifold.pullback 𝓘(ℝ, W) J q σ) O)
    {w₀ : W} (hw₀ : w₀ ∈ O) {v : B} (hv : v ∈ c.V) (hvp : c.param v = p w₀) :
    Manifold.pullback 𝓘(ℝ, W) J p σ w₀ = Manifold.pullback 𝓘(ℝ, W) J q σ w₀ := by
  have := c.finite_group
  obtain ⟨-, k, hk, hkw⟩ := horb w₀ hw₀
  have hwU : p w₀ ∈ c.U := hvp ▸ (c.proj_param v hv).1.2
  -- each family is a moved family of points of the section
  have key : ∀ (k : G) (r : W → M), k ∈ K → ContMDiffOn 𝓘(ℝ, W) J ∞ r O → (∀ w ∈ O, r w ∈ S) →
      k⁻¹ • r w₀ = p w₀ → ∃ (N : Set W) (t : W → B), IsOpen N ∧ w₀ ∈ N ∧ N ⊆ O ∧
        ContMDiffOn 𝓘(ℝ, W) 𝓘(ℝ, B) ∞ t N ∧ (∀ w ∈ N, t w ∈ c.V ∧ ∃ l ∈ K,
          l • c.param (t w) = r w) ∧ ∀ w ∈ N, Manifold.pullback 𝓘(ℝ, W) J r σ w =
            Manifold.pullback 𝓘(ℝ, W) J (c.param ∘ t) σ w := by
    intro k r hk hr hrS hkr
    have hz : ContMDiffOn 𝓘(ℝ, W) J ∞ (fun w => k⁻¹ • r w) O :=
      (ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) k⁻¹).comp_contMDiffOn hr
    set N : Set W := O ∩ (fun w => k⁻¹ • r w) ⁻¹' c.U with hN
    have hNo : IsOpen N := hz.continuousOn.isOpen_inter_preimage hO c.isOpen_U
    set t : W → B := fun w => c.proj (k⁻¹ • r w) with ht
    set l : W → G := fun w => k * c.shift (k⁻¹ • r w) with hl
    have hts : ContMDiffOn 𝓘(ℝ, W) 𝓘(ℝ, B) ∞ t N :=
      c.contMDiffOn_proj.comp (hz.mono inter_subset_left) fun w hw => hw.2
    have hls : ContMDiffOn 𝓘(ℝ, W) I ∞ l N :=
      contMDiffOn_const.mul (c.contMDiffOn_shift.comp (hz.mono inter_subset_left) fun w hw => hw.2)
    have hspec : ∀ w ∈ N, t w ∈ c.V ∧ l w ∈ K ∧ l w • c.param (t w) = r w := fun w hw => by
      obtain ⟨hV, hsK, hs⟩ := c.shift_smul_param _ ⟨hS _ (inv_mem hk) _ (hrS w hw.1), hw.2⟩
      exact ⟨hV, mul_mem hk hsK, by rw [hl, mul_smul, hs, smul_inv_smul]⟩
    refine ⟨N, t, hNo, ⟨hw₀, by rw [mem_preimage, hkr]; exact hwU⟩, inter_subset_left, hts,
      fun w hw => ⟨(hspec w hw).1, _, (hspec w hw).2⟩, fun w hw => ?_⟩
    rw [← pullback_smul_eq hσ' hinv hS ((hls.contMDiffAt (hNo.mem_nhds hw)).mdifferentiableAt
      (by simp)) (((c.contMDiffOn_param.contMDiffAt (c.isOpen_V.mem_nhds (hspec w hw).1)).comp w
        (hts.contMDiffAt (hNo.mem_nhds hw))).mdifferentiableAt (by simp))
      (eventually_of_mem (hNo.mem_nhds hw) fun z hz =>
        ⟨(hspec z hz).2.1, (c.proj_param _ (hspec z hz).1).1.1⟩)]
    exact pullback_apply_congr
      (eventually_of_mem (hNo.mem_nhds hw) fun z hz => (hspec z hz).2.2.symm)
  obtain ⟨N, t, hNo, hwN, hNO, hts, hspec, hpt⟩ := key 1 p K.one_mem hp (fun w hw => (horb w hw).1)
    (by rw [inv_one, one_smul])
  obtain ⟨N', t', hNo', hwN', -, hts', hspec', hpt'⟩ := key k q hk hq (fun w hw => by
    obtain ⟨hpS, k', hk', hkq⟩ := horb w hw
    exact hkq ▸ hS k' hk' _ hpS) (by rw [← hkw, inv_smul_smul])
  by_contra hne
  obtain ⟨Z, hZ, hZo, hwZ⟩ := eventually_nhds_iff.1
    (((hcp.continuousAt (hO.mem_nhds hw₀)).ne_iff_eventually_ne
      (hcq.continuousAt (hO.mem_nhds hw₀))).1 hne |>.and
        ((hNo.eventually_mem hwN).and (hNo'.eventually_mem hwN')))
  -- on `Z` one parameter is everywhere carried to the other by one of finitely many symmetries
  have hcl : ∀ g : c.group, IsClosed {w : Z | c.rep g (t w) = t' w} := fun g =>
    isClosed_eq ((c.rep g).continuous.comp (hts.continuousOn.comp_continuous continuous_subtype_val
      fun w => (hZ w w.2).2.1))
      (hts'.continuousOn.comp_continuous continuous_subtype_val fun w => (hZ w w.2).2.2)
  have hcov : ⋃ g : c.group, {w : Z | c.rep g (t w) = t' w} = univ := by
    refine eq_univ_of_forall fun w => mem_iUnion.2 ?_
    obtain ⟨-, hN, hN'⟩ := hZ w w.2
    obtain ⟨htV, l, hlK, hlw⟩ := hspec w hN
    obtain ⟨htV', l', hlK', hlw'⟩ := hspec' w hN'
    obtain ⟨-, k', hk', hk'w⟩ := horb w (hNO hN)
    obtain ⟨g, -, hg⟩ := c.eq_of_smul _ htV _ htV' (l'⁻¹ * (k' * l))
      (mul_mem (inv_mem hlK') (mul_mem hk' hlK))
      (by rw [mul_smul, mul_smul, hlw, hk'w, ← hlw', inv_smul_smul])
    exact ⟨g, hg⟩
  have : BaireSpace Z := hZo.baireSpace
  have : Nonempty Z := ⟨⟨w₀, hwZ⟩⟩
  obtain ⟨g, ⟨w, hwZ'⟩, hw⟩ := nonempty_interior_of_iUnion_of_closed hcl hcov
  obtain ⟨hne', hN, hN'⟩ := hZ w hwZ'
  have hnhds : (c.param ∘ t') =ᶠ[𝓝 w] (fun z => c.param (c.rep g z)) ∘ t := by
    have h1 := (hZo.isOpenMap_subtype_val _ isOpen_interior).mem_nhds (mem_image_of_mem _ hw)
    exact eventually_of_mem h1 fun z ⟨z', hz', hzz⟩ => hzz ▸ congrArg c.param
      (interior_subset (s := {w : Z | c.rep g (t w) = t' w}) hz').symm
  have htw : MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, B) t w :=
    (hts.contMDiffAt (hNo.mem_nhds hN)).mdifferentiableAt (by simp)
  have hcomp : ∀ r : B → M, MDifferentiableAt 𝓘(ℝ, B) J r (t w) →
      ∀ u, Manifold.pullback 𝓘(ℝ, W) J (r ∘ t) σ w u =
        Manifold.pullback 𝓘(ℝ, B) J r σ (t w) fun i => mfderiv 𝓘(ℝ, W) 𝓘(ℝ, B) t w (u i) :=
    fun r hr u => congrArg (σ (r (t w))) (funext fun i => mfderiv_comp_apply w hr htw (u i))
  have hpar : ∀ z ∈ c.V, MDifferentiableAt 𝓘(ℝ, B) J c.param z := fun z hz =>
    (c.contMDiffOn_param.contMDiffAt (c.isOpen_V.mem_nhds hz)).mdifferentiableAt (by simp)
  refine hne' ?_
  rw [hpt w hN, hpt' w hN', pullback_apply_congr hnhds]
  refine ContinuousAlternatingMap.ext fun u => ?_
  rw [hcomp _ (hpar _ (hspec w hN).1), hcomp (fun z => c.param (c.rep g z))
    (MDifferentiableAt.comp (g := c.param) _ (hpar _ (c.rep_mem g _ (hspec w hN).1).1)
      (c.rep g : B →L[ℝ] B).mdifferentiableAt),
    OrbifoldSection.pullback_rep hσ hinv hS c g (hspec w hN).1]

end FurtherNotions.ReducedAtlas
