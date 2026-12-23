/-
The Banach Lie group of Sobolev loops acting on connections.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.Group
import Canon.Lemmas.Geometry.Manifold.LoopGroup.LieAction
import Canon.Lemmas.Geometry.Manifold.LoopGroup.Representation
import Canon.Lemmas.Lie.RepresentationImmersion

/-!
# The loop group acting on connections

Through a faithful unitary representation `ι` the Sobolev loops of class `H^s` in a compact Lie
group act smoothly on the connections of class `H^(s-1)` with values in the Lie algebra of the
image, the holonomy is conjugated by the value at zero, and the action of the loops that are one
at zero is free.

## Main results

* `LoopGauge.exists_loopAction`: the action.
-/

open Filter Function Topology SobolevCircle Set
open scoped ContDiff Manifold

noncomputable section

namespace LoopGauge

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {T : ℝ} [hT : Fact (0 < T)]
  {s : ℝ} {𝔤 : Submodule ℝ A}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] (c : LieGroup.AmbientCoordinates 𝓘(ℝ, E) G) {ι : G →* A}
  (hι : Continuous ι) (hinj : Injective ι) (hu : ∀ g, ι g ∈ unitary A)
  (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))

include hι hinj hu h𝔤

/-- **The action.** -/
theorem exists_loopAction (hs : 1 / 2 < s) :
    ∃ (Φ : c.sobolevLoops T hs → Vec A s)
      (ρ : c.sobolevLoops T hs → Vec 𝔤 (s - 1) → Vec 𝔤 (s - 1)),
      (∀ u x, Vec.vals hs (Φ u) x = ι (c.toLoop T hs u x)) ∧
      (∀ u a, ρ u a = actLie T hs (Φ u) a) ∧
      ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) 𝓘(ℝ, Vec A s) ∞ Φ ∧
      ContMDiff (𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s).prod 𝓘(ℝ, Vec 𝔤 (s - 1)))
        𝓘(ℝ, Vec 𝔤 (s - 1)) ∞ (uncurry ρ) ∧
      (∀ a, ρ 1 a = a) ∧ (∀ u v a, ρ (u * v) a = ρ u (ρ v a)) ∧
      (∀ u a, transport T hs (Vec.map 𝔤.subtypeL (ρ u a)) T =
        ι (c.toLoop T hs u 0) * transport T hs (Vec.map 𝔤.subtypeL a) T *
          star (ι (c.toLoop T hs u 0))) ∧
      ∀ u a, c.toLoop T hs u 0 = 1 → ρ u a = a → u = 1 := by
  obtain ⟨Φ₀, Ψ₀, hΦ₀, -, hΦ, -⟩ := c.exists_toVec T hs (LieGroup.contMDiff_rep hι) hinj
    (LieGroup.injective_mfderiv_rep hι hinj)
  let Φ : c.sobolevLoops T hs → Vec A s := fun u => Φ₀ u.1
  have hv : ∀ u x, Vec.vals hs (Φ u) x = ι (c.toLoop T hs u x) := fun u x => (hΦ u).2 x
  have hr : ∀ u (x : AddCircle T), Vec.vals hs (Φ u) x ∈ range ι := fun u x => ⟨_, (hv u x).symm⟩
  have hΦs : ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) 𝓘(ℝ, Vec A s) ∞ Φ :=
    hΦ₀.contMDiff.comp (Manifold.contMDiff_slice_val (c.sliceData T hs))
  have hone : Φ 1 = Vec.const T 1 := Vec.ext_vals (T := T) hs fun x => by
    rw [hv, Vec.vals_const, show c.toLoop T hs 1 x = 1 from c.toLoop_constLoop T hs 1 x, map_one]
  have hmul : ∀ u v, Φ (u * v) = Vec.bilin (mulMap A) hs (abs_self_le hs) (Φ u) (Φ v) :=
    fun u v => Vec.ext_vals (T := T) hs fun x => by
      rw [vals_mul, hv, hv, hv, ← map_mul]
      exact congrArg ι (c.toLoop_mulLoop T hs u v x)
  let J := 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s)
  let K := 𝓘(ℝ, Vec 𝔤 (s - 1))
  have hpair : ContMDiff (J.prod K) 𝓘(ℝ, Vec A s × Vec 𝔤 (s - 1)) ∞
      fun p : c.sobolevLoops T hs × Vec 𝔤 (s - 1) => (Φ p.1, p.2) :=
    ContMDiff.prodMk_space (hΦs.comp (contMDiff_fst (I := J) (J := K)))
      (contMDiff_snd (I := J) (J := K))
  obtain ⟨F, hF, hFe⟩ : ∃ F : Vec A s × Vec 𝔤 (s - 1) → Vec 𝔤 (s - 1),
      ContMDiff 𝓘(ℝ, Vec A s × Vec 𝔤 (s - 1)) K ∞ F ∧ ∀ p, F p = actLie T hs p.1 p.2 :=
    ⟨_, (contDiff_actLie (T := T) hs).contMDiff, fun _ => rfl⟩
  have hρ : ContMDiff (J.prod K) K ∞ (uncurry fun u a => actLie T hs (Φ u) a) :=
    (hF.comp hpair).congr fun p => by rw [comp_apply, hFe, uncurry]
  refine ⟨Φ, fun u a => actLie T hs (Φ u) a, hv, fun _ _ => rfl, hΦs, hρ, fun a => ?_,
    fun u v a => ?_, fun u a => ?_, fun u a h0 h => ?_⟩
  · dsimp only
    rw [hone, actLie_one]
  · dsimp only
    rw [hmul, actLie_mul hι hinj hu h𝔤 _ (hr v)]
  · dsimp only
    rw [transport_actLie_period hι hinj hu h𝔤 (hr u), hv]
  · have h' : Φ u = Vec.const T 1 := by
      refine eq_one_of_act_eq (T := T) (hs := hs) (fun x => ?_) (by rw [hv, h0, map_one])
        (map_star_subtype hu h𝔤 a) ?_
      · rw [hv]
        exact hu _
      · rw [← map_subtype_actLie hι hinj hu h𝔤 (hr u)]
        exact congrArg _ h
    refine c.ext_toLoop T hs fun x => hinj ?_
    rw [← hv u, h', ← hone, hv 1]

end LoopGauge
