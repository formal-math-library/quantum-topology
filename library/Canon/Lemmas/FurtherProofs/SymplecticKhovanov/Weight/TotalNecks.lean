/-
Structures on the total space of the discs with poles, with necks.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckedFibres
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckPlanes
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalRegular

/-!
# Necks on the total space

Let a structure on the total space be sheared only over the beginning and the end of the motion.
Then it may be changed at two points of the edges of the bigon, where the fibres become those of two
necks.  If the necks do not move the planes far out and at one point between the edges, then this is
a structure on the total space again.

## Main results

* `SeidelSmith.NeckData.IsTamed.mono`: necks that are trivial off a larger set.
* `SymplecticKhovanov.IsTotalStructure.neckedStructure`: the structure with necks.
-/

open Set HeegaardFloer EmbeddedKahler Function FloerAnalysis SeidelSmith
open Manifold (IsChartExtension)
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

namespace SeidelSmith

variable {d : ℕ} {M E : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : M → E}
  {K K' : Set M}

/-- Families that are the complex structure off a set are so off a larger set. -/
theorem IsTamedFamily.mono {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    (hJ : IsTamedFamily ι K J) (h : K ⊆ K') : IsTamedFamily ι K' J :=
  ⟨hJ.contDiffOn, fun r => (hJ.isTamedStructure r).mono h⟩

/-- Necks that are trivial off a set are so off a larger set. -/
theorem NeckData.IsTamed.mono {D : NeckData d M} (hD : D.IsTamed ι K) (h : K ⊆ K') :
    D.IsTamed ι K' :=
  { hD with
    cutoff_eq_zero := fun x hx => hD.cutoff_eq_zero x fun hx' => hx (h hx')
    velocity_eq_zero := fun x hx => hD.velocity_eq_zero x fun hx' => hx (h hx')
    isTamedFamily := hD.isTamedFamily.mono h }

end SeidelSmith

namespace SymplecticKhovanov

variable {d N : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [Nonempty M] {j : M → X} {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ι : M → E} {s R ρ : ℝ}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))}
  {O : Set ((X × (Fin N → ℂ)) × PlanePair)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}

/-- **A structure on the total space with necks.** -/
theorem IsTotalStructure.neckedStructure [FiniteDimensional ℂ E] [T2Space X]
    {hj : IsChartExtension (Fin d → ℂ) j} (hA : IsTotalStructure hj ι s R ρ J O A) (hs : 0 < s)
    (hι : IsKahlerEmbedding (d := d) ι)
    (hX : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (hO : ∀ p ∈ O, bend p.2 ∉ Icc (1 / 4 : ℝ) (3 / 4))
    (hJi : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), J t = complexStructurePath (d := d + N) _) {R' ρ' : ℝ}
    (hR : R ≤ R') (hρ : ρ ≤ ρ') {D : Bool → NeckData (d + N) (M × (Fin N → ℂ))}
    {B : Set (M × (Fin N → ℂ))} (hB : B ⊆ planeBox N ι R' ρ')
    (hD : ∀ b, (D b).IsTamed (planesEmbedding s N ι) B)
    (hDi : ∀ b t, ∀ x ∈ Icc (0 : ℝ) (2 / 3),
      (D b).family t x = complexStructurePath (d := d + N) _ x)
    {a r : ℝ} (hDp : ∀ b t, CoversPlanes (stillPlane ρ') ((D b).fibres a r b t))
    (hDv : ∀ b p k, p.2 k ∈ stillPlane ρ' →
      ((joinEquiv d N).symm ((D b).velocity p)).2 k = 0)
    (ha : 0 < a) (hr : 0 < r) (hr' : r ≤ 1 / 16) :
    IsTotalStructure hj ι s R' ρ' (neckedFamily J D a r)
      (O ∪ shearRegion {x | ∃ b, extend (Prod.map j id) (D b).velocity 0 x ≠ 0})
      (neckedStructure (isChartExtension_prodMap hj) J D a r A) := by
  have hκ := isKahlerEmbedding_planesEmbedding (N := N) hs hι
  have hj' := isChartExtension_prodMap (n := N) (B := Fin N → ℂ) hj
  set C : Set (M × (Fin N → ℂ)) := {x | ‖ι x‖ ≤ R'} ×ˢ univ
  have hJC : IsTamedFamily (planesEmbedding s N ι) C J := hA.isTamedFamily.mono
    (prod_mono (fun x hx => hx.trans hR) subset_rfl)
  have hN (b : Bool) : (D b).IsTamed (planesEmbedding s N ι) C :=
    (hD b).mono fun q hq => ⟨(hB hq).1, mem_univ _⟩
  have hρ' : stillPlane ρ' ⊆ stillPlane ρ :=
    union_subset_union_right _ fun ζ hζ => hρ.trans_lt hζ
  have hJp (t : ℝ) : CoversPlanes (stillPlane ρ') (J t) := fun t' ht' p k hk =>
    hA.coversPlanes t t' ht' p k (hρ' hk)
  have hbox : planeBox N ι R ρ ⊆ planeBox N ι R' ρ' := fun q hq =>
    ⟨hq.1.trans hR, fun k => (hq.2 k).trans hρ⟩
  refine ⟨isTamedFamily_neckedFamily hN hr hr' hJi hκ hJC ha,
    fun t => ((hJp t).insertFamily (hDp false t)).insertFamily (hDp true t),
    (hA.isSuspension.neckedStructure hj' hκ ?_ (isClosed_prodMap_image
      hj.isOpenEmbedding.continuous ⟨hι.1.isEmbedding, hι.2.1⟩) hJC hJi hO hN ha hr hr').1, ?_, ?_,
    fun k => isHolomorphicFunction_neckedStructure hj
      (hA.isHolomorphicFunction_of_subset isOpen_stillPlane hρ' k) hJp hDp fun b p => hDv b p k,
    fun t ht p hp => neckedStructure_of_mem hj' hA.isSuspension hO hJi hN
      (fun b c x hx => hDi b c x ⟨by linarith [hx.1], by linarith [hx.2]⟩) ha hr hr' ht hp⟩
  · rw [complexStructurePath_prod]
    exact isAlmostComplexPath_prodPath hX ComplexStructurePath.isAlmostComplexPath_smul_I
  · rintro p (hp | hp)
    · exact image_mono hbox (hA.mem_planeBox p hp)
    · exact image_mono hB (mem_image_of_mem_shearRegion hj' hD hp)
  · rintro p (hp | hp)
    · exact hA.notMem_restRegion p hp
    · exact hp.2

end SymplecticKhovanov
