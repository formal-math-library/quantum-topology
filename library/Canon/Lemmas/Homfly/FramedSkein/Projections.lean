import Canon.Lemmas.Homfly.FramedSkein.Union
import Canon.Lemmas.Skein.OrientedBandIsotopy
import Canon.Lemmas.Skein.Projections
import Canon.Lemmas.Skein.TrivialKnot

/-!
# The relations of the framed HOMFLYPT skein under maps that are embeddings on a compact subset

Each of the three relations of the framed HOMFLYPT skein of a 3-manifold takes place in a compact
proper subset: every smooth map that is injective and preserves orientation on a set containing it
carries the relation along.

## Main results

* `Homfly.IsFramedSkeinTriple.exists_isCompact`: skein triples.
* `Skein.IsFramingTwistAt.exists_isCompact`: twists of the framing.
* `Homfly.FramedSkein.exists_isCompact`: trivial circles.
-/

open Set Function
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

namespace Skein

/-- Twists of the framing of one component take place in a compact proper subset. -/
theorem IsFramingTwistAt.exists_isCompact [T2Space M] [T2Space M'] [CompleteSpace E]
    (hE : Module.finrank ℝ E = 3) {n : ℕ} {b : Fin n → ℝ × ℝ → M} {k : Fin n} {a : ℝ × ℝ → M}
    (h : IsFramingTwistAt o b k a) :
    ∃ C : Set M, IsCompact C ∧ C ≠ univ ∧ bandSet b ⊆ C ∧ bandSet (update b k a) ⊆ C ∧
      ∀ {g : M → M'} {V : Set M}, ContMDiff I I' ∞ g → C ⊆ V → InjOn g V →
        (∀ y ∈ V, o.PreservesAt o' g y) →
          IsFramingTwistAt o' (fun i p => g (b i p)) k fun p => g (a p) := by
  obtain ⟨hb, hb', ⟨ρ, hρ, hcore⟩, L, L', hL, hL', h⟩ := h
  obtain ⟨C, hC, hCne, hLC, hLC', h⟩ := h.exists_isCompact (o' := o') hE
  rw [hL] at hLC
  rw [hL'] at hLC'
  refine ⟨C, hC, hCne, hLC, hLC', fun {g V} hg hCV hV hgo => ?_⟩
  have h1 := hb.comp_of_preservesAt hg hV hgo (hLC.trans hCV)
  have h2 := hb'.comp_of_preservesAt hg hV hgo (hLC'.trans hCV)
  have h3 : (fun i p => g (update b k a i p)) = update (fun i p => g (b i p)) k fun p => g (a p) :=
    (update_comp_left g b k a).symm
  refine ⟨h1, h3 ▸ h2, ⟨ρ, hρ, fun s => congrArg g (hcore s)⟩, ⟨_, _, _, h1, rfl⟩,
    ⟨_, _, _, h2, rfl⟩, rfl, congrArg bandSet h3, h hg hCV hV hgo _ _ ?_ ?_⟩
  · rw [hL]
    exact bandSet_comp _ _
  · rw [hL']
    exact bandSet_comp _ _

end Skein

namespace Homfly

open Skein

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] in
/-- Running along is kept by every map. -/
theorem RunsAlong.comp {n m : ℕ} {U : Set M} {b : Fin n → ℝ × ℝ → M} {b' : Fin m → ℝ × ℝ → M}
    (h : RunsAlong U b b') (g : M → M') :
    RunsAlong (g '' U) (fun i p => g (b i p)) fun i p => g (b' i p) := by
  intro i s hs
  obtain ⟨j, ε, ρ, hε, hρ, he⟩ := h i s fun hmem => hs (mem_image_of_mem g hmem)
  exact ⟨j, ε, ρ, hε, hρ, fun u hu => congrArg g (he u hu)⟩

/-- Skein triples take place in a compact proper subset. -/
theorem IsFramedSkeinTriple.exists_isCompact [T2Space M] [T2Space M'] [CompleteSpace E]
    (hE : Module.finrank ℝ E = 3) {n m : ℕ} {bp bm : Fin n → ℝ × ℝ → M} {bz : Fin m → ℝ × ℝ → M}
    (h : IsFramedSkeinTriple o bp bm bz) :
    ∃ C : Set M, IsCompact C ∧ C ≠ univ ∧ bandSet bp ⊆ C ∧ bandSet bm ⊆ C ∧ bandSet bz ⊆ C ∧
      ∀ {g : M → M'} {V : Set M}, ContMDiff I I' ∞ g → C ⊆ V → InjOn g V →
        (∀ y ∈ V, o.PreservesAt o' g y) → IsFramedSkeinTriple o' (fun i p => g (bp i p))
          (fun i p => g (bm i p)) fun i p => g (bz i p) := by
  obtain ⟨φ, hφ, hp, hm, hz, ⟨i, t₀, u, e, hu, he, hwin⟩, ⟨i', t₀', u', e', hu', he', hwin'⟩,
    hinter, hout, hzin, hzout, hr, hr'⟩ := h
  obtain ⟨c, Q, hc, hco, hcid, hQ, hcQ, hQD⟩ := hφ.exists_compress
  let Lp : FramedLink I M := ⟨_, n, bp, hp, rfl⟩
  let Lm : FramedLink I M := ⟨_, n, bm, hm, rfl⟩
  let Lz : FramedLink I M := ⟨_, m, bz, hz, rfl⟩
  obtain ⟨hDc, hDi⟩ := FramedLink.isClosed_union_interior_union hE Lm Lz
  refine ⟨φ '' Q ∪ (bandSet bp ∪ (bandSet bm ∪ bandSet bz)), (hQ.image hφ.1.continuous).union
    (Lp.isCompact_coe.union (Lm.isCompact_coe.union Lz.isCompact_coe)),
    hQD _ (Lp.isClosed_coe.union hDc) ?_, fun y hy => .inr (.inl hy),
    fun y hy => .inr (.inr (.inl hy)), fun y hy => .inr (.inr (.inr hy)),
    fun {g V} hg hCV hV hgo => ?_⟩
  · exact (interior_union_isClosed_of_interior_empty Lp.isClosed_coe hDi).trans (Lp.interior_coe hE)
  have hpV : bandSet bp ⊆ V := fun y hy => hCV (.inr (.inl hy))
  have hmV : bandSet bm ⊆ V := fun y hy => hCV (.inr (.inr (.inl hy)))
  have hzV : bandSet bz ⊆ V := fun y hy => hCV (.inr (.inr (.inr hy)))
  have hBQ : standardBall ⊆ Q := fun x hx => hcid x hx ▸ hcQ x
  have hBV : φ '' standardBall ⊆ V := fun y hy => hCV (.inl (image_mono hBQ hy))
  have hψ : EqOn (fun x => φ (c x)) φ standardBall := fun x hx => congrArg φ (hcid x hx)
  have hB : (fun x => g (φ (c x))) '' standardBall = g '' (φ '' standardBall) :=
    image_comp_eq_of_eqOn g hψ subset_rfl
  refine ⟨fun x => g (φ (c x)), hφ.comp_of_preservesAt hc hco hcid hg hV hgo
      fun x => hCV (.inl ⟨c x, hcQ x, rfl⟩), hp.comp_of_preservesAt hg hV hgo hpV,
    hm.comp_of_preservesAt hg hV hgo hmV, hz.comp_of_preservesAt hg hV hgo hzV,
    ⟨i, t₀, u, e, hu, he, fun t ht s hs => ?_⟩, ⟨i', t₀', u', e', hu', he', fun t ht s hs => ?_⟩,
    ?_, fun k s t ht hn => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hwin t ht s hs
    exact ⟨congrArg g (h1.trans (hψ (overStrip_mem_standardBall ⟨ht, hs⟩)).symm),
      congrArg g (h2.trans (hψ (oppositeUnderStrip_mem_standardBall ht hs)).symm)⟩
  · obtain ⟨h1, h2⟩ := hwin' t ht s hs
    exact ⟨congrArg g (h1.trans (hψ (underStrip_mem_standardBall ⟨ht, hs⟩)).symm),
      congrArg g (h2.trans (hψ (oppositeOverStrip_mem_standardBall ht hs)).symm)⟩
  · rw [bandSet_comp]
    exact image_inter_image_comp_of_injOn hV hψ hpV hBV hinter
  · exact congrArg g (hout k s t ht fun hmem => hn (hB ▸ mem_image_of_mem g hmem))
  · rw [bandSet_comp]
    exact image_inter_image_comp_of_injOn hV hψ hzV hBV hzin
  · rw [bandSet_comp, bandSet_comp]
    exact image_diff_image_comp_of_injOn hV hψ hzV hpV hBV hzout
  · rw [hB]
    exact hr.comp g
  · rw [hB]
    exact hr'.comp g

/-- A trivial circle and the link beside it lie in a compact proper subset. -/
theorem FramedSkein.exists_isCompact [T2Space M] [T2Space M'] [CompleteSpace E]
    (hE : Module.finrank ℝ E = 3) {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ)
    (hd : Disjoint (φ '' standardBall) (bandSet b)) {R : Type*} [CommRing R] (a z δ : R) :
    ∃ C : Set M, IsCompact C ∧ C ≠ univ ∧ bandSet b ⊆ C ∧
      bandSet (Fin.append b (circleBand φ)) ⊆ C ∧
      ∀ {g : M → M'} {V : Set M}, ContMDiff I I' ∞ g → C ⊆ V → InjOn g V →
        (∀ y ∈ V, o.PreservesAt o' g y) → ∀ (hg : IsBandFamily I' fun i p => g (b i p))
          (hg' : IsBandFamily I' fun i p => g (Fin.append b (circleBand φ) i p)),
            mk o' a z δ _ hg' = δ • mk o' a z δ _ hg := by
  obtain ⟨c, Q, hc, hco, hcid, hQ, hcQ, hQD⟩ := hφ.exists_compress
  let L : FramedLink I M := ⟨_, n, b, hb, rfl⟩
  have hBQ : φ '' standardBall ⊆ φ '' Q := image_mono fun x hx => hcid x hx ▸ hcQ x
  refine ⟨φ '' Q ∪ bandSet b, (hQ.image hφ.1.continuous).union L.isCompact_coe,
    hQD _ L.isClosed_coe (L.interior_coe hE), subset_union_right, ?_,
    fun {g V} hgs hCV hV hgo hg hg' => ?_⟩
  · rw [bandSet_append]
    exact union_subset subset_union_right
      ((bandSet_circleBand_subset φ).trans (hBQ.trans subset_union_left))
  have hψ := hφ.comp_of_preservesAt hc hco hcid hgs hV hgo fun x => hCV (.inl ⟨c x, hcQ x, rfl⟩)
  have e (ψ : EuclideanSpace ℝ (Fin 3) → M') : circleBand ψ = fun _ p => ψ (tiltedBand 0 p) := by
    funext i p
    simp [circleBand, tiltedBand, flatRing]
  have hd' : Disjoint ((fun x => g (φ (c x))) '' standardBall) (bandSet fun i p => g (b i p)) := by
    rw [bandSet_comp, image_comp_eq_of_eqOn g (fun x hx => congrArg φ (hcid x hx)) subset_rfl]
    exact hd.image hV (hBQ.trans (subset_union_left.trans hCV)) (subset_union_right.trans hCV)
  have hX := hg.append (e _ ▸ SkeinModule.isBandFamily_comp_tiltedBand hψ 0)
    (hd'.symm.mono_right (bandSet_circleBand_subset _))
  rw [← mk_circle hg hX hψ hd']
  refine mk_congr _ _ _ _ (Quotient.sound (OrientedFramedLink.isotopic_of_eqOn_strip _ _
    fun i s t ht => ?_))
  induction i using Fin.addCases with
  | left i => simp
  | right i =>
    rw [Fin.append_right, Fin.append_right]
    exact congrArg (fun x => g (φ x)) (hcid (flatRing (2 * Real.pi * s, t))
      (by simpa [tiltedBand, flatRing] using tiltedBand_mem_standardBall 0 ht))

end Homfly
