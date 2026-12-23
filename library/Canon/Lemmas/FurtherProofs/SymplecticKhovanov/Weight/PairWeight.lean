/-
The weight of a resolution and lines in the product of a fibre with planes.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Conjugation
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.FreeWeight
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.GenericDots
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleDots
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.RowSigns
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalEnds
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalRegular
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TurningDots

/-!
# The weight of a pair

A structure on the total space is given necks, so that for all structures near it the ends of a
segment are free.  Regular structures are dense there, so the pair has a weight.

## Main results

* `SymplecticKhovanov.IsPoleTarget.exists_isWeight_of_eventually`: the weight from free ends.
* `SymplecticKhovanov.IsPoleTarget.exists_isWeight`: **the weight of a pair**.
-/

open EmbeddedKahler Filter FurtherTheory.SymplecticKhovanov FloerAnalysis Function HeegaardFloer
open MeasureTheory FurtherProofs.SeidelSmith SeidelSmith Set
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.TR (IsRegularDisc)
open Manifold (IsChartExtension)
open Manifold.IsChartExtension (restrictPath)
open scoped ContDiff Manifold Topology

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

namespace SymplecticKhovanov

variable {m N : ℕ} {M P X : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * (m + 1)) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (2 * (m + 1)) → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin (2 * (m + 1)) → ℂ) ω M]
  [TopologicalSpace P] [ChartedSpace (Fin (2 * (m + 1)) → ℂ) P]
  [IsManifold 𝓘(ℝ, Fin (2 * (m + 1)) → ℂ) ∞ P] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * (m + 1)) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (2 * (m + 1)) → ℂ) ∞ X]
  [IsManifold 𝓘(ℂ, Fin (2 * (m + 1)) → ℂ) ω X] [T2Space X] [SecondCountableTopology X] [Nonempty M]
  {ι : M → Slice (m + 1)} {κ : P → Slice (m + 1)} {j : M → X} {i : P → X}

/-- **The weight of a pair** in the product of a fibre with planes, if the ends of a segment are
free for all structures on the total space near a given one. -/
theorem IsPoleTarget.exists_isWeight_of_eventually (F : Type*) [Field F] (h : IsPoleTarget ι κ j i)
    {μ : Fin (2 * (m + 1)) → ℂ} (hμ : Injective μ) {hι : IsKahlerEmbedding (d := 2 * (m + 1)) ι}
    (hκ : IsKahlerEmbedding (d := 2 * (m + 1)) κ) (hY : range ι = fibre (m + 1) μ)
    (hZ : range κ = poleSet (m + 1) (fibrePolynomial μ)) {s R R₁ ρ : ℝ} {hs : 0 < s} {L₀ : Set M}
    {V : Set (M × (Fin N → ℂ))} {deg : M × (Fin N → ℂ) → ℤ}
    (hP : IsShiftedPair hs hι (fibreVolume (m + 1)) L₀ V deg) (hR₁ : R₁ ≤ R)
    (hR : ∀ x ∈ L₀, ‖ι x‖ < R₁) (hVR : ∀ p ∈ V, ‖ι p.1‖ ≤ R)
    {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin (2 * (m + 1) + N) → ℂ) (M × (Fin N → ℂ))}
    {O U : Set ((X × (Fin N → ℂ)) × PlanePair)}
    (hU : U = startRegion N ι j R₁ (ρ + 1) (1 / 4) (1 / 8) (1 / 4))
    {B : EndomorphismPath 𝓘(ℝ, Fin (2 * (m + 1) + N + (1 + 1)) → ℂ)
      ((X × (Fin N → ℂ)) × PlanePair)}
    (hB : IsTotalStructure h.isChartExtension ι s R ρ J O B) (hρ : 5 ≤ ρ)
    {A : EndomorphismPath 𝓘(ℝ, Fin (2 * (m + 1) + N) → ℂ) (M × (Fin N → ℂ))} (hJ0 : J 0 = A)
    (hJ1 : J 1 = A) (hA : IsRegularFor A (L₀ ×ˢ antidiagonal N) V) {r : X → Fin 2 → Fin (m + 1) → ℂ}
    (hr : IsFirstRow ι κ j i r) (hv : ∀ k a b, ContMDiff 𝓘(ℝ, Fin (2 * (m + 1)) → ℂ) 𝓘(ℝ, ℂ) ∞
      fun x => rootValue μ (ι x) k a b) {S : Fin (2 * (m + 1)) → Set ℂ} (hS : ∀ q, ∀ᵐ c, c ∈ S q)
    {l : Bool → ℝ} {φ τ : ℝ} (hl0 : 0 < l false) (hl0' : l false < 1 / 2) (hl1' : 1 / 2 < l true)
    (hl1 : l true < 1) (hτ : 0 < τ)
    (hτl : ∀ x ∈ Icc (l false) (l true), (x + τ * Complex.I : ℂ) ∈ middleStrip)
    {β : Bool → ℂ} {W : Bool → Set (M × (Fin N → ℂ))}
    (hW : ∀ b, ∀ p : (X × (Fin N → ℂ)) × PlanePair, p.1 ∈ Prod.map j id '' W b →
      0 < (coeffResultant (r p.1.1) / β b).re) {c₀ : Fin (2 * (m + 1)) → ℂ}
    (hfree : ∀ᶠ q in 𝓝[shearedOff (fun ζ => (isChartExtension_prodMap (B := Fin N → ℂ)
        h.isChartExtension).extendPath (J (bend ζ))) (O ∪ U) U B] B ×ˢ (𝓝 (φ, τ) ×ˢ 𝓝 c₀),
      HasFreeEnds q.1 (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
        (movingSet (fun _ => id) (Prod.map j id '' V))
        (extend (Prod.map (Prod.map j id) id) (suspendedDegree fun _ => deg) 0)
        {p | ∃ m, (q.2.2, m) ∈ dotSet hv N ∧ Prod.map (Prod.map j id) id m = p}
        {p | p.1 ∈ range i \ j '' {x | ‖ι x‖ ≤ R}} ((1 + q.2.1.1 * Complex.I : ℂ) •
          fun p => extend i (fun z => poleFunction (m + 1) (κ z)) 0 p.1)
        (fun b => Prod.map j id '' W b) l q.2.1.2)
    {I : (Fin N → Bool) → Type*} {e : (Σ s, I s) ≃ ↥((L₀ ×ˢ antidiagonal N) ∩ V)}
    (he : ∀ x, vertexOf (e x).1 = x.1) :
    ∃ c : Fin (2 * (m + 1)) → ℂ, (∀ q, c q ∈ S q) ∧
      ∃ (o o' : CoherentOrientation ({A} : Set (EndomorphismPath 𝓘(ℝ, Fin (2 * (m + 1) + N) → ℂ)
        (M × (Fin N → ℂ)))) (L₀ ×ˢ antidiagonal N) V) (φ b : _) (w : F), w ≠ 0 ∧
          IsWeight e (fun p => deg p) (signedDifferential F o A) (signedDifferential F o' A)
            (fun q => ((lineCondition _ (hv q)).overPlanes N).dot F o A (c q))
            (fun q => ((lineCondition _ (hv q)).overPlanes N).dot F o' A (c q)) φ b w := by
  have hn : m + 1 ≠ 0 := m.succ_ne_zero
  have hj := h.isChartExtension
  have hXc := h.isAlmostComplexPath_complexStructurePath hι hκ
  have hSv (q x) : rootValue μ (ι x) q ∈ singularMatrices :=
    rootValue_mem hμ (hY ▸ mem_range_self x) q
  have hconj (q) (x : M) (T : Matrix (Fin 2) (Fin 2) ℂ) : ∃ w : Fin (2 * (m + 1)) → ℂ, ∀ a b,
      derivAt (E := Fin (2 * (m + 1)) → ℂ) (fun x => rootValue μ (ι x) q a b) x w =
        (T * rootValue μ (ι x) q - rootValue μ (ι x) q * T) a b :=
    (exists_derivAt_rootValue_eq (by omega) hι hμ hY x T).imp fun w hw => hw q
  subst hU
  -- the structures that are changed over the start region
  let 𝒞 := shearedOff
    (fun ζ => (isChartExtension_prodMap (B := Fin N → ℂ) hj).extendPath (J (bend ζ)))
      (O ∪ startRegion N ι j R₁ (ρ + 1) (1 / 4) (1 / 8) (1 / 4))
        (startRegion N ι j R₁ (ρ + 1) (1 / 4) (1 / 8) (1 / 4)) B
  have hB𝒞 : B ∈ 𝒞 := ⟨hB.isSuspension.mono subset_union_left, fun _ _ _ _ => rfl⟩
  have : Nonempty 𝒞 := ⟨_, hB𝒞⟩
  have : BaireSpace 𝒞 := baireSpace_shearedOff
  obtain ⟨pB, hpB, p₁, hp₁, key⟩ := eventually_prod_iff.1 hfree
  obtain ⟨pτ, hpτ, pc, hpc, key'⟩ := eventually_prod_iff.1 hp₁
  have hres {Q : 𝒞 → Prop} (h1 : ∃ G : Set 𝒞, IsGδ G ∧ Dense G ∧ ∀ B ∈ G, Q B) :
      ∀ᶠ B in residual 𝒞, Q B :=
    let ⟨_, hG, hGd, hGQ⟩ := h1
    mem_of_superset (residual_of_dense_Gδ hG hGd) hGQ
  have h1 := (hres (h.exists_isGδ_dense_isTotalStructure hκ hB hP hρ hR₁ hR
    subset_union_right)).mono fun B' hB' => And.intro hB' (hB'.1.isComparison hP hXc (by linarith)
      (fun x hx => (hR x hx).le.trans hR₁) hVR (hJ0 ▸ hA) (hJ1 ▸ hA) hB'.2)
  have hρ' : ∀ x y u, IsDiscBetween (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
      (movingSet (fun _ => id) (Prod.map j id '' V)) B x y u →
        ∀ t k, ‖(stripForm u (1, t)).1.2 k‖ < ρ + 1 := fun x y u hu t k => by
    rw [← StripPath.stripArc_eq_stripForm u t ⟨1, right_mem_Icc.2 zero_le_one⟩]
    exact (hB.norm_plane_le hP hρ hu _ k).trans_lt (lt_add_one ρ)
  -- the slopes
  obtain ⟨B₁, hB₁⟩ := (dense_of_mem_residual h1).nonempty
  have hreg (q) := h.ae_exists_isGδ_dense_isRegularValue hι hκ hP.isStraightPair hP.isCompact
    hP.isClosed hP.exists_isCompact hP.finite_inter (J := fun ζ => J (bend ζ))
      (fun ζ => hB.isTamedPath_family hP _) subset_union_right hR hρ' (by norm_num) (by norm_num)
        (by norm_num) (H := (lineCondition _ (hv q)).overPlanes N)
          (fun p hp => surjective_form_lineCondition (hv q) (hSv q) (hconj q) hp) B₁.2 hB₁.2
  obtain ⟨c, hcp, hc⟩ := mem_closure_iff_nhds.1 (Measure.dense_of_ae (ae_all_iff.2 fun q =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin (2 * (m + 1)) => (volume : Measure ℂ)) q).ae
      ((hS q).and (hreg q))) c₀) _ hpc
  simp only [Function.eval] at hc
  have h2 (q) := hres (hc q).2
  -- the dots
  have hH (q) (p) (hp : p ∈ (totalDot (hv q) hj N (c q)).fibre 0) (z : ℂ) :
      ∃ v ∈ verticalVectors (2 * (m + 1) + N) (1 + 1),
        (totalDot (hv q) hj N (c q)).form p v = z := by
    obtain ⟨w, hw⟩ := exists_form_totalDot_eq (hv q) hj (hSv q) (hconj q) hp z
    exact ⟨_, congrArg Prod.snd ((joinEquiv _ _).symm_apply_apply (w, 0)), hw⟩
  have h3 := hres (h.exists_isGδ_dense_hasSimpleHits hn hκ hr hμ hY hB hP hρ hR₁ hR
    subset_union_right hH)
  have hcentre {I : Type} [Fintype I] {Q : I → PointCondition (2 * (m + 1) + N + (1 + 1))
      ((X × (Fin N → ℂ)) × PlanePair)} (hQ : ∀ p, (∀ a, p ∈ (Q a).fibre 0) → ∀ z : I → ℂ,
        ∃ v ∈ verticalVectors (2 * (m + 1) + N) (1 + 1), ∀ a, (Q a).form p v = z a) :=
    hres (h.exists_isGδ_dense_areRegularAt hι hκ hP.isStraightPair hP.isCompact hP.isClosed
      hP.exists_isCompact hP.finite_inter (J := fun ζ => J (bend ζ))
        (fun ζ => hB.isTamedPath_family hP _) subset_union_right hR hρ' (by norm_num)
          (by norm_num) hQ)
  have h4 (q) := hcentre (Q := fun _ : Unit => totalDot (hv q) hj N (c q))
    fun p hp z => (hH q p (hp ()) (z ())).imp fun v hv => ⟨hv.1, fun _ => hv.2⟩
  choose G hG hG' using fun q => hr.exists_conditions_totalDot (N := N) (c := c q) (hv q) hj h hκ hμ
    hY hZ (hSv q)
  have h5 (q k) := hcentre (hG q k)
  -- a generic structure
  obtain ⟨B', hB', h1, h2, h3, h4, h5⟩ := mem_closure_iff_nhds.1 (dense_of_mem_residual (h1.and
    ((eventually_countable_forall.2 h2).and (h3.and ((eventually_countable_forall.2 h4).and
      (eventually_countable_forall.2 fun q => eventually_countable_forall.2 (h5 q)))))) ⟨_, hB𝒞⟩) _
        (preimage_coe_mem_nhds_subtype.2 hpB)
  have h6 := hpτ.mono fun z hz => key hB' (key' hz hcp)
  have h7 := h.exists_isWeight_of_hasFreeEnds (G := G) F hμ hκ hY hZ hP h1.1.1 (by linarith) h1.2
    h1.1.2 hJ0 hJ1 hr hv h2 (fun q x y w hw hw' hwH =>
      (h4 q x y w hw hw' fun _ => hwH).isRegularAt ()) hG' h5 h3.1 h3.2 hl0 hl0' hl1' hl1 hτ hτl hW
        h6 he
  exact ⟨c, fun q => (hc q).1, h7⟩

/-- **The weight of a pair** in the product of a fibre with planes. -/
theorem IsPoleTarget.exists_isWeight (F : Type*) [Field F] (h : IsPoleTarget ι κ j i)
    {μ : Fin (2 * (m + 1)) → ℂ} (hμ : Injective μ) {hι : IsKahlerEmbedding (d := 2 * (m + 1)) ι}
    (hκ : IsKahlerEmbedding (d := 2 * (m + 1)) κ) (hY : range ι = fibre (m + 1) μ)
    (hZ : range κ = poleSet (m + 1) (fibrePolynomial μ)) {s R : ℝ} {hs : 0 < s} {L₀ : Set M}
    {V : Set (M × (Fin N → ℂ))} {deg : M × (Fin N → ℂ) → ℤ}
    (hP : IsShiftedPair hs hι (fibreVolume (m + 1)) L₀ V deg) {r₁ : ℝ}
    (hV : IsEvenLagrangian (range ι) (fibreVolume (m + 1)) (planesEmbedding s N ι '' V) 1 r₁)
    (hL : IsEvenLagrangian (range ι) (fibreVolume (m + 1))
      (planesEmbedding s N ι '' (L₀ ×ˢ antidiagonal N)) Complex.I r₁)
    (hR : ∀ x ∈ L₀, ‖ι x‖ < R) (hVR : ∀ p ∈ V, ‖ι p.1‖ ≤ R)
    {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin (2 * (m + 1) + N) → ℂ) (M × (Fin N → ℂ))}
    (hJ : IsTamedFamily (planesEmbedding s N ι) ({x | ‖ι x‖ ≤ R} ×ˢ univ) J)
    (hJp : ∀ t, CoversPlanes univ (J t))
    (hJi : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), J t = complexStructurePath (d := 2 * (m + 1) + N) _)
    {A : EndomorphismPath 𝓘(ℝ, Fin (2 * (m + 1) + N) → ℂ) (M × (Fin N → ℂ))} (hJ0 : J 0 = A)
    (hJ1 : J 1 = A) (hA : IsRegularFor A (L₀ ×ˢ antidiagonal N) V)
    (hv : ∀ k a b, ContMDiff 𝓘(ℝ, Fin (2 * (m + 1)) → ℂ) 𝓘(ℝ, ℂ) ∞ fun x =>
      rootValue μ (ι x) k a b)
    {S : Fin (2 * (m + 1)) → Set ℂ} (hS : ∀ q, ∀ᵐ c, c ∈ S q) {I : (Fin N → Bool) → Type*}
    {e : (Σ s, I s) ≃ ↥((L₀ ×ˢ antidiagonal N) ∩ V)} (he : ∀ x, vertexOf (e x).1 = x.1) :
    ∃ c : Fin (2 * (m + 1)) → ℂ, (∀ q, c q ∈ S q) ∧
      ∃ (o o' : CoherentOrientation ({A} : Set (EndomorphismPath 𝓘(ℝ, Fin (2 * (m + 1) + N) → ℂ)
        (M × (Fin N → ℂ)))) (L₀ ×ˢ antidiagonal N) V) (φ b : _) (w : F), w ≠ 0 ∧
          IsWeight e (fun p => deg p) (signedDifferential F o A) (signedDifferential F o' A)
            (fun q => ((lineCondition _ (hv q)).overPlanes N).dot F o A (c q))
            (fun q => ((lineCondition _ (hv q)).overPlanes N).dot F o' A (c q)) φ b w := by
  have hn : m + 1 ≠ 0 := m.succ_ne_zero
  have hj := h.isChartExtension
  have hXc := h.isAlmostComplexPath_complexStructurePath hι hκ
  have hSv (q x) : rootValue μ (ι x) q ∈ singularMatrices :=
    rootValue_mem hμ (hY ▸ mem_range_self x) q
  obtain ⟨ρr, hρr⟩ := h.exists_isFirstRow hι hκ
  have hconj (q) (x : M) (T : Matrix (Fin 2) (Fin 2) ℂ) : ∃ w : Fin (2 * (m + 1)) → ℂ, ∀ a b,
      derivAt (E := Fin (2 * (m + 1)) → ℂ) (fun x => rootValue μ (ι x) q a b) x w =
        (T * rootValue μ (ι x) q - rootValue μ (ι x) q * T) a b :=
    (exists_derivAt_rootValue_eq (by omega) hι hμ hY x T).imp fun w hw => hw q
  -- a regular structure without necks
  obtain ⟨c₀, A₁, hA₁, hC₁, hc₀⟩ := h.exists_isTotalStructure_turningLine hι hκ
    (isTotalStructure_shearedPath hj hXc ⟨hι.1.isEmbedding, hι.2.1⟩ hJ hJp hJi) hP le_rfl hR hVR
      (hJ0 ▸ hA) (hJ1 ▸ hA) hv hSv hconj
  -- necks
  obtain ⟨q₀, hq₀, key⟩ := h.exists_hasFreeEnds hn hμ hκ hY hZ hA₁ (by norm_num) (by
    rintro p (hp | hp) h1
    exacts [hp, hp.2.2.2.not_ge h1.1]) hJi hP hV hL hC₁ (isClosed_dotSet (N := N) hv hSv)
      (t₀ := c₀) (c := fun _ => 0) (fun p => Iff.rfl)
        (fun q => isClosed_fibre_turningLine _ fun p => hSv q p.1) hc₀
  choose β hβ W hW hWβ using fun b => hρr.exists_nhds_re_pos (B := PlanePair) hn
    hj.isOpenEmbedding.continuous hY (hq₀ b)
  obtain ⟨R', ρ', a, r, φ, τ, l, D, O', hRR', hρ', hl0, hl0', hl1', hl1, hτ, hτl, hJ', hA', key⟩ :=
    key W hW
  exact h.exists_isWeight_of_eventually F hμ hκ hY hZ hP hRR' hR
    (fun p hp => (hVR p hp).trans hRR') rfl hA' (by linarith) ((hJ' 0 (by norm_num)).trans hJ0)
      ((hJ' 1 (by norm_num)).trans hJ1) hA hρr hv hS hl0 hl0' hl1' hl1 hτ hτl hWβ
        (key {x | ‖ι x‖ ≤ R'} _) he

end SymplecticKhovanov
