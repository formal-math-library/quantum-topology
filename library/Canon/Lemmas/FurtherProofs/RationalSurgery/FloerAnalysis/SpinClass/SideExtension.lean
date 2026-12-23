/-
The transition factor of two gradient-like fields over a handlebody.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.BandRects
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.SideComparison
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.SideTurns
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.SourceDisc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Compactness.Paracompact

/-!
# The transition factor over one handlebody

Let two gradient-like fields have one handlebody, one level and the same lower circles.  Small
discs of the level about a point off the circles and about one point on each circle are chosen in
given open sets.  Off the discs the factor between a lift of the second field and a lift of the
first transported along segments is the restriction of a function without zeros of the handlebody
times an exponential, as it turns zero times along both edges of the bands about the circles.

## Main results

* `FloerAnalysis.SpinClass.exists_pairwise_separated`
* `FloerAnalysis.SpinClass.LowerFlow.exists_factor_extension`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function PoleDegree EulerVect

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery

/-- Finitely many disjoint compact sets have disjoint open neighbourhoods off a further one. -/
theorem exists_pairwise_separated {X : Type*} [TopologicalSpace X] [T2Space X] {ι : Type*}
    [Finite ι] {C : ι → Set X} {D : Set X} (hC : ∀ i, IsCompact (C i)) (hD : IsCompact D)
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) (hCD : ∀ i, Disjoint (C i) D) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, C i ⊆ V i) ∧ (∀ i, Disjoint (V i) D) ∧
      Pairwise fun i j => Disjoint (V i) (V j) := by
  have hS : ∀ i, IsCompact (D ∪ ⋃ j : {j // j ≠ i}, C j) := fun i =>
    hD.union (isCompact_iUnion fun j : {j // j ≠ i} => hC j.1)
  choose V W hV hW hCV hSW hVW using fun i => SeparatedNhds.of_isCompact_isCompact (hC i) (hS i)
    (disjoint_union_right.2 ⟨hCD i, disjoint_iUnion_right.2 fun j => hd j.2.symm⟩)
  refine ⟨fun i => V i ∩ ⋂ j : {j // j ≠ i}, W j,
    fun i => (hV i).inter (isOpen_iInter_of_finite fun j => hW j),
    fun i => subset_inter (hCV i) (subset_iInter fun j q hq =>
      hSW j (Or.inr (mem_iUnion.2 ⟨⟨i, j.2.symm⟩, hq⟩))),
    fun i => disjoint_left.2 fun q hq hqD =>
      disjoint_left.1 (hVW i) hq.1 (hSW i (Or.inl hqD)),
    fun i j hij => disjoint_left.2 fun q hqi hqj =>
      disjoint_left.1 (hVW j) hqj.1 (mem_iInter.1 hqi.2 ⟨j, hij.symm⟩)⟩

/-- The points of the family: the base point and the points of the circles. -/
def basePoints {M : Type*} {g : ℕ} (z : M) (p : Fin g → M) : Option (Fin g) → M :=
  fun j => j.elim z p

namespace LowerFlow

open _root_.FloerAnalysis.SpinClass.LowerFlow

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {g : ℕ} {w w' : ∀ q : M, TangentSpace (𝓡 3) q}
  (F : LowerFlow w g) (F' : LowerFlow w' g)
  (L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ)

omit [CompactSpace M] in
/-- The segments between the fields have no zero on the level. -/
theorem segmentAt_ne_zero (hb : F.below = F'.below) (hl : F.level = F'.level)
    (hLi : ∀ q, Injective (L q)) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {q : M} (hq : q ∈ F.level) :
    segmentAt τ (L q (w q)) (L q (w' q)) ≠ 0 := fun e => by
  rw [segmentAt, ← map_smul, ← map_smul, ← map_add] at e
  have e' := hLi q (e.trans (map_zero _).symm)
  have h := congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f q) e'
  rw [map_add, map_smul, map_smul, map_zero] at h
  have hA := F.increasing_level F' hb hl hq
  have hB := F'.increasing q (F'.ne_zero_of_level (hl.le hq))
  have h' : (1 - τ) * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f q (w q)) +
      τ * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f q (w' q)) = 0 := h
  generalize (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f q (w q)) = A at h' hA
  generalize (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f q (w' q)) = B at h' hB
  rcases hτ.1.eq_or_lt with h0 | h0
  · rw [← h0] at h'
    nlinarith
  · nlinarith [mul_pos h0 hB, mul_nonneg (sub_nonneg.2 hτ.2) hA.le]

/-- **One side.**  Discs about the points and compact sets off their trajectories such that, off
the discs, the factor extends over the handlebody up to an exponential. -/
theorem exists_factor_extension (hb : F.below = F'.below) (hl : F.level = F'.level)
    (hci : ∀ i, F.circle i = F'.circle i) (hC : ∀ i, IsCompact (F.circle i))
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    {z : M} (hz : z ∈ F.level) (hzc : ∀ i, z ∉ F.circle i) {p : Fin g → M}
    (hp : ∀ i, p i ∈ F.circle i) {U : Option (Fin g) → Set M} (hU : ∀ j, IsOpen (U j))
    (hzU : ∀ j, basePoints z p j ∈ U j) :
    ∃ (O D : Option (Fin g) → Set M) (K K' : Set M),
      (∀ j, basePoints z p j ∈ O j ∧ O j ⊆ D j ∧ D j ⊆ F.level ∩ U j ∧ IsCompact (D j) ∧
        (∃ V, IsOpen V ∧ O j = V ∩ F.level) ∧ IsPreconnected (D j \ O j) ∧
        (D j \ O j).Nonempty ∧ ∀ f : M → ℂ, ContinuousOn f (D j) → (∀ q ∈ D j, f q ≠ 0) →
          ∃ l : M → ℂ, ContinuousOn l (D j) ∧ ∀ q ∈ D j, Complex.exp (l q) = f q) ∧
      Pairwise (fun j k => Disjoint (D j) (D k)) ∧
      (IsCompact K ∧ ∀ q ∈ K, w q ≠ 0 ∧ (q ∈ F.crossing → ∀ j, F.exit q ≠ basePoints z p j)) ∧
      (IsCompact K' ∧ ∀ q ∈ K', w' q ≠ 0 ∧ (q ∈ F'.crossing → ∀ j, F'.exit q ≠ basePoints z p j)) ∧
      ∀ (n n' : M → ℝ × ℂ), (∀ q ∈ K ∪ F.level \ ⋃ j, O j, n q = L q (w q)) →
        (∀ q ∈ K' ∪ F.level \ ⋃ j, O j, n' q = L q (w' q)) →
        ∀ (s s' : M → ℂ × ℂ), ContinuousOn s F.below →
          (∀ q ∈ F.below, IsSpinor (n q) (s q) ∧ s q ≠ 0) → ContinuousOn s' F.below →
          (∀ q ∈ F.below, IsSpinor (n' q) (s' q) ∧ s' q ≠ 0) →
          ∀ S : ℝ × M → ℂ × ℂ, ContinuousOn S (Icc 0 1 ×ˢ (F.level \ ⋃ j, O j)) →
            (∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ F.level \ ⋃ j, O j,
              IsSpinor (segmentAt τ (L q (w q)) (L q (w' q))) (S (τ, q)) ∧ S (τ, q) ≠ 0) →
            (∀ q ∈ F.level \ ⋃ j, O j, S (0, q) = s q) →
            ∃ A h : M → ℂ, ContinuousOn A F.below ∧ (∀ q ∈ F.below, A q ≠ 0) ∧
              ContinuousOn h (F.level \ ⋃ j, O j) ∧ ∀ q ∈ F.level \ ⋃ j, O j,
                spinorFactor (s' q) (S (1, q)) = A q * Complex.exp (h q) := by
  classical
  have hne : ∀ i, (F.circle i).Nonempty := fun i => ⟨_, hp i⟩
  have hcd : Pairwise fun i j => Disjoint (F.circle i) (F.circle j) := fun i j hij =>
    disjoint_left.2 fun q hqi hqj => hij (F.injective (tendsto_nhds_unique hqi.2 hqj.2))
  have hlim : Tendsto (fun t => F.Θ t z) atBot (𝓝 F.a₀) :=
    (F.tendsto_atBot_of_level hz).resolve_right fun ⟨i, hi⟩ => hzc i hi
  obtain ⟨O₀, D₀, hzO, hOD₀, hD₀, hD₀c, hO₀, hD₀p, hD₀n, hD₀log, hext⟩ :=
    F.exists_sourceDisc hz hlim (V := U none ∩ (⋃ i, F.circle i)ᶜ)
      ((hU none).inter (isCompact_iUnion hC).isClosed.isOpen_compl)
      ⟨hzU none, by simpa using hzc⟩
  obtain ⟨V, hV, hCV, hVD, hVd⟩ := exists_pairwise_separated hC hD₀c hcd fun i =>
    disjoint_left.2 fun q hq hqD => (hD₀ hqD).2.2 (mem_iUnion.2 ⟨i, hq⟩)
  -- the band about each circle
  have hband : ∀ i, ∃ (R ε η θ₀ : ℝ), F.IsRadius i R ∧ 0 < ε ∧ ε ≤ R / 2 ∧
      (∀ δ θ, |δ| ≤ ε → F.cyl i R (δ, θ) ∈ F.crossing) ∧
      (∀ δ θ δ' θ', |δ| ≤ ε → |δ'| ≤ ε → F.annulus i R (δ, θ) = F.annulus i R (δ', θ') →
        cylPoint R δ θ = cylPoint R δ' θ') ∧
      0 < η ∧ η < π ∧ F.band i R ε ⊆ V i ∧ F.annulus i R (0, θ₀) = p i ∧
      F.rect i R ε θ₀ η ⊆ U (some i) ∧
      ∀ δ, |δ| = ε → ∃ (K K' : Set M) (Y : ℝ → ℝ × ℂ) (m : ℤ), IsCompact K ∧ IsCompact K' ∧
        (∀ q ∈ K, q ∈ F.below ∧ w q ≠ 0 ∧ (q ∈ F.crossing → F.exit q ∈ V i \ F.circle i)) ∧
        (∀ q ∈ K', q ∈ F'.below ∧ w' q ≠ 0 ∧ (q ∈ F'.crossing → F'.exit q ∈ V i \ F.circle i)) ∧
        Continuous Y ∧ Periodic Y (2 * π) ∧
        (∀ θ (a b r : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
          Y θ ≠ r • L (F.annulus i R (δ, θ))
            (a • w (F.annulus i R (δ, θ)) + b • w' (F.annulus i R (δ, θ)))) ∧
        (∀ θ, F.annulus i R (δ, θ) ∈ K ∧ F.annulus i R (δ, θ) ∈ K') ∧
        (∀ s : M → ℂ × ℂ, ContinuousOn s K → (∀ q ∈ K, IsSpinor (L q (w q)) (s q) ∧ s q ≠ 0) →
          Winds (fun θ => normal (s (F.annulus i R (δ, θ))) (Y θ)) m) ∧
        ∀ s : M → ℂ × ℂ, ContinuousOn s K' → (∀ q ∈ K', IsSpinor (L q (w' q)) (s q) ∧ s q ≠ 0) →
          Winds (fun θ => normal (s (F.annulus i R (δ, θ))) (Y θ)) m := by
    intro i
    obtain ⟨R, hR⟩ := F.exists_isRadius i
    obtain ⟨ε₁, hε₁0, hε₁, hcr, hinj⟩ := exists_annulus hR (hC i) (hne i)
    obtain ⟨ε₂, hε₂0, hε₂, hV₂⟩ :=
      F.exists_band_subset i hε₁0 hR (hC i) (hne i) (hV i) (hCV i)
    obtain ⟨ε₀, hε₀0, hε₀, hsides⟩ := F.exists_sides F' i i L hb hl (hci i) (hC i) (hne i) hR
      hε₁0 hε₁ hcr hinj hLc hLi (hV i) (hCV i)
    obtain ⟨θ₀, hθ₀⟩ := (mem_circle_iff hR (hC i) (hne i)).1 (hp i)
    obtain ⟨r, hr, hrU⟩ := Metric.eventually_nhds_iff.1
      (((F.continuousAt_exit (hcr 0 θ₀ (by simp [hε₁0.le]))).comp (f := F.cyl i R) (x := (0, θ₀))
        (continuousAt_cyl hR (by simp [hR.1.le]))).eventually
          ((hU (some i)).mem_nhds (show F.annulus i R (0, θ₀) ∈ U (some i) from hθ₀ ▸
            hzU (some i))))
    set ε := min (min ε₀ ε₂) (r / 2)
    have hε0 : 0 < ε := lt_min (lt_min hε₀0 hε₂0) (by linarith)
    have hεle : ε ≤ ε₁ := (min_le_left _ _).trans ((min_le_right _ _).trans hε₂)
    refine ⟨R, ε, min (r / 2) 1, θ₀, hR, hε0, hεle.trans hε₁,
      fun δ θ h => hcr δ θ (h.trans hεle), fun δ θ δ' θ' h h' => hinj δ θ δ' θ' (h.trans hεle)
        (h'.trans hεle), lt_min (by linarith) one_pos, (min_le_right _ _).trans_lt
        (by linarith [Real.pi_gt_three]), ?_, hθ₀, ?_, fun δ hδ =>
      hsides δ (fun e => hε0.ne' (by rw [← hδ, e, abs_zero]))
        (hδ.le.trans ((min_le_left _ _).trans (min_le_left _ _)))⟩
    · rintro _ ⟨⟨δ, θ⟩, ⟨hδ, -⟩, rfl⟩
      exact hV₂ δ θ ((abs_le.2 hδ).trans ((min_le_left _ _).trans (min_le_right _ _)))
    · rintro _ ⟨⟨δ, θ⟩, ⟨hδ, hθ⟩, rfl⟩
      refine hrU (y := (δ, θ)) ?_
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
      refine ⟨lt_of_le_of_lt ((abs_le.2 hδ).trans (min_le_right _ _)) (by linarith),
        lt_of_le_of_lt (abs_sub_le_iff.2
          ⟨sub_le_iff_le_add'.2 (hθ.2.trans (add_le_add le_rfl (min_le_left _ _))),
          sub_le_comm.1 ((sub_le_sub le_rfl (min_le_left _ _)).trans hθ.1)⟩) (b := r / 2) ?_⟩
      linarith
  choose R ε η θ₀ hR hε0 hε hcr hinj hη0 hη hbV hθ₀ hrU hsides using hband
  choose hbc hbl hbO hb0 hpO hrO hD hedge hAc hlog using fun i =>
    exists_band_disc F i (hR i) (hε0 i) (hε i) (hcr i) (hinj i) (θ₀ := θ₀ i) (hη0 i) (hη i)
  choose hDc hDb hDp hDn hDlog using hD
  choose K K' Y m hKc hK'c hK hK' hYc hYp hYn hηK hW hW' using hsides
  have hpm : ∀ (i : Fin g) (b : Bool), |bif b then ε i else -ε i| = ε i := fun i b => by
    cases b <;> simp [abs_of_pos (hε0 i)]
  -- the discs
  set O : Option (Fin g) → Set M :=
    fun j => j.elim O₀ fun i => F.openRect i (R i) (ε i) (θ₀ i) (η i)
  set D : Option (Fin g) → Set M :=
    fun j => j.elim D₀ fun i => F.rect i (R i) (ε i) (θ₀ i) (η i)
  have hOD : ∀ j, O j ⊆ D j := fun j => j.rec hOD₀ fun i =>
    image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hDV : ∀ i, D (some i) ⊆ V i := fun i => (hDb i).trans (hbV i)
  have hDd : Pairwise fun j k => Disjoint (D j) (D k) := by
    rintro (_ | i) (_ | i') h
    · exact absurd rfl h
    · exact ((hVD i').mono_left (hDV i')).symm
    · exact (hVD i).mono_left (hDV i)
    · exact (hVd fun e => h (congrArg some e)).mono (hDV i) (hDV i')
  have hexit : ∀ {i : Fin g} {P : M}, P ∈ V i \ F.circle i → ∀ j, P ≠ basePoints z p j := by
    rintro i _ hP (_ | i') rfl
    · exact disjoint_left.1 (hVD i) hP.1 (hOD₀ hzO)
    · by_cases e : i = i'
      · exact hP.2 (e ▸ hp i)
      · exact disjoint_left.1 (hVd e) hP.1 (hCV i' (hp i'))
  refine ⟨O, D, ⋃ c : Fin g × Bool, K c.1 _ (hpm c.1 c.2), ⋃ c : Fin g × Bool,
    K' c.1 _ (hpm c.1 c.2),
    fun j => ?_, hDd, ⟨isCompact_iUnion fun c => hKc _ _ _, fun q hq => ?_⟩,
    ⟨isCompact_iUnion fun c => hK'c _ _ _, fun q hq => ?_⟩, ?_⟩
  · cases j with
    | none =>
      exact ⟨hzO, hOD₀, fun q hq => ⟨(hD₀ hq).1, (hD₀ hq).2.1⟩, hD₀c, hO₀, hD₀p, hD₀n, hD₀log⟩
    | some i =>
      exact ⟨show p i ∈ _ from hθ₀ i ▸ hpO i, hOD (some i),
        subset_inter ((hDb i).trans (hbl i)) (hrU i), hDc i, hrO i, hDp i, hDn i, hDlog i⟩
  · obtain ⟨c, hc⟩ := mem_iUnion.1 hq
    exact ⟨(hK _ _ _ q hc).2.1, fun h => hexit ((hK _ _ _ q hc).2.2 h)⟩
  · obtain ⟨c, hc⟩ := mem_iUnion.1 hq
    exact ⟨(hK' _ _ _ q hc).2.1, fun h => hexit ((hK' _ _ _ q hc).2.2 h)⟩
  intro n n' hn hn' s s' hs hsp hs' hsp' S hS hSp hS0
  set P := F.level \ ⋃ j, O j with hP
  have hPb : P ⊆ F.below := fun q hq => F.mem_below_of_level hq.1
  set μ : M → ℂ := fun q => spinorFactor (s' q) (S (1, q))
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ P, segmentAt τ (L q (w q)) (L q (w' q)) ≠ 0 :=
    fun τ hτ q hq => F.segmentAt_ne_zero F' L hb hl hLi hτ hq.1
  have hs'P : ∀ q ∈ P, IsSpinor (L q (w' q)) (s' q) ∧ s' q ≠ 0 := fun q hq =>
    hn' q (Or.inr hq) ▸ hsp' q (hPb hq)
  have hμc : ContinuousOn μ P := continuousOn_spinorFactor (hs'.mono hPb)
    (hS.comp (continuousOn_const.prodMk continuousOn_id) fun q hq => ⟨h1, hq⟩)
    fun q hq => (hs'P q hq).2
  have hμ0 : ∀ q ∈ P, μ q ≠ 0 := fun q hq e => (hSp 1 h1 q hq).2 (by
    have hb0 : L q (w' q) ≠ 0 := by simpa [segmentAt] using hseg 1 h1 q hq
    have h := (hSp 1 h1 q hq).1
    simp only [segmentAt, sub_self, zero_smul, zero_add, one_smul] at h
    rw [eq_spinorFactor hb0 (hs'P q hq).1 (hs'P q hq).2 h, show spinorFactor _ _ = 0 from e]
    simp)
  have hbP : ∀ i, F.band i (R i) (ε i) \ F.openRect i (R i) (ε i) (θ₀ i) (η i) ⊆ P := by
    rintro i q ⟨hq, hqO⟩
    refine ⟨hbl i hq, fun h => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    cases j with
    | none => exact disjoint_left.1 (hVD i) (hbV i hq) (hOD₀ hj)
    | some i' =>
      by_cases e : i = i'
      · subst e
        exact hqO hj
      · exact disjoint_left.1 (hVd e) (hbV i hq) (hDV i' (hOD (some i') hj))
  have hOopen : ∀ i, F.openRect i (R i) (ε i) (θ₀ i) (η i) ⊆ F.openBand i (R i) (ε i) := fun i =>
    image_mono (Set.prod_mono le_rfl (subset_univ _))
  -- the factor turns zero times along the edges
  have hturn : ∀ i δ, |δ| = ε i → Winds (fun θ => μ (F.annulus i (R i) (δ, θ))) 0 := by
    intro i δ hδ
    obtain ⟨b, rfl⟩ : ∃ b : Bool, (bif b then ε i else -ε i) = δ := by
      rcases abs_choice δ with h | h <;> rw [h] at hδ
      exacts [⟨true, hδ.symm⟩, ⟨false, by simp only [cond_false]; linarith⟩]
    set δ := bif b then ε i else -ε i with hδdef
    have hηP : ∀ θ, F.annulus i (R i) (δ, θ) ∈ P := fun θ =>
      hbP i ⟨(hedge i δ hδ θ).1, fun h => (hedge i δ hδ θ).2 (hOopen i h)⟩
    have hKb : K i δ (hpm i b) ⊆ F.below := fun q hq => (hK _ _ _ q hq).1
    have hK'b : K' i δ (hpm i b) ⊆ F.below := fun q hq => hb.ge (hK' _ _ _ q hq).1
    refine winds_factor_zero (a := fun q => L q (w q)) (b := fun q => L q (w' q)) hseg
      (hAc i δ hδ.le) (fun θ => by simpa using F.annulus_add_int i δ θ (1 : ℤ)) hηP
      (hYc i δ (hpm i b)) (hYp i δ (hpm i b)) (fun θ τ hτ r => ?_) hS hSp (hs'.mono hPb) hs'P
      (m := m i δ (hpm i b)) ?_ (hW' i δ (hpm i b) s' (hs'.mono hK'b) fun q hq => ?_)
    · have := hYn i δ (hpm i b) θ (1 - τ) τ r (by linarith [hτ.2]) hτ.1 (by ring)
      rw [map_add, map_smul, map_smul] at this
      exact this
    · have h := hW i δ (hpm i b) s (hs.mono hKb) fun q hq =>
        hn q (Or.inl (mem_iUnion.2 ⟨(i, b), hq⟩)) ▸ hsp q (hKb hq)
      simpa only [hS0 _ (hηP _)] using h
    · exact hn' q (Or.inl (mem_iUnion.2 ⟨(i, b), hq⟩)) ▸ hsp' q (hK'b hq)
  -- a logarithm on the bands
  choose hl₀ hlc hle using fun i => hlog i μ (hμc.mono (hbP i)) (fun q hq => hμ0 q (hbP i hq))
    (hturn i)
  set X : Fin g → Set M := fun i => F.band i (R i) (ε i) \ F.openRect i (R i) (ε i) (θ₀ i) (η i)
  have hXcl : ∀ i, IsClosed (X i) := fun i => by
    obtain ⟨W, hW, e⟩ := hrO i
    rw [show X i = F.band i (R i) (ε i) \ W from Set.ext fun q =>
      ⟨fun h => ⟨h.1, fun hW' => h.2 (e ▸ ⟨hW', hbl i h.1⟩)⟩,
        fun h => ⟨h.1, fun hO => h.2 (e ▸ hO : q ∈ W ∩ F.level).1⟩⟩]
    exact (hbc i).isClosed.sdiff hW
  let H₀ : M → ℂ := fun q => if h : ∃ i, q ∈ V i then hl₀ h.choose q else 0
  have hH₀ : ∀ i, ∀ q ∈ X i, H₀ q = hl₀ i q := fun i q hq => by
    have h : ∃ i', q ∈ V i' := ⟨i, hbV i hq.1⟩
    simp only [H₀, dif_pos h]
    rw [not_ne_iff.1 fun hne => disjoint_left.1 (hVd hne) h.choose_spec (hbV i hq.1)]
  obtain ⟨H, hH, hHe⟩ := exists_continuous_eqOn (isClosed_iUnion_of_finite hXcl)
    ((locallyFinite_of_finite X).continuousOn_iUnion hXcl fun i => (hlc i).congr (hH₀ i))
  have hHμ : ∀ i, ∀ q ∈ X i, Complex.exp (H q) = μ q := fun i q hq => by
    rw [hHe (mem_iUnion.2 ⟨i, hq⟩), hH₀ i q hq, hle i q hq]
  choose W hWo hWe using hbO
  let q₁ : M → ℂ := fun q => if q ∈ ⋃ i, W i then 1 else μ q / Complex.exp (H q)
  have hWband : ∀ i, ∀ q ∈ F.level, q ∈ W i → q ∈ F.openBand i (R i) (ε i) := fun i q hq hqW =>
    hWe i ▸ ⟨hqW, hq⟩
  have hbW : ∀ i, F.openBand i (R i) (ε i) ⊆ W i := fun i q hq => (hWe i ▸ hq : q ∈ W i ∩ F.level).1
  have hoP : ∀ q ∈ F.level \ O₀, q ∉ ⋃ i, W i → q ∈ P := fun q hq hqW =>
    ⟨hq.1, fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      cases j with
      | none => exact hq.2 hj
      | some i => exact hqW (mem_iUnion.2 ⟨i, hbW i (hOopen i hj)⟩)⟩
  have hq₁ : ContinuousOn q₁ (F.level \ O₀) := by
    have hcl : IsClosed (F.level \ O₀) := by
      obtain ⟨W₀, hW₀, e⟩ := hO₀
      rw [e, show F.level \ (W₀ ∩ F.level) = F.level \ W₀ by ext q; simp]
      exact F.isClosed_level.sdiff hW₀
    refine (ContinuousOn.union_of_isClosed (t := ⋃ i, F.band i (R i) (ε i)) ?_ ?_
      (hcl.sdiff (isOpen_iUnion hWo)) (isClosed_iUnion_of_finite fun i => (hbc i).isClosed)).mono
      (fun q hq => (em (q ∈ ⋃ i, W i)).elim (fun h => ?_) fun h => Or.inl ⟨hq, h⟩)
    · refine ((hμc.mono fun q hq => hoP q hq.1 hq.2).div
        (Complex.continuous_exp.comp hH).continuousOn fun q _ => Complex.exp_ne_zero _).congr
        fun q hq => if_neg hq.2
    · refine (locallyFinite_of_finite _).continuousOn_iUnion (fun i => (hbc i).isClosed) fun i => ?_
      refine (continuousOn_const (c := (1 : ℂ))).congr fun q hq => ?_
      show (if q ∈ ⋃ i, W i then 1 else _) = 1
      split_ifs with hqW
      · rfl
      · rw [hHμ i q ⟨hq, fun hqO => hqW (mem_iUnion.2 ⟨i, hbW i (hOopen i hqO)⟩)⟩,
          div_self (hμ0 q (hbP i ⟨hq, fun hqO => hqW (mem_iUnion.2 ⟨i, hbW i (hOopen i hqO)⟩)⟩))]
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact Or.inr (mem_iUnion.2 ⟨i, image_mono (Set.prod_mono Ioo_subset_Icc_self le_rfl)
        (hWband i q hq.1 hi)⟩)
  have hq₁0 : ∀ q ∈ F.level \ O₀, q₁ q ≠ 0 := fun q hq => by
    show (if q ∈ ⋃ i, W i then (1 : ℂ) else _) ≠ 0
    split_ifs with h
    exacts [one_ne_zero, div_ne_zero (hμ0 q (hoP q hq h)) (Complex.exp_ne_zero _)]
  obtain ⟨A, hA, hA0, hAq⟩ := hext q₁ (⋃ i, W i) (isOpen_iUnion hWo) (fun i q hq => by
      obtain ⟨θ, rfl⟩ := (mem_circle_iff (hR i) (hC i) (hne i)).1 hq
      exact mem_iUnion.2 ⟨i, hbW i (hb0 i θ)⟩)
    hq₁ hq₁0 fun q hq => if_pos hq.2
  refine ⟨A, H, hA, hA0, hH.continuousOn, fun q hq => ?_⟩
  have hq₀ : q ∈ F.level \ O₀ := ⟨hq.1, fun h => hq.2 (mem_iUnion.2 ⟨none, h⟩)⟩
  rw [hAq q hq₀]
  show μ q = (if q ∈ ⋃ i, W i then 1 else _) * _
  split_ifs with h
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rw [one_mul, hHμ i q ⟨image_mono (Set.prod_mono Ioo_subset_Icc_self le_rfl)
      (hWband i q hq.1 hi), fun hO => hq.2 (mem_iUnion.2 ⟨some i, hO⟩)⟩]
  · rw [div_mul_cancel₀ _ (Complex.exp_ne_zero _)]

end LowerFlow

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
