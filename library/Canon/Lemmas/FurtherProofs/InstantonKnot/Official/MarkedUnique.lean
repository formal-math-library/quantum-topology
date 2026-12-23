/-
A marked bundle over a three-manifold is determined by the class of the curve modulo two.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.Isomorphism
import Canon.Lemmas.Supplements.BifoldSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.DeterminantOne
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PairFrame

/-!
# Marked bundles whose curves are homologous modulo two are isomorphic

Let two bundles with structure group `SO(3)` over a three-manifold have lifts to `SU(2)` off closed
curves, with monodromy `-1` around them, and let the curves differ by one that bounds modulo
two.  The homomorphisms from one lift to the other, twisted by the double cover of this curve, are
the multiples of isomorphisms, and form a vector bundle of rank four, which extends over the curves.
A section without zeros gives an isomorphism of the bundles.  It extends to the lifts if the curves
are the same.  In this case there is such a section in dimension four too, if no component of the
manifold is compact.

## Main results

* `Supplements.exists_isBundleIso_of_isMarking`: the isomorphism for one submanifold, in dimension
  at most three and over open manifolds of dimension four.
* `FurtherProofs.InstantonKnot.Official.exists_isBundleIso_of_boundsModTwo`: the isomorphism for
  homologous curves.
* `FurtherProofs.InstantonKnot.Official.exists_isBundleIso_of_isMarking`: the isomorphism.
* `FurtherProofs.InstantonKnot.Official.exists_isBundleIso_of_isTransverseCurve`: its case for the
  curves of instanton knot homology.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Module InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open FarTopology.Excision.ParallelFrame

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {A : BifoldAtlas n I M (∅ : Set M)}
  {P Q : BifoldBundle A} {R R' w w' : Set M} {L : SpinLift P R} {K : SpinLift Q R'} {a : Anchor L}
  {b : Anchor K} {ε : M → M → ℤˣ} {σ σ' : ChartSection A} {D D' : M → ℍ[ℝ] → ℍ[ℝ]} {m : M}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace IsPairFrame

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Pairs of frames are injective. -/
theorem injective (h : IsPairFrame ε a b σ (σ.baseSet \ w) D) (hm : m ∈ σ.baseSet \ w) :
    Function.Injective (D m) := fun p q e => by
  obtain ⟨N, -, hmN, s, c, d, -, hc, hd, hD⟩ := h m hm
  rw [hD m ⟨hm, hmN⟩, hD m ⟨hm, hmN⟩] at e
  have hs : realSign (s m) ≠ 0 := left_ne_zero_of_mul_eq_one (realSign_mul_self _)
  replace e := smul_right_injective ℍ[ℝ] hs e
  have hc1 := unit_mul_star (hc.1 m ⟨hm, hmN⟩).1
  have hd1 := unit_mul_star (hd.1 m ⟨hm, hmN⟩).1
  have key : ∀ q : ℍ[ℝ], star (d m) * (d m * q * star (c m)) * c m = q := fun q => by
    rw [mul_assoc (d m), ← mul_assoc (star (d m)), hd1.2, one_mul, mul_assoc, hc1.2, mul_one]
  rw [← key p, e, key]

/-- **Changes of pairs of frames** off the curves. -/
theorem exists_change_of_notMem (h : IsPairFrame ε a b σ (σ.baseSet \ w) D)
    (h' : IsPairFrame ε a b σ' (σ'.baseSet \ w) D') (hw : IsClosed w) (hR : wᶜ ⊆ R)
    (hR' : wᶜ ⊆ R') (hm : m ∈ σ.baseSet) (hm' : m ∈ σ'.baseSet) (hmw : m ∉ w) :
    ∃ (N : Set M) (α β : M → ℍ[ℝ]), IsOpen N ∧ m ∈ N ∧ N ⊆ (σ.baseSet ∩ σ'.baseSet) \ w ∧
      ContinuousOn α N ∧ ContinuousOn β N ∧
        (∀ z ∈ N, LiftsRotation (α z) (cocycle P σ σ' z) ∧
          LiftsRotation (β z) (cocycle Q σ σ' z)) ∧
            ∀ z ∈ N, ∀ q, D z (β z * q * star (α z)) = D' z q := by
  obtain ⟨N₁, hN₁, hmN₁, s, c, d, hs, hc, hd, hD⟩ := h m ⟨hm, hmw⟩
  obtain ⟨N₂, hN₂, hmN₂, s', c', d', hs', hc', hd', hD'⟩ := h' m ⟨hm', hmw⟩
  obtain ⟨V, hV, hVo, hmV⟩ := eventually_nhds_iff.1 ((hs.mono
    (singleton_subset_iff.2 ⟨⟨hm, hmw⟩, hmN₁⟩)).eventually_mul_eq (hs'.mono
      (singleton_subset_iff.2 ⟨⟨hm', hmw⟩, hmN₂⟩)) rfl)
  set e := realSign (s m * s' m)
  set N := N₁ ∩ N₂ ∩ ((σ.baseSet ∩ σ'.baseSet) \ w) ∩ V
  have h1 : N ⊆ σ.baseSet \ w ∩ N₁ := fun z hz => ⟨⟨hz.1.2.1.1, hz.1.2.2⟩, hz.1.1.1⟩
  have h2 : N ⊆ σ'.baseSet \ w ∩ N₂ := fun z hz => ⟨⟨hz.1.2.1.2, hz.1.2.2⟩, hz.1.1.2⟩
  have hq := (hc.mono h1).quotient (hc'.mono h2) (fun z hz => hR hz.1.2.2) (fun z hz => hz.1.2.1.1)
    fun z hz => hz.1.2.1.2
  have hq' := (hd.mono h1).quotient (hd'.mono h2) (fun z hz => hR' hz.1.2.2)
    (fun z hz => hz.1.2.1.1) fun z hz => hz.1.2.1.2
  refine ⟨N, fun z => star (c z) * c' z, fun z => e • (star (d z) * d' z),
    ((hN₁.inter hN₂).inter ((σ.isOpen_baseSet.inter σ'.isOpen_baseSet).sdiff hw)).inter hVo,
    ⟨⟨⟨hmN₁, hmN₂⟩, ⟨hm, hm'⟩, hmw⟩, hmV⟩, inter_subset_left.trans inter_subset_right, hq.2,
    hq'.2.const_smul e, fun z hz => ⟨hq.1 z hz, liftsRotation_smul (hq'.1 z hz) _⟩,
    fun z hz q => ?_⟩
  have hc1 := (unit_mul_star (hc.1 z (h1 hz)).1).1
  have hd1 := (unit_mul_star (hd.1 z (h1 hz)).1).1
  have h3 : realSign (s z) * e = realSign (s' z) := by
    rw [← realSign_mul, ← hV z hz.2, ← mul_assoc, Int.units_mul_self, one_mul]
  rw [hD z (h1 hz), hD' z (h2 hz), star_mul, star_star, ← h3]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  calc d z * (star (d z) * d' z * q * (star (c' z) * c z)) * star (c z)
      = d z * star (d z) * d' z * q * star (c' z) * (c z * star (c z)) := by
        simp only [mul_assoc]
    _ = d' z * q * star (c' z) := by rw [hc1, hd1, one_mul, mul_one]

/-- **Changes of pairs of frames** extend over the curves. -/
theorem exists_change (h : IsPairFrame ε a b σ (σ.baseSet \ w) D)
    (h' : IsPairFrame ε a b σ' (σ'.baseSet \ w) D') (hw : IsClosed w) (hs : IsLocallyStraight w F)
    (hR : wᶜ ⊆ R) (hR' : wᶜ ⊆ R') (hm : m ∈ σ.baseSet) (hm' : m ∈ σ'.baseSet) :
    ∃ (N : Set M) (α β : M → ℍ[ℝ]), IsOpen N ∧ m ∈ N ∧ N ⊆ σ.baseSet ∩ σ'.baseSet ∧
      ContinuousOn α N ∧ ContinuousOn β N ∧
        (∀ z ∈ N, LiftsRotation (α z) (cocycle P σ σ' z) ∧
          LiftsRotation (β z) (cocycle Q σ σ' z)) ∧
            ∀ z ∈ N \ w, ∀ q, D z (β z * q * star (α z)) = D' z q := by
  by_cases hmw : m ∈ w
  swap
  · obtain ⟨N, α, β, hN, hmN, hNs, hα, hβ, hl, hD⟩ :=
      h.exists_change_of_notMem h' hw hR hR' hm hm' hmw
    exact ⟨N, α, β, hN, hmN, hNs.trans sdiff_subset, hα, hβ, hl, fun z hz => hD z hz.1⟩
  have hO := σ.isOpen_baseSet.inter σ'.isOpen_baseSet
  obtain ⟨N₁, α, hN₁, hmN₁, hN₁O, hα, hαl⟩ := exists_continuousOn_lifts hO (f := cocycle P σ σ')
    (fun z hz => (contMDiffAt_cocycle hz.1 hz.2).continuousAt.continuousWithinAt)
    (fun z hz => isRotation_cocycle hz.1 hz.2) ⟨hm, hm'⟩
  obtain ⟨N₂, β, hN₂, hmN₂, -, hβ, hβl⟩ := exists_continuousOn_lifts hO (f := cocycle Q σ σ')
    (fun z hz => (contMDiffAt_cocycle hz.1 hz.2).continuousAt.continuousWithinAt)
    (fun z hz => isRotation_cocycle hz.1 hz.2) ⟨hm, hm'⟩
  obtain ⟨N, hN, hNs, hpre, y₀, hy₀⟩ :=
    exists_isPreconnected_sdiff hs hmw ((hN₁.inter hN₂).mem_nhds ⟨hmN₁, hmN₂⟩)
  -- near each point off the curve the change is the chosen one up to a sign
  have hloc : ∀ z ∈ N \ w, ∃ (V : Set M) (ε : M → ℝ), IsOpen V ∧ z ∈ V ∧
      ContinuousOn ε (V ∩ N) ∧ ∀ y ∈ V ∩ N, (ε y = 1 ∨ ε y = -1) ∧
        ∀ q, D y (ε y • (β y * q * star (α y))) = D' y q := fun z hz => by
    have hzO := hN₁O (hNs hz.1).1
    obtain ⟨V, α', β', hV, hzV, -, hα', hβ', hl', hD⟩ :=
      h.exists_change_of_notMem h' hw hR hR' hzO.1 hzO.2 hz.2
    obtain ⟨ε, h1, h2, h3⟩ := exists_sign_of_lifts (S := V ∩ N)
      (hα.mono fun y hy => (hNs hy.2).1) (hα'.mono inter_subset_left)
      (fun y hy => hαl y (hNs hy.2).1) fun y hy => (hl' y hy.1).1
    obtain ⟨δ, k1, k2, k3⟩ := exists_sign_of_lifts (S := V ∩ N)
      (hβ.mono fun y hy => (hNs hy.2).2) (hβ'.mono inter_subset_left)
      (fun y hy => hβl y (hNs hy.2).2) fun y hy => (hl' y hy.1).2
    refine ⟨V, fun y => δ y * ε y, hV, hzV, k1.mul h1, fun y hy => ⟨?_, fun q => ?_⟩⟩
    · rcases h2 y hy with e | e <;> rcases k2 y hy with e' | e' <;> simp [e, e']
    · rw [← hD y hy.1 q, h3 y hy, k3 y hy, Quaternion.star_smul, smul_mul_assoc, smul_mul_assoc,
        mul_smul_comm, smul_smul]
  have hex : ∀ y, ∃ e : ℝ, y ∈ N \ w →
      (e = 1 ∨ e = -1) ∧ ∀ q, D y (e • (β y * q * star (α y))) = D' y q := fun y => by
    by_cases hy : y ∈ N \ w
    · obtain ⟨V, ε, -, hyV, -, h1⟩ := hloc y hy
      exact ⟨ε y, fun _ => h1 y ⟨hyV, hy.1⟩⟩
    · exact ⟨1, fun h => absurd h hy⟩
  choose e he using hex
  have hc : ContinuousOn e (N \ w) := fun z hz => by
    obtain ⟨V, ε, hV, hzV, h1, h2⟩ := hloc z hz
    have heq : ∀ y ∈ V ∩ N, y ∉ w → e y = ε y := fun y hy hyw => by
      have hb := hN₁O (hNs hy.2).1
      have h3 := h.injective ⟨hb.1, hyw⟩ (((he y ⟨hy.2, hyw⟩).2 1).trans ((h2 y hy).2 1).symm)
      refine smul_left_injective ℝ (norm_ne_zero_iff.1 ?_) h3
      rw [mul_one, norm_mul, norm_star, (hαl y (hNs hy.2).1).1, (hβl y (hNs hy.2).2).1]
      norm_num
    refine (continuousWithinAt_inter (hV.mem_nhds hzV)).1 (((h1.mono (t := N \ w ∩ V) fun y hy =>
      ⟨hy.2, hy.1.1⟩) z ⟨hz, hzV⟩).congr (fun y hy => heq y ⟨hy.2, hy.1.1⟩ hy.1.2)
        (heq z ⟨hzV, hz.1⟩ hz.2))
  have hconst : ∀ y ∈ N \ w, e y = e y₀ := fun y hy =>
    sign_eq_of_isPreconnected hpre hc (fun z hz => (he z hz).1) hy hy₀
  refine ⟨interior N, α, fun y => e y₀ • β y, isOpen_interior, mem_interior_iff_mem_nhds.2 hN,
    fun y hy => hN₁O (hNs (interior_subset hy)).1, hα.mono fun y hy => (hNs (interior_subset hy)).1,
    (continuousOn_const (c := e y₀)).smul (hβ.mono fun y hy => (hNs (interior_subset hy)).2),
    fun y hy => ⟨hαl y
      (hNs (interior_subset hy)).1, ?_⟩, fun y hy q => ?_⟩
  · have h1 := hβl y (hNs (interior_subset hy)).2
    rcases (he y₀ hy₀).1 with h2 | h2
    · simpa [h2] using h1
    · simpa [h2] using lifts_mul FlatModel.liftsRotation_neg_one h1
  · have hy' : y ∈ N \ w := ⟨interior_subset hy.1, hy.2⟩
    rw [smul_mul_assoc, smul_mul_assoc, ← hconst y hy']
    exact (he y hy').2 q

end IsPairFrame

/-- **Isomorphisms of lifts read in anchors.**  Quaternions over the isomorphism `τ` between the
anchors of two lifts, which are continuous when read in the pieces, extend `τ` to the lifts. -/
theorem isCompatible_of_anchors {K : SpinLift Q R} (a : Anchor L) (b : Anchor K)
    {τ : FrameZeroForm A} (hτ : P.IsBundleIso Q τ) {S : M → ℍ[ℝ]}
    (h1 : ∀ z ∈ R, LiftsRotation (S z) (Q.transition (a.piece z).1 (b.piece z).1 (a.point z)
      (b.point z) * τ (a.piece z).1 (a.point z)))
    (h2 : ∀ z ∈ R, ∀ p ρ q θ, Presents L p ρ z → Presents K q θ z → ContinuousWithinAt
      (fun y => b.turn y q (θ.toFun y) * S y * star (a.turn y p (ρ.toFun y))) R z) :
    L.IsCompatible K R τ := by
  refine ⟨fun p q x y => b.turn (A.chart p.1 x) q y * S (A.chart p.1 x) *
    star (a.turn (A.chart p.1 x) p x), fun p hp q hq x hx y hy e hm => ?_,
    fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hm => ?_,
    fun p hp q hq U ψ hψ r₀ hr₀ => ?_⟩
  · set z := A.chart p.1 x
    have hra := Anchor.isRegularPoint (a := a) hm
    have hrb := Anchor.isRegularPoint (a := b) hm
    have hrx := ((L.isOpen_piece p hp).2 x hx).1
    have hry := ((K.isOpen_piece q hq).2 y hy).1
    have ea := a.chart_point z hm
    have eb := b.chart_point z hm
    have ha := Anchor.liftsRotation_turn (a := a) hm hp hx rfl
    have hb := Anchor.liftsRotation_turn (a := b) hm hq hy e.symm
    have h := lifts_mul (lifts_mul hb (h1 z hm)) (lifts_star ha).1
    rwa [← mul_assoc, Q.transition_comp _ _ _ _ _ _ hra hrb hry (ea.trans eb.symm) (eb.trans e),
      ← Q.transition_comp _ _ _ _ _ _ hra hrx hry ea e, mul_assoc (Q.transition _ _ _ _),
      hτ.2.2 _ _ _ _ hra hrx ea, ← mul_assoc (Q.transition _ _ _ _),
      mul_assoc (Q.transition _ _ _ _ * _), (lifts_star ha).2, mul_one] at h
  · have ha := Anchor.lift_mul_turn (a := a) hm hp hp' hx hx' rfl e.symm
    have hb := Anchor.lift_mul_turn (a := b) hm hq hq' hy hy' e'.symm e''.symm
    have hl := (unit_mul_star (L.liftsRotation p hp p' hp' x hx x' hx' e).1).2
    dsimp only
    rw [← e, ← ha, ← hb, star_mul, mul_assoc, mul_assoc (star _), hl, mul_one]
    simp only [mul_assoc]
  · obtain ⟨⟨hrU, hrp⟩, hrq, hrR⟩ := hr₀
    have e₀ := hψ.2.2.2.2 r₀ hrU
    obtain ⟨ρ, hρ, -, hρr⟩ := exists_presents L hp hrp
    obtain ⟨θ, hθ, -, hθr⟩ := exists_presents K hq hrq
    have hc : ContinuousAt (A.chart p.1) r₀ := (A.continuousOn_chart p.1).continuousAt
      ((A.isOpen_domain p.1).mem_nhds (hψ.2.1 hrU))
    have hψc : ContinuousAt ψ r₀ := hψ.2.2.2.1.continuousOn.continuousAt (hψ.1.mem_nhds hrU)
    rw [e₀] at hθ
    have h3 := (h2 _ hrR p ρ q θ hρ hθ).comp hc.continuousWithinAt
      (s := {r ∈ U ∩ p.2 | ψ r ∈ q.2 ∧ A.chart p.1 r ∈ R}) fun r hr => hr.2.2
    refine h3.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hρr,
        mem_nhdsWithin_of_mem_nhds (hψc.eventually hθr)] with r hr hr1 hr2
      rw [hψ.2.2.2.2 r hr.1.1] at hr2
      simp only [Function.comp_apply, hr1.2, hr2.2]
    · have hr1 := hρr.self_of_nhds
      have hr2 := hθr.self_of_nhds
      rw [e₀] at hr2
      simp only [Function.comp_apply, hr1.2, hr2.2]

/-- A quaternion multiplied by two others from its two sides. -/
def sandwich (β α : ℍ[ℝ]) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
  LinearMap.mulRight ℝ (star α) ∘ₗ LinearMap.mulLeft ℝ β

theorem sandwich_apply (β α q : ℍ[ℝ]) : sandwich β α q = β * q * star α := rfl

attribute [local instance] starModule_quaternion_real in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Such products are smooth. -/
theorem contMDiffAt_sandwich {α β : M → ℍ[ℝ]} (hβ : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ β m)
    (hα : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ α m) (q : ℍ[ℝ]) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => sandwich (β z) (α z) q) m := by
  have h : ContDiff ℝ ∞ fun p : ℍ[ℝ] × ℍ[ℝ] => p.1 * q * star p.2 :=
    (contDiff_fst.mul contDiff_const).mul ((starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.comp contDiff_snd)
  simp only [sandwich_apply]
  exact (h.contMDiff.contMDiffAt (x := (β m, α m))).comp m (hβ.prodMk_space hα)

/-- **Bundles with pairs of frames are isomorphic.**  The isomorphism is given by quaternions `S`
over the anchors of the lifts, which are continuous up to the sheets of the double cover. -/
theorem exists_isBundleIso_of_isPairFrame {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E < 4 ∨
      finrank ℝ E = 4 ∧ ∀ K : Set M, IsCompact K → IsOpen K → K = ∅)
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
    {A : BifoldAtlas n I M (∅ : Set M)} {P Q : BifoldBundle A}
    {L : SpinLift P R} {K : SpinLift Q R'} (a : Anchor L) (b : Anchor K) (hw : IsClosed w)
    (hs : IsLocallyStraight w F) (hR : wᶜ ⊆ R) (hR' : wᶜ ⊆ R')
    (h : ∀ m, ∃ σ D, m ∈ σ.baseSet ∧ IsPairFrame ε a b σ (σ.baseSet \ w) D) :
    ∃ (τ : FrameZeroForm A) (S : M → ℍ[ℝ]), P.IsBundleIso Q τ ∧
      (∀ z ∉ w, LiftsRotation (S z) (Q.transition (a.piece z).1 (b.piece z).1 (a.point z)
        (b.point z) * τ (a.piece z).1 (a.point z))) ∧
      ∀ z ∉ w, ∀ s, IsSheet ε {z} s → ∀ p ρ q θ, Presents L p ρ z → Presents K q θ z →
        ContinuousWithinAt (fun y => realSign (s y) • (b.turn y q (θ.toFun y) * S y *
          star (a.turn y p (ρ.toFun y)))) wᶜ z := by
  classical
  choose σ D hσ hD using h
  have hch := fun k l (x : M) (hx : x ∈ (σ k).baseSet) (hx' : x ∈ (σ l).baseSet) =>
    (hD k).exists_change (hD l) hw hs hR hR' hx hx'
  choose! N α β hN hxN hNs hα hβ hl hDD using hch
  -- continuous quaternions which agree in the lifts off the curve agree
  have hlim : ∀ k, ∀ x ∈ (σ k).baseSet, ∀ f g : M → ℍ[ℝ], ContinuousAt f x → ContinuousAt g x →
      (∀ᶠ y in 𝓝 x, y ∉ w → D k y (f y) = D k y (g y)) → f x = g x := fun k x hx f g hf hg h => by
    have : (𝓝[wᶜ] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (dense_compl hs x)
    refine tendsto_nhds_unique (l := 𝓝[wᶜ] x) (hf.mono_left nhdsWithin_le_nhds)
      ((hg.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((σ k).isOpen_baseSet.mem_nhds hx)] with y h1 h2 h3
    exact ((hD k).injective ⟨h3, h2⟩ (h1 h2)).symm
  have hcont : ∀ k l x, x ∈ (σ k).baseSet → x ∈ (σ l).baseSet → ∀ z ∈ N k l x, ∀ f : M → ℍ[ℝ],
      ContinuousAt f z → ContinuousAt (fun y => sandwich (β k l x y) (α k l x y) (f y)) z :=
    fun k l x hx hx' z hz f hf =>
      (((hβ k l x hx hx').continuousAt ((hN k l x hx hx').mem_nhds hz)).mul hf).mul
        ((hα k l x hx hx').continuousAt ((hN k l x hx hx').mem_nhds hz)).star
  let T : M → M → M → ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] := fun k l x => sandwich (β k l x x) (α k l x x)
  have hT : ∀ k l x, x ∈ (σ k).baseSet → x ∈ (σ l).baseSet → ∀ z ∈ N k l x, ∀ q,
      T k l z q = sandwich (β k l x z) (α k l x z) q := fun k l x hx hx' z hz q => by
    have hz' := hNs k l x hx hx' hz
    refine hlim k z hz'.1 _ _
      (hcont k l z hz'.1 hz'.2 z (hxN k l z hz'.1 hz'.2) _ continuousAt_const)
      (hcont k l x hx hx' z hz _ continuousAt_const) ?_
    filter_upwards [(hN k l x hx hx').mem_nhds hz,
      (hN k l z hz'.1 hz'.2).mem_nhds (hxN k l z hz'.1 hz'.2)] with y h1 h2 hyw
    exact (hDD k l z hz'.1 hz'.2 y ⟨h2, hyw⟩ q).trans (hDD k l x hx hx' y ⟨h1, hyw⟩ q).symm
  have hT1 : ∀ k, ∀ x ∈ (σ k).baseSet, T k k x = LinearMap.id := fun k x hx => by
    refine LinearMap.ext fun q => hlim k x hx _ (fun _ => q)
      (hcont k k x hx hx x (hxN k k x hx hx) _ continuousAt_const) continuousAt_const ?_
    filter_upwards [(hN k k x hx hx).mem_nhds (hxN k k x hx hx)] with y hy hyw
    exact hDD k k x hx hx y ⟨hy, hyw⟩ q
  have hT2 : ∀ k l o, ∀ x ∈ (σ k).baseSet, x ∈ (σ l).baseSet → x ∈ (σ o).baseSet → ∀ q,
      T k l x (T l o x q) = T k o x q := fun k l o x hk hl' ho q => by
    refine hlim k x hk (fun y => sandwich (β k l x y) (α k l x y) (sandwich (β l o x y)
      (α l o x y) q)) _ (hcont k l x hk hl' x (hxN k l x hk hl') _
        (hcont l o x hl' ho x (hxN l o x hl' ho) _ continuousAt_const))
      (hcont k o x hk ho x (hxN k o x hk ho) _ continuousAt_const) ?_
    filter_upwards [(hN k l x hk hl').mem_nhds (hxN k l x hk hl'),
      (hN l o x hl' ho).mem_nhds (hxN l o x hl' ho),
      (hN k o x hk ho).mem_nhds (hxN k o x hk ho)] with y h1 h2 h3 hyw
    exact ((hDD k l x hk hl' y ⟨h1, hyw⟩ _).trans (hDD l o x hl' ho y ⟨h2, hyw⟩ q)).trans
      (hDD k o x hk ho y ⟨h3, hyw⟩ q).symm
  have hTs : ∀ k l q, ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => T k l x q)
      ((σ k).baseSet ∩ (σ l).baseSet) := fun k l q x hx => by
    have hN' := (hN k l x hx.1 hx.2).mem_nhds (hxN k l x hx.1 hx.2)
    refine ((contMDiffAt_sandwich (contMDiffAt_of_liftsRotation A
      ((hβ k l x hx.1 hx.2).continuousAt hN') (contMDiffAt_cocycle hx.1 hx.2)
        (eventually_of_mem hN' fun z hz => (hl k l x hx.1 hx.2 z hz).2))
      (contMDiffAt_of_liftsRotation A ((hα k l x hx.1 hx.2).continuousAt hN')
        (contMDiffAt_cocycle hx.1 hx.2) (eventually_of_mem hN' fun z hz =>
          (hl k l x hx.1 hx.2 z hz).1)) q).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hN'] with z hz using hT k l x hx.1 hx.2 z hz q
  have hTn : ∀ k l, ∀ x ∈ (σ k).baseSet, x ∈ (σ l).baseSet → ∀ q, ‖T k l x q‖ = ‖q‖ :=
    fun k l x hk hl' q => by
      have h1 := hl k l x hk hl' x (hxN k l x hk hl')
      rw [sandwich_apply, norm_mul, norm_mul, norm_star, h1.1.1, h1.2.1, one_mul, mul_one]
  obtain ⟨s, hs1, hs2, hs3⟩ := Supplements.exists_quaternion_section_ne_zero A hE
    (fun k => (σ k).isOpen_baseSet) (fun x => ⟨x, hσ x⟩) hT1 hT2 hTn hTs
  -- the section of norm one
  let u : M → M → ℍ[ℝ] := fun k x => ‖s k x‖⁻¹ • s k x
  have hu1 : ∀ k, ∀ x ∈ (σ k).baseSet, ‖u k x‖ = 1 := fun k x hx =>
    norm_smul_inv_norm (hs2 k x hx)
  have hu2 : ∀ k l, ∀ x ∈ (σ k).baseSet, x ∈ (σ l).baseSet → T k l x (u l x) = u k x :=
    fun k l x hk hl' => by
      have h2 : ‖s l x‖ = ‖s k x‖ := by rw [← hs3 k l x hk hl', hTn k l x hk hl']
      simp only [u, map_smul, hs3 k l x hk hl', h2]
  have hu3 : ∀ k, ∀ x ∈ (σ k).baseSet, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (u k) x := fun k x hx => by
    have h1 : ContDiffAt ℝ ∞ (fun q : ℍ[ℝ] => ‖q‖⁻¹ • q) (s k x) :=
      ((contDiffAt_id.norm ℝ (hs2 k x hx)).inv (norm_ne_zero_iff.2 (hs2 k x hx))).smul contDiffAt_id
    exact h1.contMDiffAt.comp x ((hs1 k).contMDiffAt ((σ k).isOpen_baseSet.mem_nhds hx))
  obtain ⟨τ, hτ, hτu⟩ := exists_isBundleIso_of_sections (P := P) (Q := Q) σ
    (fun k => (σ k).isOpen_baseSet) (fun k => subset_rfl) (fun x => ⟨x, hσ x⟩)
    (fun k x => conjTurn (u k x))
    (fun k x hx => isRotation_of_lifts (liftsRotation_conjTurn (hu1 k x hx)))
    (fun k x hx => contDiff_conjTurn.contMDiff.contMDiffAt.comp x (hu3 k x hx))
    fun k l x hk hl' => by
      have h1 := hl k l x hk hl' x (hxN k l x hk hl')
      have h2 := lifts_mul h1.2 (liftsRotation_conjTurn (hu1 l x hl'))
      have h3 := lifts_mul (liftsRotation_conjTurn (hu1 k x hk)) h1.1
      have h4 : u k x * α k l x x = β k l x x * u l x := by
        rw [← hu2 k l x hk hl', sandwich_apply, mul_assoc _ (star _), (unit_mul_star h1.1.1).2,
          mul_one]
      exact eq_of_lifts (h4 ▸ h3) h2
  refine ⟨τ, fun x => D x x (u x x), hτ, fun x hxw => ?_, fun x hxw s hsx p ρ q θ hp hq => ?_⟩
  · obtain ⟨V, -, hxV, r, c, d, -, hc, hd, hDx⟩ := hD x x ⟨hσ x, hxw⟩
    have hxT : x ∈ (σ x).baseSet \ w ∩ V := ⟨⟨hσ x, hxw⟩, hxV⟩
    have hrσ := (σ x).isRegularPoint (hσ x)
    have hra := Anchor.isRegularPoint (a := a) (hR hxw)
    have hrb := Anchor.isRegularPoint (a := b) (hR' hxw)
    have eσ := (σ x).chart_toFun x (hσ x)
    have ea := a.chart_point x (hR hxw)
    have eb := b.chart_point x (hR' hxw)
    have h1 := lifts_mul (lifts_mul (hd.1 x hxT) (liftsRotation_conjTurn (hu1 x x (hσ x))))
      (lifts_star (hc.1 x hxT)).1
    rw [← hτu x x (hσ x), ← Q.transition_comp _ _ _ _ _ _ hrσ hra hrb
      (eσ.trans ea.symm) (ea.trans eb.symm), mul_assoc (Q.transition _ _ _ _),
      hτ.2.2 _ _ _ _ hrσ hra (eσ.trans ea.symm), ← mul_assoc (Q.transition _ _ _ _),
      mul_assoc (Q.transition _ _ _ _ * _), (lifts_star (hc.1 x hxT)).2, mul_one] at h1
    exact (congrArg (LiftsRotation · _) (hDx x hxT _)).mpr (liftsRotation_smul h1 _)
  · obtain ⟨V, hV, hxV, r, c, d, hr, hc, hd, hDx⟩ := hD x x ⟨hσ x, hxw⟩
    have hxT : x ∈ (σ x).baseSet \ w ∩ V := ⟨⟨hσ x, hxw⟩, hxV⟩
    obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 (hsx.eventually_mul_eq (hr.mono
      (singleton_subset_iff.2 hxT)) rfl)
    have key : ∀ y ∈ (σ x).baseSet \ w ∩ V ∩ O, realSign (s y) • (b.turn y q (θ.toFun y) *
        D y y (u y y) * star (a.turn y p (ρ.toFun y))) = realSign (s x * r x) •
          (b.turn y q (θ.toFun y) * d y * u x y * star (a.turn y p (ρ.toFun y) * c y)) :=
      fun y hy => by
        have h1 := hDD x y y hy.1.1.1 (hσ y) y ⟨hxN x y y hy.1.1.1 (hσ y), hy.1.1.2⟩ (u y y)
        rw [← sandwich_apply, show sandwich (β x y y y) (α x y y y) (u y y) = u x y from
          hu2 x y y hy.1.1.1 (hσ y)] at h1
        rw [← h1, hDx y hy.1, star_mul, ← hO y hy.2, realSign_mul]
        simp only [mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hcont' := ((((hd.2 x hxT q θ hq).mul
      (hu3 x x (hσ x)).continuousAt.continuousWithinAt).mul (hc.2 x hxT p ρ hp).star).const_smul
        (realSign (s x * r x)))
    have hnhds : (σ x).baseSet \ w ∩ V ∈ 𝓝[wᶜ] x := mem_nhdsWithin_of_mem_nhds
      ((((σ x).isOpen_baseSet.sdiff hw).inter hV).mem_nhds hxT)
    refine (hcont'.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq ?_ (key x ⟨hxT, hxO⟩)
    filter_upwards [hnhds, mem_nhdsWithin_of_mem_nhds (hOo.mem_nhds hxO)] with y hy hy'
      using key y ⟨hy, hy'⟩

/-- **Marked bundles are determined by the submanifold.**  Two bundles with lifts off one closed
submanifold of codimension two, of monodromy `-1` around it, are isomorphic together with the lifts
in dimension at most three, and in dimension four if no component is compact. -/
theorem _root_.Supplements.exists_isBundleIso_of_isMarking {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hE : finrank ℝ E < 4 ∨
      finrank ℝ E = 4 ∧ ∀ K : Set M, IsCompact K → IsOpen K → K = ∅)
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
    {A : BifoldAtlas n I M (∅ : Set M)} {P Q : BifoldBundle A}
    (hw : IsClosed w) (hs : IsLocallyStraight w F) {L : SpinLift P R} {K : SpinLift Q R}
    (hL : L.IsMarking univ w) (hK : K.IsMarking univ w) :
    ∃ τ, P.IsBundleIso Q τ ∧ L.IsCompatible K R τ := by
  obtain ⟨a⟩ := nonempty_anchor L
  obtain ⟨b⟩ := nonempty_anchor K
  have hR : R = wᶜ := by rw [hL.1]; simp [compl_eq_univ_sdiff]
  obtain ⟨τ, S, hτ, h1, h2⟩ := exists_isBundleIso_of_isPairFrame hE a b hw hs hR.symm.subset
    hR.symm.subset fun m => by
      have h := exists_isPairFrame (ε := fun _ _ => 1) a b hw hw (by rwa [union_self]) hL hK
        (by rw [symmDiff_self]; exact isBranched_one) m
      rwa [union_self] at h
  subst hR
  refine ⟨τ, hτ, isCompatible_of_anchors a b hτ h1 fun z hz p ρ q θ hp hq => ?_⟩
  simpa only [realSign_one, one_smul] using h2 z hz (fun _ => 1)
    (fun _ _ => ⟨univ, univ_mem, fun _ _ _ _ => (one_mul 1).symm⟩) p ρ q θ hp hq

/-- **Marked bundles are determined by the curve.**  Two bundles over a three-manifold with lifts
off one closed curve, of monodromy `-1` around it, are isomorphic together with the lifts. -/
theorem exists_isBundleIso_of_isMarking {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = 3) {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] {A : BifoldAtlas n I M (∅ : Set M)} {P Q : BifoldBundle A}
    (hw : IsClosed w) (hs : IsLocallyStraight w) {L : SpinLift P R} {K : SpinLift Q R}
    (hL : L.IsMarking univ w) (hK : K.IsMarking univ w) :
    ∃ τ, P.IsBundleIso Q τ ∧ L.IsCompatible K R τ :=
  Supplements.exists_isBundleIso_of_isMarking (Or.inl (by omega)) hw hs hL hK

/-- The union of two closed curves whose difference is closed is straight near each of its
points. -/
theorem isLocallyStraight_union {M : Type*} [TopologicalSpace M] {w w' : Set M} (hw : IsClosed w)
    (hw' : IsClosed w') (hs : IsLocallyStraight w) (hs' : IsLocallyStraight w')
    (h : IsClosed (symmDiff w w')) : IsLocallyStraight (w ∪ w') := by
  -- near a point of one curve the other one adds nothing
  have key : ∀ {w w' : Set M}, IsClosed w' → IsLocallyStraight w → IsClosed (symmDiff w w') →
      ∀ m ∈ w, ∃ φ : OpenPartialHomeomorph M LineModel, m ∈ φ.source ∧ φ m = 0 ∧
        ∀ x ∈ φ.source, x ∈ w ∪ w' ↔ (φ x).2 = 0 := fun {w w'} hw' hs h m hm => by
    obtain ⟨O, hO, hmO, hOw⟩ : ∃ O, IsOpen O ∧ m ∈ O ∧ ∀ x ∈ O, x ∈ w' → x ∈ w := by
      by_cases hm' : m ∈ w'
      · exact ⟨_, h.isOpen_compl, fun h => h.elim (fun h => h.2 hm') fun h => h.2 hm,
          fun x hx hx' => by_contra fun h' => hx (Or.inr ⟨hx', h'⟩)⟩
      · exact ⟨_, hw'.isOpen_compl, hm', fun x hx hx' => absurd hx' hx⟩
    obtain ⟨φ, h1, h2, h3⟩ := hs m hm
    exact ⟨φ.restrOpen O hO, ⟨h1, hmO⟩, h2, fun x hx =>
      ⟨fun h => (h3 x hx.1).1 (h.elim id (hOw x hx.2)), fun h => Or.inl ((h3 x hx.1).2 h)⟩⟩
  intro m hm
  rcases hm with hm | hm
  · exact key hw' hs h m hm
  · rw [union_comm]
    exact key hw hs' (symmDiff_comm w w' ▸ h) m hm

/-- **Marked bundles are determined by the class of the curve modulo two.** -/
theorem exists_isBundleIso_of_boundsModTwo {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = 3) {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] {A : BifoldAtlas n I M (∅ : Set M)} {P Q : BifoldBundle A}
    (hw : IsClosed w) (hw' : IsClosed w') (hs : IsLocallyStraight w) (hs' : IsLocallyStraight w')
    {L : SpinLift P R} {K : SpinLift Q R'} (hL : L.IsMarking univ w) (hK : K.IsMarking univ w')
    (h : BoundsModTwo (symmDiff w w')) : ∃ τ, P.IsBundleIso Q τ := by
  obtain ⟨a⟩ := nonempty_anchor L
  obtain ⟨b⟩ := nonempty_anchor K
  obtain ⟨ε, hε⟩ := exists_isBranched h
  have hR : R = wᶜ := by rw [hL.1]; simp [compl_eq_univ_sdiff]
  have hR' : R' = w'ᶜ := by rw [hK.1]; simp [compl_eq_univ_sdiff]
  have hww := isLocallyStraight_union hw hw' hs hs' hε.isClosed
  obtain ⟨τ, S, hτ, -⟩ := exists_isBundleIso_of_isPairFrame (Or.inl (by omega)) a b
    (hw.union hw') hww (hR ▸ compl_subset_compl.2 subset_union_left)
      (hR' ▸ compl_subset_compl.2 subset_union_right) (exists_isPairFrame a b hw hw' hww hL hK hε)
  exact ⟨τ, hτ⟩

/-- In particular this holds for the markings by a closed curve transverse to a fibre. -/
theorem exists_isBundleIso_of_isTransverseCurve
    {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace H Y] [IsManifold J ∞ Y] [T2Space Y] [CompactSpace Y] [BoundarylessManifold J Y]
    {A : BifoldAtlas 3 J Y (∅ : Set Y)} {θ : Y → ℂ} {w : Set Y}
    (hw : InstantonFloer.Admissible.IsTransverseCurve J θ w) {P Q : BifoldBundle A}
    {L : SpinLift P (univ \ (∅ ∪ w))} {K : SpinLift Q (univ \ (∅ ∪ w))}
    (hL : L.IsMarking univ w) (hK : K.IsMarking univ w) :
    ∃ τ, P.IsBundleIso Q τ ∧ L.IsCompatible K (univ \ (∅ ∪ w)) τ :=
  have h := isLocallyStraight_of_isTransverseCurve hw
  exists_isBundleIso_of_isMarking finrank_euclideanSpace_fin h.1 h.2 hL hK

end FurtherProofs.InstantonKnot.Official
