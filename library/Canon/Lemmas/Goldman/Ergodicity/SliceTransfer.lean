/-
Comparison of the integrals of the pairing density over families with the same classes.
-/
import Canon.Lemmas.Goldman.Ergodicity.PairingDensity
import Canon.Lemmas.Goldman.Ergodicity.SliceChart
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Transfer between families and slices

The coincidences of classes between a smooth family and a slice lie on the graphs of countably
many changes of parameter, along which the densities of the pairing differ by the Jacobian.  So a
family and a slice with the same classes on measurable sets, on which the classes are pairwise
different, give them the same integral of the density.

## Main results

* `Goldman.IsSliceChart`, `Goldman.exists_isSliceChart`: the slice chart as a property.
* `Goldman.IsSliceChart.exists_countable_lifts`: the countably many changes of parameter.
* `Goldman.IsSliceChart.setLIntegral_eq`: the comparison of the integrals.
-/

open Set Filter Function MeasureTheory LieGroup.ChartCalculus
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

universe u

namespace Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type u} [TopologicalSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {d : ℕ}

omit [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- Two representations have the same class exactly when some element conjugates one to the
other. -/
theorem homConj_mk_eq_iff {φ ψ : π →* G} :
    HomConj.mk φ = HomConj.mk ψ ↔ ∃ k : G, conjHom k φ = ψ :=
  ⟨fun h => let ⟨k, hk⟩ := Quotient.exact h; ⟨k, hk.symm⟩,
    fun ⟨k, hk⟩ => Quotient.sound ⟨k, hk.symm⟩⟩

variable (E) in
/-- A slice of the classes: an open family of representations with minimal infinitesimal
centraliser to which families through its classes lift, whose points are separated by the
conjugations near `1`, and with open classes. -/
structure IsSliceChart (D : Set (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → (π →* G)) : Prop where
  /-- The parameters form an open set. -/
  isOpen : IsOpen D
  /-- The family has minimal infinitesimal centralisers. -/
  mem_minimal : ∀ q ∈ D, σ q ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π
  /-- The family is smooth. -/
  contMDiffAt : ∀ q ∈ D, ∀ γ,
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ (fun z => σ z γ) q
  /-- Families through its classes lift to it. -/
  lift : ∀ (ρ : EuclideanSpace ℝ (Fin d) → (π →* G)) (y : EuclideanSpace ℝ (Fin d)),
    (∀ γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ (fun w => ρ w γ) y) →
      ∀ q ∈ D, ∀ k : G, conjHom k (ρ y) = σ q →
        ∃ (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          (κ : EuclideanSpace ℝ (Fin d) → G),
          ContDiffAt ℝ ∞ s y ∧ s y = q ∧
          ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ κ y ∧ κ y = 1 ∧
          ∀ᶠ w in 𝓝 y, s w ∈ D ∧ conjHom (κ w * k) (ρ w) = σ (s w) ∧ ContinuousAt κ w
  /-- Conjugations near `1` separate its points and fix them only when central. -/
  unique : ∃ N ∈ 𝓝 (1 : G), ∀ k ∈ N, ∀ q ∈ D, ∀ q' ∈ D, conjHom k (σ q) = σ q' →
    q = q' ∧ k ∈ Subgroup.center G
  /-- The classes of its open parts are open. -/
  isOpen_classes : ∀ O ⊆ D, IsOpen O →
    IsOpen[homTopology π G] {ρ : π →* G | ∃ k, ∃ q ∈ O, conjHom k (σ q) = ρ}

/-- **Existence of slice charts.** -/
theorem exists_isSliceChart [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G]
    [ConnectedSpace G] {g : ℕ} (e : π ≃* SurfaceGroup g) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
    (hsym : ∀ a b : E, B a b = B b a) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0) {φ : π →* G}
    (hφ : φ ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) :
    ∃ (D : Set (EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))))
      (σ : EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)) → (π →* G)),
      IsSliceChart E D σ ∧ 0 ∈ D ∧ σ 0 = φ := by
  obtain ⟨D, σ, hD, h0, hφ0, hW, hsm, hlift, huniq, hop⟩ :=
    exists_sliceChart e B hB hsym hnd hφ
  exact ⟨D, σ, ⟨hD, hW, hsm, fun ρ y => hlift ρ y, huniq, hop⟩, h0, hφ0⟩

variable {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
  {Bc : E →L[ℝ] E →L[ℝ] ℝ} (hBc : ∀ X Y, Bc X Y = B X Y) {c : π × π →₀ ℤ}
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a)
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ c.support, (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
  {D : Set (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → (π →* G)}
  (hS : IsSliceChart E D σ) {V : Set (EuclideanSpace ℝ (Fin d))}
  {ρ : EuclideanSpace ℝ (Fin d) → (π →* G)} (hV : IsOpen V)
  (hρ : ∀ y ∈ V, ∀ γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ (fun w => ρ w γ) y)

include hBc hB hsym hcyc hS hV hρ in
/-- **The coincidences of classes with a slice lie on countably many changes of parameter**, along
which the density of the pairing changes by the Jacobian. -/
theorem IsSliceChart.exists_countable_lifts [SecondCountableTopology G] :
    ∃ (ι : Type u) (_ : Countable ι) (s : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (O : ι → Set (EuclideanSpace ℝ (Fin d))),
      (∀ i, IsOpen (O i) ∧ O i ⊆ V) ∧
      (∀ i, ∀ y ∈ O i, DifferentiableAt ℝ (s i) y ∧ s i y ∈ D ∧
        HomConj.mk (ρ y) = HomConj.mk (σ (s i y)) ∧
        pairingDensity 𝓘(ℝ, E) B c ρ y =
          |(fderiv ℝ (s i) y).det| * pairingDensity 𝓘(ℝ, E) B c σ (s i y)) ∧
      ∀ y ∈ V, ∀ q ∈ D, HomConj.mk (ρ y) = HomConj.mk (σ q) → ∃ i, y ∈ O i ∧ s i y = q := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨N, hN, huniq⟩ := hS.unique
  -- two lifts with nearby conjugators agree
  have hsame : ∀ {k k' : G} {φ : π →* G} {q q' : EuclideanSpace ℝ (Fin d)}, q ∈ D → q' ∈ D →
      k' * k⁻¹ ∈ N → conjHom k φ = σ q → conjHom k' φ = σ q' → q = q' := by
    intro k k' φ q q' hq hq' hk h h'
    refine (huniq _ hk q hq q' hq' ?_).1
    rw [← h, ← conjHom_mul, inv_mul_cancel_right, h']
  let T : Set (EuclideanSpace ℝ (Fin d) × G) :=
    {p | p.1 ∈ V ∧ ∃ q ∈ D, conjHom p.2 (ρ p.1) = σ q}
  have hloc : ∀ p : T, ∃ (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (κ : EuclideanSpace ℝ (Fin d) → G) (O : Set (EuclideanSpace ℝ (Fin d))),
      IsOpen O ∧ p.1.1 ∈ O ∧ O ⊆ V ∧ ContinuousAt κ p.1.1 ∧ κ p.1.1 = 1 ∧
      ∀ w ∈ O, s w ∈ D ∧ conjHom (κ w * p.1.2) (ρ w) = σ (s w) ∧ ContinuousAt κ w := by
    rintro ⟨⟨y, k⟩, hy, q, hq, hk⟩
    obtain ⟨s, κ, -, -, hκ, hκ1, hev⟩ := hS.lift ρ y (hρ y hy) q hq k hk
    obtain ⟨O, hOsub, hO, hyO⟩ := eventually_nhds_iff.1 ((hV.eventually_mem hy).and hev)
    exact ⟨s, κ, O, hO, hyO, fun w hw => (hOsub w hw).1, hκ.continuousAt, hκ1,
      fun w hw => (hOsub w hw).2⟩
  choose s κ O hO hyO hOV hκc hκ1 hlift using hloc
  -- the neighbourhood in which a lift is the only coincidence
  have hnhds : ∀ p ∈ T, ∀ hp : p ∈ T,
      {p' : EuclideanSpace ℝ (Fin d) × G | p'.1 ∈ O ⟨p, hp⟩ ∧
        p'.2 * (κ ⟨p, hp⟩ p'.1 * p.2)⁻¹ ∈ N} ∈ 𝓝 p := by
    intro p _ hp
    refine inter_mem (continuous_fst.continuousAt.preimage_mem_nhds
      ((hO _).mem_nhds (hyO ⟨p, hp⟩))) ?_
    have hc : ContinuousAt
        (fun p' : EuclideanSpace ℝ (Fin d) × G => p'.2 * (κ ⟨p, hp⟩ p'.1 * p.2)⁻¹) p :=
      continuousAt_snd.mul (((hκc ⟨p, hp⟩).comp continuousAt_fst).mul continuousAt_const).inv
    refine hc.preimage_mem_nhds ?_
    simpa [hκ1 ⟨p, hp⟩] using hN
  classical
  obtain ⟨t, htT, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun p => if hp : p ∈ T then {p' : EuclideanSpace ℝ (Fin d) × G | p'.1 ∈ O ⟨p, hp⟩ ∧
        p'.2 * (κ ⟨p, hp⟩ p'.1 * p.2)⁻¹ ∈ N} else ∅)
    (s := T) fun p hp => by
      simp only [dif_pos hp]
      exact nhdsWithin_le_nhds (hnhds p hp hp)
  refine ⟨t, htc.to_subtype, fun i => s ⟨i.1, htT i.2⟩, fun i => O ⟨i.1, htT i.2⟩,
    fun i => ⟨hO _, hOV _⟩, fun i y hy => ?_, fun y hy q hq h => ?_⟩
  · obtain ⟨hD, hconj, hκy⟩ := hlift _ y hy
    obtain ⟨s', κ', hs', hs'y, hκ', hκ'1, hev⟩ :=
      hS.lift ρ y (hρ y (hOV _ hy)) _ hD _ hconj
    -- the new lift agrees with the old one near the point
    set k₁ := κ ⟨i.1, htT i.2⟩ y * i.1.2 with hk₁
    have heq : s' =ᶠ[𝓝 y] s ⟨i.1, htT i.2⟩ := by
      have hratio : ContinuousAt
          (fun w => κ ⟨i.1, htT i.2⟩ w * i.1.2 * (κ' w * k₁)⁻¹) y :=
        (hκy.mul continuousAt_const).mul (hκ'.continuousAt.mul continuousAt_const).inv
      filter_upwards [hev, (hO _).eventually_mem hy,
        hratio.preimage_mem_nhds (by simpa [hκ'1, hk₁] using hN)] with w hw hwO hwN
      exact hsame hw.1 (hlift _ w hwO).1 hwN hw.2.1 (hlift _ w hwO).2.1
    refine ⟨(hs'.differentiableAt (by simp)).congr_of_eventuallyEq heq.symm, hD,
      homConj_mk_eq_iff.2 ⟨_, hconj⟩, ?_⟩
    simp only
    rw [← heq.fderiv_eq, ← heq.eq_of_nhds]
    exact pairingDensity_eq_mul_of_conjugate B Bc hBc c hB hsym hcyc (hρ y (hOV _ hy))
      (hS.contMDiffAt _ (hs'y.symm ▸ hD)) (hs'.differentiableAt (by simp))
      (κ := fun w => κ' w * k₁) (hκ'.mul contMDiffAt_const) (hev.mono fun w hw => hw.2.1)
  · obtain ⟨k, hk⟩ := homConj_mk_eq_iff.1 h
    obtain ⟨p, hp, hmem⟩ := mem_iUnion₂.1 (ht (show (y, k) ∈ T from ⟨hy, q, hq, hk⟩))
    rw [dif_pos (htT hp)] at hmem
    exact ⟨⟨p, hp⟩, hmem.1,
      hsame (hlift _ y hmem.1).1 hq hmem.2 (hlift _ y hmem.1).2.1 hk⟩

include hBc hB hsym hcyc hS hV hρ in
/-- **Transfer.** A family and a slice with the same classes on measurable sets on which the
classes are pairwise different give these sets the same integral of the density. -/
theorem IsSliceChart.setLIntegral_eq [SecondCountableTopology G]
    {A A' : Set (EuclideanSpace ℝ (Fin d))} (hAV : A ⊆ V) (hA : MeasurableSet A)
    (hAi : InjOn (fun y => HomConj.mk (ρ y)) A) (hAD : A' ⊆ D) (hA' : MeasurableSet A')
    (hA'i : InjOn (fun q => HomConj.mk (σ q)) A')
    (himg : (fun y => HomConj.mk (ρ y)) '' A = (fun q => HomConj.mk (σ q)) '' A') :
    ∫⁻ y in A, ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c ρ y) =
      ∫⁻ q in A', ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c σ q) := by
  obtain ⟨ι, _, s, O, hO, hloc, hcov⟩ :=
    hS.exists_countable_lifts hBc hB hsym hcyc hV hρ
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hAe : A = ∅ := eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨q, hq, he⟩ := (himg.le ⟨y, hy, rfl⟩)
      exact hι.false (hcov y (hAV hy) q (hAD hq) he.symm).choose
    have hA'e : A' = ∅ := by simpa [hAe] using himg.symm
    simp [hAe, hA'e]
  obtain ⟨m, hm⟩ := exists_surjective_nat ι
  -- the pieces on which a lift carries `A` into `A'`
  let P : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n => A ∩ (O (m n) ∩ s (m n) ⁻¹' A')
  have hP : ∀ n, MeasurableSet (P n) := fun n => hA.inter <| by
    have hc : Continuous ((O (m n)).domRestrict (s (m n))) :=
      continuousOn_iff_continuous_domRestrict.1 fun y hy =>
        (hloc _ y hy).1.continuousAt.continuousWithinAt
    have h := (hO (m n)).1.measurableSet.subtype_image (hc.measurable hA')
    rwa [show Subtype.val '' ((O (m n)).domRestrict (s (m n)) ⁻¹' A') =
      O (m n) ∩ s (m n) ⁻¹' A' from ext fun y => ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ ⟨z.2, hz⟩,
        fun ⟨h1, h2⟩ => ⟨⟨y, h1⟩, h2, rfl⟩⟩] at h
  set Q := disjointed P
  have hQP : ∀ n, Q n ⊆ P n := fun n => disjointed_le P n
  have hQm : ∀ n, MeasurableSet (Q n) := fun n => MeasurableSet.disjointed hP n
  have hpart : ∀ y ∈ A, ∀ q ∈ A', HomConj.mk (ρ y) = HomConj.mk (σ q) →
      ∃ n, y ∈ P n ∧ s (m n) y = q := fun y hy q hq he => by
    obtain ⟨i, hi, hiq⟩ := hcov y (hAV hy) q (hAD hq) he
    obtain ⟨n, rfl⟩ := hm i
    exact ⟨n, ⟨hy, hi, show s (m n) y ∈ A' by rw [hiq]; exact hq⟩, hiq⟩
  have hUA : ⋃ n, Q n = A := by
    rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun n => inter_subset_left) fun y hy => ?_
    obtain ⟨q, hq, he⟩ := himg.le ⟨y, hy, rfl⟩
    obtain ⟨n, hn, -⟩ := hpart y hy q hq he.symm
    exact mem_iUnion.2 ⟨n, hn⟩
  have hcls : ∀ n, ∀ y ∈ Q n, HomConj.mk (ρ y) = HomConj.mk (σ (s (m n) y)) := fun n y hy =>
    (hloc _ y (hQP n hy).2.1).2.2.1
  have hUA' : ⋃ n, s (m n) '' Q n = A' := by
    refine Subset.antisymm (iUnion_subset fun n => ?_) fun q hq => ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact (hQP n hy).2.2
    · obtain ⟨y, hy, he⟩ := himg.ge ⟨q, hq, rfl⟩
      obtain ⟨n, hn⟩ := mem_iUnion.1 (hUA.ge hy)
      exact mem_iUnion.2 ⟨n, y, hn, hA'i (hQP n hn).2.2 hq ((hcls n y hn).symm.trans he)⟩
  have hinj : ∀ n n' y y', y ∈ Q n → y' ∈ Q n' → s (m n) y = s (m n') y' → y = y' :=
    fun n n' y y' hy hy' h => hAi (hQP n hy).1 (hQP n' hy').1
      ((hcls n y hy).trans (h ▸ (hcls n' y' hy').symm))
  have hdisj : Pairwise (Disjoint on Q) := disjoint_disjointed P
  have hder : ∀ n, ∀ y ∈ Q n,
      HasFDerivWithinAt (s (m n)) (fderiv ℝ (s (m n)) y) (Q n) y := fun n y hy =>
    (hloc _ y (hQP n hy).2.1).1.hasFDerivAt.hasFDerivWithinAt
  have hinjn : ∀ n, InjOn (s (m n)) (Q n) := fun n y hy y' hy' h => hinj n n y y' hy hy' h
  have hdisj' : Pairwise (Disjoint on fun n => s (m n) '' Q n) := by
    intro n n' hne
    rw [Function.onFun, disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', he⟩
    obtain rfl := hinj n' n y' y hy' hy he
    exact (hdisj hne).le_bot ⟨hy, hy'⟩
  rw [← hUA, lintegral_iUnion hQm hdisj, ← hUA', lintegral_iUnion (fun n =>
    measurable_image_of_fderivWithin (hQm n) (hder n) (hinjn n)) hdisj']
  refine tsum_congr fun n => ?_
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hQm n) (hder n) (hinjn n)]
  refine setLIntegral_congr_fun (hQm n) fun y hy => ?_
  show _ = ENNReal.ofReal |(fderiv ℝ (s (m n)) y).det| * _
  rw [(hloc _ y (hQP n hy).2.1).2.2.2, ENNReal.ofReal_mul (abs_nonneg _)]

end Goldman
