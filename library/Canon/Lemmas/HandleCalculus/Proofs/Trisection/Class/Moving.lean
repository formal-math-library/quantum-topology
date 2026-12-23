/-
The pieces of moving tubes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Moving
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.SiteLevel
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Field
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.SideSteps

/-!
# The pieces of moving tubes

Along a family of fields with common cuts the pieces of tubes which move and hold the orbits to
zeros of index two are carried, and across one slide some pieces of the tubes before it are
carried to pieces of the tubes after it.  Pieces of tubes do not depend on the level, nor on the
numbering of the tubes, the starting angles and the reflections.

## Main results

* `HandleCalculus.Trisect.IsTubedTriple.exists_moving`: moving tubes along a family of fields.
* `HandleCalculus.Trisect.exists_isTubedTriple_slide`: one slide.
* `HandleCalculus.Trisect.IsTubedTriple.exists_of_level`: another level.
* `HandleCalculus.Trisect.IsTubedTriple.reparam`: reparametrised tubes.
-/

noncomputable section

open Set Filter Function Metric Canon Bridge.HeegaardStable HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {N : ClosedOrientedManifold 3}
  {κ : N.carrier → M}

/-- **Pieces of tubes are seen in every level with the same zeros below.** -/
theorem IsTubedTriple.exists_of_level {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
    {h h' : M → ℝ} {m : ℕ} {tube : Fin m → ℝ × ℂ → M} {T : Fin 3 → Set M}
    (hT : IsTubedTriple X φ h tube T) (hh' : IsFlowCut X h')
    (hneg' : ∀ p i, IsLinearZero X p i → (h' p < 0 ↔ i ≤ 1)) (o : Manifold.Orientation (𝓡 4) M) :
    ∃ T', IsTubedTriple X φ h' (fun i p => crossPoint φ h' (tube i p)) T' ∧ IsCarried o T T' := by
  obtain ⟨htwo, N, κ, S, g, U, ν, v, hN, hκ, hS, hSt, hg, hU, hb, hν⟩ := hT
  have hA := hb.1
  have hf := hA.flow ()
  have hφ := hf.isFlow
  have hh : IsFlowCut X h := hA.cut_level.isFlowCut ()
  have hiff : ∀ x, X x = 0 → (h x < 0 ↔ h' x < 0) := fun x hx => by
    obtain ⟨i, hi⟩ := hf.isLinearZero x hx
    exact (hA.level_neg_iff () x i hi).trans (hneg' x i hi).symm
  have hcr : ∀ x, h x = 0 → x ∈ IsFlowCut.crossed φ h' := fun x hx =>
    mem_crossed_of_neg_iff hf hh hh' hiff hx
  have hcr' : {x | h' x = 0} ⊆ IsFlowCut.crossed φ h := fun x hx =>
    mem_crossed_of_neg_iff hf hh' hh (fun x hx => (hiff x hx).symm) hx
  have hback : ∀ x, x ∈ IsFlowCut.crossed φ h' → h x = 0 →
      crossPoint φ h (crossPoint φ h' x) = x := fun x _ hx =>
    (crossPoint_eq_of_flow_eq hh hφ (t := IsFlowCut.crossTime φ h' x) (hφ.apply_neg _ _) hx).2
  have hfwd : ∀ x, h' x = 0 → crossPoint φ h' (crossPoint φ h x) = x := fun x hx =>
    (crossPoint_eq_of_flow_eq hh' hφ (t := IsFlowCut.crossTime φ h x) (hφ.apply_neg _ _) hx).2
  set κ' := fun q => crossPoint φ h' (κ q)
  have hκs : ContMDiff (𝓡 3) (𝓡 4) ∞ κ' := fun q =>
    (contMDiffAt_crossPoint hh' hφ (hcr _ (hκ.apply_eq_zero q))).comp q (hκ.contMDiff q)
  have hκ'κ : ∀ q, crossPoint φ h (κ' q) = κ q := fun q =>
    hback _ (hcr _ (hκ.apply_eq_zero q)) (hκ.apply_eq_zero q)
  have hκ' : IsLevelCopy κ' h' := by
    refine ⟨hκs, fun a b e => hκ.injective (by rw [← hκ'κ a, e, hκ'κ]), fun q a b e => ?_,
      Subset.antisymm ?_ fun x hx => ?_⟩
    · have hc := mfderiv_comp q (g := crossPoint φ h)
        ((contMDiffAt_crossPoint hh hφ (hcr' (apply_crossPoint
          (hcr _ (hκ.apply_eq_zero q))))).mdifferentiableAt (by simp))
        (hκs.mdifferentiableAt (by simp))
      rw [show crossPoint φ h ∘ κ' = κ from funext hκ'κ] at hc
      refine hκ.mfderiv_injective q ?_
      rw [hc]
      exact congrArg (mfderiv (𝓡 4) (𝓡 4) (crossPoint φ h) (κ' q)) e
    · rintro _ ⟨q, rfl⟩
      exact apply_crossPoint (hcr _ (hκ.apply_eq_zero q))
    · obtain ⟨q, hq⟩ : crossPoint φ h x ∈ range κ :=
        hκ.range_eq.symm ▸ apply_crossPoint (hcr' hx)
      exact ⟨q, show crossPoint φ h' (κ q) = x by rw [hq, hfwd x hx]⟩
  obtain ⟨u, hu, hue, hindep, huK⟩ := hA.exists_orbit_side
    (isClosed_eq hh'.contMDiff.continuous continuous_const).isCompact hcr'
  obtain ⟨v', T', hT'⟩ := exists_isBuilt_of_side hA hh' hu hneg'
    (fun x hx => hindep h' hh' x hx hx) fun y q hy => huK y hy q
  refine ⟨T', ⟨fun x hx => ?_, N, κ', S, g, U, u, v', hN, hκ', hS, fun i p => ?_, hg, hU, hT',
    fun q => ?_⟩, IsBuilt.isCarried_of_hasOrbitSide hb hT' (fun x hx => ?_) o⟩
  · obtain ⟨hx, q, hq, hl⟩ := hx
    have hmem : crossPoint φ h x ∈ twoSet X φ h := by
      refine ⟨apply_crossPoint (hcr' hx), q, hq, ?_⟩
      refine (hl.comp (tendsto_atTop_add_const_right atTop (-IsFlowCut.crossTime φ h x)
        tendsto_id)).congr fun t => ?_
      show φ (t + -IsFlowCut.crossTime φ h x) x = φ t (crossPoint φ h x)
      rw [hφ.map_add]
      rfl
    obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 (htwo hmem)
    exact mem_iUnion.2 ⟨i, p, hp,
      show crossPoint φ h' (tube i p) = x by rw [he, hfwd x hx]⟩
  · exact congrArg (crossPoint φ h') (hSt i p)
  · have h0 : h' (κ' q) = 0 := apply_crossPoint (hcr _ (hκ.apply_eq_zero q))
    rw [hue _ h0, hκ'κ]
    exact hν q
  · show (u x < 0 ↔ _) ∧ (u x = 0 ↔ _)
    rw [hue x hx]
    exact ⟨Iff.rfl, Iff.rfl⟩

omit [T2Space M] [CompactSpace M] in
/-- **Pieces of tubes are pieces of the tubes renumbered and reparametrised.** -/
theorem IsTubedTriple.reparam {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h : M → ℝ}
    {m n : ℕ} {tube : Fin m → ℝ × ℂ → M} {tube' : Fin n → ℝ × ℂ → M} {T : Fin 3 → Set M}
    (hT : IsTubedTriple X φ h tube T) (ht' : IsTubeSystem {x | h x = 0} tube') (e : Fin n ≃ Fin m)
    {a ε : Fin n → ℝ} (hε : ∀ l, ε l = 1 ∨ ε l = -1) {τ : Fin n → ℂ → ℂ}
    (hτn : ∀ l w, ‖τ l w‖ = ‖w‖) (hτs : ∀ l, Surjective (τ l))
    (he : ∀ l s w, tube' l (s, w) = tube (e l) (a l + ε l * s, τ l w)) :
    IsTubedTriple X φ h tube' T := by
  obtain ⟨htwo, N, κ, S, g, U, ν, v, hN, hκ, hS, hSt, hg, hU, hb, hν⟩ := hT
  obtain ⟨hS', hSt'⟩ := hκ.exists_isTubes (hb.1.cut_level.isFlowCut ()) ht'
  set S' := fun l p => invFun κ (tube' l p)
  obtain ⟨g', hg'⟩ := exists_isTubeFun hS' (ρ := 3 / 4) (by norm_num)
  refine ⟨fun x hx => ?_, N, κ, S', g', U, ν, v, hN, hκ, hS', hSt', hg',
    hU.reparam_tubes hS hS' e (a := a) hε hτn hτs (fun l s w => hκ.injective ?_) (by norm_num)
      hg hg',
    hb, hν⟩
  · obtain ⟨i, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 (htwo hx)
    obtain ⟨l, rfl⟩ := e.surjective i
    obtain ⟨w', rfl⟩ := hτs l w
    refine mem_iUnion.2 ⟨l, (ε l * (s - a l), w'),
      ⟨trivial, mem_ball_zero_iff.2 (by rw [← hτn l]; exact mem_ball_zero_iff.1 hw)⟩, ?_⟩
    rw [he]
    rcases hε l with h1 | h1 <;> simp [h1]
  · rw [hSt', he, hSt]

variable {W : ℝ → M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → ℝ → M → M} {h k : M → ℝ}
  (hW : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4).tangent ∞
    (fun q : ℝ × M => (⟨q.2, W q.1 q.2⟩ : TangentBundle (𝓡 4) M)))
  (hflow : ∀ u ∈ Icc (0 : ℝ) 1, IsConvergentFlow (W u) (φ u))
  (hh : ∀ u ∈ Icc (0 : ℝ) 1, IsFlowCut (W u) h) (hk : ∀ u ∈ Icc (0 : ℝ) 1, IsFlowCut (W u) k)
  (hzero : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p i, IsLinearZero (W u) p i ↔ IsLinearZero (W 0) p i)
  (hneg : ∀ p i, IsLinearZero (W 0) p i → (h p < 0 ↔ i ≤ 1) ∧ (k p < 0 ↔ i ≤ 2))
include hW hflow hh hk hzero hneg

/-- Pieces built over moving sides of a copy of the level are carried along the family. -/
theorem IsBuiltOver.isCarried_fieldFamily [Nonempty N.carrier] (hκ : IsLevelCopy κ h)
    {u : ℝ → N.carrier → ℝ}
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × N.carrier => u q.1 q.2)
    (hreg : ∀ t q, u t q = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (u t) q ≠ 0)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, κ q ∈ twoSet (W t) (φ t) h → u t q < 0)
    {T T' : Fin 3 → Set M} (hT : IsBuiltOver (W 0) (φ 0) h κ {q | u 0 q < 0} T)
    (hT' : IsBuiltOver (W 1) (φ 1) h κ {q | u 1 q < 0} T')
    (o : Manifold.Orientation (𝓡 4) M) : IsCarried o T T' := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨ν, hνs, hν⟩ := hκ.exists_extension (hh 0 h0) (hflow 0 h0).isFlow hu
  have hν' : ∀ t, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ν t) := fun t =>
    hνs.comp (contMDiff_const.prodMk contMDiff_id)
  have hindep : ∀ t x, h x = 0 → ν t x = 0 → LinearIndependent ℝ
      ![differential (𝓡 4) 𝓘(ℝ, ℝ) h x, differential (𝓡 4) 𝓘(ℝ, ℝ) (ν t) x] := fun t x hx hx0 =>
    hκ.linearIndependent_extension (hh 0 h0) (hν' t) (hν t) (hreg t) hx hx0
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p i, IsLinearZero (W t) p i →
      (h p < 0 ↔ i ≤ 1) ∧ (k p < 0 ↔ i ≤ 2) := fun t ht p i hp => hneg p i ((hzero t ht p i).1 hp)
  have hside : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y q, h y = 0 → IsLinearZero (W t) q 2 →
      Tendsto (fun s => φ t s y) atTop (𝓝 q) → ν t y < 0 := fun t ht y q hy hq hl => by
    obtain ⟨p, rfl⟩ : y ∈ range κ := hκ.range_eq.symm ▸ hy
    rw [hν]
    exact hK t ht p ⟨hy, q, hq, hl⟩
  have hex : ∀ t ∈ Icc (0 : ℝ) 1, ∃ v S, IsBuilt (W t) (φ t) ⟨h, ν t, v⟩ S := fun t ht => by
    obtain ⟨S, hS⟩ := exists_isCornerFamily (P := Unit) (hflow t ht)
      (isCutFamily_const (hflow t ht).contMDiff_field (hh t ht))
      (isRatedFamily_const (hflow t ht).contMDiff_field (hν' t))
      (fun _ p i hp => (hn t ht p i hp).1) (hk t ht) (fun p i hp => (hn t ht p i hp).2)
      (fun _ => hindep t) fun _ => hside t ht
    obtain ⟨δ₀, hδ₀, hb⟩ := Corner.IsOf.exists_isBuilt
      (A := ⟨h, ν t, fun x => k (φ t S x)⟩) (hS S le_rfl)
    obtain ⟨η, -, hb⟩ := hb δ₀ ⟨hδ₀, le_rfl⟩
    exact ⟨_, _, hb⟩
  obtain ⟨v₀, S₀, hS₀⟩ := hex 0 h0
  obtain ⟨v₁, S₁, hS₁⟩ := hex 1 h1
  exact ((hT.isCarried hκ ⟨ν 0, v₀, hS₀, fun q => by rw [hν 0 q]; rfl⟩ o).trans
    (IsBuilt.isCarried_fieldFamily hW hνs hflow hh hk (fun t ht p i => (hzero t ht p i).1)
      (fun t ht p i => (hzero t ht p i).2) hneg (fun t _ => hindep t) hside hS₀ hS₁ o)).trans
    (IsBuiltOver.isCarried hκ ⟨ν 1, v₁, hS₁, fun q => by rw [hν 1 q]; rfl⟩ hT' o)

/-- **Pieces of moving tubes are carried along a family of fields.** -/
theorem IsTubedTriple.exists_moving {m : ℕ} {H : ℝ → Fin m → ℝ × ℂ → M}
    (hH : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
      fun q : ℝ × ℝ × ℂ => H q.1 i q.2)
    (hHt : ∀ u, IsTubeSystem {x | h x = 0} (H u))
    (hsub : ∀ u ∈ Icc (0 : ℝ) 1,
      twoSet (W u) (φ u) h ⊆ ⋃ i, H u i '' (univ ×ˢ ball (0 : ℂ) (3 / 4)))
    {T : Fin 3 → Set M} (hT : IsTubedTriple (W 0) (φ 0) h (H 0) T)
    (o : Manifold.Orientation (𝓡 4) M) :
    ∃ T', IsTubedTriple (W 1) (φ 1) h (H 1) T' ∧ IsCarried o T T' := by
  obtain ⟨-, N, κ, S, g, U, ν₀, v₀, hN, hκ, hS, hSt, hg, hU, hb, hν₀⟩ := hT
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  set S' : ℝ → Fin m → ℝ × ℂ → N.carrier := fun u i p => invFun κ (H u i p)
  have hS' : ∀ u, IsTubes (S' u) ∧ ∀ i p, κ (S' u i p) = H u i p := fun u =>
    hκ.exists_isTubes (hh 0 h0) (hHt u)
  have hS'0 : S' 0 = S := funext fun i => funext fun p =>
    hκ.injective (((hS' 0).2 i p).trans (hSt i p).symm)
  have hS's : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => S' q.1 i q.2 := fun i => contMDiffOn_univ.1
    (hκ.contMDiffOn_invFun (hh 0 h0) (hH i).contMDiffOn fun q _ => (hHt q.1).mem i q.2)
  subst hS'0
  obtain ⟨Φ, hΦ, hΦi, hΦ0, σ, hσ, hσ0, hσ1, hσI, hΦt, hΦg⟩ :=
    IsGoodSide.exists_moving hS's (fun u => (hS' u).1) (by norm_num) hg hU
  obtain ⟨k₀, hk₀, hk₀reg, hk₀U⟩ := IsRegularSide.of_isGoodSide hU
  let u : ℝ → N.carrier → ℝ := fun t q => k₀ ((Φ t).symm q)
  have hu : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × N.carrier => u q.1 q.2 :=
    hk₀.comp hΦi
  have hreg : ∀ t q, u t q = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (u t) q ≠ 0 := fun t q hq e =>
    hk₀reg _ hq ((isCriticalPoint_comp_diffeomorph_iff (g := k₀) (Φ t).symm).1
      ⟨(hk₀.comp (Φ t).symm.contMDiff).mdifferentiableAt (by simp), e⟩).2
  have hset : ∀ t, {q | u t q < 0} = Φ t '' U := fun t => by
    rw [← hk₀U]
    exact ((Φ t).toEquiv.image_eq_preimage_symm {q | k₀ q < 0}).symm
  have hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, κ q ∈ twoSet (W (σ t)) (φ (σ t)) h → u t q < 0 := by
    intro t _ q hq
    obtain ⟨i, ⟨s, w⟩, ⟨-, hw⟩, hpw⟩ := mem_iUnion.1 (hsub _ (hσI t) hq)
    have hw' : ‖w‖ ≤ 3 / 4 := (mem_ball_zero_iff.1 hw).le
    obtain ⟨_, _, _, -, hDU⟩ := hU
    have hqe : q = Φ t (S' 0 i (s, w)) := by
      rw [hΦt t i s w (hw'.trans (by norm_num))]
      exact hκ.injective (hpw.symm.trans ((hS' (σ t)).2 i (s, w)).symm)
    show q ∈ {q | u t q < 0}
    rw [hset, hqe]
    exact mem_image_of_mem _ (hDU (mem_iUnion.2 ⟨i, (s, w),
      ⟨trivial, mem_closedBall_zero_iff.2 hw'⟩, rfl⟩))
  obtain ⟨T', hT'⟩ := exists_isBuiltOver_of_cut (hflow 1 h1) (hh 1 h1) (hk 1 h1)
    (fun p i hp => hneg p i ((hzero 1 h1 p i).1 hp)) hκ
    (U := {q | u 1 q < 0}) ⟨u 1, hu.comp (contMDiff_const.prodMk contMDiff_id), hreg 1, rfl⟩
    fun q hq => hK 1 h1 q (by rwa [hσ1])
  have hcar : IsCarried o T T' := by
    refine IsBuiltOver.isCarried_fieldFamily (W := fun t => W (σ t)) (φ := fun t => φ (σ t))
      (k := k) (hW.comp ((hσ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
      (fun t _ => hflow _ (hσI t)) (fun t _ => hh _ (hσI t)) (fun t _ => hk _ (hσI t))
      (fun t _ p i => by simp only [hσ0]; exact hzero _ (hσI t) p i)
      (by simpa only [hσ0] using hneg) hκ hu hreg hK ?_ (by simpa only [hσ1] using hT') o
    simp only [hσ0]
    refine ⟨ν₀, v₀, hb, fun q => (hν₀ q).trans ?_⟩
    rw [hset]
    exact ⟨fun hq => ⟨q, hq, hΦ0 q⟩, fun ⟨p, hp, e⟩ => by rwa [← e, hΦ0]⟩
  obtain ⟨ν₁, v₁, hb₁, hν₁⟩ := hT'
  obtain ⟨g₁, hg₁⟩ := exists_isTubeFun (hS' 1).1 (ρ := 3 / 4) (by norm_num)
  refine ⟨T', ⟨hsub 1 h1, N, κ, S' 1, g₁, Φ 1 '' U, ν₁, v₁, hN, hκ, (hS' 1).1, (hS' 1).2, hg₁, ?_,
    hb₁, fun q => (hν₁ q).trans (by rw [hset])⟩, hcar⟩
  have := hΦg 1 g₁ (by rwa [hσ1])
  rwa [hσ1] at this

/-- **Across a slide some pieces of the tubes before it are carried to pieces of those after.** -/
theorem exists_isTubedTriple_slide [ConnectedSpace N.carrier] (hκ : IsLevelCopy κ h)
    {A B : Node M} {e : Fin A.count ≃ Fin B.count} {i j : Fin A.count} {Φ : ℂ × ℝ → M}
    (hA : A.cut = h) (hB : B.cut = h) (hAt : IsTubeSystem A.level A.tube)
    (hBt : IsTubeSystem B.level B.tube) (hs : A.IsSlideAlong B e i j Φ) {C : Set (ℂ × ℝ)}
    (hC : IsCompact C) (hCd : C ⊆ slideDomain) {r : ℝ} (hr : r < 1)
    (hsub : ∀ u ∈ Icc (0 : ℝ) 1, twoSet (W u) (φ u) h ⊆
      (⋃ l, A.tube l '' (univ ×ˢ closedBall (0 : ℂ) r)) ∪ Φ '' C)
    (h0s : twoSet (W 0) (φ 0) h ⊆ ⋃ l, A.tube l '' (univ ×ˢ ball (0 : ℂ) (3 / 4)))
    (h1s : twoSet (W 1) (φ 1) h ⊆ ⋃ l, B.tube l '' (univ ×ˢ ball (0 : ℂ) (3 / 4)))
    (o : Manifold.Orientation (𝓡 4) M) :
    ∃ T T', IsTubedTriple (W 0) (φ 0) h A.tube T ∧ IsTubedTriple (W 1) (φ 1) h B.tube T' ∧
      IsCarried o T T' := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  simp only [Node.level, hA] at hAt
  simp only [Node.level, hB] at hBt
  obtain ⟨hS, hSt⟩ := hκ.exists_isTubes (hh 0 h0) hAt
  obtain ⟨hS', hS't⟩ := hκ.exists_isTubes (hh 0 h0) hBt
  set S := fun l p => invFun κ (A.tube l p)
  set S' := fun l p => invFun κ (B.tube l p)
  have hS'e : IsTubes fun l => S' (e l) :=
    ⟨fun l => hS'.contMDiff _, fun l => hS'.periodic _, fun l => hS'.mfderiv_bijective _,
      fun a b s t w w' he => (hS'.injective _ _ s t w w' he).imp_left fun h => e.injective h⟩
  obtain ⟨U, hUsub, hU⟩ := Site.exists_isGoodSide_of_isSlideAlong hκ.contMDiff hκ.injective
    hκ.mfderiv_injective (hκ.range_eq.trans (by simp only [Node.level, hA])) hs hS hS'e hSt
    (fun l p => hS't (e l) p) hC hCd hr (ρ := 3 / 4) (by norm_num)
  obtain ⟨g, hg⟩ := exists_isTubeFun hS (ρ := 3 / 4) (by norm_num)
  obtain ⟨g', hg'⟩ := exists_isTubeFun hS'e (ρ := 3 / 4) (by norm_num)
  obtain ⟨g'', hg''⟩ := exists_isTubeFun hS' (ρ := 3 / 4) (by norm_num)
  obtain ⟨hUA, hUB⟩ := hU g g' hg hg'
  have hUB' : IsGoodSide g'' (tubeDomain S' (3 / 4)) U :=
    hUB.reparam_tubes (τ := fun _ => id) hS'e hS' e.symm (a := fun _ => 0) (ε := fun _ => 1)
      (fun _ => .inl rfl) (fun _ _ => rfl) (fun _ => surjective_id) (fun l s w => by simp)
      (by norm_num) hg' hg''
  obtain ⟨u, hu, hreg, hUu⟩ := IsRegularSide.of_isGoodSide hUA
  have hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, κ q ∈ twoSet (W t) (φ t) h → q ∈ U := fun t ht q hq =>
    let ⟨_, hp, hpq⟩ := hUsub (hsub t ht hq)
    hκ.injective hpq ▸ hp
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p i, IsLinearZero (W t) p i →
      (h p < 0 ↔ i ≤ 1) ∧ (k p < 0 ↔ i ≤ 2) := fun t ht p i hp => hneg p i ((hzero t ht p i).1 hp)
  obtain ⟨T, hT⟩ := exists_isBuiltOver_of_cut (hflow 0 h0) (hh 0 h0) (hk 0 h0) (hn 0 h0) hκ
    (.of_isGoodSide hUA) (hK 0 h0)
  obtain ⟨T', hT'⟩ := exists_isBuiltOver_of_cut (hflow 1 h1) (hh 1 h1) (hk 1 h1) (hn 1 h1) hκ
    (.of_isGoodSide hUA) (hK 1 h1)
  have hcar : IsCarried o T T' := IsBuiltOver.isCarried_fieldFamily hW hflow hh hk hzero hneg hκ
    (u := fun _ => u) (hu.comp contMDiff_snd) (fun _ => hreg)
    (fun t ht q hq => (hUu.symm ▸ hK t ht q hq : q ∈ {q | u q < 0}))
    (by rw [hUu]; exact hT) (by rw [hUu]; exact hT') o
  obtain ⟨ν, v, hb, hν⟩ := hT
  obtain ⟨ν', v', hb', hν'⟩ := hT'
  exact ⟨_, _, ⟨h0s, N, κ, S, g, U, ν, v, inferInstance, hκ, hS, hSt, hg, hUA, hb, hν⟩,
    ⟨h1s, N, κ, S', g'', U, ν', v', inferInstance, hκ, hS', hS't, hg'', hUB', hb', hν'⟩, hcar⟩

end HandleCalculus.Trisect

end
