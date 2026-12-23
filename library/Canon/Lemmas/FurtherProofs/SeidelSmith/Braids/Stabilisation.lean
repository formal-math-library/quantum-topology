import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Independence
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.DataExist
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.PairWays
import Canon.Lemmas.FurtherProofs.SeidelSmith.FibreManifold
import Canon.Lemmas.FurtherProofs.SeidelSmith.Mirror.Nested
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ClusterLinks
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Comparison
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.End
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Invariance
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.MirrorSphere
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.PairTurn
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ProductLinks
import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.Bundle

/-!
# The second Markov move

Data for a braid and for its stabilisations have the same Floer cohomology, moved by two degrees if
the new crossing is positive.  A small pair of points around zero stands for the new strands: the Lagrangian submanifold for the stabilised braid is a bundle of
spheres over that for the braid, and the two ways from it to three close points give bundles of
spheres over the ends of the two ways in the smaller fibre.

## Main results

* `SeidelSmith.nonempty_cohomology_equiv_stabilise`
-/

open Set Filter Function Topology EmbeddedKahler HeegaardFloer SymplecticKhovanov Braid
open FurtherTheory.SymplecticKhovanov FurtherProofs.SeidelSmith
open scoped ContDiff Manifold

namespace SeidelSmith

variable {n : ℕ} {i : Fin n} {δ : ℝ → Fin n → ℂ} {β : BraidGroup n}

/-- The two ways in the smaller fibre run along homotopic paths. -/
theorem exists_joinedAlong (b : Bool) (hi : i.val + 1 = n)
    (hδ : Performs (fun k => (k.val : ℝ) - n) β⁻¹ δ) {L A₁ A B₁ B : Set (Slice n)}
    {a a₁ a' b₁ b' : Slice n → ℝ}
    (hA₁ : AreJoined (fibreVolume n) (fun s => fibre n (putIn (symmetricPoints n) (δ s))) L a A₁ a₁)
    (hA : AreJoined (fibreVolume n) (fun s => fibre n (withPoint i ((s - 1 : ℝ) : ℂ))) A₁ a₁ A a')
    (hB₁ : AreJoined (fibreVolume n) (fun s => fibre n (withPoint i (passage b s))) L a B₁ b₁)
    (hB : AreJoined (fibreVolume n) (fun s => fibre n (withPoint i (((1 - s) / 2 : ℝ) : ℂ))) B₁ b₁
      B b') {γ : ℝ → Fin (2 * n) → ℂ}
    (hγ : IsBraidLoop (symmetricPoints n) (addTrivialStrands n β) γ)
    {x : UnorderedConfigurationSpace (Fin (2 * n)) ℂ} {p : Path x x} (hp : HasTrace γ p) :
    ∃ (y : UnorderedConfigurationSpace (Fin (2 * n)) ℂ) (p₀ p₁ : Path x y),
      IsConfigurationOf (withPoint i 0) y ∧ (p.trans p₀).Homotopic p₁ ∧ JoinedAlong p₀ L a A a' ∧
        JoinedAlong p₁ L a B b' := by
  have hx : IsConfigurationOf (fun k => (symmetricPoints n k : ℂ)) x := by
    have := hp 0
    rwa [p.source, Icc.coe_zero, hγ.1.2.1] at this
  have w1 : withPoint i ((-1 : ℝ) : ℂ) = fun k => (symmetricPoints n k : ℂ) := by
    simpa using withPoint_neg_one hi
  have hcq := isCentredLoop_putIn hδ
  have hcp := contDiff_withPoint (i := i) (contDiff_passage b)
  obtain ⟨y, hy⟩ : ∃ y, IsConfigurationOf (withPoint i 0) y :=
    ⟨_, injective_withPoint hi (by norm_num), rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, IsConfigurationOf (withPoint i ((1 / 2 : ℝ) : ℂ)) z :=
    ⟨_, injective_withPoint hi (by rw [Complex.ofReal_re]; norm_num), rfl⟩
  obtain ⟨q, hq⟩ := exists_hasTrace_loop hcq hx
  obtain ⟨r, hr⟩ : ∃ r : Path x y, HasTrace (fun s => withPoint i ((s - 1 : ℝ) : ℂ)) r :=
    exists_hasTrace contDiff_withPoint_left.continuous
      (fun s hs => injective_withPoint hi (re_sub_one_mem hs)) (by simpa [← w1] using hx)
      (by simpa using hy)
  obtain ⟨p', hp'⟩ : ∃ p' : Path x z, HasTrace (fun s => withPoint i (passage b s)) p' :=
    exists_hasTrace hcp.continuous (fun s hs => injective_withPoint hi (re_passage_mem hs))
      (by simpa only [passage_zero, w1] using hx) (by simpa only [passage_one] using hz)
  obtain ⟨r', hr'⟩ : ∃ r' : Path z y, HasTrace (fun s => withPoint i (((1 - s) / 2 : ℝ) : ℂ)) r' :=
    exists_hasTrace contDiff_withPoint_right.continuous
      (fun s hs => injective_withPoint hi (re_one_sub_mem hs)) (by simpa using hz)
      (by simpa using hy)
  exact ⟨y, _, _, hy, homotopic_small i hi b hδ hγ hp hq hr hp' hr',
    JoinedAlong.trans ⟨_, q, hcq.1, hq, .refl _, hA₁⟩
      ⟨_, r, contDiff_withPoint_left, hr, .refl _, hA⟩,
    JoinedAlong.trans ⟨_, p', hcp, hp', .refl _, hB₁⟩
      ⟨_, r', contDiff_withPoint_right, hr', .refl _, hB⟩⟩

/-- **The two ways with a small pair**: the bundle of spheres over a submanifold is linked to the
two bundles of spheres near three points. -/
theorem eventually_exists_linkedAlong (b : Bool) (hi : i.val + 1 = n)
    (hδ : Performs (fun k => (k.val : ℝ) - n) β⁻¹ δ) {L A₁ A B₁ B : Set (Slice n)}
    {a a₁ a' b₁ b' : Slice n → ℝ}
    (hL : IsExactPath (2 * n) (fun _ => fibre n fun k => (symmetricPoints n k : ℂ)) L fun _ => id)
    (ha : IsGrading (fibreVolume n) L a)
    (hA₁ : AreJoined (fibreVolume n) (fun s => fibre n (putIn (symmetricPoints n) (δ s))) L a A₁ a₁)
    (hA : AreJoined (fibreVolume n) (fun s => fibre n (withPoint i ((s - 1 : ℝ) : ℂ))) A₁ a₁ A a')
    (hB₁ : AreJoined (fibreVolume n) (fun s => fibre n (withPoint i (passage b s))) L a B₁ b₁)
    (hB : AreJoined (fibreVolume n) (fun s => fibre n (withPoint i (((1 - s) / 2 : ℝ) : ℂ))) B₁ b₁
      B b') :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ {γ : ℝ → Fin (2 * (n + 1)) → ℂ},
      IsBraidLoop (insertPair (symmetricPoints n) (-η) η) (addTrivialStrands (n + 1)
        (BraidGroup.inclSucc n β *
          BraidGroup.mk (n + 1) (FreeGroup.mk [(⟨i.val, by omega⟩, b)]))) γ →
      ∀ {x : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ} {p : Path x x}, HasTrace γ p →
      ∀ {g : Slice (n + 1) → ℝ} {α : ℝ},
      IsSumGrading (fun k => (symmetricPoints n k : ℂ)) η L a α g →
      ∃ (y : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ) (p₀ p₁ : Path x y)
        (b₀ b₁ : Slice (n + 1) → ℝ),
        IsConfigurationOf (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) y ∧
        (p.trans p₀).Homotopic p₁ ∧
        LinkedAlong p₀ (productSphere (fun k => (symmetricPoints n k : ℂ)) η L) g
          (clusterSphere i 1 η A) b₀ ∧
        LinkedAlong p₁ (productSphere (fun k => (symmetricPoints n k : ℂ)) η L) g
          (clusterSphere i (-1) η B) b₁ ∧
        (∀ Q ∈ A, |b₀ (clusterCore i η Q) - (a' Q + (α + if b then -1 else 1))| < 1 / 4) ∧
        ∀ Q ∈ B, |b₁ (clusterCore i η Q) - (b' Q + α)| < 1 / 4 := by
  have hn : 1 ≤ n := by omega
  have hE : ∀ᶠ η : ℝ in 𝓝[>] 0, η ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have hcq := isCentredLoop_putIn hδ
  filter_upwards [hE, eventually_linkedAlong_turn hn b hL ha,
    eventually_linkedAlong_insertPair hn hcq.1
      (fun s hs => ⟨(hcq.2.2.2 s hs).1, putIn_ne_zero hδ hs⟩) hA₁,
    eventually_linkedAlong_left i hi hA,
    eventually_linkedAlong_insertPair hn (contDiff_withPoint (contDiff_passage b)) (fun s hs =>
      ⟨injective_withPoint hi (re_passage_mem hs), withPoint_ne hi (by norm_num)
        (passage_ne_zero b s)⟩) hB₁,
    eventually_linkedAlong_right i hi hB] with η hη s1 s2 s3 s4 s5 γ hγ x p hp g α hg
  have hx : IsConfigurationOf (fun k => ((insertPair (symmetricPoints n) (-η) η k : ℝ) : ℂ)) x := by
    have := hp 0
    rwa [p.source, Icc.coe_zero, hγ.1.2.1] at this
  obtain ⟨y, z, h, q, r, p', r', hy, hh, hq, hr, hp', hr'⟩ :=
    exists_hasTrace_insertPair b hi hδ hη hx
  have H := homotopic_big i hi b hδ hη hγ hp hh hq hr hp' hr'
  -- to the left
  have t1 := s1 hh hg
  have g1 : IsSumGrading (fun k => (symmetricPoints n k : ℂ)) η L a (α + if b then -1 else 1)
      fun y => g y + if b then -1 else 1 := by
    cases b
    · simpa using hg.add_int 1
    · simpa using hg.add_int (-1)
  have e2 : (fun s => insertPair (putIn (symmetricPoints n) (δ s)) (-η : ℂ) η) =
      fun s => putIn (insertPair (symmetricPoints n) (-η) η) (δ s) := funext fun s => by
    rw [putIn_insertPair]
    push_cast
    rfl
  obtain ⟨g2, t2, g2'⟩ := s2 (e2 ▸ hq) (hcq.2.1 ▸ g1)
  have w1 : withPoint i ((-1 : ℝ) : ℂ) = fun k => (symmetricPoints n k : ℂ) := by
    simpa using withPoint_neg_one hi
  have z0 : ∑ k, (symmetricPoints n k : ℂ) = 0 := by exact_mod_cast sum_symmetricPoints n
  have z1 : ∑ k, putIn (symmetricPoints n) (δ 1) k = ∑ k, withPoint i ((-1 : ℝ) : ℂ) k := by
    rw [w1, z0, (hcq.2.2.2 1 (right_mem_Icc.2 zero_le_one)).2]
  obtain ⟨g3, t3, g3'⟩ := s3 hr (g2'.congr z1)
  rw [← productSphere_congr z1] at t3
  have q0 : putIn (symmetricPoints n) (δ 0) = fun k => (symmetricPoints n k : ℂ) := hcq.2.1
  simp only [q0] at t2
  -- to the right
  have p0 : withPoint i (passage b 0) = fun k => (symmetricPoints n k : ℂ) := by
    rw [passage_zero, w1]
  obtain ⟨g4, t4, g4'⟩ := s4 hp' (p0 ▸ hg)
  simp only [passage_one, p0] at t4 g4'
  obtain ⟨g5, t5, g5'⟩ := s5 hr' g4'
  exact ⟨y, _, _, g3, g5, hy, H, t1.trans (t2.trans t3), t4.trans t5,
    g3', g5'⟩

/-- The Lagrangian submanifolds of nested matchings over symmetric points. -/
theorem eq_mirror_of_isNested {m : ℕ} (hm : 1 ≤ m) {t : Fin (2 * m) → ℝ} (ht : StrictMono t)
    (hr : ∀ k, t k.rev = -t k) {L : Set (Slice m)} (hL : IsNestedMatchingLagrangian m t L) :
    IsExactPath (2 * m) (fun _ => fibre m fun k => (t k : ℂ)) L (fun _ => id) ∧ IsPreconnected L ∧
      L = {y | y ∈ fibre m (fun k => (t k : ℂ)) ∧ mirror m y = y} := by
  have h0 := sum_eq_zero_of_symmetric hr
  have h1 := isExactPath_of_isNested hL
  have h2 : IsPreconnected L := by
    obtain ⟨h, -⟩ := simplyConnected_of_isSpherePower (isSpherePower_of_isNested hL)
    exact isPreconnected_iff_preconnectedSpace.2 inferInstance
  exact ⟨h1, h2, eq_of_isNested hm ht hr hL⟩

/-- **The ways of the second Markov move.**  Two ways lead from data for a braid to two submanifolds
over `withPoint i 0`, and with a small pair of points two ways lead from data for its stabilisation
to the bundles of spheres over these. -/
theorem exists_data_ways (b : Bool) (i : Fin n) (hi : i.val + 1 = n) (β : BraidGroup n) :
    ∃ (D : InvariantData n β) (A B : Set (Slice n)) (a a' : Slice n → ℝ)
      (x y : UnorderedConfigurationSpace (Fin (2 * n)) ℂ) (p : Path x x) (p₀ p₁ : Path x y),
      HasTrace D.loop p ∧ (p.trans p₀).Homotopic p₁ ∧ IsConfigurationOf (withPoint i 0) y ∧
      JoinedAlong p₀ D.lagrangian D.grading A a ∧ JoinedAlong p₁ D.lagrangian D.grading B a' ∧
      (IsExactPath (2 * n) (fun _ => fibre n (withPoint i 0)) A (fun _ => id) ∧
        IsGrading (fibreVolume n) A a) ∧
      (IsExactPath (2 * n) (fun _ => fibre n (withPoint i 0)) B (fun _ => id) ∧
        IsGrading (fibreVolume n) B a') ∧
      (∀ y ∈ A ∩ B, tangent A y ⊓ tangent B y = ⊥) ∧
      ∀ᶠ η : ℝ in 𝓝[>] 0, ∃ (D' : InvariantData (n + 1) (BraidGroup.inclSucc n β *
          BraidGroup.mk (n + 1) (FreeGroup.mk [(⟨i.val, by omega⟩, b)])))
        (x y : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ) (p : Path x x) (p₀ p₁ : Path x y)
        (α : ℝ) (b₀ b₁ : Slice (n + 1) → ℝ),
        HasTrace D'.loop p ∧ (p.trans p₀).Homotopic p₁ ∧
        IsConfigurationOf (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) y ∧
        LinkedAlong p₀ D'.lagrangian D'.grading (clusterSphere i 1 η A) b₀ ∧
        LinkedAlong p₁ D'.lagrangian D'.grading (clusterSphere i (-1) η B) b₁ ∧
        (∀ Q ∈ A, |b₀ (clusterCore i η Q) - (a Q + (α + if b then -1 else 1))| < 1 / 4) ∧
        ∀ Q ∈ B, |b₁ (clusterCore i η Q) - (a' Q + α)| < 1 / 4 := by
  have hn : 1 ≤ n := by omega
  have hs := strictMono_symmetricPoints n
  have hs' : Injective fun k => (symmetricPoints n k : ℂ) :=
    Complex.ofReal_injective.comp hs.injective
  -- the data of the braid
  obtain ⟨D, hD⟩ := exists_invariantData hn hs (sum_symmetricPoints n) β
  obtain ⟨hL, hc, hLM⟩ := eq_mirror_of_isNested hn hs symmetricPoints_rev
    (hD ▸ D.isNestedMatchingLagrangian)
  have hl : IsBraidLoop (symmetricPoints n) (addTrivialStrands n β) D.loop := hD ▸ D.isBraidLoop
  obtain ⟨δ, hδ⟩ := exists_motion_of_braid (t := fun k : Fin n => (k.val : ℝ) - n)
    (fun k l h => by
      have : (k.val : ℝ) < l.val := by exact_mod_cast h
      simpa using this) β⁻¹
  replace hδ : Performs (fun k => (k.val : ℝ) - n) β⁻¹ δ := hδ
  obtain ⟨A₁, A, B₁, B, a₁, a, b₁, b', hA₁, hA, hB₁, hB, ht⟩ :=
    exists_small_ways b hi hδ hL D.isGrading
  have hx : IsConfigurationOf (fun k => (symmetricPoints n k : ℂ))
      (UnorderedConfigurationSpace.mk ⟨_, hs'⟩) := ⟨hs', rfl⟩
  obtain ⟨p, hp⟩ := exists_hasTrace_loop hl.1 hx
  obtain ⟨y, p₀, p₁, hy, H, h₀, h₁⟩ := exists_joinedAlong b hi hδ hA₁ hA hB₁ hB hl hp
  have hA' := areJoined_right hA
  have hB' := areJoined_right hB
  simp only [sub_self, Complex.ofReal_zero] at hA'
  simp only [sub_self, zero_div, Complex.ofReal_zero] at hB'
  refine ⟨D, A, B, a, b', _, y, p, p₀, p₁, hp, H, hy, h₀, h₁, hA', hB', ht, ?_⟩
  have hE : ∀ᶠ η : ℝ in 𝓝[>] 0, η ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hE, eventually_exists_linkedAlong b hi hδ hL D.isGrading hA₁ hA hB₁ hB]
    with η hη hlink
  -- the data of the stabilised braid
  have hη' : η ∈ Ioo (0 : ℝ) 1 := ⟨hη.1, by linarith [hη.2]⟩
  have hT := strictMono_insertPair (n := n) hη'
  obtain ⟨D', hD'⟩ := exists_invariantData (by omega) hT
    (sum_eq_zero_of_symmetric (insertPair_rev η))
    (BraidGroup.inclSucc n β * BraidGroup.mk (n + 1) (FreeGroup.mk [(⟨i.val, by omega⟩, b)]))
  have hl' : IsBraidLoop (insertPair (symmetricPoints n) (-η) η) (addTrivialStrands (n + 1)
      (BraidGroup.inclSucc n β * BraidGroup.mk (n + 1) (FreeGroup.mk [(⟨i.val, by omega⟩, b)])))
      D'.loop := hD' ▸ D'.isBraidLoop
  have hLM' : D'.lagrangian =
      productSphere (fun k => (symmetricPoints n k : ℂ)) η D.lagrangian := by
    rw [hLM, ← mirror_eq_productSphere_symmetricPoints hn hη.1.ne']
    exact (eq_mirror_of_isNested (by omega) hT (insertPair_rev η)
      (hD' ▸ D'.isNestedMatchingLagrangian)).2.2
  obtain ⟨α, hα⟩ := exists_isSumGrading hn hs' (η := η) (by exact_mod_cast hη.1.ne')
    (fun k h => by
      have h1 := one_le_sq_symmetricPoints k
      have h2 : symmetricPoints n k ^ 2 = η ^ 2 := by exact_mod_cast h
      nlinarith [hη.1, hη.2])
    (A := D.lagrangian) (hL.mapsTo 0 (left_mem_Icc.2 zero_le_one)) hc D.isGrading
    (hLM' ▸ D'.isGrading)
  have hx' : IsConfigurationOf (fun k => ((insertPair (symmetricPoints n) (-η) η k : ℝ) : ℂ))
      (UnorderedConfigurationSpace.mk ⟨_, Complex.ofReal_injective.comp hT.injective⟩) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ := exists_hasTrace_loop hl'.1 hx'
  obtain ⟨Y, P₀, P₁, b₀, b₁', hY, H', k₀, k₁, n₀, n₁⟩ := hlink hl' hP hα
  exact ⟨D', _, Y, P, P₀, P₁, α, b₀, b₁', hP, H', hY, hLM' ▸ k₀, hLM' ▸ k₁, n₀, n₁⟩

/-- Some data for a braid and for its stabilisation have the same Floer cohomology. -/
theorem exists_data_stabilise (b : Bool) (i : Fin n) (hi : i.val + 1 = n) (β : BraidGroup n) :
    ∃ (D : InvariantData n β) (D' : InvariantData (n + 1) (BraidGroup.inclSucc n β *
      BraidGroup.mk (n + 1) (FreeGroup.mk [(⟨i.val, by omega⟩, b)]))),
      ∀ k, Nonempty (D.floer.cohomology k ≃ₗ[ZMod 2]
        D'.floer.cohomology (k + if b then 2 else 0)) := by
  have hn : 1 ≤ n := by omega
  obtain ⟨D, A, B, a, a', x, y, p, p₀, p₁, hp, H, hy, h₀, h₁, hA, hB, ht, hlink⟩ :=
    exists_data_ways b i hi β
  obtain ⟨Z, _, _, _, _, j, hj, hjr⟩ := exists_isKahlerEmbedding_fibre hn hy.choose
  obtain ⟨η, ⟨D', X, Y, P, P₀, P₁, α, b₀, b₁, hP, H', hY, k₀, k₁, n₀, n₁⟩, Ψ, hΨ, hKA, hKB, hend⟩ :=
    (hlink.and (exists_cohomology_equiv_cluster i hi hA.1 hA.2 hB.1 hB.2 ht hj hjr)).exists
  obtain ⟨X, _, _, _, _, ι, hι, hιr⟩ :=
    exists_isKahlerEmbedding_fibre (n := n + 1) (by omega) hY.choose
  obtain ⟨J', C', deg', J, C, deg, c1, c2, c3, c4, c5, c6, c7, c8, e⟩ :=
    hend X ι b₀ b₁ (α + if b then -1 else 1) α (if b then 2 else 0) hι hιr k₀.isGrading
      k₁.isGrading n₀ n₁ (by cases b <;> norm_num)
  refine ⟨D, D', fun k => ?_⟩
  obtain ⟨e₁⟩ := nonempty_cohomology_equiv_of_joinedAlong hn D hp H h₀ h₁ ht hy hj hjr c1 c2 c3 c4 k
  obtain ⟨e₂⟩ := nonempty_cohomology_equiv_of_linkedAlong (by omega) D' hP H' k₀ k₁ hY hΨ hKA hKB hι
    hιr c5 c6 c7 c8 (k + if b then 2 else 0)
  obtain ⟨e₃⟩ := e k
  exact ⟨(e₂.trans (e₃.trans e₁.symm)).symm⟩

/-- **The second Markov move**: a positive crossing moves the Floer cohomology by two degrees, and a
negative one leaves it where it is. -/
theorem nonempty_cohomology_equiv_stabilise (b : Bool) (i : Fin n) (hi : i.val + 1 = n)
    (D : InvariantData n β) (D' : InvariantData (n + 1) (BraidGroup.inclSucc n β *
      BraidGroup.mk (n + 1) (FreeGroup.mk [(⟨i.val, by omega⟩, b)]))) (k : ℤ) :
    Nonempty (D.floer.cohomology k ≃ₗ[ZMod 2] D'.floer.cohomology (k + if b then 2 else 0)) := by
  obtain ⟨D₁, D₁', h⟩ := exists_data_stabilise b i hi β
  obtain ⟨e₁⟩ := nonempty_cohomology_equiv_of_data (by omega) D D₁ k
  obtain ⟨e₂⟩ := h k
  obtain ⟨e₃⟩ := nonempty_cohomology_equiv_of_data (by omega) D₁' D' (k + if b then 2 else 0)
  exact ⟨(e₁.trans e₂).trans e₃⟩

end SeidelSmith
