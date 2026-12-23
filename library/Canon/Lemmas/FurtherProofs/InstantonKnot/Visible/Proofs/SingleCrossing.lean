/-
Odd closed curves are moved until they cross a surface once.
-/
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CircleMapCover
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Duals
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.CurvePush
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.LevelMoves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.OddSurfaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.OpenCollar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.TurnedPair
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.StraightCollar

/-!
# Closed curves that cross a surface once

A closed curve that is odd on a surface has the class modulo two of one that crosses the surface in
one given point.  It is made straight next to the surface, pairs of crossings are removed, and the
last one is moved.

## Main results

* `FurtherProofs.InstantonKnot.IsOdd.exists_single_crossing`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP InstantonFloer.Admissible

variable {N S : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
  [ConnectedSpace S] {u : S × ℝ → N} {w : Set N} {n : ℕ}
  {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯}

/-- A smooth function that is `1` next to zero and vanishes off an interval. -/
private theorem exists_bump : ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ᶠ t in 𝓝 0, β t = 1) ∧
    ∀ t, 1 ≤ |t| → β t = 0 := by
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  exact ⟨β, β.contDiff, β.eventuallyEq_one, fun t ht => β.zero_of_le_dist (by simpa using ht)⟩

/-- A closed curve is made straight next to a surface, and does not change off a collar. -/
theorem IsCircles.exists_straight (o : Manifold.Orientation (𝓡 3) N) (hc : IsCircles w c)
    (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u) (hi : Injective u) :
    ∃ (v : Set N) (b : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯) (P : Set S), IsCircles v b ∧ P.Finite ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), ∀ s, u (s, t) ∈ v ↔ s ∈ P) ∧ (∀ x ∉ range u, x ∈ v ↔ x ∈ w) ∧
        ∀ (ρ : PathTransport N ℤˣ) (ε : ℤˣ), HasSign ρ w ε → HasSign ρ v ε := by
  obtain ⟨θ, hθ, hJ, hreg⟩ := exists_isCollar_of_injective hu hi
  have hone := hJ.eq_one_iff
  have huc := hu.contMDiff.continuous
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  obtain ⟨F, -, hF, hFK, hFw, -⟩ := exists_diffeomorph_isTransverseCurve o hθ
    (fun y hy => by
      obtain ⟨s, rfl⟩ := (hone y).1 hy
      exact hreg s)
    (by
      rw [show {y | θ y = 1} = range fun s => u (s, 0) from ext hone]
      exact isConnected_range (huc.comp (.prodMk_left 0)))
    hc.isTransverseCurve_neg_one hu.isOpen_range.isClosed_compl fun y hy h => by
      obtain ⟨s, rfl⟩ := (hone y).1 h
      exact hy ⟨_, rfl⟩
  obtain ⟨b, -, hb⟩ := hc.exists_image (φ := F) (fun x _ => F.isLocalDiffeomorph x)
    F.injective.injOn
  have hFw' : IsTransverseCurve (𝓡 3) (fun y => Complex.exp (-(0 : ℝ) * Complex.I) * θ y)
      (F '' w) := by simpa using hFw
  have hP : {s | u (s, 0) ∈ F '' w}.Finite := by
    obtain ⟨J', P, hJ', hP, hJP⟩ := exists_straight_collar hJ hθ h1 h0 hFw'
    refine ((hP.image fun s => J' (s, 0)).preimage (f := fun s => u (s, 0)) fun s _ s' _ h =>
      congrArg Prod.fst (hi h)).subset fun s hs => ?_
    obtain ⟨s', hs'⟩ := (hJ'.eq_one_iff _).1 ((hone _).2 ⟨s, rfl⟩)
    exact ⟨s', (hJP.self_of_nhds s').1 (hs' ▸ hs), hs'⟩
  obtain ⟨Φ, Ψ, h2, h3, h4, h5, h6, h7⟩ := exists_straightening (I := 𝓡 2) hP
    (W := {p | u (p.2, p.1) ∈ F '' w}) (a := 0)
    (fun s hs => exists_crossing_graph hJ hθ h1 h0 hFw' hs) fun s hs =>
      (huc.comp continuous_swap).continuousAt (x := ((0 : ℝ), s)) |>.eventually_mem
        (hb.isCompact.isClosed.isOpen_compl.mem_nhds hs)
  obtain ⟨β, hβ, hβ1, hβ0⟩ := exists_bump
  obtain ⟨v, b', hb', hv, hx, hs⟩ := hb.exists_level_move hu hi h2 h3 h4 h5 h6
    (κ := fun t => β t * t) (hβ.mul contDiff_id) fun t ht => by simp [hβ0 t ht]
  refine ⟨v, b', _, hb', hP, ?_, fun x h => (hx x h).trans ?_, fun ρ ε h => hs ρ ε ?_⟩
  · filter_upwards [h7, hβ1] with t ht ht1 s
    rw [hv, ht1, one_mul]
    exact ht s
  · conv_lhs => rw [← hFK x h]
    exact F.injective.mem_set_image
  · exact HasSign.image_of_homotopic (f := .id N) (g := (F.toHomeomorph : C(N, N))) hF.symm
      hc.isCompact (injOn_id _) F.injective.injOn (by simpa using h)

omit [IsManifold (𝓡 3) ∞ N] [CompactSpace N] in
/-- The parity of a closed curve on a map to the circle is the value of a double cover. -/
theorem exists_isOdd_iff {E : N → ℂ} (hE : IsCircleMap E) : ∃ ρ : PathTransport N ℤˣ,
    (∀ {γ : C(Circle, N)} {m : ℤ}, HasDegree E (fun t => γ (Circle.exp (2 * Real.pi * t))) m →
      ρ.toFun (FundamentalGroup.circleLoop γ) = (-1) ^ m) ∧
    ∀ {w : Set N} {n : ℕ} {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯}, IsCircles w c →
      (IsOdd w E ↔ HasSign ρ w (-1)) := by
  obtain ⟨ρ, -, hρ⟩ := exists_pathTransport_of_isCircleMap hE
  have key {γ : C(Circle, N)} {m : ℤ}
      (hm : HasDegree E (fun t => γ (Circle.exp (2 * Real.pi * t))) m) :
      ρ.toFun (FundamentalGroup.circleLoop γ) = (-1) ^ m := by
    obtain ⟨φ, hφ, h1, h2⟩ := hm
    rw [hρ _ _ _ φ hφ fun t => h2 t, ← zero_add (1 : ℝ), h1, Int.floor_add_intCast,
      add_sub_cancel_left]
  have key' {w : Set N} {n : ℕ} {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯} {m : Fin n → ℤ}
      (hc : IsCircles w c)
      (hm : ∀ k, HasDegree E (fun t => c k (Circle.exp (2 * Real.pi * t))) (m k)) :
      HasSign ρ w ((-1) ^ ∑ k, m k) := by
    refine ⟨n, fun k => (c k : C(Circle, N)), hc.isEmbedding, hc.pairwise_disjoint, hc.eq_iUnion,
      ?_⟩
    simp_rw [fun k => key (γ := (c k : C(Circle, N))) (hm k)]
    exact (map_prod (zpowersHom ℤˣ (-1)) (fun k => Multiplicative.ofAdd (m k)) _).symm
  refine ⟨ρ, key, fun {w n c} hc => ⟨fun ⟨_, _, m, h1, h2, h3⟩ => ?_, fun h => ?_⟩⟩
  · have h4 := key' h1 h2
    rwa [h3.neg_one_zpow] at h4
  choose m hm using fun k => exists_hasDegree_circle hE (c k)
  refine ⟨n, c, m, hc, hm, ?_⟩
  by_contra h1
  have h2 := h.unique (key' hc hm)
  rw [(Int.not_odd_iff_even.1 h1).neg_one_zpow] at h2
  exact absurd h2 (by decide)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [CompactSpace N] in
/-- The degree of a map to the circle on a closed curve only depends on the class of the map. -/
theorem _root_.FurtherProofs.PropertyP.HasDegree.of_sameClassOn {E θ : N → ℂ} {γ : ℝ → N} {m : ℤ}
    (h : HasDegree E γ m) (hγ : IsClosedCurve univ γ) (hs : SameClassOn univ E θ) :
    HasDegree θ γ m := by
  obtain ⟨l, hl, h1⟩ := hs
  obtain ⟨φ, hφ, h2, h3⟩ := h
  refine ⟨fun t => φ t + l (γ t) / (2 * Real.pi),
    hφ.add (((continuousOn_univ.1 hl).comp hγ.continuous).div_const _), fun t => ?_, fun t => ?_⟩
  · simp only [h2, hγ.periodic t]
    ring
  · rw [h1 _ trivial, h3, ← Complex.exp_add]
    push_cast
    field_simp

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- The parity of a closed curve on a map to the circle only depends on the class of the map. -/
theorem IsOdd.of_sameClassOn {E θ : N → ℂ} (h : IsOdd w E) (hs : SameClassOn univ E θ) :
    IsOdd w θ := by
  obtain ⟨n, c, m, hc, hm, ho⟩ := h
  exact ⟨n, c, m, hc, fun k => (hm k).of_sameClassOn
    ⟨continuous_circle (c k), periodic_circle (c k), fun _ => trivial⟩ hs, ho⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [IsManifold (𝓡 2) ∞ S] [T2Space S]
  [CompactSpace S] [ConnectedSpace S] in
/-- The map of a collar is dual to it. -/
theorem isDual_of_isCollar_self {θ : N → ℂ} {ρ : ℝ} (hθ : IsCircleMap θ) (hJ : IsCollar θ u ρ) :
    IsDual θ u := by
  have h1 {t : ℝ} (ht : |t| < min ρ Real.pi) (s : S) : (θ (u (s, t))).im = Real.sin t := by
    rw [hJ.apply_eq s t (abs_lt.1 (ht.trans_le (min_le_left _ _))), Complex.exp_ofReal_mul_I_im]
  have h2 := lt_min hJ.pos Real.pi_pos
  refine ⟨hθ.contMDiff.continuous, hθ.norm_eq_one, hJ.eq_one_iff, fun s => ?_, fun s => ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT h2] with t ht
    rw [h1 (by rw [abs_of_pos ht.1]; exact ht.2)]
    exact Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_le (min_le_right _ _))
  · filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 h2)] with t ht
    rw [h1 (by rw [abs_of_neg ht.2]; linarith [ht.1])]
    exact Real.sin_neg_of_neg_of_neg_pi_lt ht.2 (by linarith [ht.1, min_le_right ρ Real.pi])

/-- **An odd closed curve** has the class modulo two of one that crosses the surface in one given
point, and is the same off a collar of the surface. -/
theorem IsOdd.exists_single_crossing (o : Manifold.Orientation (𝓡 3) N) {E : N → ℂ}
    (h : IsOdd w E) (hE : IsCircleMap E) (hd : IsDual E u)
    (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u) (hi : Injective u) (r : S) :
    ∃ (v : Set N) (m : ℕ) (b : Fin m → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯), IsCircles v b ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), ∀ s, u (s, t) ∈ v ↔ s = r) ∧ (∀ x ∉ range u, x ∈ v ↔ x ∈ w) ∧
        ∀ (ρ : PathTransport N ℤˣ) (ε : ℤˣ), HasSign ρ w ε → HasSign ρ v ε := by
  obtain ⟨n, c, -, hc, -⟩ := id h
  obtain ⟨v, b, P, hb, hP, hv, hx, h1⟩ := hc.exists_straight o hu hi
  obtain ⟨θ, hθ, hJ, -⟩ := exists_isCollar_of_injective hu hi
  obtain ⟨ρ, -, hρ⟩ := exists_isOdd_iff hE
  obtain ⟨_, b₁, m, hb₁, hm, h2⟩ := ((hρ hb).2 (h1 _ _ ((hρ hc).1 h))).of_sameClassOn
    (hd.sameClassOn (hu.isLocalHomeomorph.isOpenEmbedding_of_injective hi)
      (isDual_of_isCollar_self hθ hJ))
  obtain ⟨δ, hδ, hvδ⟩ := Metric.eventually_nhds_iff.1 hv
  obtain ⟨h3, h4⟩ := hb₁.isTransverseCurve_of_isCollar hθ hJ hP hδ fun t ht =>
    hvδ (by simpa using ht)
  obtain ⟨v', m', b', p, hb', hv', hx', h5⟩ := hb.exists_odd_straight hu hi hv
    (h4 ▸ (hb₁.odd_ncard_iff hθ h3 hm).2 h2)
  obtain ⟨φ, hφ, -, -, hφi⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected (I := 𝓡 2)
    isOpen_univ isPreconnected_univ (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (mem_univ r) (mem_univ p)
  obtain ⟨Φ, hΦ, hΦ0, hΦ1⟩ := hφi.exists_family
  obtain ⟨β, hβ, hβ1, hβ0⟩ := exists_bump
  obtain ⟨v₁, b₁, hb₁, hv₁, hx₁, h6⟩ := hb'.exists_level_move hu hi hΦ
    (fun p => Manifold.contMDiffAt_symm_family hΦ BoundarylessManifold.isInteriorPoint)
    (fun t s => (Φ t).symm_apply_apply s) (fun t s => (Φ t).apply_symm_apply s) hΦ0 hβ hβ0
  refine ⟨v₁, m', b₁, hb₁, ?_, fun x h => (hx₁ x h).trans ((hx' x h).trans (hx x h)),
    fun ρ ε h => h6 ρ ε (h5 ρ ε (h1 ρ ε h))⟩
  filter_upwards [hv', hβ1] with t ht ht1 s
  rw [hv₁, ht, ht1, hΦ1, ← hφ]
  exact φ.injective.eq_iff

end FurtherProofs.InstantonKnot

end
