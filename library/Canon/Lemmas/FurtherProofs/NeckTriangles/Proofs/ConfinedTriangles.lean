/-
The low triangles of long necks lie in the image of the map from the product with the torus.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.LimitTriangle
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TriangleRegions

/-!
# The triangles of long necks are confined

Far along a sequence of long necks the outer parts of the low triangles follow a low triangle of the
triple, and their sums a holomorphic triangle of the torus, which is off the marked points when the
first crosses the centre of the neck.  About these crossings the low triangles are near a crossing
tuple with sum off the marked points, and elsewhere they are split.  So the low triangles of all
long necks lie in the image of the map from the product with the torus.

## Main results

* `FurtherProofs.NeckTriangles.TripleSetup.exists_forall_mem_target`: the sequence.
* `FurtherProofs.NeckTriangles.TripleSetup.hasConfinedTriangles`: all long necks.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

/-- What holds eventually near every point of a compact set holds eventually on the set. -/
theorem eventually_forall_of_isCompact {α β : Type*} [TopologicalSpace β] {l : Filter α} {A : Set β}
    (hA : IsCompact A) {P : α → β → Prop}
    (h : ∀ y ∈ A, ∀ᶠ p : α × β in l ×ˢ 𝓝 y, P p.1 p.2) : ∀ᶠ a in l, ∀ y ∈ A, P a y :=
  (Eventually.curry (hA.mem_prod_nhdsSet_of_forall h)).mono fun _ h => h.self_of_nhdsSet

/-- A point of the torus off a closed set has a disc about a point over it that is off the set. -/
theorem exists_closedBall_notMem {N : Set AngleTorus} (hN : IsClosed N) {e : AngleTorus}
    (he : e ∉ N) : ∃ (w : ℂ) (η : ℝ), η ≤ 1 ∧ (∀ y ∈ closedBall w η, AngleTorus.proj y ∉ N) ∧
      AngleTorus.proj '' ball w η ∈ 𝓝 e := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective e.1
  obtain ⟨b, hb⟩ := Circle.exp_surjective e.2
  obtain ⟨w, rfl⟩ : ∃ w, AngleTorus.proj w = e := ⟨⟨a, b⟩, Prod.ext ha hb⟩
  obtain ⟨η, hη, hsub⟩ := nhds_basis_closedBall.mem_iff.1
    ((hN.isOpen_compl.preimage AngleTorus.continuous_proj).mem_nhds he)
  refine ⟨w, min η 1, min_le_right _ _, fun y hy =>
    hsub (closedBall_subset_closedBall (min_le_left _ _) hy), ?_⟩
  exact isOpenMap_proj.image_mem_nhds (ball_mem_nhds w (lt_min hη one_pos))

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}

/-- The points at which a low triangle crosses the centre. -/
theorem NeckPoint.finite_crossings (S : NeckPoint Δ J K V)
    {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hU : IsLowTriangle K (V 0 1) (V 1 2) (V 0 2) 0 U) :
    {z ∈ ball (0 : ℂ) 1 | S.coord.point 0 ∈ points (diskExtension U z)}.Finite := by
  obtain ⟨_, -, _, -, _, -, ψ, _, -, -, hU⟩ := hU
  obtain ⟨-, τ, -, hfam⟩ := S.regular_family
  have hp : S.coord.point 0 ∉ circleUnion D := fun h =>
    disjoint_left.1 S.disjoint (S.coord.point_mem 0) (Or.inl h)
  obtain ⟨n, hn, -⟩ := existsUnique_isTriangleMultiplicity (D.notMem_circle hp 0)
    (D.notMem_circle hp 1) (D.notMem_circle hp 2) ψ
  exact (Δ.finite_and_ncard_le_of_triangle hfam hU hp (fun q ⟨k, hk⟩ => S.mem_nearDiagonal _
    ⟨_, mem_points_mk.2 ⟨k, hk⟩, S.coord.point_mem 0⟩) hn).1

/-- **Far along a sequence of long necks** the low triangles are confined. -/
theorem TripleSetup.exists_forall_mem_target (S : TripleSetup Δ J K V T) (hk : D.k = 1)
    (h0 : ∀ x y v, T.triangleIndex x y v ≤ 0) (hT : T.IsThin) {B : ℝ} {C : ℝ≥0}
    {O : Set (SymmetricProductSpace D.Surface D.d)} (hO : IsOpen O)
    (hSO : ∀ ξ ∈ S.crossings, ξ ∈ O) {ρ t : ℕ → ℝ} {x : D.Generator 0 1} {y : D.Generator 1 2}
    {v : D.Generator 0 2} (hx : x ∈ V 0 1) (hy : y ∈ V 1 2) (hv : v ∈ V 0 2)
    (X : ∀ n, NeckTriangle S B C O (ρ n) (t n) x y v) {k M : ℕ} {δ : ℕ → ℝ}
    (hX : ∀ n, (X n).IsBounded k M (δ n)) (hδ : Tendsto δ atTop (𝓝 0))
    (ht : Tendsto t atTop (𝓝 0)) :
    ∃ n, ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension (X n).u z ∈ (X n).Θ.target := by
  classical
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  obtain ⟨φ, U, e₀, F, hφ, hU, he₀, hF, hlim, hcross⟩ :=
    S.exists_limit hk h0 hx hy hv X hX hδ ht
  set W := diskExtension U with hW
  have hWc : ContinuousOn W (closedBall 0 1) := MultiplicityUnique.continuousOn_diskExtension U
  have hec : ContinuousOn (diskExtension e₀) (closedBall 0 1) :=
    MultiplicityUnique.continuousOn_diskExtension e₀
  have hval : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ z' : closedBall (0 : ℂ) 1, (z' : ℂ) = z ∧ W z = U z' ∧
      diskExtension e₀ z = e₀ z' := fun z hz =>
    ⟨⟨z, hz⟩, rfl, StripDisc.diskExtension_apply hz, StripDisc.diskExtension_apply hz⟩
  have hfin := S.finite_crossings hU
  set A := hfin.toFinset with hA
  have hAmem : ∀ a, a ∈ A ↔ a ∈ ball (0 : ℂ) 1 ∧ S.coord.point 0 ∈ points (W a) := fun a => by
    rw [hA, hfin.mem_toFinset, mem_ofPred_eq]
  -- the triangle of the torus at the crossings
  have hdisc : ∀ a ∈ A, ∃ (w : ℂ) (η : ℝ), η ≤ 1 ∧
      (∀ y ∈ closedBall w η, AngleTorus.proj y ∉ markDiscs T.mark (2 * T.radius)) ∧
      AngleTorus.proj '' ball w η ∈ 𝓝 (diskExtension e₀ a) := fun a ha => by
    obtain ⟨ha1, hac⟩ := (hAmem a).1 ha
    obtain ⟨z', rfl, h1, h2⟩ := hval a (ball_subset_closedBall ha1)
    refine exists_closedBall_notMem (isCompact_markDiscs T.mark _).isClosed ?_
    rw [h2]
    exact S.triangle_notMem e₀ he₀ U hU z' (h1 ▸ hac)
  choose! w η hη hwN hwe using hdisc
  obtain ⟨s, r, hs, hr, hr4, hAprop, hAfar⟩ := exists_crossing_balls S.target hWc isOpen_ball
    ball_subset_closedBall (C := A) (O := O) (fun a ha => ((hAmem a).1 ha).1) (fun a ha => by
      obtain ⟨ha1, hac⟩ := (hAmem a).1 ha
      obtain ⟨z', rfl, h1, -⟩ := hval a (ball_subset_closedBall ha1)
      have hξ := S.triangle_mem_crossings U hU z' (h1 ▸ hac)
      rw [← h1] at hξ
      obtain ⟨-, h2, h3⟩ := S.points_crossing _ hξ
      exact exists_isCrossingRegion S.coord S.target hO hac h2 h3 (hSO _ hξ))
    (fun z hz hzc => by
      obtain ⟨R, hR, hlt⟩ := S.time_lt
      obtain ⟨z', rfl, h1, -⟩ := hval z hz
      exact (hAmem _).2 ⟨mem_ball_zero_iff.2 ((hlt U hU z' (h1 ▸ hzc)).trans_lt hR), hzc⟩)
    (isCompact_closedBall 0 1) subset_rfl (fun z hz => absurd hz.1 hz.2) hF
    (G := fun a => diskExtension e₀ ⁻¹' (AngleTorus.proj '' ball (w a) (η a))) (fun a ha =>
      (hec.continuousAt (closedBall_mem_nhds_of_mem ((hAmem a).1 ha).1)).preimage_mem_nhds
        (hwe a ha))
  choose! hball hsph R L hWR hR using hAprop
  have h12 := isOpen_and_nonempty_annulus S.target (half_pos hr).le (half_lt_self hr)
    (by linarith)
  have h34 := isOpen_and_nonempty_annulus S.target (a := 1 / 2) (b := 3 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨q₁, hq₁, hnear₁⟩ := hcross h12.1 h12.2 (half_pos hr) fun q hq =>
    ⟨hq.1, hq.2.1, by linarith [hq.2.2]⟩
  obtain ⟨q₂, hq₂, hnear₂⟩ := hcross h34.1 h34.2 (r := 1 / 2) (by norm_num) fun q hq =>
    ⟨hq.1, hq.2.1, by linarith [hq.2.2]⟩
  -- on the circles the parts follow the limits
  have hsphere : ∀ᶠ n in atTop, ∀ a ∈ A, ∀ z ∈ sphere a s,
      IsOuterNeckTuple (X (φ n)).c S.coord (X (φ n)).β (t (φ n)) r (diskExtension (X (φ n)).u z) ∧
      (X (φ n)).outer z ∈ R a ∧ (X (φ n)).sum z ∈ AngleTorus.proj '' closedBall (w a) (η a) := by
    refine (Finset.eventually_all A).2 fun a ha =>
      eventually_forall_of_isCompact (isCompact_sphere a s) fun z hz => ?_
    obtain ⟨hz1, hzG⟩ := hball a ha (closedBall_subset_closedBall (by linarith)
      (sphere_subset_closedBall hz))
    obtain ⟨h1, h2, h3⟩ := hlim z ⟨hz1, (hsph a ha z hz).1⟩
    filter_upwards [h1, h2.eventually (((hR a ha).isOpen.inter
      (isOpen_setOf_forall_lt S.target (r := r) (by linarith))).mem_nhds
        ⟨hWR a ha z (closedBall_subset_closedBall (by linarith) (sphere_subset_closedBall hz)),
          hAfar z (ball_subset_closedBall hz1) (hsph a ha z hz).2⟩),
      h3.eventually ((isOpenMap_proj _ isOpen_ball).mem_nhds hzG)] with p hp1 hp2 hp3
    exact ⟨(X _).isNeckTriple.toIsNeckCoordinate.isOuterNeckTuple_of_outerPart hp1.split hp1.near
      fun b hb hbs => (hp2.2 b hb hbs).le, hp2.1, image_mono ball_subset_closedBall hp3⟩
  have hpow : ∀ (m : ℕ) {b : ℝ}, m ≠ 0 → 0 < b → ∀ᶠ n in atTop, t (φ n) ^ m < b := fun m b hm hb =>
    ((ht.comp hφ.tendsto_atTop).pow m).eventually_lt_const (by rwa [zero_pow hm])
  obtain ⟨n, ⟨hn, h₁, h₂⟩, htr, htq⟩ := ((hsphere.and ((hnear₁ (s / 4) (by positivity)).and
    (hnear₂ (s / 4) (by positivity)))).and ((hpow 3 (by norm_num) hr).and
      (hpow 4 (by norm_num) (half_pos hr)))).exists
  refine ⟨φ n, fun z hz => ?_⟩
  have hC := (X (φ n)).isNeckTriple.toIsNeckCoordinate
  have hband : ∀ {q : D.Surface} {a b : ℝ}, q ∈ (S.coord.coord 0).source →
      t (φ n) ^ 4 < ‖S.coord.coord 0 q‖ → a < ‖S.coord.coord 0 q‖ → ‖S.coord.coord 0 q‖ < b →
      oldMap (X (φ n)).c q ∈ neckBand (X (φ n)).c S.coord a b := fun hq h4 ha hb =>
    (oldMap_mem_neckBand_iff (hC.shrunk.mem_oldMap_source fun h => by
      linarith [h.2, hC.four_mul_le_pow (m := 4) (by norm_num), pow_pos hC.pos 20])).2 ⟨hq, ha, hb⟩
  by_cases hfree : ∀ a ∈ A, s ≤ dist z a
  · refine (hX (φ n)).mem_target_outside hT A.finite_toSet htr (by linarith)
      (fun a ha z hz => (hn a ha z hz).1) (hband hq₁.1 (htq.trans hq₁.2.1) (htq.trans hq₁.2.1)
        hq₁.2.2) (fun z hz hzA hzq => ?_) hz hfree
    by_cases hz1 : ‖z‖ = 1
    · exact ((X (φ n)).isEdgeTuple_iUnion hz1).notMem_neckBand hC
        (hC.four_mul_le_pow (m := 4) (by norm_num)) hzq
        (hband hq₁.1 (htq.trans hq₁.2.1) (htq.trans hq₁.2.1) hq₁.2.2)
    obtain ⟨z₀, hz₀, hzq₀, hd⟩ := h₁ z
      (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne hz1)) hzq
    obtain ⟨a, ha, hza⟩ : ∃ a ∈ A, dist z₀ a < s / 2 := by
      by_contra h
      push Not at h
      linarith [hAfar z₀ (ball_subset_closedBall hz₀) h q₁ hzq₀ hq₁.1, hq₁.2.2]
    linarith [dist_triangle z z₀ a, hzA a ha]
  · push Not at hfree
    obtain ⟨a, ha, hza⟩ := hfree
    refine (hX (φ n)).mem_target_inside hs ((closedBall_subset_closedBall (by linarith)).trans
      fun z hz => (hball a ha hz).1) (hR a ha) (fun z hz => ⟨(hn a ha z hz).1, (hn a ha z hz).2.1⟩)
      (hband hq₂.1 (by linarith [hq₂.2.1]) hq₂.2.1 hq₂.2.2) (fun z hz hzq => ?_) (hη a ha)
      (hwN a ha) (fun z hz => (hn a ha z hz).2.2) (mem_closedBall.2 hza.le)
    obtain ⟨z₀, -, hzq₀, hd⟩ := h₂ z
      (hball a ha (closedBall_subset_closedBall (by linarith) hz)).1 hzq
    have hwz := hWR a ha z₀ (mem_closedBall.2 (by
      linarith [dist_triangle_left z₀ a z, mem_closedBall.1 hz]))
    rcases ((hR a ha).points_mem _ hwz).2 q₂ hzq₀ with ⟨-, h⟩ | ⟨-, h⟩
    · linarith [hq₂.2.1]
    · exact h ⟨hq₂.1, by linarith [hq₂.2.2]⟩

/-- A bounded triangle is bounded for larger squares. -/
theorem NeckTriangle.IsBounded.mono {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0}
    {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {x : D.Generator 0 1}
    {y : D.Generator 1 2} {v : D.Generator 0 2} {X : NeckTriangle S B C O ρ t x y v} {k M : ℕ}
    {δ δ' : ℝ} (h : X.IsBounded k M δ) (hδ : δ ≤ δ') : X.IsBounded k M δ' :=
  ⟨h.exists_class, h.area_le, h.exists_lift, fun q hq => (h.exists_squares q hq).imp
    fun _ hZ z hz hzZ => hZ z hz fun i => hδ.trans_lt (hzZ i)⟩

/-- **The low triangles of all long necks are confined** when they are bounded for small squares. -/
theorem TripleSetup.eventually_mem_target (S : TripleSetup Δ J K V T) (hk : D.k = 1)
    (h0 : ∀ x y v, T.triangleIndex x y v ≤ 0) (hT : T.IsThin) {B : ℝ} {C : ℝ≥0}
    {O : Set (SymmetricProductSpace D.Surface D.d)} (hO : IsOpen O)
    (hSO : ∀ ξ ∈ S.crossings, ξ ∈ O) {x : D.Generator 0 1} {y : D.Generator 1 2}
    {v : D.Generator 0 2} (hx : x ∈ V 0 1) (hy : y ∈ V 1 2) (hv : v ∈ V 0 2) (k M : ℕ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0,
      ∀ X : NeckTriangle S B C O p.1 p.2 x y v, X.IsBounded k M δ →
        ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension X.u z ∈ X.Θ.target := by
  by_contra hcon
  have key : ∀ n : ℕ, ∃ (p : ℝ × ℝ) (X : NeckTriangle S B C O p.1 p.2 x y v),
      p.2 ∈ Ioo (0 : ℝ) (1 / (n + 1)) ∧ X.IsBounded k M (1 / (n + 1)) ∧
        ¬ ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension X.u z ∈ X.Θ.target := fun n => by
    have hn : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
    obtain ⟨δ, hδ, hδn⟩ := ((not_eventually.1 hcon).and_eventually (Ioo_mem_nhdsGT hn)).exists
    obtain ⟨p, hp, hpn⟩ := ((not_eventually.1 hδ).and_eventually
      (tendsto_snd.eventually (Ioo_mem_nhdsGT hn))).exists
    push Not at hp
    obtain ⟨X, hX, z, hz, hzX⟩ := hp
    exact ⟨p, X, hpn, hX.mono hδn.2.le, fun h => hzX (h z hz)⟩
  choose p X hp hX hbad using key
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨n, hn⟩ := S.exists_forall_mem_target hk h0 hT hO hSO hx hy hv X hX hlim
    (squeeze_zero (fun n => (hp n).1.le) (fun n => (hp n).2.le) hlim)
  exact hbad n hn

/-- **The triangles of long necks are confined.** -/
theorem TripleSetup.hasConfinedTriangles (S : TripleSetup Δ J K V T) (hk : D.k = 1) {N : ℕ}
    (hN : HasLowTriangleBound D V N) {b : ℕ → ℕ} (hb : T.HasOldTriangles b) (hT : T.IsThin)
    (h0 : ∀ x y v, T.triangleIndex x y v ≤ 0) : S.HasConfinedTriangles := by
  intro B C O hO hSO
  have h₁ := (D.pair 0 1 (by decide)).finite_generator
  have h₂ := (D.pair 1 2 (by decide)).finite_generator
  have h₃ := (D.pair 0 2 (by decide)).finite_generator
  have key : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i : V 0 1 × V 1 2 × V 0 2 × Fin (N + 1),
      ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0,
        ∀ X : NeckTriangle S B C O p.1 p.2 i.1.1 i.2.1.1 i.2.2.1.1,
          X.IsBounded i.2.2.2 (N + b N) δ →
            ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension X.u z ∈ X.Θ.target :=
    eventually_all.2 fun i =>
      S.eventually_mem_target hk h0 hT hO hSO i.1.2 i.2.1.2 i.2.2.1.2 _ _
  obtain ⟨δ, hδ, hδ0⟩ := (key.and self_mem_nhdsWithin).exists
  filter_upwards [eventually_isBounded S hk hN hb hT B C O hδ0, eventually_all.2 hδ]
    with p hp hp' χ c hc hdis β Δ' J' K' Θ hneck e e₁ e₂ n hn hne u
      ⟨x', ⟨x, hx, hx'⟩, y', ⟨y, hy, hy'⟩, v', ⟨v, hv, hv'⟩, ψ', μ, hμ, hμn, hu⟩ z
  set X : NeckTriangle S B C O p.1 p.2 x y v :=
    ⟨χ, c, hc, hdis, β, Δ', J', K', Θ, hneck, ![e, e₁, e₂], x', y', v', hx', hy', hv', ψ', μ, hμ,
      hμn.trans hn, hμn.trans hne, u, hu⟩ with hX
  obtain ⟨k, hkN, hXk⟩ := hp x hx y hy v hv X
  have h := hp' (⟨x, hx⟩, ⟨y, hy⟩, ⟨v, hv⟩, ⟨k, Nat.lt_succ_of_le hkN⟩) X hXk z z.2
  rwa [StripDisc.diskExtension_apply z.2] at h

end FurtherProofs.NeckTriangles

end
