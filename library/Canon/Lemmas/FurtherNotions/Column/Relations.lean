/-
The relative skein relations of a region of a three-manifold with a column, off a cocore of the
dent. -/
import Canon.Lemmas.FurtherNotions.Column.Lines
import Canon.Lemmas.Skein.Relative.BallSqueeze
import Canon.Lemmas.Skein.Relative.IsoGeneric
import Canon.Lemmas.Skein.Relative.RelationsPush

/-!
# The relative skein relations off a cocore

Let `Φ : plane × [0, 1] → W` be a column in a three-manifold, and `N` a region of `W` with framed
points which miss the cocores of the dent, the vertical segments over the points `w` of the open
unit disc at the heights `[3/4, 1]`.  Every relative skein triple of `N` is, up to isotopy of each
of its three links, a relative skein triple of the complement of one of the cocores, and likewise
every union with a trivial knot:

* the coordinate ball of the relation is squeezed, inside the interior of `N`, into a small
  ball which lies over no point of a small disc `closedBall w₀ ρ`
  (`Skein.IsOrientedBall.exists_diffeomorph_family_squeeze`);
* a point `w` of that disc is chosen over which no centre line of the bands passes
  (`FurtherNotions.Column.IsColumn.exists_pair_cores_forall_not`);
* the bands are made narrow off the ball until the links miss the cocore over `w`
  (`Skein.IsRelSkeinTripleAt.exists_isRelSkeinTriple_diff`,
  `Skein.IsRelLinkParam.exists_isRelTrivialUnion_diff`).

## Main results

* `FurtherNotions.Column.IsColumn.exists_isRelSkeinTriple_diff_cocore`: the Kauffman relation off a
  cocore.
* `FurtherNotions.Column.IsColumn.exists_isRelTrivialUnion_diff_cocore`: the trivial component relation
  off a cocore. -/

open Set Function Skein
open scoped Manifold ContDiff

namespace FurtherNotions.Column

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W} [T2Space W] [IsManifold I ∞ W]
  {o : Manifold.Orientation I W} {k : ℕ} {ξ : Fin k → ℝ → W} {N : Set W}

/-- The ends of the rectangles of a parametrised relative framed link whose framed points miss a
cocore miss this cocore. -/
theorem end_notMem_cocore {w : EuclideanSpace ℝ (Fin 2)}
    (hlow : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ cocore Φ w) {n m : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (hp : IsRelLinkParam I N ξ b a) (j : Fin m) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : a j (0, t) ∉ cocore Φ w ∧ a j (1, t) ∉ cocore Φ w := by
  obtain ⟨i, i', hii⟩ := hp.2.2.2.2.2.2.2.1 j
  rw [(hii t ht).1, (hii t ht).2]
  exact ⟨hlow i (-t) ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩, hlow i' t ht⟩

namespace IsColumn

/-- **A coordinate ball is squeezed off the lines over a small disc.**  Let `φ` be an oriented
coordinate ball of `W` whose standard ball lies in the interior of the region `N`.  There are a
closed disc `closedBall w₀ ρ` inside the open unit disc, a family of diffeomorphisms `Θ u` of `W`,
smooth in the time `u` and the point together, which starts at the identity and fixes at all times
every point outside the interior of `N` and every boundary point, and an oriented coordinate ball
`φ'` no point of whose standard ball lies over `closedBall w₀ ρ`, such that `Θ 1` carries `φ z` to
`φ' z` for every point `z` of the standard ball. -/
theorem exists_squeeze_off_disc (hΦ : IsColumn I Φ) {φ : EuclideanSpace ℝ (Fin 3) → W}
    (hφ : IsOrientedBall o φ) (hφN : φ '' standardBall ⊆ interior N) :
    ∃ (Θ : ℝ → W ≃ₘ⟮I, I⟯ W) (φ' : EuclideanSpace ℝ (Fin 3) → W) (w₀ : EuclideanSpace ℝ (Fin 2))
      (ρ : ℝ), 0 < ρ ∧ Metric.closedBall w₀ ρ ⊆ Metric.ball 0 1 ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × W => Θ z.1 z.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ u, ∀ x ∈ (interior N)ᶜ ∪ I.boundary W, Θ u x = x) ∧ IsOrientedBall o φ' ∧
      (∀ z ∈ standardBall, Θ 1 (φ z) = φ' z) ∧
      ∀ x ∈ φ' '' standardBall, ∀ w ∈ Metric.closedBall w₀ ρ, x ∉ line Φ w := by
  -- a point of the open disc which is not under the centre of the ball
  obtain ⟨w₀, hw₀, hne⟩ : ∃ w₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      w₀ ≠ shadow Φ (φ 0) := by
    by_cases h0 : 0 = shadow Φ (φ 0)
    · refine ⟨EuclideanSpace.single 0 (1 / 2), ?_, fun h1 => ?_⟩
      · rw [mem_ball_zero_iff, EuclideanSpace.single, PiLp.norm_single]
        norm_num
      · have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (h1.trans h0.symm)
        simp at h3
    · exact ⟨0, Metric.mem_ball_self one_pos, h0⟩
  -- a closed disc about it with the same property
  have hU : IsOpen ({w | w ≠ shadow Φ (φ 0)} ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isOpen_ne.inter Metric.isOpen_ball
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU w₀ ⟨hne, hw₀⟩
  have hsub : Metric.closedBall w₀ (ε / 2) ⊆
      {w | w ≠ shadow Φ (φ 0)} ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    (Metric.closedBall_subset_ball (by linarith)).trans hεU
  -- the points which do not lie over the closed disc
  have hO : IsOpen (Φ '' (Metric.closedBall w₀ (ε / 2) ×ˢ univ))ᶜ :=
    (((isCompact_closedBall w₀ (ε / 2)).prod isCompact_univ).image
      hΦ.contMDiff.continuous).isClosed.isOpen_compl
  have h0O : φ 0 ∈ (Φ '' (Metric.closedBall w₀ (ε / 2) ×ˢ univ))ᶜ := by
    rintro ⟨p, hp, hpφ⟩
    exact (hsub hp.1).1 (by rw [← hpφ, shadow_apply hΦ.injective])
  obtain ⟨Θ, φ', hΘ, hΘ0, hΘZ, hφ', hΘφ, hφ'O⟩ :=
    hφ.exists_diffeomorph_family_squeeze hφN hO h0O
  exact ⟨Θ, φ', w₀, ε / 2, half_pos hε, fun w hw => (hsub hw).2, hΘ, hΘ0, hΘZ, hφ', hΘφ,
    fun x hx w hw hxw =>
      hφ'O hx (image_mono (prod_mono (singleton_subset_iff.2 hw) subset_rfl) hxw)⟩

/-- The constant family of the bands of a parametrised relative framed link of a region: a point of
any given nonempty open set of the plane over which no centre line of the bands passes. -/
theorem exists_forall_core_notMem (hΦ : IsColumn I Φ) {n m : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (hp : IsRelLinkParam I N ξ b a) {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ w ∈ U, ∀ c : Fin n ⊕ Fin m, ∀ s ∈ Icc (0 : ℝ) 1, Sum.elim b a c (s, 0) ∉ line Φ w := by
  obtain ⟨w, hw, _, -, -, -, hT⟩ := hΦ.exists_pair_cores_forall_not
    (b := fun _ => b) (a := fun _ => a) (fun i => (hp.1.1 i).comp contDiff_snd.contMDiff)
    (fun j => (hp.2.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
    hU hne isOpen_univ ⟨0, mem_univ _⟩
  obtain ⟨hTb, hTa⟩ := hT 0 (by simp)
  refine ⟨w, hw, ?_⟩
  rintro (i | j) s hs
  · exact (hTb i s).1
  · exact (hTa j s hs).1

/-- **The Kauffman relation off a cocore.**  Let the framed points of the region `N` miss the
cocores. For every relative skein triple of `N` there are a point `w` of the open unit disc and a
relative skein triple of the complement of the cocore over `w` in `N`, each link of which is
isotopic in `N` to the corresponding link of the given triple. -/
theorem exists_isRelSkeinTriple_diff_cocore (hΦ : IsColumn I Φ)
    (hlow : ∀ w, ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ cocore Φ w) {Lp L0 Li : Set W}
    (h : Directed.IsRelSkeinTriple o N ξ Lp L0 Li) :
    ∃ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ∃ Xp X0 Xi,
      Directed.IsRelSkeinTriple o (N \ cocore Φ w) ξ Xp X0 Xi ∧
      Relation.EqvGen (Directed.RelBandIsotopic I N ξ) Lp Xp ∧
      Relation.EqvGen (Directed.RelBandIsotopic I N ξ) L0 X0 ∧
      Relation.EqvGen (Directed.RelBandIsotopic I N ξ) Li Xi := by
  have : Module.Finite ℝ E := Module.finite_of_finrank_pos (by rw [hΦ.finrank_eq]; norm_num)
  obtain ⟨φ, n, m, b, a, ht⟩ := isRelSkeinTriple_iff_exists.1 h
  obtain ⟨hL0, hLi, hφ, hφN, hp, hLp, -⟩ := id ht
  obtain ⟨Θ, φ', w₀, ρ, hρ, hρ1, hΘ, hΘ0, hΘZ, hφ', hΘφ, hφ'O⟩ := hΦ.exists_squeeze_off_disc hφ hφN
  have ht' := ht.image_of_fixing (Θ 1) (hΘZ 1) subset_union_left subset_union_right hφ' hΘφ
  have hp' := ht'.2.2.2.2.1
  obtain ⟨w, hw, hcore⟩ := hΦ.exists_forall_core_notMem hp' Metric.isOpen_ball
    ⟨w₀, Metric.mem_ball_self hρ⟩
  have hwc : w ∈ Metric.closedBall w₀ ρ := Metric.ball_subset_closedBall hw
  obtain ⟨Xp, X0, Xi, hX, hip, hi0, hii⟩ := ht'.exists_isRelSkeinTriple_diff hΦ.finrank_eq
    (hΦ.isClosed_cocore w)
    (Set.disjoint_left.2 fun x hx hxc => hφ'O x hx w hwc (cocore_subset_line Φ w hxc))
    (fun c s hs hmem => hcore c s hs (cocore_subset_line Φ w hmem))
    fun j t ht => end_notMem_cocore (hlow w) hp' j ht
  have hLpl : Directed.IsRelLink I N ξ Lp := ⟨n, m, b, a, hp, hLp⟩
  exact ⟨w, hρ1 hwc, Xp, X0, Xi, hX,
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _
      (hLpl.relBandIsotopic_image_of_fixing Θ hΘ hΘ0 hΘZ subset_union_left subset_union_right))
      (Relation.EqvGen.rel _ _ hip),
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _
      (hL0.relBandIsotopic_image_of_fixing Θ hΘ hΘ0 hΘZ subset_union_left subset_union_right))
      (Relation.EqvGen.rel _ _ hi0),
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _
      (hLi.relBandIsotopic_image_of_fixing Θ hΘ hΘ0 hΘZ subset_union_left subset_union_right))
      (Relation.EqvGen.rel _ _ hii)⟩

/-- **The trivial component relation off a cocore.**  Let the framed points of the region `N` miss
the cocores.  For every union `L'` of a relative framed link `L` of `N` with a trivial knot there
are a point `w` of the open unit disc, a relative framed link `X` of the complement of the cocore
over `w` in `N` and its union `X'` with a trivial knot there, such that `X` is isotopic to `L` and
`X'` to `L'` in `N`. -/
theorem exists_isRelTrivialUnion_diff_cocore (hΦ : IsColumn I Φ)
    (hlow : ∀ w, ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ cocore Φ w) {L L' : Set W}
    (h : Directed.IsRelTrivialUnion o N ξ L L') :
    ∃ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ∃ X X',
      Directed.IsRelTrivialUnion o (N \ cocore Φ w) ξ X X' ∧
      Relation.EqvGen (Directed.RelBandIsotopic I N ξ) L X ∧
      Relation.EqvGen (Directed.RelBandIsotopic I N ξ) L' X' := by
  have : Module.Finite ℝ E := Module.finite_of_finrank_pos (by rw [hΦ.finrank_eq]; norm_num)
  obtain ⟨hL, hL', φ, hφ, hφN, hd, rfl⟩ := h
  obtain ⟨n, m, b, a, hp, rfl⟩ := id hL
  obtain ⟨Θ, φ', w₀, ρ, hρ, hρ1, hΘ, hΘ0, hΘZ, hφ', hΘφ, hφ'O⟩ := hΦ.exists_squeeze_off_disc hφ hφN
  obtain ⟨hφ'N, hd', hunion⟩ := image_union_annulus_of_fixing hφN hd (Θ 1) (hΘZ 1)
    subset_union_left hΘφ
  have hp' := hp.comp_of_fixing (Θ 1) (hΘZ 1) subset_union_left subset_union_right
  have himg : Θ 1 '' (bandSet b ∪ arcSet a) =
      bandSet (fun i p => Θ 1 (b i p)) ∪ arcSet fun j p => Θ 1 (a j p) := by
    rw [image_union, bandSet_comp, arcSet_map]
  have hL'' := hL'.image_of_fixing (Θ 1) (hΘZ 1) subset_union_left subset_union_right
  rw [hunion, himg] at hL''
  rw [himg] at hd'
  obtain ⟨w, hw, hcore⟩ := hΦ.exists_forall_core_notMem hp' Metric.isOpen_ball
    ⟨w₀, Metric.mem_ball_self hρ⟩
  have hwc : w ∈ Metric.closedBall w₀ ρ := Metric.ball_subset_closedBall hw
  obtain ⟨X, X', hX, hi, hi'⟩ := hp'.exists_isRelTrivialUnion_diff hΦ.finrank_eq hφ' hφ'N hd' hL''
    (hΦ.isClosed_cocore w)
    (Set.disjoint_left.2 fun x hx hxc => hφ'O x hx w hwc (cocore_subset_line Φ w hxc))
    (fun c s hs hmem => hcore c s hs (cocore_subset_line Φ w hmem))
    fun j t ht => end_notMem_cocore (hlow w) hp' j ht
  rw [← himg] at hi
  rw [← himg, ← hunion] at hi'
  exact ⟨w, hρ1 hwc, X, X', hX,
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _
      (hL.relBandIsotopic_image_of_fixing Θ hΘ hΘ0 hΘZ subset_union_left subset_union_right))
      (Relation.EqvGen.rel _ _ hi),
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _
      (hL'.relBandIsotopic_image_of_fixing Θ hΘ hΘ0 hΘZ subset_union_left subset_union_right))
      (Relation.EqvGen.rel _ _ hi')⟩

end IsColumn

end FurtherNotions.Column
