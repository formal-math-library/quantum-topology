import Canon.Lemmas.FurtherNotions.SingularManifold.CollarSystem
import Canon.Lemmas.FurtherNotions.SingularManifold.Distance
import Canon.Lemmas.FurtherNotions.SingularManifold.LinkCollar
import Canon.Lemmas.FurtherNotions.SingularManifold.LinkLabels

/-!
# Compact manifolds with singularities have collars

The maps from the cones of a compact manifold with singularities give collars of one width of all
its strata.  Where the cones of two strata meet, the distance from the less deep one is a radial
coordinate of the link at the deeper one.

## Main results

* `ConeMaps.IsSingularManifold.radialCoord_of_cone_eq`: the distance as a radial coordinate.
* `ConeMaps.IsSingularManifold.exists_link_collar`: the collars of the links have a common width.
* `ConeMaps.IsSingularManifold.nonempty_collarSystem`: the collars of the strata.
-/

open Bundle HigherBord Set Topology Filter

open scoped ContDiff Manifold

namespace CobordismSingularities

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]

namespace ConeMaps.IsSingularManifold

variable {S : ConeMaps X M} (hS : S.IsSingularManifold)

include hS

section

variable {i : Fin k} {i' : Fin (i : ℕ)} {j : Fin ((i' : ℕ) + 1)}

/-- Where a cone of a stratum meets the cones of a deeper one, the distance from the first is the
radial coordinate of the link at the second.  Along the first cone this coordinate changes, and its
vertex is the point of the link beneath. -/
theorem radialCoord_of_cone_eq {x' : S.linkPoints (i'.castLE i.isLt.le) j} {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < S.width x'.1.2) {x : S.linkPoints i (j.castLE (Nat.succ_le_succ i'.isLt.le))}
    (hx : x ∈ S.openLinkPoints i _) {r : ℝ} (h0 : 0 < r) (hr : r < S.width x.1.2)
    (h : S.cone (i'.castLE i.isLt.le) (t, .mk j x') = S.cone i (r, .mk _ x)) :
    x.1.1 (radialCoord i i') = t ∧
      (∀ t', 0 ≤ t' → t' < S.width x'.1.2 → ∃ h', S.cone (i'.castLE i.isLt.le) (t', .mk j x') =
        S.cone i (r, .mk (j.castLE (Nat.succ_le_succ i'.isLt.le))
          ⟨(Function.update x.1.1 (radialCoord i i') t', x.1.2), h'⟩)) ∧
      ∃ h', (x'.1.2 : M) = S.cone i (r, .mk i'.succ
        ⟨((stratumCoords i ((i' : ℕ) + 1)).indicator x.1.1, x.1.2), h'⟩) := by
  have hn : (x'.1.2 : M) ∈ S.near i := hS.nested_near i i' (t, .mk j x') ⟨ht0, ht⟩
    (Or.inr ⟨(r, .mk _ x), ⟨h0.le, hr⟩, h.symm⟩)
  obtain ⟨x₁, -, r₁, h0₁, hr₁, hy, e, he0, hind, H⟩ := hS.exists_forall_cone_eq x' hn
  obtain ⟨h', hc⟩ := H t ht0 ht
  obtain ⟨rfl, rfl⟩ := hS.eq_of_cone_mk_eq hx h0 hr h0₁.le hr₁ (h.symm.trans hc)
  refine ⟨by simp [he0], fun t' ht0' ht' => ?_, ?_⟩
  · have hu : Function.update (Pi.single (radialCoord i i') t + e) (radialCoord i i') t' =
        Pi.single (radialCoord i i') t' + e := by
      funext q
      by_cases hq : q = radialCoord i i'
      · subst hq
        simp [he0]
      · simp [hq]
    simp only [hu]
    exact H t' ht0' ht'
  · have hs : (stratumCoords i ((i' : ℕ) + 1)).indicator (Pi.single (radialCoord i i') t + e) =
        x₁.1.1 := by
      rw [← hind]
      funext q
      by_cases hq : q ∈ stratumCoords i ((i' : ℕ) + 1)
      · have hne : q ≠ radialCoord i i' := by
          rintro rfl
          exact Nat.not_succ_le_self _ ((ConeSpace.radialCoord_mem_stratumCoords_iff i' _).1 hq)
        simp [indicator_of_mem hq, hne]
      · simp [indicator_of_notMem hq]
    simp only [hs]
    exact ⟨x₁.2, hy⟩

/-- A point of a cone that is, in the link, on the collar of a wall is on a cone of the stratum of
that wall, at the distance given by the radial coordinate. -/
theorem exists_cone_eq_of_mem_linkWall {x : S.linkPoints i (j.castLE (Nat.succ_le_succ i'.isLt.le))}
    (hx : x ∈ S.openLinkPoints i _) {r t : ℝ} (h0 : 0 < r) (hr : r < S.width x.1.2) (ht0 : 0 ≤ t)
    (ht : t < S.width x.1.2) {e e' p : ℕ → ℝ}
    (hw : (((S.label x.1.2, (e, 0)), (e', 0)), (p, 0)) ∈ X.linkWall i i' j)
    (hp : x.1.1 = Pi.single (radialCoord i i') t + p) :
    ∃ x' : S.linkPoints (i'.castLE i.isLt.le) j, t < S.width x'.1.2 ∧
      S.cone (i'.castLE i.isLt.le) (t, .mk j x') = S.cone i (r, .mk _ x) := by
  obtain ⟨⟨_, s⟩, hxs⟩ := x
  obtain rfl : _ = Pi.single (radialCoord i i') t + p := hp
  obtain ⟨-, hind, b, hb, -⟩ := StructuredSingularityDatum.of_mem_linkWall hw
  have hs : (e, s) ∈ S.linkPoints i i'.succ := hb.mem_linkVectors
  have hopen : (⟨(e, s), hs⟩ : S.linkPoints i i'.succ) ∈ S.openLinkPoints i i'.succ := by
    intro i'' hi''
    have hlt : (i' : ℕ) + 1 ≤ i'' := hi''
    have hne : radialCoord i i'' ≠ radialCoord i i' := by
      have := i''.isLt
      unfold radialCoord
      omega
    have := hx i'' ((Nat.le_of_lt_succ j.isLt).trans (Nat.le_of_succ_le hlt))
    show e (radialCoord i i'') ≠ 0
    rw [← hind, indicator_of_mem ((ConeSpace.radialCoord_mem_stratumCoords_iff i'' _).2 hlt)]
    simpa [hne] using this
  let y : S.Stratum (i'.castLE i.isLt.le).succ :=
    ⟨S.cone i (r, .mk i'.succ ⟨(e, s), hs⟩), hS.codim_cone i i'.succ _ r hopen h0 hr⟩
  obtain ⟨h', H⟩ := hS.nested i i' j s e e' p hs hopen hw r t h0 hr ht0 ht
  obtain ⟨he', hc⟩ := H y rfl
  exact ⟨⟨(e', y), he'⟩, ht.trans_eq (hS.width_cone i (r, .mk i'.succ ⟨(e, s), hs⟩)
    ⟨h0.le, hr⟩).symm, hc⟩

end

/-- In a compact manifold with singularities the collars of the links at the points of a stratum
have a common width: a small radial coordinate can be changed, and the point is that of the wall
moved by it. -/
theorem exists_link_collar [CompactSpace M] (i : Fin k) : ∃ ε : ℝ, 0 < ε ∧ ∀ (s : S.Stratum i.succ)
      (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)) (e u : ℕ → ℝ) (b : ℝ)
      (v : (X.bundle i.succ).Total) (z), v.proj = S.label s →
      (((e, u), (b, v)), z) ∈ X.link i (j.castLE (Nat.succ_le_succ i'.isLt.le)) →
      e (radialCoord i i') < ε →
      (∀ t, 0 ≤ t → t < ε → (((Function.update e (radialCoord i i') t, u), (b, v)), z) ∈
        X.link i (j.castLE (Nat.succ_le_succ i'.isLt.le))) ∧
      ∃ e₀ e' p : ℕ → ℝ, (((v.proj, (e₀, 0)), (e', 0)), (p, 0)) ∈ X.linkWall i i' j ∧
        e = Pi.single (radialCoord i i') (e (radialCoord i i')) + p := by
  by_contra hne
  have h : ∀ m : ℕ, ∃ s : S.Stratum i.succ, ¬ _ := fun m =>
    not_forall.1 fun h => hne ⟨1 / ((m : ℝ) + 1), Nat.one_div_pos_of_nat, h⟩
  choose s hs using h
  obtain ⟨a, ha⟩ := hS.exists_tendsto_label ((hyperfilter ℕ).map s)
  obtain ⟨V, ε, hV, haV, h0, H⟩ := X.exists_link_collar i a
  have h1 : ∀ᶠ m in hyperfilter ℕ, S.label (s m) ∈ V :=
    (ha.comp (tendsto_map (f := s))).eventually (hV.mem_nhds haV)
  have h2 : ∀ᶠ m : ℕ in hyperfilter ℕ, 1 / ((m : ℝ) + 1) < ε :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds h0)).filter_mono
      Nat.hyperfilter_le_atTop
  obtain ⟨m, hm1, hm2⟩ := (h1.and h2).exists
  refine hs m fun i' j e u b v z hv hz he => ?_
  obtain ⟨h3, h4⟩ := H i' j e u b v z (hv ▸ hm1) hz (he.trans hm2)
  exact ⟨fun t ht0 ht => h3 t ht0 (ht.trans hm2), h4⟩

/-- Every compact manifold with singularities has collars. -/
theorem nonempty_collarSystem [CompactSpace M] [T2Space M] : Nonempty S.CollarSystem := by
  obtain ⟨w, hw0, hw⟩ := isCompact_univ.exists_forall_le' S.continuous_width.continuousOn
    (a := 0) fun x _ => S.width_pos x
  choose ε hε0 hε using hS.exists_link_collar
  obtain ⟨⟨δ, hδ0⟩, hδ⟩ := Finite.exists_ge fun i => (⟨ε i, hε0 i⟩ : {x : ℝ // 0 < x})
  obtain ⟨a, ha0, haw, haδ⟩ : ∃ a : ℝ, 0 < a ∧ 4 * a < w ∧ 4 * a < δ :=
    ⟨min w δ / 8, by positivity, by linarith [min_le_left w δ], by linarith [min_le_right w δ]⟩
  have hc : ∀ x, 4 * a < S.width x := fun x => haw.trans_le (hw x (mem_univ x))
  have haε : ∀ i, 4 * a < ε i := fun i => haδ.trans_le (hδ i)
  have hsm : ∀ (i : Fin k) (j : Fin (k + 1)),
      ∃ (foot : Nonempty (S.Stratum i.succ) → S.Stratum j → S.Stratum i.succ)
        (slide : ℝ × S.Stratum j → S.Stratum j), ∀ h : (j : ℕ) ≤ i, ∀ hne,
          ∃ height : S.Stratum j → ℝ, S.IsSmoothCone i (linkIdx h) height (foot hne) slide := by
    intro i j
    by_cases h : (j : ℕ) ≤ i ∧ Nonempty (S.Stratum i.succ)
    · obtain ⟨height, foot, slide, hs⟩ := hS.smooth i (linkIdx h.1) h.2
      exact ⟨fun _ => foot, slide, fun _ _ => ⟨height, hs⟩⟩
    · exact ⟨fun hne _ => hne.some, Prod.snd, fun h' hne => absurd ⟨h', hne⟩ h⟩
  choose foot slide hsm using hsm
  let height : ∀ (_ : Fin k) (j : Fin (k + 1)), S.Stratum j → ℝ := fun i j y =>
    if (j : ℕ) ≤ i then S.distance (4 * a) i y else 4 * a
  have hh : ∀ {i : Fin k} {j : Fin (k + 1)} (_ : (j : ℕ) ≤ i) (y : S.Stratum j),
      height i j y = S.distance (4 * a) i y := fun h y => if_pos h
  have hcont : ∀ {i : Fin k} {j : Fin (k + 1)} (_ : (j : ℕ) ≤ i), Continuous (height i j) :=
    fun h => (hS.continuous_distance hc h).congr fun y => (hh h y).symm
  have happly : ∀ {i : Fin k} {j : Fin (k + 1)} (h : (j : ℕ) ≤ i) {x : S.linkPoints i (linkIdx h)}
      {r : ℝ} (_ : 0 < r) (_ : r < 4 * a) {y : S.Stratum j}
      (_ : y.1 = S.cone i (r, .mk (linkIdx h) x)), height i j y = r := by
    intro i j h x r h0 hr y hy
    rw [hh h, hy, hS.distance_cone (p := (r, .mk (linkIdx h) x)) ⟨h0.le, hr.trans (hc _)⟩,
      min_eq_left hr.le]
  have hex : ∀ {i : Fin k} {j : Fin (k + 1)} (h : (j : ℕ) ≤ i) {y : S.Stratum j},
      height i j y < 4 * a → ∃ x ∈ S.openLinkPoints i (linkIdx h), 0 < height i j y ∧
        height i j y < S.width x.1.2 ∧ y.1 = S.cone i (height i j y, .mk (linkIdx h) x) := by
    intro i j h y hy
    rw [hh h] at hy ⊢
    exact hS.exists_openLinkPoints_of_distance_lt (j := linkIdx h) (y := y) hy
  have hnear : ∀ {i : Fin k} {j : Fin (k + 1)} (h : (j : ℕ) ≤ i),
      {y : S.Stratum j | height i j y < 4 * a} ⊆ S.nearStratum i (linkIdx h) := by
    intro i j h y hy
    obtain ⟨x, -, h0, hr, h1⟩ := hex h hy
    exact Or.inr ⟨_, ⟨h0.le, hr⟩, h1.symm⟩
  have heq : ∀ {i : Fin k} {j : Fin (k + 1)} (h : (j : ℕ) ≤ i) {h₀ : S.Stratum j → ℝ}
      {f : S.Stratum j → S.Stratum i.succ} {s : ℝ × S.Stratum j → S.Stratum j}
      (_ : S.IsSmoothCone i (linkIdx h) h₀ f s),
      EqOn (height i j) h₀ {y | height i j y < 4 * a} := by
    intro i j h h₀ f s hs y hy
    obtain ⟨x, hx, h0, hr, h1⟩ := hex h hy
    exact (hs.apply_cone x hx _ h0 hr y h1).1.symm
  have hev : ∀ {i : Fin k} {j : Fin (k + 1)} (h : (j : ℕ) ≤ i) {h₀ : S.Stratum j → ℝ}
      {f : S.Stratum j → S.Stratum i.succ} {s : ℝ × S.Stratum j → S.Stratum j}
      (_ : S.IsSmoothCone i (linkIdx h) h₀ f s) {y : S.Stratum j} (_ : height i j y < 4 * a),
      height i j =ᶠ[𝓝 y] h₀ := fun h h₀ f s hs y hy => (heq h hs).eventuallyEq_of_mem
    ((isOpen_lt (hcont h) continuous_const).mem_nhds hy)
  refine ⟨{
    a := a
    height := height
    foot := foot
    slide := slide
    pos := ha0
    lt_width := hc
    height_pos := fun i j y => ?_
    height_le := fun i j y => ?_
    continuous_height := fun i j h => ?_
    isCompact_le := fun j δ hδ => ?_
    apply_cone := fun i j h hne x hx r h0 hr y hy => ?_
    exists_cone := fun i j h y hy => ?_
    smooth_height := fun i j h y hy => ?_
    smooth_foot := fun i j hne h y hy => ?_
    smooth_slide := fun i j h q hq => ?_
    frame_cone := fun i j h hne x hx r h0 hr y hy u b v z hz => ?_
    frame_slide := fun i j h y hy v r h0 hr => ?_
    link_update := fun i j s e u b v z hz i' hj he => ?_
    height_link := fun i i' j h hi x hx r h0 hr y hy => ?_
    height_foot := fun i i' j h hi hne y hy => ?_ }⟩
  · show 0 < if (j : ℕ) ≤ i then _ else _
    split_ifs with h
    · exact hS.distance_pos (by linarith) (Fin.lt_def.2 (by rw [y.2]; exact Nat.lt_succ_of_le h))
    · linarith
  · show (if (j : ℕ) ≤ i then _ else _) ≤ _
    split_ifs
    · exact distance_le _
    · exact le_rfl
  · exact hcont h
  · convert hS.isCompact_le_distance hc j hδ using 1
    exact Set.ext fun y => forall₂_congr fun i h => by rw [hh h]
  · obtain ⟨_, hs⟩ := hsm i j h hne
    obtain ⟨-, h1, h2⟩ := hs.apply_cone x hx r h0 (hr.trans (hc _)) y hy
    exact ⟨happly h h0 hr hy, h1, fun r' h0' hr' => h2 r' h0' (hr'.trans (hc _))⟩
  · obtain ⟨x, hx, -, -, h1⟩ := hex h hy
    exact ⟨x, hx, h1⟩
  · obtain ⟨x, -⟩ := hex h hy
    obtain ⟨h₀, hs⟩ := hsm i j h ⟨x.1.2⟩
    exact (hs.smooth_height.mono (hnear h)).congr (heq h hs) y hy
  · obtain ⟨h₀, hs⟩ := hsm i j h hne
    exact hs.smooth_foot.mono (hnear h) y hy
  · obtain ⟨x, -⟩ := hex h hq.2
    obtain ⟨h₀, hs⟩ := hsm i j h ⟨x.1.2⟩
    exact hs.smooth_slide.mono (fun q hq => ⟨hnear h hq.2, hq.1.1, hq.1.2.trans (hc _)⟩) q hq
  · obtain ⟨h₀, hs⟩ := hsm i j h hne
    obtain ⟨w, hw, hb, ht⟩ := hs.frame_cone x hx r h0 (hr.trans (hc _)) y hy u b v z hz
    refine ⟨w, hw, ?_, ht⟩
    rw [(hev h hs ((happly h h0 hr hy).trans_lt hr)).mfderiv_eq]
    exact hb
  · obtain ⟨x, hx, h0', hr', hxy⟩ := hex h hy
    obtain ⟨h₀, hs⟩ := hsm i j h ⟨x.1.2⟩
    obtain ⟨u, b, w', hz⟩ := hS.exists_mem_link (y := y) hx h0' hr' hxy v
    obtain ⟨w₁, h1, rfl, -⟩ := hs.frame_cone x hx _ h0' hr' y hxy u b w' _ hz
    obtain rfl : w₁ = v := S.frame_injective y h1
    rw [(hev h hs hy).mfderiv_eq]
    exact hs.frame_slide x hx _ h0' hr' y hxy u _ _ w' _ _ hz hz w₁ rfl r h0 (hr.trans (hc _))
  · exact fun t ht0 ht => (hε i s i' ⟨j, Nat.lt_succ_of_le hj⟩ e u b _ z (S.proj_frame s v) hz
      (he.trans (haε i))).1 t ht0 (ht.trans (haε i))
  · have hcr : r < S.width x.1.2 := hr.trans (hc _)
    have hle : height i' j y ≤ 4 * a := (hh h y).trans_le (distance_le _)
    -- nearer than the width to the less deep stratum
    have key : height i' j y < 4 * a → x.1.1 (radialCoord i i') = height i' j y ∧
        (∀ t, 0 < t → t < 4 * a → ∃ h', (slide i' j (t, y)).1 =
          S.cone i (r, .mk (linkIdx (h.trans hi.le))
            ⟨(Function.update x.1.1 (radialCoord i i') t, x.1.2), h'⟩)) ∧
        ∀ hne, ∃ h', (foot i' j hne y).1 = S.cone i (r, .mk (linkIdx (i := i) (j := i'.succ) hi)
          ⟨((stratumCoords i ((i' : ℕ) + 1)).indicator x.1.1, x.1.2), h'⟩) := by
      intro hlt
      obtain ⟨x', hx', h0', hr', hxy⟩ := hex h hlt
      obtain ⟨h1, h2, h3⟩ := hS.radialCoord_of_cone_eq (i' := ⟨i', hi⟩)
        (j := ⟨j, Nat.lt_succ_of_le h⟩) (x' := x') (x := x) h0'.le hr' hx h0 hcr (hxy.symm.trans hy)
      refine ⟨h1, fun t ht0 ht => ?_, fun hne => ?_⟩
      · obtain ⟨_, hs⟩ := hsm i' j h ⟨x'.1.2⟩
        obtain ⟨h', h4⟩ := h2 t ht0.le (ht.trans (hc _))
        exact ⟨h', ((hs.apply_cone x' hx' _ h0' hr' y hxy).2.2 t ht0 (ht.trans (hc _))).trans h4⟩
      · obtain ⟨_, hs⟩ := hsm i' j h hne
        obtain ⟨h', h4⟩ := h3
        exact ⟨h', (congrArg Subtype.val (hs.apply_cone x' hx' _ h0' hr' y hxy).2.1).trans h4⟩
    -- at a small radial coordinate of the link
    have hlt : x.1.1 (radialCoord i i') < 4 * a → height i' j y = x.1.1 (radialCoord i i') := by
      intro hlt
      have hnn : 0 ≤ x.1.1 (radialCoord i i') :=
        StructuredSingularityDatum.radialCoord_nonneg (i' := ⟨i', hi⟩) x.2 h
      obtain ⟨⟨⟨e, b, v⟩, z⟩, hz, he⟩ := id x.2
      have he' : e.1 = x.1.1 := congrArg (fun q => q.2.1) he
      obtain ⟨e₀, e', p, hw, hp⟩ := (hε i x.1.2 ⟨i', hi⟩ ⟨j, Nat.lt_succ_of_le h⟩ e.1 e.2 b v z
        (congrArg Prod.fst he) hz (by rw [he']; exact hlt.trans (haε i))).2
      rw [show v.proj = S.label x.1.2 from congrArg Prod.fst he] at hw
      rw [he'] at hp
      obtain ⟨x', -, h1⟩ := hS.exists_cone_eq_of_mem_linkWall (i' := ⟨i', hi⟩)
        (j := ⟨j, Nat.lt_succ_of_le h⟩) (x := x) hx h0 hcr hnn (hlt.trans (hc _)) hw hp
      exact happly h (lt_of_le_of_ne hnn (hx ⟨i', hi⟩ h).symm) hlt (hy.trans h1.symm)
    rcases hle.eq_or_lt with h1 | h1
    · have h2 : 4 * a ≤ x.1.1 (radialCoord i i') :=
        not_lt.1 fun h2 => h2.ne ((hlt h2).symm.trans h1)
      exact ⟨h1.trans (min_eq_right h2).symm, fun h3 => absurd h2 (not_le.2 h3)⟩
    · obtain ⟨h2, h3⟩ := key h1
      exact ⟨by rw [h2, min_eq_left h1.le], fun _ => h3⟩
  · obtain ⟨x', hx', h0', hr', hxy⟩ := hex h hy
    obtain ⟨_, hs⟩ := hsm i' j h hne
    rw [(hs.apply_cone x' hx' _ h0' hr' y hxy).2.1, hh (Nat.succ_le_of_lt hi), hh (h.trans hi.le),
      hxy]
    exact (hS.distance_cone_cone (i' := ⟨i', hi⟩)
      (p := (_, .mk (⟨j, Nat.lt_succ_of_le h⟩ : Fin ((i' : ℕ) + 1)) x')) ⟨h0'.le, hr'⟩).symm

end ConeMaps.IsSingularManifold

end CobordismSingularities
