/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionZone
import Canon.Lemmas.FurtherTheorems.SLnInjective.RefilledPlaces
import Canon.Lemmas.FurtherTheorems.SLnInjective.VerticesTangles
import Canon.Lemmas.FurtherTheorems.SLnInjective.WebPatch

/-!
# A sink next to a source over one face

The class of a web in which, over one face, a sink is next to a source is a combination of the
classes of the webs in which braids on nested cups replace the two vertices.

## Main results

* `FurtherTheorems.SLnInjective.fillValue_sinkSource`: the relation.
* `FurtherTheorems.SLnInjective.faceClass_sinkSource`: the relation modulo webs with fewer points on
  the edges.
-/

open scoped Manifold ContDiff
open Set Skein TangleB CategoryTheory Skein.WebPicture Skein.FramedWeb

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- Places for vertices with given signs exist beyond every place. -/
theorem exists_places (v : List Bool) (b : ℝ) : ∃ P : List (ℝ × Bool), P.map Prod.snd = v ∧
    P.Pairwise (fun a a' => a'.1 + 1 ≤ a.1) ∧ ∀ a ∈ P, a.1 ≤ b := by
  induction v generalizing b with
  | nil => exact ⟨[], rfl, .nil, by simp⟩
  | cons s v ih =>
    obtain ⟨P, h1, h2, h3⟩ := ih (b - 1)
    refine ⟨(b, s) :: P, by rw [List.map_cons, h1], List.pairwise_cons.2 ⟨fun a ha => ?_, h2⟩, ?_⟩
    · linarith [h3 a ha]
    · intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      exacts [le_rfl, by linarith [h3 a ha]]

/-- Places for two vertices between two rows of vertices with given signs. -/
theorem exists_vertexRow (v v' : List Bool) : ∃ (c : ℝ) (P₁ P₂ : List (ℝ × Bool)), c ≤ -5 ∧
    P₁.map Prod.snd = v ∧ P₂.map Prod.snd = v' ∧ (∀ a ∈ P₁, c + 3 ≤ a.1) ∧
      (∀ a ∈ P₂, a.1 ≤ c - 3) ∧ ∀ s s', IsVertexRow (P₁ ++ (c + 1, s) :: (c - 1, s') :: P₂) := by
  obtain ⟨P₁, hv, hP₁, h₀⟩ := exists_places v (-3)
  obtain ⟨c, hc, h₁⟩ : ∃ c : ℝ, c ≤ -5 ∧ ∀ a ∈ P₁, c + 3 ≤ a.1 := by
    obtain ⟨B, hB⟩ := (P₁.map Prod.fst).toFinset.bddBelow
    refine ⟨min (-5) (B - 3), min_le_left _ _, fun a ha => ?_⟩
    have := hB (List.mem_toFinset.2 (List.mem_map_of_mem ha))
    linarith [min_le_right (-5) (B - 3)]
  obtain ⟨P₂, hv', hP₂, h₂⟩ := exists_places v' (c - 3)
  refine ⟨c, P₁, P₂, hc, hv, hv', h₁, h₂, fun s s' => ⟨?_, ?_⟩⟩
  · simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨hP₁, ⟨⟨by linarith, fun a ha => by linarith [h₂ a ha]⟩,
      fun a ha => by linarith [h₂ a ha], hP₂⟩, fun a ha => ⟨by linarith [h₁ a ha],
        by linarith [h₁ a ha], fun a' ha' => by linarith [h₁ a ha, h₂ a' ha']⟩⟩
  · simp only [List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq]
    exact ⟨h₀, by linarith, by linarith, fun a ha => by linarith [h₂ a ha]⟩

section Pictures

variable {n : ℕ} {w : Fin 3 → List Bool} {P : List (ℝ × Bool)}

/-- The strands at the sides of a face are beyond the vertices. -/
theorem bounds_of_mem_rowPicture {y : TangentPair (𝓡 3) Space} (hy : y ∈ rowPicture n w P) :
    -(9 / 4) ≤ y.1 1 ∨ ∃ a ∈ P, |y.1 1 - a.1| ≤ 1 / 4 := by
  rcases hy with hy | hy
  · obtain ⟨k, hy⟩ := mem_iUnion.1 hy
    obtain ⟨j, hy⟩ := mem_iUnion.1 hy
    rw [oriented_upLine] at hy
    obtain ⟨t, hy⟩ := mem_iUnion.1 hy
    rw [fst_of_mem_upRay hy]
    refine .inl ?_
    show _ ≤ strandPlace k (w k).length j
    have h1 := abs_lt.1 (abs_strandPos_lt j)
    have h2 : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k.2
    simp only [strandPlace, portPlace]
    linarith
  · obtain ⟨a, ha, hy⟩ := mem_iUnion₂.1 hy
    exact .inr ⟨a, ha, (abs_sub_le_of_mem_upFan hy).2.1⟩

/-- The picture at the bottom of a face with two more vertices. -/
theorem rowPicture_insert (n : ℕ) (w : Fin 3 → List Bool) (P₁ P₂ : List (ℝ × Bool))
    (a a' : ℝ × Bool) : rowPicture n w (P₁ ++ a :: a' :: P₂) = rowPicture n w (P₁ ++ P₂) ∪
      (oriented (!a.2) (upFan n a.1) ∪ oriented (!a'.2) (upFan n a'.1)) := by
  ext y
  simp only [rowPicture, mem_union, mem_iUnion, List.mem_append, List.mem_cons, exists_prop]
  constructor
  · rintro (h | ⟨p, h | rfl | rfl | h, hy⟩)
    exacts [.inl (.inl h), .inl (.inr ⟨p, .inl h, hy⟩), .inr (.inl hy), .inr (.inr hy),
      .inl (.inr ⟨p, .inr h, hy⟩)]
  · rintro ((h | ⟨p, h | h, hy⟩) | h | h)
    exacts [.inl h, .inr ⟨p, .inl h, hy⟩, .inr ⟨p, .inr (.inr (.inr h)), hy⟩,
      .inr ⟨a, .inr (.inl rfl), h⟩, .inr ⟨a', .inr (.inr (.inl rfl)), h⟩]

/-- The vertices at the bottom of a face with two more vertices. -/
theorem rowVertices_insert (P₁ P₂ : List (ℝ × Bool)) (a a' : ℝ × Bool) :
    rowVertices (P₁ ++ a :: a' :: P₂) =
      rowVertices (P₁ ++ P₂) ∪ {!₂[1 / 16, a.1, 0], !₂[1 / 16, a'.1, 0]} := by
  ext p
  simp only [rowVertices, mem_union, mem_ofPred_eq, List.mem_append, List.mem_cons, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨q, h | rfl | rfl | h, hq⟩
    exacts [.inl ⟨q, .inl h, hq⟩, .inr (.inl hq), .inr (.inr hq), .inl ⟨q, .inr h, hq⟩]
  · rintro (⟨q, h | h, hq⟩ | h | h)
    exacts [⟨q, .inl h, hq⟩, ⟨q, .inr (.inr (.inr h)), hq⟩, ⟨a, .inr (.inl rfl), h⟩,
      ⟨a', .inr (.inr (.inl rfl)), h⟩]

/-- The region over a face in which two vertices are replaced is compact. -/
theorem isCompact_pairRegion (c : ℝ) : IsCompact
    {p : Space | p 0 ∈ Icc (1 / 16 : ℝ) (17 / 16) ∧ |p 1 - c| ≤ 3 / 2 ∧ |p 2| ≤ 1 / 2} := by
  have hp : ∀ i : Fin 3, Continuous fun q : Space => q i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous
  refine Metric.isCompact_of_isClosed_isBounded ((isClosed_Icc.preimage (hp 0)).inter
    ((isClosed_le (((hp 1).sub continuous_const).abs) continuous_const).inter
      (isClosed_le (hp 2).abs continuous_const)))
    ((isOpen_isBounded_column (1 / 32) (9 / 8) c 2 1).2.subset fun p hp => ?_)
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The vertices and the nested cups that replace them differ only in this region. -/
theorem mem_image_cupPicture_iff_of_notMem {n : ℕ} {b : Bool} {σ : Equiv.Perm (Fin n)} {c : ℝ}
    {y : TangentPair (𝓡 3) Space}
    (hy : ¬(y.1 0 ∈ Icc (1 / 16 : ℝ) (17 / 16) ∧ |y.1 1 - c| ≤ 3 / 2 ∧ |y.1 2| ≤ 1 / 2)) :
    y ∈ tangentPairMap (J' := 𝓡 3) (fun q => q + !₂[1 / 8, c, 0]) '' cupPicture n b σ ↔
      y ∈ oriented b (upFan n (c + 1)) ∪ oriented (!b) (upFan n (c - 1)) := by
  rcases lt_or_ge (17 / 16) (y.1 0) with h | h
  · exact mem_image_cupPicture_iff c h
  refine iff_of_false (fun hy' => hy ?_) fun hy' => hy ?_
  · rw [tangentPairMap_add] at hy'
    obtain ⟨z, hz, rfl⟩ := hy'
    obtain ⟨h1, h2, h3⟩ := bounds_of_mem_cupPicture hz
    refine ⟨⟨?_, h⟩, ?_, ?_⟩
    · show 1 / 16 ≤ z.1 0 + 1 / 8
      linarith
    · show |z.1 1 + c - c| ≤ 3 / 2
      rw [add_sub_cancel_right]
      linarith
    · show |z.1 2 + 0| ≤ 1 / 2
      rw [add_zero]
      linarith
  · have h1 : ∀ {b : Bool} {a : ℝ}, |a| = 1 → y ∈ oriented b (upFan n (c + a)) →
        y.1 0 ∈ Icc (1 / 16 : ℝ) (17 / 16) ∧ |y.1 1 - c| ≤ 3 / 2 ∧ |y.1 2| ≤ 1 / 2 := by
      intro b a ha hy'
      obtain ⟨h1, h2, h3⟩ := abs_sub_le_of_mem_upFan hy'
      refine ⟨⟨h1, h⟩, ?_, ?_⟩
      · have h4 := abs_add_le (y.1 1 - (c + a)) a
        rw [show y.1 1 - (c + a) + a = y.1 1 - c by ring, ha] at h4
        linarith
      · rw [h3]
        norm_num
    exact hy'.elim (h1 abs_one) (h1 (by rw [abs_neg, abs_one]))

end Pictures

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} [DecidableEq F] {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S} {n : ℕ}
  {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool} {x : ∀ f, FaceTangle n (portWord (w f))} {f : F}
  {R : Type*} [CommRing R]

/-- The class of a web with vertices at any places over a face, for signs that are given by a
word. -/
theorem IsRefilled.mk_eq_of_word [Finite F] [T2Space S] (v₀ : Rˣ) (hk : IsFaceCharts o lam κ)
    {P : List (ℝ × Bool)} (hP : IsVertexRow P) {a c : ℕ} {T : FramedTangleB a c}
    {W : FramedWeb (𝓡∂ 2) S n} (h : IsRefilled lam κ ε w x f P T W) {v : List Bool}
    (hv : P.map Prod.snd = v) {g : FT.of (portWord (w f) ++ fans n v) ⟶ FT.of []}
    (hg : FT.IsMember g T) :
    StatedSLnSkein.mk o R v₀ W = fillValue o v₀ lam κ ε w (Function.update x f ⟨v, g⟩) := by
  subst hv
  exact h.mk_eq v₀ hk hP hg

/-- A filled web may be made to have vertices at any places, for signs that are given by a word. -/
theorem IsFilled.exists_isRefilled_of_word [T2Space S] (hk : IsFaceCharts o lam κ)
    {P : List (ℝ × Bool)} (hP : IsVertexRow P) {a c : ℕ} {T : FramedTangleB a c}
    {W : FramedWeb (𝓡∂ 2) S n} {v : List Bool} (hv : P.map Prod.snd = v)
    {g : FT.of (portWord (w f) ++ fans n v) ⟶ FT.of []}
    (h : IsFilled lam κ ε w (Function.update x f ⟨v, g⟩) W) (hT : IsPlain T)
    (hg : FT.IsMember g T) (hPT : IsOver n (w f) P T) :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' ∧ IsRefilled lam κ ε w x f P T W' := by
  subst hv
  exact h.exists_isRefilled hk hP hT hg hPT

/-- **A sink next to a source over one face.**  The class of the web is a combination of the classes
of the webs in which braids of the left edges, on nested cups, replace the two vertices. -/
theorem fillValue_sinkSource [Finite F] [T2Space S] (hn : n = 2 ∨ n = 3) (v₀ : Rˣ)
    (hk : IsFaceCharts o lam κ) (hex : ∀ y : FaceTangle n (portWord (w f)),
      ∃ W, IsFilled lam κ ε w (Function.update x f y) W) (v v' : List Bool) (s : Bool)
    (g : FT.of (portWord (w f) ++ fans n (v ++ s :: (!s) :: v')) ⟶ FT.of []) :
    fillValue o v₀ lam κ ε w (Function.update x f ⟨v ++ s :: (!s) :: v', g⟩) =
      ∑ σ : Equiv.Perm (Fin n), ((-(((v₀ ^ 2) ^ n : Rˣ) : R)) ^ n.choose 2 *
        (-(((v₀ ^ 2) ^ (1 - (n : ℤ)) : Rˣ) : R)) ^ Garside.Perm.invCount σ) •
          fillValue o v₀ lam κ ε w (Function.update x f ⟨v ++ v',
            put (nestedCups s n ≫ putRight (permBraid s σ) (List.replicate n (!s)))
              (portWord (w f) ++ fans n v) (fans n v') (by simp [fans]) (by simp [fans]) ≫ g⟩) := by
  obtain ⟨b, rfl⟩ : ∃ b, (!b) = s := ⟨!s, Bool.not_not s⟩
  -- the places of the vertices
  obtain ⟨c, P₁, P₂, hc, hv, hv', h₁, h₂, hP⟩ := exists_vertexRow v v'
  replace hP := hP (!b) (!!b)
  have hsub : (P₁ ++ P₂).Sublist (P₁ ++ (c + 1, !b) :: (c - 1, !!b) :: P₂) :=
    (List.Sublist.refl _).append ((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _))
  have hP' : IsVertexRow (P₁ ++ P₂) :=
    ⟨hP.pairwise.sublist hsub, fun a ha => hP.le a (hsub.subset ha)⟩
  obtain ⟨U, hU, ⟨a, k, T, hT, hPT, hgT, hTp⟩, hσ⟩ := exists_pairTangles hn hP hc h₁ h₂ hv hv' g
  choose a' k' T' hT' hPT' hgT' hTp' using hσ
  have hu : (P₁ ++ (c + 1, !b) :: (c - 1, !!b) :: P₂).map Prod.snd = v ++ (!b) :: (!!b) :: v' := by
    simp [hv, hv']
  have hu' : (P₁ ++ P₂).map Prod.snd = v ++ v' := by simp [hv, hv']
  have hrow : rowPicture n (w f) (P₁ ++ (c + 1, !b) :: (c - 1, !!b) :: P₂) =
      rowPicture n (w f) (P₁ ++ P₂) ∪
        (oriented b (upFan n (c + 1)) ∪ oriented (!b) (upFan n (c - 1))) := by
    rw [rowPicture_insert]
    simp only [Bool.not_not]
  rw [hrow] at hTp
  -- the web with the two vertices
  obtain ⟨W₀, hW₀⟩ := hex ⟨v ++ (!b) :: (!!b) :: v', g⟩
  obtain ⟨W, -, hW⟩ := hW₀.exists_isRefilled_of_word hk hP hu hT hgT hPT
  have hWp := hW.hasPicture hk
  -- the webs with nested cups
  have key : ∀ σ, ∃ V : FramedWeb (𝓡∂ 2) S n, AgreeOutside (thickChart (κ f) (ε f) ''
      {p : Space | p 0 ∈ Icc (1 / 16 : ℝ) (17 / 16) ∧ |p 1 - c| ≤ 3 / 2 ∧ |p 2| ≤ 1 / 2}) W V ∧
        IsRefilled lam κ ε w x f (P₁ ++ P₂) (T' σ) V := by
    intro σ
    obtain ⟨W₁, hW₁⟩ := hex ⟨v ++ v', _⟩
    obtain ⟨V₀, -, hV₀⟩ := hW₁.exists_isRefilled_of_word hk hP' hu' (hT' σ) (hgT' σ) (hPT' σ)
    obtain ⟨V, hV, hVp⟩ := (hk.isOrientedChart f (ε f)).exists_hasPicture (isCompact_pairRegion c)
      (fun p hp => (by norm_num : (0 : ℝ) < 1 / 16).trans_le hp.1.1) hWp (hV₀.hasPicture hk)
      (fun y hy => by
        have h2 := mem_image_cupPicture_iff_of_notMem (n := n) (b := b) (σ := σ) (c := c) hy
        rw [mem_union] at h2
        rw [hTp, hTp' σ]
        exact or_congr_left (and_congr_left fun _ => or_congr_right h2.symm))
      (fun p hp => by
        have h2 : ∀ a, |a - c| ≤ 3 / 2 → p ≠ !₂[1 / 16, a, 0] := by
          rintro a ha rfl
          exact hp ⟨⟨le_rfl, show (1 / 16 : ℝ) ≤ 17 / 16 by norm_num⟩, ha,
            show |(0 : ℝ)| ≤ 1 / 2 by norm_num⟩
        rw [rowVertices_insert]
        refine or_iff_left fun h => h.elim (h2 _ ?_) (h2 _ ?_) <;> rw [abs_le] <;>
          constructor <;> dsimp only <;> linarith)
    obtain ⟨y, W₂, hy, hW₂⟩ := hW.outside
    have h3 := agreeOutside_mono hV (image_mono fun p hp =>
      (show 1 / 32 < p 0 from (by norm_num : (1 / 32 : ℝ) < 1 / 16).trans_le hp.1.1))
    exact ⟨V, hV, isRefilled_of_hasPicture hk (hT' σ) (hPT' σ) hy ⟨hW₂.1.trans h3.1,
      hW₂.2.1.trans h3.2.1, fun i => (hW₂.2.2 i).trans (h3.2.2 i)⟩ hVp⟩
  choose V hV hV' using key
  -- the rest of the picture is not in the column of the two vertices
  have hinj := (hk.isOrientedChart f (ε f)).injOn
  have hQ : column (1 / 32) (9 / 8) c 2 1 ⊆ {p | 0 < p 0} := fun p hp =>
    (by norm_num : (0 : ℝ) < 1 / 32).trans hp.1.1
  have hfar : ∀ a ∈ P₁ ++ P₂, 3 ≤ |a.1 - c| := fun a ha => by
    rcases List.mem_append.1 ha with ha | ha
    · exact le_abs.2 (.inl (by linarith [h₁ a ha]))
    · exact le_abs.2 (.inr (by linarith [h₂ a ha]))
  have hout : ∀ (A : Set (TangentPair (𝓡 3) Space)) (y : TangentPair (𝓡 3) Space),
      y.1 ∈ column (1 / 32) (9 / 8) c 2 1 →
        (y ∈ {y ∈ rowPicture n (w f) (P₁ ++ P₂) ∪ A | y.1 0 ≤ 9 / 8} ∪ U ↔ y ∈ A) := by
    refine fun A y hy => ⟨fun h => ?_, fun h => .inl ⟨.inr h, hy.1.2.le⟩⟩
    rcases h with ⟨h | h, -⟩ | h
    · have h1 := abs_lt.1 hy.2.1
      rcases bounds_of_mem_rowPicture h with h | ⟨a, ha, h⟩
      · linarith
      · have h2 := hfar a ha
        have h3 := abs_sub_le a.1 (y.1 1) c
        rw [abs_sub_comm] at h
        linarith [hy.2.1]
    · exact h
    · exact absurd (hU y h) hy.1.2.not_ge
  have hout' : rowVertices (P₁ ++ P₂) ∩ column (1 / 32) (9 / 8) c 2 1 = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨a, ha, rfl⟩, hp⟩
    have h1 : |a.1 - c| < 2 := hp.2.1
    linarith [hfar a ha]
  have h5 := mk_eq_sum_of_column (v := v₀) (hk.isOrientedChart f (ε f)) b c hQ
    (hasPicture_congr (hWp.mono hinj hQ) (Set.ext fun y => and_congr_left fun hy => by
      rw [hTp]
      exact hout _ y hy) (by
        rw [rowVertices_insert, union_inter_distrib_right, hout', empty_union]))
    (fun σ => hasPicture_congr (((hV' σ).hasPicture hk).mono hinj hQ)
      (Set.ext fun y => and_congr_left fun hy => by
        rw [hTp']
        exact hout _ y hy) (hout'.trans (empty_inter _).symm))
    fun σ => agreeOutside_mono (hV σ) (image_mono fun p hp => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
  rw [← hW.mk_eq_of_word v₀ hk hP hu hgT, h5]
  refine .trans (Finset.sum_congr rfl fun σ _ => ?_) (Equiv.sum_comp (armPerm n b) _)
  rw [invCount_armPerm, (hV' σ).mk_eq_of_word v₀ hk hP' hu' (hgT' σ)]

omit [DecidableEq F] in
/-- **A sink next to a source over one face**, modulo webs with fewer points on the edges. -/
theorem faceClass_sinkSource [Fintype F] [T2Space S] (hn : n = 2 ∨ n = 3)
    (hk : IsFaceCharts o lam κ) (q : Rˣ)
    (hex : ∀ x : ∀ f, FaceTangle n (portWord (w f)), ∃ W : FramedWeb (𝓡∂ 2) S n,
      IsFilled lam κ ε w x W) (x : ∀ f, FaceTangle n (portWord (w f))) (f : F)
    (v v' : List Bool) (s : Bool)
    (g : FT.of (portWord (w f) ++ fans n (v ++ s :: (!s) :: v')) ⟶ FT.of []) :
    faceClass o q lam κ ε w x f ⟨v ++ s :: (!s) :: v', g⟩ = ∑ σ : Equiv.Perm (Fin n),
      ((-(((q ^ 2) ^ n : Rˣ) : R)) ^ n.choose 2 *
        (-(((q ^ 2) ^ (1 - (n : ℤ)) : Rˣ) : R)) ^ Garside.Perm.invCount σ) •
          faceClass o q lam κ ε w x f ⟨v ++ v', put (nestedCups s n ≫ putRight (permBraid s σ)
            (List.replicate n (!s))) (portWord (w f) ++ fans n v) (fans n v') (by simp [fans])
              (by simp [fans]) ≫ g⟩ := by
  classical
  exact (congrArg (Submodule.mkQ _) (fillValue_sinkSource hn q hk (fun _ => hex _) v v' s g)).trans
    ((map_sum _ _ _).trans (Finset.sum_congr rfl fun σ _ => map_smul _ _ _))

end FurtherTheorems.SLnInjective
