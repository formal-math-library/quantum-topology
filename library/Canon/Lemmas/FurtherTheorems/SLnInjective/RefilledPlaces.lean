/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FanBraidMove
import Canon.Lemmas.FurtherTheorems.SLnInjective.FillClass
import Canon.Lemmas.FurtherTheorems.SLnInjective.RefilledStandard

/-!
# The places of the vertices over a face do not matter

Vertices over a face move to other places in the same order, and the tangle above them stays in its
class.

## Main results

* `FurtherTheorems.SLnInjective.exists_isFanBraid_slide`: the tangle that their edges trace out.
* `FurtherTheorems.SLnInjective.IsRefilled.exists_isotopic`: the isotopy.
* `FurtherTheorems.SLnInjective.IsRefilled.mk_eq`, `IsFilled.exists_isRefilled`: webs with vertices at
  any places have the classes of filled webs, and conversely.
-/

open scoped Manifold ContDiff
open Set Real Skein Skein.WebPicture TangleB CategoryTheory

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The edges of a vertex at the place `a`, as strands. -/
theorem endPlaces_eq_map_fanLegs (n : ℕ) (a : ℝ) (s : Bool) :
    (endPlaces n a fun _ => !s) = (fanLegs n s).map fun l => (l.1 + (3 - a), l.2) := by
  rw [endPlaces, fanLegs, List.map_reverse, List.map_ofFn]
  congr 2
  funext j
  exact Prod.ext (by simp; ring) (Bool.not_not s)

/-- The images of two vertical strands agree if their places do at every distance. -/
theorem levelShift_image_vertPicture_congr {f : ℝ → ℝ} (hf : Differentiable ℝ f) {g g' : ℝ → Space}
    {x x' : ℝ} (s : Bool) (hg : ∀ z, g z = !₂[0, x - f z, 0])
    (hg' : ∀ z, g' z = !₂[0, x' - f z, 0]) (H : ℝ) :
    tangentPairMap (J' := 𝓡 3) (levelShift g) '' vertPicture H [(x, s)] =
      tangentPairMap (J' := 𝓡 3) (levelShift g') '' vertPicture H [(x', s)] := by
  have h : Differentiable ℝ fun z => (f z, (0 : ℝ)) := hf.prodMk (differentiable_const 0)
  have key : ∀ {g : ℝ → Space} {x : ℝ}, (∀ z, g z = !₂[0, x - f z, 0]) → ∀ z,
      g z = boxCoord ((f z, (0 : ℝ)).1 - (x, s).1, (f z, (0 : ℝ)).2, 0) := fun hg z => by
    rw [hg, boxCoord_apply]
    ext i
    fin_cases i <;> simp
  rw [levelShift_image_vertPicture h (key hg), levelShift_image_vertPicture h (key hg')]

/-- Two rows with the same signs, in one list. -/
theorem exists_eq_map_of_map_snd_eq {P P' : List (ℝ × Bool)}
    (h : P.map Prod.snd = P'.map Prod.snd) : ∃ Q : List (ℝ × ℝ × Bool),
      P = Q.map (fun q => (q.1, q.2.2)) ∧ P' = Q.map fun q => (q.2.1, q.2.2) := by
  induction P generalizing P' with
  | nil =>
    obtain rfl : P' = [] := by simpa using h.symm
    exact ⟨[], rfl, rfl⟩
  | cons a P ih =>
    obtain _ | ⟨b, P'⟩ := P'
    · simp at h
    · obtain ⟨h1, h2⟩ := List.cons.inj h
      obtain ⟨Q, rfl, rfl⟩ := ih h2
      exact ⟨(a.1, b.1, a.2) :: Q, rfl, by rw [List.map_cons, h1]⟩

/-- Vertical strands, one by one. -/
theorem vertPicture_eq_biUnion (H : ℝ) (L : List (ℝ × Bool)) :
    vertPicture H L = ⋃ a ∈ L, vertPicture H [a] := by
  simp only [vertPicture, List.mem_singleton, iUnion_iUnion_eq_left]

/-- **Vertices move to other places in the same order.** -/
theorem exists_isFanBraid_slide (n : ℕ) (w : Fin 3 → List Bool) {P P' : List (ℝ × Bool)}
    (hP : IsVertexRow P) (hP' : IsVertexRow P') (h : P.map Prod.snd = P'.map Prod.snd) :
    ∃ (a c : ℕ) (X : FramedTangleB a c) (g : Fin P.length → ℝ → Space),
      IsFanBraid n w [] P P' (fun i => (P.get i).2) g X ∧
        FT.IsMember (𝟙 (FT.of (portWord w ++ fans n (P.map Prod.snd)))) X := by
  obtain ⟨Q, rfl, rfl⟩ := exists_eq_map_of_map_snd_eq h
  -- the ends of the strands at the beginning and at the end
  set Z : List (ℝ × ℝ × Bool) := (rowPlaces n w []).map (fun a => (a.1, a.1, a.2)) ++
    (Q.map fun q => (fanLegs n q.2.2).map fun l =>
      (l.1 + (3 - q.1), l.1 + (3 - q.2.1), l.2)).flatten
    with hZ
  have hZ1 : Z.map (fun p => (p.1, p.2.2)) = rowPlaces n w (Q.map fun q => (q.1, q.2.2)) := by
    rw [hZ, List.map_append, List.map_flatten, List.map_map, List.map_map, rowPlaces, rowPlaces]
    simp only [List.map_nil, List.flatten_nil, List.append_nil, List.map_map, Function.comp_def,
      endPlaces_eq_map_fanLegs, List.map_id']
  have hZ2 : Z.map (fun p => (p.2.1, p.2.2)) = rowPlaces n w (Q.map fun q => (q.2.1, q.2.2)) := by
    rw [hZ, List.map_append, List.map_flatten, List.map_map, List.map_map, rowPlaces, rowPlaces]
    simp only [List.map_nil, List.flatten_nil, List.append_nil, List.map_map, Function.comp_def,
      endPlaces_eq_map_fanLegs, List.map_id']
  have hZp : Z.Pairwise fun p q => p.1 < q.1 ∧ p.2.1 < q.2.1 := by
    have h1 := pairwise_rowPlaces (n := n) (w := w) hP
    have h2 := pairwise_rowPlaces (n := n) (w := w) hP'
    rw [← hZ1, List.pairwise_map] at h1
    rw [← hZ2, List.pairwise_map] at h2
    exact h1.and h2
  obtain ⟨W, hW, hPW⟩ := exists_lt_of_mem_rowPlaces (n := n) (w := w) hP
  obtain ⟨W', hW', hPW'⟩ := exists_lt_of_mem_rowPlaces (n := n) (w := w) hP'
  obtain ⟨u, hu, hu0, hu1⟩ : ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ z ≤ 1 / 4, u z = 0) ∧
      ∀ z, 3 / 4 ≤ z → u z = 1 :=
    ⟨fun z => smoothTransition (2 * z - 1 / 2), smoothTransition.contDiff.comp (by fun_prop),
      fun z hz => smoothTransition.zero_of_nonpos (by linarith),
      fun z hz => smoothTransition.one_of_one_le (by linarith)⟩
  obtain ⟨a, c, X, -, hX1, hX2, hX3, hX4⟩ := exists_slide (W := max W W')
    (u := fun z => smoothTransition (u z)) hZp (lt_max_of_lt_left hW) (fun p hp => by
      have h1 := hPW (p.1, p.2.2) (hZ1 ▸ List.mem_map_of_mem hp)
      have h2 := hPW' (p.2.1, p.2.2) (hZ2 ▸ List.mem_map_of_mem hp)
      exact ⟨h1.1, lt_max_of_lt_left h1.2, h2.1, lt_max_of_lt_right h2.2⟩)
    (smoothTransition.contDiff.comp hu) (fun z hz => by rw [hu0 z hz, smoothTransition.zero])
    (fun z hz => by rw [hu1 z hz, smoothTransition.one])
    fun z => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hw : Z.map (fun p => p.2.2) =
      portWord w ++ fans n ((Q.map fun q => (q.1, q.2.2)).map Prod.snd) := by
    rw [← map_snd_rowPlaces, ← hZ1, List.map_map]
    rfl
  rw [hw] at hX3
  obtain ⟨q, hq, hQ⟩ : ∃ q : Fin (Q.map fun q => (q.1, q.2.2)).length → ℝ × ℝ × Bool,
      (∀ i, (Q.map fun q => (q.1, q.2.2)).get i = ((q i).1, (q i).2.2)) ∧ Q = List.ofFn q :=
    ⟨fun i => Q.get (i.cast (by simp)), fun i => by simp,
      List.ext_get (by simp) fun k h1 h2 => by simp⟩
  have hmem : ∀ z, z ∈ Q ↔ ∃ i, q i = z := fun z =>
    (iff_of_eq (congrArg (z ∈ ·) hQ)).trans List.mem_ofFn
  have hq3 : ∀ i, (q i).1 ≤ -3 ∧ (q i).2.1 ≤ -3 := fun i =>
    ⟨hP.le _ (List.mem_map_of_mem ((hmem _).2 ⟨i, rfl⟩)),
      hP'.le _ (List.mem_map_of_mem ((hmem _).2 ⟨i, rfl⟩))⟩
  have hq1 : ∀ i j, i < j → (q j).1 + 1 ≤ (q i).1 ∧ (q j).2.1 + 1 ≤ (q i).2.1 := fun i j hij => by
    have h1 := (List.pairwise_map.1 hP.pairwise).and (List.pairwise_map.1 hP'.pairwise)
    rw [hQ, List.pairwise_ofFn] at h1
    exact h1 hij
  refine ⟨a, c, X, fun i t => !₂[0, (q i).1 + ((q i).2.1 - (q i).1) * smoothTransition t, 0], ?_,
    hX3⟩
  have hdist : ∀ i j, i < j → ∀ t : ℝ, 1 ≤ (q i).1 + ((q i).2.1 - (q i).1) * smoothTransition t -
      ((q j).1 + ((q j).2.1 - (q j).1) * smoothTransition t) := fun i j hij t => by
    obtain ⟨h1, h2⟩ := hq1 i j hij
    nlinarith [smoothTransition.nonneg t, smoothTransition.le_one t]
  exact
    { contDiff := fun i => contDiff_euclidean.2 fun k => by
        fin_cases k
        exacts [contDiff_const,
          contDiff_const.add (contDiff_const.mul smoothTransition.contDiff), contDiff_const]
      apply_zero := fun i t => rfl
      bounded := by
        refine ⟨∑ i, (|(q i).1| + |(q i).2.1 - (q i).1|), fun i t => ⟨?_, ?_⟩⟩
        · refine le_trans ?_ (Finset.single_le_sum (f := fun i => |(q i).1| +
            |(q i).2.1 - (q i).1|) (fun i _ => by positivity) (Finset.mem_univ i))
          refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
          rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg t)]
          exact mul_le_of_le_one_right (abs_nonneg _) (smoothTransition.le_one t)
        · show |(0 : ℝ)| ≤ _
          rw [abs_zero]
          positivity
      apart := fun i j hij t => by
        left
        show 3 / 4 < |(q i).1 + ((q i).2.1 - (q i).1) * smoothTransition t -
          ((q j).1 + ((q j).2.1 - (q j).1) * smoothTransition t)|
        rcases lt_or_gt_of_ne hij with h | h
        · exact lt_abs.2 (Or.inl (by linarith [hdist i j h t]))
        · exact lt_abs.2 (Or.inr (by linarith [hdist j i h t]))
      rest := fun b hb => absurd hb List.not_mem_nil
      port := fun k i t => by
        left
        show 5 / 8 < |portPlace k - ((q i).1 + ((q i).2.1 - (q i).1) * smoothTransition t)|
        obtain ⟨h1, h2⟩ := hq3 i
        have hk : -2 ≤ portPlace k := by fin_cases k <;> norm_num [portPlace]
        refine lt_abs.2 (Or.inl ?_)
        nlinarith [smoothTransition.nonneg t, smoothTransition.le_one t]
      left := fun i => rfl
      right := fun i => rfl
      mem_left := fun p => by
        have h1 : ∀ i, (q i).1 + ((q i).2.1 - (q i).1) * smoothTransition 0 = (q i).1 := fun i => by
          rw [smoothTransition.zero, mul_zero, add_zero]
        show _ ↔ _ ∨ ∃ i, p = ((q i).1 + ((q i).2.1 - (q i).1) * smoothTransition 0, _)
        simp only [h1, hq, List.not_mem_nil, false_or, List.mem_map, hmem]
        exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨_, ⟨i, rfl⟩, h.symm⟩⟩
      mem_right := fun p => by
        have h1 : ∀ i, (q i).1 + ((q i).2.1 - (q i).1) * smoothTransition 1 = (q i).2.1 :=
          fun i => by rw [smoothTransition.one, mul_one, add_sub_cancel]
        show _ ↔ _ ∨ ∃ i, p = ((q i).1 + ((q i).2.1 - (q i).1) * smoothTransition 1, _)
        simp only [h1, hq, List.not_mem_nil, false_or, List.mem_map, hmem]
        exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨_, ⟨i, rfl⟩, h.symm⟩⟩
      height := hX1
      plain := hX2
      picture := by
        refine ⟨u, hu, hu0, hu1, ?_⟩
        rw [hX4, hZ]
        simp only [List.mem_append, iUnion_or, iUnion_union_distrib]
        congr 1
        · rw [vertPicture_eq_biUnion]
          simp only [List.mem_map, iUnion_exists, biUnion_and', iUnion_iUnion_eq_right, sub_self,
            zero_smul, smul_zero]
          refine iUnion₂_congr fun a _ => ?_
          have h1 : levelShift (fun _ => 0) = id := funext fun p => add_zero p
          rw [h1, funext tangentPairMap_id, image_id']
        · have h1 : Differentiable ℝ fun z => smoothTransition (u z) :=
            (smoothTransition.contDiff.comp hu).differentiable (by simp)
          have h2 : ∀ i, tangentPairMap (J' := 𝓡 3) (levelShift fun z => !₂[0, (q i).1 +
              ((q i).2.1 - (q i).1) * smoothTransition (u z), 0] - !₂[0, 3, 0]) ''
                vertPicture 1 (fanLegs n (q i).2.2) =
              ⋃ l ∈ fanLegs n (q i).2.2, tangentPairMap (J' := 𝓡 3) (levelShift fun z =>
                smoothTransition (u z) • (l.1 + (3 - (q i).1) - (l.1 + (3 - (q i).2.1))) •
                  EuclideanSpace.single 1 1) '' vertPicture 1 [(l.1 + (3 - (q i).1), l.2)] :=
            fun i => by
              rw [vertPicture_eq_biUnion, image_iUnion₂]
              refine iUnion₂_congr fun l _ => levelShift_image_vertPicture_congr (f := fun z =>
                l.1 + 3 - ((q i).1 + ((q i).2.1 - (q i).1) * smoothTransition (u z)))
                ((differentiable_const _).sub ((differentiable_const _).add (h1.const_mul _)))
                l.2 (fun z => ?_) (fun z => ?_) 1
              · ext k
                fin_cases k <;> simp
                ring
              · ext k
                fin_cases k <;> simp
                ring
          simp only [hq, h2]
          ext x
          simp only [List.mem_flatten, List.mem_map, hmem, mem_iUnion]
          constructor
          · rintro ⟨_, ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, h3⟩, h4⟩
            obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h3
            exact ⟨i, l, hl, h4⟩
          · rintro ⟨i, l, hl, h4⟩
            exact ⟨_, ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, List.mem_map_of_mem hl⟩, h4⟩ }

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} [DecidableEq F] {n a c a' c' : ℕ}
  {o : Manifold.Orientation (𝓡∂ 2) S} {lam : Surface.IdealTriangulation S F E}
  {κ : F → EuclideanSpace ℝ (Fin 2) → S} {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool}
  {x : ∀ f, FaceTangle n (portWord (w f))} {f : F} {P Q : List (ℝ × Bool)}
  {T : FramedTangleB a c} {T' : FramedTangleB a' c'} {W : FramedWeb (𝓡∂ 2) S n}

private theorem IsRefilled.exists_isotopic_of_word [T2Space S] (hk : IsFaceCharts o lam κ)
    (hP : IsVertexRow P) (hQ : IsVertexRow Q) {v : List Bool} (hPv : P.map Prod.snd = v)
    (hQv : Q.map Prod.snd = v) (h : IsRefilled lam κ ε w x f P T W)
    {g : FT.of (portWord (w f) ++ fans n v) ⟶ FT.of []} (hg : FT.IsMember g T) (hT' : IsPlain T')
    (hg' : FT.IsMember g T') (hQT : IsOver n (w f) Q T') :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' ∧ IsRefilled lam κ ε w x f Q T' W' := by
  subst hPv
  obtain ⟨_, _, X, s, hX, hm⟩ := exists_isFanBraid_slide n (w f) hP hQ hQv.symm
  exact hX.exists_isotopic hk hQ (by rw [hQv]) hm h (by rwa [Category.id_comp]) hT' hg' hQT

/-- **The places of the vertices do not matter.**  Vertices over a face may be moved to other places
in the same order, and the tangle above them replaced by any member of its class. -/
theorem IsRefilled.exists_isotopic [T2Space S] (hk : IsFaceCharts o lam κ) (hP : IsVertexRow P)
    (hQ : IsVertexRow Q) (hPQ : P.map Prod.snd = Q.map Prod.snd)
    (h : IsRefilled lam κ ε w x f P T W)
    {g : FT.of (portWord (w f) ++ fans n (P.map Prod.snd)) ⟶ FT.of []} (hg : FT.IsMember g T)
    (hT' : IsPlain T') (hg' : FT.IsMember g T') (hQT : IsOver n (w f) Q T') :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' ∧ IsRefilled lam κ ε w x f Q T' W' :=
  h.exists_isotopic_of_word hk hP hQ rfl hPQ.symm hg hT' hg' hQT

/-- The class of a web with vertices at any places over a face. -/
theorem IsRefilled.mk_eq [Finite F] [T2Space S] {R : Type*} [CommRing R] (v : Rˣ)
    (hk : IsFaceCharts o lam κ) (hP : IsVertexRow P) (h : IsRefilled lam κ ε w x f P T W)
    {g : FT.of (portWord (w f) ++ fans n (P.map Prod.snd)) ⟶ FT.of []} (hg : FT.IsMember g T) :
    StatedSLnSkein.mk o R v W =
      fillValue o v lam κ ε w (Function.update x f ⟨P.map Prod.snd, g⟩) := by
  have key : ∀ l, (standardRow (P.map Prod.snd)).map Prod.snd = l →
      ∀ g : FT.of (portWord (w f) ++ fans n l) ⟶ FT.of [], ∃ (a c : ℕ) (T : FramedTangleB a c),
        IsPlain T ∧ FT.IsMember g T ∧ IsOver n (w f) (standardRow (P.map Prod.snd)) T := by
    rintro _ rfl g
    exact exists_isOver (isVertexRow_standardRow _) g
  obtain ⟨_, _, T', hT', hg', hT''⟩ := key _ (map_snd_standardRow _) g
  obtain ⟨W', hW, hW'⟩ := h.exists_isotopic hk hP (isVertexRow_standardRow _)
    (map_snd_standardRow _).symm hg hT' hg' hT''
  rw [(hW'.isFilled hk hg').fillValue_eq v hk]
  exact RingQuot.mkAlgHom_rel R (.inl ⟨_, _, hW, rfl, rfl⟩)

/-- A filled web may be made to have vertices at any places over a face. -/
theorem IsFilled.exists_isRefilled [T2Space S] (hk : IsFaceCharts o lam κ) (hP : IsVertexRow P)
    {g : FT.of (portWord (w f) ++ fans n (P.map Prod.snd)) ⟶ FT.of []}
    (h : IsFilled lam κ ε w (Function.update x f ⟨P.map Prod.snd, g⟩) W) (hT : IsPlain T)
    (hg : FT.IsMember g T) (hPT : IsOver n (w f) P T) :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' ∧ IsRefilled lam κ ε w x f P T W' := by
  have key : ∀ z : FaceTangle n (portWord (w f)), IsFilled lam κ ε w (Function.update x f z) W →
      ∃ (a c : ℕ) (T : FramedTangleB a c),
        IsRefilled lam κ ε w x f (standardRow z.1) T W ∧ FT.IsMember z.2 T := fun z hz => by
    obtain ⟨a, c, T, h1, h2⟩ := hz.isRefilled f
    rw [Function.update_self] at h1 h2
    exact ⟨a, c, T, { h1 with outside := by simpa only [Function.update_idem] using h1.outside },
      h2⟩
  obtain ⟨_, _, T₀, h₀, hT₀⟩ := key _ h
  exact h₀.exists_isotopic_of_word hk (isVertexRow_standardRow _) hP (map_snd_standardRow _) rfl hT₀
    hT hg hPT

end FurtherTheorems.SLnInjective
