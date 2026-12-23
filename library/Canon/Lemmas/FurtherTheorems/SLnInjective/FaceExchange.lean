/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceFunctional
import Canon.Lemmas.FurtherTheorems.SLnInjective.FanBraidPass
import Canon.Lemmas.FurtherTheorems.SLnInjective.RefilledPlaces

/-!
# Two neighbouring vertices over a face change places

If a vertex at the bottom of a face passes in front of its neighbour, the class of the web is that
of the web in which the two vertices have changed places.

## Main results

* `FurtherTheorems.SLnInjective.IsFanBraid.fillValue_eq`: vertices that move along a braid.
* `FurtherTheorems.SLnInjective.faceClass_exchange`: a vertex passes in front of its neighbour.
-/

open scoped Manifold ContDiff
open Set Skein Skein.WebPicture CategoryTheory MonoidalCategory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- A member of a class between vertical strands. -/
theorem isMember_put_of_whisker {a b c d u v : List Bool} {f : FT.of c ⟶ FT.of d} {k l : ℕ}
    {X : FramedTangleB k l} (hu : u = a ++ c ++ b) (hv : v = a ++ d ++ b)
    (h : FT.IsMember ((FT.of a ◁ f) ▷ FT.of b) X) : FT.IsMember (put f a b hu hv) X := by
  subst hu hv
  rwa [show put f a b rfl rfl = (FT.of a ◁ f) ▷ FT.of b from eq_of_heq (heq_put ..)]

/-- A vertex passes in front of its neighbour on the right. -/
theorem exists_isFanBraid_exchange (n : ℕ) (w : Fin 3 → List Bool) (v v' : List Bool) (s t : Bool) :
    ∃ (Q P P' : List (ℝ × Bool)) (x₀ x₁ : ℝ) (a c : ℕ) (X : FramedTangleB a c),
      IsVertexRow P ∧ IsVertexRow P' ∧ P.map Prod.snd = v ++ s :: t :: v' ∧
      P'.map Prod.snd = v ++ t :: s :: v' ∧
      IsFanBraid n w Q P P' (fun _ : Unit => s) (fun _ => passPath x₀ x₁) X ∧
      FT.IsMember (put (front (List.replicate n s) (List.replicate n t)) (portWord w ++ fans n v)
        (fans n v') (s := portWord w ++ fans n (v ++ s :: t :: v'))
        (t := portWord w ++ fans n (v ++ t :: s :: v')) (by simp [fans]) (by simp [fans])) X := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, -4 - 2 * (v.length : ℝ) = a := ⟨_, rfl⟩
  have ha' : a ≤ -4 := by
    have : (0 : ℝ) ≤ v.length := Nat.cast_nonneg _
    linarith
  obtain ⟨V, hV, hVv, h1⟩ : ∃ V, IsVertexRow V ∧ V.map Prod.snd = v ∧ ∀ p ∈ V, a + 2 ≤ p.1 := by
    refine ⟨_, isVertexRow_standardRow v, map_snd_standardRow v, fun p hp => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    have : ((i : ℕ) : ℝ) + 1 ≤ v.length := by exact_mod_cast i.2
    simp only [vertexPlace]
    linarith
  obtain ⟨V', hV', hVv', h2⟩ : ∃ V', IsVertexRow V' ∧ V'.map Prod.snd = v' ∧
      ∀ p ∈ V', p.1 ≤ a - 3 := by
    have h : ∀ p ∈ (standardRow v').map (Prod.map (· + a) id), p.1 ≤ a - 3 := fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      have := (isVertexRow_standardRow v').le q hq
      simp only [Prod.map_fst]
      linarith
    refine ⟨_, ⟨?_, fun p hp => (h p hp).trans (by linarith)⟩, ?_, h⟩
    · refine List.pairwise_map.2 ((isVertexRow_standardRow v').pairwise.imp fun h => ?_)
      simp only [Prod.map_fst]
      linarith
    · rw [List.map_map]
      exact map_snd_standardRow v'
  have hrow : ∀ x y : ℝ, x ≤ a → a - 2 ≤ y → y + 1 ≤ x → ∀ b c : Bool,
      IsVertexRow (V ++ (x, b) :: (y, c) :: V') := fun x y hx hy hxy b c => by
    refine ⟨List.pairwise_append.2 ⟨hV.pairwise, List.pairwise_cons.2 ⟨fun p hp => ?_,
      List.pairwise_cons.2 ⟨fun p hp => ?_, hV'.pairwise⟩⟩, fun p hp q hq => ?_⟩, fun p hp => ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hxy
      · have := h2 p hp
        simp only
        linarith
    · have := h2 p hp
      simp only
      linarith
    · have h3 := h1 p hp
      rcases List.mem_cons.1 hq with rfl | hq
      · simp only
        linarith
      rcases List.mem_cons.1 hq with rfl | hq
      · simp only
        linarith
      · linarith [h2 q hq]
    · rcases List.mem_append.1 hp with hp | hp
      · exact hV.le p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · simp only
        linarith
      rcases List.mem_cons.1 hp with rfl | hp
      · simp only
        linarith
      · exact hV'.le p hp
  have hQ : IsVertexRow (V ++ (a - 1, t) :: V') :=
    ⟨(hrow a (a - 1) le_rfl (by linarith) (by linarith) s t).pairwise.sublist (by simp),
      fun p hp => (hrow a (a - 1) le_rfl (by linarith) (by linarith) s t).le p (by
        rcases List.mem_append.1 hp with hp | hp
        · simp [hp]
        · simp [List.mem_cons.1 hp])⟩
  have hport : ∀ k : Fin 3, -2 ≤ portPlace k := fun k => by
    have : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k.2
    simp only [portPlace]
    linarith
  have hd : ∀ q ∈ V ++ (a - 1, t) :: V', 1 ≤ |q.1 - a| ∧ 1 ≤ |q.1 - (a - 2)| := fun q hq => by
    rcases List.mem_append.1 hq with hq | hq
    · have := h1 q hq
      exact ⟨(le_abs_self _).trans' (by linarith), (le_abs_self _).trans' (by linarith)⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨(neg_le_abs _).trans' (by linarith), (le_abs_self _).trans' (by linarith)⟩
    · have := h2 q hq
      exact ⟨(neg_le_abs _).trans' (by linarith), (neg_le_abs _).trans' (by linarith)⟩
  have hL : ∀ p ∈ rowPlaces n w V, p.1 < 3 - a := fun p hp => by
    rcases mem_rowPlaces.1 hp with ⟨k, j, rfl⟩ | ⟨q, hq, j, rfl⟩
    · have := abs_lt.1 (abs_strandPos_lt j)
      simp only [strandPlace]
      linarith [hport k]
    · have := abs_lt.1 (abs_strandPos_lt j)
      show 3 - (q.1 + strandPos n j / 4) < 3 - a
      linarith [h1 q hq]
  have hB : ∀ p ∈ endPlaces n (a - 1) fun _ => !t, 3 - a < p.1 ∧ p.1 < 3 - (a - 2) := fun p hp => by
    obtain ⟨j, rfl⟩ := mem_endPlaces.1 hp
    have := abs_lt.1 (abs_strandPos_lt j)
    constructor <;> linarith
  have hR : ∀ p ∈ (V'.map fun b => endPlaces n b.1 fun _ => !b.2).flatten, 3 - (a - 2) < p.1 :=
    fun p hp => by
      obtain ⟨l, hl, hp⟩ := List.mem_flatten.1 hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
      obtain ⟨j, rfl⟩ := mem_endPlaces.1 hp
      have := abs_lt.1 (abs_strandPos_lt j)
      have := h2 q hq
      show 3 - (a - 2) < 3 - (q.1 + strandPos n j / 4)
      linarith
  obtain ⟨b, c, X, hX, hm⟩ := exists_isFanBraid_pass (n := n) (w := w) hQ
    (show a - 2 < a by linarith) (by linarith) (fun q hq => (hd q hq).1) (fun q hq => (hd q hq).2)
    (fun k => (le_abs_self _).trans' (by linarith [hport k]))
    (fun k => (le_abs_self _).trans' (by linarith [hport k]))
    (s := s) (P := V ++ (a, s) :: (a - 1, t) :: V') (P' := V ++ (a - 1, t) :: (a - 2, s) :: V')
    (fun p => by simp [or_left_comm]) (fun p => by simp [or_left_comm]) (L := rowPlaces n w V)
    (by simp [rowPlaces]) hL hB hR
  refine ⟨_, _, _, _, _, _, _, _, hrow a (a - 1) le_rfl (by linarith) (by linarith) s t,
    hrow (a - 1) (a - 2) (by linarith) le_rfl (by linarith) t s, by simp [hVv, hVv'],
    by simp [hVv, hVv'], hX, isMember_put_of_whisker _ _ ?_⟩
  have e1 : (rowPlaces n w V).map Prod.snd = portWord w ++ fans n v := by
    rw [map_snd_rowPlaces, hVv]
  have e2 : (endPlaces n (a - 1) fun _ => !t).map Prod.snd = List.replicate n t := by
    rw [endPlaces, List.map_reverse, List.map_ofFn]
    simp [Function.comp_def]
  have e3 : ((V'.map fun b => endPlaces n b.1 fun _ => !b.2).flatten).map Prod.snd = fans n v' := by
    simpa [rowPlaces, endPlaces, portWord, hVv'] using
      map_snd_rowPlaces (n := n) (w := fun _ => []) (P := V')
  rw [e1, e2, e3] at hm
  exact hm

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {n : ℕ} {R : Type*} [CommRing R]
  {o : Manifold.Orientation (𝓡∂ 2) S} {lam : Surface.IdealTriangulation S F E}
  {κ : F → EuclideanSpace ℝ (Fin 2) → S} {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool}
  {x : ∀ f, FaceTangle n (portWord (w f))} {f : F}

/-- **Vertices that move along a braid** do not change the class of the web. -/
theorem IsFanBraid.fillValue_eq [DecidableEq F] [Finite F] [T2Space S] {ι : Type*} [Finite ι]
    {Q P P' : List (ℝ × Bool)} {s : ι → Bool} {g : ι → ℝ → EuclideanSpace ℝ (Fin 3)} {a c : ℕ}
    {X : FramedTangleB a c} (hX : IsFanBraid n (w f) Q P P' s g X) (hk : IsFaceCharts o lam κ)
    (q : Rˣ) (hP : IsVertexRow P) (hP' : IsVertexRow P') {v v' : List Bool}
    (hv : P.map Prod.snd = v) (hv' : P'.map Prod.snd = v')
    {m : FT.of (portWord (w f) ++ fans n v) ⟶ FT.of (portWord (w f) ++ fans n v')}
    (hm : FT.IsMember m X) (k : FT.of (portWord (w f) ++ fans n v') ⟶ FT.of []) :
    fillValue o q lam κ ε w (Function.update x f ⟨v, m ≫ k⟩) =
      fillValue o q lam κ ε w (Function.update x f ⟨v', k⟩) := by
  subst hv hv'
  obtain ⟨_, _, T, hT, hg, hPT⟩ := exists_isOver hP (m ≫ k)
  obtain ⟨_, _, T', hT', hg', hPT'⟩ := exists_isOver hP' k
  by_cases h : ∃ W, IsFilled lam κ ε w (Function.update x f ⟨P.map Prod.snd, m ≫ k⟩) W
  · obtain ⟨W, hW⟩ := h
    obtain ⟨W₁, -, h₁⟩ := hW.exists_isRefilled hk hP hT hg hPT
    obtain ⟨W₂, h, h₂⟩ := hX.exists_isotopic hk hP' rfl hm h₁ hg hT' hg' hPT'
    rw [← h₁.mk_eq q hk hP hg, ← h₂.mk_eq q hk hP' hg']
    exact RingQuot.mkAlgHom_rel R (.inl ⟨_, _, h, rfl, rfl⟩)
  by_cases h' : ∃ W, IsFilled lam κ ε w (Function.update x f ⟨P'.map Prod.snd, k⟩) W
  · obtain ⟨W, hW⟩ := h'
    obtain ⟨W₁, -, h₁⟩ := hW.exists_isRefilled hk hP' hT' hg' hPT'
    obtain ⟨_, _, T₂, W₂, hg₂, h, h₂⟩ := hX.exists_isotopic_left hk hP' rfl hm h₁ hg'
    rw [← h₁.mk_eq q hk hP' hg', ← h₂.mk_eq q hk hP hg₂]
    exact (RingQuot.mkAlgHom_rel R (.inl ⟨_, _, h, rfl, rfl⟩)).symm
  rw [fillValue, dif_neg h, fillValue, dif_neg h']

/-- **A vertex passes in front of its neighbour.** -/
theorem faceClass_exchange [Fintype F] [T2Space S] (hk : IsFaceCharts o lam κ) (q : Rˣ)
    (x : ∀ f, FaceTangle n (portWord (w f))) (f : F) (v v' : List Bool) (s t : Bool)
    (k : FT.of (portWord (w f) ++ fans n (v ++ t :: s :: v')) ⟶ FT.of []) :
    faceClass o q lam κ ε w x f ⟨v ++ s :: t :: v', put (front (List.replicate n s)
      (List.replicate n t)) (portWord (w f) ++ fans n v) (fans n v') (by simp [fans])
        (by simp [fans]) ≫ k⟩ = faceClass o q lam κ ε w x f ⟨v ++ t :: s :: v', k⟩ := by
  classical
  obtain ⟨Q, P, P', _, _, _, _, X, hP, hP', h, h', hX, hm⟩ :=
    exists_isFanBraid_exchange n (w f) v v' s t
  exact congrArg Submodule.Quotient.mk (hX.fillValue_eq hk q hP hP' h h' hm k)

end FurtherTheorems.SLnInjective
