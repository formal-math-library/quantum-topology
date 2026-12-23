/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.EdgeCap
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceFunctional
import Canon.Lemmas.FurtherTheorems.SLnInjective.FanBraidMove
import Canon.Lemmas.FurtherTheorems.SLnInjective.FanBraidPass
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersMoves

/-!
# Two legs of a vertex at an interior edge

Over a face a vertex is brought in front of the other strands to an interior side, and two of its
legs are capped with two neighbouring strands through this side.  The web is isotopic to one with
fewer points on the edges.

## Main definition

* `FurtherTheorems.SLnInjective.sideFork`: the tangle at the side.

## Main results

* `FurtherTheorems.SLnInjective.IsRefilled.exists_fork`: the vertex is brought next to the side.
* `FurtherTheorems.SLnInjective.faceClass_fork`: the class vanishes modulo webs with fewer points.
-/

open scoped Manifold ContDiff
open Set Skein Skein.WebPicture Skein.FramedWeb TangleB CategoryTheory MonoidalCategory

noncomputable section

namespace FurtherTheorems.SLnInjective

section Tangles

variable {a b b₁ b₂ l r s t u : List Bool}

/-- Strands that have passed in front of one word to the right pass back in front of it and another
one. -/
theorem put_front_comp_put_back (d : List Bool) (hb : b = b₁ ++ b₂)
    {hs : s = a ++ b₁ ++ (d ++ b₂) ++ r} {ht : t = a ++ b₁ ++ (b₂ ++ d) ++ r}
    {ht' : t = a ++ (b ++ d) ++ r} {hu : u = a ++ (d ++ b) ++ r}
    {hs' : s = a ++ (b₁ ++ d) ++ (b₂ ++ r)} {hu' : u = a ++ (d ++ b₁) ++ (b₂ ++ r)} :
    put (front d b₂) (a ++ b₁) r hs ht ≫ put (back d b) a r ht' hu =
      put (back d b₁) a (b₂ ++ r) hs' hu' := by
  have h := put_back_front d b₁ hs' hu' hs'
  have h' := put_front_back d b hu ht' hu
  rw [eqToHom_refl] at h h'
  rw [put_front_right_append d b₁ b₂ (hs' := hu') (hm := hs') (hm' := hs) (ht' := ht) hb rfl rfl,
    Category.assoc] at h'
  rw [← Category.id_comp (put (front d b₂) _ _ _ _ ≫ _), ← h, Category.assoc, h', Category.comp_id]

/-- The tangle next to a side: some strands pass in front of others to the left, and two of them are
capped. -/
def sideFork (x : Bool) (i : ℕ) (a b : List Bool) :
    FT.of (a ++ [x, x] ++ b ++ List.replicate (i + 2) (!x)) ⟶
      FT.of (a ++ (List.replicate i (!x) ++ b)) :=
  put (back (List.replicate (i + 2) (!x)) b) (a ++ [x, x]) [] (by simp) rfl ≫
    put (twoCaps x) a (List.replicate i (!x) ++ b) (by simp [List.replicate_succ]) (by simp)

/-- Some strands pass in front of others to the right, then back to the left and further, and two
of them are capped. -/
theorem front_comp_fork (x : Bool) (i : ℕ) {s₁ s₂ s₃ d : List Bool}
    (hd : d = List.replicate (i + 2) (!x)) {a' b' c' e' : List Bool} (hb : b = b₁ ++ b₂)
    (ha : a' = l ++ a) (hc : c' = l ++ a ++ [x, x])
    (h₁ : s₁ = c' ++ b₁ ++ (d ++ b₂) ++ r) (h₂ : s₂ = c' ++ b₁ ++ (b₂ ++ d) ++ r)
    (h₂' : s₂ = c' ++ (b ++ d) ++ r) (h₃ : s₃ = c' ++ (d ++ b) ++ r)
    (h₃' : s₃ = a' ++ [x, x, !x, !x] ++ b') (h₄ : t = a' ++ [] ++ b')
    (h₅ : s₁ = l ++ (a ++ [x, x] ++ b₁ ++ List.replicate (i + 2) (!x)) ++ e')
    (h₆ : t = l ++ (a ++ (List.replicate i (!x) ++ b₁)) ++ e') (he : e' = b₂ ++ r)
    (hb' : b' = List.replicate i (!x) ++ (b ++ r)) :
    put (front d b₂) (c' ++ b₁) r h₁ h₂ ≫ put (back d b) c' r h₂' h₃ ≫
        put (twoCaps x) a' b' h₃' h₄ =
      put (sideFork x i a b₁) l e' h₅ h₆ := by
  subst hd hb ha hc he hb'
  rw [← Category.assoc, put_front_comp_put_back (b₁ := b₁) (b₂ := b₂) _ rfl
    (hs' := by simp [h₁]) (hu' := by simp [h₃]), sideFork, put_comp', put_put, put_put]
  refine comp_eq_comp _ _ _ _ (by simp [h₃]) ?_ ?_
  · exact heq_put_put _ _ _ _ _ (by simp) (by simp)
  · exact heq_put_put _ _ _ _ _ rfl (by simp)

/-- The tangle at a side, when the vertex is next to this side. -/
theorem isMember_fork (x : Bool) (i : ℕ) {L r' a' : List Bool}
    (h : u = a' ++ [x, x] ++ (b ++ List.replicate (i + 2) (!x)) ++ r)
    (g : FT.of (a' ++ (List.replicate i (!x) ++ (b ++ r))) ⟶ FT.of [])
    (hL : L = l ++ (a ++ [x, x] ++ b₁)) (hr : r' = r) (ha : a' = l ++ a) (hb : b = b₁ ++ b₂)
    (hu : L ++ (b₂ ++ List.replicate (i + 2) (!x)) ++ r' = u)
    (hc : l ++ (a ++ (List.replicate i (!x) ++ b₁)) ++ (b₂ ++ r) =
      a' ++ (List.replicate i (!x) ++ (b ++ r))) {m c : ℕ} {T : FramedTangleB m c}
    (hT : FT.IsMember (((FT.of L ◁ FT.braid true (List.replicate (i + 2) (!x)) b₂) ▷ FT.of r') ≫
      eqToHom (congrArg FT.of hu) ≫
      put (back (List.replicate (i + 2) (!x)) b) (a' ++ [x, x]) r h rfl ≫
      put (twoCaps x) a' (List.replicate i (!x) ++ (b ++ r)) (by simp [List.replicate_succ])
        (by simp) ≫ g) T) :
    FT.IsMember (((FT.of l ◁ sideFork x i a b₁) ▷ FT.of (b₂ ++ r)) ≫
      eqToHom (congrArg FT.of hc) ≫ g) T := by
  subst hL hr ha hb hu
  have hs : l ++ (a ++ [x, x] ++ b₁) ++ (List.replicate (i + 2) (!x) ++ b₂) ++ r' =
      l ++ (a ++ [x, x] ++ b₁ ++ List.replicate (i + 2) (!x)) ++ (b₂ ++ r') := by simp
  have h1 := front_comp_fork (a := a) (b := b₁ ++ b₂) (b₁ := b₁) (b₂ := b₂) (l := l) (r := r') x i
    rfl rfl rfl rfl (s₁ := l ++ (a ++ [x, x] ++ b₁) ++ (List.replicate (i + 2) (!x) ++ b₂) ++ r')
    (by simp) (by simp) h rfl (t := l ++ a ++ (List.replicate i (!x) ++ (b₁ ++ b₂ ++ r')))
    (by simp [List.replicate_succ]) (by simp) hs hc.symm rfl rfl
  have h2 : (FT.of (l ++ (a ++ [x, x] ++ b₁)) ◁ FT.braid true (List.replicate (i + 2) (!x)) b₂) ▷
      FT.of r' = put (s := l ++ (a ++ [x, x] ++ b₁) ++ (List.replicate (i + 2) (!x) ++ b₂) ++ r')
        (t := l ++ (a ++ [x, x] ++ b₁) ++ (b₂ ++ List.replicate (i + 2) (!x)) ++ r')
        (front (List.replicate (i + 2) (!x)) b₂) (l ++ a ++ [x, x] ++ b₁) r' (by simp) (by simp) :=
    eq_of_heq ((heq_put (front _ b₂) _ r' rfl rfl).symm.trans
      (heq_put_put _ _ _ _ _ (by simp) rfl))
  rw [h2, eqToHom_refl, Category.id_comp, ← Category.assoc (put (back _ _) _ _ _ _),
    ← Category.assoc (put (front _ _) _ _ _ _), h1, ← isMember_eqToHom_comp hs.symm] at hT
  simp only [put, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hT
  exact hT

end Tangles

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}
  {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool} {R : Type*} [CommRing R] {q : Rˣ}

/-- The ends of the tangle over a face: up to the port of the side `k`, at this port, to the right
of it, and at the vertices. -/
theorem exists_rowPlaces_eq (n : ℕ) (c : Fin 3 → List Bool) (k : Fin 3) (Q : List (ℝ × Bool)) :
    ∃ L B V : List (ℝ × Bool),
      rowPlaces n c Q = L ++ endPlaces (c k).length (portPlace k) (c k).get ++ B ++ V ∧
      L.length = ∑ i ∈ Finset.Iio k, (c i).length ∧
      (L ++ endPlaces (c k).length (portPlace k) (c k).get ++ B).map Prod.snd = portWord c ∧
      V.map Prod.snd = fans n (Q.map Prod.snd) ∧ (∀ p ∈ L, p.1 < 3 - portPlace k) ∧
      (∀ p ∈ B, 4 - portPlace k < p.1 ∧ p.1 < 7) ∧ ∀ p ∈ V, ∃ a ∈ Q, |3 - a.1 - p.1| < 1 / 4 := by
  obtain ⟨L, B, hLB, hlen, hL, hB⟩ := exists_flatten_ofFn_eq
    (fun l : Fin 3 => endPlaces (c l).length (portPlace l) (c l).get) k
  have hlt : ∀ {i j : Fin 3}, i < j → portPlace j + 2 ≤ portPlace i := fun {i j} hij => by
    have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
    simp only [portPlace]
    linarith
  have h1 : (L ++ endPlaces (c k).length (portPlace k) (c k).get ++ B).map Prod.snd =
      portWord c := by
    have h := map_snd_rowPlaces (n := n) (w := c) (P := [])
    rw [rowPlaces, hLB] at h
    simpa [fans] using h
  have h2 := map_snd_rowPlaces (n := n) (w := c) (P := Q)
  rw [rowPlaces, hLB, List.map_append, h1, List.append_cancel_left_eq] at h2
  refine ⟨L, B, _, by rw [rowPlaces, hLB], ?_, h1, h2, fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_⟩
  · simpa [endPlaces] using hlen
  · obtain ⟨l, hl, hp⟩ := hL p hp
    linarith [abs_lt.1 (abs_lt_of_mem_endPlaces hp), hlt hl]
  · obtain ⟨l, hl, hp⟩ := hB p hp
    have h3 := abs_lt.1 (abs_lt_of_mem_endPlaces hp)
    have h4 : portPlace l = 2 - 2 * ((l : ℕ) : ℝ) := rfl
    have h5 : ((l : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ l.2
    constructor <;> linarith [hlt hl]
  · obtain ⟨_, hl, hp⟩ := List.mem_flatten.1 hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
    exact ⟨a, ha, abs_lt_of_mem_endPlaces hp⟩

/-- **A vertex is brought next to a side.**  Let the tangle above the vertices begin with the legs
of the first vertex, which pass in front of other strands to the side `k` and two of which are
capped there.  Then the web is isotopic to one with this vertex next to the port of the side. -/
theorem IsRefilled.exists_fork [T2Space S] [DecidableEq F] (hk : IsFaceCharts o lam κ)
    {X : ∀ f, FaceTangle n (portWord (w f))} {f : F} {k : Fin 3} {v a b : List Bool} {x : Bool}
    {i : ℕ} (hi : i + 2 = n) {h : portWord (w f) ++ fans n ((!x) :: v) =
      a ++ [x, x] ++ (b ++ List.replicate (i + 2) (!x)) ++ fans n v}
    (ha : ∑ l ∈ Finset.Iio k, (w f l).length ≤ a.length)
    (ha' : a.length + 2 ≤ ∑ l ∈ Finset.Iic k, (w f l).length)
    {g : FT.of (a ++ (List.replicate i (!x) ++ (b ++ fans n v))) ⟶ FT.of []} {m c : ℕ}
    {T : FramedTangleB m c} {W : FramedWeb (𝓡∂ 2) S n}
    (hT : IsRefilled lam κ ε w X f (standardRow ((!x) :: v)) T W)
    (hgT : FT.IsMember (put (back (List.replicate (i + 2) (!x)) b) (a ++ [x, x]) (fans n v) h
      rfl ≫ put (twoCaps x) a (List.replicate i (!x) ++ (b ++ fans n v))
        (by simp [List.replicate_succ]) (by simp) ≫ g) T) :
    ∃ (Q L R : List (ℝ × Bool)) (a' b' : List Bool)
      (hc : L.map Prod.snd ++ (a' ++ (List.replicate i (!x) ++ b')) ++ R.map Prod.snd =
        a ++ (List.replicate i (!x) ++ (b ++ fans n v))) (m' c' : ℕ) (T' : FramedTangleB m' c')
      (W' : FramedWeb (𝓡∂ 2) S n), IsVertexRow Q ∧ (∀ p ∈ Q, p.1 ≤ -5) ∧
      rowPlaces n (w f) Q = L ++ endPlaces (w f k).length (portPlace k) (w f k).get ++ R ∧
      (endPlaces (w f k).length (portPlace k) (w f k).get).map Prod.snd = a' ++ [x, x] ++ b' ∧
      L.length = ∑ j ∈ Finset.Iio k, (w f j).length ∧ (∀ p ∈ L, p.1 < 3 - portPlace k) ∧
      (∀ p ∈ R, 4 - portPlace k < p.1) ∧ W.Isotopic W' ∧
      IsRefilled lam κ ε w X f ((portPlace k - 1, !x) :: Q) T' W' ∧
      FT.IsMember (((FT.of (L.map Prod.snd) ◁ sideFork x i a' b') ▷ FT.of (R.map Prod.snd)) ≫
        eqToHom (congrArg FT.of hc) ≫ g) T' := by
  subst hi
  -- the places of the vertices
  obtain ⟨Q, hQ⟩ : ∃ Q, standardRow ((!x) :: v) = (vertexPlace 0, !x) :: Q := ⟨_, List.ofFn_succ⟩
  have hrow := isVertexRow_standardRow ((!x) :: v)
  have hQv := map_snd_standardRow ((!x) :: v)
  rw [show vertexPlace 0 = -4 by simp [vertexPlace]] at hQ
  rw [hQ] at hrow hQv hT
  replace hQv : Q.map Prod.snd = v := (List.cons.inj hQv).2
  obtain ⟨hQ5, hQs⟩ := List.pairwise_cons.1 hrow.pairwise
  replace hQ5 : ∀ p ∈ Q, p.1 ≤ -5 := fun p hp => by linarith [hQ5 p hp]
  have hrQ : IsVertexRow Q := ⟨hQs, fun p hp => hrow.le p (List.mem_cons_of_mem _ hp)⟩
  obtain ⟨L, B, V, hLDB, hLl, hpw, hV, hL, hB, hVQ⟩ := exists_rowPlaces_eq (i + 2) (w f) k Q
  set D := endPlaces (w f k).length (portPlace k) (w f k).get with hDdef
  have hDl : D.length = (w f k).length := by simp [hDdef, endPlaces]
  -- the words
  rw [List.map_append, List.map_append] at hpw
  have hab : L.map Prod.snd ++ D.map Prod.snd ++ B.map Prod.snd = a ++ [x, x] ++ b := by
    have h1 : fans (i + 2) ((!x) :: v) = List.replicate (i + 2) (!x) ++ fans (i + 2) v := rfl
    rw [← hpw, h1] at h
    refine List.append_cancel_right (bs := List.replicate (i + 2) (!x) ++ fans (i + 2) v) ?_
    simpa using h
  obtain ⟨a', rfl⟩ : L.map Prod.snd <+: a := by
    refine List.prefix_of_prefix_length_le (l₃ := a ++ [x, x] ++ b) ?_ ?_ (by simpa [hLl] using ha)
    · rw [← hab, List.append_assoc]
      exact List.prefix_append _ _
    · rw [List.append_assoc]
      exact List.prefix_append _ _
  obtain ⟨b', hb'⟩ : L.map Prod.snd ++ a' ++ [x, x] <+: L.map Prod.snd ++ D.map Prod.snd := by
    refine List.prefix_of_prefix_length_le (l₃ := L.map Prod.snd ++ a' ++ [x, x] ++ b)
      (List.prefix_append _ _) (hab ▸ List.prefix_append _ _) ?_
    rw [← Finset.Iio_insert, Finset.sum_insert (by simp), ← hDl, ← hLl] at ha'
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at ha' ⊢
    omega
  have hD : a' ++ [x, x] ++ b' = D.map Prod.snd := by
    simpa using hb'
  have hb : b = b' ++ B.map Prod.snd := by
    rw [← hb'] at hab
    simpa using hab.symm
  -- the vertex moves next to the side
  have hp : ∀ l : Fin 3, portPlace l = 2 - 2 * ((l : ℕ) : ℝ) ∧ (0 : ℝ) ≤ (l : ℕ) ∧
      ((l : ℕ) : ℝ) ≤ 2 := fun l =>
    ⟨rfl, Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ l.2⟩
  obtain ⟨hpk, hk0, hk2⟩ := hp k
  have hl : ∀ l : Fin 3, 1 ≤ |portPlace l - (portPlace k - 1)| := fun l => by
    rcases le_or_gt l k with h | h
    · have : ((l : ℕ) : ℝ) ≤ (k : ℕ) := by exact_mod_cast h
      exact le_abs.2 (.inl (by linarith [(hp l).1]))
    · have : ((k : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast h
      exact le_abs.2 (.inr (by linarith [(hp l).1]))
  obtain ⟨m', c', Y, hY, hmY⟩ := exists_isFanBraid_pass (n := i + 2) (w := w f)
    (P := (portPlace k - 1, !x) :: Q) (P' := (-4, !x) :: Q) hrQ (x₀ := portPlace k - 1) (x₁ := -4)
    (by linarith) (by linarith) (fun p hp => le_abs.2 (.inr (by linarith [hQ5 p hp])))
    (fun p hp => le_abs.2 (.inr (by linarith [hQ5 p hp]))) hl
    (fun l => le_abs.2 (.inl (by linarith [(hp l).1, (hp l).2.2])))
    (s := !x) (fun _ => List.mem_cons) (fun _ => List.mem_cons) hLDB
    (fun p hp => by
      rcases List.mem_append.1 hp with hp | hp
      · linarith [hL p hp]
      · linarith [abs_lt.1 (abs_lt_of_mem_endPlaces hp)])
    (fun p hp => ⟨by linarith [(hB p hp).1], by linarith [(hB p hp).2]⟩) fun p hp => by
        obtain ⟨a, ha, h1⟩ := hVQ p hp
        linarith [hQ5 a ha, abs_lt.1 h1]
  have hu : (L ++ D).map Prod.snd ++ (B.map Prod.snd ++ List.replicate (i + 2) (!x)) ++
      V.map Prod.snd = portWord (w f) ++ fans (i + 2) ((!x) :: v) := by
    rw [← hpw, hV, hQv]
    simp [fans]
  obtain ⟨m₁, c₁, T₁, W₁, hT₁, hWW₁, hW₁⟩ := hY.exists_isotopic_left hk hrow
    (by rw [List.map_cons, hQv]; exact hu.symm) hmY hT ((isMember_eqToHom_comp hu).2 hgT)
  have hR : (B ++ V).map Prod.snd = B.map Prod.snd ++ fans (i + 2) v := by
    rw [List.map_append, hV, hQv]
  have hc : L.map Prod.snd ++ (a' ++ (List.replicate i (!x) ++ b')) ++ (B ++ V).map Prod.snd =
      L.map Prod.snd ++ a' ++ (List.replicate i (!x) ++ (b ++ fans (i + 2) v)) := by
    simp [hb, hR]
  refine ⟨Q, L, B ++ V, a', b', hc, m₁, c₁, T₁, W₁, hrQ, hQ5, by rw [hLDB, List.append_assoc],
    hD.symm, hLl, hL, fun p hp => ?_, hWW₁, hW₁, ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    · exact (hB p hp).1
    · obtain ⟨a, ha, h1⟩ := hVQ p hp
      linarith [hQ5 a ha, abs_lt.1 h1]
  · generalize (B ++ V).map Prod.snd = r at hR hc ⊢
    subst hR
    exact isMember_fork x i h g (by rw [List.map_append, hD]) (by rw [hV, hQv]) rfl hb hu hc hT₁

/-- **Two legs of a vertex at an interior edge.**  A vertex is brought in front of the other strands
to an interior side, and two of its legs are capped there.  Then the class of the web is zero modulo
webs with fewer points on the edges. -/
theorem faceClass_fork [T2Space S] [Fintype F] (hn : n ≤ 3) (hk : IsFaceCharts o lam κ) (q : Rˣ)
    (hε : ∀ f k, ε f k ≠ 0) (X : ∀ f, FaceTangle n (portWord (w f))) (f : F) (k : Fin 3)
    (hfk : ¬ lam.IsBoundaryEdge (lam.side f k)) (v a b : List Bool) (x : Bool) (i : ℕ)
    (hi : i + 2 = n) (h : portWord (w f) ++ fans n ((!x) :: v) =
      a ++ [x, x] ++ (b ++ List.replicate (i + 2) (!x)) ++ fans n v)
    (ha : ∑ l ∈ Finset.Iio k, (w f l).length ≤ a.length)
    (ha' : a.length + 2 ≤ ∑ l ∈ Finset.Iic k, (w f l).length)
    (g : FT.of (a ++ (List.replicate i (!x) ++ (b ++ fans n v))) ⟶ FT.of []) :
    faceClass o q lam κ ε w X f ⟨(!x) :: v,
      put (back (List.replicate (i + 2) (!x)) b) (a ++ [x, x]) (fans n v) h rfl ≫
        put (twoCaps x) a (List.replicate i (!x) ++ (b ++ fans n v))
          (by simp [List.replicate_succ]) (by simp) ≫ g⟩ = 0 := by
  classical
  refine faceClass_eq_zero hk fun hT hgT => ?_
  obtain ⟨Q, L, R, a', b', hc, m, c, T', W', hQ, hQ5, -, hD, hL, -, -, hWW', hW', hT'⟩ :=
    hT.exists_fork hk hi ha ha' hgT
  rw [StatedSLnSkein.mk_eq_of_isotopic hWW']
  subst hi
  have hab : (a' ++ [x, x] ++ b').length = (w f k).length := by
    rw [← hD]
    simp [endPlaces]
  have hlt : (a' ++ (List.replicate i (!x) ++ b')).length < (w f k).length := by
    rw [← hab]
    simp
    omega
  exact hW'.mk_mem_fewerPoints hk hε hfk hQ (fun p hp => (hQ5 p hp).trans (by norm_num))
    (by rw [List.length_map, hL]) hab hlt (sideFork x i a' b') (eqToHom (congrArg FT.of hc) ≫ g) hT'

end FurtherTheorems.SLnInjective
