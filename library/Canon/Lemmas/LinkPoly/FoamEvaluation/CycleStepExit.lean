/-
Circles along the sides of a cycle of a coloured step.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepCircles
import Canon.Lemmas.LinkPoly.FoamEvaluation.FarColours
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepColouring

/-!
# Parting along a cycle

Where the pigments part at a point or over a pair of points is read off the flows.  A circle that
runs along a side of the cycle of a step either rises or descends at the next point or runs on
along the next side.  It can only go all the way round if the first web runs forward along all
sides or the second backward along all, so otherwise it meets a point at which it leads out.

* `GlFoam.PlaneWeb.parted_coloursAt_iff`, `GlFoam.parted_rimColours_iff`: parting from flows.
* `GlFoam.exit_or_forall_side`: going round the cycle.
* `GlFoam.exists_exit_of_parted_rimColours`: a circle along the cycle leads out.
-/

namespace GlFoam

open Triangulation

variable {n : ℕ} [NeZero n] {N : ℕ} {Γ Γ' : PlaneWeb} {P : Fin n → ℝ × ℝ}
  {γ : Fin Γ.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}
  {S : Finset (Fin N)} {i j : Fin N}

/-- The pigments part at a point if those that flow out of it to the other points do. -/
theorem PlaneWeb.parted_coloursAt_iff (Δ : PlaneWeb) (γ : Fin Δ.numEdges → Finset (Fin N))
    (p : ℝ × ℝ) (i j : Fin N) :
    Parted (Δ.coloursAt γ p) i j ↔ Parted (Set.range (Δ.flowColour γ p)) i j := by
  have hR : ∀ s ∈ Δ.coloursAt γ p, s ∈ Set.range (Δ.flowColour γ p) := by
    rintro _ ⟨e, rfl | rfl, rfl⟩
    exacts [⟨Δ.head e, Δ.flowColour_ends γ rfl⟩, ⟨Δ.tail e, Δ.flowColour_ends γ Sym2.eq_swap⟩]
  have hL : ∀ s ∈ Set.range (Δ.flowColour γ p), s.Nonempty → s ∈ Δ.coloursAt γ p := by
    rintro _ ⟨q, rfl⟩ ⟨a, ha⟩
    by_cases h : ∃ e, s(Δ.tail e, Δ.head e) = s(p, q)
    · obtain ⟨e, he⟩ := h
      exact ⟨e, (Sym2.eq_iff.1 he).imp (·.1) (·.2), (Δ.flowColour_ends γ he).symm⟩
    · simp only [not_exists] at h
      simp [Δ.flowColour_eq_empty γ h] at ha
  constructor <;> rintro ⟨⟨s, hs, hi⟩, t, ht, hj⟩
  exacts [⟨⟨s, hR s hs, hi⟩, t, hR t ht, hj⟩,
    ⟨⟨s, hL s hs ⟨i, hi.1⟩, hi⟩, t, hL t ht ⟨j, hj.1⟩, hj⟩]

/-- The pigments part over a pair of points if the flows of the two webs there and those of the
membrane do. -/
theorem parted_rimColours_iff (p q : ℝ × ℝ) : Parted (rimColours P γ γ' S p q) i j ↔
    Parted {s | s = Γ.flowColour γ p q ∨ s = Γ'.flowColour γ' p q ∨
      (∃ k, s(P k, P (k + 1)) = s(p, q)) ∧ s = S} i j := by
  have hR : ∀ s ∈ rimColours P γ γ' S p q, s = Γ.flowColour γ p q ∨ s = Γ'.flowColour γ' p q ∨
      (∃ k, s(P k, P (k + 1)) = s(p, q)) ∧ s = S := by
    rintro s (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨hk, rfl⟩)
    exacts [Or.inl (Γ.flowColour_ends γ he).symm, Or.inr (Or.inl (Γ'.flowColour_ends γ' he).symm),
      Or.inr (Or.inr ⟨hk, rfl⟩)]
  have seg : ∀ (Δ : PlaneWeb) (δ : Fin Δ.numEdges → Finset (Fin N)) (a : Fin N),
      a ∈ Δ.flowColour δ p q →
        ∃ e, s(Δ.tail e, Δ.head e) = s(p, q) ∧ δ e = Δ.flowColour δ p q := fun Δ δ a ha => by
    by_contra h
    simp only [not_exists, not_and] at h
    have h' : ∀ e, s(Δ.tail e, Δ.head e) ≠ s(p, q) := fun e he =>
      h e he (Δ.flowColour_ends δ he).symm
    simp [Δ.flowColour_eq_empty δ h'] at ha
  have hL : ∀ s a, a ∈ s → (s = Γ.flowColour γ p q ∨ s = Γ'.flowColour γ' p q ∨
      (∃ k, s(P k, P (k + 1)) = s(p, q)) ∧ s = S) → s ∈ rimColours P γ γ' S p q := by
    rintro s a ha (rfl | rfl | ⟨hk, rfl⟩)
    exacts [Or.inl (seg Γ γ a ha), Or.inr (Or.inl (seg Γ' γ' a ha)), Or.inr (Or.inr ⟨hk, rfl⟩)]
  constructor <;> rintro ⟨⟨s, hs, hi⟩, t, ht, hj⟩
  exacts [⟨⟨s, hR s hs, hi⟩, t, hR t ht, hj⟩,
    ⟨⟨s, hL s i hi.1 hs, hi⟩, t, hL t j hj.1 ht, hj⟩]

omit [NeZero n] in
/-- A pigment is in a flow exactly if it flows. -/
theorem PlaneWeb.mem_flowColour (Δ : PlaneWeb) (δ : Fin Δ.numEdges → Finset (Fin N)) (a : Fin N)
    (p q : ℝ × ℝ) : a ∈ Δ.flowColour δ p q ↔ Δ.pigmentFlow δ a p q ≠ 0 := by
  simp [PlaneWeb.flowColour]

/-- The opposite cycle. -/
def reverseCycle (P : Fin n → ℝ × ℝ) (k : Fin n) : ℝ × ℝ :=
  P (-k)

/-- The opposite cycle turns the other way. -/
theorem polygonTurns_reverseCycle (p q : ℝ × ℝ) :
    polygonTurns (reverseCycle P) p q = -polygonTurns P p q := by
  simp only [polygonTurns, reverseCycle, ← Finset.sum_neg_distrib, neg_sub]
  refine Fintype.sum_equiv ((Equiv.neg (Fin n)).trans (Equiv.subRight 1)) _ _ fun k => ?_
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
  rw [sub_add_cancel]
  refine congrArg₂ _ (if_congr ?_ rfl rfl) (if_congr ?_ rfl rfl) <;>
    rw [show -(k + 1) = -k - 1 by abel] <;> exact and_comm

/-- The two cycles have the same sides. -/
theorem exists_reverseCycle_side_iff (p q : ℝ × ℝ) :
    (∃ k, s(reverseCycle P k, reverseCycle P (k + 1)) = s(p, q)) ↔
      ∃ k, s(P k, P (k + 1)) = s(p, q) := by
  constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨-(k + 1), ?_⟩ <;> rw [← hk]
  · rw [reverseCycle, reverseCycle, show -(k + 1) + 1 = -k by abel, Sym2.eq_swap]
  · rw [reverseCycle, reverseCycle, neg_neg, show -(-(k + 1) + 1) = k by abel, Sym2.eq_swap]

omit [NeZero n] in
/-- A pigment flows out of a point to at most one point and into it from at most one. -/
theorem PlaneWeb.IsColouring.eq_of_pigmentFlow_eq (hγ : Γ.IsColouring γ) {a : Fin N}
    {r q q' : ℝ × ℝ} (h : Γ.pigmentFlow γ a r q ≠ 0)
    (h' : Γ.pigmentFlow γ a r q' = Γ.pigmentFlow γ a r q) : q' = q := by
  have hseg : ∀ q, Γ.pigmentFlow γ a r q ≠ 0 → ∃ e, a ∈ γ e ∧
      (Γ.tail e = r ∧ Γ.head e = q ∧ Γ.pigmentFlow γ a r q = 1 ∨
        Γ.tail e = q ∧ Γ.head e = r ∧ Γ.pigmentFlow γ a r q = -1) := by
    intro q hq
    obtain ⟨e, he⟩ : ∃ e, s(Γ.tail e, Γ.head e) = s(r, q) := by
      by_contra hno
      exact hq (Γ.pigmentFlow_eq_zero γ a fun e he => hno ⟨e, he⟩)
    have hae : a ∈ γ e := by
      rwa [← Γ.flowColour_ends γ he, PlaneWeb.mem_flowColour]
    refine ⟨e, hae, ?_⟩
    rcases Sym2.eq_iff.1 he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨h₁, h₂, by rw [← h₁, ← h₂, Γ.pigmentFlow_eq, if_pos hae]⟩
    · refine Or.inr ⟨h₁, h₂, ?_⟩
      rw [← h₁, ← h₂, Γ.pigmentFlow_swap, Γ.pigmentFlow_eq, if_pos hae]
  obtain ⟨e, he, ho⟩ := hseg q' (h' ▸ h)
  obtain ⟨e₁, he₁, ho₁⟩ := hseg q h
  rcases ho with ⟨u, v, w⟩ | ⟨u, v, w⟩ <;> rcases ho₁ with ⟨u₁, v₁, w₁⟩ | ⟨u₁, v₁, w₁⟩ <;>
    try omega
  · rw [← v, ← v₁, show e = e₁ from by_contra fun hne =>
      Finset.disjoint_left.1 (hγ.2.2.1 e e₁ hne (u.trans u₁.symm)) he he₁]
  · rw [← u, ← u₁, show e = e₁ from by_contra fun hne =>
      Finset.disjoint_left.1 (hγ.2.1 e e₁ hne (v.trans v₁.symm)) he he₁]

omit [NeZero n] in
/-- A pigment does not flow between a point and a single other one. -/
theorem PlaneWeb.IsColouring.pigmentFlow_eq_zero_of_support (hγ : Γ.IsColouring γ) {a : Fin N}
    {r q : ℝ × ℝ} (h : ∀ q', q' ≠ q → Γ.pigmentFlow γ a r q' = 0) :
    Γ.pigmentFlow γ a r q = 0 := by
  by_contra hne
  set X := insert q Γ.points
  have hb := Γ.sum_pigmentFlow_out γ a r
    (X := X) fun e => by simp [X, PlaneWeb.points]
  rw [hγ.sum_out_sub_in r a, Finset.sum_eq_single q (fun b _ hb => h b hb)
    (fun hq => absurd (Finset.mem_insert_self _ _) hq)] at hb
  exact hne hb

/-- Out of a point of the cycle it turns only to its two neighbours. -/
theorem eq_or_eq_of_polygonTurns_ne_zero (hP : Function.Injective P) {k : Fin n} {q : ℝ × ℝ}
    (h : polygonTurns P (P (k + 1)) q ≠ 0) : q = P k ∨ q = P (k + 1 + 1) := by
  obtain ⟨l, -, hl⟩ := Finset.mem_image.1
    (not_not.1 (mt polygonTurns_eq_zero h) : s(P (k + 1), q) ∈ polygonSides P)
  rcases Sym2.eq_iff.1 hl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inr (by rw [← h₂, hP h₁])
  · exact Or.inl (by rw [← h₁, add_right_cancel (hP h₂)])

/-- A circle along a side of the cycle rises or descends at its end or runs on along the next,
where one pigment of the pair runs forward in the first web. -/
theorem exit_or_parted_next (hP : Function.Injective P) (hn : 3 ≤ n) (hγ : Γ.IsColouring γ)
    (hstep : IsPigmentStep γ γ' S P) (hi : i ∈ S) (hj : j ∉ S)
    {k : Fin n} (hk : Γ.pigmentFlow γ j (P k) (P (k + 1)) = 1) :
    Parted (rimColours P γ γ' S (P k) (P (k + 1))) i j ∧
      (Parted (Γ.coloursAt γ (P (k + 1))) i j ∨ Parted (Γ'.coloursAt γ' (P (k + 1))) i j ∨
        Γ.pigmentFlow γ j (P (k + 1)) (P (k + 1 + 1)) = 1) := by
  classical
  set r := P (k + 1) with hr
  have hturn := polygonTurns_side hP hn k
  have hj' : ∀ p q, Γ'.pigmentFlow γ' j p q = Γ.pigmentFlow γ j p q := fun p q => by
    rw [hstep, if_neg hj, add_zero]
  have hi' : ∀ p q, Γ'.pigmentFlow γ' i p q = Γ.pigmentFlow γ i p q + polygonTurns P p q :=
    fun p q => by rw [hstep, if_pos hi]
  have hi0 : Γ.pigmentFlow γ i (P k) r = 0 := by
    have e := hi' (P k) r
    rw [hturn] at e
    rcases Γ.pigmentFlow_sign γ (P k) r with h | h
    · rcases h i with h' | h'
      · exact h'
      · rcases Γ'.pigmentFlow_sign γ' (P k) r with h'' | h'' <;> have := h'' i <;> omega
    · have := h j
      omega
  refine ⟨(parted_rimColours_iff _ _).2 ⟨⟨S, Or.inr (Or.inr ⟨⟨k, rfl⟩, rfl⟩), hi, hj⟩,
    _, Or.inl rfl, by rw [PlaneWeb.mem_flowColour, hk]; exact one_ne_zero,
    by rw [PlaneWeb.mem_flowColour, not_not]; exact hi0⟩, ?_⟩
  by_cases hA : Parted (Γ.coloursAt γ r) i j
  · exact Or.inl hA
  refine Or.inr (or_iff_not_imp_left.2 fun hA' => ?_)
  rw [Γ.parted_coloursAt_iff] at hA
  rw [Γ'.parted_coloursAt_iff] at hA'
  have back : Γ.pigmentFlow γ j r (P k) = -1 := by rw [Γ.pigmentFlow_swap, hk]
  have back' : Γ.pigmentFlow γ i r (P k) = 0 := by rw [Γ.pigmentFlow_swap, hi0, neg_zero]
  have hsub : ∀ q, Γ.pigmentFlow γ i r q ≠ 0 → Γ.pigmentFlow γ j r q ≠ 0 := fun q hq hq' => hA
    ⟨⟨_, ⟨q, rfl⟩, by simp [PlaneWeb.mem_flowColour, hq],
      by simp [PlaneWeb.mem_flowColour, hq']⟩,
      _, ⟨P k, rfl⟩, by simp [PlaneWeb.mem_flowColour, back],
      by simp [PlaneWeb.mem_flowColour, back']⟩
  set X := Γ.points ∪ Γ'.points
  have mem : ∀ e, Γ.tail e ∈ X ∧ Γ.head e ∈ X := fun e => by simp [X, PlaneWeb.points]
  have bal : ∀ a, ∑ q ∈ X, Γ.pigmentFlow γ a r q = 0 := fun a => by
    rw [Γ.sum_pigmentFlow_out γ a r mem]
    exact hγ.sum_out_sub_in r a
  have inX : ∀ a q, Γ.pigmentFlow γ a r q ≠ 0 → q ∈ X := fun a q hq => by
    obtain ⟨e, he⟩ : ∃ e, s(Γ.tail e, Γ.head e) = s(r, q) := by
      by_contra hno
      exact hq (Γ.pigmentFlow_eq_zero γ a fun e he => hno ⟨e, he⟩)
    rcases Sym2.eq_iff.1 he with ⟨-, rfl⟩ | ⟨rfl, -⟩
    exacts [(mem e).2, (mem e).1]
  -- the pigment `j` leaves once
  obtain ⟨q, hq⟩ : ∃ q, Γ.pigmentFlow γ j r q = 1 := by
    by_contra hno
    simp only [not_exists] at hno
    have hle : ∀ q, Γ.pigmentFlow γ j r q ≤ 0 := fun q => by
      rcases Γ.pigmentFlow_sign γ r q with h | h <;> rcases h j with h' | h' <;>
        first | omega | exact absurd h' (hno q)
    have h0 := (Finset.sum_eq_zero_iff_of_nonpos fun q _ => hle q).1 (bal j) (P k)
      (inX j _ (by omega))
    omega
  have ofj : ∀ q', Γ.pigmentFlow γ j r q' ≠ 0 → q' = P k ∨ q' = q := fun q' hq' => by
    rcases Γ.pigmentFlow_sign γ r q' with h | h <;> rcases h j with h' | h'
    exacts [absurd h' hq', Or.inr (hγ.eq_of_pigmentFlow_eq (by omega) (h'.trans hq.symm)),
      absurd h' hq', Or.inl (hγ.eq_of_pigmentFlow_eq (by omega) (h'.trans back.symm))]
  -- so `i` is absent in the first web
  have habs : ∀ q', Γ.pigmentFlow γ i r q' = 0 := by
    intro q'
    by_contra hne
    have hb := bal i
    rw [Finset.sum_eq_single q (fun b _ hb => ?_) (fun h => absurd (inX j q (by omega)) h)] at hb
    · rcases ofj q' (hsub q' hne) with rfl | rfl
      exacts [hne back', hne hb]
    · by_contra h
      rcases ofj b (hsub b h) with rfl | rfl
      exacts [h back', hb rfl]
  -- and in the second leaves along the next side
  have hnext : Γ'.pigmentFlow γ' i r (P (k + 1 + 1)) = 1 := by
    rw [hi', habs, zero_add, hr, polygonTurns_side hP hn]
  by_contra hne
  refine hA' ⟨⟨_, ⟨P (k + 1 + 1), rfl⟩, by simp [PlaneWeb.mem_flowColour, hnext], ?_⟩,
    _, ⟨q, rfl⟩, by simp [PlaneWeb.mem_flowColour, hj', hq], ?_⟩
  · rw [PlaneWeb.mem_flowColour, hj', not_not]
    by_contra h
    rcases ofj _ h with e | e
    · rw [e, hi', back', zero_add, hr, show polygonTurns P (P (k + 1)) (P k) =
          -polygonTurns P (P k) (P (k + 1)) by
        simp only [polygonTurns, ← Finset.sum_neg_distrib, neg_sub], hturn] at hnext
      omega
    · exact hne (e ▸ hq)
  · rw [PlaneWeb.mem_flowColour, hi', habs, zero_add, not_not]
    by_contra h
    rcases eq_or_eq_of_polygonTurns_ne_zero hP h with rfl | rfl
    · rw [back] at hq
      omega
    · exact hne hq

/-- A circle along a side between the two walls runs on in the same way or leads out at the end. -/
theorem exit_or_walls_next (hP : Function.Injective P) (hn : 3 ≤ n) (hγ : Γ.IsColouring γ)
    (hγ' : Γ'.IsColouring γ') (hstep : IsPigmentStep γ γ' S P) (hi : i ∈ S) (hj : j ∈ S)
    {k : Fin n} (hk : Γ.pigmentFlow γ i (P k) (P (k + 1)) = -1 ∧
      Γ.pigmentFlow γ j (P k) (P (k + 1)) = 0) :
    Parted (rimColours P γ γ' S (P k) (P (k + 1))) i j ∧
      (Parted (Γ.coloursAt γ (P (k + 1))) i j ∨ Parted (Γ'.coloursAt γ' (P (k + 1))) i j ∨
        (Γ.pigmentFlow γ i (P (k + 1)) (P (k + 1 + 1)) = -1 ∧
          Γ.pigmentFlow γ j (P (k + 1)) (P (k + 1 + 1)) = 0)) := by
  classical
  obtain ⟨hx, hy⟩ := hk
  set r := P (k + 1) with hr
  have hturn := polygonTurns_side hP hn k
  have step : ∀ a ∈ ({i, j} : Finset (Fin N)), ∀ p q,
      Γ'.pigmentFlow γ' a p q = Γ.pigmentFlow γ a p q + polygonTurns P p q := fun a ha p q => by
    have : a ∈ S := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    rw [hstep, if_pos this]
  have x' : Γ'.pigmentFlow γ' i (P k) r = 0 := by rw [step i (by simp), hx, hturn]; omega
  have y' : Γ'.pigmentFlow γ' j (P k) r = 1 := by rw [step j (by simp), hy, hturn, zero_add]
  have bx : Γ.pigmentFlow γ i r (P k) = 1 := by rw [Γ.pigmentFlow_swap, hx, neg_neg]
  have bY : Γ.pigmentFlow γ j r (P k) = 0 := by rw [Γ.pigmentFlow_swap, hy, neg_zero]
  have bx' : Γ'.pigmentFlow γ' i r (P k) = 0 := by rw [Γ'.pigmentFlow_swap, x', neg_zero]
  have bY' : Γ'.pigmentFlow γ' j r (P k) = -1 := by rw [Γ'.pigmentFlow_swap, y']
  refine ⟨(parted_rimColours_iff _ _).2 ⟨⟨_, Or.inl rfl, by simp [PlaneWeb.mem_flowColour, hx],
    by simp [PlaneWeb.mem_flowColour, hy]⟩, _, Or.inr (Or.inl rfl),
    by simp [PlaneWeb.mem_flowColour, y'], by simp [PlaneWeb.mem_flowColour, x']⟩, ?_⟩
  by_cases hA : Parted (Γ.coloursAt γ r) i j
  · exact Or.inl hA
  refine Or.inr (or_iff_not_imp_left.2 fun hA' => ?_)
  rw [Γ.parted_coloursAt_iff] at hA
  rw [Γ'.parted_coloursAt_iff] at hA'
  have hsub : ∀ q, Γ.pigmentFlow γ j r q ≠ 0 → Γ.pigmentFlow γ i r q ≠ 0 := fun q hq hq' => hA
    ⟨⟨_, ⟨P k, rfl⟩, by simp [PlaneWeb.mem_flowColour, bx],
      by simp [PlaneWeb.mem_flowColour, bY]⟩,
      _, ⟨q, rfl⟩, by simp [PlaneWeb.mem_flowColour, hq],
      by simp [PlaneWeb.mem_flowColour, hq']⟩
  -- so `j` is absent in the first web
  have habs : ∀ q, Γ.pigmentFlow γ j r q = 0 := by
    intro q
    by_contra hne
    have ne : ∀ q, Γ.pigmentFlow γ j r q ≠ 0 → Γ.pigmentFlow γ i r q = -1 := fun q hq => by
      rcases Γ.pigmentFlow_sign γ r q with h | h <;> rcases h i with h' | h'
      exacts [absurd h' (hsub q hq),
        absurd ((hγ.eq_of_pigmentFlow_eq (by omega) (h'.trans bx.symm)) ▸ bY) hq,
        absurd h' (hsub q hq), h']
    refine hne (hγ.pigmentFlow_eq_zero_of_support fun b hb => by_contra fun h => hb ?_)
    exact hγ.eq_of_pigmentFlow_eq (hsub q hne) ((ne b h).trans (ne q hne).symm)
  have hnext' : Γ'.pigmentFlow γ' i r (P (k + 1 + 1)) = 0 := by
    refine hγ'.pigmentFlow_eq_zero_of_support fun b hb => by_contra fun h => hA'
      ⟨⟨_, ⟨b, rfl⟩, by simp [PlaneWeb.mem_flowColour, h], ?_⟩, _, ⟨P k, rfl⟩,
        by simp [PlaneWeb.mem_flowColour, bY'], by simp [PlaneWeb.mem_flowColour, bx']⟩
    rw [PlaneWeb.mem_flowColour, step j (by simp), habs, zero_add, not_not]
    by_contra h'
    rcases eq_or_eq_of_polygonTurns_ne_zero hP h' with rfl | rfl
    exacts [h bx', hb rfl]
  rw [step i (by simp), hr, polygonTurns_side hP hn] at hnext'
  exact ⟨by rw [hr]; omega, habs _⟩

/-- Going round the cycle, either an exit is reached or what passes from a side to the next holds
on all sides. -/
theorem exit_or_forall_side {B : ℝ × ℝ → ℝ × ℝ → Prop} {E : ℝ × ℝ → Prop} {Q : Fin n → Prop}
    (next : ∀ k, Q k → B (P k) (P (k + 1)) ∧ (E (P (k + 1)) ∨ Q (k + 1))) {k : Fin n} (hk : Q k) :
    (∃ r, E r ∧ Relation.EqvGen B (P k) r) ∨ ∀ l, Q l := by
  refine or_iff_not_imp_left.2 fun hno => ?_
  have main : ∀ t : ℕ, Q (k + t • (1 : Fin n)) ∧
      Relation.EqvGen B (P k) (P (k + t • (1 : Fin n))) := by
    intro t
    induction t with
    | zero => simp only [zero_smul, add_zero]; exact ⟨hk, .refl _⟩
    | succ t ih =>
      obtain ⟨hp, hnext⟩ := next _ ih.1
      have hr : Relation.EqvGen B (P k) (P (k + t • (1 : Fin n) + 1)) :=
        ih.2.trans _ _ _ (.rel _ _ hp)
      rw [show k + (t + 1) • (1 : Fin n) = k + t • (1 : Fin n) + 1 by rw [succ_nsmul]; abel]
      exact ⟨hnext.resolve_left fun h => hno ⟨_, h, hr⟩, hr⟩
  intro l
  have hval : ∀ t : ℕ, ((t • (1 : Fin n) : Fin n) : ℕ) = t % n := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [succ_nsmul, Fin.val_add, ih, Fin.val_one', ← Nat.add_mod]
  have ht : k + (l - k : Fin n).val • (1 : Fin n) = l := by
    rw [show (l - k : Fin n).val • (1 : Fin n) = l - k from
      Fin.ext ((hval _).trans (Nat.mod_eq_of_lt (l - k).isLt))]
    abel
  exact ht ▸ (main _).1

/-- **A circle along the cycle leads out**, unless the first web runs forward along all sides or
the second backward, or the first runs backward and the second forward along all. -/
theorem exists_exit_of_parted_rimColours (hP : Function.Injective P) (hn : 3 ≤ n)
    (hγ : Γ.IsColouring γ) (hγ' : Γ'.IsColouring γ') (hstep : IsPigmentStep γ γ' S P)
    (hf : ∃ k, Γ.netFlow (P k) (P (k + 1)) ≤ 0) (hb : ∃ k, 0 ≤ Γ'.netFlow (P k) (P (k + 1)))
    (hc : ∃ k, 0 ≤ Γ.netFlow (P k) (P (k + 1)) ∨ Γ'.netFlow (P k) (P (k + 1)) ≤ 0)
    {p q : ℝ × ℝ} (h : Parted (rimColours P γ γ' S p q) i j) :
    ∃ r, (Parted (Γ.coloursAt γ r) i j ∨ Parted (Γ'.coloursAt γ' r) i j) ∧
      Relation.EqvGen (fun p q => Parted (rimColours P γ γ' S p q) i j) p r := by
  classical
  obtain ⟨k, hk⟩ := exists_corner_of_parted_rimColours hstep h
  have symB : ∀ u v, Parted (rimColours P γ γ' S u v) i j →
      Parted (rimColours P γ γ' S v u) i j := fun u v hh => by
    rwa [rimColours, Sym2.eq_swap (a := v)]
  suffices ∃ r, (Parted (Γ.coloursAt γ r) i j ∨ Parted (Γ'.coloursAt γ' r) i j) ∧
      Relation.EqvGen (fun p q => Parted (rimColours P γ γ' S p q) i j) (P k) r by
    obtain ⟨r, hr, hkr⟩ := this
    refine ⟨r, hr, Relation.EqvGen.trans _ _ _ ?_ hkr⟩
    rcases Sym2.eq_iff.1 hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.refl _, .rel _ _ h]
  have hside : Parted (rimColours P γ γ' S (P k) (P (k + 1))) i j := by
    rcases Sym2.eq_iff.1 hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h, symB _ _ h]
  -- one of the pigments is in the membrane, the other flows along the side
  have key : ∀ i j : Fin N, i ∈ S → j ∉ S → Γ.pigmentFlow γ j (P k) (P (k + 1)) ≠ 0 →
      ∃ r, (Parted (Γ.coloursAt γ r) i j ∨ Parted (Γ'.coloursAt γ' r) i j) ∧
        Relation.EqvGen (fun p q => Parted (rimColours P γ γ' S p q) i j) (P k) r := by
    intro i j hi hj hne
    have hpos : Γ.pigmentFlow γ j (P k) (P (k + 1)) = 1 ∨
        Γ.pigmentFlow γ j (P k) (P (k + 1)) = -1 := by
      rcases Γ.pigmentFlow_sign γ (P k) (P (k + 1)) with h | h <;> rcases h j with h' | h'
      exacts [absurd h' hne, Or.inl h', absurd h' hne, Or.inr h']
    rcases hpos with hx | hx
    · refine (exit_or_forall_side (Q := fun l => Γ.pigmentFlow γ j (P l) (P (l + 1)) = 1)
        (fun l hl => (exit_or_parted_next hP hn hγ hstep hi hj hl).imp_right or_assoc.2)
        hx).resolve_right fun hall => ?_
      obtain ⟨l, hl⟩ := hf
      rw [← Γ.sum_pigmentFlow γ hγ.1] at hl
      have hnn : ∀ a, 0 ≤ Γ.pigmentFlow γ a (P l) (P (l + 1)) := fun a => by
        have := hall l
        rcases Γ.pigmentFlow_sign γ (P l) (P (l + 1)) with h | h
        · rcases h a with h' | h' <;> omega
        · have := h j
          omega
      have := Finset.single_le_sum (fun a _ => hnn a) (Finset.mem_univ j)
      have := hall l
      omega
    · -- the opposite cycle, from the second web
      set R := reverseCycle P
      have hR : Function.Injective R := fun a b e => neg_injective (hP e)
      have hstep' : IsPigmentStep γ' γ S R := fun a u v => by
        rw [hstep, polygonTurns_reverseCycle]
        split_ifs <;> ring
      have eR : ∀ u v, rimColours R γ' γ S u v = rimColours P γ γ' S u v := fun u v => by
        ext T
        refine ⟨?_, ?_⟩ <;> rintro (h | h | ⟨hk, h⟩)
        exacts [Or.inr (Or.inl h), Or.inl h,
          Or.inr (Or.inr ⟨(exists_reverseCycle_side_iff u v).1 hk, h⟩), Or.inr (Or.inl h),
          Or.inl h, Or.inr (Or.inr ⟨(exists_reverseCycle_side_iff u v).2 hk, h⟩)]
      have hx' : Γ'.pigmentFlow γ' j (R (-(k + 1))) (R (-(k + 1) + 1)) = 1 := by
        simp only [R, reverseCycle, neg_neg, show -(-(k + 1) + 1) = k by abel]
        rw [PlaneWeb.pigmentFlow_swap, hstep, if_neg hj, add_zero, hx, neg_neg]
      rcases exit_or_forall_side (P := R) (B := fun p q => Parted (rimColours R γ' γ S p q) i j)
          (E := fun r => Parted (Γ'.coloursAt γ' r) i j ∨ Parted (Γ.coloursAt γ r) i j)
          (Q := fun l => Γ'.pigmentFlow γ' j (R l) (R (l + 1)) = 1)
          (fun l hl => (exit_or_parted_next hR hn hγ' hstep' hi hj hl).imp_right or_assoc.2) hx'
          with ⟨r, hr, he⟩ | hall
      · simp only [eR, R, reverseCycle, neg_neg] at he
        refine ⟨r, hr.symm, Relation.EqvGen.trans _ _ _ ?_ he⟩
        refine .rel _ _ ((parted_rimColours_iff _ _).2 ⟨⟨S, Or.inr (Or.inr ⟨⟨k, rfl⟩, rfl⟩), hi,
          hj⟩, _, Or.inr (Or.inl rfl), ?_, ?_⟩)
        · rw [PlaneWeb.mem_flowColour, hstep, if_neg hj, add_zero, hx]
          omega
        · rw [PlaneWeb.mem_flowColour, hstep, if_pos hi, polygonTurns_side hP hn, not_not]
          rcases Γ.pigmentFlow_sign γ (P k) (P (k + 1)) with h' | h'
          · have := h' j
            omega
          · rcases h' i with h'' | h''
            · exfalso
              rcases Γ'.pigmentFlow_sign γ' (P k) (P (k + 1)) with g | g <;>
                · have a₁ := g j
                  have a₂ := g i
                  rw [hstep, if_neg hj, add_zero] at a₁
                  rw [hstep, if_pos hi, polygonTurns_side hP hn] at a₂
                  omega
            · omega
      · exfalso
        obtain ⟨l, hl⟩ := hb
        rw [← Γ'.sum_pigmentFlow γ' hγ'.1] at hl
        have h1 := hall (-(l + 1))
        simp only [R, reverseCycle, neg_neg, show -(-(l + 1) + 1) = l by abel] at h1
        rw [PlaneWeb.pigmentFlow_swap] at h1
        have hnp : ∀ a, Γ'.pigmentFlow γ' a (P l) (P (l + 1)) ≤ 0 := fun a => by
          rcases Γ'.pigmentFlow_sign γ' (P l) (P (l + 1)) with h | h
          · have := h j
            omega
          · rcases h a with h' | h' <;> omega
        have := Finset.single_le_sum (f := fun a => -Γ'.pigmentFlow γ' a (P l) (P (l + 1)))
          (fun a _ => neg_nonneg.2 (hnp a)) (Finset.mem_univ j)
        simp only [Finset.sum_neg_distrib] at this
        omega
  obtain ⟨⟨s, hs, hsi, hsj⟩, t, ht, htj, hti⟩ := (parted_rimColours_iff _ _).1 hside
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · have walls : ∀ i j : Fin N, i ∈ S → j ∈ S → Γ.pigmentFlow γ i (P k) (P (k + 1)) = -1 →
        Γ.pigmentFlow γ j (P k) (P (k + 1)) = 0 →
        ∃ r, (Parted (Γ.coloursAt γ r) i j ∨ Parted (Γ'.coloursAt γ' r) i j) ∧
          Relation.EqvGen (fun p q => Parted (rimColours P γ γ' S p q) i j) (P k) r := by
      intro i j hi hj hx hy
      refine (exit_or_forall_side (fun l hl => (exit_or_walls_next hP hn hγ hγ' hstep hi hj hl
        ).imp_right or_assoc.2) (Q := fun l => Γ.pigmentFlow γ i (P l) (P (l + 1)) = -1 ∧
          Γ.pigmentFlow γ j (P l) (P (l + 1)) = 0) ⟨hx, hy⟩).resolve_right fun hall => ?_
      obtain ⟨l, hl⟩ := hc
      obtain ⟨a₁, a₂⟩ := hall l
      have a₂' : Γ'.pigmentFlow γ' j (P l) (P (l + 1)) = 1 := by
        rw [hstep, if_pos hj, a₂, polygonTurns_side hP hn, zero_add]
      rw [← Γ.sum_pigmentFlow γ hγ.1, ← Γ'.sum_pigmentFlow γ' hγ'.1] at hl
      have np : ∀ a, 0 ≤ -Γ.pigmentFlow γ a (P l) (P (l + 1)) := fun a => by
        rcases Γ.pigmentFlow_sign γ (P l) (P (l + 1)) with h | h
        · have := h i
          omega
        · rcases h a with h' | h' <;> omega
      have nn : ∀ a, 0 ≤ Γ'.pigmentFlow γ' a (P l) (P (l + 1)) := fun a => by
        rcases Γ'.pigmentFlow_sign γ' (P l) (P (l + 1)) with h | h
        · rcases h a with h' | h' <;> omega
        · have := h j
          omega
      have b₁ := Finset.single_le_sum (fun a _ => np a) (Finset.mem_univ i)
      have b₂ := Finset.single_le_sum (fun a _ => nn a) (Finset.mem_univ j)
      rw [Finset.sum_neg_distrib] at b₁
      omega
    have eq : ∀ a, a ∈ S → Γ'.pigmentFlow γ' a (P k) (P (k + 1)) =
        Γ.pigmentFlow γ a (P k) (P (k + 1)) + 1 := fun a ha => by
      rw [hstep, if_pos ha, polygonTurns_side hP hn]
    have a₁ := eq i hi
    have a₂ := eq j hj
    obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ :
        Γ.pigmentFlow γ i (P k) (P (k + 1)) = -1 ∧ Γ.pigmentFlow γ j (P k) (P (k + 1)) = 0 ∨
        Γ.pigmentFlow γ j (P k) (P (k + 1)) = -1 ∧ Γ.pigmentFlow γ i (P k) (P (k + 1)) = 0 := by
      rcases Γ.pigmentFlow_sign γ (P k) (P (k + 1)) with g | g <;>
        rcases Γ'.pigmentFlow_sign γ' (P k) (P (k + 1)) with g' | g' <;>
        (have := g i; have := g j; have := g' i; have := g' j
         rcases hs with rfl | rfl | ⟨-, rfl⟩ <;> rcases ht with rfl | rfl | ⟨-, rfl⟩ <;>
          first | contradiction | (simp only [PlaneWeb.mem_flowColour] at *; omega))
    · exact walls i j hi hj h₁ h₂
    · obtain ⟨r, hr, he⟩ := walls j i hj hi h₁ h₂
      exact ⟨r, hr.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩),
        he.mono fun u v h => ⟨h.2, h.1⟩⟩
  · refine key i j hi hj fun h0 => ?_
    have h0' : Γ'.pigmentFlow γ' j (P k) (P (k + 1)) = 0 := by
      rw [hstep, if_neg hj, add_zero, h0]
    rcases ht with rfl | rfl | ⟨-, rfl⟩ <;> simp [PlaneWeb.mem_flowColour, h0, h0', hj] at htj
  · have h0 : Γ.pigmentFlow γ i (P k) (P (k + 1)) ≠ 0 := fun h0 => by
      have h0' : Γ'.pigmentFlow γ' i (P k) (P (k + 1)) = 0 := by
        rw [hstep, if_neg hi, add_zero, h0]
      rcases hs with rfl | rfl | ⟨-, rfl⟩ <;> simp [PlaneWeb.mem_flowColour, h0, h0', hi] at hsi
    obtain ⟨r, hr, he⟩ := key j i hj hi h0
    refine ⟨r, hr.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩), ?_⟩
    exact he.mono fun u v h => ⟨h.2, h.1⟩
  · exfalso
    have same : ∀ a, a ∉ S → Γ'.pigmentFlow γ' a (P k) (P (k + 1)) =
        Γ.pigmentFlow γ a (P k) (P (k + 1)) := fun a ha => by rw [hstep, if_neg ha, add_zero]
    rcases hs with rfl | rfl | ⟨-, rfl⟩ <;> rcases ht with rfl | rfl | ⟨-, rfl⟩ <;>
      first
        | contradiction
        | (simp only [PlaneWeb.mem_flowColour] at *; simp only [same _ hi, same _ hj] at *;
           contradiction)

end GlFoam
