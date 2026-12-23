/-
Link homotopies of all strands but one extend to the last one.
-/
import Canon.Lemmas.LinkHomotopy.Move

/-!
# The extension lemma

A link homotopy of all strands of a configuration but the `k`-th can be followed by finitely many
elementary moves of polygons through points in general position; before each move the `k`-th
strand is pushed off the triangle.  So some configuration link-homotopic to the given one ends
with the final positions of the other strands.

## Main definitions and results

* `LinkHomotopy.OtherHomotopy`: a link homotopy of the strands other than the `k`-th.
* `LinkHomotopy.OtherHomotopy.exists_extension`: the extension lemma.
-/

open Set DiscStringLink
open scoped unitInterval

noncomputable section

namespace LinkHomotopy

variable {n : ℕ} {p : Fin n → ℂ}

/-- A link homotopy `H` of the strands of `c` other than the `k`-th; at the time `t` the `j`-th
is `H j (t, ·)`. -/
structure OtherHomotopy (c : Config p) (k : Fin n) (H : Fin n → C(I × I, ℂ × ℝ)) : Prop where
  start : ∀ j, j ≠ k → ∀ s, H j (0, s) = c.path j s
  source : ∀ j, j ≠ k → ∀ t, H j (t, 0) = (p j, 0)
  target : ∀ j, j ≠ k → ∀ t, H j (t, 1) = (p j, 1)
  mem : ∀ j, j ≠ k → ∀ z, H j z ∈ cylinder
  height_mem : ∀ j, j ≠ k → ∀ (t s : I), s ≠ 0 → s ≠ 1 → (H j (t, s)).2 ∈ Ioo (0 : ℝ) 1
  ne : ∀ i j, i ≠ k → j ≠ k → i ≠ j → ∀ t s s', H i (t, s) ≠ H j (t, s')

/-- A base of four points in general position through the end points of a strand. -/
theorem exists_base (z : ℂ) : ∃ P : Finset (ℂ × ℝ), IsGeneric P ∧ 4 ≤ P.card ∧
    ((z, 0) : ℂ × ℝ) ∈ P ∧ ((z, 1) : ℂ × ℝ) ∈ P := by
  classical
  refine ⟨{(z, 0), (z, 1), (z + 1, 0), (z + Complex.I, 1 / 2)}, ?_, ?_, by simp, by simp⟩
  · intro a ha b hb c hc d hd hab hac had hbc hbd hcd
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl hab
        | (rcases hc with rfl | rfl | rfl | rfl <;>
            first
              | exact absurd rfl hac
              | exact absurd rfl hbc
              | (rcases hd with rfl | rfl | rfl | rfl <;>
                  first
                    | exact absurd rfl had
                    | exact absurd rfl hbd
                    | exact absurd rfl hcd
                    | norm_num [vol]))
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] <;> simp

/-- The points at which a polygon near the curve `q` may lie. -/
theorem poly_near {q : I → ℂ × ℝ} {r : ℝ} {A : ℂ × ℝ} {L : List (ℂ × ℝ)} {B : ℂ × ℝ}
    (h : Edges (fun u w => ∃ s, dist u (q s) < r ∧ dist w (q s) < r) A L B) (t : I) :
    ∃ s, dist (poly A L B t) (q s) < r :=
  poly_mem (S := {z | ∃ s, dist z (q s) < r})
    (h.mono fun _ _ ⟨s, hu, hw⟩ _ hz => ⟨s, Metric.mem_ball.1 ((convex_ball (q s) r).segment_subset
      (Metric.mem_ball.2 hu) (Metric.mem_ball.2 hw) hz)⟩) t

/-- An edge property for consecutive samples gives it for the polygon of samples. -/
theorem edges_sampleList {Q : ℂ × ℝ → ℂ × ℝ → Prop} {v : ℕ → ℂ × ℝ} : ∀ {k m : ℕ},
    (∀ l, k ≤ l → l ≤ k + m → Q (v l) (v (l + 1))) →
    Edges Q (v k) (sampleList v (k + 1) m) (v (k + m + 1))
  | k, 0, h => h k le_rfl le_rfl
  | k, m + 1, h => by
    refine ⟨h k le_rfl (by omega), ?_⟩
    have := edges_sampleList (Q := Q) (v := v) (k := k + 1) (m := m) fun l h1 h2 =>
      h l (by omega) (by omega)
    rwa [show k + (m + 1) + 1 = k + 1 + m + 1 by omega]

namespace OtherHomotopy

variable {c : Config p} {k : Fin n} {H : Fin n → C(I × I, ℂ × ℝ)}

/-- A positive number below a positive continuous function on a compact space. -/
theorem exists_pos_le {X : Type*} [TopologicalSpace X] [CompactSpace X] {f : X → ℝ}
    (hf : Continuous f) (h : ∀ x, 0 < f x) : ∃ δ > 0, ∀ x, δ ≤ f x := by
  obtain ⟨δ, hδ, h'⟩ := isCompact_univ.exists_forall_le' hf.continuousOn (fun x _ => h x)
  exact ⟨δ, hδ, fun x => h' x (mem_univ x)⟩

/-- The margins of a link homotopy of the other strands. -/
theorem exists_margin (hH : OtherHomotopy c k H) : ∃ δ > 0,
    (∀ i j, i ≠ k → j ≠ k → i ≠ j → ∀ t s s', δ ≤ dist (H i (t, s)) (H j (t, s'))) ∧
    (∀ i, i ≠ k → ∀ z, δ ≤ dist (H i z) (p k, 0) ∧ δ ≤ dist (H i z) (p k, 1)) ∧
    ∀ i, i ≠ k → ∀ s s', δ ≤ dist (c.path i s) (c.path k s') := by
  classical
  have hinj : ∀ i, i ≠ k → p i ≠ p k := fun i hi e => c.path_ne i k hi 0 0 (by simp [e])
  have hend : ∀ i, i ≠ k → ∀ z : I × I, H i z ≠ (p k, 0) ∧ H i z ≠ (p k, 1) := by
    rintro i hi ⟨t, s⟩
    rcases eq_or_ne s 0 with rfl | h0
    · rw [hH.source i hi]; simp [hinj i hi]
    rcases eq_or_ne s 1 with rfl | h1
    · rw [hH.target i hi]; simp [hinj i hi]
    have := hH.height_mem i hi t s h0 h1
    constructor <;> intro e <;> rw [e] at this <;> simp at this
  have h1 : ∀ z : Fin n × Fin n, ∃ δ > 0, z.1 ≠ k → z.2 ≠ k → z.1 ≠ z.2 →
      ∀ t s s', δ ≤ dist (H z.1 (t, s)) (H z.2 (t, s')) := fun z => by
    by_cases h : z.1 ≠ k ∧ z.2 ≠ k ∧ z.1 ≠ z.2
    · obtain ⟨δ, hδ, h'⟩ := exists_pos_le
        (f := fun w : I × I × I => dist (H z.1 (w.1, w.2.1)) (H z.2 (w.1, w.2.2))) (by fun_prop)
        fun w => dist_pos.2 (hH.ne _ _ h.1 h.2.1 h.2.2 _ _ _)
      exact ⟨δ, hδ, fun _ _ _ t s s' => h' (t, s, s')⟩
    · exact ⟨1, one_pos, fun a b d => absurd ⟨a, b, d⟩ h⟩
  have h2 : ∀ i : Fin n, ∃ δ > 0, i ≠ k →
      (∀ z, δ ≤ dist (H i z) (p k, 0) ∧ δ ≤ dist (H i z) (p k, 1)) ∧
        ∀ s s', δ ≤ dist (c.path i s) (c.path k s') := fun i => by
    by_cases h : i ≠ k
    · obtain ⟨δ, hδ, h'⟩ := exists_pos_le (f := fun z => dist (H i z) (p k, (0 : ℝ))) (by fun_prop)
        fun z => dist_pos.2 (hend i h z).1
      obtain ⟨δ', hδ', h''⟩ := exists_pos_le (f := fun z => dist (H i z) (p k, (1 : ℝ)))
        (by fun_prop) fun z => dist_pos.2 (hend i h z).2
      obtain ⟨δ'', hδ'', h'''⟩ := exists_pos_le
        (f := fun z : I × I => dist (c.path i z.1) (c.path k z.2))
        (continuous_dist.comp (((c.path i).continuous.comp continuous_fst).prodMk
          ((c.path k).continuous.comp continuous_snd)))
        fun z => dist_pos.2 (c.path_ne i k h _ _)
      exact ⟨min δ (min δ' δ''), lt_min hδ (lt_min hδ' hδ''), fun _ =>
        ⟨fun z => ⟨(min_le_left _ _).trans (h' z),
          (min_le_right _ _).trans ((min_le_left _ _).trans (h'' z))⟩,
          fun s s' => (min_le_right _ _).trans ((min_le_right _ _).trans (h''' (s, s')))⟩⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose d₁ hd₁ h₁ using h1
  choose d₂ hd₂ h₂ using h2
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨k, Finset.mem_univ k⟩
  refine ⟨min ((Finset.univ : Finset (Fin n × Fin n)).inf' (hne.product hne) d₁)
    (Finset.univ.inf' hne d₂), lt_min ((Finset.lt_inf'_iff _).2 fun z _ => hd₁ z)
      ((Finset.lt_inf'_iff _).2 fun z _ => hd₂ z), fun i j hi hj hij t s s' => ?_,
    fun i hi z => ?_, fun i hi s s' => ?_⟩
  · exact ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ (i, j)))).trans
      (h₁ (i, j) hi hj hij t s s')
  · have h : min ((Finset.univ : Finset (Fin n × Fin n)).inf' (hne.product hne) d₁)
        (Finset.univ.inf' hne d₂) ≤ d₂ i :=
      (min_le_right _ _).trans (Finset.inf'_le d₂ (Finset.mem_univ i))
    exact ⟨h.trans ((h₂ i hi).1 z).1, h.trans ((h₂ i hi).1 z).2⟩
  · exact ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))).trans
      ((h₂ i hi).2 s s')

/-- **The extension lemma.**  A link homotopy of the strands other than the `k`-th that ends in
vertical strands extends: some configuration link-homotopic to the given one has these vertical
strands. -/
theorem exists_extension (hH : OtherHomotopy c k H) (hp : ∀ j, p j ∈ Metric.ball (0 : ℂ) 1)
    (hend1 : ∀ j, j ≠ k → ∀ s : I, H j (1, s) = (p j, (s : ℝ))) :
    ∃ c' : Config p, c.Homotopic c' ∧ ∀ j, j ≠ k → ∀ s : I, c'.path j s = (p j, (s : ℝ)) := by
  classical
  obtain ⟨δ, hδ, hsep, hend, hstart⟩ := hH.exists_margin
  set η := δ / 24 with hηdef
  have hη : 0 < η := by positivity
  -- uniform continuity of all strands
  obtain ⟨ω, hω, hωd⟩ : ∃ ω > 0, ∀ j, ∀ z w : I × I, dist z w < ω → dist (H j z) (H j w) < η := by
    choose ω hω hωd using fun j => Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous (H j).continuous) η hη
    exact ⟨Finset.univ.inf' ⟨k, Finset.mem_univ k⟩ ω, (Finset.lt_inf'_iff _).2 fun j _ => hω j,
      fun j z w h => hωd j (h.trans_le (Finset.inf'_le _ (Finset.mem_univ j)))⟩
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / ω)
  set M := M₀ + 1 with hMdef
  have hfine : 1 / ((M : ℝ) + 1) < ω := by
    rw [div_lt_iff₀ (by positivity)]
    have h' : 1 / ω * ω < M₀ * ω := mul_lt_mul_of_pos_right hM₀ hω
    rw [div_mul_cancel₀ _ hω.ne'] at h'
    push_cast [hMdef]
    nlinarith
  have hfine' : ∀ a b : ℕ, a ≤ M + 1 → b ≤ M + 1 → a ≤ b + 1 → b ≤ a + 1 →
      dist (sampleTime M a) (sampleTime M b) < ω := fun a b ha hb h1 h2 => by
    rw [Subtype.dist_eq, Real.dist_eq, sampleTime_val ha, sampleTime_val hb, ← sub_div, abs_div,
      abs_of_pos (show (0 : ℝ) < M + 1 by positivity)]
    refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans_lt hfine
    rw [abs_le]
    constructor
    · have : (b : ℝ) ≤ a + 1 := by exact_mod_cast h2
      linarith
    · have : (a : ℝ) ≤ b + 1 := by exact_mod_cast h1
      linarith
  have hs0 : sampleTime M 0 = 0 := Subtype.ext (by simp [sampleTime_val])
  have hs1 : sampleTime M (M + 1) = 1 := Subtype.ext (by
    rw [sampleTime_val le_rfl]; push_cast; exact div_self (by positivity))
  -- the vertices: time index `m ≤ M + 1`, position `1 ≤ l ≤ M`
  have hpool : ∀ j, ∃ (v : ℕ → ℕ → ℂ × ℝ) (P : Finset (ℂ × ℝ)), j ≠ k →
      IsGeneric P ∧ 4 ≤ P.card ∧ (∀ m, v m 0 = (p j, 0)) ∧ (∀ m, v m (M + 1) = (p j, 1)) ∧
      (∀ m l, m ≤ M + 1 → l ≤ M + 1 → v m l ∈ P ∧
        dist (v m l) (H j (sampleTime M m, sampleTime M l)) < η) ∧
      (∀ m l, m ≤ M + 1 → 1 ≤ l → l ≤ M → v m l ∈ innerCylinder) ∧
      ∀ m l m' l', m ≤ M + 1 → 1 ≤ l → l ≤ M → m' ≤ M + 1 → 1 ≤ l' → l' ≤ M →
        v m l = v m' l' → m = m' ∧ l = l' := by
    intro j
    by_cases hj : j ≠ k
    swap
    · exact ⟨fun _ _ => 0, ∅, fun h => absurd h hj⟩
    obtain ⟨P₀, hP₀, h4, hA, hB⟩ := exists_base (p j)
    obtain ⟨w, P, hP, hPP, hinj, hw⟩ := hP₀.exists_extend h4
      (fun z : Fin (M + 2) × Fin M =>
        Metric.ball (H j (sampleTime M z.1, sampleTime M (z.2 + 1))) η ∩ innerCylinder)
      (fun z => Metric.isOpen_ball.inter isOpen_innerCylinder)
      (fun z => nonempty_ball_inter_inner (hH.mem j hj _) hη)
    let v : ℕ → ℕ → ℂ × ℝ := fun m l => if l = 0 then (p j, 0) else
      if h : m ≤ M + 1 ∧ l ≤ M then w (⟨m, by omega⟩, ⟨l - 1, by omega⟩) else (p j, 1)
    have hv0 : ∀ m, v m 0 = (p j, 0) := fun m => if_pos rfl
    have hv1 : ∀ m, v m (M + 1) = (p j, 1) := fun m => by
      simp only [v, if_neg (Nat.succ_ne_zero M)]
      rw [dif_neg (by omega)]
    have hvm : ∀ m l, m ≤ M + 1 → 1 ≤ l → l ≤ M →
        ∃ z : Fin (M + 2) × Fin M, (z.1 : ℕ) = m ∧ (z.2 : ℕ) + 1 = l ∧ v m l = w z :=
      fun m l hm h1 h2 => ⟨(⟨m, by omega⟩, ⟨l - 1, by omega⟩), rfl,
        show l - 1 + 1 = l by omega, by
          simp only [v, if_neg (show l ≠ 0 by omega), dif_pos (And.intro hm h2)]⟩
    refine ⟨v, P, fun _ => ⟨hP, h4.trans (Finset.card_le_card hPP), hv0, hv1, fun m l hm hl => ?_,
      fun m l hm h1 h2 => ?_, fun m l m' l' hm h1 h2 hm' h1' h2' e => ?_⟩⟩
    · rcases Nat.eq_zero_or_pos l with rfl | h1
      · rw [hv0, hs0, hH.source j hj, dist_self]; exact ⟨hPP hA, hη⟩
      rcases eq_or_lt_of_le hl with rfl | h2
      · rw [hv1, hs1, hH.target j hj, dist_self]; exact ⟨hPP hB, hη⟩
      obtain ⟨z, rfl, rfl, e⟩ := hvm m l hm h1 (by omega)
      rw [e]
      exact ⟨(hw z).2.1, (hw z).1.1⟩
    · obtain ⟨z, rfl, rfl, e⟩ := hvm m l hm h1 h2
      rw [e]
      exact (hw z).1.2
    · obtain ⟨z, rfl, rfl, e1⟩ := hvm m l hm h1 h2
      obtain ⟨z', rfl, rfl, e2⟩ := hvm m' l' hm' h1' h2'
      rw [e1, e2] at e
      rw [hinj e]
      exact ⟨rfl, rfl⟩
  choose v P hv using hpool
  -- polygons and their nearness
  let L : ℕ → Fin n → List (ℂ × ℝ) := fun m j => sampleList (v j m) 1 M
  have hLinner : ∀ m j, j ≠ k → m ≤ M + 1 → ∀ u ∈ L m j, u ∈ innerCylinder := fun m j hj hm u hu => by
    obtain ⟨l, h1, h2, rfl⟩ := mem_sampleList.1 hu
    exact (hv j hj).2.2.2.2.2.1 m l hm h1 (by omega)
  have hdist : ∀ j, j ≠ k → ∀ m m' l l', m ≤ M + 1 → m' ≤ M + 1 → l ≤ M + 1 → l' ≤ M + 1 →
      m ≤ m' + 1 → m' ≤ m + 1 → l ≤ l' + 1 → l' ≤ l + 1 →
      dist (v j m l) (H j (sampleTime M m', sampleTime M l')) < 2 * η := by
    intro j hj m m' l l' hm hm' hl hl' a b a' b'
    have e1 := ((hv j hj).2.2.2.2.1 m l hm hl).2
    have e2 := hωd j (sampleTime M m, sampleTime M l) (sampleTime M m', sampleTime M l') (by
      rw [Prod.dist_eq]
      exact max_lt (hfine' m m' hm hm' a b) (hfine' l l' hl hl' a' b'))
    linarith [dist_triangle (v j m l) (H j (sampleTime M m, sampleTime M l))
      (H j (sampleTime M m', sampleTime M l'))]
  have hnear : ∀ j, j ≠ k → ∀ m (u : ℕ → ℕ), m ≤ M + 1 →
      (∀ l, u l ≤ M + 1 ∧ u l ≤ m + 1 ∧ m ≤ u l + 1) →
      Edges (fun x y => ∃ s, dist x (H j (sampleTime M m, s)) < 3 * η ∧
          dist y (H j (sampleTime M m, s)) < 3 * η)
        ((p j, 0) : ℂ × ℝ) (sampleList (fun l => v j (u l) l) 1 M) (p j, 1) := by
    intro j hj m u hm hu
    have := edges_sampleList (Q := fun x y => ∃ s, dist x (H j (sampleTime M m, s)) < 3 * η ∧
      dist y (H j (sampleTime M m, s)) < 3 * η) (v := fun l => v j (u l) l) (k := 0) (m := M)
      fun l _ hl => ⟨sampleTime M l, by
        have := hdist j hj (u l) m l l (hu l).1 hm (by omega) (by omega) (hu l).2.1 (hu l).2.2
          (by omega) (by omega)
        linarith, by
        have := hdist j hj (u (l + 1)) m (l + 1) l (hu _).1 hm (by omega) (by omega) (hu _).2.1
          (hu _).2.2 (by omega) (by omega)
        linarith⟩
    simp only [zero_add] at this
    rwa [(hv j hj).2.2.1, (hv j hj).2.2.2.1] at this
  -- the first polygons
  have hbase : ∀ S : Finset (Fin n), ∃ c' : Config p, c.Homotopic c' ∧
      (∀ j, j ∈ S → j ≠ k → c'.path j = poly _ (L 0 j) _) ∧
      ∀ j, (j ∉ S ∨ j = k) → c'.path j = c.path j := by
    intro S
    induction S using Finset.induction with
    | empty => exact ⟨c, Config.Homotopic.refl c, by simp, fun _ _ => rfl⟩
    | @insert i S hiS ih =>
      obtain ⟨c', hc, hS, hS'⟩ := ih
      rcases eq_or_ne i k with rfl | hik
      · refine ⟨c', hc, fun j hj hjk => hS j ((Finset.mem_insert.1 hj).resolve_left hjk) hjk,
          fun j hj => hS' j ?_⟩
        rcases hj with h | h
        · exact Or.inl fun h' => h (Finset.mem_insert_of_mem h')
        · exact Or.inr h
      have hci : c'.path i = c.path i := hS' i (Or.inl hiS)
      have hhom : (c.path i).HomotopicIn (cylinder \ c'.others i) (poly _ (L 0 i) _) := by
        refine homotopicIn_poly (S := cylinder \ c'.others i) convex_cylinder (c.path i) (η := η) (fun t x hx => ⟨hx.2, fun hxo => ?_⟩)
          (c.mem i) (fun s t h => ?_) _ fun l h1 h2 =>
            ⟨innerCylinder_subset ((hv i hik).2.2.2.2.2.1 0 l (by omega) h1 h2), ?_⟩
        · obtain ⟨j, hji, s, rfl⟩ := Config.mem_others.1 hxo
          have hx' : dist (c'.path j s) (c.path i t) < 3 * η := Metric.mem_ball.1 hx.1
          rw [← hH.start i hik t] at hx'
          rcases eq_or_ne j k with rfl | hjk
          · rw [hS' j (Or.inr rfl), hH.start i hik t] at hx'
            have := hstart i hik t s
            rw [dist_comm] at hx'
            linarith
          by_cases hj : j ∈ S
          · rw [hS j hj hjk] at hx'
            obtain ⟨s', hs'⟩ := poly_near (hnear j hjk 0 (fun _ => 0) (Nat.zero_le _) (by simp)) s
            rw [hs0] at hs'
            have hs2 : dist (poly ((p j, 0) : ℂ × ℝ) (L 0 j) (p j, 1) s) (H j (0, s')) < 3 * η := hs'
            have := hsep i j hik hjk hji.symm 0 t s'
            have := dist_triangle (H i (0, t)) (poly ((p j, 0) : ℂ × ℝ) (L 0 j) (p j, 1) s) (H j (0, s'))
            rw [dist_comm] at hx'
            linarith
          · rw [hS' j (Or.inl hj), ← hH.start j hjk s] at hx'
            have := hsep j i hjk hik hji 0 s t
            linarith
        · rw [← hH.start i hik s, ← hH.start i hik t]
          refine hωd i _ _ (lt_of_le_of_lt ?_ hfine)
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
          exact h
        · rw [← hH.start i hik]
          have := ((hv i hik).2.2.2.2.1 0 l (Nat.zero_le _) (by omega)).2
          rwa [hs0] at this
      let c'' := c'.update i (poly _ (L 0 i) _) hhom.mem_right
        (poly_height_mem_of_inner (hLinner 0 i hik (Nat.zero_le _)))
      refine ⟨c'', hc.trans (Config.homotopic_update (i := i) ?_
        fun j hj => Function.update_of_ne hj _ _), fun j hj hjk => ?_, fun j hj => ?_⟩
      · rw [hci, show c''.path i = _ from Function.update_self _ _ _]
        exact hhom
      · rcases eq_or_ne j i with rfl | h
        · exact Function.update_self _ _ _
        · exact (Function.update_of_ne h _ _).trans (hS j ((Finset.mem_insert.1 hj).resolve_left h) hjk)
      · have h : j ≠ i := by
          rintro rfl
          rcases hj with h | h
          · exact h (Finset.mem_insert_self _ _)
          · exact hik h
        exact (Function.update_of_ne h _ _).trans (hS' j (hj.imp_left fun h' h'' =>
          h' (Finset.mem_insert_of_mem h'')))
  -- one time step
  have hstep : ∀ m, m ≤ M → ∀ c' : Config p, (∀ j, j ≠ k → c'.path j = poly _ (L m j) _) →
      ∀ S : Finset (Fin n), ∃ c'' : Config p, c'.Homotopic c'' ∧
        ∀ j, j ≠ k → c''.path j = poly _ (if j ∈ S then L (m + 1) j else L m j) _ := by
    intro m hm c' hc' S
    induction S using Finset.induction with
    | empty => exact ⟨c', Config.Homotopic.refl c', by simpa using hc'⟩
    | @insert i S hiS ih =>
      obtain ⟨d, hd, hdS⟩ := ih
      rcases eq_or_ne i k with rfl | hik
      · refine ⟨d, hd, fun j hj => ?_⟩
        rw [hdS j hj]
        simp [hj]
      obtain ⟨hPg, h4, hv0, hv1, hvP, hvI, hvinj⟩ := hv i hik
      -- mixed polygons
      let u : ℕ → ℕ → ℕ := fun r l => if l ≤ r then m + 1 else m
      have hmix : ∀ r, r ≤ M → ∃ d' : Config p, d.Homotopic d' ∧
          d'.path i = poly _ (sampleList (fun l => v i (u r l) l) 1 M) _ ∧
          ∀ j, j ≠ i → j ≠ k → d'.path j = d.path j := by
        intro r
        induction r with
        | zero =>
          refine fun _ => ⟨d, Config.Homotopic.refl d, ?_, fun _ _ _ => rfl⟩
          rw [hdS i hik, if_neg hiS]
          congr 1
          refine sampleList_congr fun l h1 _ => ?_
          simp only [u, if_neg (show ¬ l ≤ 0 by omega)]
        | succ r ihr =>
          intro hr
          obtain ⟨e, he, hei, hej⟩ := ihr (by omega)
          set A := sampleList (v i (m + 1)) 1 r with hA
          set B := sampleList (v i m) (r + 2) (M - r - 1) with hB
          set new := v i (m + 1) (r + 1)
          set old := v i m (r + 1)
          have hsplit : ∀ r' : ℕ, (r' = r ∨ r' = r + 1) →
              sampleList (fun l => v i (u r' l) l) 1 M =
                A ++ (if r' = r then old else new) :: B := by
            intro r' hr'
            rw [show M = r + ((M - r - 1) + 1) by omega, sampleList_add, sampleList]
            refine congrArg₂ (· ++ ·) (sampleList_congr fun l h1 h2 => ?_)
              (congrArg₂ List.cons ?_ ?_)
            · simp only [u, if_pos (show l ≤ r' by omega)]
            · rcases hr' with rfl | rfl
              · simp only [u, if_neg (show ¬ 1 + r' ≤ r' by omega), ↓reduceIte, old]
                rw [add_comm 1 r']
              · simp only [u, if_pos (show 1 + r ≤ r + 1 by omega), if_neg (show r + 1 ≠ r by omega),
                  new]
                rw [add_comm 1 r]
            · rw [hB, show 1 + r + 1 = r + 2 by omega]
              refine sampleList_congr fun l h1 h2 => ?_
              simp only [u, if_neg (show ¬ l ≤ r' by omega)]
          rw [hsplit r (Or.inl rfl), if_pos rfl] at hei
          rw [hsplit (r + 1) (Or.inr rfl), if_neg (by omega)]
          -- membership in the lists
          have memA : ∀ x ∈ A, ∃ l, 1 ≤ l ∧ l ≤ r ∧ v i (m + 1) l = x := fun x hx => by
            obtain ⟨l, h1, h2, e'⟩ := mem_sampleList.1 hx
            exact ⟨l, h1, by omega, e'⟩
          have memB : ∀ x ∈ B, ∃ l, r + 2 ≤ l ∧ l ≤ M ∧ v i m l = x := fun x hx => by
            obtain ⟨l, h1, h2, e'⟩ := mem_sampleList.1 hx
            exact ⟨l, h1, by omega, e'⟩
          have hall : ∀ x ∈ A ++ new :: old :: B,
              ∃ m' l, (m' = m + 1 ∧ l ≤ r + 1 ∨ m' = m ∧ r + 1 ≤ l) ∧ 1 ≤ l ∧ l ≤ M ∧
                v i m' l = x := by
            intro x hx
            simp only [List.mem_append, List.mem_cons] at hx
            rcases hx with hx | rfl | rfl | hx
            · obtain ⟨l, h1, h2, e'⟩ := memA x hx
              exact ⟨_, l, Or.inl ⟨rfl, by omega⟩, h1, by omega, e'⟩
            · exact ⟨_, r + 1, Or.inl ⟨rfl, le_rfl⟩, by omega, hr, rfl⟩
            · exact ⟨_, r + 1, Or.inr ⟨rfl, le_rfl⟩, by omega, hr, rfl⟩
            · obtain ⟨l, h1, h2, e'⟩ := memB x hx
              exact ⟨_, l, Or.inr ⟨rfl, by omega⟩, by omega, h2, e'⟩
          have hinnerAll : ∀ x ∈ A ++ new :: old :: B, x ∈ innerCylinder := fun x hx => by
            obtain ⟨m', l, hm', h1, h2, rfl⟩ := hall x hx
            exact hvI m' l (by omega) h1 h2
          have hne1 : ∀ x, x ∈ innerCylinder → x ≠ ((p i, 0) : ℂ × ℝ) ∧ x ≠ ((p i, 1) : ℂ × ℝ) :=
            fun x hx => ⟨fun e' => by rw [e'] at hx; exact lt_irrefl _ hx.2.1,
              fun e' => by rw [e'] at hx; exact lt_irrefl _ hx.2.2⟩
          have hnodupAll : (((p i, 0) : ℂ × ℝ) :: (A ++ new :: old :: B ++ [((p i, 1) : ℂ × ℝ)])).Nodup := by
            rw [List.nodup_cons, List.mem_append, List.nodup_append]
            refine ⟨?_, ?_, List.nodup_singleton _, ?_⟩
            · simp only [List.mem_singleton, Prod.mk.injEq, zero_ne_one, and_false, or_false]
              exact fun hx => (hne1 _ (hinnerAll _ hx)).1 rfl
            · rw [List.nodup_append, List.nodup_cons, List.nodup_cons]
              refine ⟨nodup_sampleList fun a b a1 a2 b1 b2 e' =>
                (hvinj _ a _ b (by omega) a1 (by omega) (by omega) b1 (by omega) e').2,
                ⟨fun hx => ?_, fun hx => ?_, nodup_sampleList fun a b a1 a2 b1 b2 e' =>
                  (hvinj _ a _ b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                    e').2⟩, fun x hx y hy hxy => ?_⟩
              · rcases List.mem_cons.1 hx with e' | hx
                · have := (hvinj _ _ _ _ (by omega) (by omega) hr (by omega) (by omega) hr e').1
                  omega
                · obtain ⟨l, h1, h2, e'⟩ := memB _ hx
                  have := (hvinj m l (m + 1) (r + 1) (by omega) (by omega) h2 (by omega) (by omega) hr
                    e').1
                  omega
              · obtain ⟨l, h1, h2, e'⟩ := memB _ hx
                have := (hvinj m l m (r + 1) (by omega) (by omega) h2 (by omega) (by omega) hr e').2
                omega
              · obtain ⟨l, h1, h2, rfl⟩ := memA x hx
                subst hxy
                simp only [List.mem_cons] at hy
                rcases hy with e' | e' | hy
                · have := (hvinj _ _ _ _ (by omega) h1 (by omega) (by omega) (by omega) hr e').2
                  omega
                · have := (hvinj _ _ _ _ (by omega) h1 (by omega) (by omega) (by omega) hr e').1
                  omega
                · obtain ⟨l', k1, k2, e'⟩ := memB _ hy
                  have := (hvinj _ _ _ _ (by omega) (by omega) k2 (by omega) h1 (by omega) e').1
                  omega
            · intro x hx y hy hxy
              rw [List.mem_singleton] at hy
              exact (hne1 _ (hinnerAll _ hx)).2 (hxy.trans hy)
          have hpoolAll : ∀ x ∈ ((p i, 0) : ℂ × ℝ) :: (A ++ new :: old :: B ++ [((p i, 1) : ℂ × ℝ)]),
              x ∈ P i := by
            intro x hx
            simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | hx | rfl
            · exact hv0 m ▸ (hvP m 0 (by omega) (by omega)).1
            · obtain ⟨m', l, hm', h1, h2, rfl⟩ := hall x (by simpa using hx)
              exact (hvP m' l (by omega) (by omega)).1
            · exact hv1 m ▸ (hvP m (M + 1) (by omega) le_rfl).1
          -- geometry of the triangles
          have hcyl : ((p i, 0) : ℂ × ℝ) ∈ cylinder ∧ ((p i, 1) : ℂ × ℝ) ∈ cylinder :=
            ⟨(d.path i).source ▸ d.mem i 0, (d.path i).target ▸ d.mem i 1⟩
          have hball : ∀ m' l, (m' = m ∨ m' = m + 1) → l ≤ M + 1 → l ≤ r + 2 → r ≤ l →
              v i m' l ∈ Metric.ball (H i (sampleTime M m, sampleTime M (r + 1))) (4 * η) :=
            fun m' l hm' hl a1 a2 => Metric.mem_ball.2 (by
              have := hdist i hik m' m l (r + 1) (by omega) (by omega) hl (by omega) (by omega)
                (by omega) (by omega) (by omega)
              linarith)
          have hfar : ∀ x y z, x ∈ Metric.ball (H i (sampleTime M m, sampleTime M (r + 1))) (4 * η) →
              y ∈ Metric.ball (H i (sampleTime M m, sampleTime M (r + 1))) (4 * η) →
              z ∈ Metric.ball (H i (sampleTime M m, sampleTime M (r + 1))) (4 * η) →
              ∀ d₀ : Config p, (∀ j, j ≠ i → j ≠ k → d₀.path j = e.path j) →
              (∀ j, j ≠ i → j ≠ k → Disjoint (range (d₀.path j)) (convexHull ℝ {x, y, z})) ∧
                ∃ ρ > 0, ∀ w ∈ convexHull ℝ ({x, y, z} : Set (ℂ × ℝ)),
                  ρ ≤ dist w (p k, 0) ∧ ρ ≤ dist w (p k, 1) := by
            intro x y z hx hy hz d₀ hd₀
            have hsub : convexHull ℝ {x, y, z} ⊆
                Metric.ball (H i (sampleTime M m, sampleTime M (r + 1))) (4 * η) :=
              convexHull_min (by simp [insert_subset_iff, hx, hy, hz]) (convex_ball _ _)
            refine ⟨fun j hji hjk => Set.disjoint_left.2 ?_, δ - 4 * η, by linarith,
              fun w hw => ?_⟩
            · rintro _ ⟨t, rfl⟩ hw
              have hw' : dist (d₀.path j t) (H i (sampleTime M m, sampleTime M (r + 1))) < 4 * η :=
                Metric.mem_ball.1 (hsub hw)
              rw [hd₀ j hji hjk, hej j hji hjk, hdS j hjk] at hw'
              obtain ⟨m', hm', hm''⟩ : ∃ m', (m' = m ∨ m' = m + 1) ∧
                  (if j ∈ S then L (m + 1) j else L m j) = L m' j := by
                split_ifs <;> exact ⟨_, by simp, rfl⟩
              rw [hm''] at hw'
              obtain ⟨s, hs⟩ := poly_near (hnear j hjk m (fun _ => m') (by omega)
                (fun _ => by omega)) t
              have := hsep i j hik hjk hji.symm (sampleTime M m) (sampleTime M (r + 1)) s
              have h3 : dist (H i (sampleTime M m, sampleTime M (r + 1))) (H j (sampleTime M m, s)) ≤
                  dist (poly ((p j, 0) : ℂ × ℝ) (L m' j) (p j, 1) t)
                    (H i (sampleTime M m, sampleTime M (r + 1))) +
                  dist (poly ((p j, 0) : ℂ × ℝ) (L m' j) (p j, 1) t) (H j (sampleTime M m, s)) := by
                rw [dist_comm (poly _ _ _ t) (H i _)]
                exact dist_triangle _ _ _
              linarith
            · have h' := Metric.mem_ball.1 (hsub hw)
              obtain ⟨e0, e1⟩ := hend i hik (sampleTime M m, sampleTime M (r + 1))
              have t0 := dist_triangle (H i (sampleTime M m, sampleTime M (r + 1))) w (p k, (0 : ℝ))
              have t1 := dist_triangle (H i (sampleTime M m, sampleTime M (r + 1))) w (p k, (1 : ℝ))
              rw [dist_comm (H i _) w] at t0 t1
              constructor <;> linarith
          -- insert the new vertex
          have hx : v i (m + 1) r = (((p i, 0) : ℂ × ℝ) :: A).getLast (List.cons_ne_nil _ _) := by
            have h := getLast_sampleList (v i (m + 1)) 0 r
            simp only [hv0, zero_add] at h
            exact h.symm
          have hy : v i m (r + 2) = (B ++ [((p i, 1) : ℂ × ℝ)]).head (by simp) := by
            have h := head_sampleList (v i m) (r + 2) (M - r - 1)
            simp only [show r + 2 + (M - r - 1) = M + 1 by omega, hv1] at h
            exact h.symm
          have hyc : v i m (r + 2) ∈ cylinder := by
            rcases eq_or_lt_of_le (show r + 2 ≤ M + 1 by omega) with e' | e'
            · rw [e', hv1]; exact hcyl.2
            · exact innerCylinder_subset (hvI m (r + 2) (by omega) (by omega) (by omega))
          obtain ⟨hf1, hρ1⟩ := hfar _ new old (hball (m + 1) r (Or.inr rfl) (by omega) (by omega) le_rfl)
            (hball (m + 1) (r + 1) (Or.inr rfl) (by omega) (by omega) (by omega))
            (hball m (r + 1) (Or.inl rfl) (by omega) (by omega) (by omega)) e fun _ _ _ => rfl
          obtain ⟨e₁, he₁, he₁i, he₁j⟩ := exists_move_insert e (l₁ := A) (v := new) (l₂ := old :: B)
            (x := v i (m + 1) r) (y := old) (k := k) (P := P i)
            ⟨hik, hPg, h4, hx, rfl, hpoolAll, hnodupAll, hinnerAll, hf1, hρ1, hcyl⟩ hei
          obtain ⟨hf2, hρ2⟩ := hfar new old _
            (hball (m + 1) (r + 1) (Or.inr rfl) (by omega) (by omega) (by omega))
            (hball m (r + 1) (Or.inl rfl) (by omega) (by omega) (by omega))
            (hball m (r + 2) (Or.inl rfl) (by omega) le_rfl (by omega)) e₁ he₁j
          have happ : A ++ new :: old :: B = (A ++ [new]) ++ old :: B := by simp
          obtain ⟨e₂, he₂, he₂i, he₂j⟩ := exists_move_delete e₁ (l₁ := A ++ [new]) (v := old) (l₂ := B)
            (x := new) (y := v i m (r + 2)) (k := k) (P := P i)
            ⟨hik, hPg, h4, by rw [List.getLast_cons (by simp)]; simp, hy, happ ▸ hpoolAll,
              happ ▸ hnodupAll, happ ▸ hinnerAll, hf2, hρ2, hcyl⟩
            (openSegment_symm ℝ new (v i m (r + 2)) ▸ openSegment_subset_inner hyc
              (hinnerAll new (by simp))) (by rw [he₁i, happ])
          refine ⟨e₂, he.trans (he₁.trans he₂), ?_, fun j hji hjk =>
            ((he₂j j hji hjk).trans (he₁j j hji hjk)).trans (hej j hji hjk)⟩
          rw [he₂i, List.append_assoc, List.singleton_append]
      obtain ⟨d', hd', hd'i, hd'j⟩ := hmix M le_rfl
      refine ⟨d', hd.trans hd', fun j hj => ?_⟩
      rcases eq_or_ne j i with rfl | hji
      · rw [hd'i, if_pos (Finset.mem_insert_self _ _)]
        congr 1
        refine sampleList_congr fun l h1 h2 => ?_
        simp only [u, if_pos (show l ≤ M by omega)]
      · rw [hd'j j hji hj, hdS j hj]
        simp [hji]
  -- all time steps
  have hall : ∀ m, m ≤ M + 1 → ∃ c' : Config p, c.Homotopic c' ∧
      ∀ j, j ≠ k → c'.path j = poly _ (L m j) _ := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨c', h1, h2, -⟩ := hbase Finset.univ
      exact ⟨c', h1, fun j hj => h2 j (Finset.mem_univ j) hj⟩
    | succ m ih =>
      intro hm
      obtain ⟨c', h1, h2⟩ := ih (by omega)
      obtain ⟨c'', h3, h4⟩ := hstep m (by omega) c' h2 Finset.univ
      exact ⟨c'', h1.trans h3, fun j hj => by simpa using h4 j hj⟩
  obtain ⟨c', hc', hc'L⟩ := hall (M + 1) le_rfl
  -- straighten the last polygons
  have hsT : sampleTime M (M + 1) = 1 := hs1
  have hline : ∀ j, j ≠ k → ∀ s, H j (1, s) ∈ segment ℝ ((p j, 0) : ℂ × ℝ) (p j, 1) := fun j hj s => by
    rw [hend1 j hj s]
    exact ⟨1 - (s : ℝ), s, sub_nonneg.2 s.2.2, s.2.1, by ring, by
      ext1
      · simp only [Prod.fst_add, Prod.smul_fst, ← add_smul, sub_add_cancel, one_smul]
      · simp⟩
  have hline' : ∀ j, j ≠ k → ∀ x ∈ segment ℝ ((p j, 0) : ℂ × ℝ) (p j, 1), ∃ s, H j (1, s) = x := by
    rintro j hj _ ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨⟨b, hb, by linarith⟩, ?_⟩
    rw [hend1 j hj]
    ext1
    · simp only [Prod.fst_add, Prod.smul_fst, ← add_smul, hab, one_smul]
    · simp
  have htubeL : ∀ j, j ≠ k → ∀ l, l ≤ M + 1 →
      v j (M + 1) l ∈ Metric.thickening (2 * η) (segment ℝ ((p j, 0) : ℂ × ℝ) (p j, 1)) := by
    intro j hj l hl
    have h := hdist j hj (M + 1) (M + 1) l l le_rfl le_rfl hl hl (by omega) (by omega) (by omega)
      (by omega)
    rw [hsT] at h
    exact Metric.mem_thickening_iff.2 ⟨_, hline j hj _, h⟩
  have hstraight : ∀ S : Finset (Fin n), ∃ c'' : Config p, c'.Homotopic c'' ∧
      ∀ j, j ≠ k → c''.path j = poly _ (if j ∈ S then [] else L (M + 1) j) _ := by
    intro S
    induction S using Finset.induction with
    | empty => exact ⟨c', Config.Homotopic.refl c', by simpa using hc'L⟩
    | @insert i S hiS ih =>
      obtain ⟨d, hd, hdS⟩ := ih
      rcases eq_or_ne i k with rfl | hik
      · refine ⟨d, hd, fun j hj => ?_⟩
        rw [hdS j hj]
        simp [hj]
      obtain ⟨hPg, h4, hv0, hv1, hvP, hvI, hvinj⟩ := hv i hik
      have hcyl : ((p i, 0) : ℂ × ℝ) ∈ cylinder ∧ ((p i, 1) : ℂ × ℝ) ∈ cylinder :=
        ⟨(d.path i).source ▸ d.mem i 0, (d.path i).target ▸ d.mem i 1⟩
      have hdrop : ∀ r, r ≤ M → ∃ d' : Config p, d.Homotopic d' ∧
          d'.path i = poly _ (sampleList (v i (M + 1)) (r + 1) (M - r)) _ ∧
          ∀ j, j ≠ i → j ≠ k → d'.path j = d.path j := by
        intro r
        induction r with
        | zero =>
          refine fun _ => ⟨d, Config.Homotopic.refl d, ?_, fun _ _ _ => rfl⟩
          rw [hdS i hik, if_neg hiS]
          rfl
        | succ r ihr =>
          intro hr
          obtain ⟨e, he, hei, hej⟩ := ihr (by omega)
          rw [show M - r = (M - r - 1) + 1 by omega, sampleList] at hei
          rw [show M - (r + 1) = M - r - 1 by omega]
          set B := sampleList (v i (M + 1)) (r + 1 + 1) (M - r - 1) with hB
          have hmem : ∀ x ∈ v i (M + 1) (r + 1) :: B, ∃ l, r + 1 ≤ l ∧ l ≤ M ∧ v i (M + 1) l = x := by
            intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact ⟨r + 1, le_rfl, hr, rfl⟩
            · obtain ⟨l, h1, h2, e'⟩ := mem_sampleList.1 hx
              exact ⟨l, by omega, by omega, e'⟩
          have hinnerB : ∀ x ∈ v i (M + 1) (r + 1) :: B, x ∈ innerCylinder := fun x hx => by
            obtain ⟨l, h1, h2, rfl⟩ := hmem x hx
            exact hvI _ l le_rfl (by omega) h2
          have hy : v i (M + 1) (r + 2) = (B ++ [((p i, 1) : ℂ × ℝ)]).head (by simp) := by
            have h := head_sampleList (v i (M + 1)) (r + 1 + 1) (M - r - 1)
            simp only [show r + 1 + 1 + (M - r - 1) = M + 1 by omega, hv1] at h
            exact h.symm
          have hnd : (((p i, 0) : ℂ × ℝ) :: ([] ++ v i (M + 1) (r + 1) :: B ++
              [((p i, 1) : ℂ × ℝ)])).Nodup := by
            rw [List.nil_append, List.nodup_cons, List.mem_append, List.nodup_append]
            refine ⟨?_, List.nodup_cons.2 ⟨fun hx => ?_, nodup_sampleList fun a b a1 a2 b1 b2 e' =>
              (hvinj _ a _ b le_rfl (by omega) (by omega) le_rfl (by omega) (by omega) e').2⟩,
              List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
            · simp only [List.mem_singleton, Prod.mk.injEq, zero_ne_one, and_false, or_false]
              exact fun hx => lt_irrefl _ (hinnerB _ hx).2.1
            · obtain ⟨l, h1, h2, e'⟩ := mem_sampleList.1 hx
              have := (hvinj _ l _ (r + 1) le_rfl (by omega) (by omega) le_rfl (by omega) hr e').2
              omega
            · rw [List.mem_singleton] at hy
              have := (hinnerB x hx).2.2
              rw [hxy, hy] at this
              exact lt_irrefl _ this
          have hsub : convexHull ℝ {((p i, 0) : ℂ × ℝ), v i (M + 1) (r + 1), v i (M + 1) (r + 2)} ⊆
              Metric.thickening (2 * η) (segment ℝ ((p i, 0) : ℂ × ℝ) (p i, 1)) :=
            convexHull_min (by
              simp only [insert_subset_iff, singleton_subset_iff]
              exact ⟨Metric.self_subset_thickening (by linarith) _ (left_mem_segment ℝ _ _),
                htubeL i hik (r + 1) (by omega), htubeL i hik (r + 2) (by omega)⟩)
              ((convex_segment _ _).thickening _)
          refine (exists_move_delete e (l₁ := []) (v := v i (M + 1) (r + 1))
            (l₂ := B) (x := ((p i, 0) : ℂ × ℝ)) (y := v i (M + 1) (r + 2)) (k := k) (P := P i)
            ⟨hik, hPg, h4, rfl, hy, fun x hx => ?_, hnd, by simpa using hinnerB, fun j hji hjk => ?_,
              ⟨δ - 2 * η, by linarith, fun w hw => ?_⟩, hcyl⟩ ?_ hei).elim fun e' ⟨he', he'i, he'j⟩ =>
            ⟨e', he.trans he', by rw [he'i, hB]; rfl,
              fun j hji hjk => (he'j j hji hjk).trans (hej j hji hjk)⟩
          · simp only [List.nil_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | hx | rfl
            · exact hv0 0 ▸ (hvP 0 0 (Nat.zero_le _) (Nat.zero_le _)).1
            · obtain ⟨l, h1, h2, rfl⟩ := hmem x (by simpa using hx)
              exact (hvP _ l le_rfl (by omega)).1
            · exact hv1 0 ▸ (hvP 0 (M + 1) (Nat.zero_le _) le_rfl).1
          · refine Set.disjoint_left.2 ?_
            rintro _ ⟨t, rfl⟩ hw
            obtain ⟨z, hz, hzd⟩ := Metric.mem_thickening_iff.1 (hsub hw)
            obtain ⟨si, rfl⟩ := hline' i hik z hz
            rw [hej j hji hjk, hdS j hjk] at hzd
            obtain ⟨sj, hsj⟩ : ∃ sj, dist (poly ((p j, 0) : ℂ × ℝ)
                (if j ∈ S then [] else L (M + 1) j) (p j, 1) t) (H j (1, sj)) < 3 * η := by
              split_ifs
              · obtain ⟨sj, hsj⟩ := hline' j hjk _ (poly_mem (a := ((p j, 0) : ℂ × ℝ)) (l := [])
                  (b := (p j, 1)) subset_rfl t)
                exact ⟨sj, by rw [hsj, dist_self]; linarith⟩
              · have := poly_near (hnear j hjk (M + 1) (fun _ => M + 1) le_rfl (fun _ => by omega)) t
                rwa [hsT] at this
            have := hsep i j hik hjk hji.symm 1 si sj
            rw [dist_comm] at hzd
            linarith [dist_triangle (H i (1, si)) (poly ((p j, 0) : ℂ × ℝ)
              (if j ∈ S then [] else L (M + 1) j) (p j, 1) t) (H j (1, sj))]
          · obtain ⟨z, hz, hzd⟩ := Metric.mem_thickening_iff.1 (hsub hw)
            obtain ⟨si, rfl⟩ := hline' i hik z hz
            obtain ⟨e0, e1⟩ := hend i hik (1, si)
            rw [dist_comm] at hzd
            constructor
            · linarith [dist_triangle (H i (1, si)) w (p k, (0 : ℝ))]
            · linarith [dist_triangle (H i (1, si)) w (p k, (1 : ℝ))]
          · rcases eq_or_lt_of_le (show r + 2 ≤ M + 1 by omega) with e' | e'
            · rw [e', hv1]
              rintro _ ⟨a, b, ha, hb, hab, rfl⟩
              refine ⟨?_, ?_, ?_⟩
              · simp only [Prod.fst_add, Prod.smul_fst, ← add_smul, hab, one_smul]
                exact hp i
              · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, mul_one, zero_add]
                exact hb
              · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, mul_one, zero_add]
                linarith
            · exact openSegment_subset_inner hcyl.1 (hvI _ _ le_rfl (by omega) (by omega))
      obtain ⟨d', hd', hd'i, hd'j⟩ := hdrop M le_rfl
      refine ⟨d', hd.trans hd', fun j hj => ?_⟩
      rcases eq_or_ne j i with rfl | hji
      · rw [hd'i, if_pos (Finset.mem_insert_self _ _), Nat.sub_self]
        rfl
      · rw [hd'j j hji hj, hdS j hj]
        simp [hji]
  obtain ⟨c'', hc'', hc''L⟩ := hstraight Finset.univ
  refine ⟨c'', hc'.trans hc'', fun j hj s => ?_⟩
  rw [hc''L j hj, if_pos (Finset.mem_univ j)]
  show Path.segment ((p j, 0) : ℂ × ℝ) (p j, 1) s = _
  ext1
  · simp only [Path.segment_apply, AffineMap.lineMap_apply_module, Prod.fst_add, Prod.smul_fst]
    module
  · simp [Path.segment_apply, AffineMap.lineMap_apply_module]

end OtherHomotopy

end LinkHomotopy
