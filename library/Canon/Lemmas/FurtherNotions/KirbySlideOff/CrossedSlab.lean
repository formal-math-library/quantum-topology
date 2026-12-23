/-
Framed tangles in which some strands run in front of others to their right.
-/
import Canon.Lemmas.FurtherNotions.KirbyAssembly.Exchanged
import Canon.Lemmas.FurtherNotions.KirbySlideOff.Shapes

/-!
# Strands that run in front of others

Some vertical strands come to the front, run to the right of some others, and go back.  The framed
tangle is drawn by the crossing of the two bundles.

## Main results

* `FurtherNotions.KirbySteps.IsLayered.exists_draws`: the framed tangle of a braid in layers.
* `FurtherNotions.KirbySlideOff.exists_draws_crossed`: the framed tangle with explicit strands.
-/

open CategoryTheory MonoidalCategory Set TangleB
open FurtherNotions.KirbyHandles FurtherNotions.KirbyHandles.Undotted
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KirbySteps

variable {W H : ℝ} {s L K B R : List (ℝ × Bool)} {P : ℝ × Bool → ℝ → ℝ × ℝ}

/-- The members of a list in another order. -/
theorem exists_map_get_eq {α : Type*} {l s : List α} (h : l.Perm s) :
    ∃ σ : List (Fin s.length), l = σ.map s.get ∧ ∀ i, i ∈ σ := by
  have h1 : Relation.Comp (· = List.map s.get ·) (·.Perm ·) l (List.finRange s.length) := by
    rw [List.eq_map_comp_perm]
    change l.Perm (List.map s.get (List.finRange s.length))
    rwa [List.map_get_finRange]
  obtain ⟨σ, h2, h3⟩ := h1
  exact ⟨σ, h2, fun i => h3.mem_iff.2 (List.mem_finRange i)⟩

/-- The ends of the strands of a braid in layers. -/
theorem IsLayered.words (h : IsLayered W H s P) {l l' : List (ℝ × Bool)} (hl : l.Perm s)
    (hl' : l'.Perm s) (hb : l.Pairwise fun a b => (P a 0).1 < (P b 0).1)
    (ht : l'.Pairwise fun a b => (P a H).1 < (P b H).1) :
    (h.isGraphBraid.tangle fun i => (s.get i).2).botWord = l.map Prod.snd ∧
      (h.isGraphBraid.tangle fun i => (s.get i).2).topWord = l'.map Prod.snd := by
  obtain ⟨σ, rfl, hσ⟩ := exists_map_get_eq hl
  obtain ⟨σ', rfl, hσ'⟩ := exists_map_get_eq hl'
  rw [List.pairwise_map] at hb ht
  rw [List.map_map, List.map_map]
  exact ⟨h.isGraphBraid.botWord_tangle _ hb hσ, h.isGraphBraid.topWord_tangle _ ht hσ'⟩

/-- **The framed tangle of a braid in layers**: the strands of `K` run in front of the block `B` to
its right. -/
theorem IsLayered.exists_draws (h : IsLayered W H (K ++ (L ++ (B ++ R))) P)
    (hbot : (L ++ (K ++ (B ++ R))).Pairwise fun a b => (P a 0).1 < (P b 0).1)
    (htop : (L ++ (B ++ (K ++ R))).Pairwise fun a b => (P a H).1 < (P b H).1) {ε : ℝ} (hε : 0 < ε)
    (hP0 : ∀ a ∈ K ++ (L ++ (B ++ R)), ∀ z < ε, P a z = P a 0)
    (hP1 : ∀ a ∈ K ++ (L ++ (B ++ R)), ∀ z, H - ε < z → P a z = P a H) :
    ∃ (a c : ℕ) (S : FramedTangleB a c), Draws (bundle L.length ◁
      (β_ (bundle K.length) (bundle B.length)).hom ▷ bundle R.length) S ∧ S.width = W ∧
        S.height = H ∧ S.toTangleB.HasVerticalEnds ∧ S.HasBlackboardEnds ∧
        S.framing = {u | u.2 = (0, -1, 0) ∧ u.1.2.2 ∈ Icc 0 H ∧
          ∃ a ∈ K ++ (L ++ (B ++ R)), (u.1.1, u.1.2.1) = P a u.1.2.2} := by
  let S := FramedTangleB.graphBraid h.isGraphBraid (isGraphFraming_zero H) fun i =>
    ((K ++ (L ++ (B ++ R))).get i).2
  have hS : S.IsBlackboard := FramedTangleB.graphBraid_isBlackboard _ _
  have hp := List.perm_append_comm_assoc L K (B ++ R)
  obtain ⟨hb, ht⟩ := h.words hp
    (((List.perm_append_comm_assoc B K R).append_left L).trans hp) hbot htop
  simp only [List.map_append] at hb ht
  have hc := h.isClassOf_braidSlabs FramedHom.stacking hbot htop hS rfl rfl
    (fun p => h.mem_carrier_tangle _) hb ht
  have hd := drawsClass_braidSlabs (L.map Prod.snd) (K.map Prod.snd) (B.map Prod.snd)
    (R.map Prod.snd)
  rw [List.length_map, List.length_map, List.length_map, List.length_map] at hd
  refine ⟨_, _, S, hd.draws hc, rfl, rfl, h.isGraphBraid.hasVerticalEnds_tangle _ hε
    (fun i => hP0 _ (List.get_mem _ i)) fun i => hP1 _ (List.get_mem _ i), hS.hasBlackboardEnds, ?_⟩
  ext ⟨⟨x, y, z⟩, u⟩
  rw [FramedTangleB.framing_graphBraid, mem_iUnion]
  constructor
  · rintro ⟨i, z, hz, e⟩
    rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e
    exact ⟨by simp, hz, _, List.get_mem _ i, rfl⟩
  · rintro ⟨rfl, hz, a, ha, e⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 ha
    refine ⟨i, z, hz, ?_⟩
    change (x, y) = P _ z at e
    rw [← e]
    simp

end FurtherNotions.KirbySteps

namespace FurtherNotions.KirbySlideOff

open KirbySteps

/-- A relation between the members of a list in three parts. -/
theorem pairwise_ofFn_append {α : Type*} {r : α → α → Prop} {n m k : ℕ} {f : Fin n → α}
    {g : Fin m → α} {e : Fin k → α} (hf : ∀ i j, i < j → r (f i) (f j))
    (hg : ∀ i j, i < j → r (g i) (g j)) (he : ∀ i j, i < j → r (e i) (e j))
    (hfg : ∀ i j, r (f i) (g j)) (hfe : ∀ i j, r (f i) (e j)) (hge : ∀ i j, r (g i) (e j)) :
    (List.ofFn f ++ (List.ofFn g ++ (List.ofFn e ++ []))).Pairwise r := by
  simp only [List.append_nil, List.pairwise_append, List.pairwise_ofFn, List.mem_append,
    List.mem_ofFn]
  refine ⟨hf, ⟨hg, he, ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hge i j
  · rintro _ ⟨i, rfl⟩ _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    exacts [hfg i j, hfe i j]

/-- At the beginning the strand stands over its first place. -/
theorem frontStrand_of_le {x x' t : ℝ} (ht : t ≤ 1) : frontStrand x x' t = (x, 0) := by
  rw [frontStrand, Curve.smoothStep_of_le (by linarith), Curve.smoothStep_of_le (by linarith),
    Curve.smoothStep_of_le (by linarith)]
  simp

/-- In the end the strand stands over its last place. -/
theorem frontStrand_of_ge {x x' t : ℝ} (ht : 4 ≤ t) : frontStrand x x' t = (x', 0) := by
  rw [frontStrand, Curve.smoothStep_of_ge (by linarith), Curve.smoothStep_of_ge (by linarith),
    Curve.smoothStep_of_ge (by linarith)]
  simp

/-- The strand that runs in front of the others is a smooth curve. -/
theorem contDiff_frontStrand (x x' : ℝ) : ContDiff ℝ ∞ (frontStrand x x') := by
  have h : ∀ c : ℝ, ContDiff ℝ ∞ fun t => Curve.smoothStep (t - c) := fun c =>
    Curve.smoothStep_contDiff.comp (contDiff_id.sub contDiff_const)
  exact (contDiff_const.add ((h 2).mul contDiff_const)).prodMk
    (contDiff_const.mul ((h 1).sub (h 3)))

/-- Places keep their order on the way to other places. -/
theorem lerp_lt {u v u' v' : ℝ} (t : ℝ) (h : u < u') (h' : v < v') :
    u + Curve.smoothStep t * (v - u) < u' + Curve.smoothStep t * (v' - u') := by
  obtain h0 | h0 := (Curve.smoothStep_nonneg t).eq_or_lt
  · rwa [← h0, zero_mul, zero_mul, add_zero, add_zero]
  · nlinarith [mul_pos h0 (sub_pos.2 h'), mul_nonneg (sub_nonneg.2 (Curve.smoothStep_le_one t))
      (sub_pos.2 h).le]

/-- Bundles that pass each other, with no strands on their right. -/
theorem drawsClass_whiskerLeft_braiding {p n q p' n' q' : ℕ} (hp : p' = p) (hn : n' = n)
    (hq : q' = q) {v u : FT} {f : v ⟶ u}
    (h : DrawsClass (bundle p' ◁ (β_ (bundle n') (bundle q')).hom ▷ bundle 0) f) :
    DrawsClass (bundle p ◁ (β_ (bundle n) (bundle q)).hom) f := by
  subst hp hn hq
  have hr : ∀ A : Undotted, A ⊗ 𝟙_ Undotted = A := fun A =>
    PROB.Presented.ext (Nat.add_zero A.rank)
  have h2 : HEq ((β_ (bundle n') (bundle q')).hom ▷ 𝟙_ Undotted)
      (β_ (bundle n') (bundle q')).hom := by
    rw [MonoidalCategory.whiskerRight_id, PROB.Presented.rightUnitor_eq,
      PROB.Presented.rightUnitor_eq, eqToIso.hom, eqToIso.inv]
    exact (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)
  exact (drawsClass_congr rfl rfl (whiskerLeft_congr (hr _) (hr _) h2)).1 h

/-- **Some strands run in front of others to their right.**  The strands over the places `y` are
vertical. -/
theorem exists_draws_crossed {p n q : ℕ} {w : ℝ} {y : Fin p → ℝ} {x x' : Fin n → ℝ}
    {z z' : Fin q → ℝ} (hy : StrictMono y) (hx : StrictMono x) (hx' : StrictMono x')
    (hz : StrictMono z) (hz' : StrictMono z') (hy0 : ∀ i, y i ∈ Ioo 0 w)
    (hx0 : ∀ i, x i ∈ Ioo 0 w) (hx0' : ∀ i, x' i ∈ Ioo 0 w) (hz0 : ∀ i, z i ∈ Ioo 0 w)
    (hz0' : ∀ i, z' i ∈ Ioo 0 w) (hyx : ∀ i j, y i < x j) (hyx' : ∀ i j, y i < x' j)
    (hyz : ∀ i j, y i < z j) (hyz' : ∀ i j, y i < z' j) (hxz : ∀ i j, x i < z j)
    (hxz' : ∀ i j, x i < z' j) (hzx : ∀ i j, z' i < x' j) (hw : 0 < w) :
    ∃ (a c : ℕ) (S : FramedTangleB a c),
      Draws (bundle p ◁ (β_ (bundle n) (bundle q)).hom) S ∧
      S.width = w ∧ S.height = 6 ∧ S.toTangleB.HasVerticalEnds ∧ S.HasBlackboardEnds ∧
      S.framing = {u | ∃ t ∈ Icc (0 : ℝ) 6, u.2 = (0, -1, 0) ∧ u.1.2.2 = t ∧
        ((∃ i, (u.1.1, u.1.2.1) = (y i, 0)) ∨ (∃ i, (u.1.1, u.1.2.1) = frontStrand (x i) (x' i) t) ∨
          ∃ i, (u.1.1, u.1.2.1) = (z i + TangleB.Curve.smoothStep t * (z' i - z i), 0))} := by
  classical
  let F : ∀ {m : ℕ}, (Fin m → ℝ) → List (ℝ × Bool) := fun f => List.ofFn fun i => (f i, true)
  let P : ℝ × Bool → ℝ → ℝ × ℝ := fun a t =>
    if a.1 ∈ range x then frontStrand a.1 (Function.extend x x' id a.1) t
    else (a.1 + Curve.smoothStep t * (Function.extend z z' id a.1 - a.1), 0)
  have hPx : ∀ i t, P (x i, true) t = frontStrand (x i) (x' i) t := fun i t => by
    simp only [P, mem_range_self, if_true, hx.injective.extend_apply]
  have hPz : ∀ i t, P (z i, true) t = (z i + Curve.smoothStep t * (z' i - z i), 0) := fun i t => by
    simp only [P, hz.injective.extend_apply]
    rw [if_neg]
    rintro ⟨j, hj⟩
    exact (hxz j i).ne hj
  have hPy : ∀ i t, P (y i, true) t = (y i, 0) := fun i t => by
    simp only [P]
    rw [if_neg, Function.extend_apply']
    · simp
    · rintro ⟨j, hj⟩
      exact (hyz i j).ne' hj
    · rintro ⟨j, hj⟩
      exact (hyx i j).ne' hj
  have h0 : ∀ i, P (x i, true) 0 = (x i, 0) ∧ P (x i, true) 6 = (x' i, 0) := fun i => by
    rw [hPx, hPx]
    exact ⟨frontStrand_of_le (by norm_num), frontStrand_of_ge (by norm_num)⟩
  have h1 : ∀ i, P (z i, true) 0 = (z i, 0) ∧ P (z i, true) 6 = (z' i, 0) := fun i => by
    rw [hPz, hPz, Curve.smoothStep_of_le (by norm_num), Curve.smoothStep_of_ge (by norm_num)]
    simp
  have hall : ∀ {r : ℝ × Bool → Prop}, (∀ i, r (x i, true)) → (∀ i, r (y i, true)) →
      (∀ i, r (z i, true)) → ∀ a ∈ F x ++ (F y ++ (F z ++ [])), r a := fun h1 h2 h3 a ha => by
    simp only [F, List.append_nil, List.mem_append, List.mem_ofFn] at ha
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ := ha
    exacts [h1 i, h2 i, h3 i]
  have hbot : (F y ++ (F x ++ (F z ++ []))).Pairwise fun a b => (P a 0).1 < (P b 0).1 :=
    pairwise_ofFn_append (fun i j hij => by simpa only [hPy] using hy hij)
      (fun i j hij => by simpa only [h0] using hx hij)
      (fun i j hij => by simpa only [h1] using hz hij)
      (fun i j => by simpa only [h0, hPy] using hyx i j)
      (fun i j => by simpa only [h1, hPy] using hyz i j)
      fun i j => by simpa only [h0, h1] using hxz i j
  have htop : (F y ++ (F z ++ (F x ++ []))).Pairwise fun a b => (P a 6).1 < (P b 6).1 :=
    pairwise_ofFn_append (fun i j hij => by simpa only [hPy] using hy hij)
      (fun i j hij => by simpa only [h1] using hz' hij)
      (fun i j hij => by simpa only [h0] using hx' hij)
      (fun i j => by simpa only [h1, hPy] using hyz' i j)
      (fun i j => by simpa only [h0, hPy] using hyx' i j)
      fun i j => by simpa only [h0, h1] using hzx i j
  have h : IsLayered w 6 (F x ++ (F y ++ (F z ++ []))) P := by
    refine ⟨hw, by norm_num, hall (fun i => ?_) (fun i => ?_) fun i => ?_, hall (fun i t _ => ?_)
      (fun i t _ => ?_) fun i t _ => ?_, hall (fun i => ?_) (fun i => ?_) fun i => ?_,
      hall (fun i => ?_) (fun i => ?_) fun i => ?_, fun t ht => pairwise_ofFn_append
      (fun i j hij e => ?_) (fun i j hij e => ?_) (fun i j hij e => ?_) (fun i j e => ?_)
      (fun i j e => ?_) fun i j e => ?_⟩
    · rw [funext (hPx i)]
      exact contDiff_frontStrand _ _
    · rw [funext (hPy i)]
      exact contDiff_const
    · rw [funext (hPz i)]
      exact (contDiff_const.add (Curve.smoothStep_contDiff.mul contDiff_const)).prodMk
        contDiff_const
    · rw [hPx]
      have h2 := lerp_lt (t - 2) (hx0 i).1 (hx0' i).1
      have h3 := lerp_lt (t - 2) (hx0 i).2 (hx0' i).2
      simp only [sub_self, mul_zero, add_zero] at h2 h3
      have h4 := Curve.smoothStep_nonneg (t - 1)
      have h5 := Curve.smoothStep_nonneg (t - 3)
      have h6 := Curve.smoothStep_le_one (t - 1)
      have h7 := Curve.smoothStep_le_one (t - 3)
      exact ⟨h2, h3, by simp only [frontStrand]; linarith, by simp only [frontStrand]; linarith⟩
    · rw [hPy]
      exact ⟨(hy0 i).1, (hy0 i).2, by norm_num, by norm_num⟩
    · rw [hPz]
      have h2 := lerp_lt t (hz0 i).1 (hz0' i).1
      have h3 := lerp_lt t (hz0 i).2 (hz0' i).2
      simp only [sub_self, mul_zero, add_zero] at h2 h3
      exact ⟨h2, h3, by norm_num, by norm_num⟩
    · rw [(h0 i).1]
    · rw [hPy]
    · rw [(h1 i).1]
    · rw [(h0 i).2]
    · rw [hPy]
    · rw [(h1 i).2]
    · rw [hPx, hPx] at e
      exact absurd e (lerp_lt _ (hx hij) (hx' hij)).ne
    · rw [hPy, hPy] at e
      exact absurd e (hy hij).ne
    · rw [hPz, hPz] at e
      exact absurd e (lerp_lt _ (hz hij) (hz' hij)).ne
    · rw [hPx, hPy] at e
      have h2 := lerp_lt (t - 2) (hyx j i) (hyx' j i)
      rw [sub_self, mul_zero, add_zero] at h2
      exact absurd e h2.ne'
    · rw [hPx, hPz] at e ⊢
      simp only [frontStrand] at e ⊢
      rcases le_or_gt t 2 with h2 | h2
      · have h3 := lerp_lt t (hxz i j) (hxz' i j)
        rw [sub_self, mul_zero, add_zero] at h3
        rw [Curve.smoothStep_of_le (t := t - 2) (by linarith), zero_mul, add_zero] at e
        exact absurd e h3.ne
      rcases le_or_gt 3 t with h3 | h3
      · rw [Curve.smoothStep_of_ge (t := t - 2) (by linarith), Curve.smoothStep_of_ge (t := t)
          (by linarith), one_mul, one_mul, add_sub_cancel, add_sub_cancel] at e
        exact absurd e (hzx j i).ne'
      · rw [Curve.smoothStep_of_ge (t := t - 1) (by linarith),
          Curve.smoothStep_of_le (t := t - 3) (by linarith)]
        norm_num
    · rw [hPy, hPz] at e
      have h2 := lerp_lt t (hyz i j) (hyz' i j)
      rw [sub_self, mul_zero, add_zero] at h2
      exact absurd e h2.ne
  obtain ⟨a, c, S, ⟨v, u, f, hf, hS⟩, hSw, hSh, hSv, hSb, hSf⟩ := h.exists_draws (ε := 1 / 3)
    hbot htop (by norm_num) (hall (fun i t ht => by
      rw [(h0 i).1, hPx, frontStrand_of_le (by linarith)]) (fun i t _ => by rw [hPy, hPy])
      fun i t ht => by
        rw [(h1 i).1, hPz, Curve.smoothStep_of_le (by linarith), zero_mul, add_zero])
    (hall (fun i t ht => by
      rw [(h0 i).2, hPx, frontStrand_of_ge (by linarith)]) (fun i t _ => by rw [hPy, hPy])
      fun i t ht => by
        rw [(h1 i).2, hPz, Curve.smoothStep_of_ge (by linarith), one_mul, add_sub_cancel])
  refine ⟨a, c, S, ⟨v, u, f, drawsClass_whiskerLeft_braiding List.length_ofFn List.length_ofFn
    List.length_ofFn hf, hS⟩, hSw, hSh, hSv, hSb, hSf.trans ?_⟩
  ext q
  constructor
  · rintro ⟨h2, h3, a, ha, e⟩
    refine ⟨_, h3, h2, rfl, ?_⟩
    revert a
    refine hall (fun i e => ?_) (fun i e => ?_) fun i e => ?_
    · exact Or.inr (Or.inl ⟨i, e.trans (hPx i _)⟩)
    · exact Or.inl ⟨i, e.trans (hPy i _)⟩
    · exact Or.inr (Or.inr ⟨i, e.trans (hPz i _)⟩)
  · rintro ⟨_, h3, h2, rfl, h4⟩
    refine ⟨h2, h3, ?_⟩
    simp only [F, List.append_nil, List.mem_append, List.mem_ofFn]
    obtain ⟨i, e⟩ | ⟨i, e⟩ | ⟨i, e⟩ := h4
    · exact ⟨_, Or.inr (Or.inl ⟨i, rfl⟩), e.trans (hPy i _).symm⟩
    · exact ⟨_, Or.inl ⟨i, rfl⟩, e.trans (hPx i _).symm⟩
    · exact ⟨_, Or.inr (Or.inr ⟨i, rfl⟩), e.trans (hPz i _).symm⟩

end FurtherNotions.KirbySlideOff

end
