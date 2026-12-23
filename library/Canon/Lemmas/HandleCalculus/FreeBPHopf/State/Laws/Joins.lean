/-
Two maxima that meet a common chord.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Laws.JoinCross

/-!
# Two maxima at a common chord

* `HandleCalculus.FreeBP.OpsData.cap_cap_shared`: two maxima that join a common chord commute.
-/

universe v u

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory

/-- The far end of a joined chord. -/
theorem farEnd_join {i : ℕ} {a b : Chord} (hab : IsPair a b) (ha : Has a i) (hb : Has b (i + 1)) :
    farEnd (joinChord i a b) (farEnd a i) = farEnd b (i + 1) ∧
      farEnd (joinChord i a b) (farEnd b (i + 1)) = farEnd a i := by
  obtain ⟨-, -, hne, -, -⟩ := OpsData.farEnd_spec hab ha hb
  obtain ⟨h₁, h₂⟩ := has_joinChord i a b
  exact ⟨farEnd_eq h₁ h₂ hne, farEnd_eq h₂ h₁ hne.symm⟩

/-- A joined chord and a third chord form a pair. -/
theorem isPair_join {i : ℕ} {a b e : Chord} (hab : IsPair a b) (ha : Has a i)
    (hb : Has b (i + 1)) (hae : IsPair a e) (hbe : IsPair b e) :
    IsPair (joinChord i a b) e := by
  obtain ⟨hfa, hfb, hne, -, -⟩ := OpsData.farEnd_spec hab ha hb
  have h₁ := hae.apart.not_has hfa
  have h₂ := hbe.apart.not_has hfb
  unfold Has at h₁ h₂
  refine ⟨?_, hae.right, ?_⟩
  · simp only [joinChord]
    omega
  · simp only [ChordApart, joinChord]
    omega

/-- The renamings of two maxima, in either order. -/
theorem reChord_cap_comm {i j : ℕ} (hij : i + 2 ≤ j) (u : Chord) :
    reChord (genShift .cap (genShift .cap i j)) (reChord (genShift .cap i) u) =
      reChord (genShift .cap i) (reChord (genShift .cap j) u) := by
  simp only [reChord, genShift, Gen.arity, Gen.coarity]
  refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X A : C}

/-- A morphism of three factors into one, among powers. -/
def joinThree (f : X ⊗ (X ⊗ X) ⟶ X) : pow X 3 ⟶ pow X 1 :=
  (powThree X).hom ≫ f ≫ (powOne X).inv

/-- A morphism of three factors before a joining, among powers. -/
theorem threeMap_joinThree (f : X ⊗ (X ⊗ X) ⟶ X ⊗ (X ⊗ X)) (g : X ⊗ (X ⊗ X) ⟶ X) :
    threeMap f ≫ joinThree g = joinThree (f ≫ g) := by
  simp [threeMap, joinThree]

/-- A joining before a closing, among powers. -/
theorem joinMap_removeMap (f : X ⊗ X ⟶ X) (h : X ⟶ 𝟙_ C) :
    joinMap f ≫ removeMap h = (powTwo X).hom ≫ f ≫ h := by
  unfold joinMap removeMap
  simp only [Category.assoc]
  exact congrArg (fun k => (powTwo X).hom ≫ f ≫ k) (Iso.inv_hom_id_assoc _ _)

/-- A joining of the first two of three factors and then of both. -/
theorem place_join_front (f g : X ⊗ X ⟶ X) {x : Elem A X} (h : 3 ≤ x.1) :
    place 0 (joinMap g) (place 0 (joinMap f) x) =
      place 0 (joinThree ((α_ X X X).inv ≫ f ▷ X ≫ g)) x := by
  rw [← place_widen (joinMap f) 1 (x := x) (show 0 + (1 + 2) ≤ x.1 by omega),
    place_place _ _ (show 0 + 3 ≤ x.1 by omega), atHead_joinMap]
  congr 1
  simp [joinMap, joinThree]

/-- A joining of the last two of three factors and then of both. -/
theorem place_join_back (f g : X ⊗ X ⟶ X) {x : Elem A X} (h : 3 ≤ x.1) :
    place 0 (joinMap g) (place 1 (joinMap f) x) =
      place 0 (joinThree (X ◁ f ≫ g)) x := by
  rw [show place 1 (joinMap f) x = place (1 + 0) (joinMap f) x from rfl,
    ← place_behind (joinMap f) (x := x) (show 1 + 0 + 2 ≤ x.1 by omega),
    place_place _ _ (show 0 + 3 ≤ x.1 by omega), behind_joinMap]
  congr 1
  simp [joinMap, joinThree]

namespace OpsData

variable (d : OpsData X)

/-- Joining the first two of three chords, then the result with the third. -/
theorem cap_cap_front {i k : ℕ} {a b e : Chord} {l : List Chord} {x : Elem A X}
    (hv : (d.swapData A).Valid (a :: b :: e :: l, x)) (ha : Has a i) (hb : Has b (i + 1))
    (hik : i + 2 ≤ k ∨ k + 2 ≤ i) (hJ : Has (joinChord i a b) k) (he : Has e (k + 1)) :
    d.genOp .cap (genShift .cap i k) (d.genOp .cap i
        ((d.swapData A).cls (a :: b :: e :: l, x))) =
      (d.swapData A).cls
        (reChord (genShift .cap (genShift .cap i k))
          (reChord (genShift .cap i) (joinChord k (joinChord i a b) e)) ::
          l.map (reChord (genShift .cap (genShift .cap i k)) ∘ reChord (genShift .cap i)),
        place 0 (joinThree ((α_ X X X).inv ≫ d.merge i a b ▷ X ≫
          d.merge k (joinChord i a b) e)) x) := by
  have hab := SwapData.good_head hv.good
  have hae : IsPair a e := SwapData.good_head (SwapData.good_skip hv.good)
  have hbe : IsPair b e := SwapData.good_head (SwapData.good_tail hv.good)
  obtain ⟨hi₁, hi₂⟩ := avoid_pair hv.good ha hb (u := e) List.mem_cons_self
  obtain ⟨-, -, -, hai, hbi⟩ := farEnd_spec hab ha hb
  have hk : genShift .cap i (k + 1) = genShift .cap i k + 1 := by
    simp only [genShift, Gen.arity, Gen.coarity]
    split_ifs <;> omega
  have f := (d.fits_merge (A := A) hv.good ha hb).valid (pre := []) (post := e :: l) (x := x) hv
  simp only [mergeRule, List.map_nil, List.nil_append, List.singleton_append, List.headI_cons,
    List.tail_cons, List.length_nil, List.map_cons] at f
  have hJ' : Has (reChord (genShift .cap i) (joinChord i a b)) (genShift .cap i k) :=
    hJ.reChord _
  have he' : Has (reChord (genShift .cap i) e) (genShift .cap i k + 1) := hk ▸ he.reChord _
  obtain ⟨hm, hj⟩ := d.merge_renamed (τ := genShift .cap i) (isPair_join hab ha hb hae hbe) hJ he
    (fun p q hp hq h => genShift_cap_lt i p q
      (by unfold Has at hp hi₁ hi₂; simp only [joinChord] at hp; omega)
      (by unfold Has at hq hi₁ hi₂; simp only [joinChord] at hq; omega) h) hk
  rw [d.genOp_merge_top ha hb hv, List.map_cons, d.genOp_merge_top hJ' he' f, hm, hj]
  simp only [List.map_map]
  refine congrArg (fun z => (d.swapData A).cls (_, z)) (place_join_front _ _ ?_)
  have : x.1 = (a :: b :: e :: l).length := hv.len
  simp only [List.length_cons] at this
  omega

/-- Joining the last two of three chords, then the first with the result. -/
theorem cap_cap_back {i k : ℕ} {a b c : Chord} {l : List Chord} {x : Elem A X}
    (hv : (d.swapData A).Valid (c :: a :: b :: l, x)) (ha : Has a i) (hb : Has b (i + 1))
    (hik : i + 2 ≤ k ∨ k + 2 ≤ i) (hc : Has c k) (hJ : Has (joinChord i a b) (k + 1)) :
    d.genOp .cap (genShift .cap i k) (d.genOp .cap i
        ((d.swapData A).cls (c :: a :: b :: l, x))) =
      (d.swapData A).cls
        (reChord (genShift .cap (genShift .cap i k))
          (reChord (genShift .cap i) (joinChord k c (joinChord i a b))) ::
          l.map (reChord (genShift .cap (genShift .cap i k)) ∘ reChord (genShift .cap i)),
        place 0 (joinThree (X ◁ d.merge i a b ≫ d.merge k c (joinChord i a b))) x) := by
  have hg : Good (a :: b :: c :: l) := hv.good.of_perm
    ((List.Perm.swap a c _).trans ((List.Perm.swap b c _).cons a))
  have hab := SwapData.good_head hg
  have hac : IsPair a c := SwapData.good_head (SwapData.good_skip hg)
  have hbc : IsPair b c := SwapData.good_head (SwapData.good_tail hg)
  obtain ⟨hi₁, hi₂⟩ := avoid_pair hg ha hb (u := c) List.mem_cons_self
  obtain ⟨-, -, -, hai, hbi⟩ := farEnd_spec hab ha hb
  have hk : genShift .cap i (k + 1) = genShift .cap i k + 1 := by
    simp only [genShift, Gen.arity, Gen.coarity]
    split_ifs <;> omega
  have f := (d.fits_merge (A := A) hg ha hb).valid (pre := [c]) (post := l) (x := x) hv
  simp only [mergeRule, List.map_cons, List.map_nil, List.headI_cons, List.tail_cons,
    List.length_singleton, List.cons_append, List.nil_append] at f
  have hJ' : Has (reChord (genShift .cap i) (joinChord i a b)) (genShift .cap i k + 1) :=
    hk ▸ hJ.reChord _
  have hc' : Has (reChord (genShift .cap i) c) (genShift .cap i k) := hc.reChord _
  obtain ⟨hm, hj⟩ := d.merge_renamed (τ := genShift .cap i)
    (isPair_join hab ha hb hac hbc).symm hc hJ
    (fun p q hp hq h => genShift_cap_lt i p q
      (by unfold Has at hp hi₁ hi₂; simp only [joinChord] at hp; omega)
      (by unfold Has at hq hi₁ hi₂; simp only [joinChord] at hq; omega) h) hk
  rw [d.genOp_merge_second ha hb hv, d.genOp_merge_top hc' hJ' f, hm, hj]
  simp only [List.map_map]
  refine congrArg (fun z => (d.swapData A).cls (_, z)) (place_join_back _ _ ?_)
  have : x.1 = (c :: a :: b :: l).length := hv.len
  simp only [List.length_cons] at this
  omega

/-- Two maxima in either order give one layout. -/
theorem cap_cap_layout {i j : ℕ} (hij : i + 2 ≤ j) {u v : Chord} {l : List Chord} (h : u = v) :
    reChord (genShift .cap (genShift .cap i j)) (reChord (genShift .cap i) u) ::
        l.map (reChord (genShift .cap (genShift .cap i j)) ∘ reChord (genShift .cap i)) =
      reChord (genShift .cap i) (reChord (genShift .cap j) v) ::
        l.map (reChord (genShift .cap i) ∘ reChord (genShift .cap j)) := by
  subst h
  rw [reChord_cap_comm hij]
  exact congrArg (List.cons _) (List.map_congr_left fun w _ => reChord_cap_comm hij w)

/-- Three chords joined at two maxima: the middle one is the right one at the first. -/
theorem cap_cap_right_left (hd : OpsLaws d) {i j : ℕ} (hij : i + 2 ≤ j) {a b e : Chord}
    {l : List Chord} {x : Elem A X} (hv : (d.swapData A).Valid (a :: b :: e :: l, x))
    (ha : Has a i) (hb : Has b (i + 1)) (hb' : Has b j) (he : Has e (j + 1)) :
    d.genOp .cap (genShift .cap i j) (d.genOp .cap i
        ((d.swapData A).cls (a :: b :: e :: l, x))) =
      d.genOp .cap i (d.genOp .cap j ((d.swapData A).cls (a :: b :: e :: l, x))) := by
  have hab := SwapData.good_head hv.good
  have hae : IsPair a e := SwapData.good_head (SwapData.good_skip hv.good)
  have hbe : IsPair b e := SwapData.good_head (SwapData.good_tail hv.good)
  have fb : farEnd b (i + 1) = j := farEnd_eq hb hb' (by omega)
  have fb' : farEnd b j = i + 1 := farEnd_eq hb' hb (by omega)
  have hgi : genShift .cap j i = i := if_pos (by omega)
  have hl := d.cap_cap_front hv ha hb (Or.inl hij) (fb ▸ (has_joinChord i a b).2) he
  have hr := d.cap_cap_back hv hb' he (Or.inr hij) ha (fb' ▸ (has_joinChord j b e).1)
  rw [hgi] at hr
  rw [hl, hr, hd.merge_assoc_right_left hab hae hbe hij ha hb hb' he]
  refine congrArg (fun m => (d.swapData A).cls (m, _)) (cap_cap_layout hij ?_)
  · have e₁ : farEnd (joinChord i a b) j = farEnd a i := fb ▸ (farEnd_join hab ha hb).2
    have e₂ : farEnd (joinChord j b e) (i + 1) = farEnd e (j + 1) :=
      fb' ▸ (farEnd_join hbe hb' he).1
    simp only [joinChord] at e₁ e₂ ⊢
    rw [e₁, e₂]

/-- Three chords joined at two maxima: the middle one is the left one at the first. -/
theorem cap_cap_left_right (hd : OpsLaws d) {i j : ℕ} (hij : i + 2 ≤ j) {a b c : Chord}
    {l : List Chord} {x : Elem A X} (hv : (d.swapData A).Valid (c :: a :: b :: l, x))
    (ha : Has a i) (hb : Has b (i + 1)) (hc : Has c j) (ha' : Has a (j + 1)) :
    d.genOp .cap (genShift .cap i j) (d.genOp .cap i
        ((d.swapData A).cls (c :: a :: b :: l, x))) =
      d.genOp .cap i (d.genOp .cap j ((d.swapData A).cls (c :: a :: b :: l, x))) := by
  have hca := SwapData.good_head hv.good
  have hcb : IsPair c b := SwapData.good_head (SwapData.good_skip hv.good)
  have hab : IsPair a b := SwapData.good_head (SwapData.good_tail hv.good)
  have fa : farEnd a i = j + 1 := farEnd_eq ha ha' (by omega)
  have fa' : farEnd a (j + 1) = i := farEnd_eq ha' ha (by omega)
  have hgi : genShift .cap j i = i := if_pos (by omega)
  have hl := d.cap_cap_back hv ha hb (Or.inl hij) hc (fa ▸ (has_joinChord i a b).1)
  have hr := d.cap_cap_front hv hc ha' (Or.inr hij) (fa' ▸ (has_joinChord j c a).2) hb
  rw [hgi] at hr
  rw [hl, hr, hd.merge_assoc_left_right hab hca hcb hij ha hb hc ha']
  refine congrArg (fun m => (d.swapData A).cls (m, _)) (cap_cap_layout hij ?_)
  · have e₁ : farEnd (joinChord i a b) (j + 1) = farEnd b (i + 1) :=
      fa ▸ (farEnd_join hab ha hb).1
    have e₂ : farEnd (joinChord j c a) i = farEnd c j := fa' ▸ (farEnd_join hca hc ha').2
    simp only [joinChord] at e₁ e₂ ⊢
    rw [e₁, e₂]

/-- Three chords joined at two maxima: one is the left one at both. -/
theorem cap_cap_left (hd : OpsLaws d) {i j : ℕ} (hij : i + 2 ≤ j) {a b e : Chord}
    {l : List Chord} {x : Elem A X} (hv : (d.swapData A).Valid (a :: b :: e :: l, x))
    (ha : Has a i) (hb : Has b (i + 1)) (ha' : Has a j) (he : Has e (j + 1)) :
    d.genOp .cap (genShift .cap i j) (d.genOp .cap i
        ((d.swapData A).cls (a :: b :: e :: l, x))) =
      d.genOp .cap i (d.genOp .cap j ((d.swapData A).cls (a :: b :: e :: l, x))) := by
  have hab := SwapData.good_head hv.good
  have hae : IsPair a e := SwapData.good_head (SwapData.good_skip hv.good)
  have hbe : IsPair b e := SwapData.good_head (SwapData.good_tail hv.good)
  have fa : farEnd a i = j := farEnd_eq ha ha' (by omega)
  have fa' : farEnd a j = i := farEnd_eq ha' ha (by omega)
  have hgi : genShift .cap j i = i := if_pos (by omega)
  have hl := d.cap_cap_front hv ha hb (Or.inl hij) (fa ▸ (has_joinChord i a b).1) he
  have xr := SwapData.cls_exchange (S := d.swapData A) (pre := [a]) hv
  have hv' := SwapData.Valid.exchange (S := d.swapData A) (pre := [a]) hv
  simp only [List.cons_append, List.nil_append, List.length_singleton] at xr hv'
  have hr := d.cap_cap_front hv' ha' he (Or.inr hij) (fa' ▸ (has_joinChord j a e).1) hb
  rw [hgi] at hr
  have hx : 0 + 3 ≤ x.1 := by
    have : x.1 = (a :: b :: e :: l).length := hv.len
    simp only [List.length_cons] at this
    omega
  rw [hl, xr, hr, hd.merge_assoc_left hab hae hbe hij ha hb ha' he]
  refine Eq.trans (congrArg (fun m => (d.swapData A).cls (m, _)) (cap_cap_layout hij ?_))
    (congrArg (fun z => (d.swapData A).cls (_, z)) ?_)
  · have e₁ : farEnd (joinChord i a b) j = farEnd b (i + 1) := fa ▸ (farEnd_join hab ha hb).1
    have e₂ : farEnd (joinChord j a e) i = farEnd e (j + 1) := fa' ▸ (farEnd_join hae ha' he).1
    simp only [joinChord] at e₁ e₂ ⊢
    rw [e₁, e₂, min_comm, max_comm]
  · show _ = place 0 (joinThree _) (place (0 + 1) (twoMap (d.exch b e)) x)
    rw [ExchangeData.place_back _ hx, place_place _ _ hx, threeMap_joinThree]

/-- Three chords joined at two maxima: one is the right one at both. -/
theorem cap_cap_right (hd : OpsLaws d) {i j : ℕ} (hij : i + 2 ≤ j) {a b c : Chord}
    {l : List Chord} {x : Elem A X} (hv : (d.swapData A).Valid (c :: a :: b :: l, x))
    (ha : Has a i) (hb : Has b (i + 1)) (hc : Has c j) (hb' : Has b (j + 1)) :
    d.genOp .cap (genShift .cap i j) (d.genOp .cap i
        ((d.swapData A).cls (c :: a :: b :: l, x))) =
      d.genOp .cap i (d.genOp .cap j ((d.swapData A).cls (c :: a :: b :: l, x))) := by
  have hca := SwapData.good_head hv.good
  have hcb : IsPair c b := SwapData.good_head (SwapData.good_skip hv.good)
  have hab : IsPair a b := SwapData.good_head (SwapData.good_tail hv.good)
  have fb : farEnd b (i + 1) = j + 1 := farEnd_eq hb hb' (by omega)
  have fb' : farEnd b (j + 1) = i + 1 := farEnd_eq hb' hb (by omega)
  have hgi : genShift .cap j i = i := if_pos (by omega)
  have hl := d.cap_cap_back hv ha hb (Or.inl hij) hc (fb ▸ (has_joinChord i a b).2)
  have xr := SwapData.cls_exchange (S := d.swapData A) (pre := []) hv
  have hv' := SwapData.Valid.exchange (S := d.swapData A) (pre := []) hv
  simp only [List.nil_append, List.length_nil] at xr hv'
  have hr := d.cap_cap_back hv' hc hb' (Or.inr hij) ha (fb' ▸ (has_joinChord j c b).2)
  rw [hgi] at hr
  have hx : 0 + 3 ≤ x.1 := by
    have : x.1 = (c :: a :: b :: l).length := hv.len
    simp only [List.length_cons] at this
    omega
  rw [hl, xr, hr, hd.merge_assoc_right hab hca hcb hij ha hb hc hb']
  refine Eq.trans (congrArg (fun m => (d.swapData A).cls (m, _)) (cap_cap_layout hij ?_))
    (congrArg (fun z => (d.swapData A).cls (_, z)) ?_)
  · have e₁ : farEnd (joinChord i a b) (j + 1) = farEnd a i := fb ▸ (farEnd_join hab ha hb).2
    have e₂ : farEnd (joinChord j c b) (i + 1) = farEnd c j := fb' ▸ (farEnd_join hcb hc hb').2
    simp only [joinChord] at e₁ e₂ ⊢
    rw [e₁, e₂, min_comm, max_comm]
  · show _ = place 0 (joinThree _) (place 0 (twoMap (d.exch c a)) x)
    rw [ExchangeData.place_front _ hx, place_place _ _ hx, threeMap_joinThree]

/-- Two chords joined at both maxima. -/
theorem cap_cap_both (hd : OpsLaws d) {i j : ℕ} (hij : i + 2 ≤ j) {a b : Chord} {l : List Chord}
    {x : Elem A X} (hv : (d.swapData A).Valid (a :: b :: l, x)) (ha : Has a i) (hb : Has b (i + 1))
    (hk : Has a j ∧ Has b (j + 1) ∨ Has b j ∧ Has a (j + 1)) :
    d.genOp .cap (genShift .cap i j) (d.genOp .cap i
        ((d.swapData A).cls (a :: b :: l, x))) =
      d.genOp .cap i (d.genOp .cap j ((d.swapData A).cls (a :: b :: l, x))) := by
  have hab := SwapData.good_head hv.good
  have hgi : genShift .cap j i = i := if_pos (by omega)
  have hgj : genShift .cap i (j + 1) = genShift .cap i j + 1 := by
    simp only [genShift, Gen.arity, Gen.coarity]
    split_ifs <;> omega
  have hgi' : genShift .cap j (i + 1) = i + 1 := if_pos (by omega)
  have hx : 0 + 2 ≤ x.1 := by
    have : x.1 = (a :: b :: l).length := hv.len
    simp only [List.length_cons] at this
    omega
  have hmap : (l.map (reChord (genShift .cap i))).map
      (reChord (genShift .cap (genShift .cap i j))) =
      (l.map (reChord (genShift .cap j))).map (reChord (genShift .cap i)) := by
    simp only [List.map_map]
    exact List.map_congr_left fun w _ => reChord_cap_comm hij w
  have hJ : reChord (genShift .cap i) (joinChord i a b) =
      (genShift .cap i j, genShift .cap i j + 1) := by
    rw [← hgj]
    rcases hk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [show joinChord i a b = (j, j + 1) by
        simp [joinChord, farEnd_eq ha h₁ (by omega), farEnd_eq hb h₂ (by omega)]]
      rfl
    · rw [show joinChord i a b = (j, j + 1) by
        simp [joinChord, farEnd_eq ha h₂ (by omega), farEnd_eq hb h₁ (by omega)]]
      rfl
  have f := (d.fits_merge (A := A) hv.good ha hb).valid (pre := []) (post := l) (x := x) hv
  simp only [mergeRule, List.map_nil, List.nil_append, List.singleton_append, List.headI_cons,
    List.tail_cons, List.length_nil, hJ] at f
  rw [d.genOp_merge_top ha hb hv, hJ, d.genOp_close_top f, hmap, place_place _ _ hx,
    joinMap_removeMap]
  rcases hk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hN : reChord (genShift .cap j) (joinChord j a b) = (i, i + 1) := by
      rw [show joinChord j a b = (i, i + 1) by
        simp [joinChord, farEnd_eq h₁ ha (by omega), farEnd_eq h₂ hb (by omega)]]
      simp [reChord, hgi, hgi']
    have f' := (d.fits_merge (A := A) hv.good h₁ h₂).valid (pre := []) (post := l) (x := x) hv
    simp only [mergeRule, List.map_nil, List.nil_append, List.singleton_append, List.headI_cons,
      List.tail_cons, List.length_nil, hN] at f'
    rw [d.genOp_merge_top h₁ h₂ hv, hN, d.genOp_close_top f', place_place _ _ hx,
      joinMap_removeMap, hd.merge_close_same hab hij ha hb h₁ h₂]
  · have xr := SwapData.cls_exchange (S := d.swapData A) (pre := []) hv
    have hv' := SwapData.Valid.exchange (S := d.swapData A) (pre := []) hv
    simp only [List.nil_append, List.length_nil] at xr hv'
    have hN : reChord (genShift .cap j) (joinChord j b a) = (i, i + 1) := by
      rw [show joinChord j b a = (i, i + 1) by
        simp [joinChord, farEnd_eq h₁ hb (by omega), farEnd_eq h₂ ha (by omega)]]
      simp [reChord, hgi, hgi']
    have f' := (d.fits_merge (A := A) hv'.good h₁ h₂).valid (pre := []) (post := l)
      (x := (d.swapData A).swap a b 0 x) hv'
    simp only [mergeRule, List.map_nil, List.nil_append, List.singleton_append, List.headI_cons,
      List.tail_cons, List.length_nil, hN] at f'
    rw [xr, d.genOp_merge_top h₁ h₂ hv', hN, d.genOp_close_top f']
    refine congrArg (fun z => (d.swapData A).cls (_, z)) ?_
    show place 0 _ x =
      place 0 (removeMap d.close) (place 0 (joinMap _) (place 0 (twoMap (d.exch a b)) x))
    rw [place_place _ _ hx, twoMap_joinMap, place_place _ _ hx, joinMap_removeMap,
      hd.merge_close_turn hab hij ha hb h₁ h₂]
    simp only [Category.assoc]

/-- Two distant maxima that join a common chord commute. -/
theorem cap_cap_shared (hd : OpsLaws d) {i j : ℕ} (hij : i + 2 ≤ j) {a b : Chord}
    {l : List Chord} {x : Elem A X} (hv : (d.swapData A).Valid (a :: b :: l, x))
    (hr : Ranged (a :: b :: l)) (ha : Has a i) (hb : Has b (i + 1))
    (hj : j + 1 < 2 * (a :: b :: l).length)
    (hs : ∃ p, (p = j ∨ p = j + 1) ∧ (Has a p ∨ Has b p)) :
    d.genOp .cap (genShift .cap i j) (d.genOp .cap i
        ((d.swapData A).cls (a :: b :: l, x))) =
      d.genOp .cap i (d.genOp .cap j ((d.swapData A).cls (a :: b :: l, x))) := by
  obtain ⟨c, hcm, hc⟩ := hr.exists_has hv.good (x := j) (by omega)
  obtain ⟨e, hem, he⟩ := hr.exists_has hv.good hj
  have no_three : ∀ v : Chord, (Has v i ∨ Has v (i + 1)) → Has v j → Has v (j + 1) → False := by
    intro v h₁ h₂ h₃
    unfold Has at h₁ h₂ h₃
    omega
  have third : ∀ u ∈ l, ∃ y, (d.swapData A).Valid (a :: b :: u :: l.erase u, y) ∧
      (d.swapData A).cls (a :: b :: u :: l.erase u, y) = (d.swapData A).cls (a :: b :: l, x) := by
    intro u hu
    obtain ⟨y, hy, ey⟩ := (d.swapData A).exists_cls_perm
      (((List.perm_cons_erase hu).cons b).cons a) [] (x := x) hv
    exact ⟨y, hy, ey⟩
  have first : ∀ u ∈ l, ∃ y, (d.swapData A).Valid (u :: a :: b :: l.erase u, y) ∧
      (d.swapData A).cls (u :: a :: b :: l.erase u, y) = (d.swapData A).cls (a :: b :: l, x) := by
    intro u hu
    obtain ⟨y, hy, ey⟩ := (d.swapData A).exists_cls_perm
      (((((List.perm_cons_erase hu).cons b).trans (List.Perm.swap u b _)).cons a).trans
        (List.Perm.swap u a _)) [] (x := x) hv
    exact ⟨y, hy, ey⟩
  simp only [List.mem_cons] at hcm hem
  rcases hcm with rfl | rfl | hcm
  · rcases hem with rfl | rfl | hem
    · exact (no_three _ (Or.inl ha) hc he).elim
    · exact d.cap_cap_both hd hij hv ha hb (Or.inl ⟨hc, he⟩)
    · obtain ⟨y, hy, ey⟩ := third e hem
      rw [← ey]
      exact d.cap_cap_left hd hij hy ha hb hc he
  · rcases hem with rfl | rfl | hem
    · exact d.cap_cap_both hd hij hv ha hb (Or.inr ⟨hc, he⟩)
    · exact (no_three _ (Or.inr hb) hc he).elim
    · obtain ⟨y, hy, ey⟩ := third e hem
      rw [← ey]
      exact d.cap_cap_right_left hd hij hy ha hb hc he
  · obtain ⟨y, hy, ey⟩ := first c hcm
    rw [← ey]
    rcases hem with rfl | rfl | hem
    · exact d.cap_cap_left_right hd hij hy ha hb hc he
    · exact d.cap_cap_right hd hij hy ha hb hc he
    · obtain ⟨p, hpj, hpab⟩ := hs
      have h₁ := (List.pairwise_cons.1 hv.good.apart).1
      have h₂ := (List.pairwise_cons.1 (SwapData.good_tail hv.good).apart).1
      rcases hpj with rfl | rfl <;> rcases hpab with h | h
      · exact absurd hc ((h₁ c (by simp [hcm])).not_has h)
      · exact absurd hc ((h₂ c hcm).not_has h)
      · exact absurd he ((h₁ e (by simp [hem])).not_has h)
      · exact absurd he ((h₂ e hem).not_has h)

end OpsData

end HandleCalculus.FreeBP
