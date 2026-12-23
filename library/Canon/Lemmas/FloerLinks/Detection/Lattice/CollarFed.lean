/-
Lemmas only: every square of a collar split is fed from deep or untouched old ones.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.CollarSplit
import Canon.Lemmas.FloerLinks.Detection.Lattice.ZoneSteps

/-!
# Feeding a collar

A step inside a square is only lost to a higher rank, and a pass between two squares at a subedge
is never lost.  So all subsquares are within reach, by downward induction on the rank, if each of
positive rank is joined, by such steps through no lower ranks, to one on the curve or to one that
gets a pass from a square off the faces or from the end of a falling column of rank `0`.  At a rim
the new square gets a pass from one of the two old ones, and where only new squares meet passes go
both ways.  So if every component of new squares meets a rim the split is sampled.

## Main results

* `FloerLinks.Lattice.Layout.exists_reached`
* `FloerLinks.Lattice.Layout.isSampledAt_split_of_connected`
-/

open Grid.Cubical Relation
open FloerLinks.Detection (sidePlane refinedCurve refinedNext)

namespace FloerLinks.Lattice.Layout

variable {L : Layout} {M : ℕ} {slab : Finset Vertex} {above : Vertex → Bool} {c₀ c₁ : Vertex}
  {K : Set Vertex} {S : Finset Vertex} {next : Equiv.Perm Vertex}

/-- The subsquares of one square are joined. -/
theorem reflTransGen_isNextSubsquare (hM : 0 < M) {s f g : Square} (hf : IsSubsquare M s f)
    (hg : IsSubsquare M s g) : ReflTransGen (IsNextSubsquare M s) f g := by
  have hdeep : ∀ x, IsSubsquare M s x → IsDeepSubsquare M 0 s x := fun x hx => by
    obtain ⟨i, j, hi, hj, rfl⟩ := (isSubsquare_iff_exists_subsquareAt hM).1 hx
    exact ⟨i, j, ⟨i.zero_le, hi⟩, ⟨j.zero_le, hj⟩, rfl⟩
  exact reflTransGen_deep (fun _ _ _ _ h => h) (hdeep f hf) (hdeep g hg)

open Classical in
/-- **Every square is within reach**, if the deep subsquares and the old squares off the faces are,
each subsquare of positive rank is joined through no lower ranks to an entry and each component of
new squares meets an old one. -/
theorem exists_reached {w : ℕ} (hw : 2 * w < M) (hS : IsCurve S next)
    (hat : (L.refined M).IsSampledAt K (refinedCurve M S next) (refinedNext M hS))
    (hslab : ∀ c ∈ slab, SameRegion (L.refined M).sheets c₁ c) (hc₁ : c₁ ∉ K)
    (hunate : ∀ v o, ∃ P : Set Vertex, IsUnateAt P v ∧ ∀ a,
      SameSector (L.refined M).sheets v o a → (octantCube v a ∈ slab ↔ octantCube v a ∈ P))
    (hside : ∀ v a b c, SameSector (L.refined M).sheets v c a →
      SameSector (L.refined M).sheets v c b → octantCube v c ∈ slab → octantCube v a ∉ slab →
        octantCube v b ∉ slab → above (octantCube v a) = above (octantCube v b))
    (hline : ∀ v o e a p q, IsExposed (L.refined M).sheets v o e →
      SameSector (L.refined M).sheets v o a → p ≠ q → OnCoarse M v p → OnCoarse M v q →
        ¬IsExposed (L.refined M).sheets v a p →
          (octantCube v (a.flip p) ∈ slab ↔ octantCube v a ∈ slab))
    (hjoined : ∀ f : (L.refined M).squares, 0 < (L.refined M).splitRank slab above c₁ f →
      ∃ g : (L.refined M).squares,
        (L.refined M).splitRank slab above c₁ f ≤ (L.refined M).splitRank slab above c₁ g ∧
        ((∃ u v, curveChain (refinedCurve M S next) (refinedNext M hS) u v ≠ 0 ∧
            (L.refined M).edgeValue g u v ≠ 0) ∨
          ∃ x : (L.refined M).squares, ∃ s ∈ L.squares, ∃ t ∈ L.squares, t ≠ s ∧
            IsSubsquare M s g ∧ IsSubsquare M t x ∧
            (L.refined M).Passes (refinedCurve M S next) (refinedNext M hS) x g ∧
            (¬(L.refined M).Faces c₁ x ∨ ((L.refined M).splitRank slab above c₁ x = 0 ∧
              ∃ σ k, IsFallingColumn M w ((L.refined M).splitRank slab above c₁) t σ k ∧
                (x : Square) = columnAt M t σ k 0))) ∧
        ReflTransGen (fun a b : (L.refined M).squares =>
          (L.refined M).splitRank slab above c₁ f ≤ (L.refined M).splitRank slab above c₁ b ∧
            ((∃ s ∈ L.squares, IsNextSubsquare M s a b) ∨
              ∃ s t, s ≠ t ∧ IsSubsquare M s a ∧ IsSubsquare M t b ∧
                (L.refined M).Passes (refinedCurve M S next) (refinedNext M hS) a b)) g f)
    (hrims : ∀ n : (L.split M slab above).squares, (n : Square) ∉ (L.refined M).squares →
      ∃ n₀, (∃ (x : (L.split M slab above).squares) (u v : Vertex),
          (x : Square) ∈ (L.refined M).squares ∧
          (L.split M slab above).edgeValue n₀ u v ≠ 0 ∧
            (L.split M slab above).edgeValue x u v ≠ 0) ∧
        (n₀ : Square) ∉ (L.refined M).squares ∧
        ReflTransGen (fun a b : (L.split M slab above).squares =>
          (b : Square) ∉ (L.refined M).squares ∧ a ≠ b ∧ ∃ u v,
            (L.split M slab above).edgeValue a u v ≠ 0 ∧
              (L.split M slab above).edgeValue b u v ≠ 0) n₀ n)
    (hreach : ∀ f : (L.refined M).squares,
      (¬(L.refined M).Faces c₁ f ∨ ∃ s ∈ L.squares, IsDeepSubsquare M w s f) →
      ∃ r u v, curveChain (refinedCurve M S next) (refinedNext M hS) u v ≠ 0 ∧
        (L.split M slab above).edgeValue r u v ≠ 0 ∧
        ReflTransGen ((L.split M slab above).Passes (refinedCurve M S next) (refinedNext M hS))
          r ⟨f, mem_split_of_mem f.2⟩)
    (t : (L.split M slab above).squares) :
    ∃ r u v, curveChain (refinedCurve M S next) (refinedNext M hS) u v ≠ 0 ∧
      (L.split M slab above).edgeValue r u v ≠ 0 ∧
      ReflTransGen ((L.split M slab above).Passes (refinedCurve M S next) (refinedNext M hS))
        r t := by
  have hM : 0 < M := by omega
  set T := (L.refined M).splitRank slab above c₁ with hT
  have hval : ∀ (x : (L.refined M).squares) u v,
      (L.split M slab above).edgeValue ⟨x, mem_split_of_mem x.2⟩ u v =
        (L.refined M).edgeValue x u v :=
    edgeValue_of_subset (fun _ => mem_split_of_mem) (split_neg_keep L M slab above)
  let Fed : Square → Prop := fun q => ∃ hq : q ∈ (L.split M slab above).squares,
    ∃ r u v, curveChain (refinedCurve M S next) (refinedNext M hS) u v ≠ 0 ∧
      (L.split M slab above).edgeValue r u v ≠ 0 ∧
      ReflTransGen ((L.split M slab above).Passes (refinedCurve M S next) (refinedNext M hS))
        r ⟨q, hq⟩
  have tail : ∀ (a b : (L.split M slab above).squares), Fed a →
      (L.split M slab above).Passes (refinedCurve M S next) (refinedNext M hS) a b → Fed b :=
    fun a b ⟨_, r, u, v, hc, hv, hp⟩ hab => ⟨b.2, r, u, v, hc, hv, hp.tail hab⟩
  -- a step inside a square is lost only to a higher rank
  have hstep : ∀ s ∈ L.squares, ∀ a b, IsNextSubsquare M s a b → T b ≤ T a → Fed a → Fed b := by
    intro s hs a b hab hle hfed
    obtain ⟨ha, hb, u, v, hc, hva, hvb, honly⟩ :=
      passes_of_isNextSubsquare (S' := refinedCurve M S next) (next' := refinedNext M hS) hM
        (mem_refined hM) (fun _ _ _ h => (refined_keep (L := L) hM h).1) (curveChain_refined_off hS)
        (show s ∈ L.sheets from hs) hab
    exact tail ⟨a, mem_split_of_mem ha⟩ ⟨b, mem_split_of_mem hb⟩ hfed
      (passes_of_subset (fun _ => mem_split_of_mem) (split_neg_keep L M slab above) hc hva hvb honly
        fun n hn hn' => absurd
          (splitRank_lt_of_rim hM hslab hc₁ hat hline n ⟨a, ha⟩ ⟨b, hb⟩ u v hn hva hvb hn')
          (not_lt.2 hle))
  have hdeep : ∀ s ∈ L.squares, ∀ a, IsDeepSubsquare M w s a → Fed a := fun s hs a ha => by
    have hm : a ∈ (L.refined M).squares := by
      obtain ⟨i, j, hi, hj, rfl⟩ := ha
      exact (mem_refined hM _).2 ⟨s, hs, (isSubsquare_iff_exists_subsquareAt hM).2
        ⟨i, j, by have := hi.2; omega, by have := hj.2; omega, rfl⟩⟩
    exact ⟨mem_split_of_mem hm, hreach ⟨a, hm⟩ (.inr ⟨s, hs, ha⟩)⟩
  -- the ends of falling columns of rank `0` are fed
  have hcolumn : ∀ s ∈ L.squares, ∀ σ k, IsFallingColumn M w T s σ k →
      T (columnAt M s σ k 0) = 0 → Fed (columnAt M s σ k 0) := by
    intro s hs σ k hk h0
    have hzero : ∀ d, d ≤ w → T (columnAt M s σ k d) = 0 := fun d hd => hk.eq_zero h0 hd
    suffices ∀ e, e ≤ w → Fed (columnAt M s σ k (w - e)) by simpa using this w le_rfl
    intro e
    induction e with
    | zero => exact fun _ => hdeep s hs _ (by simpa using isDeepSubsquare_columnAt σ hw hk.1)
    | succ e ih =>
      intro he
      have h₁ := (isNextSubsquare_columnAt (M := M) (s := s) σ (k := k) (d := w - (e + 1))
        (by have := hk.1.2; omega) (by omega)).2
      rw [show w - (e + 1) + 1 = w - e by omega] at h₁
      exact hstep s hs _ _ h₁ (by rw [hzero _ (by omega), hzero _ (by omega)]) (ih (by omega))
  -- downward induction on the rank
  have hrank : ∀ q, T q ≤ 2 := fun q => by
    simp only [hT, splitRank, colourRank]
    split_ifs <;> omega
  have hold : ∀ n, ∀ f : (L.refined M).squares, 2 ≤ T f + n → Fed f := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro f hn
    have higher : ∀ b : (L.refined M).squares, T f < T b → Fed b := fun b hlt =>
      ih (2 - T b) (by have := hrank b; omega) b (by have := hrank b; omega)
    by_cases h0 : T f = 0
    · obtain ⟨s, hs, hf⟩ := (mem_refined hM _).1 f.2
      have hmid : IsSubsquare M s (subsquareAt M s w w) :=
        (isSubsquare_iff_exists_subsquareAt hM).2 ⟨w, w, by omega, by omega, rfl⟩
      suffices ∀ b, ReflTransGen (IsNextSubsquare M s) (subsquareAt M s w w) b →
          IsSubsquare M s b ∧ (T b = 0 → Fed b) from
        (this f (reflTransGen_isNextSubsquare hM hmid hf)).2 h0
      intro b hb
      induction hb with
      | refl => exact ⟨hmid, fun _ => hdeep s hs _ ⟨w, w, ⟨le_rfl, by omega⟩, ⟨le_rfl, by omega⟩,
          rfl⟩⟩
      | @tail a b _ hab ihb =>
        refine ⟨hab.isSubsquare.2, fun hb0 => ?_⟩
        rcases Nat.eq_zero_or_pos (T a) with ha | ha
        · exact hstep s hs a b hab (by omega) (ihb.2 ha)
        · exact hstep s hs a b hab (by omega)
            (higher ⟨a, (mem_refined hM _).2 ⟨s, hs, hab.isSubsquare.1⟩⟩ (by simp only; omega))
    obtain ⟨g, hgT, hg, hpath⟩ := hjoined f (Nat.pos_of_ne_zero h0)
    have hgfed : Fed g := by
      rcases hg with ⟨u, v, hc, hv⟩ | ⟨x, s, hs, t, ht, hne, hgs, hx, hpass, hkind⟩
      · exact ⟨mem_split_of_mem g.2, ⟨g, mem_split_of_mem g.2⟩, u, v, hc,
          (hval g u v).trans_ne hv, .refl⟩
      refine tail ⟨x, mem_split_of_mem x.2⟩ ⟨g, mem_split_of_mem g.2⟩ ?_
        (passes_split_of_ne hM hslab hc₁ hat hline hpass hx hgs hne)
      rcases hkind with hoff | ⟨h0', σ, k, hk, e⟩
      · exact ⟨mem_split_of_mem x.2, hreach x (.inl hoff)⟩
      · rw [e] at h0' ⊢
        exact hcolumn t ht σ k hk h0'
    suffices ∀ b, ReflTransGen _ g b → T f ≤ T b ∧ Fed b from (this f hpath).2
    intro b hb
    induction hb with
    | refl => exact ⟨hgT, hgfed⟩
    | @tail a b _ hab ihb =>
      refine ⟨hab.1, ?_⟩
      rcases hab.2 with ⟨s, hs, hnext⟩ | ⟨s, t, hne, has, hbt, hpass⟩
      · rcases hab.1.eq_or_lt with e | hlt
        · exact hstep s hs a b hnext (e ▸ ihb.1) ihb.2
        · exact higher b hlt
      · exact tail ⟨a, mem_split_of_mem a.2⟩ ⟨b, mem_split_of_mem b.2⟩ ihb.2
          (passes_split_of_ne hM hslab hc₁ hat hline hpass has hbt hne)
  suffices hall : Fed (t : Square) by
    obtain ⟨_, h⟩ := hall
    exact h
  have hold' : ∀ x : (L.refined M).squares, Fed x := fun x => hold 2 x (by omega)
  by_cases htm : (t : Square) ∈ (L.refined M).squares
  · exact hold' ⟨t, htm⟩
  obtain ⟨n₀, ⟨x, u, v, hxm, hnv, hxv⟩, hn₀, hpath⟩ := hrims t htm
  -- a rim passes from one of its old squares
  have hstart : Fed (n₀ : Square) := by
    obtain ⟨-, x', hxm', -, hopp, hall⟩ :=
      exists_rim_pair hM hslab hc₁ hat hline n₀ x u v hn₀ hxm hnv hxv
    have hcurve : curveChain (refinedCurve M S next) (refinedNext M hS) u v = 0 :=
      hat.curveChain_eq_zero (s := ⟨x, hxm⟩) (t := ⟨x', hxm'⟩)
        ((hval ⟨x, hxm⟩ u v).symm.trans_ne hxv)
        (by rw [← hval ⟨x, hxm⟩, ← hval ⟨x', hxm'⟩]; exact hopp)
    have hone : ∀ (y : (L.split M slab above).squares),
        (L.split M slab above).edgeValue y u v ≠ 0 →
        (L.split M slab above).edgeValue y u v = 1 ∨ (L.split M slab above).edgeValue y u v = -1 :=
      fun y hy => Detection.edgeSign_eq_one_or (sq := fun s : (L.split M slab above).squares =>
        (s : Square)) (τ := fun s => (L.split M slab above).orientation s) hy
    -- the new square takes the value of one of the old ones, and gets a pass from the other
    obtain heq | heq : (L.split M slab above).edgeValue n₀ u v =
        (L.split M slab above).edgeValue x u v ∨ (L.split M slab above).edgeValue n₀ u v =
          -(L.split M slab above).edgeValue x u v := by
      rcases hone n₀ hnv with e | e <;> rcases hone x hxv with e' | e' <;> rw [e, e'] <;> decide
    · refine tail x' n₀ (hold' ⟨x', hxm'⟩) ⟨u, v, hcurve, hopp.trans_ne (neg_ne_zero.2 hxv),
        heq.trans ((congrArg Neg.neg hopp).trans (neg_neg _)).symm, fun r hr => ?_⟩
      have hr' : (L.split M slab above).edgeValue r u v =
          -(L.split M slab above).edgeValue x u v := hr.trans hopp
      rcases hall r (hr'.trans_ne (neg_ne_zero.2 hxv)) with q | q | q
      · rw [q] at hr'; omega
      · exact q
      · rw [q, heq] at hr'; omega
    · refine tail x n₀ (hold' ⟨x, hxm⟩) ⟨u, v, hcurve, hxv, heq, fun r hr => ?_⟩
      have hr' : (L.split M slab above).edgeValue r u v =
          (L.split M slab above).edgeValue x u v := hr
      rcases hall r (hr'.trans_ne hxv) with q | q | q
      · exact q
      · rw [q, hopp] at hr'; omega
      · rw [q, heq] at hr'; omega
  suffices ∀ b, ReflTransGen _ n₀ b → (b : Square) ∉ (L.refined M).squares ∧ Fed (b : Square) from
    (this t hpath).2
  intro b hb
  induction hb with
  | refl => exact ⟨hn₀, hstart⟩
  | @tail a b _ hab ih =>
    obtain ⟨hbn, hne, u', v', hav, hbv⟩ := hab
    refine ⟨hbn, ?_⟩
    by_cases hrim : ∃ y : (L.split M slab above).squares,
        (y : Square) ∈ (L.refined M).squares ∧ (L.split M slab above).edgeValue y u' v' ≠ 0
    · obtain ⟨y, hym, hyv⟩ := hrim
      obtain ⟨-, y', hym', -, -, hall⟩ :=
        exists_rim_pair hM hslab hc₁ hat hline a y u' v' ih.1 hym hav hyv
      rcases hall b hbv with q | q | q
      exacts [absurd (q ▸ hym) hbn, absurd (q ▸ hym') hbn, absurd q.symm hne]
    push Not at hrim
    have hnew : ∀ y : (L.split M slab above).squares,
        (L.split M slab above).edgeValue y u' v' ≠ 0 → (y : Square) ∉ (L.refined M).squares :=
      fun y hy hym => hy (hrim y hym)
    obtain ⟨b', -, hopp, hall⟩ := exists_new_pair hunate hside a u' v' ih.1 hav hnew
    obtain rfl : b = b' := (hall b hbv).resolve_left fun q => hne q.symm
    refine tail a b ih.2 ⟨u', v', ?_, hav, hopp, fun r hr => ?_⟩
    · by_contra hcv
      obtain ⟨t₀, -, -, -, e₀, -, -⟩ := hat.knot u' v' hcv
      exact hnew ⟨t₀, mem_split_of_mem t₀.2⟩ ((hval t₀ u' v').trans_ne (e₀.trans_ne hcv)) t₀.2
    · have hr' : (L.split M slab above).edgeValue r u' v' =
          (L.split M slab above).edgeValue a u' v' := hr
      rcases hall r (hr'.trans_ne hav) with q | q
      · exact q
      · rw [q, hopp] at hr'; omega

open Classical in
/-- **A split by a collar keeps a layout sampled**, if the rank keeps to bands, every pass has a
falling column of rank `0`, the subsquares of positive rank are joined to entries and the components
of new squares meet the faces. -/
theorem isSampledAt_split_of_connected {w : ℕ} (hw : 2 * w < M) (hreg : L.IsRegular)
    (h : L.IsSampledAt K S next) (hc₀ : c₀ ∉ K)
    (hc : SameRegion L.sheets c₀ (coarseCube M c₁))
    (hslab : ∀ c ∈ slab, SameRegion L.sheets c₀ (coarseCube M c))
    (hunate : ∀ v o, ∃ P : Set Vertex, IsUnateAt P v ∧ ∀ a,
      SameSector (L.refined M).sheets v o a → (octantCube v a ∈ slab ↔ octantCube v a ∈ P))
    (hside : ∀ v a b c, SameSector (L.refined M).sheets v c a →
      SameSector (L.refined M).sheets v c b → octantCube v c ∈ slab → octantCube v a ∉ slab →
        octantCube v b ∉ slab → above (octantCube v a) = above (octantCube v b))
    (hline : ∀ v o e a p q, IsExposed (L.refined M).sheets v o e →
      SameSector (L.refined M).sheets v o a → p ≠ q → OnCoarse M v p → OnCoarse M v q →
        ¬IsExposed (L.refined M).sheets v a p →
          (octantCube v (a.flip p) ∈ slab ↔ octantCube v a ∈ slab))
    (hband : IsBandRank M w L.sheets ((L.refined M).splitRank slab above c₁))
    (hzero : ∀ s t : L.squares, L.Passes S next s t → ∃ k, IsDeep M w k ∧
      ∀ σ τ (f g : (L.refined M).squares), (f : Square) = columnAt M s σ k 0 →
        (g : Square) = columnAt M t τ k 0 →
          (L.refined M).Passes (refinedCurve M S next) (refinedNext M h.curve) f g →
            (L.refined M).splitRank slab above c₁ f = 0 ∧
              IsFallingColumn M w ((L.refined M).splitRank slab above c₁) s σ k ∧
              IsFallingColumn M w ((L.refined M).splitRank slab above c₁) t τ k)
    (hjoined : ∀ f : (L.refined M).squares, 0 < (L.refined M).splitRank slab above c₁ f →
      ∃ g : (L.refined M).squares,
        (L.refined M).splitRank slab above c₁ f ≤ (L.refined M).splitRank slab above c₁ g ∧
        ((∃ u v, curveChain (refinedCurve M S next) (refinedNext M h.curve) u v ≠ 0 ∧
            (L.refined M).edgeValue g u v ≠ 0) ∨
          ∃ x : (L.refined M).squares, ∃ s ∈ L.squares, ∃ t ∈ L.squares, t ≠ s ∧
            IsSubsquare M s g ∧ IsSubsquare M t x ∧
            (L.refined M).Passes (refinedCurve M S next) (refinedNext M h.curve) x g ∧
            (¬(L.refined M).Faces c₁ x ∨ ((L.refined M).splitRank slab above c₁ x = 0 ∧
              ∃ σ k, IsFallingColumn M w ((L.refined M).splitRank slab above c₁) t σ k ∧
                (x : Square) = columnAt M t σ k 0))) ∧
        ReflTransGen (fun a b : (L.refined M).squares =>
          (L.refined M).splitRank slab above c₁ f ≤ (L.refined M).splitRank slab above c₁ b ∧
            ((∃ s ∈ L.squares, IsNextSubsquare M s a b) ∨
              ∃ s t, s ≠ t ∧ IsSubsquare M s a ∧ IsSubsquare M t b ∧
                (L.refined M).Passes (refinedCurve M S next) (refinedNext M h.curve) a b)) g f)
    (hrims : ∀ n : (L.split M slab above).squares, (n : Square) ∉ (L.refined M).squares →
      ∃ n₀, (∃ (x : (L.split M slab above).squares) (u v : Vertex),
          (x : Square) ∈ (L.refined M).squares ∧
          (L.split M slab above).edgeValue n₀ u v ≠ 0 ∧
            (L.split M slab above).edgeValue x u v ≠ 0) ∧
        (n₀ : Square) ∉ (L.refined M).squares ∧
        ReflTransGen (fun a b : (L.split M slab above).squares =>
          (b : Square) ∉ (L.refined M).squares ∧ a ≠ b ∧ ∃ u v,
            (L.split M slab above).edgeValue a u v ≠ 0 ∧
              (L.split M slab above).edgeValue b u v ≠ 0) n₀ n) :
    (L.split M slab above).IsSampledAt (coarseCube M ⁻¹' K ∪ ↑slab) (refinedCurve M S next)
      (refinedNext M h.curve) := by
  have hM : 0 < M := by omega
  exact isSampledAt_split_of_band hw hreg h hc₀ hc hslab hunate hside hline hband hzero
    fun t _ => exists_reached hw h.curve (h.refine hreg hM (mem_refined hM) fun _ _ _ hs =>
        refined_keep hM hs)
      (fun c hc' => (sameRegion_refined_iff hM).2 (hc.symm.trans (hslab c hc')))
      (fun hK => hc₀ (h.regions _ _ hc.symm hK)) hunate hside hline hjoined hrims
      (fun f hf => by
        obtain ⟨r, u, v, hcv, hr, -, hp⟩ :=
          reach_split_of_band hw hreg h hc₀ hc hslab hline hband hzero f hf
        exact ⟨r, u, v, hcv, hr, ReflTransGen.mono (fun _ _ hab => hab.1) _ _ hp⟩) t

end FloerLinks.Lattice.Layout
