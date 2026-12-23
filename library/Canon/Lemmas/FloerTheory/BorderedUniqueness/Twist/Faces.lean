/-
The faces of the code of a fingered twisted diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Rows

/-!
# The faces of the fingered twisted code

The faces below the copy are those of the twisted code.  The others away from the base point are
squares of the rows of the finger, two triangles and the bigon at the tip, and the old faces, of
which the triangle at the corner `3` of the extra point becomes a bigon and that at the corner `2`
a square.

## Main results

* `FloerTheory.BorderedUniqueness.hasSmallFaces_fingerEdge`: the new code has small faces.
-/

open Function BorderedFloer BorderedFloer.GeometricTwist HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {m g n : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {P : Finset (Fin m × ZMod 4)}
  (s : TwistSite p₀ edge low P n) (R : ℕ)

/-! ### Small faces -/

theorem faceOf_cycle {N : ℕ} {f : Fin N × ZMod 4 → Fin N × ZMod 4} (hf : ∀ d, f (f d) = d)
    {d : Fin N × ZMod 4} {k : ℕ} (hk : 0 < k) (h : (faceNext f)^[k] d = d) :
    faceOf f d = (Finset.range k).image fun i => (faceNext f)^[i] d := by
  ext x
  simp only [mem_faceOf_iff hf, Finset.mem_image, Finset.mem_range]
  refine ⟨fun ⟨i, hi⟩ => ⟨i % k, Nat.mod_lt i hk, ?_⟩, fun ⟨i, _, hi⟩ => ⟨i, hi⟩⟩
  rw [IsPeriodicPt.iterate_mod_apply h]
  exact hi

theorem card_four {α β : Type*} [DecidableEq α] {a b c d : α} (f : α → β)
    (h : [f a, f b, f c, f d].Nodup) : ({a, b, c, d} : Finset α).card = 4 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, -⟩ := h
  rw [Finset.card_eq_four]
  exact ⟨a, b, c, d, ne_of_apply_ne f h1, ne_of_apply_ne f h2, ne_of_apply_ne f h3,
    ne_of_apply_ne f h4, ne_of_apply_ne f h5, ne_of_apply_ne f h6, rfl⟩

/-- A square away from the extra point is small. -/
theorem small_square {N : ℕ} {z : Fin N} {f : Fin N × ZMod 4 → Fin N × ZMod 4}
    (hf : ∀ d, f (f d) = d) {a b c d x : Fin N × ZMod 4} (h1 : faceNext f a = b)
    (h2 : faceNext f b = c) (h3 : faceNext f c = d) (h4 : faceNext f d = a)
    (hn : [a.1, b.1, c.1, d.1].Nodup) (ha : a.1 ≠ z) (hb : b.1 ≠ z) (hc : c.1 ≠ z) (hd : d.1 ≠ z)
    (hx : x = a ∨ x = b ∨ x = c ∨ x = d) :
    z ∉ (faceOf f x).image Prod.fst ∧ (faceOf f x).card = 4 := by
  have h : faceOf f a = {a, b, c, d} := by
    rw [faceOf_cycle hf (k := 4) (by omega) (by simp [h1, h2, h3, h4])]
    ext e
    simp [Finset.range_add_one, h1, h2, h3]
    tauto
  have hx' : x ∈ faceOf f a := by rw [h]; simpa using hx
  rw [faceOf_eq_of_mem hf hx', h]
  refine ⟨by simp [Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd], card_four Prod.fst hn⟩

/-- A triangle with one corner at the extra point is small. -/
theorem small_triangle {N : ℕ} {z : Fin N} {f : Fin N × ZMod 4 → Fin N × ZMod 4}
    (hf : ∀ d, f (f d) = d) {a b c x : Fin N × ZMod 4} (h1 : faceNext f a = b)
    (h2 : faceNext f b = c) (h3 : faceNext f c = a) (ha : a.1 = z) (hb : b.1 ≠ z) (hc : c.1 ≠ z)
    (hbc : b ≠ c) (hx : x = a ∨ x = b ∨ x = c) :
    z ∈ (faceOf f x).image Prod.fst ∧ (faceOf f x).card = 3 ∧
      ((faceOf f x).filter fun e => e.1 = z).card = 1 := by
  have h : faceOf f a = {a, b, c} := by
    rw [faceOf_cycle hf (k := 3) (by omega) (by simp [h1, h2, h3])]
    ext e
    simp [Finset.range_add_one, h1, h2]
    tauto
  have hab : a ≠ b := fun e => hb (e ▸ ha)
  have hac : a ≠ c := fun e => hc (e ▸ ha)
  have hx' : x ∈ faceOf f a := by rw [h]; simpa using hx
  rw [faceOf_eq_of_mem hf hx', h]
  refine ⟨by simp [ha], by simp [hab, hac, hbc], ?_⟩
  simp [Finset.filter_insert, Finset.filter_singleton, ha, hb, hc]

/-- A bigon away from the extra point is small. -/
theorem small_bigon {N : ℕ} {z : Fin N} {f : Fin N × ZMod 4 → Fin N × ZMod 4}
    (hf : ∀ d, f (f d) = d) {a b x : Fin N × ZMod 4} (h1 : faceNext f a = b)
    (h2 : faceNext f b = a) (ha : a.1 ≠ z) (hb : b.1 ≠ z) (hab : a ≠ b)
    (hx : x = a ∨ x = b) : z ∉ (faceOf f x).image Prod.fst ∧ (faceOf f x).card = 2 := by
  have h : faceOf f a = {a, b} := by
    rw [faceOf_cycle hf (k := 2) (by omega) (by simp [h1, h2])]
    ext e
    simp [Finset.range_add_one, h1]
    tauto
  have hx' : x ∈ faceOf f a := by rw [h]; simpa using hx
  rw [faceOf_eq_of_mem hf hx', h]
  exact ⟨by simp [Ne.symm ha, Ne.symm hb], by simp [hab]⟩

/-- The faces of the old corners stay small. -/
theorem small_old (hR : R ≤ n) (hRP : (s.pt R, s.dir R) ∈ P)
    (hsmall : HasSmallFaces p₀ edge P) {e : Fin m × ZMod 4} (h2 : e ≠ (p₀, 2))
    (h3 : e ≠ (p₀, 3)) (he : e ∉ P) :
    if kept R (old n p₀) ∈ (faceOf (fingerEdge s R) (fingerCorner s R e)).image Prod.fst then
      (faceOf (fingerEdge s R) (fingerCorner s R e)).card = 3 ∧
        ((faceOf (fingerEdge s R) (fingerCorner s R e)).filter
          fun x => x.1 = kept R (old n p₀)).card = 1
    else (faceOf (fingerEdge s R) (fingerCorner s R e)).card = 2 ∨
      (faceOf (fingerEdge s R) (fingerCorner s R e)).card = 4 := by
  classical
  have hE := s.edge_edge
  have hF := fingerEdge_fingerEdge s R hR
  have hout : ∀ x ∈ faceOf edge e, x ∉ P := fun x hx hxP =>
    he (faceOf_subset hE s.faceNext_mem_iff hxP ((mem_faceOf_comm hE).1 hx))
  have h0 : ∀ x ∈ faceOf edge e, x ≠ (p₀, 0) := fun x hx hx0 =>
    hout x hx (hx0 ▸ s.zero_mem)
  have hone : ∀ x ∈ faceOf edge e, x.1 = p₀ →
      (faceOf edge e).card = 3 ∧ ∀ y ∈ faceOf edge e, y.1 = p₀ → y = x := fun x hx hp => by
    have hs := hsmall e he
    rw [if_pos (Finset.mem_image.2 ⟨x, hx, hp⟩)] at hs
    exact ⟨hs.1, fun y hy hy' => Finset.card_le_one.1 hs.2.le y
      (Finset.mem_filter.2 ⟨hy, hy'⟩) x (Finset.mem_filter.2 ⟨hx, hp⟩)⟩
  have hper : ∀ x ∈ faceOf edge e, (faceOf edge e).card = 3 →
      faceNext edge (faceNext edge (faceNext edge x)) = x := fun x hx h => by
    have := isPeriodicPt_minimalPeriod (faceNext edge) x
    rwa [← FloerAnalysis.CodeDarts.card_faceOf hE x, faceOf_eq_of_mem hE hx, h] at this
  by_cases h3m : (p₀, 3) ∈ faceOf edge e
  · -- the triangle at the corner `3` becomes a bigon
    obtain ⟨h3c, huniq⟩ := hone _ h3m rfl
    set a : Fin m × ZMod 4 := (s.pt n, s.dir n)
    have ha : a ∈ faceOf edge e := (faceNext_mem_faceOf hE e a).1
      (by rw [s.faceNext_old_last]; exact h3m)
    have hlt : R < n := hR.lt_of_ne fun e' => hout a ha (by subst e'; exact hRP)
    have hn : 1 ≤ n := by omega
    set c := faceNext edge (p₀, 3)
    have hc : c ∈ faceOf edge e := (faceNext_mem_faceOf hE e _).2 h3m
    have hca : faceNext edge c = a := by
      have := hper a ha h3c
      rwa [s.faceNext_old_last] at this
    have hc3 : c ≠ (p₀, 3) := fun e' => by
      have := hca
      rw [e', show faceNext edge (p₀, 3) = c from rfl, e'] at this
      exact s.pt_ne hn le_rfl (Prod.ext_iff.1 this).1.symm
    have hcp : c.1 ≠ p₀ := fun e' => hc3 (huniq c hc e')
    have hcd : ∀ k ≤ n, c ≠ (s.pt k, s.dir k) := fun k hk e' => by
      rw [e', s.faceNext_old_dir hk] at hca
      obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ hca
      rcases hk.eq_or_lt with rfl | hk
      · exact s.pt_ne hn le_rfl (e1.symm.trans s.pt_succ_last)
      · obtain rfl := s.pt_injOn (Set.mem_Iic.2 hk) (Set.mem_Iic.2 le_rfl) e1
        exact TwistSite.self_ne_add _ (by decide) e2.symm
    have e3 : fingerCorner s R (p₀, 3) = fingerCorner s R a := by
      rw [fingerCorner, fingerCorner, s.cornerImage_three, s.cornerImage_dir le_rfl]
    have hd3 : ∀ k ≤ n, ((p₀, 3) : Fin m × ZMod 4) ≠ (s.pt k, s.dir k) := fun k hk e' => by
      have h : s.dir k = 3 := (Prod.ext_iff.1 e').2.symm
      have key : (0 : ZMod 4) ≠ 3 ∧ (2 : ZMod 4) ≠ 3 := by decide
      rcases s.dir_eq k hk with h' | h' <;> rw [h'] at h
      exacts [key.1 h, key.2 h]
    have s1 : faceNext (fingerEdge s R) (fingerCorner s R a) = fingerCorner s R c := by
      rw [← e3, (faceNext_fingerCorner s R hR hd3 (by simp; decide) fun _ => hlt).1]
      exact fun e' => hcp (congrArg Prod.fst e')
    have s2 : faceNext (fingerEdge s R) (fingerCorner s R c) = fingerCorner s R a := by
      rw [(faceNext_fingerCorner s R hR hcd (fun e' => hcp (congrArg Prod.fst e'))
        fun e' => absurd e' hc3).1, hca]
      rw [hca]
      exact s.pt_ne_extra hn le_rfl _ _
    have hac : fingerCorner s R a ≠ fingerCorner s R c := fun e' => hcd n le_rfl (by
      have := congrArg (fingerSource s R) e'
      rw [fingerSource_fingerCorner s R (s.pt_ne_extra hn le_rfl _ _)
        (s.pt_ne_extra hn le_rfl _ _), fingerSource_fingerCorner s R
        (fun e' => hcp (congrArg Prod.fst e')) hc3] at this
      exact (Option.some.inj this).symm)
    have hx : fingerCorner s R e = fingerCorner s R a ∨ fingerCorner s R e = fingerCorner s R c := by
      have hmem : e ∈ faceOf edge a := by
        rw [faceOf_eq_of_mem hE ha]; exact self_mem_faceOf hE e
      rw [faceOf_cycle hE (k := 3) (by omega) (hper a ha h3c)] at hmem
      obtain ⟨i, hi, hie⟩ := Finset.mem_image.1 hmem
      rw [Finset.mem_range] at hi
      interval_cases i <;> subst hie
      · exact .inl rfl
      · exact absurd (s.faceNext_old_last) h3
      · exact .inr (congrArg _ (congrArg (faceNext edge) s.faceNext_old_last))
    obtain ⟨hz, hcard⟩ := small_bigon (z := kept R (old n p₀)) hF s1 s2
      ((fingerCorner_fst_eq_iff s R (s.pt_ne_extra hn le_rfl _ _)).not.2 (s.pt_ne hn le_rfl))
      ((fingerCorner_fst_eq_iff s R hc3).not.2 hcp) hac hx
    rw [if_neg hz]
    exact .inl hcard
  by_cases h2m : (p₀, 2) ∈ faceOf edge e
  · -- the triangle at the corner `2` becomes a square
    obtain ⟨h3c, huniq⟩ := hone _ h2m rfl
    have hR1 : 1 ≤ R := by
      by_contra h
      obtain rfl : R = 0 := by omega
      rw [s.pt_zero, s.dir_zero] at hRP
      exact hout _ h2m hRP
    set b : Fin m × ZMod 4 := (s.pt 1, s.dir 1 + 1)
    have hb : faceNext edge (p₀, 2) = b := by
      have := s.faceNext_old_dir (Nat.zero_le n)
      rwa [s.pt_zero, s.dir_zero] at this
    have hbm : b ∈ faceOf edge e := hb ▸ (faceNext_mem_faceOf hE e _).2 h2m
    have hbp : b.1 ≠ p₀ := s.pt_ne le_rfl (hR1.trans hR)
    set c := faceNext edge b
    have hcm : c ∈ faceOf edge e := (faceNext_mem_faceOf hE e _).2 hbm
    have hc2 : faceNext edge c = (p₀, 2) := by
      have := hper _ h2m h3c
      rwa [hb] at this
    have hc2' : c ≠ (p₀, 2) := fun e' => by
      rw [e', hb] at hc2
      exact hbp (congrArg Prod.fst hc2)
    have hcp : c.1 ≠ p₀ := fun e' => hc2' (huniq c hcm e')
    have hbd : ∀ k ≤ n, b ≠ (s.pt k, s.dir k) := fun k hk e' => by
      obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ e'
      obtain rfl := s.pt_injOn (Set.mem_Iic.2 (hR1.trans hR)) (Set.mem_Iic.2 hk) e1
      exact TwistSite.self_ne_add _ (by decide) e2.symm
    have hcd : ∀ k ≤ n, c ≠ (s.pt k, s.dir k) := fun k hk e' => by
      rw [e', s.faceNext_old_dir hk] at hc2
      rcases hk.eq_or_lt with rfl | hk
      · rw [s.pt_succ_last, s.dir_succ_last] at hc2
        exact absurd (Prod.ext_iff.1 hc2).2 (show ¬((2 : ZMod 4) + 1 = 2) by decide)
      · exact s.pt_ne (by omega) hk (congrArg Prod.fst hc2)
    have s1 : faceNext (fingerEdge s R) (kept R (old n (s.pt n)), s.dir n) =
        fingerCorner s R b := by
      rw [fingerCorner_left s R le_rfl hR1 hR, faceNext, fingerEdge_kept, if_pos ⟨rfl, hR1⟩,
        add_sub_assoc]
      rfl
    have s2 : faceNext (fingerEdge s R) (fingerCorner s R b) = fingerCorner s R c :=
      (faceNext_fingerCorner s R hR hbd (fun e' => hbp (congrArg Prod.fst e'))
        fun e' => absurd (congrArg Prod.fst e') hbp).1 fun e' => hc2' e'
    have s3 : faceNext (fingerEdge s R) (fingerCorner s R c) =
        (kept R (s.copy n), s.fwd n - 1) :=
      (faceNext_fingerCorner s R hR hcd (fun e' => hcp (congrArg Prod.fst e'))
        fun e' => absurd (congrArg Prod.fst e') hcp).2 hc2
    have s4 := faceNext_below_three s R hR (hR1.trans hR) le_rfl
    obtain ⟨hr1, hr2⟩ := fingerSource_root s R
    have hsb := fingerSource_fingerCorner s R (e := b) (fun e' => hbp (congrArg Prod.fst e'))
      fun e' => hbp (congrArg Prod.fst e')
    have hsc := fingerSource_fingerCorner s R (e := c) hc2'
      fun e' => hcp (congrArg Prod.fst e')
    have hx : fingerCorner s R e = fingerCorner s R b ∨ fingerCorner s R e = fingerCorner s R c := by
      have hmem : e ∈ faceOf edge (p₀, 2) := by
        rw [faceOf_eq_of_mem hE h2m]; exact self_mem_faceOf hE e
      rw [faceOf_cycle hE (k := 3) (by omega) (hper _ h2m h3c)] at hmem
      obtain ⟨i, hi, hie⟩ := Finset.mem_image.1 hmem
      rw [Finset.mem_range] at hi
      interval_cases i <;> subst hie
      · exact absurd rfl h2
      · exact .inl (congrArg _ hb)
      · exact .inr (congrArg _ (congrArg (faceNext edge) hb))
    have hbc : b ≠ c := fun e' => by
      rw [← e', show faceNext edge b = c from rfl, ← e'] at hc2
      exact hbp (congrArg Prod.fst hc2)
    have hne : ∀ {x y : Fin (m + n + (R + R)) × ZMod 4} {u v : Fin m × ZMod 4},
        fingerSource s R x = some u → fingerSource s R y = some v → u ≠ v → x ≠ y :=
      fun hx hy huv e' => huv (Option.some.inj (hx.symm.trans (e' ▸ hy)))
    have h4 : faceOf (fingerEdge s R) (fingerCorner s R e) =
        {(kept R (old n (s.pt n)), s.dir n), fingerCorner s R b, fingerCorner s R c,
          (kept R (s.copy n), s.fwd n - 1)} := by
      have hmem : fingerCorner s R e ∈
          faceOf (fingerEdge s R) (kept R (old n (s.pt n)), s.dir n) := by
        rw [mem_faceOf_iff hF]
        rcases hx with hx | hx
        exacts [⟨1, by rw [hx, iterate_one, s1]⟩, ⟨2, by simp [hx, s1, s2]⟩]
      rw [faceOf_eq_of_mem hF hmem,
        faceOf_cycle hF (k := 4) (by omega) (by simp [s1, s2, s3, s4])]
      ext y
      simp [Finset.range_add_one, s1, s2, s3]
      tauto
    have hn : 1 ≤ n := hR1.trans hR
    rw [if_neg, h4]
    · refine .inr (card_four id ?_)
      simp only [id_eq, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      exact ⟨⟨hne hr1 hsb fun e' => hbp (congrArg Prod.fst e').symm,
        hne hr1 hsc hc2'.symm, fun e' => s.copy_ne_old hn le_rfl _
          (kept_inj.1 (Prod.ext_iff.1 e').1).symm⟩,
        ⟨hne hsb hsc hbc, hne hsb hr2 fun e' => hbp (congrArg Prod.fst e')⟩, hne hsc hr2 hc2'⟩
    · rw [h4]
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      rintro ⟨x, rfl | rfl | rfl | rfl, hxe⟩
      · exact s.pt_ne hn le_rfl (old_inj.1 (kept_inj.1 hxe))
      · exact hbp ((fingerCorner_fst_eq_iff s R fun e' => hbp (congrArg Prod.fst e')).1 hxe)
      · exact hcp ((fingerCorner_fst_eq_iff s R fun e' => hcp (congrArg Prod.fst e')).1 hxe)
      · exact s.copy_ne_old hn le_rfl _ (kept_inj.1 hxe)
  -- any other face is carried over
  have hne2 : ∀ x ∈ faceOf edge e, x ≠ (p₀, 2) ∧ x ≠ (p₀, 3) := fun x hx =>
    ⟨fun e' => h2m (e' ▸ hx), fun e' => h3m (e' ▸ hx)⟩
  have hstep : ∀ x ∈ faceOf edge e,
      faceNext (fingerEdge s R) (fingerCorner s R x) = fingerCorner s R (faceNext edge x) := by
    intro x hx
    by_cases hd : ∀ k ≤ n, x ≠ (s.pt k, s.dir k)
    · exact (faceNext_fingerCorner s R hR hd (h0 x hx) fun e' => absurd e' (hne2 x hx).2).1
        fun e' => (hne2 _ ((faceNext_mem_faceOf hE e x).2 hx)).1 e'
    · push Not at hd
      obtain ⟨k, hk, rfl⟩ := hd
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · exact absurd (Prod.ext s.pt_zero s.dir_zero) (hne2 _ hx).1
      rcases hk.eq_or_lt with rfl | hk
      · refine absurd ?_ (hne2 _ ((faceNext_mem_faceOf hE e _).2 hx)).2
        exact s.faceNext_old_last
      · exact faceNext_fingerCorner_dir s R hR hk1 hk fun e' => hout _ hx (e' ▸ hRP)
  have hit : ∀ i, (faceNext (fingerEdge s R))^[i] (fingerCorner s R e) =
      fingerCorner s R ((faceNext edge)^[i] e) := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih, hstep _ ((mem_faceOf_iff hE).2 ⟨i, rfl⟩)]
  have himg : faceOf (fingerEdge s R) (fingerCorner s R e) =
      (faceOf edge e).image (fingerCorner s R) := by
    ext x
    simp only [mem_faceOf_iff hF, Finset.mem_image, mem_faceOf_iff hE]
    exact ⟨fun ⟨i, hi⟩ => ⟨_, ⟨i, rfl⟩, (hit i).symm.trans hi⟩,
      fun ⟨y, ⟨i, hi⟩, hy⟩ => ⟨i, by rw [hit, hi, hy]⟩⟩
  have hinj : Set.InjOn (fingerCorner s R) (faceOf edge e : Set _) := fun x hx y hy hxy => by
    have := congrArg (fingerSource s R) hxy
    rw [fingerSource_fingerCorner s R (hne2 x hx).1 (hne2 x hx).2,
      fingerSource_fingerCorner s R (hne2 y hy).1 (hne2 y hy).2] at this
    exact Option.some.inj this
  have hfst : ∀ x ∈ faceOf edge e, (fingerCorner s R x).1 = kept R (old n p₀) ↔ x.1 = p₀ :=
    fun x hx => fingerCorner_fst_eq_iff s R (hne2 x hx).2
  have hex : kept R (old n p₀) ∈ ((faceOf edge e).image (fingerCorner s R)).image Prod.fst ↔
      p₀ ∈ (faceOf edge e).image Prod.fst := by
    simp only [Finset.mem_image, exists_exists_and_eq_and]
    exact exists_congr fun x => and_congr_right (hfst x)
  have hs := hsmall e he
  simp only [himg, hex, Finset.filter_image, Finset.card_image_of_injOn hinj]
  rw [Finset.filter_congr hfst, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
  exact hs

/-- **The new code has small faces.** -/
theorem hasSmallFaces_fingerEdge (hR : R ≤ n) (hRP : (s.pt R, s.dir R) ∈ P)
    (hsmall : HasSmallFaces p₀ edge P) :
    HasSmallFaces (kept R (old n p₀)) (fingerEdge s R) (fingerMarked s R) := by
  have hF := fingerEdge_fingerEdge s R hR
  intro d hd
  have hnM : ∀ e ∈ P, fingerSource s R d ≠ some e := fun e he h =>
    hd ((mem_fingerMarked s R).2 ⟨e, he, h⟩)
  rcases corner_cases s R d hR with ⟨e, h2, h3, rfl⟩ | ⟨k, hk, hd'⟩ | ⟨k, hk, hd'⟩ |
    ⟨k, hk, hd'⟩ | hd'
  · exact small_old s R hR hRP hsmall h2 h3 fun he => hd (fingerCorner_mem_marked s R h2 h3 he)
  · -- below the copy
    have hne : ∀ i, 1 ≤ i → i ≤ n → kept R (old n (s.pt i)) ≠ kept R (old n p₀) ∧
        kept R (s.copy i) ≠ kept R (old n p₀) := fun i h h' =>
      ⟨fun e => s.pt_ne h h' (old_inj.1 (kept_inj.1 e)),
        fun e => s.copy_ne_old h h' _ (kept_inj.1 e)⟩
    have t1 := faceNext_below_dir s R hR hk
    have t2 := faceNext_below_one s R hR hk
    have t3 := faceNext_below_two s R hR hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · have e0 : (kept R (s.copy 0), s.fwd 0 - 1) = (kept R (old n (s.pt 0)), s.dir 0) := by
        rw [s.copy_zero, s.fwd_zero, s.pt_zero, s.dir_zero]; rfl
      rw [e0] at t3 hd'
      obtain ⟨hz, hc⟩ := small_triangle (z := kept R (old n p₀)) (x := d) hF t1 t2 t3
        (by rw [s.pt_zero]) (hne 1 le_rfl hk).1 (hne 1 le_rfl hk).2
        (fun e => s.copy_ne_old le_rfl hk _ (kept_inj.1 (Prod.ext_iff.1 e).1).symm)
        (by tauto)
      rwa [if_pos hz]
    · have t4 := faceNext_below_three s R hR hk1 hk.le
      have hnd : [kept R (old n (s.pt k)), kept R (old n (s.pt (k + 1))),
          kept R (s.copy (k + 1)), kept R (s.copy k)].Nodup := by
        have hp : s.pt k ≠ s.pt (k + 1) := fun e => by
          have := s.pt_injOn (Set.mem_Iic.2 hk.le) (Set.mem_Iic.2 hk) e
          omega
        have hcp : s.copy (k + 1) ≠ s.copy k := fun e => by
          have := s.copy_injOn ⟨by omega, hk⟩ ⟨hk1, hk.le⟩ e
          omega
        simp [old_inj, hp, hcp, (s.copy_ne_old (k := k + 1) (by omega) hk _).symm,
          (s.copy_ne_old hk1 hk.le _).symm]
      obtain ⟨hz, hc⟩ := small_square (z := kept R (old n p₀)) (x := d) hF t1 t2 t3 t4 hnd
        (hne k hk1 hk.le).1 (hne (k + 1) (by omega) hk).1 (hne (k + 1) (by omega) hk).2
        (hne k hk1 hk.le).2 hd'
      rw [if_neg hz]; exact .inr hc
  · -- between the copy and the finger
    rcases hk.eq_or_lt with rfl | hk
    · exfalso
      have hb := hnM _ hRP
      rcases hd' with rfl | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, rfl⟩
      · exact hb (fingerSource_besideCopy_last s _ hR)
      · exact lt_irrefl _ h
      · exact lt_irrefl _ h
      · refine hb ?_
        rw [fingerSource_near s _ h le_rfl, if_neg (fun e => TwistSite.add_ne_add_of_ne _
          (by decide) e.1), if_pos ⟨rfl, rfl⟩]
    have t1 := faceNext_besideCopy s R hR hk
    have t2 := faceNext_crossed s R hR (k := k + 1) (by omega) hk
    have t3 := faceNext_near_two s R hk
    have hz1 : kept R (s.copy (k + 1)) ≠ kept R (old n p₀) := fun e =>
      s.copy_ne_old (by omega) (hk.trans_le hR) _ (kept_inj.1 e)
    have hz2 : near s R (k + 1) ≠ kept R (old n p₀) := fun e =>
      kept_ne_near s R (by omega) hk _ e.symm
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · have e0 : (near s R 0, nearEnd s 0 - 1) = besideCopy s R 0 := by
        rw [near_zero, nearEnd_zero, besideCopy, s.copy_zero, s.fwd_zero]; rfl
      rw [e0] at t3
      obtain ⟨hz, hc⟩ := small_triangle (z := kept R (old n p₀)) (x := d) hF t1 t2 t3
        (by rw [besideCopy, s.copy_zero]) hz1 hz2
        (fun e => kept_ne_near s R le_rfl hk _ (Prod.ext_iff.1 e).1)
        (by
          rcases hd' with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
          exacts [.inl h, .inr (.inl h), .inr (.inr h), absurd h (by omega)])
      rwa [if_pos hz]
    · have e3 : (near s R k, nearEnd s k - 1) = (near s R k, s.dir k + 3) := by
        rw [nearEnd_of_pos s hk1, sub_eq_add_neg]; rfl
      rw [e3] at t3
      have t4 := faceNext_near_three s R hk1 hk.le
      have hnd : [kept R (s.copy k), kept R (s.copy (k + 1)), near s R (k + 1),
          near s R k].Nodup := by
        have h1 : s.copy k ≠ s.copy (k + 1) := fun e => by
          have := s.copy_injOn ⟨hk1, hk.le.trans hR⟩ ⟨by omega, hk.trans_le hR⟩ e
          omega
        have h2 : near s R (k + 1) ≠ near s R k := fun e => by
          have := near_injOn s R ⟨by omega, hk⟩ ⟨hk1, hk.le⟩ e
          omega
        simp [h1, h2, kept_ne_near s R hk1 hk.le, kept_ne_near s R (k := k + 1)
          (by omega) hk]
      obtain ⟨hz, hc⟩ := small_square (z := kept R (old n p₀)) (x := d) hF t1 t2 t3 t4 hnd
        (fun e => s.copy_ne_old hk1 (hk.le.trans hR) _ (kept_inj.1 e)) hz1 hz2
        (fun e => kept_ne_near s R hk1 hk.le _ e.symm) (by tauto)
      rw [if_neg hz]; exact .inr hc
  · -- inside the finger
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · exfalso
      refine hnM _ s.zero_mem ?_
      rcases hd' with rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, -⟩
      · exact fingerSource_inFinger_zero s R
      · rw [fingerSource_near s R le_rfl h, if_pos ⟨rfl, rfl⟩]
      · rw [fingerSource_far s R le_rfl h, if_neg, if_pos ⟨rfl, rfl⟩]
        exact fun e => e.elim (TwistSite.self_ne_add _ (by decide)).symm
          (TwistSite.add_ne_add_of_ne _ (by decide))
      · exact absurd h (by omega)
    have hzk : near s R k ≠ kept R (old n p₀) := fun e => kept_ne_near s R hk1 hk _ e.symm
    have hzf : far s R k ≠ kept R (old n p₀) := fun e => kept_ne_far s R hk1 hk _ e.symm
    rcases hk.eq_or_lt with rfl | hk
    · obtain ⟨hz, hc⟩ := small_bigon (z := kept k (old n p₀)) (x := d) hF
        (faceNext_tip s k hk1) (faceNext_far_three s k hk1 le_rfl) hzk hzf
        (fun e => far_ne_near s k hk1 le_rfl hk1 le_rfl (Prod.ext_iff.1 e).1.symm)
        (by
          rcases hd' with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
          exacts [.inl h, absurd h (lt_irrefl _), absurd h (lt_irrefl _), .inr h])
      rw [if_neg hz]; exact .inl hc
    have t1 := faceNext_inFinger s R hR hk
    have t2 := faceNext_near_one s R (k := k + 1) (by omega) hk
    have t3 := faceNext_far_two s R hk
    have e3 : (far s R k, farEnd s k - 1) = (far s R k, s.dir k + 3) := by
      rw [farEnd_of_pos s hk1, sub_eq_add_neg]; rfl
    rw [e3] at t3
    have hnd : [near s R k, near s R (k + 1), far s R (k + 1), far s R k].Nodup := by
      have h1 : near s R k ≠ near s R (k + 1) := fun e => by
        have := near_injOn s R ⟨hk1, hk.le⟩ ⟨by omega, hk⟩ e
        omega
      have h2 : far s R (k + 1) ≠ far s R k := fun e => by
        have := far_injOn s R ⟨by omega, hk⟩ ⟨hk1, hk.le⟩ e
        omega
      have h3 := fun i j (hi : 1 ≤ i ∧ i ≤ R) (hj : 1 ≤ j ∧ j ≤ R) =>
        (far_ne_near s R hi.1 hi.2 hj.1 hj.2).symm
      simp [h1, h2, h3 (k + 1) k ⟨by omega, hk⟩ ⟨hk1, hk.le⟩, h3 k k ⟨hk1, hk.le⟩ ⟨hk1, hk.le⟩,
        h3 (k + 1) (k + 1) ⟨by omega, hk⟩ ⟨by omega, hk⟩, h3 k (k + 1) ⟨hk1, hk.le⟩ ⟨by omega, hk⟩]
    obtain ⟨hz, hc⟩ := small_square (z := kept R (old n p₀)) (x := d) hF t1 t2 t3
      (faceNext_far_three s R hk1 hk.le) hnd hzk
      (fun e => kept_ne_near s R (k := k + 1) (by omega) hk _ e.symm)
      (fun e => kept_ne_far s R (k := k + 1) (by omega) hk _ e.symm) hzf (by tauto)
    rw [if_neg hz]; exact .inr hc
  · -- beside the root of the finger
    obtain ⟨hr1, hr2⟩ := fingerSource_root s R
    have h2P : (p₀, 2) ∉ P := fun h => by
      rcases hd' with rfl | rfl
      exacts [hnM _ h hr1, hnM _ h hr2]
    have hR1 : 1 ≤ R := by
      by_contra h
      obtain rfl : R = 0 := by omega
      rw [s.pt_zero, s.dir_zero] at hRP
      exact h2P hRP
    have hb : faceNext edge (p₀, 2) = (s.pt 1, s.dir 1 + 1) := by
      have := s.faceNext_old_dir (Nat.zero_le n)
      rwa [s.pt_zero, s.dir_zero] at this
    have hne := s.pt_ne_extra le_rfl (hR1.trans hR) (s.dir 1 + 1)
    have hP : (s.pt 1, s.dir 1 + 1) ∉ P := fun h => h2P ((s.faceNext_mem_iff _).1 (hb ▸ h))
    have t1 : faceNext (fingerEdge s R) (kept R (old n (s.pt n)), s.dir n) =
        fingerCorner s R (s.pt 1, s.dir 1 + 1) := by
      rw [fingerCorner_left s R le_rfl hR1 hR, faceNext, fingerEdge_kept, if_pos ⟨rfl, hR1⟩,
        add_sub_assoc]
      rfl
    have hmem : d ∈ faceOf (fingerEdge s R) (fingerCorner s R (s.pt 1, s.dir 1 + 1)) := by
      rw [mem_faceOf_comm hF, mem_faceOf_iff hF]
      rcases hd' with rfl | rfl
      exacts [⟨1, t1⟩, ⟨2, by simp [t1, faceNext_below_three s R hR (hR1.trans hR) le_rfl]⟩]
    rw [faceOf_eq_of_mem hF hmem]
    exact small_old s R hR hRP hsmall (hne _) (hne _) hP

end FloerTheory.BorderedUniqueness
