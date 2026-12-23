/-
The algebra of a pointed matched circle is acyclic modulo the diagrams without locked strands.
-/
import Canon.BorderedFloer.BorderedAlgebra
import Canon.Lemmas.FurtherProofs.BorderedSlides.Generation.Locked

/-!
# Locked strands do not matter

Combinations of diagrams without locked strands form a subcomplex of `A(Z)`, and the quotient is
acyclic.  The strand at the exit of the covered points and the last strand below it are both
locked; the diagrams in which they cross and those in which they do not cancel in pairs.

## Main definition and result

* `FurtherProofs.Generation.IsFree a`: no diagram of `a` has a locked moving strand.
* `FurtherProofs.Generation.exists_isFree_sub_differential`: if `d a` is free, then so is
  `a - d a'` for some `a'`.
-/

namespace FurtherProofs.Generation

open BorderedFloer Strand Finset PointedMatchedCircle MatchedAlgebra

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- No diagram of the element has a locked moving strand. -/
def IsFree (a : MatchedAlgebra Z) : Prop :=
  ∀ f, a.toStrands f ≠ 0 → covered Z f = ∅

/-- Below the exit there is a last strand, and it is locked. -/
theorem IsExit.exists_isLastBelow {f : Strand (4 * k)} {x : Fin (4 * k)}
    (hx : IsExit Z (covered Z f) x) :
    ∃ p, IsLastBelow f x p ∧ Z.matching p ∈ locked Z f := by
  obtain ⟨i, j, hij, hi, hix, hxj⟩ := mem_covered.1 hx.1
  obtain ⟨p, hp, hip⟩ := Generation.exists_isLastBelow hix hij hxj
  refine ⟨p, hp, ?_⟩
  rcases hip.eq_or_lt with rfl | hlt
  · exact hi
  · exact (isKept_locked Z f).2 i j hij hi p hlt (hp.1.le.trans hxj)

/-- There is one last strand below a point at most. -/
theorem IsLastBelow.unique {n : ℕ} {f : Strand n} {x p q : Fin n} (hp : IsLastBelow f x p)
    (hq : IsLastBelow f x q) : p = q := by
  obtain ⟨hpx, ⟨b, hb, hxb⟩, hp'⟩ := hp
  obtain ⟨hqx, ⟨c, hc, hxc⟩, hq'⟩ := hq
  refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
  · exact (hq' p h hpx b hb).not_ge hxb
  · exact (hp' q h hqx c hc).not_ge hxc

/-- The coefficients of the differential, one term left. -/
theorem differential_apply_eq {a : MatchedAlgebra Z} {f h : Strand (4 * k)}
    {σ : Fin (4 * k) × Fin (4 * k)} (hσ : σ ∈ inversions f.value)
    (hf : (fun m => f.1 (Equiv.swap σ.1 σ.2 m)) = h.1) (hinv : h.inv + 1 = f.inv)
    (hother : ∀ g τ, τ ∈ inversions g.value → (fun m => g.1 (Equiv.swap τ.1 τ.2 m)) = h.1 →
      h.inv + 1 = g.inv → a.toStrands g ≠ 0 → τ = σ) :
    (differential a).toStrands h = a.toStrands f := by
  change StrandsAlgebra.differential a.toStrands h = _
  have hfg : ∀ g : Strand (4 * k), (fun m => g.1 (Equiv.swap σ.1 σ.2 m)) = h.1 → g = f :=
    fun g hg => Strand.ext fun m => by
      have := congrFun (hg.trans hf.symm) (Equiv.swap σ.1 σ.2 m)
      simpa using this
  rw [StrandsAlgebra.differential_apply, Finset.sum_eq_single f, Finset.sum_eq_single σ]
  · exact if_pos ⟨hf, hinv⟩
  · intro τ hτ hne
    split_ifs with hc
    · by_contra h0
      exact hne (hother f τ hτ hc.1 hc.2 h0)
    · rfl
  · exact fun h0 => absurd hσ h0
  · intro g _ hne
    refine Finset.sum_eq_zero fun τ hτ => ?_
    split_ifs with hc
    · by_contra h0
      obtain rfl := hother g τ hτ hc.1 hc.2 h0
      exact hne (hfg g hc.1)
    · rfl
  · simp

/-- A coefficient of the differential that is not zero comes from a diagram. -/
theorem exists_of_differential_ne_zero {a : MatchedAlgebra Z} {h : Strand (4 * k)}
    (h0 : (differential a).toStrands h ≠ 0) : ∃ f σ, σ ∈ inversions f.value ∧
      (fun m => f.1 (Equiv.swap σ.1 σ.2 m)) = h.1 ∧ h.inv + 1 = f.inv ∧ a.toStrands f ≠ 0 := by
  change StrandsAlgebra.differential a.toStrands h ≠ 0 at h0
  rw [StrandsAlgebra.differential_apply] at h0
  obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  obtain ⟨σ, hσ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  rw [ne_eq, ite_eq_right_iff, Classical.not_imp] at hne
  exact ⟨f, σ, hσ, hne.1.1, hne.1.2, hne.2⟩

/-- The differential of a free element is free. -/
theorem IsFree.differential {a : MatchedAlgebra Z} (ha : IsFree a) :
    IsFree (MatchedAlgebra.differential a) := fun h h0 => by
  obtain ⟨f, σ, hσ, hf, -, hne⟩ := exists_of_differential_ne_zero h0
  exact Finset.subset_empty.1
    (ha f hne ▸ covered_subset ((isMatched a).1 f hne) hσ hf)

variable (Z) in
/-- The strands from the exit `x` and from the last point `p` below it do not cross; the lower one
ends at `t`. -/
def IsUncrossed (h : Strand (4 * k)) (x p t : Fin (4 * k)) : Prop :=
  IsExit Z (covered Z h) x ∧ IsLastBelow h x p ∧ h.1 p = some t ∧ ∃ t', h.1 x = some t' ∧ t < t'

/-- **An element is free if its differential is free** and it has no diagram in which the two
strands at the exit do not cross. -/
theorem isFree_of_forall_isUncrossed {b : MatchedAlgebra Z} (hb : IsFree (differential b))
    (h0 : ∀ h x p t, IsUncrossed Z h x p t → b.toStrands h = 0) : IsFree b := by
  classical
  by_contra hno
  simp only [IsFree, not_forall] at hno
  obtain ⟨e, he, hne⟩ := hno
  obtain ⟨f₀, hf₀, hmax₀⟩ := Finset.exists_max_image (univ.filter fun f => b.toStrands f ≠ 0)
    (fun f => (covered Z f).card) ⟨e, mem_filter.2 ⟨mem_univ e, he⟩⟩
  have hf₀' := (mem_filter.1 hf₀).2
  have hS : (covered Z f₀).Nonempty := Finset.card_pos.1 <| lt_of_lt_of_le
    (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne))
    (hmax₀ e (mem_filter.2 ⟨mem_univ e, he⟩))
  obtain ⟨x, hx⟩ := exists_isExit hS
  obtain ⟨f₁, hs₁, hm₁, hi₁, hx₁⟩ := hx.exists_section ((isMatched b).1 f₀ hf₀')
  obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image
    (univ.filter fun f => b.toStrands f ≠ 0 ∧ covered Z f = covered Z f₀ ∧ x ∈ f.source)
    (fun f => (f.1 x).getD x) ⟨f₁, mem_filter.2 ⟨mem_univ f₁, by
      rwa [apply_eq_apply b hs₁ ((isMatched b).1 f₀ hf₀') hm₁ hi₁], covered_congr hm₁ hi₁, hx₁⟩⟩
  obtain ⟨-, hbf, hcov, hxf⟩ := mem_filter.1 hf
  obtain ⟨t, ht⟩ := mem_source.1 hxf
  rw [← hcov] at hx hS
  obtain ⟨p, hp, hpl⟩ := hx.exists_isLastBelow
  obtain ⟨hpx, ⟨c, hc, hxc⟩, hlast⟩ := id hp
  have hsec := (isMatched b).1 f hbf
  rcases lt_trichotomy t c with hlt | rfl | hlt
  · -- undo the crossing
    have hσ : (p, x) ∈ inversions f.value :=
      mem_inversions.2 ⟨hpx, by simp [value, ht], by simpa [value, ht, hc] using hlt⟩
    set h := f.smooth (p, x) hσ
    have hh : (fun m => f.1 (Equiv.swap p x m)) = h.1 := rfl
    have h₁ : h.1 p = some t := by rw [← hh]; simpa using ht
    have h₂ : h.1 x = some c := by rw [← hh]; simpa using hc
    obtain ⟨-, -, -, -, -, -, -, -, -, hother⟩ := smooth_values hσ hh
    have hph : IsLastBelow h x p := ⟨hpx, ⟨t, h₁, f.le ht⟩, fun q hq hqx b hb =>
      hlast q hq hqx b ((hother q hq.ne' hqx.ne).symm.trans hb)⟩
    obtain ⟨f', -, hf', hinv, -⟩ := hph.exists_raise h₁ h₂ hlt
    obtain rfl : f' = f := Strand.ext fun m => by
      have := congrFun (hf'.trans hh.symm) (Equiv.swap p x m)
      simpa using this
    have hd : (differential b).toStrands h = b.toStrands f' := by
      refine differential_apply_eq hσ hh hinv fun g τ hτ hg hginv hgb => ?_
      refine (hph.eq_or_lt h₁ h₂ hlt hτ hg hginv).resolve_right ?_
      rintro ⟨t', ht', htt'⟩
      have hsub := covered_subset ((isMatched b).1 g hgb) hτ hg
      rw [covered_eq hsec hσ hh hpl, hcov] at hsub
      have hcg : covered Z g = covered Z f₀ :=
        (Finset.eq_of_subset_of_card_le hsub (hmax₀ g (mem_filter.2 ⟨mem_univ g, hgb⟩))).symm
      have := hmax g (mem_filter.2 ⟨mem_univ g, hgb, hcg, mem_source.2 ⟨t', ht'⟩⟩)
      simp only [ht, ht', Option.getD_some] at this
      exact this.not_gt htt'
    have := hb h (hd ▸ hbf)
    rw [covered_eq hsec hσ hh hpl] at this
    exact hS.ne_empty this
  · exact hpx.ne (f.inj hc ht)
  · exact hbf (h0 f x p c ⟨hx, hp, hc, t, ht, hlt⟩)

/-- Equivalent sections have the same value where both start. -/
theorem apply_eq_of_moving_eq {n : ℕ} {f g : Strand n} (hm : f.moving = g.moving) {x : Fin n}
    (hf : x ∈ f.source) (hg : x ∈ g.source) : f.1 x = g.1 x := by
  rcases apply_eq_self_or_mem_moving hf with h | ⟨j, hj⟩
  · rcases apply_eq_self_or_mem_moving hg with h' | ⟨j, hj⟩
    · exact h.trans h'.symm
    · exact (mem_moving.1 (hm ▸ hj)).1.trans (mem_moving.1 hj).1.symm
  · exact (mem_moving.1 hj).1.trans (mem_moving.1 (hm ▸ hj)).1.symm

/-- **An element whose differential has a given diagram as leading term**, among those in which
the two strands at the exit do not cross. -/
theorem IsUncrossed.exists_eliminator {h₀ : Strand (4 * k)} {x₀ p₀ t₀ : Fin (4 * k)}
    (hu₀ : IsUncrossed Z h₀ x₀ p₀ t₀) (hs₀ : Z.IsSection h₀) :
    ∃ e : MatchedAlgebra Z, (differential e).toStrands h₀ = 1 ∧
      ∀ h x p t, IsUncrossed Z h x p t → (differential e).toStrands h ≠ 0 →
        (covered Z h).card < (covered Z h₀).card ∨ (covered Z h).card = (covered Z h₀).card ∧
          (t < t₀ ∨ t = t₀ ∧ h.moving = h₀.moving ∧
            h.source.image Z.matching = h₀.source.image Z.matching) := by
  classical
  obtain ⟨hx₀, hp₀, h₁, t₀', h₂, hlt₀⟩ := hu₀
  obtain ⟨f, hσ, hf, hinv, hsf, htf, hfx, hfp⟩ := hp₀.exists_raise h₁ h₂ hlt₀
  have hsec : Z.IsSection f := (isSection_iff hσ hf).1 hs₀
  have hcov : covered Z h₀ = covered Z f := by
    obtain ⟨q, hq, hql⟩ := hx₀.exists_isLastBelow
    obtain rfl := hp₀.unique hq
    exact covered_eq hsec hσ hf (((isKept_locked Z h₀).of_smooth hσ hf).subset_locked hql)
  set e : MatchedAlgebra Z := idempotent Z (f.source.image Z.matching) * chordElement Z f.moving
  have he : ∀ g, e.toStrands g = if g.source.image Z.matching = f.source.image Z.matching then
      (if Z.IsSection g ∧ g.moving = f.moving then 1 else 0) else 0 := fun g =>
    idempotent_mul_apply _ _ g
  have he' : ∀ g, e.toStrands g ≠ 0 → Z.IsSection g ∧ g.moving = f.moving ∧
      g.source.image Z.matching = f.source.image Z.matching := fun g hg => by
    rw [he] at hg
    split_ifs at hg with a b
    · exact ⟨b.1, b.2, a⟩
    · exact absurd rfl hg
    · exact absurd rfl hg
  refine ⟨e, ?_, fun h x p t hu hne => ?_⟩
  · rw [differential_apply_eq hσ hf hinv fun g τ hτ hg hginv hge => ?_]
    · rw [he, if_pos rfl, if_pos ⟨hsec, rfl⟩]
    · refine (hp₀.eq_or_lt h₁ h₂ hlt₀ hτ hg hginv).resolve_right ?_
      rintro ⟨t', ht', hlt⟩
      have := apply_eq_of_moving_eq (he' g hge).2.1 (mem_source.2 ⟨t', ht'⟩)
        (mem_source.2 ⟨t₀, hfx⟩)
      rw [ht', hfx] at this
      exact hlt.ne' (Option.some.inj this)
  · obtain ⟨g, τ, hτ, hg, hginv, hge⟩ := exists_of_differential_ne_zero hne
    obtain ⟨hgs, hgm, hgi⟩ := he' g hge
    have hsub := covered_subset hgs hτ hg
    rw [covered_congr hgm hgi, ← hcov] at hsub
    rcases (Finset.card_le_card hsub).lt_or_eq with hlt | heq
    · exact .inl hlt
    refine .inr ⟨heq, ?_⟩
    have hS : covered Z h = covered Z h₀ := Finset.eq_of_subset_of_card_le hsub heq.ge
    obtain ⟨hx, hp, g₁, t', g₂, hlt⟩ := hu
    rw [hS] at hx
    obtain rfl := hx.unique hx₀
    have hxg : x ∈ g.source := by
      rw [← (source_target_eq hτ hg).1]
      exact mem_source.2 ⟨t', g₂⟩
    have hgx : g.1 x = some t₀ :=
      (apply_eq_of_moving_eq hgm hxg (mem_source.2 ⟨t₀, hfx⟩)).trans hfx
    rcases hp.eq_or_lt g₁ g₂ hlt hτ hg hginv with rfl | ⟨t'', ht'', hlt''⟩
    · obtain ⟨m₁, m₂, e₁, e₂, e₃, e₄, -, -, -, hother⟩ := smooth_values hτ hg
      obtain ⟨-, -, -, -, -, -, -, -, -, hother₀⟩ := smooth_values hσ hf
      obtain rfl := Option.some.inj (g₁.symm.trans e₃)
      obtain rfl := Option.some.inj (g₂.symm.trans e₄)
      obtain rfl := Option.some.inj (e₂.symm.trans hgx)
      have hmov : ∀ i j, i ≠ j → (g.1 i = some j ↔ f.1 i = some j) := fun i j hij => by
        simpa [mem_moving, hij] using congrArg (fun S => (i, j) ∈ S) hgm
      have hxt' : x ≤ t := by
        obtain ⟨b, hb, hxb⟩ := hp.2.1
        exact Option.some.inj (hb.symm.trans g₁) ▸ hxb
      have hfp' : f.1 p = some t' := (hmov p t' (hp.1.trans_le (hxt'.trans hlt.le)).ne).1 e₁
      obtain rfl : p = p₀ := by
        refine le_antisymm (not_lt.1 fun hlt' => ?_) (not_lt.1 fun hlt' => ?_)
        · exact (hp₀.2.2 p hlt' hp.1 t' ((hother₀ p hlt'.ne' hp.1.ne).trans hfp')).not_ge
            (hxt'.trans hlt.le)
        · refine (hp.2.2 p₀ hlt' hp₀.1 t₀' ((hother p₀ hlt'.ne' hp₀.1.ne).trans ?_)).not_ge
            (hxt'.trans hlt₀.le)
          exact (hmov p₀ t₀' (hp₀.1.trans_le (hxt'.trans hlt₀.le)).ne).2 hfp
      obtain rfl := Option.some.inj (hfp.symm.trans hfp')
      refine .inr ⟨rfl, ?_, by rw [(source_target_eq hτ hg).1, hgi, hsf]⟩
      ext ⟨i, j⟩
      rw [mem_moving, mem_moving]
      refine and_congr_left fun hij => ?_
      by_cases hi : i = p
      · rw [hi, g₁, h₁]
      by_cases hi' : i = x
      · rw [hi', g₂, h₂]
      · rw [hother i hi hi', hother₀ i hi hi']
        exact hmov i j hij
    · exact .inl (Option.some.inj (ht''.symm.trans hgx) ▸ hlt'')

/-- The diagrams in which the two strands at the exit do not cross are eliminated. -/
theorem exists_forall_isUncrossed (a : MatchedAlgebra Z) : ∃ a' : MatchedAlgebra Z,
    ∀ h x p t, IsUncrossed Z h x p t → (a - differential a').toStrands h = 0 := by
  classical
  let key : Strand (4 * k) → Fin (4 * k) → ℕ := fun h t => (covered Z h).card * (4 * k) + t
  have hkey : ∀ h h' t t', (covered Z h).card < (covered Z h').card → key h t < key h' t' := by
    intro h h' t t' hlt
    have := Nat.mul_le_mul_right (4 * k) (Nat.succ_le_of_lt hlt)
    have := t.2
    simp only [key, Nat.succ_mul] at *
    omega
  suffices H : ∀ N (a : MatchedAlgebra Z), (∀ h x p t, IsUncrossed Z h x p t →
      a.toStrands h ≠ 0 → key h t < N) → ∃ a' : MatchedAlgebra Z,
        ∀ h x p t, IsUncrossed Z h x p t → (a - differential a').toStrands h = 0 by
    refine H (4 * k * (4 * k) + 4 * k) a fun h x p t _ _ => ?_
    have := Nat.mul_le_mul_right (4 * k) ((covered Z h).card_le_univ.trans_eq (Fintype.card_fin _))
    have := t.2
    simp only [key]
    omega
  intro N
  induction N with
  | zero =>
    refine fun a ha => ⟨0, fun h x p t hu => ?_⟩
    rw [map_zero, sub_zero]
    by_contra h0
    exact Nat.not_lt_zero _ (ha h x p t hu h0)
  | succ N ih =>
    intro a ha
    generalize hc : (univ.filter fun h => a.toStrands h ≠ 0 ∧
      ∃ x p t, IsUncrossed Z h x p t ∧ key h t = N).card = c
    induction c using Nat.strong_induction_on generalizing a with
    | _ c ihc =>
      by_cases hN : ∀ h x p t, IsUncrossed Z h x p t → a.toStrands h ≠ 0 → key h t ≠ N
      · exact ih a fun h x p t hu h0 =>
          lt_of_le_of_ne (Nat.lt_succ_iff.1 (ha h x p t hu h0)) (hN h x p t hu h0)
      push Not at hN
      obtain ⟨h₀, x₀, p₀, t₀, hu₀, h0, hk⟩ := hN
      have hs₀ := (isMatched a).1 h₀ h0
      obtain ⟨e, he₀, he⟩ := hu₀.exists_eliminator hs₀
      have hsub : ∀ h, (a - differential e).toStrands h = a.toStrands h -
        (differential e).toStrands h := fun h => rfl
      have hz : (a - differential e).toStrands h₀ = 0 := by
        have h1 : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
        rw [hsub, he₀, h1 _ h0, sub_self]
      have hle : ∀ h x p t, IsUncrossed Z h x p t → (differential e).toStrands h ≠ 0 →
          key h t < N ∨ key h t = N ∧ (a - differential e).toStrands h = 0 := by
        intro h x p t hu hne
        rcases he h x p t hu hne with hlt | ⟨heq, hlt | ⟨rfl, hm, hi⟩⟩
        · exact .inl (hk ▸ hkey h h₀ t t₀ hlt)
        · refine .inl (hk ▸ ?_)
          simp only [key, heq]
          exact Nat.add_lt_add_left hlt _
        · refine .inr ⟨by rw [← hk]; simp only [key, heq], ?_⟩
          rw [apply_eq_apply _ ((isMatched _).1 h hne) hs₀ hm hi, hz]
      have hlt : (univ.filter fun h => (a - differential e).toStrands h ≠ 0 ∧
          ∃ x p t, IsUncrossed Z h x p t ∧ key h t = N).card < c := by
        rw [← hc]
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun h hh => ?_).2 ⟨h₀, ?_, ?_⟩)
        · obtain ⟨-, hne, x, p, t, hu, hkN⟩ := mem_filter.1 hh
          refine mem_filter.2 ⟨mem_univ h, fun h0 => ?_, x, p, t, hu, hkN⟩
          have hd : (differential e).toStrands h ≠ 0 := fun h0' =>
            hne (by rw [hsub, h0, h0', sub_zero])
          rcases hle h x p t hu hd with hlt | ⟨-, h0'⟩
          · exact hlt.ne hkN
          · exact hne h0'
        · exact mem_filter.2 ⟨mem_univ _, h0, x₀, p₀, t₀, hu₀, hk⟩
        · exact fun hh => (mem_filter.1 hh).2.1 hz
      obtain ⟨a', ha'⟩ := ihc _ hlt (a - differential e) (fun h x p t hu hne => by
        by_cases hd : (differential e).toStrands h = 0
        · exact ha h x p t hu fun h0 => hne (by rw [hsub, h0, hd, sub_zero])
        · rcases hle h x p t hu hd with hlt | ⟨hkN, -⟩
          · exact hlt.trans (Nat.lt_succ_self N)
          · exact hkN ▸ Nat.lt_succ_self _) rfl
      refine ⟨e + a', fun h x p t hu => ?_⟩
      rw [map_add, ← sub_sub]
      exact ha' h x p t hu

/-- **The algebra of a pointed matched circle is acyclic modulo the free elements.** -/
theorem exists_isFree_sub_differential {a : MatchedAlgebra Z} (ha : IsFree (differential a)) :
    ∃ a' : MatchedAlgebra Z, IsFree (a - differential a') := by
  obtain ⟨a', ha'⟩ := exists_forall_isUncrossed a
  refine ⟨a', isFree_of_forall_isUncrossed ?_ ha'⟩
  rwa [map_sub, differential_differential, sub_zero]

end FurtherProofs.Generation
