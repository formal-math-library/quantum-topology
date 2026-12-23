/-
Laws of the orientations of glued pairs of spaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Degree
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.DetGluing
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.PairUnits

/-!
# Laws of the orientations of glued pairs of spaces

Orientations of the pieces of a glued pair of spaces determine one of the pair.  This product is
natural and associative, it has units, and its factors can be exchanged up to sign.

## Main results

* `StatementNotions.OpenModuli.IsPairGluing.exists_isGlued`, `eq_of_isGlued`: existence and
  uniqueness.
* `StatementNotions.OpenModuli.IsPairGluing.isGlued_of_isPullback`, `isPullback_of_isGlued`: maps.
* `StatementNotions.OpenModuli.IsPairGluing.isGlued_assoc`, `isGlued_swap`, `isGlued_interchange`
* `StatementNotions.OpenModuli.IsPairGluing.isGlued_one_left_iff`, `isGlued_one_right_iff`: units.
-/

open AlgebraicTopology DetCohomology Function Module Set Topology

noncomputable section

namespace StatementNotions.OpenModuli

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {A : Set X}
  {B : Set Y} {C : Set Z}

namespace PairOrientation

theorem exists_toPair_eq [Nonempty (Res (relCoboundary A))] (o : PairOrientation A) :
    ∃ p : Orientation (relCoboundary A), p.toPair = o :=
  Orientation.exists_toPair_eq (Classical.arbitrary _) o

theorem isPullback_toPair_iff {f : C(X, Y)} {h : MapsTo f A B} (hf : (relRestrict f h).IsQuis)
    {o : Orientation (relCoboundary A)} {o' : Orientation (relCoboundary B)} :
    IsPullback f o.toPair o'.toPair ↔ o'.map hf = o :=
  ⟨fun ⟨_, h', e⟩ => Orientation.toPair_injective ((Orientation.pull_toPair h' hf o').symm.trans e),
    fun e => ⟨h, bijective_map_of_isQuis hf, (Orientation.pull_toPair _ hf o').trans
      (congrArg _ e)⟩⟩

theorem neg_neg (o : PairOrientation A) : - -o = o :=
  Subtype.ext (funext fun _ => funext fun _ => funext fun _ => funext fun _ => _root_.neg_neg _)

theorem IsPullback.neg {f : C(X, Y)} {o : PairOrientation A} {o' : PairOrientation B}
    (h : IsPullback f o o') : IsPullback f (-o) (-o') := by
  obtain ⟨h, hf, rfl⟩ := h
  exact ⟨h, hf, rfl⟩

theorem IsPullback.trans [Nonempty (Res (relCoboundary C))] {f : C(X, Y)} {g : C(Y, Z)}
    {o : PairOrientation A} {o' : PairOrientation B} {o'' : PairOrientation C}
    (h : IsPullback f o o') (h' : IsPullback g o' o'') : IsPullback (g.comp f) o o'' := by
  obtain ⟨h, hf, rfl⟩ := h
  obtain ⟨h', hg, rfl⟩ := h'
  obtain ⟨o'', rfl⟩ := o''.exists_toPair_eq
  have hf' := isQuis_of_bijective_map hf
  have hg' := isQuis_of_bijective_map hg
  rw [Orientation.pull_toPair hg hg', Orientation.pull_toPair hf hf', Orientation.map_map]
  exact (isPullback_toPair_iff (f := g.comp f) (h := h'.comp h) (hg'.comp hf')).2 rfl

theorem IsPullback.eq {f : C(X, Y)} {o p : PairOrientation A} {o' : PairOrientation B}
    (h : IsPullback f o o') (h' : IsPullback f p o') : o = p := by
  obtain ⟨_, _, rfl⟩ := h
  obtain ⟨_, _, rfl⟩ := h'
  rfl

theorem IsPullback.of_comp [Nonempty (Res (relCoboundary C))] {f : C(X, Y)} {g : C(Y, Z)}
    {k : C(X, Z)} {o : PairOrientation A} {o' : PairOrientation B} {o'' : PairOrientation C}
    (h : IsPullback k o o'') (h' : IsPullback g o' o'') (e : ∀ x, g (f x) = k x)
    (hf : MapsTo f A B) (bf : ∀ i < 2, Bijective (relativeCohomology.map ℤ ℤ i f hf)) :
    IsPullback f o o' := by
  obtain rfl : g.comp f = k := ContinuousMap.ext e
  exact ⟨hf, bf, (IsPullback.trans ⟨hf, bf, rfl⟩ h').eq h⟩

theorem isPullback_of_eq_id [Nonempty (Res (relCoboundary A))] {f : C(X, X)} (h : ∀ x, f x = x)
    (o : PairOrientation A) : IsPullback f o o := by
  obtain rfl : f = .id X := ContinuousMap.ext h
  obtain ⟨o, rfl⟩ := o.exists_toPair_eq
  have h : (relRestrict (.id X) (mapsTo_id A)).IsQuis := Square.isQuis_id _
  exact (isPullback_toPair_iff h).2 (Orientation.map_eq_self h rfl o)

theorem IsPullback.symm [Nonempty (Res (relCoboundary A))] [Nonempty (Res (relCoboundary B))]
    {f : C(X, Y)} {g : C(Y, X)} {o : PairOrientation A} {o' : PairOrientation B}
    (h : IsPullback f o o') (hg : MapsTo g B A)
    (bg : ∀ i < 2, Bijective (relativeCohomology.map ℤ ℤ i g hg)) (e : ∀ y, f (g y) = y) :
    IsPullback g o' o :=
  (isPullback_of_eq_id (f := .id Y) (fun _ => rfl) o').of_comp h e hg bg

/-- Pairs without cohomology have one standard orientation. -/
theorem IsOne.unique {o p : PairOrientation A} (ho : o.IsOne) (hp : p.IsOne) : o = p := by
  obtain ⟨b, c, hb⟩ := ho
  obtain ⟨b', c', hb'⟩ := hp
  refine ext_apply b c (hb.trans (hb'.symm.trans ?_))
  exact congrArg₂ (p.1 0 0) (Basis.eq_of_apply_eq fun i => i.elim0)
    (Basis.eq_of_apply_eq fun i => i.elim0)

theorem IsPullback.isOne_iff {f : C(X, Y)} {o : PairOrientation A} {o' : PairOrientation B}
    (h : IsPullback f o o') : o.IsOne ↔ o'.IsOne := by
  obtain ⟨h, hf, rfl⟩ := h
  refine ⟨fun ⟨b, c, e⟩ => ⟨_, _, e⟩, fun ⟨b, c, e⟩ =>
    ⟨b.map (LinearEquiv.ofBijective _ (hf 0 two_pos)),
      c.map (LinearEquiv.ofBijective _ (hf 1 one_lt_two)), Eq.trans ?_ e⟩⟩
  exact congrArg₂ (o'.1 0 0) (Basis.eq_of_apply_eq fun i => i.elim0)
    (Basis.eq_of_apply_eq fun i => i.elim0)

/-- A space has no cohomology relative to itself. -/
theorem isQuis_zeroApprox_of_forall_mem (h : ∀ x, x ∈ A) :
    (zeroApprox (relCoboundary A)).IsQuis :=
  isQuis_zeroApprox_iff.2 ⟨fun f g _ => Subtype.ext (funext fun x =>
    (f.2 x (h x)).trans (g.2 x (h x)).symm), fun c => ⟨0, Subtype.ext (funext fun _ =>
      funext fun _ => funext fun p => (sub_self (0 : ℤ)).trans (c.2.eq_zero p fun _ => h _).symm)⟩⟩

theorem exists_isOne (h : ∀ x, x ∈ A) : ∃ o : PairOrientation A, o.IsOne :=
  (Orientation.exists_isOne (isQuis_zeroApprox_of_forall_mem h)).imp' _ fun _ =>
    Orientation.isOne_toPair.2

end PairOrientation

/-- The map `f` identifies the pair of spaces `(X, A)` with `(Y, B)`. -/
structure IsPairIso (A : Set X) (B : Set Y) (f : X → Y) : Prop where
  isOpenEmbedding : IsOpenEmbedding f
  surjective : Surjective f
  mem_iff : ∀ x, x ∈ A ↔ f x ∈ B

namespace IsPairIso

variable {f : C(X, Y)} (h : IsPairIso A B f)

include h

theorem mapsTo : MapsTo f A B := fun x => (h.mem_iff x).1

theorem isQuis : (relRestrict f h.mapsTo).IsQuis :=
  isQuis_relRestrict h.isOpenEmbedding h.surjective h.mem_iff

theorem bijective : ∀ i < 2, Bijective (relativeCohomology.map ℤ ℤ i f h.mapsTo) :=
  bijective_map_of_isQuis h.isQuis

theorem eq_of_isPullback [Nonempty (Res (relCoboundary B))] {o : PairOrientation A}
    {p p' : PairOrientation B} (hp : PairOrientation.IsPullback f o p)
    (hp' : PairOrientation.IsPullback f o p') : p = p' := by
  obtain ⟨p, rfl⟩ := p.exists_toPair_eq
  obtain ⟨p', rfl⟩ := p'.exists_toPair_eq
  obtain ⟨_, hf, e⟩ := hp
  obtain ⟨_, _, rfl⟩ := hp'
  rw [Orientation.pull_toPair hf h.isQuis, Orientation.pull_toPair hf h.isQuis] at e
  rw [Orientation.map_injective h.isQuis (Orientation.toPair_injective e)]

end IsPairIso

open PairOrientation

namespace IsPairGluing

/-- A pair identified with a glued one is glued from the same pieces. -/
theorem comp_isPairIso {W : Type} [TopologicalSpace W] {D : Set W} {i : C(X, Z)} {j : C(Y, Z)}
    {f : C(Z, W)} (h : IsPairGluing A B C i j) (hf : IsPairIso C D f) :
    IsPairGluing A B D (f.comp i) (f.comp j) :=
  h.comp hf.isOpenEmbedding hf.surjective hf.mem_iff

variable [Nonempty (Res (relCoboundary A))] [Nonempty (Res (relCoboundary B))] {i : C(X, Z)}
  {j : C(Y, Z)} {a : PairOrientation A} {b : PairOrientation B} {c c' : PairOrientation C}

theorem exists_isGlued (h : IsPairGluing A B C i j) (a : PairOrientation A)
    (b : PairOrientation B) : ∃ c : PairOrientation C, IsGlued i j a b c := by
  obtain ⟨a, rfl⟩ := a.exists_toPair_eq
  obtain ⟨b, rfl⟩ := b.exists_toPair_eq
  obtain ⟨c, hc⟩ := Orientation.exists_isProduct h.isShortExact a b
  exact ⟨c.toPair, h.isGlued_toPair_iff.2 hc⟩

theorem nonempty_res (h : IsPairGluing A B C i j) : Nonempty (Res (relCoboundary C)) := by
  obtain ⟨ra⟩ := ‹Nonempty (Res (relCoboundary A))›
  obtain ⟨rb⟩ := ‹Nonempty (Res (relCoboundary B))›
  obtain ⟨R⟩ := Adapted.exists_adapted (a'' := rb.1) h.isShortExact ra.2
  exact ⟨R.approx, R.isQuis h.isShortExact ra.2 rb.2⟩

theorem eq_of_isGlued (h : IsPairGluing A B C i j) (hc : IsGlued i j a b c)
    (hc' : IsGlued i j a b c') : c = c' := by
  have := h.nonempty_res
  obtain ⟨a, rfl⟩ := a.exists_toPair_eq
  obtain ⟨b, rfl⟩ := b.exists_toPair_eq
  obtain ⟨c, rfl⟩ := c.exists_toPair_eq
  obtain ⟨c', rfl⟩ := c'.exists_toPair_eq
  rw [Orientation.eq_of_isProduct h.isShortExact (h.isGlued_toPair_iff.1 hc)
    (h.isGlued_toPair_iff.1 hc')]

theorem eulerChar_eq (h : IsPairGluing A B C i j) : eulerChar (relCoboundary C) =
    eulerChar (relCoboundary A) + eulerChar (relCoboundary B) := by
  obtain ⟨ra⟩ := ‹Nonempty (Res (relCoboundary A))›
  obtain ⟨rb⟩ := ‹Nonempty (Res (relCoboundary B))›
  obtain ⟨R⟩ := Adapted.exists_adapted (a'' := rb.1) h.isShortExact ra.2
  rw [eulerChar_eq_of_res ra, eulerChar_eq_of_res rb,
    eulerChar_eq_of_res ⟨R.approx, R.isQuis h.isShortExact ra.2 rb.2⟩]
  push_cast
  ring

section Map

variable {X' Y' Z' : Type} [TopologicalSpace X'] [TopologicalSpace Y'] [TopologicalSpace Z']
  {A' : Set X'} {B' : Set Y'} {C' : Set Z'} {i' : C(X', Z')} {j' : C(Y', Z')} {u : C(X', X)}
  {v : C(Y', Y)} {w : C(Z', Z)} {a' : PairOrientation A'} {b' : PairOrientation B'}
  {c' : PairOrientation C'}

/-- Pullbacks of glued orientations are glued. -/
theorem isGlued_of_isPullback (h : IsPairGluing A B C i j) (h' : IsPairGluing A' B' C' i' j')
    (hi : ∀ x, w (i' x) = i (u x)) (hj : ∀ y, w (j' y) = j (v y)) (hu : IsPullback u a' a)
    (hv : IsPullback v b' b) (hw : IsPullback w c' c) (H : IsGlued i j a b c) :
    IsGlued i' j' a' b' c' := by
  have := h.nonempty_res
  obtain ⟨hu, fu, rfl⟩ := hu
  obtain ⟨hv, fv, rfl⟩ := hv
  obtain ⟨hw, fw, rfl⟩ := hw
  obtain ⟨a, rfl⟩ := a.exists_toPair_eq
  obtain ⟨b, rfl⟩ := b.exists_toPair_eq
  obtain ⟨c, rfl⟩ := c.exists_toPair_eq
  have gu := isQuis_of_bijective_map fu
  have gv := isQuis_of_bijective_map fv
  have gw := isQuis_of_bijective_map fw
  rw [Orientation.pull_toPair fu gu, Orientation.pull_toPair fv gv, Orientation.pull_toPair fw gw,
    h'.isGlued_toPair_iff, h.isProduct_map_iff h' gu gv gw hi hj]
  exact h.isGlued_toPair_iff.1 H

/-- Maps of glued pairs that carry the orientations of the pieces carry those of the pairs. -/
theorem isPullback_of_isGlued [Nonempty (Res (relCoboundary A'))]
    [Nonempty (Res (relCoboundary B'))] (h : IsPairGluing A B C i j)
    (h' : IsPairGluing A' B' C' i' j') (hi : ∀ x, w (i' x) = i (u x)) (hj : ∀ y, w (j' y) = j (v y))
    {hw : MapsTo w C' C} (fw : ∀ k < 2, Bijective (relativeCohomology.map ℤ ℤ k w hw))
    (hu : IsPullback u a' a) (hv : IsPullback v b' b) (H : IsGlued i j a b c)
    (H' : IsGlued i' j' a' b' c') : IsPullback w c' c :=
  ⟨hw, fw, h'.eq_of_isGlued (h.isGlued_of_isPullback h' hi hj hu hv ⟨hw, fw, rfl⟩ H) H'⟩

end Map

section Assoc

variable {V W T : Type} [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace T] {D : Set V}
  {E : Set W} {F : Set T} {k : C(V, T)} {l : C(Z, T)} {p : C(Y, W)} {q : C(Z, W)} {m : C(W, T)}
  {i₁ : C(X, V)} {j₁ : C(Y, V)} {v : PairOrientation D} {w : PairOrientation E}
  {t : PairOrientation F} [Nonempty (Res (relCoboundary C))]

/-- The products of orientations of three pieces are associative. -/
theorem isGlued_assoc (h₁₂ : IsPairGluing A B D i₁ j₁) (h : IsPairGluing D C F k l)
    (h₂₃ : IsPairGluing B C E p q) (h' : IsPairGluing A E F (k.comp i₁) m)
    (hp : ∀ y, m (p y) = k (j₁ y)) (hq : ∀ z, m (q z) = l z) (hv : IsGlued i₁ j₁ a b v)
    (ht : IsGlued k l v c t) (hw : IsGlued p q b c w) : IsGlued (k.comp i₁) m a w t := by
  have := h₁₂.nonempty_res
  have := h₂₃.nonempty_res
  have := h.nonempty_res
  obtain ⟨a, rfl⟩ := a.exists_toPair_eq
  obtain ⟨b, rfl⟩ := b.exists_toPair_eq
  obtain ⟨c, rfl⟩ := c.exists_toPair_eq
  obtain ⟨v, rfl⟩ := v.exists_toPair_eq
  obtain ⟨w, rfl⟩ := w.exists_toPair_eq
  obtain ⟨t, rfl⟩ := t.exists_toPair_eq
  exact h'.isGlued_toPair_iff.2 (h₁₂.assoc h h₂₃ h' hp hq (h₁₂.isGlued_toPair_iff.1 hv)
    (h.isGlued_toPair_iff.1 ht) (h₂₃.isGlued_toPair_iff.1 hw))

end Assoc

section Exchange

omit [Nonempty (Res (relCoboundary A))] [Nonempty (Res (relCoboundary B))]

/-- The sign of an exchange. -/
theorem sign_smul_toLine (ra : Res (relCoboundary A)) (rb : Res (relCoboundary B))
    (c : Orientation (relCoboundary C)) :
    ((-1) ^ ((ra.1.cx.rk₀ + ra.1.cx.rk₁) * (rb.1.cx.rk₀ + rb.1.cx.rk₁)) : ℤ) • c.toLine =
      (if Even (eulerChar (relCoboundary A) * eulerChar (relCoboundary B)) then c
        else -c).toLine := by
  have h : Even (eulerChar (relCoboundary A) * eulerChar (relCoboundary B)) ↔
      Even ((ra.1.cx.rk₀ + ra.1.cx.rk₁) * (rb.1.cx.rk₀ + rb.1.cx.rk₁)) := by
    rw [eulerChar_eq_of_res ra, eulerChar_eq_of_res rb]
    simp only [Int.even_mul, Int.even_sub, Nat.even_mul, Nat.even_add, Int.even_coe_nat]
  split_ifs with hc
  · rw [(h.1 hc).neg_one_pow, one_smul]
  · rw [(Nat.not_even_iff_odd.1 (h.not.1 hc)).neg_one_pow, neg_one_smul, Orientation.toLine_neg]

end Exchange

section Swap

/-- The orientations of the summands of a disjoint union can be exchanged, up to sign. -/
theorem isGlued_swap (h : IsPairGluing A B C i j) (h' : IsPairGluing B A C j i)
    (H : IsGlued i j a b c) : IsGlued j i b a
      (if Even (eulerChar (relCoboundary A) * eulerChar (relCoboundary B)) then c else -c) := by
  have := h.nonempty_res
  obtain ⟨a, rfl⟩ := a.exists_toPair_eq
  obtain ⟨b, rfl⟩ := b.exists_toPair_eq
  obtain ⟨c, rfl⟩ := c.exists_toPair_eq
  obtain ⟨ra⟩ := a.nonempty_res
  obtain ⟨rb⟩ := b.nonempty_res
  rw [← Orientation.toPair_neg, ← apply_ite Orientation.toPair, h'.isGlued_toPair_iff,
    ← sign_smul_toLine ra rb]
  exact h.swap h' ra rb (h.isGlued_toPair_iff.1 H)

end Swap

section Interchange

variable {X' Y' Z' V W T : Type} [TopologicalSpace X'] [TopologicalSpace Y'] [TopologicalSpace Z']
  [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace T] {A' : Set X'} {B' : Set Y'}
  {C' : Set Z'} {D : Set V} {E : Set W} {F : Set T} {i' : C(X', Z')} {j' : C(Y', Z')} {k : C(Z, T)}
  {k' : C(Z', T)} {p : C(X, V)} {p' : C(X', V)} {q : C(Y, W)} {q' : C(Y', W)} {r : C(V, T)}
  {s : C(W, T)} {x : PairOrientation A} {x' : PairOrientation A'} {y : PairOrientation B}
  {y' : PairOrientation B'} {z : PairOrientation C} {z' : PairOrientation C'}
  {v : PairOrientation D} {w : PairOrientation E} {t : PairOrientation F}
  [Nonempty (Res (relCoboundary A'))]
  [Nonempty (Res (relCoboundary B'))]

/-- The products of the orientations of four pieces in two orders differ by the sign of the exchange
of the middle pieces. -/
theorem isGlued_interchange (h₁ : IsPairGluing C C' F k k') (h₂ : IsPairGluing B A C j i)
    (h₃ : IsPairGluing B' A' C' j' i') (h₄ : IsPairGluing E D F s r)
    (h₅ : IsPairGluing B B' E q q') (h₆ : IsPairGluing A A' D p p') (e₁ : ∀ x, r (p x) = k (i x))
    (e₂ : ∀ x, r (p' x) = k' (i' x)) (e₃ : ∀ y, s (q y) = k (j y))
    (e₄ : ∀ y, s (q' y) = k' (j' y)) (p₁ : IsGlued k k' z z' t) (p₂ : IsGlued j i y x z)
    (p₃ : IsGlued j' i' y' x' z') (p₅ : IsGlued q q' y y' w) (p₆ : IsGlued p p' x x' v) :
    IsGlued s r w v
      (if Even (eulerChar (relCoboundary B') * eulerChar (relCoboundary A)) then t else -t) := by
  have := h₂.nonempty_res
  have := h₃.nonempty_res
  have := h₅.nonempty_res
  have := h₆.nonempty_res
  have := h₁.nonempty_res
  obtain ⟨x, rfl⟩ := x.exists_toPair_eq
  obtain ⟨x', rfl⟩ := x'.exists_toPair_eq
  obtain ⟨y, rfl⟩ := y.exists_toPair_eq
  obtain ⟨y', rfl⟩ := y'.exists_toPair_eq
  obtain ⟨z, rfl⟩ := z.exists_toPair_eq
  obtain ⟨z', rfl⟩ := z'.exists_toPair_eq
  obtain ⟨v, rfl⟩ := v.exists_toPair_eq
  obtain ⟨w, rfl⟩ := w.exists_toPair_eq
  obtain ⟨t, rfl⟩ := t.exists_toPair_eq
  obtain ⟨ra⟩ := x.nonempty_res
  obtain ⟨rb⟩ := y'.nonempty_res
  obtain ⟨t', f₄⟩ := Orientation.exists_isProduct h₄.isShortExact w v
  have := h₁.interchange h₂ h₃ h₄ h₅ h₆ e₁ e₂ e₃ e₄ ra rb (h₁.isGlued_toPair_iff.1 p₁)
    (h₂.isGlued_toPair_iff.1 p₂) (h₃.isGlued_toPair_iff.1 p₃) f₄ (h₅.isGlued_toPair_iff.1 p₅)
    (h₆.isGlued_toPair_iff.1 p₆)
  rw [← Orientation.toPair_neg, ← apply_ite Orientation.toPair, h₄.isGlued_toPair_iff, mul_comm,
    ← sign_smul_toLine ra rb, ← this]
  exact f₄

end Interchange

section Units

/-- Acyclic first pieces with their standard orientation can be left out. -/
theorem isGlued_one_left_iff (h : IsPairGluing A B C i j) (ha : a.IsOne)
    (hj : (relRestrict j h.mapsTo_right).IsQuis) : IsGlued i j a b c ↔ IsPullback j b c := by
  have := h.nonempty_res
  obtain ⟨a, rfl⟩ := a.exists_toPair_eq
  obtain ⟨b, rfl⟩ := b.exists_toPair_eq
  obtain ⟨c, rfl⟩ := c.exists_toPair_eq
  rw [h.isGlued_toPair_iff, h.isProduct_one_left_iff (Orientation.isOne_toPair.1 ha) hj,
    isPullback_toPair_iff hj]

/-- Acyclic second pieces with their standard orientation can be left out. -/
theorem isGlued_one_right_iff (h : IsPairGluing A B C i j) (hb : b.IsOne) {hi : MapsTo i A C}
    (hi' : (relRestrict i hi).IsQuis) : IsGlued i j a b c ↔ IsPullback i a c := by
  have := h.nonempty_res
  obtain ⟨a, rfl⟩ := a.exists_toPair_eq
  obtain ⟨b, rfl⟩ := b.exists_toPair_eq
  obtain ⟨c, rfl⟩ := c.exists_toPair_eq
  rw [h.isGlued_toPair_iff, h.isProduct_one_right_iff (Orientation.isOne_toPair.1 hb) hi',
    isPullback_toPair_iff hi']

end Units

section Identified

variable {V W Q R T : Type} [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace Q]
  [TopologicalSpace R] [TopologicalSpace T] {D : Set V} {E : Set W} {F : Set T} {G : Set Q}
  {H : Set R} {v : PairOrientation D} {w : PairOrientation E} {t : PairOrientation F}
  {s : PairOrientation G} {o : PairOrientation H}

theorem isPullback_of_isGlued_comp (h : IsPairGluing A B C i j) {M : C(Z, R)}
    (hM : IsPairIso C H M) (hc : IsGlued i j a b c) (ho : IsGlued (M.comp i) (M.comp j) a b o) :
    IsPullback M c o :=
  (h.comp_isPairIso hM).isPullback_of_isGlued h (u := .id X) (v := .id Y) (fun _ => rfl)
    (fun _ => rfl) hM.bijective (isPullback_of_eq_id (fun _ => rfl) a)
      (isPullback_of_eq_id (fun _ => rfl) b) ho hc

theorem isGlued_comp (h : IsPairGluing A B C i j) {M : C(Z, R)} (hM : IsPairIso C H M)
    (hc : IsGlued i j a b c) (ho : IsPullback M c o) : IsGlued (M.comp i) (M.comp j) a b o := by
  have := (h.comp_isPairIso hM).nonempty_res
  obtain ⟨o', ho'⟩ := (h.comp_isPairIso hM).exists_isGlued a b
  rwa [hM.eq_of_isPullback ho (h.isPullback_of_isGlued_comp hM hc ho')]

/-- The two ways to glue three pieces, in pairs that are identified with a third one. -/
theorem isPullback_assoc_iff [Nonempty (Res (relCoboundary C))] {i₁ : C(X, V)} {j₁ : C(Y, V)}
    {k : C(V, T)} {l : C(Z, T)} {p : C(Y, W)} {q : C(Z, W)} {r : C(X, Q)} {m : C(W, Q)}
    {M : C(T, R)} {N : C(Q, R)} (h₁₂ : IsPairGluing A B D i₁ j₁) (h : IsPairGluing D C F k l)
    (h₂₃ : IsPairGluing B C E p q) (h' : IsPairGluing A E G r m) (hM : IsPairIso F H M)
    (hN : IsPairIso G H N) (e₁ : ∀ x, N (r x) = M (k (i₁ x))) (e₂ : ∀ y, N (m (p y)) = M (k (j₁ y)))
    (e₃ : ∀ z, N (m (q z)) = M (l z)) (hv : IsGlued i₁ j₁ a b v) (ht : IsGlued k l v c t)
    (hw : IsGlued p q b c w) (hs : IsGlued r m a w s) : IsPullback M t o ↔ IsPullback N s o := by
  have := h₁₂.nonempty_res
  have := h₂₃.nonempty_res
  have := (h'.comp_isPairIso hN).nonempty_res
  have key : ∀ {o : PairOrientation H}, IsPullback M t o → IsPullback N s o := fun {o} ho => by
    have h₁ := h'.comp_isPairIso hN
    have h₂ := h₁
    rw [show N.comp r = (M.comp k).comp i₁ from ContinuousMap.ext e₁] at h₂
    refine h'.isPullback_of_isGlued_comp hN hs ?_
    rw [show N.comp r = (M.comp k).comp i₁ from ContinuousMap.ext e₁]
    exact h₁₂.isGlued_assoc (h.comp_isPairIso hM) h₂₃ h₂ e₂ e₃ hv (h.isGlued_comp hM ht ho) hw
  refine ⟨key, fun ho => ?_⟩
  obtain ⟨o', ho'⟩ := (h.comp_isPairIso hM).exists_isGlued v c
  have ho'' := h.isPullback_of_isGlued_comp hM ht ho'
  rwa [hN.eq_of_isPullback ho (key ho'')]

/-- The two orders of the summands of a disjoint union, in pairs that are identified with a third
one. -/
theorem isPullback_swap {i' : C(X, V)} {j' : C(Y, V)} {M : C(Z, R)} {N : C(V, R)}
    (h : IsPairGluing A B C i j) (h' : IsPairGluing B A D j' i') (hM : IsPairIso C H M)
    (hN : IsPairIso D H N) (e₁ : ∀ y, N (j' y) = M (j y)) (e₂ : ∀ x, N (i' x) = M (i x))
    (hc : IsGlued i j a b c) (hv : IsGlued j' i' b a v) (ho : IsPullback M c o) : IsPullback N v
      (if Even (eulerChar (relCoboundary A) * eulerChar (relCoboundary B)) then o else -o) := by
  refine h'.isPullback_of_isGlued_comp hN hv ?_
  have h₁ := h'.comp_isPairIso hN
  rw [show N.comp j' = M.comp j from ContinuousMap.ext e₁,
    show N.comp i' = M.comp i from ContinuousMap.ext e₂] at h₁ ⊢
  exact (h.comp_isPairIso hM).isGlued_swap h₁ (h.isGlued_comp hM hc ho)

end Identified

end IsPairGluing

end StatementNotions.OpenModuli
