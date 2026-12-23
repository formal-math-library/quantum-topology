import Canon.Lemmas.GarsideBaxter.Garside.HorizontalSplit

/-!
# Completed germs

A germ with a horizontal splitting is completed by the product of the doubled components: the two
are glued along the elements of constant degree, which are the horizontal elements and their
complements. The result is a germ, graded by a multiple of the length of the original one.

* `GarsideBaxter.PreGerm.Horizontal.Glued`, `GarsideBaxter.PreGerm.Horizontal.ofFactor`: the
  carrier and the inclusion of the factored part.
* `GarsideBaxter.PreGerm.Horizontal.gluedGerm`: the germ.
* `GarsideBaxter.PreGerm.Horizontal.gluedMul_inl_iff`: products of two old elements are old.
* `GarsideBaxter.PreGerm.Horizontal.gluedMul_ofFactor_iff`: products in the factored part.
-/

namespace GarsideBaxter

namespace PreGerm

namespace Horizontal

variable {P : Type*} {G : PreGerm P} {ι : Type*}

/-- An element of the product of the doubled components with constant degree. -/
def IsDiag {H : G.Horizontal ι} (f : H.Factor) : Prop := ∀ i j, f.1 i = f.1 j

variable (H : G.Horizontal ι)

/-- The carrier of the completed germ. -/
abbrev Glued := P ⊕ {f : H.Factor // ¬IsDiag f}

open scoped Classical in
/-- The old element that an element of constant degree stands for. -/
noncomputable def diagValue (f : H.Factor) : P :=
  if ∀ i, f.1 i = false then (f.2 : P) else G.lc (f.2 : P)

open scoped Classical in
/-- The inclusion of the factored part. -/
noncomputable def ofFactor (f : H.Factor) : H.Glued :=
  if h : IsDiag f then Sum.inl (H.diagValue f) else Sum.inr ⟨f, h⟩

variable {H} [Nonempty ι]

omit [Nonempty ι] in
/-- An element of constant degree zero is horizontal. -/
theorem ofFactor_false (a : H.carrier) : H.ofFactor (fun _ => false, a) = Sum.inl (a : P) := by
  rw [ofFactor, dif_pos (show IsDiag ((fun _ => false, a) : H.Factor) from fun _ _ => rfl),
    diagValue, if_pos fun _ => rfl]

/-- An element of constant degree one is the complement of a horizontal one. -/
theorem ofFactor_true (a : H.carrier) :
    H.ofFactor (fun _ => true, a) = Sum.inl (G.lc (a : P)) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [ofFactor, dif_pos (show IsDiag ((fun _ => true, a) : H.Factor) from fun _ _ => rfl),
    diagValue, if_neg fun h => absurd (h i) (by simp)]

omit [Nonempty ι] in
/-- An element of non-constant degree is new. -/
theorem ofFactor_of_not_isDiag {f : H.Factor} (h : ¬IsDiag f) :
    H.ofFactor f = Sum.inr ⟨f, h⟩ := by
  rw [ofFactor, dif_neg h]

omit [Nonempty ι] in
/-- Horizontal elements are no complements of horizontal elements. -/
theorem lc_ne {a b : P} (ha : a ∈ H.carrier) (hb : b ∈ H.carrier) : G.lc a ≠ b := fun h =>
  H.rc_not_mem hb (by rw [← h, rc_lc]; exact ha)

/-- The factored elements that are old. -/
theorem ofFactor_eq_inl {f : H.Factor} {x : P} : H.ofFactor f = Sum.inl x ↔
    (f.1 = (fun _ => false) ∧ (f.2 : P) = x) ∨ (f.1 = (fun _ => true) ∧ G.lc (f.2 : P) = x) := by
  constructor
  · intro h
    by_cases hd : IsDiag f
    · obtain ⟨i⟩ := ‹Nonempty ι›
      obtain ⟨σ, a⟩ := f
      have hσ : σ = fun _ => σ i := funext fun j => hd j i
      cases hi : σ i <;> rw [hi] at hσ <;> subst hσ
      · exact Or.inl ⟨rfl, Sum.inl_injective ((ofFactor_false a).symm.trans h)⟩
      · exact Or.inr ⟨rfl, Sum.inl_injective ((ofFactor_true a).symm.trans h)⟩
    · rw [ofFactor_of_not_isDiag hd] at h
      exact absurd h Sum.inr_ne_inl
  · obtain ⟨σ, a⟩ := f
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ofFactor_false a
    · exact ofFactor_true a

/-- The inclusion of the factored part is injective. -/
theorem ofFactor_injective : Function.Injective H.ofFactor := by
  intro f g h
  by_cases hf : IsDiag f
  · have hf' : H.ofFactor f = Sum.inl (H.diagValue f) := by rw [ofFactor, dif_pos hf]
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := ofFactor_eq_inl.1 hf' <;>
      obtain ⟨h1', h2'⟩ | ⟨h1', h2'⟩ := ofFactor_eq_inl.1 (h.symm.trans hf')
    · exact Prod.ext (h1.trans h1'.symm) (Subtype.ext (h2.trans h2'.symm))
    · exact absurd (h2'.trans h2.symm) (lc_ne g.2.2 f.2.2)
    · exact absurd (h2.trans h2'.symm) (lc_ne f.2.2 g.2.2)
    · refine Prod.ext (h1.trans h1'.symm) (Subtype.ext ?_)
      rw [← rc_lc (f.2 : P), h2, ← h2', rc_lc]
  · by_cases hg : IsDiag g
    · rw [ofFactor_of_not_isDiag hf, ofFactor, dif_pos hg] at h
      exact absurd h Sum.inr_ne_inl
    · rw [ofFactor_of_not_isDiag hf, ofFactor_of_not_isDiag hg] at h
      exact congrArg Subtype.val (Sum.inr_injective h)

/-- An old element is factored when it is horizontal or the complement of a horizontal one. -/
theorem inl_mem_range_ofFactor {x : P} :
    Sum.inl x ∈ Set.range H.ofFactor ↔ x ∈ H.carrier ∨ G.rc x ∈ H.carrier := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨-, h⟩ | ⟨-, h⟩ := ofFactor_eq_inl.1 hf
    · exact Or.inl (h ▸ f.2.2)
    · exact Or.inr (by rw [← h, rc_lc]; exact f.2.2)
  · rintro (h | h)
    · exact ⟨(fun _ => false, ⟨x, h⟩), ofFactor_false _⟩
    · exact ⟨(fun _ => true, ⟨G.rc x, h⟩), by rw [ofFactor_true, lc_rc]⟩

omit [Nonempty ι] in
/-- Products of elements of constant degree, read in the old germ. -/
theorem fMul_const_iff {a b c : H.carrier} :
    (H.FMul (fun _ => false, a) (fun _ => false, b) (fun _ => false, c) ↔
      G.IsMul (a : P) b c) ∧
    (H.FMul (fun _ => false, a) (fun _ => true, b) (fun _ => true, c) ↔
      G.IsMul (a : P) (G.lc b) (G.lc c)) ∧
    (H.FMul (fun _ => true, a) (fun _ => false, b) (fun _ => true, c) ↔
      G.IsMul (G.lc (a : P)) b (G.lc c)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [FMul, coord, DMul, true_and]
  · exact (H.mul_iff a.2 b.2 c.2).symm
  · simp_rw [← H.conj_comp _ a.2]
    rw [← H.mul_iff c.2 (H.conj_mem_iff.2 a.2) b.2]
    constructor
    · intro h
      obtain ⟨y, hy, h'⟩ := G.assoc.2 ⟨_, h, G.lc_mul b⟩
      have hr : G.rc (a : P) = G.lc (G.conj (a : P)) := by rw [PreGerm.conj, lc_rc]
      rw [← lc_eq h', ← hr] at hy
      obtain ⟨z, hz, h''⟩ := G.assoc.2 ⟨_, hy, G.mul_rc (a : P)⟩
      rwa [← lc_eq h''] at hz
    · intro h
      simpa [rc_lc] using (rc_mul_conj h).2
  · rw [← H.mul_iff b.2 c.2 a.2]
    constructor
    · intro h
      obtain ⟨y, hy, h'⟩ := G.assoc.2 ⟨_, h, G.lc_mul a⟩
      rwa [← lc_eq h'] at hy
    · intro h
      obtain ⟨y, hy, h'⟩ := G.assoc.1 ⟨_, h, G.lc_mul c⟩
      rwa [G.cancel_left h' (G.lc_mul a)] at hy

/-! ### The product -/

variable (H) in
/-- The product of the completed germ: an old product or a componentwise one. -/
def GluedMul (p q r : H.Glued) : Prop :=
  (∃ a b c, p = Sum.inl a ∧ q = Sum.inl b ∧ r = Sum.inl c ∧ G.IsMul a b c) ∨
    ∃ f g h, p = H.ofFactor f ∧ q = H.ofFactor g ∧ r = H.ofFactor h ∧ H.FMul f g h

omit [Nonempty ι] in
/-- Componentwise products are products of the completed germ. -/
theorem gluedMul_of_fMul {f g h : H.Factor} (e : H.FMul f g h) :
    H.GluedMul (H.ofFactor f) (H.ofFactor g) (H.ofFactor h) :=
  Or.inr ⟨f, g, h, rfl, rfl, rfl, e⟩

omit [Nonempty ι] in
/-- A componentwise product with two constant degrees has the third constant. -/
theorem exists_const_of_fMul {f g h : H.Factor} (e : H.FMul f g h) :
    (IsDiag f → IsDiag g → IsDiag h) ∧ (IsDiag f → IsDiag h → IsDiag g) ∧
      (IsDiag g → IsDiag h → IsDiag f) := by
  refine ⟨fun a b i j => ?_, fun a b i j => ?_, fun a b i j => ?_⟩ <;>
    have hi := e.deg i <;> have hj := e.deg j <;> have ha := a i j <;> have hb := b i j <;>
    revert hi hj ha hb <;> cases f.1 i <;> cases g.1 i <;> cases h.1 i <;> cases f.1 j <;>
    cases g.1 j <;> cases h.1 j <;> decide

omit [Nonempty ι] in
/-- An old element standing for a factored one makes its degree constant. -/
theorem isDiag_of_eq_inl {f : H.Factor} {x : P} (h : Sum.inl x = H.ofFactor f) : IsDiag f := by
  by_contra hd
  rw [ofFactor_of_not_isDiag hd] at h
  exact Sum.inl_ne_inr h

/-- Componentwise products between old elements are old products. -/
theorem isMul_of_fMul {f g h : H.Factor} {a b c : P} (e : H.FMul f g h)
    (hf : H.ofFactor f = Sum.inl a) (hg : H.ofFactor g = Sum.inl b)
    (hh : H.ofFactor h = Sum.inl c) : G.IsMul a b c := by
  obtain ⟨σ, u⟩ := f
  obtain ⟨τ, v⟩ := g
  obtain ⟨υ, w⟩ := h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hdeg := e.deg i
  obtain ⟨hσ, rfl⟩ | ⟨hσ, rfl⟩ := ofFactor_eq_inl.1 hf <;>
    obtain ⟨hτ, rfl⟩ | ⟨hτ, rfl⟩ := ofFactor_eq_inl.1 hg <;>
      obtain ⟨hυ, rfl⟩ | ⟨hυ, rfl⟩ := ofFactor_eq_inl.1 hh <;>
        subst hσ hτ hυ <;> simp at hdeg
  · exact fMul_const_iff.1.1 e
  · exact fMul_const_iff.2.1.1 e
  · exact fMul_const_iff.2.2.1 e

/-- A product between old factored elements is componentwise. -/
theorem fMul_of_isMul {f g : H.Factor} {a b c : P} (e : G.IsMul a b c)
    (hf : H.ofFactor f = Sum.inl a) (hg : H.ofFactor g = Sum.inl b) :
    ∃ h, H.ofFactor h = Sum.inl c ∧ H.FMul f g h := by
  obtain ⟨σ, u⟩ := f
  obtain ⟨τ, v⟩ := g
  obtain ⟨hσ, rfl⟩ | ⟨hσ, rfl⟩ := ofFactor_eq_inl.1 hf <;>
    obtain ⟨hτ, rfl⟩ | ⟨hτ, rfl⟩ := ofFactor_eq_inl.1 hg <;> subst hσ hτ
  · exact ⟨(fun _ => false, ⟨c, H.mul_mem e u.2 v.2⟩), ofFactor_false _, fMul_const_iff.1.2 e⟩
  · obtain ⟨h1, h2⟩ := rc_mul_conj e
    rw [rc_lc] at h2
    refine ⟨(fun _ => true, ⟨G.rc c, H.left_mem h2 v.2⟩), by rw [ofFactor_true, lc_rc], ?_⟩
    exact fMul_const_iff.2.1.2 (by simpa [lc_rc] using e)
  · obtain ⟨h1, -⟩ := rc_mul_conj e
    rw [rc_lc] at h1
    refine ⟨(fun _ => true, ⟨G.rc c, H.right_mem h1 u.2⟩), by rw [ofFactor_true, lc_rc], ?_⟩
    exact fMul_const_iff.2.2.2 (by simpa [lc_rc] using e)
  · have h := exists_mul_iff_pre_rc.1 ⟨c, e⟩
    rw [rc_lc] at h
    obtain ⟨x, hx⟩ := h
    exact absurd rfl (lc_ne v.2 (H.left_mem hx u.2))

/-- A product of two old elements is old. -/
theorem gluedMul_inl_iff {a b : P} {r : H.Glued} :
    H.GluedMul (Sum.inl a) (Sum.inl b) r ↔ ∃ c, r = Sum.inl c ∧ G.IsMul a b c := by
  constructor
  · rintro (⟨a', b', c, ha, hb, rfl, e⟩ | ⟨f, g, h, hf, hg, rfl, e⟩)
    · obtain rfl := Sum.inl_injective ha
      obtain rfl := Sum.inl_injective hb
      exact ⟨c, rfl, e⟩
    · have hd := (exists_const_of_fMul e).1 (isDiag_of_eq_inl hf) (isDiag_of_eq_inl hg)
      have hh : H.ofFactor h = Sum.inl (H.diagValue h) := by rw [ofFactor, dif_pos hd]
      exact ⟨_, hh, isMul_of_fMul e hf.symm hg.symm hh⟩
  · rintro ⟨c, rfl, e⟩
    exact Or.inl ⟨a, b, c, rfl, rfl, rfl, e⟩

/-- A quotient of old elements on the left is old. -/
theorem gluedMul_inl_inl_right_iff {a c : P} {q : H.Glued} :
    H.GluedMul (Sum.inl a) q (Sum.inl c) ↔ ∃ b, q = Sum.inl b ∧ G.IsMul a b c := by
  constructor
  · rintro (⟨a', b, c', ha, rfl, hc, e⟩ | ⟨f, g, h, hf, rfl, hh, e⟩)
    · obtain rfl := Sum.inl_injective ha
      obtain rfl := Sum.inl_injective hc
      exact ⟨b, rfl, e⟩
    · have hd := (exists_const_of_fMul e).2.1 (isDiag_of_eq_inl hf) (isDiag_of_eq_inl hh)
      have hg : H.ofFactor g = Sum.inl (H.diagValue g) := by rw [ofFactor, dif_pos hd]
      exact ⟨_, hg, isMul_of_fMul e hf.symm hg hh.symm⟩
  · rintro ⟨b, rfl, e⟩
    exact Or.inl ⟨a, b, c, rfl, rfl, rfl, e⟩

/-- A quotient of old elements on the right is old. -/
theorem gluedMul_inl_right_iff {b c : P} {p : H.Glued} :
    H.GluedMul p (Sum.inl b) (Sum.inl c) ↔ ∃ a, p = Sum.inl a ∧ G.IsMul a b c := by
  constructor
  · rintro (⟨a, b', c', rfl, hb, hc, e⟩ | ⟨f, g, h, rfl, hg, hh, e⟩)
    · obtain rfl := Sum.inl_injective hb
      obtain rfl := Sum.inl_injective hc
      exact ⟨a, rfl, e⟩
    · have hd := (exists_const_of_fMul e).2.2 (isDiag_of_eq_inl hg) (isDiag_of_eq_inl hh)
      have hf : H.ofFactor f = Sum.inl (H.diagValue f) := by rw [ofFactor, dif_pos hd]
      exact ⟨_, hf, isMul_of_fMul e hf hg.symm hh.symm⟩
  · rintro ⟨a, rfl, e⟩
    exact Or.inl ⟨a, b, c, rfl, rfl, rfl, e⟩

/-- A product in the factored part is componentwise. -/
theorem gluedMul_ofFactor_iff {f g : H.Factor} {r : H.Glued} :
    H.GluedMul (H.ofFactor f) (H.ofFactor g) r ↔ ∃ h, r = H.ofFactor h ∧ H.FMul f g h := by
  constructor
  · rintro (⟨a, b, c, hf, hg, rfl, e⟩ | ⟨f', g', h, hf, hg, rfl, e⟩)
    · obtain ⟨h, hh, e'⟩ := fMul_of_isMul e hf hg
      exact ⟨h, hh.symm, e'⟩
    · obtain rfl := ofFactor_injective hf
      obtain rfl := ofFactor_injective hg
      exact ⟨h, rfl, e⟩
  · rintro ⟨h, rfl, e⟩
    exact gluedMul_of_fMul e

omit [Nonempty ι] in
/-- An old product of degree one, extended on the right, stays in the factored part. -/
theorem mem_carrier_of_isMul {x c d : P} (hx : G.rc x ∈ H.carrier) (e : G.IsMul x c d) :
    c ∈ H.carrier ∧ G.rc d ∈ H.carrier := by
  have h := (rc_mul_conj e).1
  exact ⟨H.left_mem h hx, H.right_mem h hx⟩

omit [Nonempty ι] in
/-- An old product of degree one, extended on the left, stays in the factored part. -/
theorem mem_carrier_of_isMul' {a x d : P} (hx : G.rc x ∈ H.carrier) (e : G.IsMul a x d) :
    a ∈ H.carrier ∧ G.rc d ∈ H.carrier := by
  have h := (rc_mul_conj e).2
  exact ⟨H.conj_mem_iff.1 (H.right_mem h hx), H.left_mem h hx⟩

/-- The completed product is associative. -/
theorem gluedMul_assoc {p q r s : H.Glued} :
    (∃ u, H.GluedMul p q u ∧ H.GluedMul u r s) ↔
      ∃ u, H.GluedMul q r u ∧ H.GluedMul p u s := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  constructor
  · rintro ⟨u, (⟨a, b, m, rfl, rfl, rfl, e⟩ | ⟨f, g, m, rfl, rfl, rfl, e⟩), h2⟩
    · obtain ⟨a', c, d, hm, rfl, rfl, e'⟩ | ⟨m', g', k, hm, rfl, rfl, e'⟩ := h2
      · obtain rfl := Sum.inl_injective hm
        obtain ⟨n, hn, hn'⟩ := G.assoc.1 ⟨m, e, e'⟩
        exact ⟨Sum.inl n, gluedMul_inl_iff.2 ⟨n, rfl, hn⟩, gluedMul_inl_iff.2 ⟨d, rfl, hn'⟩⟩
      obtain ⟨hσ, hu⟩ | ⟨hσ, hu⟩ := ofFactor_eq_inl.1 hm.symm
      · have hmH : m ∈ H.carrier := hu ▸ m'.2.2
        obtain ⟨f, hf⟩ := inl_mem_range_ofFactor.2 (Or.inl (H.left_mem e hmH))
        obtain ⟨g, hg⟩ := inl_mem_range_ofFactor.2 (Or.inl (H.right_mem e hmH))
        obtain ⟨h, hh, e''⟩ := fMul_of_isMul e hf hg
        obtain rfl := ofFactor_injective (hh.trans hm)
        obtain ⟨n, hn, hn'⟩ := FMul.assoc.1 ⟨_, e'', e'⟩
        exact ⟨H.ofFactor n, hg ▸ gluedMul_of_fMul hn, hf ▸ gluedMul_of_fMul hn'⟩
      · have hd : ∀ j, g'.1 j = false ∧ k.1 j = true := fun j => by
          have := e'.deg j
          rw [hσ] at this
          simpa using this
        obtain ⟨c, hc⟩ : ∃ c, H.ofFactor g' = Sum.inl c :=
          ⟨_, ofFactor_eq_inl.2 (Or.inl ⟨funext fun j => (hd j).1, rfl⟩)⟩
        obtain ⟨d, hd'⟩ : ∃ d, H.ofFactor k = Sum.inl d :=
          ⟨_, ofFactor_eq_inl.2 (Or.inr ⟨funext fun j => (hd j).2, rfl⟩)⟩
        obtain ⟨n, hn, hn'⟩ := G.assoc.1 ⟨m, e, isMul_of_fMul e' hm.symm hc hd'⟩
        rw [hc, hd']
        exact ⟨Sum.inl n, gluedMul_inl_iff.2 ⟨n, rfl, hn⟩, gluedMul_inl_iff.2 ⟨d, rfl, hn'⟩⟩
    · obtain ⟨x, c, d, hm, rfl, rfl, e'⟩ | ⟨m', g', k, hm, rfl, rfl, e'⟩ := h2
      · obtain ⟨hσ, hu⟩ | ⟨hσ, hu⟩ := ofFactor_eq_inl.1 hm
        · have hd : ∀ j, f.1 j = false ∧ g.1 j = false := fun j => by
            have := (e.deg j).2
            rw [hσ] at this
            simpa [Bool.or_eq_false_iff] using this.symm
          have hf : H.ofFactor f = Sum.inl (f.2 : P) :=
            ofFactor_eq_inl.2 (Or.inl ⟨funext fun j => (hd j).1, rfl⟩)
          have hg : H.ofFactor g = Sum.inl (g.2 : P) :=
            ofFactor_eq_inl.2 (Or.inl ⟨funext fun j => (hd j).2, rfl⟩)
          obtain ⟨n, hn, hn'⟩ := G.assoc.1 ⟨x, isMul_of_fMul e hf hg hm, e'⟩
          rw [hf, hg]
          exact ⟨Sum.inl n, gluedMul_inl_iff.2 ⟨n, rfl, hn⟩, gluedMul_inl_iff.2 ⟨d, rfl, hn'⟩⟩
        · obtain ⟨hcH, -⟩ := mem_carrier_of_isMul (show G.rc x ∈ H.carrier by
            rw [← hu, rc_lc]; exact m.2.2) e'
          obtain ⟨g', hg'⟩ := inl_mem_range_ofFactor.2 (Or.inl hcH)
          obtain ⟨k, hk, e''⟩ := fMul_of_isMul e' hm hg'
          obtain ⟨n, hn, hn'⟩ := FMul.assoc.1 ⟨m, e, e''⟩
          exact ⟨H.ofFactor n, hg' ▸ gluedMul_of_fMul hn, hk ▸ gluedMul_of_fMul hn'⟩
      · obtain rfl := ofFactor_injective hm
        obtain ⟨n, hn, hn'⟩ := FMul.assoc.1 ⟨_, e, e'⟩
        exact ⟨H.ofFactor n, gluedMul_of_fMul hn, gluedMul_of_fMul hn'⟩
  · rintro ⟨u, (⟨b, c, m, rfl, rfl, rfl, e⟩ | ⟨g, h, m, rfl, rfl, rfl, e⟩), h2⟩
    · obtain ⟨a, c', d, rfl, hm, rfl, e'⟩ | ⟨f, m', k, rfl, hm, rfl, e'⟩ := h2
      · obtain rfl := Sum.inl_injective hm
        obtain ⟨n, hn, hn'⟩ := G.assoc.2 ⟨m, e, e'⟩
        exact ⟨Sum.inl n, gluedMul_inl_iff.2 ⟨n, rfl, hn⟩, gluedMul_inl_iff.2 ⟨d, rfl, hn'⟩⟩
      obtain ⟨hσ, hu⟩ | ⟨hσ, hu⟩ := ofFactor_eq_inl.1 hm.symm
      · have hmH : m ∈ H.carrier := hu ▸ m'.2.2
        obtain ⟨g, hg⟩ := inl_mem_range_ofFactor.2 (Or.inl (H.left_mem e hmH))
        obtain ⟨g', hg'⟩ := inl_mem_range_ofFactor.2 (Or.inl (H.right_mem e hmH))
        obtain ⟨h, hh, e''⟩ := fMul_of_isMul e hg hg'
        obtain rfl := ofFactor_injective (hh.trans hm)
        obtain ⟨n, hn, hn'⟩ := FMul.assoc.2 ⟨_, e'', e'⟩
        exact ⟨H.ofFactor n, hg ▸ gluedMul_of_fMul hn, hg' ▸ gluedMul_of_fMul hn'⟩
      · have hd : ∀ j, f.1 j = false ∧ k.1 j = true := fun j => by
          have := e'.deg j
          rw [hσ] at this
          simpa using this
        obtain ⟨a, ha⟩ : ∃ a, H.ofFactor f = Sum.inl a :=
          ⟨_, ofFactor_eq_inl.2 (Or.inl ⟨funext fun j => (hd j).1, rfl⟩)⟩
        obtain ⟨d, hd'⟩ : ∃ d, H.ofFactor k = Sum.inl d :=
          ⟨_, ofFactor_eq_inl.2 (Or.inr ⟨funext fun j => (hd j).2, rfl⟩)⟩
        obtain ⟨n, hn, hn'⟩ := G.assoc.2 ⟨m, e, isMul_of_fMul e' ha hm.symm hd'⟩
        rw [ha, hd']
        exact ⟨Sum.inl n, gluedMul_inl_iff.2 ⟨n, rfl, hn⟩, gluedMul_inl_iff.2 ⟨d, rfl, hn'⟩⟩
    · obtain ⟨a, x, d, rfl, hm, rfl, e'⟩ | ⟨f, m', k, rfl, hm, rfl, e'⟩ := h2
      · obtain ⟨hσ, hu⟩ | ⟨hσ, hu⟩ := ofFactor_eq_inl.1 hm
        · have hd : ∀ j, g.1 j = false ∧ h.1 j = false := fun j => by
            have := (e.deg j).2
            rw [hσ] at this
            simpa [Bool.or_eq_false_iff] using this.symm
          have hg : H.ofFactor g = Sum.inl (g.2 : P) :=
            ofFactor_eq_inl.2 (Or.inl ⟨funext fun j => (hd j).1, rfl⟩)
          have hh : H.ofFactor h = Sum.inl (h.2 : P) :=
            ofFactor_eq_inl.2 (Or.inl ⟨funext fun j => (hd j).2, rfl⟩)
          obtain ⟨n, hn, hn'⟩ := G.assoc.2 ⟨x, isMul_of_fMul e hg hh hm, e'⟩
          rw [hg, hh]
          exact ⟨Sum.inl n, gluedMul_inl_iff.2 ⟨n, rfl, hn⟩, gluedMul_inl_iff.2 ⟨d, rfl, hn'⟩⟩
        · obtain ⟨haH, -⟩ := mem_carrier_of_isMul' (show G.rc x ∈ H.carrier by
            rw [← hu, rc_lc]; exact m.2.2) e'
          obtain ⟨f, hf⟩ := inl_mem_range_ofFactor.2 (Or.inl haH)
          obtain ⟨k, hk, e''⟩ := fMul_of_isMul e' hf hm
          obtain ⟨n, hn, hn'⟩ := FMul.assoc.2 ⟨m, e, e''⟩
          exact ⟨H.ofFactor n, hf ▸ gluedMul_of_fMul hn, hk ▸ gluedMul_of_fMul hn'⟩
      · obtain rfl := ofFactor_injective hm
        obtain ⟨n, hn, hn'⟩ := FMul.assoc.2 ⟨_, e, e'⟩
        exact ⟨H.ofFactor n, gluedMul_of_fMul hn, gluedMul_of_fMul hn'⟩

end Horizontal

end PreGerm

end GarsideBaxter
