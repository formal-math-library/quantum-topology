import Canon.Lemmas.Jacobi.Wheeling.Doubling
import Canon.Lemmas.Jacobi.Wheeling.LegSpan
import Canon.Lemmas.Jacobi.Wheeling.RecolourAll

/-!
# Marking one leg of a colour

For two plain free colours `c` and `e`, the *marking* map sends a Jacobi diagram to the sum, over
its legs of colour `c`, of the diagrams in which that one leg has been given the colour `e`: it is
the derivative of the substitution `c ↦ c + e`. It is a derivation of the stacking algebra, it
commutes with the sums of mergings at other colours, and it lowers the number of legs of colour
`c` by one while raising that of colour `e` by one.

## Main definitions

* `Jacobi.TangleSpace.markSum κ c e D`: the sum over the legs of `D` at `c`.
* `Jacobi.TangleSpace.markOne κ c e hc he hce`: the marking map of the space of diagrams.

## Main statements

* `Jacobi.TangleSpace.markOne_mul`: the marking map is a derivation of the stacking product.
* `Jacobi.TangleSpace.fuseSum_markOne`: it commutes with the sums of mergings at colours other
  than `c` and `e`.
* `Jacobi.TangleSpace.markOne_mem_legSpan`: its effect on the numbers of legs.
* `Jacobi.TangleSpace.markOne_of_struts_right`, `Jacobi.TangleSpace.markOne_of_struts_of_ne`: its
  values on struts.
* `Jacobi.TangleSpace.fuseSum_eq_recolourAll_fuseSum_markOne`: merging the legs of a colour `q`
  into the legs of colour `c` amounts to marking one leg of colour `c` by a fresh colour `e`,
  merging into the legs of colour `e`, and giving the colour `c` back.
-/

noncomputable section

namespace Jacobi

/-- In a list without repetition, the entries other than a given member are one fewer than all
the entries. -/
theorem length_filter_notMem_singleton {α : Type*} [DecidableEq α] {L : List α} (hL : L.Nodup)
    {a : α} (ha : a ∈ L) (b : Prop) [Decidable b] (hb : b) :
    (L.filter fun x => ¬ (b ∧ x ∈ ({a} : Finset α))).length + 1 = L.length := by
  have e : (L.filter fun x => decide ¬ (b ∧ x ∈ ({a} : Finset α))) = L.filter fun x => x ≠ a := by
    refine List.filter_congr fun x _ => ?_
    simp [hb]
  rw [e, ← List.countP_eq_length_filter]
  exact List.countP_ne_add_one hL ha

/-- In a list without repetition, a given member is its only entry equal to it. -/
theorem filter_mem_singleton {α : Type*} [DecidableEq α] {L : List α} (hL : L.Nodup) {a : α}
    (ha : a ∈ L) : (L.filter fun x => x ∈ ({a} : Finset α)) = [a] := by
  have e : (L.filter fun x => decide (x ∈ ({a} : Finset α))) = L.filter fun x => x == a := by
    refine List.filter_congr fun x _ => ?_
    rw [beq_eq_decide]
    exact decide_eq_decide.mpr Finset.mem_singleton
  rw [e, List.filter_beq, List.count_eq_one_of_mem hL ha, List.replicate_one]

namespace TangleDiagram

variable {S : Type} [DecidableEq S]

/-- Moving one leg from the site `c` to another site `e` leaves one leg fewer at `c`. -/
theorem numLegs_recolour_singleton_left (D : TangleDiagram S) {c e : S} (hce : c ≠ e) {l : D.L}
    (hl : l ∈ D.legs c) : (D.recolour c e {l}).numLegs c + 1 = D.numLegs c := by
  change (movedLegs (c = c) (c = e) {l} (D.legs c) (D.legs c)).length + 1 = (D.legs c).length
  unfold movedLegs
  rw [if_neg hce, List.append_nil]
  exact length_filter_notMem_singleton (D.legs_nodup c) hl (c = c) rfl

/-- Moving one leg from the site `c` to another site `e` gives one more leg at `e`. -/
theorem numLegs_recolour_singleton_right (D : TangleDiagram S) {c e : S} (hce : c ≠ e) {l : D.L}
    (hl : l ∈ D.legs c) : (D.recolour c e {l}).numLegs e = D.numLegs e + 1 := by
  change (movedLegs (e = c) (e = e) {l} (D.legs e) (D.legs c)).length = (D.legs e).length + 1
  unfold movedLegs
  rw [if_pos rfl, filter_mem_singleton (D.legs_nodup c) hl, List.length_append,
    List.length_singleton]
  congr 2
  refine List.filter_eq_self.mpr fun x _ => ?_
  simp [Ne.symm hce]

/-- Moving legs from the site `c` to the site `e` does not change the number of legs at the
other sites. -/
theorem numLegs_recolour_of_ne (D : TangleDiagram S) {c e : S} (T : Finset D.L) {d : S}
    (hdc : d ≠ c) (hde : d ≠ e) : (D.recolour c e T).numLegs d = D.numLegs d :=
  congrArg List.length (D.recolourLegs_of_ne T hdc hde)

/-- In a diagram without legs at the site `e`, move a leg `l` from the free colour `c` to `e`,
merge another leg `b` into it, and move all legs at `e` back to `c`: the result is identified
with the diagram in which `b` has been merged into `l`. -/
theorem iso_fuse_recolour_recolour (κ : S → SiteKind) (D : TangleDiagram S) {c e : S}
    (hce : c ≠ e) (hc : κ c = SiteKind.asterisk ∨ κ c = SiteKind.circledAsterisk)
    (he : D.legs e = []) {l b : D.L} (hlb : l ≠ b) :
    Iso κ (D.fuse l b hlb) (((D.recolour c e {l}).fuse l b hlb).recolour e c Finset.univ) := by
  have hX : ∀ (t : S) (a : {x : D.L // x ≠ b}),
      a ∈ ((D.recolour c e {l}).fuse l b hlb).legs t ↔
        (a.1 ∈ D.legs t ∧ ¬ (t = c ∧ a.1 ∈ ({l} : Finset D.L))) ∨
          (t = e ∧ a.1 ∈ D.legs c ∧ a.1 ∈ ({l} : Finset D.L)) :=
    fun t a => (mem_fuse_legs (D.recolour c e {l}) hlb t a).trans
      (D.mem_recolourLegs c e {l} t a.1)
  have hY : ∀ (t : S) (a : {x : D.L // x ≠ b}),
      a ∈ (((D.recolour c e {l}).fuse l b hlb).recolour e c Finset.univ).legs t ↔
        (a ∈ ((D.recolour c e {l}).fuse l b hlb).legs t ∧ ¬ (t = e ∧ a ∈ Finset.univ)) ∨
          (t = c ∧ a ∈ ((D.recolour c e {l}).fuse l b hlb).legs e ∧ a ∈ Finset.univ) :=
    fun t a => ((D.recolour c e {l}).fuse l b hlb).mem_recolourLegs e c Finset.univ t a
  have hne : ∀ x : D.L, x ∉ D.legs e := fun x hx => by
    rw [he] at hx
    exact List.not_mem_nil hx
  refine Iso.of_sameLegs rfl (fun t => ?_) ..
  change (κ t).SameLegs ((((D.recolour c e {l}).fuse l b hlb).recolour e c Finset.univ).legs t)
    ((D.fuse l b hlb).legs t)
  by_cases htc : t = c
  · subst htc
    refine SiteKind.SameLegs.of_nodup hc
      ((((D.recolour t e {l}).fuse l b hlb).recolour e t Finset.univ).legs_nodup t)
      ((D.fuse l b hlb).legs_nodup t) fun a => ?_
    refine (hY t a).trans (Iff.trans ?_ (mem_fuse_legs D hlb t a).symm)
    have hXt := hX t a
    have hXe := hX e a
    have h1 := hne a.1
    have h2 : t ≠ e := hce
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h, -⟩)
      · rcases hXt.mp h with ⟨h', -⟩ | ⟨h', -⟩
        · exact h'
        · exact absurd h' h2
      · rcases hXe.mp h with ⟨h', -⟩ | ⟨-, h', -⟩
        · exact absurd h' h1
        · exact h'
    · intro h
      by_cases hal : a.1 ∈ ({l} : Finset D.L)
      · exact Or.inr ⟨rfl, hXe.mpr (Or.inr ⟨rfl, h, hal⟩), Finset.mem_univ a⟩
      · exact Or.inl ⟨hXt.mpr (Or.inl ⟨h, fun h' => hal h'.2⟩), fun h' => h2 h'.1⟩
  · by_cases hte : t = e
    · subst hte
      have e1 : (((D.recolour c t {l}).fuse l b hlb).recolour t c Finset.univ).legs t = [] := by
        refine List.eq_nil_iff_forall_not_mem.mpr fun a ha => ?_
        rcases (hY t a).mp ha with ⟨-, h⟩ | ⟨h, -⟩
        · exact h ⟨rfl, Finset.mem_univ a⟩
        · exact hce h.symm
      have e2 : (D.fuse l b hlb).legs t = [] :=
        List.eq_nil_iff_forall_not_mem.mpr fun a ha =>
          hne a.1 ((mem_fuse_legs D hlb t a).mp ha)
      rw [e1, e2]
      exact SiteKind.SameLegs.refl _ _
    · refine SiteKind.SameLegs.of_eq _ ?_
      refine (((D.recolour c e {l}).fuse l b hlb).recolourLegs_of_ne Finset.univ hte htc).trans ?_
      exact congrArg (List.filterMap _) (D.recolourLegs_of_ne {l} htc hte)

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} [DecidableEq S]

/-- The sum, over the legs `l` of the diagram `D` at the site `c`, of the classes of the diagrams
in which the leg `l` alone has been moved to the site `e`. -/
def markSum (κ : S → SiteKind) (c e : S) (D : TangleDiagram S) : TangleSpace k κ :=
  ∑ l ∈ (D.legs c).toFinset, of k κ (D.recolour c e {l})

variable {κ : S → SiteKind} {c e : S}

/-- The sum over the legs at `c` takes the same value on identified diagrams, when `c` and `e`
are free colours. -/
theorem markSum_iso (hc : κ c = SiteKind.asterisk ∨ κ c = SiteKind.circledAsterisk)
    (he : κ e = SiteKind.asterisk ∨ κ e = SiteKind.circledAsterisk) {D E : TangleDiagram S}
    (h : Iso κ D E) : markSum (k := k) κ c e E = markSum κ c e D := by
  obtain ⟨g, hperm, hT⟩ := h.exists_recolour hc he
  have e' : (E.legs c).toFinset = (D.legs c).toFinset.map g.toEmbedding := by
    ext a
    rw [List.mem_toFinset, hperm.mem_iff, Finset.mem_map]
    simp
  unfold markSum
  rw [e', Finset.sum_map]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 := hT {l}
  rw [Finset.map_singleton] at h1
  exact of_iso h1

/-- AS for the sum over the legs at `c`. -/
theorem markSum_swapSlots (D : TangleDiagram S) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    markSum (k := k) κ c e (D.swapSlots v i j) = - markSum κ c e D := by
  unfold markSum
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => of_swapSlots (D.recolour c e {l}) v hij

/-- IHX for the sum over the legs at `c`. -/
theorem markSum_ihx (D : TangleDiagram S) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    markSum (k := k) κ c e D = markSum κ c e (D.ihxSwap v w 1 hD (by decide))
      + markSum κ c e (D.ihxSwap v w 2 hD (by decide)) :=
  (Finset.sum_congr rfl fun l _ => of_ihx (D.recolour c e {l}) hD hvw).trans
    Finset.sum_add_distrib

/-- The sum over the legs at `c` of a diagram in which a leg `q` that does not lie at `c` has
been merged into another leg: the legs at `c` are those of the original diagram. -/
theorem markSum_fuse (D : TangleDiagram S) (p q : D.L) (hpq : p ≠ q) (hq : q ∉ D.legs c) :
    markSum (k := k) κ c e (D.fuse p q hpq)
      = ∑ l ∈ (D.legs c).toFinset, of k κ ((D.recolour c e {l}).fuse p q hpq) := by
  have hmem : ∀ a : {l : D.L // l ≠ q},
      a ∈ (List.toFinset ((D.fuse p q hpq).legs c) : Finset {l : D.L // l ≠ q}) ↔
        a.1 ∈ (D.legs c).toFinset := by
    intro a
    exact List.mem_toFinset.trans ((mem_fuse_legs D hpq c a).trans List.mem_toFinset.symm)
  change ∑ a ∈ (List.toFinset ((D.fuse p q hpq).legs c) : Finset {l : D.L // l ≠ q}),
    of k κ ((D.fuse p q hpq).recolour c e {a}) = _
  refine Finset.sum_bij (fun a _ => a.1) (fun a ha => (hmem a).mp ha)
    (fun a _ b _ hab => Subtype.ext hab) (fun l hl => ?_) (fun a _ => ?_)
  · have hlq : l ≠ q := fun h => hq (h ▸ List.mem_toFinset.mp hl)
    exact ⟨⟨l, hlq⟩, (hmem ⟨l, hlq⟩).mpr hl, rfl⟩
  · exact congrArg (of k κ) ((recolour_fuse D c e p q hpq {a}).trans
      (congrArg (fun T => (D.recolour c e T).fuse p q hpq) (Finset.map_singleton _ a)))

/-- The sum over the legs at `c` of a diagram whose legs have been renamed: the legs at `c` are
those of the original diagram. -/
theorem markSum_permLegs (D : TangleDiagram S) (σ : Equiv.Perm D.L) :
    markSum (k := k) κ c e (D.permLegs σ)
      = ∑ l ∈ (D.legs c).toFinset, of k κ ((D.recolour c e {l}).permLegs σ) := by
  have e' : (List.toFinset ((D.legs c).map σ) : Finset D.L)
      = (D.legs c).toFinset.map σ.toEmbedding := by
    ext a
    rw [List.mem_toFinset, Finset.mem_map]
    simp
  change ∑ l ∈ (List.toFinset ((D.legs c).map σ) : Finset D.L),
    of k κ ((D.permLegs σ).recolour c e {l}) = _
  rw [e', Finset.sum_map]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact congrArg (of k κ) ((congrArg (fun T => (D.permLegs σ).recolour c e T)
    (Finset.map_singleton σ.toEmbedding l)).symm.trans (recolour_permLegs D c e {l} σ))

/-- STU for the sum over the legs at the colour `c`, for two legs on a component of the
skeleton. -/
theorem markSum_stu (hc : κ c = SiteKind.asterisk ∨ κ c = SiteKind.circledAsterisk)
    (he : κ e = SiteKind.asterisk ∨ κ e = SiteKind.circledAsterisk) (D : TangleDiagram S) {s : S}
    {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q)
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (hl : D.legs s = l₁ ++ p :: q :: l₂) :
    markSum (k := k) κ c e (D.fuse p q hpq)
      = markSum κ c e D - markSum κ c e (D.permLegs (Equiv.swap p q)) := by
  have hsc : s ≠ c := by
    rintro rfl
    rcases hs with hs | hs <;> rcases hc with hc | hc <;> rw [hs] at hc <;> cases hc
  have hse : s ≠ e := by
    rintro rfl
    rcases hs with hs | hs <;> rcases he with he | he <;> rw [hs] at he <;> cases he
  have hq : q ∉ D.legs c := fun h => D.legs_disjoint s c hsc (by rw [hl]; simp) h
  rw [markSum_fuse D p q hpq hq, markSum_permLegs, markSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact of_stu (D.recolour c e {l}) hpq hs ((D.recolourLegs_of_ne {l} hsc hse).trans hl)

/-- The link relations at a third colour for the sum over the legs at the colour `c`. -/
theorem markSum_link (hc : κ c = SiteKind.asterisk) (he : κ e = SiteKind.asterisk)
    (D : TangleDiagram S) {s : S} {ℓ : D.L} (hs : κ s = SiteKind.circledAsterisk)
    (hℓ : ℓ ∈ D.legs s) :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs s then markSum (k := k) κ c e (D.fuse v.1 ℓ v.2) else 0) = 0 := by
  have hsc : s ≠ c := by
    rintro rfl
    rw [hs] at hc
    cases hc
  have hse : s ≠ e := by
    rintro rfl
    rw [hs] at he
    cases he
  have hq : ℓ ∉ D.legs c := fun h => D.legs_disjoint s c hsc hℓ h
  have hlegs : ∀ l : D.L, (D.recolour c e {l}).legs s = D.legs s := fun l =>
    D.recolourLegs_of_ne {l} hsc hse
  have h1 : ∀ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs s then markSum (k := k) κ c e (D.fuse v.1 ℓ v.2) else 0)
        = ∑ l ∈ (D.legs c).toFinset,
            if v.1 ∈ D.legs s then of k κ ((D.recolour c e {l}).fuse v.1 ℓ v.2) else 0 := by
    intro v
    by_cases hv : v.1 ∈ D.legs s
    · rw [if_pos hv, markSum_fuse D v.1 ℓ v.2 hq]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [if_pos hv]
    · rw [if_neg hv]
      refine (Finset.sum_eq_zero fun l _ => ?_).symm
      rw [if_neg hv]
  rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  have h2 := of_link (k := k) (κ := κ) (D.recolour c e {l}) hs ((hlegs l).symm ▸ hℓ)
  rw [hlegs l] at h2
  exact h2

variable (κ c e)

/-- The marking of one leg of the plain free colour `c` by the plain free colour `e`: the class
of a diagram goes to the sum, over its legs of colour `c`, of the classes of the diagrams in
which that one leg has been given the colour `e`. -/
def markOne (hc : κ c = SiteKind.asterisk) (he : κ e = SiteKind.asterisk) (_hce : c ≠ e) :
    TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  lift (markSum κ c e)
    (fun _ _ h => markSum_iso (Or.inl hc) (Or.inl he) h)
    (fun D v _ _ hij => markSum_swapSlots D v hij)
    (fun D _ _ hD hvw => markSum_ihx D hD hvw)
    (fun D _ _ _ _ _ hpq hs hl => markSum_stu (Or.inl hc) (Or.inl he) D hpq hs hl)
    (fun D _ _ hs hℓ => markSum_link hc he D hs hℓ)

variable {κ c e}

/-- The marking of the class of a diagram is the sum over its legs at `c`. -/
theorem markOne_of (hc : κ c = SiteKind.asterisk) (he : κ e = SiteKind.asterisk) (hce : c ≠ e)
    (D : TangleDiagram S) :
    markOne (k := k) κ c e hc he hce (of k κ D)
      = ∑ l ∈ (D.legs c).toFinset, of k κ (D.recolour c e {l}) :=
  lift_of _ _ _ _ _ _ D

/-- The marking of the class of a diagram without legs at `c` vanishes. -/
theorem markOne_of_of_legs_eq_nil (hc : κ c = SiteKind.asterisk) (he : κ e = SiteKind.asterisk)
    (hce : c ≠ e) {D : TangleDiagram S} (h : D.legs c = []) :
    markOne (k := k) κ c e hc he hce (of k κ D) = 0 := by
  rw [markOne_of, h, List.toFinset_nil, Finset.sum_empty]

/-- The marking of the class of a diagram with one leg at `c` is the class of the diagram in
which this leg has been moved to `e`. -/
theorem markOne_of_of_legs_eq_singleton (hc : κ c = SiteKind.asterisk)
    (he : κ e = SiteKind.asterisk) (hce : c ≠ e) {D : TangleDiagram S} {ℓ : D.L}
    (h : D.legs c = [ℓ]) :
    markOne (k := k) κ c e hc he hce (of k κ D) = of k κ (D.recolour c e {ℓ}) := by
  rw [markOne_of, h, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.sum_singleton]

/-- The marking of a term of the sum of all mergings at two colours other than `c` and `e`: the
same term of the diagrams in which one leg at `c` has been moved to `e`. -/
theorem markOne_fuseTerm (hc : κ c = SiteKind.asterisk) (he : κ e = SiteKind.asterisk)
    (hce : c ≠ e) {s q : S} (hsc : s ≠ c) (hse : s ≠ e) (hqc : q ≠ c) (hqe : q ≠ e)
    (D : TangleDiagram S) (a b : D.L) :
    markOne κ c e hc he hce (fuseTerm k κ s q D a b)
      = ∑ l ∈ (D.legs c).toFinset, fuseTerm k κ s q (D.recolour c e {l}) a b := by
  have hs : ∀ l : D.L, (D.recolour c e {l}).legs s = D.legs s := fun l =>
    D.recolourLegs_of_ne {l} hsc hse
  have hq : ∀ l : D.L, (D.recolour c e {l}).legs q = D.legs q := fun l =>
    D.recolourLegs_of_ne {l} hqc hqe
  by_cases hab : a ≠ b
  · by_cases hm : a ∈ D.legs s ∧ b ∈ D.legs q
    · have hb : b ∉ D.legs c := fun h => D.legs_disjoint q c hqc hm.2 h
      rw [fuseTerm_of_ne D hab hm.1 hm.2, markOne_of]
      refine (markSum_fuse D a b hab hb).trans (Finset.sum_congr rfl fun l _ => ?_)
      exact (fuseTerm_of_ne (D.recolour c e {l}) hab ((hs l).symm ▸ hm.1)
        ((hq l).symm ▸ hm.2)).symm
    · rw [not_and_or] at hm
      rcases hm with hm | hm
      · rw [fuseTerm_of_notMem_left D hm, map_zero]
        refine (Finset.sum_eq_zero fun l _ => ?_).symm
        exact fuseTerm_of_notMem_left (D.recolour c e {l}) fun h => hm ((hs l) ▸ h)
      · rw [fuseTerm_of_notMem_right D hm, map_zero]
        refine (Finset.sum_eq_zero fun l _ => ?_).symm
        exact fuseTerm_of_notMem_right (D.recolour c e {l}) fun h => hm ((hq l) ▸ h)
  · have e0 : fuseTerm k κ s q D a b = 0 := dif_neg hab
    rw [e0, map_zero]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    exact dif_neg hab

/-- The marking map lowers the number of legs of colour `c` by one and raises the number of legs
of colour `e` by one: it maps the span for a condition `P` into the span for a condition `Q` that
holds for the numbers of legs so obtained. -/
theorem markOne_mem_legSpan (hc : κ c = SiteKind.asterisk) (he : κ e = SiteKind.asterisk)
    (hce : c ≠ e) {P Q : (S → ℕ) → Prop} {x : TangleSpace k κ} (hx : x ∈ legSpan κ P)
    (h : ∀ n m, P n → m c + 1 = n c → m e = n e + 1 → (∀ d, d ≠ c → d ≠ e → m d = n d) → Q m) :
    markOne κ c e hc he hce x ∈ legSpan κ Q := by
  refine map_mem_of_mem_legSpan (markOne κ c e hc he hce) (legSpan κ Q) (fun D hD => ?_) hx
  rw [markOne_of]
  refine Submodule.sum_mem _ fun l hl => ?_
  have hl' : l ∈ D.legs c := List.mem_toFinset.mp hl
  exact of_mem_legSpan (D.recolour c e {l}) (h _ _ hD
    (numLegs_recolour_singleton_left D hce hl') (numLegs_recolour_singleton_right D hce hl')
    fun d hdc hde => numLegs_recolour_of_ne D {l} hdc hde)

/-- The marking of the strut from a site `d` to the colour `c` is the strut from `d` to `e`. -/
theorem markOne_of_struts_right {d : S} (hc : κ c = SiteKind.asterisk)
    (he : κ e = SiteKind.asterisk) (hce : c ≠ e) (hdc : d ≠ c) (hde : d ≠ e) :
    markOne κ c e hc he hce (of k κ (struts d c hdc 1)) = of k κ (struts d e hde 1) := by
  rw [markOne_of_of_legs_eq_singleton hc he hce (struts_one_legs_right hdc)]
  exact of_iso (iso_struts_recolour κ hdc hde hce)

/-- The marking of a strut without end at the colour `c` vanishes. -/
theorem markOne_of_struts_of_ne {d d' : S} (hc : κ c = SiteKind.asterisk)
    (he : κ e = SiteKind.asterisk) (hce : c ≠ e) (hdd' : d ≠ d') (hdc : d ≠ c) (hd'c : d' ≠ c) :
    markOne κ c e hc he hce (of k κ (struts d d' hdd' 1)) = 0 :=
  markOne_of_of_legs_eq_nil hc he hce (struts_legs_of_ne d d' hdd' 1 (Ne.symm hdc) (Ne.symm hd'c))

section algebra

variable [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- The marking of the product of the classes of two diagrams: one leg of either factor is
marked. -/
theorem markOne_of_mul_of (hc : κ c = SiteKind.asterisk) (he : κ e = SiteKind.asterisk)
    (hce : c ≠ e) (D E : TangleDiagram S) :
    markOne (k := k) κ c e hc he hce (of k κ D * of k κ E)
      = markOne κ c e hc he hce (of k κ D) * of k κ E
        + of k κ D * markOne κ c e hc he hce (of k κ E) := by
  have hfin : (List.toFinset ((D.legs c).map Sum.inl ++ (E.legs c).map Sum.inr) :
      Finset (D.L ⊕ E.L)) = (D.legs c).toFinset.disjSum (E.legs c).toFinset := by
    ext a
    rcases a with a | a <;> simp
  have h1 : ∀ a : D.L, of k κ ((D.stack E).recolour c e {Sum.inl a})
      = of k κ (D.recolour c e {a}) * of k κ E := by
    intro a
    have h := of_iso (k := k) (iso_recolour_stack D E c e (Or.inl he) {a} ∅)
    rw [Finset.disjSum_empty, Finset.map_singleton, recolour_empty] at h
    rw [of_mul_of]
    exact h
  have h2 : ∀ b : E.L, of k κ ((D.stack E).recolour c e {Sum.inr b})
      = of k κ D * of k κ (E.recolour c e {b}) := by
    intro b
    have h := of_iso (k := k) (iso_recolour_stack D E c e (Or.inl he) ∅ {b})
    rw [Finset.empty_disjSum, Finset.map_singleton, recolour_empty] at h
    rw [of_mul_of]
    exact h
  rw [of_mul_of, markOne_of, markOne_of, markOne_of, Finset.sum_mul, Finset.mul_sum]
  change ∑ l ∈ (List.toFinset ((D.legs c).map Sum.inl ++ (E.legs c).map Sum.inr) :
    Finset (D.L ⊕ E.L)), of k κ ((D.stack E).recolour c e {l}) = _
  rw [hfin, Finset.sum_disjSum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => h1 a)
    (Finset.sum_congr rfl fun b _ => h2 b)

/-- The marking map is a derivation of the stacking product. -/
theorem markOne_mul (hc : κ c = SiteKind.asterisk) (he : κ e = SiteKind.asterisk) (hce : c ≠ e)
    (x y : TangleSpace k κ) :
    markOne κ c e hc he hce (x * y)
      = markOne κ c e hc he hce x * y + x * markOne κ c e hc he hce y := by
  induction x using induction_on with
  | h0 => rw [zero_mul, map_zero, zero_mul, zero_mul, add_zero]
  | hof D =>
    induction y using induction_on with
    | h0 => rw [mul_zero, map_zero, mul_zero, mul_zero, add_zero]
    | hof E => exact markOne_of_mul_of hc he hce D E
    | hadd y z hy hz => rw [mul_add, map_add, hy, hz, map_add, mul_add, mul_add]; abel
    | hsmul r y hy =>
      rw [mul_smul_comm, map_smul, hy, map_smul, mul_smul_comm, mul_smul_comm, smul_add]
  | hadd x z hx hz => rw [add_mul, map_add, hx, hz, map_add, add_mul, add_mul]; abel
  | hsmul r x hx =>
    rw [smul_mul_assoc, map_smul, hx, map_smul, smul_mul_assoc, smul_mul_assoc, smul_add]

/-- The marking map commutes with the sum of all mergings at two colours other than `c` and
`e`. -/
theorem fuseSum_markOne {s q : S} (hc : κ c = SiteKind.asterisk) (he : κ e = SiteKind.asterisk)
    (hce : c ≠ e) (hs : κ s = SiteKind.asterisk) (hq : κ q = SiteKind.asterisk) (hsc : s ≠ c)
    (hse : s ≠ e) (hqc : q ≠ c) (hqe : q ≠ e) (x : TangleSpace k κ) :
    fuseSum κ s q hs hq (markOne κ c e hc he hce x)
      = markOne κ c e hc he hce (fuseSum κ s q hs hq x) := by
  induction x using induction_on with
  | h0 => rw [map_zero, map_zero, map_zero]
  | hof D =>
    rw [markOne_of, map_sum, fuseSum_of]
    unfold TangleDiagram.fuseSum
    rw [map_sum]
    have h1 : ∀ l ∈ (D.legs c).toFinset, fuseSum κ s q hs hq (of k κ (D.recolour c e {l}))
        = ∑ b : D.L, ∑ a : D.L, fuseTerm k κ s q (D.recolour c e {l}) a b :=
      fun l _ => fuseSum_of κ s q hs hq (D.recolour c e {l})
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => (markOne_fuseTerm hc he hce hsc hse hqc hqe D a b).symm
  | hadd x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, map_smul, map_smul, hx]

/-- On a diagram without legs of the colour `e`: the sum of all mergings of the legs of colour
`q` into the legs of colour `c` is obtained by marking one leg of colour `c` by `e`, merging the
legs of colour `q` into the legs of colour `e`, and giving the colour `c` back to the legs of
colour `e`. -/
theorem fuseSum_of_eq_recolourAll_fuseSum_markOne {q : S} (hc : κ c = SiteKind.asterisk)
    (he : κ e = SiteKind.asterisk) (hce : c ≠ e) (hq : κ q = SiteKind.asterisk) (hqc : q ≠ c)
    (hqe : q ≠ e) (D : TangleDiagram S) (hD : D.legs e = []) :
    fuseSum κ c q hc hq (of k κ D)
      = recolourAll κ e c he hc (Ne.symm hce)
          (fuseSum κ e q he hq (markOne κ c e hc he hce (of k κ D))) := by
  have key : ∀ l ∈ (D.legs c).toFinset,
      recolourAll κ e c he hc (Ne.symm hce) (fuseSum κ e q he hq (of k κ (D.recolour c e {l})))
        = ∑ b : D.L, fuseTerm k κ c q D l b := by
    intro l hl
    have hl' : l ∈ D.legs c := List.mem_toFinset.mp hl
    have hle : l ∈ (D.recolour c e {l}).legs e :=
      (D.mem_recolourLegs c e {l} e l).mpr (Or.inr ⟨rfl, hl', Finset.mem_singleton_self l⟩)
    have hq' : (D.recolour c e {l}).legs q = D.legs q := D.recolourLegs_of_ne {l} hqc hqe
    rw [fuseSum_of]
    unfold TangleDiagram.fuseSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun (b : D.L) _ => ?_
    have hsum : ∑ a : D.L, fuseTerm k κ e q (D.recolour c e {l}) a b
        = fuseTerm k κ e q (D.recolour c e {l}) l b := by
      refine Finset.sum_eq_single l (fun a _ hal => ?_) (fun h => absurd (Finset.mem_univ _) h)
      refine fuseTerm_of_notMem_left (D.recolour c e {l}) fun h => hal ?_
      rcases (D.mem_recolourLegs c e {l} e a).mp h with ⟨h1, -⟩ | ⟨-, -, h3⟩
      · rw [hD] at h1
        exact absurd h1 List.not_mem_nil
      · exact Finset.mem_singleton.mp h3
    refine (congrArg (recolourAll κ e c he hc (Ne.symm hce)) hsum).trans ?_
    by_cases hlb : l ≠ b
    · by_cases hb : b ∈ D.legs q
      · have e1 : fuseTerm k κ e q (D.recolour c e {l}) l b
            = of k κ ((D.recolour c e {l}).fuse l b hlb) :=
          fuseTerm_of_ne (D.recolour c e {l}) hlb hle (hq'.symm ▸ hb)
        have e2 : fuseTerm k κ c q D l b = of k κ (D.fuse l b hlb) :=
          fuseTerm_of_ne D hlb hl' hb
        refine (congrArg (recolourAll κ e c he hc (Ne.symm hce)) e1).trans (Eq.trans ?_ e2.symm)
        exact (recolourAll_of he hc (Ne.symm hce) _).trans
          (of_iso (iso_fuse_recolour_recolour κ D hce (Or.inl hc) hD hlb))
      · have e1 : fuseTerm k κ e q (D.recolour c e {l}) l b = 0 :=
          fuseTerm_of_notMem_right (D.recolour c e {l}) fun h => hb (hq' ▸ h)
        have e2 : fuseTerm k κ c q D l b = 0 := fuseTerm_of_notMem_right D hb
        exact (congrArg _ e1).trans ((map_zero _).trans e2.symm)
    · have e0 : fuseTerm k κ e q (D.recolour c e {l}) l b = 0 := dif_neg hlb
      have e1 : fuseTerm k κ c q D l b = 0 := dif_neg hlb
      exact (congrArg _ e0).trans ((map_zero _).trans e1.symm)
  rw [markOne_of, map_sum, map_sum, Finset.sum_congr rfl key, fuseSum_of]
  unfold TangleDiagram.fuseSum
  rw [Finset.sum_comm]
  refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_).symm
  exact Finset.sum_eq_zero fun b _ =>
    fuseTerm_of_notMem_left D fun h => ha (List.mem_toFinset.mpr h)

/-- The sum of all mergings of the legs of colour `q` into the legs of colour `c`, on
combinations of diagrams without legs of a third colour `e`: mark one leg of colour `c` by `e`,
merge the legs of colour `q` into the legs of colour `e`, and give the colour `c` back to the
legs of colour `e`. -/
theorem fuseSum_eq_recolourAll_fuseSum_markOne {q : S} (hc : κ c = SiteKind.asterisk)
    (he : κ e = SiteKind.asterisk) (hce : c ≠ e) (hq : κ q = SiteKind.asterisk) (hqc : q ≠ c)
    (hqe : q ≠ e) {x : TangleSpace k κ} (hx : x ∈ legSpan κ (fun n => n e = 0)) :
    fuseSum κ c q hc hq x
      = recolourAll κ e c he hc (Ne.symm hce)
          (fuseSum κ e q he hq (markOne κ c e hc he hce x)) := by
  refine Submodule.span_induction (p := fun x _ => fuseSum κ c q hc hq x
    = recolourAll κ e c he hc (Ne.symm hce) (fuseSum κ e q he hq (markOne κ c e hc he hce x)))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, hD, rfl⟩
    exact fuseSum_of_eq_recolourAll_fuseSum_markOne hc he hce hq hqc hqe D
      (List.length_eq_zero_iff.mp hD)
  · simp only [map_zero]
  · intro a b _ _ ha hb
    simp only [map_add, ha, hb]
  · intro r a _ ha
    simp only [map_smul, ha]

end algebra

end TangleSpace

end Jacobi

end
