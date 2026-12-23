import Canon.Lemmas.Kontsevich.Combinatorial.BracketEvents
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramValue
import Canon.Lemmas.Kontsevich.Combinatorial.LevelPrefix
import Canon.Lemmas.Links2.BracketedBraid.Diagram

/-!
# The integrals of bracketed braids

For an associator the integral of a diagram of a braid is its value under the representation of the
braid group that the associator gives, up to the elements that move the brackets above and below to
`((x x) ⋯) x`.

## Main definitions

* `Published2.Links.BracketedBraid.braid`: the braid of a list of letters.
* `Published2.Links.BracketedBraid.strandSeries`: series of chord diagrams on strands as values of
  integrals.

## Main results

* `Published2.Links.BracketedBraid.IsBraid.integral_eq`: the integral of a braid.
-/

namespace Published2.Links.BracketedBraid

open Kontsevich (Level)
open Kontsevich.Level (Shape)
open Kontsevich.Level.Shape (pair leftWord rightWord)
open NonAssocWord (substAt)
open SemidirectProduct
open StandardForms.AssociatorIndependence
open StrandChord StrandChord.CompletedChordAlgebra
open StrandChord.MonomialCoherence StrandChord.SlicedPlat

variable {n : ℕ} {S : List Level} {u v : NonAssocWord Bool}

/-- The position of a point on its strand. -/
theorem idxOf_arc {i : ℕ} {x : ℕ × ℕ} (hx : x ∈ arc S i) : (arc S i).idxOf x = S.length - x.1 := by
  obtain ⟨h1, h2⟩ := mem_arc.1 hx
  have hl : S.length - x.1 < (arc S i).length := by
    rw [arc, List.length_map, List.length_range]
    omega
  have e : (arc S i)[S.length - x.1] = x := by
    simp only [arc, List.getElem_map, List.getElem_range]
    rw [Nat.sub_sub_self h1]
    exact Prod.ext rfl h2.symm
  conv_lhs => rw [← e]
  exact (nodup_arc i).idxOf_getElem _ _

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The place of a strand on the cut above a level. -/
def place (ls : List Shape) (w : ℕ) (c : Fin n ⊕ Fin 0) : Option (Fin w) :=
  c.elim (fun i : Fin n => if h : upperEnd ls i < w then some ⟨upperEnd ls i, h⟩ else none)
    Fin.elim0

/-- The product of a tangle whose strands run from the bottom to the top: the elements of its
levels, each placed on the strands through the level. -/
theorem composite_eq (T : TangleDiagram u v n 0)
    (hS : ∀ l ∈ Level.shapes T.slices, IsBraidShape n l)
    (hd : cutDirs u T.slices = List.replicate (T.slices.length + 1) (List.replicate n true))
    (hw : ∀ i : Fin n, T.walk (.inl i) = arc T.slices i) (Φ : CompletedChordAlgebra R (Fin 3)) :
    T.composite Φ = (List.ofFn fun j : Fin T.slices.length =>
      pull R (place ((Level.shapes T.slices).drop j) T.slices[j].shape.width)
        (Shape.value Φ T.slices[j].shape)).prod := by
  have hc : ∀ s : T.Strand, ∃ i : Fin n, T.componentAt s = .inl i ∧ s.1 ∈ arc T.slices i :=
    fun s => by
      obtain ⟨i, hi⟩ := exists_mem_arc hS hd s.2
      exact ⟨i, T.componentAt_eq s (hw i ▸ hi), hi⟩
  set p : T.Strand → (Fin n ⊕ Fin 0) × ℕ := fun s => (T.componentAt s, T.slices.length - s.1.1)
    with hp
  have hinj : Function.Injective p := fun s t hst => by
    obtain ⟨i, hi, hi'⟩ := hc s
    obtain ⟨j, hj, hj'⟩ := hc t
    have h1 := congrArg Prod.fst hst
    have h2 := congrArg Prod.snd hst
    simp only [hp, hi, hj, Sum.inl.injEq] at h1 h2
    subst h1
    obtain ⟨a1, a2⟩ := mem_arc.1 hi'
    obtain ⟨b1, b2⟩ := mem_arc.1 hj'
    have h3 : s.1.1 = t.1.1 := by omega
    exact Subtype.ext (Prod.ext h3 (by rw [a2, b2, h3]))
  have h0 : T.composite Φ = glue R p (fun _ => false) (List.ofFn (T.levelValue Φ)).prod := by
    rw [TangleDiagram.composite]
    congr 1
    congr 1
    · funext s
      obtain ⟨i, hi, hi'⟩ := hc s
      rw [hp]
      simp only
      rw [hi, hw, idxOf_arc hi']
    · funext s
      obtain ⟨h1, h2⟩ := (mem_allPoints hd).1 s.2
      rw [isUpAt_eq hd h1 h2]
      rfl
  have hsupp : ∀ j : Fin T.slices.length,
      SupportedOn R {s : T.Strand | s.1.1 = (j : ℕ)} (T.levelValue Φ j) := fun j =>
    (supportedOn_pull _ _).mono fun s hs => by
      by_contra hne
      exact hs (dif_neg fun h => hne h.1)
  -- the levels are glued one after another
  have hprod : ∀ l : List (Fin T.slices.length), l.Pairwise (· < ·) →
      glue R p (fun _ => false) (l.map (T.levelValue Φ)).prod =
          (l.map fun j => glue R p (fun _ => false) (T.levelValue Φ j)).prod ∧
        SupportedOn R {s : T.Strand | ∃ j ∈ l, s.1.1 = ((j : Fin T.slices.length) : ℕ)}
          (l.map (T.levelValue Φ)).prod := by
    intro l hl
    induction l with
    | nil =>
      refine ⟨glue_one hinj _, ?_⟩
      have h1 := supportedOn_pull (R := R) (fun _ : T.Strand => (none : Option (Fin 1))) 1
      rw [map_one] at h1
      exact h1.mono fun s hs => absurd rfl hs
    | cons a l ih =>
      rw [List.pairwise_cons] at hl
      obtain ⟨h1, h2⟩ := ih hl.2
      simp only [List.map_cons, List.prod_cons]
      refine ⟨?_, ((hsupp a).mono ?_).mul (h2.mono ?_)⟩
      · rw [glue_mul_of_supportedOn hinj ?_ (hsupp a) h2, h1]
        rintro s hs t ⟨j, hj, ht⟩ -
        have := hl.1 j hj
        have := j.isLt
        simp only [Set.mem_ofPred_eq] at hs
        refine Or.inl ?_
        show T.slices.length - t.1.1 < T.slices.length - s.1.1
        omega
      · exact fun s hs => ⟨a, List.mem_cons_self, hs⟩
      · exact fun s ⟨j, hj, ht⟩ => ⟨j, List.mem_cons_of_mem _ hj, ht⟩
  rw [h0, List.ofFn_eq_map, (hprod _ (List.pairwise_lt_finRange _)).1, List.ofFn_eq_map]
  refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
  -- one level
  have hj' : (j : ℕ) < (Level.shapes T.slices).length := by simp [Level.shapes]
  have hb : IsBraidShape n T.slices[j].shape :=
    hS _ (List.mem_map.2 ⟨_, List.getElem_mem j.2, rfl⟩)
  have hwid : T.slices[j].shape.width = n := hb.above_length
  let e : Fin T.slices[j].shape.width → T.Strand := fun i =>
    ⟨((j : ℕ), i), (mem_allPoints hd).2 ⟨j.2.le, i.2.trans_eq hwid⟩⟩
  have he : ∀ (s : T.Strand) (i : Fin T.slices[j].shape.width),
      ((if h : s.1.1 = (j : ℕ) ∧ s.1.2 < T.slices[j].shape.width then some (⟨s.1.2, h.2⟩ : Fin _)
        else none) = some i) ↔ e i = s := by
    intro s i
    have hi := i.isLt
    split_ifs with h
    · simp only [Option.some.injEq, Fin.ext_iff, Subtype.ext_iff, Prod.ext_iff, e]
      omega
    · simp only [false_iff, Subtype.ext_iff, Prod.ext_iff, e]
      rintro ⟨h1, h2⟩
      exact h ⟨h1.symm, h2 ▸ hi⟩
  rw [TangleDiagram.levelValue, glue_pull_of_injective he hinj]
  refine Eq.trans ?_ (congrArg (pull R _)
    (glue_self R (fun _ => T.slices.length - (j : ℕ)) (Shape.value Φ T.slices[j].shape)))
  refine (pull_glue_of_injective (e := fun i => T.componentAt (e i)) (fun c i => ?_)
    (fun a b hab => (Prod.mk.inj hab).1) _ _).symm.trans rfl
  have hi := i.2
  obtain a | a := c
  · have h1 : T.componentAt (e i) = .inl a ↔
        (i : ℕ) = upperEnd ((Level.shapes T.slices).drop j) a := by
      constructor
      · intro h
        obtain ⟨b, hb, hb'⟩ := hc (e i)
        rw [h, Sum.inl.injEq] at hb
        exact hb ▸ (mem_arc.1 hb').2
      · exact fun h => T.componentAt_eq _ (hw a ▸ mem_arc.2 ⟨j.2.le, h⟩)
    rw [h1, place, Sum.elim_inl]
    split_ifs with h
    · rw [Option.some_inj, Fin.ext_iff, eq_comm]
    · exact ⟨fun h => absurd h (by simp), fun h' => absurd (h' ▸ hi) h⟩
  · exact a.elim0

/-- The elements of the levels, on the strands numbered by their lower ends. -/
noncomputable def levelsValue (Φ : CompletedChordAlgebra R (Fin 3)) (n : ℕ) :
    List Shape → CompletedChordAlgebra R (Fin n ⊕ Fin 0)
  | [] => 1
  | l :: ls => pull R (place (l :: ls) l.width) (Shape.value Φ l) * levelsValue Φ n ls

/-- The product of the elements of the levels, one level after another. -/
theorem prod_eq_levelsValue (Φ : CompletedChordAlgebra R (Fin 3)) (n : ℕ) (S : List Level) :
    (List.ofFn fun j : Fin S.length => pull R (place (n := n) ((Level.shapes S).drop j)
      S[j].shape.width) (Shape.value Φ S[j].shape)).prod = levelsValue Φ n (Level.shapes S) := by
  induction S with
  | nil => rfl
  | cons l S ih =>
    rw [List.ofFn_succ, List.prod_cons]
    exact congrArg (pull R (place (Level.shapes (l :: S)) l.shape.width)
      (Shape.value Φ l.shape) * ·) ih

/-- The braid of a list of letters. -/
noncomputable def braid (n : ℕ) (l : List (ℕ × Bool)) : Braid.BraidGroup n :=
  (l.map fun x => if x.2 then letterBraid n x.1 else (letterBraid n x.1)⁻¹).prod

/-- The braid of two words, one after the other. -/
theorem braid_append (l l' : List (ℕ × Bool)) : braid n (l ++ l') = braid n l * braid n l' := by
  rw [braid, List.map_append, List.prod_append]
  rfl

/-- One more level at the top. -/
theorem levelsValue_cons {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ) {l : Shape}
    {ls : List Shape} (hl : l.above.length = n) {p s : Equiv.Perm (Fin n)}
    {x : (CompletedChordAlgebra R (Fin n))ˣ} (hp : ∀ i : Fin n, (p i : ℕ) = l.thru i)
    (hs : ∀ i : Fin n, (s i : ℕ) = upperEnd ls i)
    (hx : levelsValue Φ n ls = pull R (fun c => c.elim some Fin.elim0) x.val) :
    (∀ i : Fin n, ((p * s) i : ℕ) = upperEnd (l :: ls) i) ∧
      levelsValue Φ n (l :: ls) = pull R (fun c => c.elim some Fin.elim0)
        (permAut R (Fin n) (p * s)⁻¹ (l.chordsEl h n 0) * x).val := by
  have h1 : ∀ i : Fin n, ((p * s) i : ℕ) = upperEnd (l :: ls) i := fun i =>
    (hp (s i)).trans (congrArg l.thru (hs i))
  refine ⟨h1, ?_⟩
  rw [levelsValue, hx, Units.val_mul, map_mul, permAut_apply, val_pullU,
    Shape.val_chordsEl h (by omega), pull_pull, pull_pull]
  refine congrArg (fun f => pull R f _ * _) (funext fun c => ?_)
  obtain i | i := c
  · have h2 : ((p * s)⁻¹.symm i : Fin n) = (p * s) i := rfl
    have h3 : ((p * s) i : ℕ) < l.width := hl.symm ▸ ((p * s) i).2
    rw [place, Sum.elim_inl, Sum.elim_inl, Option.bind_some, Option.bind_some, h2,
      dif_pos (h1 i ▸ h3), eq_comm, Shape.block_eq_some_iff]
    exact (h1 i).trans (by simp)
  · exact i.elim0

/-- The value of a crossing is that of its letter under the representation of the braid group. -/
theorem eventValue_cross_zero {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ) (i : ℕ)
    (b : Bool) (m : ℕ) : eventValue n h (.cross i b) 0 m = braidRep h n (braid n [(i, b)]) := by
  have hk : keepAbove n (2 * 0) = some := funext fun c => if_neg (Nat.not_lt_zero _)
  have he : eventBraid n (.cross i b) 0 m = braid n [(i, b)] := by
    rw [braid, List.map_singleton, List.prod_singleton, eventBraid, Nat.mul_zero, Nat.zero_add]
  rw [eventValue, he, hk, pullU_some, inl_left_mul_inr_right]

/-- A crossing, moved past the brackets of its level. -/
theorem crossingEl_mul_combWord {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ)
    (pos : Bool) (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) (hn : t.length + 1 ≤ n) :
    crossingEl i pos * inl (combWord h n 0 (substAt pair t i) 0) =
      inl (combWord h n 0 (substAt pair t i) 0) * braidRep h n (braid n [(i, pos)]) := by
  have hc := crossing_mul_combWord h i pos 0 0 t hi (N := n) (by omega)
  rw [eventValue_cross_zero] at hc
  simp only [Nat.mul_zero, Nat.zero_add] at hc
  exact hc

/-- The exchange of two neighbours is an involution. -/
theorem sw_mul_self (i : ℕ) : sw n i * sw n i = 1 :=
  (congrArg (· * sw n i) (sw_symm i)).symm.trans (inv_mul_cancel (sw n i))

/-- **A letter in brackets** with the element `c`: the brackets are moved by `g` to others in which
the two strands form a pair, the strands cross, and the brackets are moved back. -/
theorem inr_sw_mul_inl {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ) (pos : Bool)
    {t : FreeMagma Unit} {i : ℕ} (hi : i < t.length) (hn : t.length + 1 ≤ n)
    {c g : (CompletedChordAlgebra R (Fin n))ˣ}
    (hg : g * combWord h n 0 (substAt pair t i) 0 = c) :
    (inr (sw n i) * inl (permAut R (Fin n) (sw n i) g *
        (if pos then rPair n i else (rPair n i)⁻¹) * g⁻¹) : Strands R n) =
      inl c * braidRep h n (braid n [(i, pos)]) * (inl c)⁻¹ := by
  have h1 : (inr (sw n i) * inl (permAut R (Fin n) (sw n i) g *
        (if pos then rPair n i else (rPair n i)⁻¹) * g⁻¹) : Strands R n) =
      inl g * crossingEl i pos * (inl g)⁻¹ := by
    have h2 : permAut R (Fin n) (sw n i) (permAut R (Fin n) (sw n i) g) = g := by
      rw [← MulAut.mul_apply, ← map_mul, sw_mul_self, map_one, MulAut.one_apply]
    have h3 : permAut R (Fin n) (sw n i) (if pos then rPair n i else (rPair n i)⁻¹) =
        if pos then rPair n i else (rPair n i)⁻¹ := by
      split_ifs
      · exact permAut_sw_rPair i
      · rw [map_inv, permAut_sw_rPair]
    rw [map_mul inl, map_mul inl, ← mul_assoc, ← mul_assoc, inr_mul_inl, h2, mul_assoc (inl g),
      inr_mul_inl, h3, map_inv]
    rfl
  rw [h1, ← hg, map_mul inl, mul_assoc (inl g) _ (braidRep h n _),
    ← crossingEl_mul_combWord h pos t i hi hn]
  group

omit [Algebra ℚ R] in
/-- Two braids in the same brackets, one after the other. -/
theorem inr_mul_inl_mul {p s : Equiv.Perm (Fin n)} {x y : (CompletedChordAlgebra R (Fin n))ˣ}
    {g a b : Strands R n} (hx : inr p * inl x = g * a * g⁻¹) (hy : inr s * inl y = g * b * g⁻¹) :
    inr (p * s) * inl (permAut R (Fin n) s⁻¹ x * y) = g * (a * b) * g⁻¹ := by
  have h1 : (inl x * inr s : Strands R n) = inr s * inl (permAut R (Fin n) s⁻¹ x) := by
    rw [inr_mul_inl, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  calc _ = inr p * (inr s * inl (permAut R (Fin n) s⁻¹ x)) * inl y := by
        rw [map_mul, map_mul]
        simp only [mul_assoc]
    _ = inr p * inl x * (inr s * inl y) := by
        rw [← h1]
        simp only [mul_assoc]
    _ = _ := by
        rw [hx, hy]
        group

/-- **The levels of a bracketed braid.** The product of their elements, on the strands numbered by
their lower ends, is the value of the braid under the representation of the associator, between the
elements that carry the brackets above and below to the left-normed ones. -/
theorem IsLevels.exists_value {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ)
    {ls : List Shape} {w w' : NonAssocWord Unit} {l : List (ℕ × Bool)} (hl : IsLevels ls w w' l)
    (hn : w.length = n) :
    ∃ (s : Equiv.Perm (Fin n)) (x : (CompletedChordAlgebra R (Fin n))ˣ),
      (∀ i : Fin n, (s i : ℕ) = upperEnd ls i) ∧
      levelsValue Φ n ls = pull R (fun c => c.elim some Fin.elim0) x.val ∧
      inr s * inl x = inl (combWord h n 0 w 0) * braidRep h n (braid n l) *
        (inl (combWord h n 0 w' 0))⁻¹ := by
  have key : ∀ (p s : Equiv.Perm (Fin n)) (c x : (CompletedChordAlgebra R (Fin n))ˣ),
      (inr (p * s) * inl (permAut R (Fin n) (p * s)⁻¹ c * x) : Strands R n) =
        inl c * inr p * (inr s * inl x) := fun p s c x => by
    rw [map_mul inl, ← mul_assoc, inr_mul_inl, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel,
      map_one, MulAut.one_apply, map_mul inr]
    group
  induction hl with
  | nil w =>
    refine ⟨1, 1, fun i => rfl, (map_one _).symm, ?_⟩
    simp [braid]
  | @crossing pos t i hi ls w' l _ ih =>
    obtain ⟨s, x, hs, hx, hg⟩ := ih hn
    have hlen := NonAssocWord.length_substAt pair t i hi
    have hp2 : pair.length = 2 := rfl
    have hin : i + 1 < n := by omega
    obtain ⟨h1, h2⟩ := levelsValue_cons h (l := .crossing pos t i (hi := hi)) hn (p := sw n i)
      (fun j => sw_apply hin j) hs hx
    refine ⟨_, _, h1, h2, ?_⟩
    have hc : (inl ((Shape.crossing pos t i (hi := hi)).chordsEl h n 0) * inr (sw n i) :
        Strands R n) = crossingEl i pos := by
      rw [Shape.chordsEl, crossingEl, Nat.mul_zero, Nat.zero_add]
    rw [key, hg, ← List.singleton_append, braid_append, map_mul, ← mul_assoc, ← mul_assoc, hc,
      crossingEl_mul_combWord h pos t i hi (by omega)]
    group
  | @move rev t i A B C hi ls w' l _ ih =>
    obtain ⟨e1, e2⟩ := Shape.width_move rev t i A B C hi
    change (substAt (if rev then leftWord A B C else rightWord A B C) t i).length + 1 = _ at e1
    change (substAt (if rev then rightWord A B C else leftWord A B C) t i).length + 1 = _ at e2
    obtain ⟨s, x, hs, hx, hg⟩ := ih (by omega)
    obtain ⟨h1, h2⟩ := levelsValue_cons h (l := .move rev t i A B C (hi := hi)) hn (p := 1)
      (fun j => rfl) hs hx
    refine ⟨_, _, h1, h2, ?_⟩
    have hm := combWord_substAt_move h (N := n) 0 t i A B C hi (by omega)
    rw [Nat.zero_add] at hm
    have hc : (Shape.move rev t i A B C (hi := hi)).chordsEl h n 0 *
        combWord h n 0 (substAt (if rev then rightWord A B C else leftWord A B C) t i) 0 =
          combWord h n 0 (substAt (if rev then leftWord A B C else rightWord A B C) t i) 0 := by
      have hc' : (Shape.move rev t i A B C (hi := hi)).chordsEl h n 0 =
        if rev then (assocAt h n (2 * 0 + i) A.length B.length C.length)⁻¹
          else assocAt h n (2 * 0 + i) A.length B.length C.length := rfl
      rw [Nat.mul_zero, Nat.zero_add] at hc'
      rw [hc']
      cases rev
      · exact hm.symm
      · exact inv_mul_eq_iff_eq_mul.2 hm
    rw [key, hg, map_one, mul_one, ← mul_assoc, ← mul_assoc, ← map_mul inl, hc]

/-- Series of chord diagrams on `n` strands as series on the skeleton of a tangle with `n` arcs and
no circles. -/
noncomputable def strandSeries (R : Type*) [CommRing R] (n : ℕ) :
    CompletedChordAlgebra R (Fin n) ≃ₗ[R] TangleSeries R n 0 :=
  LinearEquiv.ofBijective
    (TangleSeries.mk.comp (pull R fun c : Fin n ⊕ Fin 0 => c.elim some Fin.elim0).toLinearMap) <| by
      have h0 : seriesRotationRel R n 0 = ⊥ := by
        refine (Submodule.eq_bot_iff _).2 fun x hx => GradedCompletion.ext fun d => ?_
        have h1 := (Submodule.mem_iInf _).1 hx d
        rw [Submodule.mem_comap, rotationRel, Submodule.span_eq_bot.2, Submodule.mem_bot] at h1
        · rw [h1, map_zero]
        · rintro _ ⟨_, j, -, -⟩
          exact j.elim0
      have h2 : ∀ x : CompletedChordAlgebra R (Fin n),
          pull R (fun i => some (Sum.inl i : Fin n ⊕ Fin 0))
            (pull R (fun c : Fin n ⊕ Fin 0 => c.elim some Fin.elim0) x) = x := fun x => by
        rw [pull_pull]
        exact pull_some R x
      have h3 : ∀ x : CompletedChordAlgebra R (Fin n ⊕ Fin 0),
          pull R (fun c : Fin n ⊕ Fin 0 => c.elim some Fin.elim0)
            (pull R (fun i => some (Sum.inl i : Fin n ⊕ Fin 0)) x) = x := fun x => by
        rw [pull_pull]
        refine (congrArg (fun f => pull R f x) (funext fun c => ?_)).trans (pull_some R x)
        obtain i | i := c
        · rfl
        · exact i.elim0
      refine ⟨fun x y hxy => ?_, fun z => ?_⟩
      · have h4 := (Submodule.Quotient.eq _).1 hxy
        rw [h0, Submodule.mem_bot, sub_eq_zero] at h4
        rw [← h2 x, ← h2 y]
        exact congrArg _ h4
      · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        exact ⟨pull R (fun i => some (Sum.inl i)) x, congrArg TangleSeries.mk (h3 x)⟩

/-- **The integral of a braid** is the series `x` if `x`, with a permutation of the strands, is the
value of the braid under the representation of the associator, between the elements that carry the
brackets above and below to `((x x) ⋯) x`. -/
theorem IsBraid.integral_eq {w w' : NonAssocWord Unit} {T : TangleDiagram (up w) (up w') n 0}
    {l : List (ℕ × Bool)} (hT : IsBraid T l) (hn : w.length = n)
    {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ) {s : Equiv.Perm (Fin n)}
    {x : (CompletedChordAlgebra R (Fin n))ˣ}
    (hx : inr s * inl x = inl (combWord h n 0 w 0) * braidRep h n (braid n l) *
      (inl (combWord h n 0 w' 0))⁻¹) : T.integral Φ = strandSeries R n x.val := by
  obtain ⟨s', x', -, h2, h3⟩ := hT.isLevels.exists_value h hn
  have hd := cutDirs_eq hT.isLevels T.joins
  have hS := hT.isLevels.isBraidShape.2
  rw [hn] at hd hS
  have h4 : (inr s * inl x : Strands R n) = inr s' * inl x' := hx.trans h3.symm
  obtain rfl : s = s' := by simpa using congrArg SemidirectProduct.right h4
  obtain rfl : x = x' := inl_injective (mul_left_cancel h4)
  rw [TangleDiagram.integral, composite_eq T hS hd (hT.walk_eq hn), prod_eq_levelsValue, h2]
  rfl

end Published2.Links.BracketedBraid
