/-
The closing map from chord diagrams on the edges of a link to chord diagrams on circles.
-/
import Canon.Lemmas.Kontsevich.Link.WordOrder
import Canon.Lemmas.Kontsevich.Invariance.TermHolonomy
import Canon.Lemmas.StrandChord.Closures

/-!
# The closing map of the edges of a link

The edges of a Morse link are strands, and a word of chords between the edges is a product of
chords in the algebra of chord diagrams on these strands.  The closing map `κ` of a link picture
turns the ascending edges upside down, joins the edges of each component to a closed curve, in
the cyclic order of the component, and takes the class in the space of unframed chord diagrams
on the circles of the components.  It is linear and respects the four-term relations, and on a
word of chords it gives the chord diagram of the word with its sign.  The term of degree `m` of
a link picture is the image under `κ` of the part of degree `m` of the holonomy of the
underlying picture.

* `Kontsevich.LinkInvariance.endpointWords_footCoord`: the Gauss code of the feet of a word.
* `Kontsevich.LinkInvariance.kappa`: the closing map.
* `Kontsevich.LinkInvariance.kappa_chordProd`: the closing map on a word of chords.
* `Kontsevich.LinkInvariance.LinkPicture.term_eq_kappa_hol`: the term of degree `m` through the
  holonomy.
-/

open ChordDiagram StrandChord KZAssociator

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {c m k : ℕ}

/-- The Gauss code of the feet of a word of chords between the edges of a link: the word of the
circle `i` lists the chords in the order in which the component meets their feet, edge after
edge in the order of the list of the component. -/
theorem endpointWords_footCoord (up : Fin c → Bool) (comp : Fin c → Fin k)
    (order : Fin k → List (Fin c)) (ho : ∀ e i, e ∈ order i ↔ comp e = i)
    (hnd : ∀ i, (order i).Nodup) (w : Fin m → Fin c × Fin c)
    (hw : ∀ j, (w j).1 ≠ (w j).2) (i : Fin k) :
    endpointWords (fun j b => (comp (bif b then (w j).2 else (w j).1),
        footCoord up (fun e => (order (comp e)).idxOf e) m j
          (bif b then (w j).2 else (w j).1))) i =
      ((order i).flatMap (edgeChords up w)).map Fin.val := by
  classical
  set rank : Fin c → ℕ := fun e => (order (comp e)).idxOf e with hrank
  set e : Fin m → Bool → Fin k × ℝ := fun j b => (comp (bif b then (w j).2 else (w j).1),
    footCoord up rank m j (bif b then (w j).2 else (w j).1)) with he
  set L : List (Fin m × Bool) := (order i).flatMap fun a =>
    (edgeChords up w a).map fun j => (j, decide ((w j).2 = a)) with hL
  -- the edge of a foot of `L`
  have hedge : ∀ a, ∀ j ∈ edgeChords up w a,
      (bif decide ((w j).2 = a) then (w j).2 else (w j).1) = a := by
    intro a j hj
    by_cases h2 : (w j).2 = a
    · simp [h2]
    · rcases mem_edgeChords.mp hj with h1 | h1
      · simp [h2, h1]
      · exact absurd h1 h2
  have hmem : ∀ x : Fin m × Bool, x ∈ L ↔ (e x.1 x.2).1 = i := by
    rintro ⟨j, b⟩
    rw [hL, List.mem_flatMap]
    constructor
    · rintro ⟨a, ha, hx⟩
      obtain ⟨j', hj', hx'⟩ := List.mem_map.mp hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx'
      show comp (bif decide ((w j').2 = a) then (w j').2 else (w j').1) = i
      rw [hedge a j' hj']
      exact (ho a i).mp ha
    · intro hx
      have hx' : comp (bif b then (w j).2 else (w j).1) = i := hx
      refine ⟨bif b then (w j).2 else (w j).1, (ho _ i).mpr hx', List.mem_map.mpr ⟨j, ?_, ?_⟩⟩
      · rw [mem_edgeChords]
        cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
      · cases b
        · have : ¬ (w j).2 = (w j).1 := fun h => hw j h.symm
          simp [this]
        · simp
  have hidx : (order i).Pairwise fun x x' => (order i).idxOf x < (order i).idxOf x' := by
    rw [List.pairwise_iff_getElem]
    intro p q hp hq hpq
    rw [(hnd i).idxOf_getElem p hp, (hnd i).idxOf_getElem q hq]
    exact hpq
  have hstrict : L.Pairwise fun x y => (e x.1 x.2).2 < (e y.1 y.2).2 := by
    rw [hL, List.pairwise_flatMap]
    refine ⟨fun a _ => ?_, hidx.imp_of_mem ?_⟩
    · rw [List.pairwise_map]
      refine (pairwise_edgeChords up w a).imp_of_mem ?_
      intro j j' hj hj' hjj'
      show footCoord up rank m j _ < footCoord up rank m j' _
      rw [hedge a j hj, hedge a j' hj']
      refine footCoord_lt_footCoord up rank j.2 j'.2 (Or.inr ⟨rfl, ?_⟩)
      split_ifs at hjj' ⊢
      · exact hjj'
      · exact hjj'
    · intro a a' ha ha' haa' x hx y hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hy
      show footCoord up rank m j _ < footCoord up rank m j' _
      rw [hedge a j hj, hedge a' j' hj']
      refine footCoord_lt_footCoord up rank j.2 j'.2 (Or.inl ?_)
      show (order (comp a)).idxOf a < (order (comp a')).idxOf a'
      rw [(ho a i).mp ha, (ho a' i).mp ha']
      exact haa'
  rw [endpointWords_eq_map_of_pairwise_lt e i hmem hstrict, hL, List.map_flatMap,
    List.map_flatMap]
  congr 1
  funext a
  rw [List.map_map]
  rfl

variable (R : Type*) [CommRing R]

/-- The closing map `κ` of a link picture: the ascending edges are turned upside down, the
edges of each component are joined to a closed curve in the cyclic order of the component, and
the class is taken in the space of unframed chord diagrams on the circles of the components. -/
def kappa (M : LinkPicture k) : ChordAlgebra R (Fin M.c) →ₗ[R] ReducedSpace R k :=
  Space.toReduced R k ∘ₗ ChordAlgebra.closures R M.comp M.order ∘ₗ
    ChordAlgebra.glue R (fun e : Fin M.c => (e, 0)) M.up

variable {R}

/-- The closing map on a product of chords between different edges: the class of the chord
diagram of the word, with the sign of the word. -/
theorem kappa_chordProd (M : LinkPicture k) (ho : ∀ e i, e ∈ M.order i ↔ M.comp e = i)
    (hnd : ∀ i, (M.order i).Nodup) (l : List (Fin M.c × Fin M.c))
    (hl : ∀ q ∈ l, q.1 ≠ q.2) :
    kappa R M (chordProd R l) =
      wordSign M.up l.get • ReducedSpace.of R (wordDiagram M.up M.comp M.rank l.get) := by
  classical
  set cs : List (Fin l.length × Fin M.c × Fin M.c) := List.ofFn fun j => (j, l.get j) with hcs
  have hcsmap : (cs.map fun c => Diagram.chord c.2.1 c.2.2) =
      l.map fun q => Diagram.chord q.1 q.2 := by
    rw [hcs, List.map_ofFn]
    conv_rhs => rw [← List.ofFn_get l, List.map_ofFn]
    rfl
  have hfst : cs.map Prod.fst = List.finRange l.length := by
    rw [hcs, List.map_ofFn]
    exact List.ofFn_id _
  have hT : (cs.map Prod.fst).Nodup := hfst ▸ List.nodup_finRange _
  have hcs' : ∀ c ∈ cs, c.2.1 ≠ c.2.2 := by
    intro c hc
    rw [hcs, List.mem_ofFn] at hc
    obtain ⟨j, rfl⟩ := hc
    exact hl _ (List.get_mem l j)
  obtain ⟨g, -, hg2, hg3⟩ := Diagram.exists_strandLetters_prod_chord cs hcs' hT
  set D := (l.map fun q => Diagram.chord q.1 q.2).prod with hD
  have hp : Function.Injective (fun e : Fin M.c => (e, 0)) := fun a b h => (Prod.mk.inj h).1
  have ho' : ∀ s : Fin M.c, s ∈ M.order (M.comp s) := fun s => (ho s _).mpr rfl
  have e1 : chordProd R l = ChordAlgebra.of R (Fin M.c) D := by
    unfold chordProd
    rw [hD, map_list_prod, List.map_map]
    rfl
  have hfilter : ∀ x : Fin M.c, (cs.filter fun c => c.2.1 = x ∨ c.2.2 = x).map Prod.fst =
      (List.finRange l.length).filter fun j => (l.get j).1 = x ∨ (l.get j).2 = x := by
    intro x
    rw [← hfst, List.filter_map]
    congr 1
    refine List.filter_congr fun c hc => ?_
    rw [hcs, List.mem_ofFn] at hc
    obtain ⟨j, rfl⟩ := hc
    rfl
  have hletters : ∀ x, D.strandLetters x =
      ((List.finRange l.length).filter fun j => (l.get j).1 = x ∨ (l.get j).2 = x).map g := by
    intro x
    rw [hD, ← hcsmap, hg3 x, hfilter x]
  have hginj : Function.Injective g := fun s t h =>
    hg2 s (hfst ▸ List.mem_finRange s) t (hfst ▸ List.mem_finRange t) h
  -- the naming of the letters by the numbers of the chords
  set a : Finset (Sym2 (Fin M.c × ℕ)) → ℕ := fun L =>
    if h : ∃ t, g t = L then (h.choose : ℕ) else 0 with ha
  have hag : ∀ t, a (g t) = t := by
    intro t
    have h : ∃ t', g t' = g t := ⟨t, rfl⟩
    rw [ha]
    simp only
    rw [dif_pos h, hginj h.choose_spec]
  have hletter : ∀ x ∈ chordPoints D.chords, ∃ t, g t = chordsAt D.chords x := by
    rintro ⟨s, h⟩ hx
    have hh : h < D.count s := (D.mem_points_iff s h).mp hx
    have hmem : chordsAt D.chords (s, h) ∈ D.strandLetters s := by
      unfold Diagram.strandLetters
      exact List.mem_map.mpr ⟨h, List.mem_reverse.mpr (List.mem_range.mpr hh), rfl⟩
    rw [hletters s] at hmem
    obtain ⟨t, -, ht⟩ := List.mem_map.mp hmem
    exact ⟨t, ht⟩
  have hainj : ∀ x ∈ chordPoints D.chords, ∀ y ∈ chordPoints D.chords,
      a (chordsAt D.chords x) = a (chordsAt D.chords y) →
        chordsAt D.chords x = chordsAt D.chords y := by
    intro x hx y hy h
    obtain ⟨t, ht⟩ := hletter x hx
    obtain ⟨t', ht'⟩ := hletter y hy
    rw [← ht, ← ht', hag, hag] at h
    rw [← ht, ← ht', Fin.ext h]
  have hwords : (fun i => ((M.order i).flatMap fun x =>
      if M.up x then (D.strandLetters x).reverse else D.strandLetters x).map a) =
      fun i => ((M.order i).flatMap (edgeChords M.up l.get)).map Fin.val := by
    funext i
    have hmap : ((M.order i).flatMap fun x =>
        if M.up x then (D.strandLetters x).reverse else D.strandLetters x) =
          ((M.order i).flatMap (edgeChords M.up l.get)).map g := by
      rw [List.map_flatMap]
      congr 1
      funext x
      unfold edgeChords
      rw [hletters x]
      cases M.up x <;> simp [List.map_reverse]
    rw [hmap, List.map_map]
    exact List.map_congr_left fun t _ => hag t
  rw [e1]
  unfold kappa
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ChordAlgebra.glue_of R hp, map_zsmul, map_zsmul,
    ChordAlgebra.closures_of R ho', Diagram.closuresClass_glue_turn R ho hnd M.up D a hainj,
    hwords, glueSign_prod_chord M.up l hl]
  congr 1
  have hfun : (fun i => ((M.order i).flatMap (edgeChords M.up l.get)).map Fin.val) =
      endpointWords (fun (j : Fin l.length) b =>
        (M.comp (bif b then (l.get j).2 else (l.get j).1),
          footCoord M.up M.rank l.length j (bif b then (l.get j).2 else (l.get j).1))) :=
    funext fun i => (endpointWords_footCoord M.up M.comp M.order ho hnd l.get
      (fun j => hl _ (List.get_mem l j)) i).symm
  rw [hfun, Space.ofWords_of_isCode R (isCode_endpointWords _), Space.toReduced_of]
  rfl

/-- The chord diagram of a word depends only on the sequence of its letters, not on the type
that numbers them. -/
theorem wordDiagram_congr {c n m : ℕ} (up : Fin c → Bool) (comp : Fin c → Fin k)
    (rank : Fin c → ℕ) (h : n = m) {w' : Fin n → Fin c × Fin c} {w : Fin m → Fin c × Fin c}
    (hw : ∀ j, w' j = w (Fin.cast h j)) :
    wordDiagram up comp rank w' = wordDiagram up comp rank w := by
  subst h
  rw [funext hw]
  rfl

/-- The closing map on a combination of the products of the letters of all words of length
`m`: the words with a pair not of the form `e < f` drop out, and every other word gives the
class of its chord diagram with its sign. -/
theorem kappa_sum_wordProd (M : LinkPicture k) (ho : ∀ e i, e ∈ M.order i ↔ M.comp e = i)
    (hnd : ∀ i, (M.order i).Nodup) {m : ℕ} (a : (Fin m → Fin M.c × Fin M.c) → ℂ) :
    kappa ℂ M (∑ w : Fin m → Fin M.c × Fin M.c,
        a w • wordProd (chordLetter M.c) (List.ofFn w)) =
      ∑ w : Fin m → Fin M.c × Fin M.c,
        if ∀ j, (w j).1 < (w j).2 then
          (((wordSign M.up w : ℤ) : ℂ) * a w) •
            ReducedSpace.of ℂ (wordDiagram M.up M.comp M.rank w)
        else 0 := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_smul, wordProd_chordLetter_list]
  have hiff : (∀ q ∈ List.ofFn w, q.1 < q.2) ↔ ∀ j, (w j).1 < (w j).2 :=
    List.forall_mem_ofFn_iff
  by_cases hw : ∀ j, (w j).1 < (w j).2
  · rw [if_pos hw, if_pos (hiff.2 hw),
      kappa_chordProd M ho hnd _ fun q hq => (hiff.2 hw q hq).ne,
      wordSign_congr M.up List.length_ofFn fun j => List.get_ofFn w j,
      wordDiagram_congr M.up M.comp M.rank List.length_ofFn fun j => List.get_ofFn w j,
      ← Int.cast_smul_eq_zsmul ℂ, smul_smul, mul_comm]
  · rw [if_neg hw, if_neg fun h => hw (hiff.1 h), map_zero, smul_zero]

namespace LinkPicture

variable (M : LinkPicture k)

/-- The part of degree `m` of the Kontsevich integral of a link picture is the image of the part
of degree `m` of the holonomy of the underlying picture under the closing map. -/
theorem term_eq_kappa_hol (ho : ∀ e i, e ∈ M.order i ↔ M.comp e = i)
    (hnd : ∀ i, (M.order i).Nodup) (m : ℕ) :
    M.term m = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m •
      kappa ℂ M (GradedCompletion.component _ m M.toPicture.hol) := by
  have h : GradedCompletion.component _ m M.toPicture.hol =
      ∑ w : Fin m → Fin M.c × Fin M.c,
        M.wordIntegral w • wordProd (chordLetter M.c) (List.ofFn w) := by
    rw [Picture.hol, component_wordSeries]
    exact Finset.sum_congr rfl fun w _ => by rw [Picture.wordIntegral_eq_listIntegral]
  rw [h, kappa_sum_wordProd M ho hnd]
  rfl

end LinkPicture

end LinkInvariance

end Kontsevich

end
