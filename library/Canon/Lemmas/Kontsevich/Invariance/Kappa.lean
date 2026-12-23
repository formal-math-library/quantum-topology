/-
The closing map from chord diagrams on the edges of a closed curve to chord diagrams on a circle.
-/
import Canon.Lemmas.Kontsevich.Invariance.CircleWord
import Canon.Lemmas.ChordDiagram.Product
import Canon.Lemmas.StrandChord.ClosureTurn
import Canon.Lemmas.StrandChord.GlueAlgebra

/-!
# The closing map of the edges of a closed curve

The edges of a Morse knot are strands, and a word of chords between the edges is a product of
chords in the algebra of chord diagrams on these strands.  The closing map `κ` turns the
ascending edges upside down, joins the edges to one closed curve and takes the class in the space
of unframed chord diagrams on a circle.  It is linear and respects the four-term relations, and
on a word of chords it gives the chord diagram of the word with its sign.

* `Kontsevich.Invariance.chordProd`: the product of the chords of a word.
* `Kontsevich.Invariance.kappa`: the closing map.
* `Kontsevich.Invariance.kappa_chordProd`: the closing map on a word of chords.
-/

open ChordDiagram StrandChord

namespace Kontsevich

namespace Invariance

variable {c m : ℕ}

variable (R : Type*) [CommRing R]

/-- The product of the chords of a list in the algebra of chord diagrams on the edges, the
first chord on top. -/
noncomputable def chordProd (l : List (Fin c × Fin c)) : ChordAlgebra R (Fin c) :=
  (l.map fun q => ChordAlgebra.of R (Fin c) (Diagram.chord q.1 q.2)).prod

/-- The closing map `κ`: the ascending edges are turned upside down, the edges are joined to
one closed curve in their order, and the class is taken in the space of unframed chord
diagrams. -/
noncomputable def kappa (up : Fin c → Bool) : ChordAlgebra R (Fin c) →ₗ[R] ReducedSpace R 1 :=
  Space.toReduced R 1 ∘ₗ ChordAlgebra.closure R (List.finRange c) ∘ₗ
    ChordAlgebra.glue R (fun e : Fin c => (e, 0)) up

variable {R}

/-- The sign under gluing of a chord between two different strands. -/
theorem glueSign_chord {ι : Type*} [DecidableEq ι] (r : ι → Bool) {i j : ι} (h : i ≠ j) :
    (Diagram.chord i j).glueSign r = (bif r i then -1 else 1) * (bif r j then -1 else 1) := by
  have hne : ((i, 0) : ι × ℕ) ≠ (j, 0) := fun e => h (Prod.mk.inj e).1
  unfold Diagram.glueSign
  rw [Diagram.chords_chord h, Raw.points_singleton]
  cases hi : r i <;> cases hj : r j <;>
    simp [Finset.filter_insert, Finset.filter_singleton, hi, hj, hne]

/-- The sign under gluing of a product of chords. -/
theorem glueSign_prod_chord (up : Fin c → Bool) (l : List (Fin c × Fin c))
    (hl : ∀ q ∈ l, q.1 ≠ q.2) :
    ((l.map fun q => Diagram.chord q.1 q.2).prod).glueSign up = wordSign up l.get := by
  have h1 : ((l.map fun q => Diagram.chord q.1 q.2).prod).glueSign up =
      (l.map fun q : Fin c × Fin c =>
        ((bif up q.1 then 1 else -1) * (bif up q.2 then 1 else -1) : ℤ)).prod := by
    induction l with
    | nil => simpa using Diagram.glueSign_one up
    | cons q l ih =>
      rw [List.map_cons, List.prod_cons, Diagram.glueSign_mul,
        ih fun q' hq' => hl q' (List.mem_cons_of_mem _ hq'), List.map_cons, List.prod_cons,
        glueSign_chord up (hl q List.mem_cons_self)]
      congr 1
      cases up q.1 <;> cases up q.2 <;> rfl
  rw [h1]
  unfold wordSign
  rw [← List.prod_ofFn]
  congr 1
  conv_lhs => rw [← List.ofFn_get l]
  rw [List.map_ofFn]
  rfl

/-- The class of a word of first places of a word over `Fin m`. -/
theorem ofWords_firstPlaces_fin (W : List (Fin m)) :
    Space.ofWords R (fun _ : Fin 1 => firstPlaces W) =
      Space.ofWords R (fun _ : Fin 1 => W.map Fin.val) := by
  rcases isEmpty_or_nonempty (Fin m) with hE | hN
  · cases W with
    | nil => rfl
    | cons a _ => exact isEmptyElim a
  · exact Space.ofWords_firstPlaces R W Fin.val fun s _ t _ h => Fin.ext h

/-- The closing map on a product of chords between different edges: the class of the chord
diagram of the word, with the sign of the word. -/
theorem kappa_chordProd (up : Fin c → Bool) (l : List (Fin c × Fin c))
    (hl : ∀ q ∈ l, q.1 ≠ q.2) :
    kappa R up (chordProd R l) =
      wordSign up l.get • ReducedSpace.of R (wordDiagram up l.get) := by
  set cs : List (Fin l.length × Fin c × Fin c) := List.ofFn fun j => (j, l.get j) with hcs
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
  have hp : Function.Injective (fun e : Fin c => (e, 0)) := fun a b h => (Prod.mk.inj h).1
  have ho : ∀ s : Fin c, s ∈ List.finRange c := List.mem_finRange
  have e1 : chordProd R l = ChordAlgebra.of R (Fin c) D := by
    unfold chordProd
    rw [hD, map_list_prod, List.map_map]
    rfl
  have hfilter : ∀ x : Fin c, (cs.filter fun c => c.2.1 = x ∨ c.2.2 = x).map Prod.fst =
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
  have hword : (D.glue (fun s => (s, 0)) up).closureWord (List.finRange c) =
      firstPlaces (circleWord up l.get) := by
    rw [Diagram.closureWord_glue_turn ho (List.nodup_finRange c)]
    have hmap : ((List.finRange c).flatMap fun x =>
        if up x then (D.strandLetters x).reverse else D.strandLetters x) =
          (circleWord up l.get).map g := by
      unfold circleWord
      rw [List.map_flatMap]
      congr 1
      funext x
      unfold edgeChords
      rw [hletters x]
      cases up x <;> simp [List.map_reverse]
    rw [hmap]
    refine firstPlaces_map _ g fun s _ t _ h => hg2 s ?_ t ?_ h
    · rw [hfst]
      exact List.mem_finRange s
    · rw [hfst]
      exact List.mem_finRange t
  rw [e1]
  unfold kappa
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ChordAlgebra.glue_of R hp, map_zsmul, map_zsmul,
    ChordAlgebra.closure_of_eq_ofWords R ho, hword, glueSign_prod_chord up l hl,
    ofWords_firstPlaces_fin,
    ← endpointWords_footCoord up l.get fun j => hl _ (List.get_mem l j)]
  congr 1
  have hfun : (fun _ : Fin 1 => endpointWords (fun (j : Fin l.length) b =>
      ((0 : Fin 1), footCoord up l.length j (bif b then (l.get j).2 else (l.get j).1))) 0) =
      endpointWords (fun (j : Fin l.length) b =>
        ((0 : Fin 1), footCoord up l.length j (bif b then (l.get j).2 else (l.get j).1))) :=
    funext fun i => by rw [Subsingleton.elim i 0]
  rw [hfun, Space.ofWords_of_isCode R (isCode_endpointWords _), Space.toReduced_of]
  rfl

end Invariance

end Kontsevich
