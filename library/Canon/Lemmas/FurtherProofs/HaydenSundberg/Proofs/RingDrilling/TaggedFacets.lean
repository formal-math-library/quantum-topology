import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.FacetTableKernel

/-!
# Checking facet tables with tagged numbers

The kernel finds a number in its caches by the last `64` binary digits.  The sets of vertices and of
facets in the check of a facet table are numbers that mostly end in zeros, so they are evaluated
here with different tags below them.

## Main results

* `FurtherProofs.HaydenSundberg.RingDrilling.checkFacets_of_tagged`: the tagged check implies
  `checkFacets`.
-/

noncomputable section

namespace FurtherProofs.HaydenSundberg.RingDrilling

open Canon.GluedTetrahedra VolumeConjecture.Expansion VolumeConjecture.Expansion.FacetKernel

/-- Pass on a number, evaluated with a tag below it. -/
def forceTagged {α : Type} (s n : ℕ) (f : ℕ → α) : α :=
  forceNat (Nat.lor (Nat.shiftLeft n 64) (Nat.mod s 18446744073709551616)) fun x =>
    f (Nat.shiftRight x 64)

/-- The facets reached across faces that contain `M`. -/
def reachTagged (q M PV PT fuel : ℕ) : List ℕ → ℕ → ℕ :=
  Nat.rec (fun _ s => s) (fun k r todo s => List.rec s (fun u rest _ =>
    cond (testBit' s u) (r rest s)
      (forceTagged (Nat.add (Nat.mul q 4096) k) (Nat.lor s (Nat.pow 2 u)) fun s' =>
        r (push M PV PT u 0 (push M PV PT u 1 (push M PV PT u 2 (push M PV PT u 3 rest)))) s'))
      todo) fuel

/-- The condition at one face of a facet, first or not of the facets there. -/
def checkStarTagged (n v PV PT PF i q : ℕ) (l : List ℕ) : Bool :=
  forceTagged q (List.rec 0 (fun p _ r => Nat.lor (Nat.pow 2 p) r) l) fun M =>
  Nat.beq M 0 || Nat.beq M (Nat.pow 2 v) ||
    forceTagged q (List.rec (Nat.sub (Nat.pow 2 n) 1) (fun p _ r => Nat.land (field n PF p) r) l)
        fun W =>
      !Nat.beq (Nat.land W (Nat.sub (Nat.pow 2 i) 1)) 0 ||
        Nat.beq (Nat.land W (reachTagged q M PV PT (Nat.add (Nat.mul 4 n) 1) [i] 0)) W

/-- The conditions at the faces of a facet, numbered from `q` on. -/
def checkStarsTagged (n v PV PT PF i : ℕ) (L : List (List ℕ)) : ℕ → Bool :=
  List.rec (fun _ => true)
    (fun l _ r q => forceNat q fun q => checkStarTagged n v PV PT PF i q l && r (Nat.add q 1)) L

/-- The conditions on one facet. -/
def checkFacetTagged (N v n PV PT PF i t : ℕ) : Bool :=
  forceNat (vert PV i 0) fun a => forceNat (vert PV i 1) fun b =>
  forceNat (vert PV i 2) fun c => forceNat (vert PV i 3) fun d =>
  Nat.blt a N && Nat.blt b N && Nat.blt c N && Nat.blt d N &&
    (!Nat.beq a b && !Nat.beq a c && !Nat.beq a d && !Nat.beq b c && !Nat.beq b d &&
      !Nat.beq c d) &&
    Nat.beq (Nat.lor (Nat.pow 2 a) (Nat.lor (Nat.pow 2 b) (Nat.lor (Nat.pow 2 c) (Nat.pow 2 d))))
      t &&
    checkFace n v PV PT i 0 && checkFace n v PV PT i 1 && checkFace n v PV PT i 2 &&
    checkFace n v PV PT i 3 &&
    checkStarsTagged n v PV PT PF i (sublistsFour a b c d) (Nat.mul 16 i)

/-- The conditions on a facet table. -/
def checkFacetsTagged (N v : ℕ) (L : List ℕ) (V : List (List ℕ)) (T : Table) : Bool :=
  Nat.blt v N && Nat.beq V.length L.length && Nat.beq T.length L.length &&
  forceNat L.length fun n => forceNat (packVertices V) fun PV => forceNat (packTable T) fun PT =>
    agreesVertices PV V 0 && agreesTable PT T 0 &&
    forceNat (incidence n PV) fun PF =>
      List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
        (fun t _ r i => forceNat i fun i => checkFacetTagged N v n PV PT PF i t && r (i + 1)) L 0

/-- A tag changes nothing. -/
theorem forceTagged_eq {α : Type} (s n : ℕ) (f : ℕ → α) : forceTagged s n f = f n := by
  rw [forceTagged, forceNat_eq]
  refine congrArg f ?_
  change ((n <<< 64) ||| s % 18446744073709551616) >>> 64 = n
  rw [Nat.shiftRight_or_distrib, Nat.shiftLeft_shiftRight, Nat.shiftRight_eq_div_pow (s % _),
    Nat.div_eq_of_lt (Nat.mod_lt _ (by norm_num)), Nat.or_zero]

/-- The tagged search is the search. -/
theorem reachTagged_eq (q M PV PT : ℕ) : ∀ fuel todo s,
    reachTagged q M PV PT fuel todo s = reach M PV PT fuel todo s
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | fuel + 1, u :: rest, s => by
    change cond _ (reachTagged q M PV PT fuel rest s) (forceTagged _ _ fun s' =>
      reachTagged q M PV PT fuel _ s') = cond _ (reach M PV PT fuel rest s) (forceNat _ fun s' =>
        reach M PV PT fuel _ s')
    rw [forceTagged_eq, forceNat_eq, reachTagged_eq, reachTagged_eq]

/-- The tagged conditions at the faces are the conditions. -/
theorem checkStarsTagged_eq (n v PV PT PF i : ℕ) : ∀ L q, checkStarsTagged n v PV PT PF i L q =
    List.rec true (fun l _ r => checkStar n v PV PT PF i l && r) L
  | [], _ => rfl
  | l :: L, q => by
    change (forceNat q fun q => checkStarTagged n v PV PT PF i q l &&
      checkStarsTagged n v PV PT PF i L (Nat.add q 1)) = _
    simp only [forceNat_eq, checkStarsTagged_eq, checkStarTagged, checkStar, forceTagged_eq,
      reachTagged_eq]

/-- **The check with tags implies the check of the table.** -/
theorem checkFacets_of_tagged {N v : ℕ} {L : List ℕ} {V : List (List ℕ)} {T : Table}
    (h : checkFacetsTagged N v L V T = true) : checkFacets N v L V T = true := by
  refine checkFacets_of_packed (Eq.trans ?_ h)
  simp only [checkFacetsPacked, checkFacetsTagged, forceNat_eq, checkFacetTagged,
    checkStarsTagged_eq, checkFacet]

end FurtherProofs.HaydenSundberg.RingDrilling
