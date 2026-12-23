/-
The first framed Reidemeister move keeps the complexes of its layers.
-/
import Canon.Lemmas.FoamCategories.Invariance.InverseMove
import Canon.Lemmas.FoamCategories.Invariance.KilledLayers
import Canon.Lemmas.FoamCategories.Invariance.MoveReduction
import Canon.Lemmas.FoamCategories.Invariance.TurnShifts
import Canon.Lemmas.FoamCategories.Invariance.TurnSlides

/-!
# The first framed Reidemeister move

A slide of the crossing through the cup turns either curl into a cup, a crossing at the other
strands and a cap on these.  The crossing next to the cap is a cap in one degree, and what is left
is a zig-zag, so both curls are the straight strand in one and the same degree.

## Main results

* `FoamCat.nonempty_pathComplex_cupTurn`: a cup, a crossing and a cap on its strands.
* `FoamCat.nonempty_pathComplex_curl`: the move, by a crossing rotated through a cup.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory Limits KacMoody QuantumGroup
  Diagram.Layered HomologicalComplex

namespace FoamCat

variable {n : ℕ}

/-- The homological degree of the crossing of `y` and its reverse next to a cap. -/
def turnDegree (y : Strand n) (over : Bool) : ℤ :=
  turnSign over * (min y.label y.reverse.label : ℕ) - crossingShift y y.reverse over

/-- The quantum degree of the crossing of `y` and its reverse next to a cap. -/
def turnQuantum (y : Strand n) (over : Bool) : ℤ :=
  turnSign over * (-(((min y.label y.reverse.label : ℕ) : ℤ) *
      (max y.label y.reverse.label : ℕ)) - (min y.label y.reverse.label : ℕ)) +
    crossingShift y y.reverse over

/-- The crossing shift does not see the order of the two strands. -/
theorem crossingShift_comm (x y : Strand n) (over : Bool) :
    crossingShift x y over = crossingShift y x over := by
  unfold crossingShift strandCrossingSign
  rcases x with ⟨a, _, _, fx⟩
  rcases y with ⟨b, _, _, fy⟩
  cases over <;> cases fx <;> cases fy <;> simp [min_comm a b, add_comm a b]

/-- Both degrees are those of the reversed strand. -/
theorem turnDegree_reverse (y : Strand n) (over : Bool) :
    turnDegree y.reverse over = turnDegree y over ∧
      turnQuantum y.reverse over = turnQuantum y over := by
  simp [turnDegree, turnQuantum, min_comm y.reverse.label, max_comm y.reverse.label,
    crossingShift_comm y.reverse]

/-- Composing with the identity on the right keeps a complex. -/
theorem nonempty_hcompComplex_identity {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, HasFiniteBiproducts (a ⟶ b)]
    [LocallyPreadditive B] {a b : B} (K : BoundedHomComplex a b) :
    Nonempty ((hcompComplex K (identityComplex b)).1 ≅ K.1) :=
  ⟨hcompComplexSingleIso K (𝟙 b) ≪≫ (NatIso.mapHomologicalComplex
    (NatIso.ofComponents (fun W => ρ_ W) fun η => rightUnitor_naturality η) _).app _ ≪≫
      (Functor.mapHomologicalComplexIdIso _ _).app _⟩

variable {k : Type u} [Field k] {s : ℕ}

/-- The labels at the node of two strands. -/
theorem stageWeight_apply_pair (p q : List (Strand n)) (x y : Strand n)
    (hp : p.length < 2 * s - 1) :
    stageWeight s (p ++ [x, y] ++ q) ⟨p.length, by omega⟩ = x.label ∧
      stageWeight s (p ++ [x, y] ++ q) ⟨p.length + 1, by omega⟩ = y.label := by
  simp [stageWeight, stageObject, List.getD_eq_getElem?_getD]

/-- The crossings at two strands undo each other at a stage with a pair of labels to spare. -/
theorem nonempty_killedCrossingPair_stageWeight (p q : List (Strand n)) (x y : Strand n)
    (hp : p.length < 2 * s - 1) (he : Even (p.length + q.length))
    (hs : p.length + q.length + 2 ≤ 2 * (s - 1)) (inverse : Bool) :
    Nonempty (HomotopyEquiv
      (killedCrossingPair k n ⟨p.length, hp⟩ inverse (stageWeight s (p ++ [x, y] ++ q))).1
      (identityComplex (killedWeight n (stageWeight s (p ++ [x, y] ++ q)))).1) := by
  obtain ⟨j, hj⟩ : ∃ j, s - (p ++ [x, y] ++ q).length / 2 = j + 1 :=
    ⟨s - (p ++ [x, y] ++ q).length / 2 - 1, by simp; omega⟩
  have hlabel : ∀ z : Strand n, z.label ≤ n := fun z => by
    obtain ⟨-, -, h⟩ := Strand.label_reverse z
    exact h.le
  have hl : stageObject s (p ++ [x, y] ++ q) = p.map Strand.label ++
      x.label :: y.label :: q.map Strand.label ++
        n :: (List.replicate j n ++ List.replicate (j + 1) 0) := by
    rw [stageObject, hj, List.replicate_succ]
    simp
  have hw : stageWeight s (p ++ [x, y] ++ q) = fun z : Fin (2 * s) =>
      (((p.map Strand.label ++ x.label :: y.label :: q.map Strand.label ++
        n :: (List.replicate j n ++ List.replicate (j + 1) 0)).getD z 0 : ℕ) : ℤ) := by
    rw [← hl]
    rfl
  rw [hw]
  refine nonempty_killedCrossingPair_identity (k := k) _ inverse _ _ _ _ _ (by simp) ?_ ?_
    (fun j' hj' => commutesAlong_killedCrossingPair hj' inverse)
  · rw [← hl]
    exact length_stageObject
      (by obtain ⟨t, ht⟩ := he; exact ⟨t + 1, by simp; omega⟩) (by simp; omega)
  · intro c hc
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_replicate] at hc
    rcases hc with (⟨z, -, rfl⟩ | rfl | rfl | ⟨z, -, rfl⟩) | rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hlabel z
    · exact hlabel x
    · exact hlabel y
    · exact hlabel z
    · exact le_rfl
    · exact le_rfl
    · exact Nat.zero_le n

/-- A word with the factorial multiplicity is the empty word, in every degree. -/
theorem nonempty_killedDivPow_iso_nil {m : ℕ} {lam : Fin m → ℤ} (w : List (ℤˣ × ℕ × ℕ))
    (hw : lam + Udot.wtDiv (glRoot m) (nodeWord m w) = lam)
    (hnil : lam + Udot.wtDiv (glRoot m) [] = lam)
    (h : UnitSurvives k n lam → HasFactorialMultiplicity k n lam w) (t : ℤ) :
    Nonempty ((toKilled (k := k) n lam lam).obj (glDivPowObj (nodeWord m w) lam lam hw t) ≅
      (toKilled (k := k) n lam lam).obj (glDivPowObj (k := k) [] lam lam hnil t)) := by
  let _ := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
    (glCartan m) (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k)
  obtain ⟨e⟩ := nonempty_killed_iso_of_wordMultiplicity (k := k)
    (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m) (c := glBubble k m) (C := glCartan m)
    (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j) (hQ0 := fun i => glQ_self k i)
    (hQ := glQ_isWeightedHomogeneous k) {nu | ¬ IsBounded n nu} (glQ_eq_rename_swap k)
    (isUnit_coeff_glQ k) (nodeWord m w) hw h
  obtain ⟨e'⟩ := nonempty_killed_iso_of_wordMultiplicity (k := k)
    (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m) (c := glBubble k m) (C := glCartan m)
    (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j) (hQ0 := fun i => glQ_self k i)
    (hQ := glQ_isWeightedHomogeneous k) {nu | ¬ IsBounded n nu} (glQ_eq_rename_swap k)
    (isUnit_coeff_glQ k) ([] : List (ℤˣ × Fin (m - 1) × ℕ)) hnil
    (fun _ => by simpa [plainWord] using WordMultiplicity.nil (glKilledUnit k n lam))
  obtain ⟨f⟩ := nonempty_killedShift_divPow (k := k) (n := n) (nodeWord m w) lam lam hw 0 t
  obtain ⟨f'⟩ := nonempty_killedShift_divPow (k := k) (n := n) [] lam lam hnil 0 t
  exact ⟨eqToIso (by rw [add_zero]) ≪≫ f.symm ≪≫
    (killedShiftFunctor (k := k) n lam lam t).mapIso (e ≪≫ e'.symm) ≪≫ f' ≪≫
      eqToIso (by rw [add_zero])⟩

section Layers

variable {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- A layer before a sequence of layers, read without unbounded weights. -/
theorem IsFoamation.nonempty_pathComplex_cons_killed (hΦ : IsFoamation n Φ) {l : LinkLayer n}
    {ls : List (LinkLayer n)} {u v w : List (Strand n)} (h : IsTanglePath u (l :: ls) w)
    (h₁ : l.dom Strand.reverse PEmpty.elim = u) (h₂ : l.cod Strand.reverse PEmpty.elim = v)
    (hr : IsTanglePath v ls w)
    {K : BoundedHomComplex (killedWeight (k := k) n (stageWeight s u))
      (killedWeight n (stageWeight s v))}
    {L : BoundedHomComplex (killedWeight (k := k) n (stageWeight s v))
      (killedWeight n (stageWeight s w))}
    (eK : Nonempty (HomotopyEquiv
      (castHomComplex (congrArg (fun a => completedObj Φ (stageWeight s a)) h₁)
        (congrArg (fun a => completedObj Φ (stageWeight s a)) h₂)
        (layerComplex Φ hΦ.additive hΦ.rickardBounded l)).1 (hΦ.killedImage K).1))
    (eL : Nonempty (HomotopyEquiv
      (pathComplex (fun a => completedObj Φ (stageWeight s a))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) ls v w hr).1 (hΦ.killedImage L).1)) :
    Nonempty (HomotopyEquiv
      (pathComplex (fun a => completedObj Φ (stageWeight s a))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) (l :: ls) u w h).1
      (hΦ.killedImage (hcompComplex K L)).1) := by
  subst h₁ h₂
  obtain ⟨eK⟩ := eK
  obtain ⟨eL⟩ := eL
  obtain ⟨a⟩ := hΦ.nonempty_killedImage_hcompComplex K L
  exact ⟨(hcompComplexHomotopyEquiv eK eL).trans (.ofIso a)⟩

/-- No layers, read without unbounded weights. -/
theorem IsFoamation.nonempty_pathComplex_nil_killed (hΦ : IsFoamation n Φ)
    (u : List (Strand n)) :
    Nonempty (HomotopyEquiv
      (pathComplex (fun a => completedObj Φ (stageWeight s a))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) [] u u rfl).1
      (hΦ.killedImage (identityComplex (killedWeight (k := k) n (stageWeight s u)))).1) :=
  (hΦ.nonempty_killedImage_identity (stageWeight s u)).map fun e => HomotopyEquiv.ofIso e.symm

/-- **A cup, a crossing and a cap on its two strands.**  If the cup and the cap turned over make
a zig-zag, the complex is the straight strands in the degrees of the turn. -/
theorem nonempty_pathComplex_cupTurn (hΦ : IsFoamation n Φ) (y z : Strand n) (over : Bool)
    (p₁ q₁ p₂ q₂ : List (Strand n)) {u : List (Strand n)} (hu : p₂ ++ q₂ = u)
    (hmid : p₁ ++ [z, z.reverse] ++ q₁ = p₂ ++ [y, y.reverse] ++ q₂)
    (hends : p₁ ++ q₁ = p₂ ++ q₂) (he : Even (p₂.length + q₂.length))
    (hs : p₂.length + q₂.length + 2 ≤ 2 * (s - 1))
    (hzig : UnitSurvives k n (stageWeight s u) →
      HasFactorialMultiplicity k n (stageWeight s u)
        (capWord s p₂ y.reverse q₂ ++ cupWord s p₁ z q₁))
    (hnil : stageWeight s u + Udot.wtDiv (glRoot (2 * s)) [] = stageWeight s u)
    (h : IsTanglePath u [((p₁, Piece.cup z, q₁) : LinkLayer n),
      (p₂, Piece.cross y y.reverse over, q₂), (p₂, Piece.cap y, q₂)] u) :
    Nonempty (HomotopyEquiv
      (pathComplex (fun a => completedObj Φ (stageWeight s a))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ _ _ h).1
      (hΦ.killedImage (killedMember k n [] (stageWeight s u) (stageWeight s u)
        hnil (turnDegree y over) (turnQuantum y over))).1) := by
  subst hu
  have hlen : p₁.length + q₁.length = p₂.length + q₂.length := by
    simpa using congrArg List.length hends
  have hp : p₂.length < 2 * s - 1 := by omega
  set i : Fin (2 * s - 1) := ⟨p₂.length, hp⟩ with hi
  set lam := stageWeight s (p₂ ++ [y, y.reverse] ++ q₂) with hlam
  set lam' := stageWeight s (p₂ ++ [y.reverse, y] ++ q₂) with hlam'
  set nu := stageWeight s (p₂ ++ q₂) with hnu
  have hr : glReflect i lam = lam' := stageWeight_cross p₂ y y.reverse q₂ hp
  obtain ⟨hl, hl'⟩ := stageWeight_apply_pair p₂ q₂ y y.reverse hp
  set v := nodeWord (2 * s) (rightwardWord n p₂.length (q₂.map Strand.label) ++
    rightwardWord 0 (p₂.length + 1) (q₂.map Strand.label ++
      List.replicate (s - (p₂.length + q₂.length) / 2 - 1) n)) with hv
  have hcapW : ∀ a : Strand n, nodeWord (2 * s) (capWord s p₂ a q₂) =
      v ++ [((1 : ℤˣ), i, a.label)] := fun a => by
    rw [capWord, nodeWord_append, nodeWord_cons _ hp, hv]
    rfl
  have hcap : lam' + Udot.wtDiv (glRoot (2 * s)) (v ++ [((1 : ℤˣ), i, y.label)]) = nu := by
    rw [← hcapW]
    exact stageWeight_cap p₂ y q₂ he (by omega)
  have hcap' : lam + Udot.wtDiv (glRoot (2 * s)) (v ++ [((1 : ℤˣ), i, y.reverse.label)]) = nu := by
    rw [← hcapW]
    simpa [hlam] using stageWeight_cap p₂ y.reverse q₂ he (by omega)
  obtain ⟨mu, hmu⟩ : ∃ mu, lam' + Udot.wtDiv (glRoot (2 * s)) [((1 : ℤˣ), i, y.label)] = mu :=
    ⟨_, rfl⟩
  have hvw : mu + Udot.wtDiv (glRoot (2 * s)) v = nu := by
    rw [← hmu, ← hcap, wtDiv_append_gl]
    abel
  have hmu' : lam + Udot.wtDiv (glRoot (2 * s)) [((1 : ℤˣ), i, y.reverse.label)] = mu := by
    rw [wtDiv_append_gl] at hcap'
    have := hcap'.trans hvw.symm
    rw [add_comm (Udot.wtDiv (glRoot (2 * s)) v), ← add_assoc] at this
    exact add_right_cancel this
  obtain ⟨hyr, hy₀, hyn⟩ := Strand.label_reverse y
  have hswap : ∀ x y : Strand n, ∀ inverse, Nonempty (HomotopyEquiv
      (killedCrossingPair k n i inverse (stageWeight s (p₂ ++ [x, y] ++ q₂))).1
      (identityComplex (killedWeight n (stageWeight s (p₂ ++ [x, y] ++ q₂)))).1) :=
    fun x y inverse => nonempty_killedCrossingPair_stageWeight p₂ q₂ x y hp he hs inverse
  obtain ⟨turn⟩ := nonempty_killedShifted_turn (k := k) (n := n) hl hl' (by omega) hr hmu hmu' v
    hvw hcap hcap' (hswap y y.reverse) (hswap y.reverse y) over
    (crossingShift y y.reverse over)
  have hcupW : nu + Udot.wtDiv (glRoot (2 * s)) (nodeWord (2 * s) (cupWord s p₁ z q₁)) = lam := by
    rw [hnu, ← hends, hlam, ← hmid]
    exact stageWeight_cup p₁ z q₁ (by rwa [hlen]) (by omega)
  have hall : nu + Udot.wtDiv (glRoot (2 * s))
      (nodeWord (2 * s) (capWord s p₂ y.reverse q₂ ++ cupWord s p₁ z q₁)) = nu := by
    rw [nodeWord_append, hcapW, wtDiv_append_gl, add_comm (Udot.wtDiv _ (v ++ _)), ← add_assoc,
      hcupW, hcap']
  obtain ⟨c⟩ := nonempty_hcompComplex_killedMember (k := k) (n := n)
    (nodeWord (2 * s) (cupWord s p₁ z q₁)) (v ++ [((1 : ℤˣ), i, y.reverse.label)]) hcupW hcap'
    (by rw [← hcapW, ← nodeWord_append]; exact hall) 0 (turnDegree y over) 0 (turnQuantum y over)
  obtain ⟨u⟩ := nonempty_killedDivPow_iso_nil (k := k) (capWord s p₂ y.reverse q₂ ++
    cupWord s p₁ z q₁) hall hnil hzig (turnQuantum y over)
  have : HasZeroObject (killedWeight (k := k) n nu ⟶ killedWeight n nu) :=
    hasZeroObject_of_hasFiniteBiproducts _
  have hfin : Nonempty (HomotopyEquiv
      (hcompComplex (killedMember k n (nodeWord (2 * s) (cupWord s p₁ z q₁)) nu lam hcupW 0 0)
        (hcompComplex (killedShifted (killedRickard (k := k) n i lam lam' hr over)
          (crossingShift y y.reverse over))
          (hcompComplex (killedMember k n (v ++ [((1 : ℤˣ), i, y.label)]) lam' nu hcap 0 0)
            (identityComplex (killedWeight n nu))))).1
      (killedMember k n [] nu nu hnil (turnDegree y over) (turnQuantum y over)).1) := by
    obtain ⟨r⟩ : Nonempty (HomotopyEquiv
        (hcompComplex (killedMember k n (nodeWord (2 * s) (cupWord s p₁ z q₁)) nu lam hcupW 0 0)
          (killedMember k n (v ++ [((1 : ℤˣ), i, y.reverse.label)]) lam nu hcap'
            (turnDegree y over) (turnQuantum y over))).1
        (killedMember k n [] nu nu hnil (turnDegree y over) (turnQuantum y over)).1) := by
      refine ⟨c.trans (.ofIso (eqToIso ?_ ≪≫ (single _ (ComplexShape.up ℤ) _).mapIso u))⟩
      simp only [killedMember, zero_add, nodeWord_append, hcapW]
    obtain ⟨ru⟩ := nonempty_hcompComplex_identity
      (killedMember k n (v ++ [((1 : ℤˣ), i, y.reverse.label)]) lam nu hcap'
        (turnDegree y over) (turnQuantum y over))
    exact ⟨((hcompComplexHomotopyEquiv (.refl _)
      ((HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _).symm).trans
        ((hcompComplexHomotopyEquiv turn (.refl _)).trans
          (.ofIso ru)))).trans r)⟩
  obtain ⟨fin⟩ := hfin
  have h₂ : IsTanglePath (p₂ ++ [y, y.reverse] ++ q₂)
      [((p₂, Piece.cross y y.reverse over, q₂) : LinkLayer n), (p₂, Piece.cap y, q₂)]
      (p₂ ++ q₂) := hmid ▸ (by simpa [Layer.cod, Piece.cup, Piece.cod] using h.2)
  have h₃ : IsTanglePath (p₂ ++ [y.reverse, y] ++ q₂)
      [((p₂, Piece.cap y, q₂) : LinkLayer n)] (p₂ ++ q₂) := h₂.2
  obtain ⟨ecross⟩ := hΦ.nonempty_layerComplex_cross y y.reverse over p₂ q₂ hp hr
  obtain ⟨all⟩ := hΦ.nonempty_pathComplex_cons_killed h
    (v := p₂ ++ [y, y.reverse] ++ q₂) (by simp [Layer.dom, Piece.cup, Piece.dom, hends])
    (by simpa [Layer.cod, Piece.cup, Piece.cod] using hmid) h₂
    (K := killedMember k n (nodeWord (2 * s) (cupWord s p₁ z q₁)) nu lam hcupW 0 0)
    (by rw [← singleComplex_killedDividedPower]
        exact hΦ.nonempty_layerComplex_killedWord
          (by simp [Layer.dom, Piece.cup, Piece.dom, hends])
          (by simpa [Layer.cod, Piece.cup, Piece.cod] using hmid) rfl _)
    (hΦ.nonempty_pathComplex_cons_killed h₂ (v := p₂ ++ [y.reverse, y] ++ q₂) rfl rfl h₃
      (K := killedShifted (killedRickard (k := k) n i lam lam' hr over)
        (crossingShift y y.reverse over)) ⟨.ofIso ecross⟩
      (hΦ.nonempty_pathComplex_cons_killed h₃ (v := p₂ ++ q₂) rfl
        (by simp [Layer.cod, Piece.cap, Piece.cod]) rfl
        (K := killedMember k n (v ++ [((1 : ℤˣ), i, y.label)]) lam' nu hcap 0 0)
        (by rw [← singleComplex_killedDividedPower]
            exact hΦ.nonempty_layerComplex_killedWord rfl
              (by simp [Layer.cod, Piece.cap, Piece.cod]) (by rw [← hcapW]; rfl) _)
        (hΦ.nonempty_pathComplex_nil_killed _)))
  exact ⟨all.trans (hΦ.killedImageHomotopyEquiv fin)⟩

/-- **The first framed move**, at a stage with one pair to spare. -/
theorem nonempty_pathComplex_curl (hΦ : IsFoamation n Φ)
    {M M' : List (LinkLayer n)} (hM : CurlMove M M') (p q w w' : List (Strand n))
    (h : IsTanglePath w (M.map (Layer.whisker p q)) w')
    (h' : IsTanglePath w (M'.map (Layer.whisker p q)) w') (he : Even w.length)
    (hfit : FitsStage (s - 1) (M.map (Layer.whisker p q))) :
    Nonempty (HomotopyEquiv
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' h).1
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' h').1) := by
  obtain ⟨x, over, rfl, rfl⟩ := hM
  have hw : w = p ++ [x] ++ q := by
    rw [h.1]
    simp [Layer.whisker, Layer.dom, Piece.cup, Piece.dom]
  have hw' : w' = p ++ [x] ++ q := by
    rw [← h.2.2.2]
    simp [Layer.whisker, Layer.cod, Piece.cap, Piece.cod]
  subst hw hw'
  have hlen : p.length + q.length + 3 ≤ 2 * (s - 1) := by
    have := (hfit _ (List.mem_map_of_mem (List.mem_cons_self ..))).2
    simp [Layer.whisker, Layer.cod, Piece.cup, Piece.cod] at this
    omega
  have he' : Even (p.length + q.length + 1) := by
    simpa [add_comm, add_left_comm, add_assoc] using he
  have hnil : stageWeight s (p ++ [x] ++ q) + Udot.wtDiv (glRoot (2 * s)) [] =
      stageWeight s (p ++ [x] ++ q) := by simp [Udot.wtDiv]
  -- a curl whose first two layers slide is a cup, a crossing and a cap on its strands
  have reduce : ∀ (L₁ L₂ : List (LinkLayer n)) (c : LinkLayer n)
      (h₁ : IsTanglePath (p ++ [x] ++ q) (L₁ ++ [c]) (p ++ [x] ++ q))
      (h₂ : IsTanglePath (p ++ [x] ++ q) (L₂ ++ [c]) (p ++ [x] ++ q)),
      (∀ (w' : List (Strand n)) (g : IsTanglePath (p ++ [x] ++ q) L₁ w')
        (g' : IsTanglePath (p ++ [x] ++ q) L₂ w'), Nonempty (HomotopyEquiv
          (pathComplex (fun u => completedObj Φ (stageWeight s u))
            (layerComplex Φ hΦ.additive hΦ.rickardBounded) L₁ _ w' g).1
          (pathComplex (fun u => completedObj Φ (stageWeight s u))
            (layerComplex Φ hΦ.additive hΦ.rickardBounded) L₂ _ w' g').1)) →
      Nonempty (HomotopyEquiv
        (pathComplex (fun u => completedObj Φ (stageWeight s u))
          (layerComplex Φ hΦ.additive hΦ.rickardBounded) (L₁ ++ [c]) _ _ h₁).1
        (pathComplex (fun u => completedObj Φ (stageWeight s u))
          (layerComplex Φ hΦ.additive hΦ.rickardBounded) (L₂ ++ [c]) _ _ h₂).1) :=
    fun L₁ L₂ c h₁ h₂ g => nonempty_pathComplex_congr (A := []) (C := [c]) _ _ h₁ h₂
      fun w w' hA g₁ g₂ => by
        obtain rfl : p ++ [x] ++ q = w := hA
        exact g w' g₁ g₂
  have small : ∀ (z a : Strand n) (o : Bool), FitsStage (s - 1)
      ([(([z], Piece.cup a, []) : LinkLayer n),
        ([], Piece.cross z a o, [a.reverse])].map (Layer.whisker p q)) := fun z a o => by
    simp [FitsStage, Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cross, Piece.dom,
      Piece.cod]
    omega
  have slide := fun (z a : Strand n) (o : Bool) (w' : List (Strand n)) g g' =>
    nonempty_pathComplex_cupSlide hΦ z a o p q (p ++ [x] ++ q) w' g g' he (small z a o)
  have slide' : ∀ (z a : Strand n) (o : Bool) (L₁ L₂ : List (LinkLayer n)),
      [(([z], Piece.cup a, []) : LinkLayer n), ([], Piece.cross z a o, [a.reverse])].map
          (Layer.whisker p q) = L₁ →
      [(([], Piece.cup a, [z]) : LinkLayer n), ([a], Piece.cross a.reverse z (!o), [])].map
          (Layer.whisker p q) = L₂ →
      ∀ (w' : List (Strand n)) (g : IsTanglePath (p ++ [x] ++ q) L₁ w')
        (g' : IsTanglePath (p ++ [x] ++ q) L₂ w'), Nonempty (HomotopyEquiv
          (pathComplex (fun u => completedObj Φ (stageWeight s u))
            (layerComplex Φ hΦ.additive hΦ.rickardBounded) L₁ _ w' g).1
          (pathComplex (fun u => completedObj Φ (stageWeight s u))
            (layerComplex Φ hΦ.additive hΦ.rickardBounded) L₂ _ w' g').1) := by
    intro z a o L₁ L₂ e₁ e₂
    subst e₁ e₂
    exact slide z a o
  have zig := fun h0 => hasFactorialMultiplicity_zigzag (k := k) (s := s) p q x he' (by omega) h0
  have zag := fun h0 => hasFactorialMultiplicity_zagzig (k := k) (s := s) p q x.reverse he'
      (by omega) h0
  simp only [Strand.reverse_reverse] at zag
  -- the curl `M`
  have eM : [(([x], Piece.cup x, []) : LinkLayer n), ([], Piece.cross x x over, [x.reverse]),
      ([x], Piece.cap x.reverse, [])].map (Layer.whisker p q) =
      [((p ++ [x], Piece.cup x, q) : LinkLayer n), (p, Piece.cross x x over, x.reverse :: q)] ++
        [(p ++ [x], Piece.cap x.reverse, q)] := by simp [Layer.whisker]
  have eM' : [(([], Piece.cup x.reverse, [x]) : LinkLayer n),
      ([x.reverse], Piece.cross x x over, []),
      ([], Piece.cap x, [x])].map (Layer.whisker p q) =
      [((p, Piece.cup x.reverse, x :: q) : LinkLayer n),
        (p ++ [x.reverse], Piece.cross x x over, q)] ++ [(p, Piece.cap x, x :: q)] := by
    simp [Layer.whisker]
  revert h h'
  rw [eM, eM']
  intro h h'
  obtain ⟨e₁⟩ : Nonempty (HomotopyEquiv
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ _ _ h).1
      (hΦ.killedImage (killedMember k n [] _ _ hnil (turnDegree x.reverse (!over))
        (turnQuantum x.reverse (!over)))).1) := by
    have hp' : IsTanglePath (p ++ [x] ++ q) ([((p, Piece.cup x, x :: q) : LinkLayer n),
        (p ++ [x], Piece.cross x.reverse x.reverse.reverse (!over), q)] ++
          [(p ++ [x], Piece.cap x.reverse, q)]) (p ++ [x] ++ q) := by
      simp [IsTanglePath, Diagram.Layered.IsPath, Layer.dom, Layer.cod, Piece.cup, Piece.cap,
        Piece.cross, Piece.dom, Piece.cod]
    obtain ⟨f⟩ := reduce _ _ _ h hp' (slide' x x over _ _ (by simp [Layer.whisker])
      (by simp [Layer.whisker]))
    obtain ⟨g⟩ := nonempty_pathComplex_cupTurn hΦ x.reverse x (!over) p (x :: q) (p ++ [x]) q rfl
      (by simp) (by simp) (by simpa [add_comm, add_left_comm, add_assoc] using he')
      (by simp; omega) (by rw [Strand.reverse_reverse]; exact zig) hnil hp'
    exact ⟨f.trans g⟩
  -- the curl `M'`
  obtain ⟨e₂⟩ : Nonempty (HomotopyEquiv
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ _ _ h').1
      (hΦ.killedImage (killedMember k n [] _ _ hnil (turnDegree x (!over))
        (turnQuantum x (!over)))).1) := by
    have hp' : IsTanglePath (p ++ [x] ++ q) ([((p ++ [x], Piece.cup x.reverse, q) : LinkLayer n),
        (p, Piece.cross x x.reverse (!over), x :: q)] ++ [(p, Piece.cap x, x :: q)])
          (p ++ [x] ++ q) := by
      simp [IsTanglePath, Diagram.Layered.IsPath, Layer.dom, Layer.cod, Piece.cup, Piece.cap,
        Piece.cross, Piece.dom, Piece.cod]
    obtain ⟨f⟩ := reduce _ _ _ hp' h' (slide' x x.reverse (!over) _ _ (by simp [Layer.whisker])
      (by simp [Layer.whisker]))
    obtain ⟨g⟩ := nonempty_pathComplex_cupTurn hΦ x x.reverse (!over) (p ++ [x]) q p (x :: q)
      (List.append_assoc p [x] q).symm (by simp) (by simp)
      (by simpa [add_comm, add_left_comm, add_assoc] using he')
      (by simp; omega) zag hnil hp'
    exact ⟨f.symm.trans g⟩
  obtain ⟨hd, hq⟩ := turnDegree_reverse x (!over)
  rw [hd, hq] at e₁
  exact ⟨e₁.trans e₂.symm⟩

end Layers

end FoamCat

end
