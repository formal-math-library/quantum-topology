/-
The tops of two cubes of a third move, matched through their triple edges.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdFamily

/-!
# The top of a cube through a triple edge

At the top of a cube the way down to the triple edge and up again squares to one on the kernel,
when it does so at the triple edge, lands in the kernel and tells the vectors of the kernel apart.
Two such kernels are matched by an isomorphism of the triple edges, and the steps from the tops
agree when they do on what comes up from the triple edges.

* `GlFoam.BraidCube.TopTrip`: the way down and up.
* `GlFoam.BraidCube.topMap`: the map of the kernels, with `GlFoam.BraidCube.topMap_topMap` and
  `GlFoam.BraidCube.topMap_step`.
* `GlFoam.BraidCube.TopPair`: natural ways through the triple edges of two families of cubes,
  with `GlFoam.BraidCube.TopPair.isNaturalPart_top` and `GlFoam.BraidCube.TopPair.exists_match`.
-/

namespace GlFoam

namespace BraidCube

section Algebra

variable {R : Type*} [CommRing R] {Tabc Tab Tac Tbc Ta Tb Tc T₀ E : Type*}
  [AddCommGroup Tabc] [Module R Tabc] [AddCommGroup Tab] [Module R Tab]
  [AddCommGroup Tac] [Module R Tac] [AddCommGroup Tbc] [Module R Tbc]
  [AddCommGroup Ta] [Module R Ta] [AddCommGroup Tb] [Module R Tb]
  [AddCommGroup Tc] [Module R Tc] [AddCommGroup T₀] [Module R T₀]
  [AddCommGroup E] [Module R E]

/-- The way from the top down to a triple edge and up again. -/
structure TopTrip (K : BraidCube R Tabc Tab Tac Tbc Ta Tb Tc T₀) (E : Type*) [AddCommGroup E]
    [Module R E] where
  /-- The map down to the triple edge. -/
  down : Tabc →ₗ[R] E
  /-- The map up from it. -/
  up : E →ₗ[R] Tabc
  /-- What comes up lies in the kernel at the top. -/
  H_abcB_up : ∀ e, K.H (K.abcB (up e)) = 0
  /-- The round trip at the triple edge squares to one. -/
  sq : ∀ e, down (up (down (up e))) = e
  /-- The map down tells the vectors of the kernel apart. -/
  eq_zero : ∀ x, K.H (K.abcB x) = 0 → down x = 0 → x = 0

variable {K : BraidCube R Tabc Tab Tac Tbc Ta Tb Tc T₀} (T : TopTrip K E)

/-- What comes up is fixed by the idempotent. -/
theorem TopTrip.topPart_up (e : E) : K.topPart (T.up e) = T.up e := by
  simp [topPart, T.H_abcB_up]

/-- **On the kernel the round trip squares to one.** -/
theorem TopTrip.trip_trip (x : Tabc) :
    T.up (T.down (T.up (T.down (K.topPart x)))) = K.topPart x :=
  sub_eq_zero.1 (T.eq_zero _ (by simp [T.H_abcB_up, K.H_abcB_topPart]) (by simp [T.sq]))

variable {Sabc Sab Sac Sbc Sa Sb Sc S₀ E' : Type*}
  [AddCommGroup Sabc] [Module R Sabc] [AddCommGroup Sab] [Module R Sab]
  [AddCommGroup Sac] [Module R Sac] [AddCommGroup Sbc] [Module R Sbc]
  [AddCommGroup Sa] [Module R Sa] [AddCommGroup Sb] [Module R Sb]
  [AddCommGroup Sc] [Module R Sc] [AddCommGroup S₀] [Module R S₀]
  [AddCommGroup E'] [Module R E']
  {L : BraidCube R Sabc Sab Sac Sbc Sa Sb Sc S₀} (T' : TopTrip L E') (A : E ≃ₗ[R] E')

/-- The map of the kernels through the triple edges. -/
def topMap : Tabc →ₗ[R] Sabc :=
  (T'.up ∘ₗ A.toLinearMap ∘ₗ T.down) ∘ₗ (T.up ∘ₗ T.down) ∘ₗ K.topPart

/-- It lives on the kernels. -/
theorem topPart_topMap (x : Tabc) : L.topPart (topMap T T' A (K.topPart x)) = topMap T T' A x := by
  simp [topMap, T'.topPart_up, K.topPart_topPart]

/-- **The maps back and forth compose to the idempotent.** -/
theorem topMap_topMap (x : Tabc) : topMap T' T A.symm (topMap T T' A x) = K.topPart x := by
  simp [topMap, T'.topPart_up, T'.sq, T.trip_trip]

/-- **The steps from the tops agree** when they do on what comes up from the triple edge. -/
theorem topMap_step {Y Y' : Type*} [AddCommGroup Y] [Module R Y] [AddCommGroup Y'] [Module R Y']
    {s : Tabc →ₗ[R] Y} {s' : Sabc →ₗ[R] Y'} {φ : Y →ₗ[R] Y'}
    (h : ∀ e, s' (T'.up (A e)) = φ (s (T.up e))) (x : Tabc) :
    s' (topMap T T' A x) = φ (s (K.topPart x)) := by
  simp [topMap, h, T.trip_trip]

end Algebra

section Natural

open BraidCorner

variable {k R : Type} [CommRing k] [CommRing R] {O : Type} {M M' : O → BraidCorner → Type}
  [∀ o l, AddCommGroup (M o l)] [∀ o l, Module R (M o l)] [∀ o l, Module k (M o l)]
  [∀ o l, AddCommGroup (M' o l)] [∀ o l, Module R (M' o l)] [∀ o l, Module k (M' o l)]
  {F : StateFamily k R M} {F' : StateFamily k R M'}
  {step : ∀ o o' l, M o l →ₗ[R] M o' l} {step' : ∀ o o' l, M' o l →ₗ[R] M' o' l}
  {K : ∀ o, Over R M o} {L : ∀ o, Over R M' o} {E E' : O → Type}
  [∀ o, AddCommGroup (E o)] [∀ o, Module R (E o)] [∀ o, AddCommGroup (E' o)]
  [∀ o, Module R (E' o)]

/-- The idempotent at the top is natural. -/
theorem isNaturalPart_topPart
    (hB : IsNaturalPart F F step step fun o => (K o).abcB)
    (hH : IsNaturalPart F F step step fun o => (K o).H) :
    IsNaturalPart F F step step fun o => (K o).topPart := by
  refine ⟨fun o j x hx => ?_, fun o o' x => ?_⟩
  · exact Submodule.sub_mem _ hx ((hH.comp hB).1 o j x hx)
  · have e := (hH.comp hB).2 o o' x
    simp only [LinearMap.comp_apply] at e
    simp [topPart, e]

variable (F F' step step' K L E E') in
/-- Natural ways through the triple edges of two families of cubes, and between the edges. -/
structure TopPair where
  /-- The ways of the first cubes. -/
  fst : ∀ o, TopTrip (K o) (E o)
  /-- The ways of the second cubes. -/
  snd : ∀ o, TopTrip (L o) (E' o)
  /-- The isomorphism of the triple edges. -/
  edge : ∀ o, E o ≃ₗ[R] E' o
  /-- The round trip in the first cubes is natural. -/
  natural_fst : IsNaturalPart F F step step fun o => (fst o).up ∘ₗ (fst o).down
  /-- The round trip in the second cubes is natural. -/
  natural_snd : IsNaturalPart F' F' step' step' fun o => (snd o).up ∘ₗ (snd o).down
  /-- The way across is natural. -/
  natural_across : IsNaturalPart F F' step step' fun o =>
    (snd o).up ∘ₗ (edge o).toLinearMap ∘ₗ (fst o).down
  /-- The way back is natural. -/
  natural_back : IsNaturalPart F' F step' step fun o =>
    (fst o).up ∘ₗ (edge o).symm.toLinearMap ∘ₗ (snd o).down

/-- **The maps of the kernels are natural.** -/
theorem TopPair.isNaturalPart_top (P : TopPair F F' step step' K L E E')
    (hB : IsNaturalPart F F step step fun o => (K o).abcB)
    (hH : IsNaturalPart F F step step fun o => (K o).H)
    (hB' : IsNaturalPart F' F' step' step' fun o => (L o).abcB)
    (hH' : IsNaturalPart F' F' step' step' fun o => (L o).H) :
    IsNaturalPart F F' step step' (fun o => topMap (P.fst o) (P.snd o) (P.edge o)) ∧
      IsNaturalPart F' F step' step fun o => topMap (P.snd o) (P.fst o) (P.edge o).symm :=
  ⟨P.natural_across.comp (P.natural_fst.comp (isNaturalPart_topPart hB hH)),
    P.natural_back.comp (P.natural_snd.comp (isNaturalPart_topPart hB' hH'))⟩

/-- **The steps from the tops agree** on what comes up from the triple edges, with isomorphisms
of the upper pairs. -/
def TopPair.StepsAgree (P : TopPair F F' step step' K L E E')
    (ab : ∀ o, M o .ab ≃ₗ[R] M' o .bc)
    (bc : ∀ o, M o .bc ≃ₗ[R] M' o .ab) : Prop :=
  (∀ o, (L o).abcA ∘ₗ (P.snd o).up ∘ₗ (P.edge o).toLinearMap =
    (ab o).toLinearMap ∘ₗ (K o).abcC ∘ₗ (P.fst o).up) ∧
  ∀ o, (L o).abcC ∘ₗ (P.snd o).up ∘ₗ (P.edge o).toLinearMap =
    (bc o).toLinearMap ∘ₗ (K o).abcA ∘ₗ (P.fst o).up

/-- The steps from the tops then agree through the maps of the kernels. -/
theorem TopPair.StepsAgree.top_step {P : TopPair F F' step step' K L E E'}
    {ab : ∀ o, M o .ab ≃ₗ[R] M' o .bc} {bc : ∀ o, M o .bc ≃ₗ[R] M' o .ab}
    (h : P.StepsAgree ab bc) (o : O) :
    (∀ x, (L o).abcA (topMap (P.fst o) (P.snd o) (P.edge o) x) =
        ab o ((K o).abcC ((K o).topPart x))) ∧
      ∀ x, (L o).abcC (topMap (P.fst o) (P.snd o) (P.edge o) x) =
        bc o ((K o).abcA ((K o).topPart x)) :=
  ⟨fun x => topMap_step (φ := (ab o).toLinearMap) _ _ _ (LinearMap.congr_fun (h.1 o)) x,
    fun x => topMap_step (φ := (bc o).toLinearMap) _ _ _ (LinearMap.congr_fun (h.2 o)) x⟩

/-- **Natural ways through the triple edges complete a matching** of the upper pairs and the
lower corners to one of the cubes. -/
theorem TopPair.exists_match (P : TopPair F F' step step' K L E E')
    (hB : IsNaturalPart F F step step fun o => (K o).abcB)
    (hH : IsNaturalPart F F step step fun o => (K o).H)
    (hB' : IsNaturalPart F' F' step' step' fun o => (L o).abcB)
    (hH' : IsNaturalPart F' F' step' step' fun o => (L o).H)
    {ab : ∀ o, M o .ab ≃ₗ[R] M' o .bc} {bc : ∀ o, M o .bc ≃ₗ[R] M' o .ab}
    {b : ∀ o, M o .b ≃ₗ[R] M' o .c} {c : ∀ o, M o .c ≃ₗ[R] M' o .b}
    {none : ∀ o, M o .none ≃ₗ[R] M' o .none} (hT : P.StepsAgree ab bc)
    (hab : ∀ o, (∀ x, (L o).bcB (ab o x) = b o ((K o).abA x)) ∧
      ∀ x, (L o).bcC (ab o x) = c o ((K o).acA ((K o).G ((K o).abB x))))
    (hbc : ∀ o, (∀ x, (L o).acA ((L o).G ((L o).abB (bc o x))) = b o ((K o).bcC x)) ∧
      ∀ x, (L o).abA (bc o x) = c o ((K o).bcB x))
    (hbot : ∀ o, (∀ x, (L o).cC (b o x) = none o ((K o).bB x)) ∧
      ∀ x, (L o).bB (c o x) = none o ((K o).cC x))
    (pairs : IsNaturalPart F F' step step' (fun o => (ab o).toLinearMap) ∧
      IsNaturalPart F F' step step' fun o => (bc o).toLinearMap)
    (singles : IsNaturalPart F F' step step' (fun o => (b o).toLinearMap) ∧
      IsNaturalPart F F' step step' (fun o => (c o).toLinearMap) ∧
      IsNaturalPart F F' step step' fun o => (none o).toLinearMap)
    (symm_part : (∀ o j y, y ∈ F'.part o .bc j → (ab o).symm y ∈ F.part o .ab j) ∧
      (∀ o j y, y ∈ F'.part o .ab j → (bc o).symm y ∈ F.part o .bc j) ∧
      (∀ o j y, y ∈ F'.part o .c j → (b o).symm y ∈ F.part o .b j) ∧
      (∀ o j y, y ∈ F'.part o .b j → (c o).symm y ∈ F.part o .c j) ∧
      ∀ o j y, y ∈ F'.part o .none j → (none o).symm y ∈ F.part o .none j) :
    ∃ m : ∀ o, Match (K o) (L o), Match.IsNatural F F' step step' m :=
  ⟨fun o =>
    { top := topMap (P.fst o) (P.snd o) (P.edge o)
      topInv := topMap (P.snd o) (P.fst o) (P.edge o).symm
      ab := ab o
      bc := bc o
      b := b o
      c := c o
      none := none o
      top_spec := ⟨topPart_topMap _ _ _, topPart_topMap _ _ _, topMap_topMap _ _ _,
        fun x => topMap_topMap (P.snd o) (P.fst o) (P.edge o).symm x⟩
      top_step := hT.top_step o
      ab_step := hab o
      bc_step := hbc o
      bot_step := hbot o },
    { top := P.isNaturalPart_top hB hH hB' hH'
      pairs := pairs
      singles := singles
      symm_part := symm_part }⟩

end Natural

end BraidCube

end GlFoam
