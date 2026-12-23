/-
The Kirby diagram of the plat of a braid word, its charges and its signature.
-/
import Canon.Lemmas.Inertia.CommonPullback
import Canon.Lemmas.Inertia.ToQuadraticForm
import Canon.Lemmas.Kirby.SignatureInvariance
import Canon.Lemmas.Kontsevich.Combinatorial.PlatCharges
import Canon.Lemmas.StatementNotions.RelativeCobordism.Drawn

/-!
# The Kirby diagram of a plat

The plat of a braid word is drawn by a Kirby diagram without dotted unknots.  Its charges are the
labellings of the components of the closed braid, and their value is the pairing of the word.  So
its signature is that of the linking matrix of the word.

## Main results

* `Kirby.KirbyDiagram.exists_draws_platSlabs`: a diagram of the plat and its charges.
* `Kirby.KirbyDiagram.signature_eq_of_charges`: its signature.
-/

open Braid CategoryTheory MonoidalCategory Autonomous.WordCat StatementNotions Kontsevich.Plat
open StrandChord.Plat (isUp slot)
open TangleB (RibbonCat FT)
open TangleB.RibbonCat (ofList ofWord)

namespace Kirby.KirbyDiagram

/-! ### One slab -/

section

variable {V S : Type*} [AddCommGroup V] [AddCommGroup S] (β : V →+ V →+ S)

/-- The charges of a diagram between vertical strands. -/
theorem charges_between {p q : ℕ} (a b : ℕ) (D : KirbyDiagram p q) (X Y : List V) (s : S) :
    charges β ((KirbyDiagram.id a).tensor (D.tensor (KirbyDiagram.id b))) X Y s ↔
      ∃ A B X' Y', A.length = a ∧ B.length = b ∧ X = A ++ (X' ++ B) ∧ Y = A ++ (Y' ++ B) ∧
        charges β D X' Y' s := by
  constructor
  · rintro ⟨A, Z, A', Z', _, _, rfl, rfl, rfl, ⟨rfl, hA, rfl⟩, X', B, Y', B', _, _, rfl, rfl, rfl,
      h, rfl, hB, rfl⟩
    exact ⟨A, B, X', Y', hA, hB, rfl, rfl, by simpa using h⟩
  · rintro ⟨A, B, X', Y', hA, hB, rfl, rfl, h⟩
    exact ⟨A, _, A, _, 0, s, rfl, rfl, (zero_add s).symm, ⟨rfl, hA, rfl⟩, X', B, Y', B, s, 0, rfl,
      rfl, (add_zero s).symm, h, rfl, hB, rfl⟩

omit [AddCommGroup V] in
/-- A row before and after two neighbouring entries change places. -/
theorem exists_ofFn_eq_append {m : ℕ} (F : Fin m → V) (i : Fin (m - 1)) :
    ∃ A B : List V, A.length = i ∧ B.length = m - (i + 2) ∧
      List.ofFn F = A ++ ([F ⟨i, by omega⟩, F ⟨i + 1, by omega⟩] ++ B) ∧
      List.ofFn (F ∘ BraidGroup.adjSwap m i) =
        A ++ ([F ⟨i + 1, by omega⟩, F ⟨i, by omega⟩] ++ B) := by
  have hi := i.isLt
  refine ⟨List.ofFn fun k : Fin i => F ⟨k, by omega⟩,
    List.ofFn fun k : Fin (m - (i + 2)) => F ⟨k + (i + 2), by omega⟩, by simp, by simp, ?_, ?_⟩
  all_goals
    refine List.ext_getElem (by simp; omega) fun k h₁ h₂ => ?_
    rw [List.length_ofFn] at h₁
    simp only [List.getElem_append, List.length_ofFn, List.getElem_ofFn, List.length_cons,
      List.length_nil]
    split_ifs with h h'
  · rfl
  · obtain rfl | rfl : k = i.val ∨ k = i.val + 1 := by omega
    · simp
    · simp
  · congr 2
    omega
  · exact congrArg F (Fin.ext (adjSwap_val_other i (by simp only; omega) (by simp only; omega)))
  · obtain rfl | rfl : k = i.val ∨ k = i.val + 1 := by omega
    · simpa using congrArg F (Fin.ext (adjSwap_val_left i rfl))
    · simpa using congrArg F (Fin.ext (adjSwap_val_right i rfl))
  · refine congrArg F (Fin.ext ?_)
    rw [adjSwap_val_other i (by simp only; omega) (by simp only; omega)]
    simp only
    omega

/-- The charges of a crossing of two neighbouring strands. -/
theorem charges_letter {m : ℕ} (i : Fin (m - 1)) (o : Bool) (X Y : List V) (s : S) :
    charges β ((KirbyDiagram.id i).tensor ((bundleCrossing o 1 1).tensor
      (KirbyDiagram.id (m - (i + 2))))) X Y s ↔
      ∃ F : Fin m → V, X = List.ofFn F ∧ Y = List.ofFn (F ∘ BraidGroup.adjSwap m i) ∧
        s = if o then β (F ⟨i, by omega⟩) (F ⟨i + 1, by omega⟩)
          else -β (F ⟨i + 1, by omega⟩) (F ⟨i, by omega⟩) := by
  rw [charges_between]
  constructor
  · rintro ⟨A, B, X', Y', hA, hB, rfl, rfl, h⟩
    obtain ⟨x, y, rfl, rfl, rfl⟩ : ∃ x y, X' = [x, y] ∧ Y' = [y, x] ∧
        s = if o then β x y else -β y x := by
      cases o
      all_goals
        obtain ⟨u, v, hu, hv, rfl, rfl, rfl⟩ := h
        obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hu
        obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hv
        exact ⟨_, _, rfl, rfl, by simp⟩
    have hi := i.isLt
    obtain ⟨F, hF⟩ : ∃ F : Fin m → V, A ++ ([x, y] ++ B) = List.ofFn F :=
      ⟨fun k => (A ++ ([x, y] ++ B))[k]'(by simp; omega),
        List.ext_getElem (by simp; omega) (by simp)⟩
    obtain ⟨A', B', hA', hB', h₁, h₂⟩ := exists_ofFn_eq_append F i
    obtain ⟨rfl, e⟩ := List.append_inj (hF.trans h₁) (hA.trans hA'.symm)
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨F, hF, h₂.symm, rfl⟩
  · rintro ⟨F, rfl, rfl, rfl⟩
    obtain ⟨A, B, hA, hB, h, h'⟩ := exists_ofFn_eq_append F i
    refine ⟨A, B, _, _, hA, hB, h, h', ?_⟩
    cases o
    · exact ⟨[F ⟨i + 1, by omega⟩], [F ⟨i, by omega⟩], rfl, rfl, rfl, rfl, by simp⟩
    · exact ⟨[F ⟨i, by omega⟩], [F ⟨i + 1, by omega⟩], rfl, rfl, rfl, rfl, by simp⟩

end

/-- A crossing of two strands draws the crossing of two signs. -/
theorem drawsClass_crossing (o s t : Bool) : DrawsClass (bundleCrossing o 1 1)
    (FT.classFunctor.map (RibbonCat.proj.map (genHom (S := RibbonCat.sig) (.box (o, s, t))))) := by
  have h : ∀ s t, β_ (FT.of [s]) (FT.of [t]) = FT.classFunctor.mapIso (RibbonCat.X s t) :=
    fun s t => Iso.ext ((FT.classFunctor_map_braiding_hom [s] [t]).symm.trans
      (congrArg (fun i : RibbonCat.pt s ⊗ RibbonCat.pt t ≅ RibbonCat.pt t ⊗ RibbonCat.pt s =>
        FT.classFunctor.map i.hom) (RibbonCat.braiding_pt_pt s t)))
  cases o
  · exact (congrArg (DrawsClass (crossingInv 1 1)) (congrArg Iso.inv (h t s))).mp
      (.crossingInv [t] [s])
  · exact (congrArg (DrawsClass (crossing 1 1)) (congrArg Iso.hom (h s t))).mp (.crossing [s] [t])

/-- A diagram between vertical strands draws a slab. -/
theorem drawsClass_slab (l r : List Bool) {g : Gen RibbonCat.sig} {p q : ℕ} {D : KirbyDiagram p q}
    (h : DrawsClass D (FT.classFunctor.map (RibbonCat.proj.map (genHom g))))
    {v w : List Bool} (hp : IsPath v [⟨l, g, r⟩] w) :
    DrawsClass ((KirbyDiagram.id l.length).tensor (D.tensor (KirbyDiagram.id r.length)))
      (FT.classFunctor.map (ofWord [⟨l, g, r⟩] hp)) := by
  obtain ⟨rfl, rfl⟩ := hp
  have h₁ := DrawsClass.tensor (DrawsClass.id l) (DrawsClass.tensor h (DrawsClass.id r))
  rw [id_tensorHom, tensorHom_id] at h₁
  have e : FT.classFunctor.map (ofWord [⟨l, g, r⟩] ⟨rfl, rfl⟩) =
      FT.of l ◁ (FT.classFunctor.map (RibbonCat.proj.map (genHom g)) ▷ FT.of r) :=
    (congrArg FT.classFunctor.map (RibbonCat.ofWord_singleton l g r ⟨rfl, rfl⟩)).trans
      ((FT.classFunctor_map_whiskerLeft (ofList l) _).trans
        (congrArg (FT.of l ◁ ·) (FT.classFunctor_map_whiskerRight _ (ofList r))))
  exact (congrArg (DrawsClass _) e.symm).mp h₁

/-! ### The plat -/

/-- Each charge of a list, followed by its negative. -/
def pairList {V : Type*} [AddCommGroup V] (u : List V) : List V :=
  u.flatMap fun x => [x, -x]

theorem length_pairList {V : Type*} [AddCommGroup V] (u : List V) :
    (pairList u).length = 2 * u.length := by
  simp [pairList, mul_comm]

theorem length_pairWord (n : ℕ) : (pairWord n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pairWord, List.length_cons, ih]
    omega

/-- The charges of the places of a plat at its bottom. -/
theorem pairList_ofFn {V : Type*} [AddCommGroup V] {n : ℕ} (ℓ : Fin n → V) :
    pairList (List.ofFn ℓ) = List.ofFn (placeLabel ℓ fun k => -ℓ k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : List.ofFn (placeLabel ℓ fun k => -ℓ k) =
        ℓ 0 :: -ℓ 0 :: List.ofFn (placeLabel (fun k => ℓ k.succ) fun k => -ℓ k.succ) := by
      refine (List.ofFn_succ (n := 2 * n + 1) (f := placeLabel ℓ fun k => -ℓ k)).trans
        (congrArg₂ _ ?_ ((List.ofFn_succ (n := 2 * n)).trans (congrArg₂ _ ?_
          (congrArg List.ofFn (funext fun k => ?_)))))
      · simp [placeLabel, isUp, slot]
      · have h : 1 % (2 * (n + 1)) = 1 := Nat.mod_eq_of_lt (by omega)
        simp [placeLabel, isUp, slot, h]
      · have h₁ : isUp (n := n + 1) k.succ.succ = isUp k := by
          simp only [isUp, Fin.val_succ, decide_eq_decide]
          omega
        have h₂ : slot (n := n + 1) k.succ.succ = (slot k).succ :=
          Fin.ext (by simp only [StrandChord.Plat.val_slot, Fin.val_succ]; omega)
        simp only [placeLabel, h₁, h₂]
    rw [e, ← ih, List.ofFn_succ]
    rfl

/-- The cups of a plat give every pair of places opposite charges. -/
theorem exists_draws_cupSlabs (n : ℕ) : ∃ (b : ℕ) (D : KirbyDiagram 0 b), b = 2 * n ∧
    DrawsClass D (FT.classFunctor.map (ofWord (cupSlabs n) (isPath_cupSlabs n))) ∧
      ∀ {V S : Type} [AddCommGroup V] [AddCommGroup S] (β : V →+ V →+ S) (X Y : List V) (s : S),
        charges β D X Y s ↔ X = [] ∧ s = 0 ∧ ∃ u : List V, u.length = n ∧ Y = pairList u := by
  induction n with
  | zero =>
    refine ⟨0, KirbyDiagram.id 0, rfl, ?_, fun β X Y s => ⟨?_, ?_⟩⟩
    · exact (congrArg (DrawsClass _) (FT.classFunctor.map_id (ofList []))).mpr (.id [])
    · rintro ⟨rfl, h, rfl⟩
      obtain rfl := List.eq_nil_of_length_eq_zero h
      exact ⟨rfl, rfl, [], rfl, rfl⟩
    · rintro ⟨rfl, rfl, u, hu, rfl⟩
      obtain rfl := List.eq_nil_of_length_eq_zero hu
      exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨b, D, hb, hD, h⟩ := ih
    obtain rfl : b = 0 + (0 + (pairWord n).length) := by rw [length_pairWord]; omega
    have hp : IsPath (S := RibbonCat.sig) (pairWord n) [cupSlab n] (pairWord (n + 1)) :=
      ⟨rfl, rfl⟩
    have e : FT.classFunctor.map (ofWord (cupSlabs (n + 1)) (isPath_cupSlabs (n + 1))) =
        FT.classFunctor.map (ofWord (cupSlabs n) (isPath_cupSlabs n)) ≫
          FT.classFunctor.map (ofWord [cupSlab n] hp) := by
      rw [← FT.classFunctor.map_comp, ← RibbonCat.ofWord_append]
      exact congrArg FT.classFunctor.map (RibbonCat.ofWord_congr (by
        rw [cupSlabs, List.range_succ, List.map_append]; rfl) _ _)
    have hs := drawsClass_slab [] (pairWord n) (g := .cup false)
      ((congrArg (DrawsClass cup) (FT.classFunctor_map_cup false)).mpr (.cup false)) hp
    refine ⟨_, _, by simp [length_pairWord]; omega, (congrArg (DrawsClass _) e).mpr (hD.comp hs),
      fun β X Y s => ⟨?_, ?_⟩⟩
    · rintro ⟨Z, s₁, s₂, rfl, h₁, h₂⟩
      obtain ⟨rfl, rfl, u, hu, rfl⟩ := (h β _ _ _).1 h₁
      obtain ⟨A, B, X', Y', hA, hB, e₁, rfl, rfl, ⟨x, rfl⟩, rfl⟩ :=
        (charges_between β _ _ _ _ _ _).1 h₂
      obtain rfl := List.eq_nil_of_length_eq_zero hA
      exact ⟨rfl, add_zero _, x :: u, by simp [hu], by simpa [pairList] using e₁.symm⟩
    · rintro ⟨rfl, rfl, u, hu, rfl⟩
      obtain ⟨x, u, rfl⟩ := List.exists_cons_of_length_eq_add_one hu
      refine ⟨pairList u, 0, 0, (add_zero _).symm,
        (h β _ _ _).2 ⟨rfl, rfl, u, by simpa using hu, rfl⟩,
        (charges_between β _ _ _ _ _ _).2 ⟨[], pairList u, [], [x, -x], rfl, ?_, rfl, rfl, rfl,
          ⟨x, rfl⟩, rfl⟩⟩
      rw [length_pairList, length_pairWord]
      simpa using hu

/-- The caps of a plat close pairs of places with opposite charges. -/
theorem exists_draws_capSlabs (n : ℕ) : ∃ (a : ℕ) (D : KirbyDiagram a 0), a = 2 * n ∧
    DrawsClass D (FT.classFunctor.map (ofWord (capSlabs n) (isPath_capSlabs n))) ∧
      ∀ {V S : Type} [AddCommGroup V] [AddCommGroup S] (β : V →+ V →+ S) (X Y : List V) (s : S),
        charges β D X Y s ↔ Y = [] ∧ s = 0 ∧ ∃ u : List V, u.length = n ∧ X = pairList u := by
  induction n with
  | zero =>
    refine ⟨0, KirbyDiagram.id 0, rfl, ?_, fun β X Y s => ⟨?_, ?_⟩⟩
    · exact (congrArg (DrawsClass _) (FT.classFunctor.map_id (ofList []))).mpr (.id [])
    · rintro ⟨rfl, h, rfl⟩
      obtain rfl := List.eq_nil_of_length_eq_zero h
      exact ⟨rfl, rfl, [], rfl, rfl⟩
    · rintro ⟨rfl, rfl, u, hu, rfl⟩
      obtain rfl := List.eq_nil_of_length_eq_zero hu
      exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨a, D, ha, hD, h⟩ := ih
    obtain rfl : a = 0 + (0 + (pairWord n).length) := by rw [length_pairWord]; omega
    have hp : IsPath (S := RibbonCat.sig) (pairWord (n + 1)) [capSlab n] (pairWord n) :=
      ⟨rfl, rfl⟩
    have e : FT.classFunctor.map (ofWord (capSlabs (n + 1)) (isPath_capSlabs (n + 1))) =
        FT.classFunctor.map (ofWord [capSlab n] hp) ≫
          FT.classFunctor.map (ofWord (capSlabs n) (isPath_capSlabs n)) := by
      rw [← FT.classFunctor.map_comp, ← RibbonCat.ofWord_append]
      exact congrArg FT.classFunctor.map (RibbonCat.ofWord_congr (by
        rw [capSlabs, List.range_succ, List.reverse_append]; rfl) _ _)
    have hs := drawsClass_slab [] (pairWord n) (g := .cap true)
      ((congrArg (DrawsClass cap) (FT.classFunctor_map_cap true)).mpr (.cap true)) hp
    refine ⟨_, _, by simp [length_pairWord]; omega, (congrArg (DrawsClass _) e).mpr (hs.comp hD),
      fun β X Y s => ⟨?_, ?_⟩⟩
    · rintro ⟨Z, s₁, s₂, rfl, h₁, h₂⟩
      obtain ⟨rfl, rfl, u, hu, rfl⟩ := (h β _ _ _).1 h₂
      obtain ⟨A, B, X', Y', hA, hB, rfl, e₁, rfl, ⟨x, rfl⟩, rfl⟩ :=
        (charges_between β _ _ _ _ _ _).1 h₁
      obtain rfl := List.eq_nil_of_length_eq_zero hA
      exact ⟨rfl, add_zero _, x :: u, by simp [hu], by simpa [pairList] using e₁.symm⟩
    · rintro ⟨rfl, rfl, u, hu, rfl⟩
      obtain ⟨x, u, rfl⟩ := List.exists_cons_of_length_eq_add_one hu
      refine ⟨pairList u, 0, 0, (add_zero _).symm,
        (charges_between β _ _ _ _ _ _).2 ⟨[], pairList u, [x, -x], [], rfl, ?_, rfl, rfl, rfl,
          ⟨x, rfl⟩, rfl⟩, (h β _ _ _).2 ⟨rfl, rfl, u, by simpa using hu, rfl⟩⟩
      rw [length_pairList, length_pairWord]
      simpa using hu

/-- The letters of a plat permute the charges, and the value is their pairing. -/
theorem exists_draws_letterSlabs {n : ℕ} (W : List (Fin (2 * n - 1) × Bool)) :
    ∃ (a b : ℕ) (D : KirbyDiagram a b), a = 2 * n ∧ b = 2 * n ∧
      (∀ (w : List Bool) (hp : IsPath (pairWord n) (letterSlabs W) w),
        DrawsClass D (FT.classFunctor.map (ofWord (letterSlabs W) hp))) ∧
      ∀ {V S : Type} [AddCommGroup V] [AddCommGroup S] (β : V →+ V →+ S) (X Y : List V) (s : S),
        charges β D X Y s ↔ ∃ F : Fin (2 * n) → V, X = List.ofFn F ∧
          Y = List.ofFn (F ∘ strandPerm W) ∧ s = pairing (fun x y => β x y) W.reverse F := by
  induction W with
  | nil =>
    refine ⟨_, _, KirbyDiagram.id (pairWord n).length, length_pairWord n, length_pairWord n, ?_,
      fun β X Y s => ⟨?_, ?_⟩⟩
    · rintro w rfl
      exact (congrArg (DrawsClass _) (FT.classFunctor.map_id (ofList (pairWord n)))).mpr (.id _)
    · rintro ⟨rfl, h, rfl⟩
      rw [length_pairWord] at h
      have e : X = List.ofFn fun k : Fin (2 * n) => X[k]'(by omega) :=
        List.ext_getElem (by simp [h]) (by simp)
      exact ⟨_, e, e, rfl⟩
    · rintro ⟨F, rfl, rfl, rfl⟩
      exact ⟨rfl, by rw [length_pairWord, List.length_ofFn], rfl⟩
  | cons a W ih =>
    obtain ⟨p, q, D, hp, hq, hD, h⟩ := ih
    have ha := a.1.isLt
    have hl : (strandSigns W).length = 2 * n := by simp [strandSigns]
    have e1 : ((strandSigns W).take a.1).length = a.1 := by simp [hl]; omega
    have e2 : ((strandSigns W).drop (a.1 + 2)).length = 2 * n - (a.1 + 2) := by simp [hl]
    have hval : ∀ {V S : Type} [AddCommGroup V] [AddCommGroup S] (β : V →+ V →+ S)
        (F : Fin (2 * n) → V), pairing (fun x y => β x y) (a :: W).reverse F =
          pairing (fun x y => β x y) W.reverse F +
            if a.2 then β ((F ∘ strandPerm W) ⟨a.1, by omega⟩)
              ((F ∘ strandPerm W) ⟨a.1 + 1, by omega⟩)
            else -β ((F ∘ strandPerm W) ⟨a.1 + 1, by omega⟩)
              ((F ∘ strandPerm W) ⟨a.1, by omega⟩) := fun β F => by
      rw [List.reverse_cons, pairing_append, strandPerm_reverse, inv_inv, pairing_cons,
        pairing_nil, add_zero]
    obtain rfl : q = a.1.val + (1 + 1 + (2 * n - (a.1.val + 2))) := by omega
    refine ⟨_, _, D.comp ((KirbyDiagram.id a.1.val).tensor ((bundleCrossing a.2 1 1).tensor
      (KirbyDiagram.id (2 * n - (a.1.val + 2))))), hp, by omega, fun w hw => ?_,
        fun β X Y s => ⟨?_, ?_⟩⟩
    · obtain ⟨v, h₁, h₂⟩ := isPath_append_iff.1 hw
      have hs := drawsClass_slab _ _ (drawsClass_crossing a.2 _ _) h₂
      rw [e1, e2] at hs
      have e : FT.classFunctor.map (ofWord (letterSlabs (a :: W)) hw) =
          FT.classFunctor.map (ofWord (letterSlabs W) h₁) ≫ FT.classFunctor.map (ofWord _ h₂) := by
        rw [← FT.classFunctor.map_comp, ← RibbonCat.ofWord_append]
        rfl
      exact (congrArg (DrawsClass _) e).mpr ((hD v h₁).comp hs)
    · rintro ⟨Z, s₁, s₂, rfl, h₁, h₂⟩
      obtain ⟨F, rfl, rfl, rfl⟩ := (h β _ _ _).1 h₁
      obtain ⟨G, e, rfl, rfl⟩ := (charges_letter β _ _ _ _ _).1 h₂
      obtain rfl := List.ofFn_injective e
      exact ⟨F, rfl, by rw [strandPerm_cons]; rfl, (hval β F).symm⟩
    · rintro ⟨F, rfl, rfl, rfl⟩
      exact ⟨List.ofFn (F ∘ strandPerm W), _, _, hval β F, (h β _ _ _).2 ⟨F, rfl, rfl, rfl⟩,
        (charges_letter β _ _ _ _ _).2 ⟨F ∘ strandPerm W, rfl, by rw [strandPerm_cons]; rfl, rfl⟩⟩

open ReshetikhinTuraev

/-- The labels of strands that are kept along the strands are labels of components. -/
theorem comp_strandPerm_inv_eq_iff {V : Type*} {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (ℓ : Fin n → V) :
    ℓ ∘ ⇑(strandPerm w)⁻¹ = ℓ ↔ ∃ x : Component w → V, ℓ = x ∘ Component.mk w := by
  constructor
  · intro h
    have h₁ : ∀ k, ℓ (strandPerm w k) = ℓ k := fun k => by
      simpa using (congrFun h (strandPerm w k)).symm
    have h₂ : ∀ (i : ℕ) (k : Fin n), ℓ ((strandPerm w ^ i) k) = ℓ k := fun i k => by
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, h₁, ih]
    have h₃ : ∀ a b, Component.mk w a = Component.mk w b → ℓ a = ℓ b := fun a b hab => by
      obtain ⟨i, rfl⟩ := ((Component.mk_eq_mk_iff w a b).1 hab).exists_nat_pow_eq
      exact (h₂ i a).symm
    exact ⟨fun c => ℓ (Function.surjInv (Component.mk_surjective w) c), funext fun k =>
      h₃ _ _ (Function.surjInv_eq (Component.mk_surjective w) _).symm⟩
  · rintro ⟨x, rfl⟩
    funext k
    have := Component.mk_strandPerm w ((strandPerm w)⁻¹ k)
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at this
    exact congrArg x this.symm

/-- **A diagram of the plat of a braid word.**  Its charges are the labellings of the components of
the closed braid, with the pairing of the word as their value. -/
theorem exists_draws_platSlabs {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    ∃ D : KirbyDiagram 0 0,
      (∀ hp : IsPath (S := RibbonCat.sig) [] (platSlabs (platWord w.reverse)) [],
        DrawsClass D (FT.classFunctor.map (ofWord (platSlabs (platWord w.reverse)) hp))) ∧
      ∀ {V S : Type} [AddCommGroup V] [AddCommGroup S] (β : V →+ V →+ S) (s : S),
        charges β D [] [] s ↔ ∃ x : Component w → V,
          s = pairing (fun x y => β x y) w (x ∘ Component.mk w) := by
  obtain ⟨b, D₁, hb, h₁, h₁'⟩ := exists_draws_cupSlabs n
  obtain ⟨p, q, D₂, hp, hq, h₂, h₂'⟩ := exists_draws_letterSlabs (platWord w.reverse)
  obtain ⟨a, D₃, ha, h₃, h₃'⟩ := exists_draws_capSlabs n
  obtain rfl : b = p := hb.trans hp.symm
  obtain rfl : a = q := ha.trans hq.symm
  refine ⟨D₁.comp (D₂.comp D₃), fun h => ?_, fun {V S} _ _ β s => ?_⟩
  · obtain ⟨v, k₁, k⟩ := isPath_append_iff.1 h
    obtain ⟨v', k₂, k₃⟩ := isPath_append_iff.1 k
    obtain rfl := RibbonCat.isPath_tgt_unique k₁ (isPath_cupSlabs n)
    obtain rfl := RibbonCat.isPath_src_unique k₃ (isPath_capSlabs n)
    have e : FT.classFunctor.map (ofWord (platSlabs (platWord w.reverse)) h) =
        FT.classFunctor.map (ofWord _ k₁) ≫ FT.classFunctor.map (ofWord _ k₂) ≫
          FT.classFunctor.map (ofWord _ k₃) := by
      rw [← FT.classFunctor.map_comp, ← FT.classFunctor.map_comp]
      rfl
    exact (congrArg (DrawsClass _) e).mpr (h₁.comp ((h₂ _ _).comp h₃))
  have hσ : ∀ ℓ : Fin n → V, (placeLabel ℓ fun k => -ℓ k) ∘ strandPerm (platWord w.reverse) =
      placeLabel (ℓ ∘ ⇑(strandPerm w)⁻¹) fun k => -ℓ k := fun ℓ => by
    funext e
    simp only [Function.comp_apply, placeLabel]
    rcases Nat.mod_two_eq_zero_or_one e.val with he | he
    · have h := strandPerm_platWord_even w.reverse (slot e) (j := e)
        (by rw [StrandChord.Plat.val_slot]; omega)
      rw [strandPerm_reverse] at h
      rw [if_pos (by simp [isUp, h]), if_pos (by simp [isUp, he])]
      exact congrArg ℓ (Fin.ext (by rw [StrandChord.Plat.val_slot, h]; omega))
    · have h : ¬ isUp e = true := by simp [isUp, he]
      rw [strandPerm_platWord_odd _ he, if_neg h, if_neg h]
  have hval : ∀ ℓ : Fin n → V, ℓ ∘ ⇑(strandPerm w)⁻¹ = ℓ →
      pairing (fun x y => β x y) (platWord w.reverse).reverse (placeLabel ℓ fun k => -ℓ k) =
        pairing (fun x y => β x y) w ℓ := fun ℓ h => by
    have := pairing_platWord β (fun k => -ℓ k) w ℓ
    rw [h] at this
    exact add_right_cancel this
  constructor
  · rintro ⟨Z, s₁, s₂, rfl, h, Z', s₃, s₄, rfl, h', h''⟩
    obtain ⟨-, rfl, u, hu, rfl⟩ := (h₁' β _ _ _).1 h
    obtain ⟨-, rfl, v, hv, rfl⟩ := (h₃' β _ _ _).1 h''
    obtain ⟨F, hF, hF', rfl⟩ := (h₂' β _ _ _).1 h'
    obtain ⟨ℓ, rfl⟩ : ∃ ℓ : Fin n → V, u = List.ofFn ℓ :=
      ⟨fun k => u[k]'(by omega), List.ext_getElem (by simp [hu]) (by simp)⟩
    obtain ⟨ℓ', rfl⟩ : ∃ ℓ : Fin n → V, v = List.ofFn ℓ :=
      ⟨fun k => v[k]'(by omega), List.ext_getElem (by simp [hv]) (by simp)⟩
    rw [pairList_ofFn] at hF hF'
    obtain rfl := List.ofFn_injective hF
    have hF' := List.ofFn_injective hF'
    rw [hσ] at hF'
    have h₀ : ℓ ∘ ⇑(strandPerm w)⁻¹ = ℓ := by
      funext k
      have he := congrFun hF' (StrandChord.Plat.even k)
      have ho := congrFun hF' (StrandChord.Plat.odd k)
      simp only [placeLabel, StrandChord.Plat.isUp_even, StrandChord.Plat.isUp_odd,
        StrandChord.Plat.slot_even, StrandChord.Plat.slot_odd, if_true, Bool.false_eq_true,
        if_false, neg_inj] at he ho
      exact he.symm.trans ho
    obtain ⟨x, rfl⟩ := (comp_strandPerm_inv_eq_iff w ℓ).1 h₀
    exact ⟨x, by rw [zero_add, add_zero, hval _ h₀]⟩
  · rintro ⟨x, rfl⟩
    have hx := (comp_strandPerm_inv_eq_iff w (x ∘ Component.mk w)).2 ⟨x, rfl⟩
    have e := hσ (x ∘ Component.mk w)
    rw [hx] at e
    refine ⟨_, 0, _, (zero_add _).symm, (h₁' β _ _ _).2 ⟨rfl, rfl, List.ofFn (x ∘ Component.mk w),
      List.length_ofFn, rfl⟩, _, _, 0, (add_zero _).symm, (h₂' β _ _ _).2 ⟨_, pairList_ofFn _, rfl,
        (hval _ hx).symm⟩, (h₃' β _ _ _).2 ⟨rfl, rfl, List.ofFn (x ∘ Component.mk w),
          List.length_ofFn, ?_⟩⟩
    rw [e, pairList_ofFn]

/-! ### The signature -/

/-- The quadratic form of a matrix of pairings. -/
theorem sum_pairing_outerProduct {N n : ℕ} (t : Fin N → ℝ) (w : List (Fin (n - 1) × Bool))
    (F : Fin n → Fin N → ℝ) :
    ∑ i, ∑ j, t i * t j * pairing (fun x y => outerProduct N x y) w F i j =
      pairing (fun x y : ℝ => x * y) w (fun k => ∑ i, t i * F k i) := by
  induction w generalizing F with
  | nil => simp [pairing_nil]
  | cons a w ih =>
    have h : ∀ u v : Fin N → ℝ, ∑ i, ∑ j, t i * t j * outerProduct N u v i j =
        (∑ i, t i * u i) * ∑ i, t i * v i := fun u v => by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [outerProduct_apply]; ring
    have ih' := ih (F ∘ BraidGroup.adjSwap n a.1)
    rw [pairing_cons, pairing_cons]
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    refine congrArg₂ _ ?_ ih'
    cases a.2
    · simp only [Bool.false_eq_true, if_false, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib, h]
    · simp only [if_true, h]

/-- The quadratic form of a matrix of pairings is that of the linking matrix of the word. -/
theorem sum_pairing_eq {N n : ℕ} (t : Fin N → ℝ) (w : List (Fin (n - 1) × Bool))
    (x : Component w → Fin N → ℝ) :
    ∑ i, ∑ j, t i * t j *
        pairing (fun x y => outerProduct N x y) w (x ∘ Component.mk w) i j =
      ∑ i, ∑ j, t i * t j * Matrix.toLinearMap₂' ℝ ((linkingMatrix w).map (Int.cast : ℤ → ℝ))
        (fun c => x c i) (fun c => x c j) := by
  rw [sum_pairing_outerProduct]
  have h := pairing_mul_eq_dotProduct w fun c => ∑ i, t i * x c i
  have e : (fun c => ∑ i, t i * x c i) = ∑ i, t i • fun c => x c i := by
    ext c
    simp
  rw [← Matrix.toLinearMap₂'_apply' (T := ℝ)] at h
  refine h.trans ?_
  rw [e]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    ring)

/-- **The signature of a diagram whose charges are those of a closed braid** is that of the linking
matrix. -/
theorem signature_eq_of_charges {n : ℕ} (w : List (Fin (n - 1) × Bool)) (D : KirbyDiagram 0 0)
    (h : ∀ {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ), charges (outerProduct N) D [] [] G ↔
      ∃ x : Component w → Fin N → ℝ,
        G = pairing (fun x y => outerProduct N x y) w (x ∘ Component.mk w)) :
    D.signature = (((linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia : ℤ) -
      (((linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia : ℤ) := by
  obtain ⟨hp, hn⟩ := Matrix.posInertia_eq_sigPos_toQuadraticForm
    ((linkingMatrix w).map (Int.cast : ℤ → ℝ)) ((linkingMatrix_isSymm w).map _)
  obtain ⟨B, hB, hQ⟩ : ∃ B : LinearMap.BilinForm ℝ (Component w → ℝ),
      (∀ (N : ℕ) (t : Fin N → ℝ) (x : Component w → Fin N → ℝ), ∑ i, ∑ j, t i * t j *
        pairing (fun x y => outerProduct N x y) w (x ∘ Component.mk w) i j =
          ∑ i, ∑ j, t i * t j * B (fun c => x c i) (fun c => x c j)) ∧
      ((linkingMatrix w).map (Int.cast : ℤ → ℝ)).toQuadraticForm' = B.toQuadraticMap :=
    ⟨_, fun N t x => sum_pairing_eq t w x, rfl⟩
  have htop : ∀ Q : QuadraticForm ℝ (Component w → ℝ), sigPos (Q.restrict ⊤) = sigPos Q := fun Q =>
    QuadraticForm.sigPos_eq_of_comp_eq (p₁ := LinearMap.id) (p₂ := Submodule.subtype ⊤)
      Function.surjective_id (fun x => ⟨⟨x, trivial⟩, rfl⟩) rfl
  have hneg : ∀ {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (t : Fin N → ℝ),
      ∑ i, ∑ j, t i * t j * (-G) i j = -∑ i, ∑ j, t i * t j * G i j := fun G t => by
    simp [Finset.sum_neg_distrib]
  have e : -B.toQuadraticMap = (-B).toQuadraticMap := by
    ext x
    simp
  rw [hQ] at hp hn
  rw [← sigPos_neg, e] at hn
  have hp' : sigPos ((linkingForm D).restrict (cycleSpace D)) =
      ((linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia := by
    refine eq_of_forall_le_iff fun N => (le_sigPos_signature_iff D).trans ?_
    rw [hp, ← htop]
    refine Iff.trans ⟨?_, ?_⟩ (le_sigPos_iff _ _).symm
    · rintro ⟨G, hG, hP⟩
      obtain ⟨x, rfl⟩ := (h G).1 hG
      exact ⟨fun i c => x c i, fun _ => trivial, fun t ht => (hP t ht).trans_eq (hB N t x)⟩
    · rintro ⟨x, -, hP⟩
      exact ⟨_, (h _).2 ⟨fun c i => x i c, rfl⟩, fun t ht =>
        (hP t ht).trans_eq (hB N t fun c i => x i c).symm⟩
  have hn' : sigNeg ((linkingForm D).restrict (cycleSpace D)) =
      ((linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia := by
    refine eq_of_forall_le_iff fun N => (le_sigNeg_signature_iff D).trans ?_
    rw [hn, ← htop]
    refine Iff.trans ⟨?_, ?_⟩ (le_sigPos_iff _ _).symm
    · rintro ⟨G, hG, hP⟩
      obtain ⟨x, rfl⟩ := (h G).1 hG
      refine ⟨fun i c => x c i, fun _ => trivial, fun t ht => (hP t ht).trans_eq ?_⟩
      rw [hneg, hB]
      exact (hneg (Matrix.of fun i j => B (fun c => x c i) fun c => x c j) t).symm
    · rintro ⟨x, -, hP⟩
      refine ⟨_, (h _).2 ⟨fun c i => x i c, rfl⟩, fun t ht => (hP t ht).trans_eq ?_⟩
      rw [hneg, hB]
      exact hneg (Matrix.of fun i j => B (x i) (x j)) t
  rw [signature, hp', hn']

end Kirby.KirbyDiagram
