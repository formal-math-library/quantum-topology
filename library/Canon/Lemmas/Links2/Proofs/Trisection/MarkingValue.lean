/-
The value of a marking of three coloured systems of curves is the state sum of a trisection
datum.
-/
import Canon.Lemmas.HandleCalculus.CCC.Marking.Code

/-!
# The value of a marking and the state sum of a trisection datum

A marking `HandleCalculus.Marking` records the crossings of curves of three colours by their
positions on the curves; the numbers of curves of the three colours may differ. A trisection datum
`Trisection.Code g` records `g` curves of each colour by lists of numbered crossings. Both have a
value for three pairings and an element on each colour.

When the curves of each colour are numbered by numbers below `g`, a marking gives a trisection
datum, in which the remaining numbers belong to curves without crossings. Its state sum is the
value of the marking, times the counit of the element of its colour for every curve without
crossings that was added. With `g` curves of each colour nothing is added, and the value is the
state sum. Every trisection datum comes from a marking in this way.

## Main results

* `Published2.Links.Trisection.markingCode`: the trisection datum of a marking.
* `Published2.Links.Trisection.stateSum_markingCode`: its state sum, for every marking.
* `Published2.Links.Trisection.value_eq_stateSum_markingCode`: with `g` curves of each colour
  the value is the state sum.
* `Published2.Links.Trisection.value_codeMarking`: the state sum of a trisection datum is the
  value of the marking `Published2.Links.Trisection.codeMarking` with the same lists.
-/

open Coalgebra WithConv HandleCalculus

noncomputable section

namespace Published2

namespace Links

namespace Trisection

section Values

variable {k A B C : Type*} [Field k]

/-- Adding curves without crossings to a family of curves multiplies its value by the counit of
the element on the curves, once for each curve. -/
theorem curvesValue_of_embedding [AddCommGroup A] [Module k A] [Coalgebra k A] {g g' : ℕ}
    {X : Type*} (L : Fin g → List X) (L' : Fin g' → List X) (e : Fin g ↪ Fin g')
    (he : ∀ i, L' (e i) = L i) (he' : ∀ i, i ∉ Set.range e → L' i = []) (Λ : A)
    (h : X → WithConv (A →ₗ[k] k)) :
    curvesValue L' Λ h = counit (R := k) Λ ^ (g' - g) * curvesValue L Λ h := by
  classical
  unfold curvesValue
  rw [← Finset.prod_mul_prod_compl (Finset.univ.map e), Finset.prod_map, mul_comm]
  congr 1
  · rw [Finset.prod_congr rfl (g := fun _ => counit (R := k) Λ) fun i hi => ?_, Finset.prod_const,
      Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    rw [he' i (by simpa using hi), List.map_nil, List.prod_nil]
    simp [LinearMap.convOne_def]
  · exact Finset.prod_congr rfl fun i _ => by rw [he]

/-- Adding curves without crossings to the three systems of a code multiplies its value by the
counit of the element of its colour, once for each curve. -/
theorem value_of_embedding [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
    [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
    [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
    (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
    (ΛA : A) (ΛB : B) (ΛC : C) {gA gB gC gA' gB' gC' : ℕ} {XAB XBC XCA : Type*}
    [Fintype XAB] [DecidableEq XAB] [Fintype XBC] [DecidableEq XBC] [Fintype XCA] [DecidableEq XCA]
    (L : TripleCode gA gB gC XAB XBC XCA) (L' : TripleCode gA' gB' gC' XAB XBC XCA)
    (eA : Fin gA ↪ Fin gA') (eB : Fin gB ↪ Fin gB') (eC : Fin gC ↪ Fin gC')
    (hA : ∀ i, L'.curveA (eA i) = L.curveA i) (hB : ∀ i, L'.curveB (eB i) = L.curveB i)
    (hC : ∀ i, L'.curveC (eC i) = L.curveC i) (hA' : ∀ i, i ∉ Set.range eA → L'.curveA i = [])
    (hB' : ∀ i, i ∉ Set.range eB → L'.curveB i = [])
    (hC' : ∀ i, i ∉ Set.range eC → L'.curveC i = []) (hAB : L'.signAB = L.signAB)
    (hBC : L'.signBC = L.signBC) (hCA : L'.signCA = L.signCA) :
    L'.value P Q R ΛA ΛB ΛC = counit (R := k) ΛA ^ (gA' - gA) * counit (R := k) ΛB ^ (gB' - gB) *
      counit (R := k) ΛC ^ (gC' - gC) * L.value P Q R ΛA ΛB ΛC := by
  unfold TripleCode.value
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [curvesValue_of_embedding L.curveA L'.curveA eA hA hA',
    curvesValue_of_embedding L.curveB L'.curveB eB hB hB',
    curvesValue_of_embedding L.curveC L'.curveC eC hC hC', hAB, hBC, hCA]
  ring

end Values

section MarkingCode

variable {I : Type*} {col : I → Fin 3} {X : Type} [Finite X]

/-- When the curves of a colour get different numbers below `g`, and the other numbers belong to
curves without crossings, every crossing of that colour lies once on one of the `g` curves. -/
theorem once_extend_curveWord (M : Marking col X) {g : ℕ} {a b c : Fin 3} (hab : a ≠ b)
    (hac : c ≠ a) (hbc : c ≠ b) (e : {i // col i = c} ↪ Fin g) {Y Z : Type*}
    (u : {x // M.miss x = a} ≃ Y) (v : {x // M.miss x = b} ≃ Z) :
    (List.ofFn (Function.extend e (fun i => (M.curveWord a b i.1).map (Sum.map u v))
        fun _ => [])).flatten.Nodup ∧
      ∀ s, s ∈ (List.ofFn (Function.extend e (fun i => (M.curveWord a b i.1).map (Sum.map u v))
        fun _ => [])).flatten := by
  have hinj : Function.Injective (Sum.map u v) := (u.sumCongr v).injective
  have hword : ∀ i : {i // col i = c}, (M.curveWord a b i.1).map Marking.forget =
      M.curveList i.1 := fun i =>
    Marking.map_forget_curveWord hab (i.2.symm ▸ hac) (i.2.symm ▸ hbc)
  refine once_of_existsUnique (fun i => ?_) fun s => ?_
  · by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [e.injective.extend_apply]
      refine List.Nodup.map hinj (List.Nodup.of_map Marking.forget ?_)
      rw [hword]
      exact Marking.nodup_curveList
    · rw [Function.extend_apply' _ _ _ hi]
      exact List.nodup_nil
  · obtain ⟨s, rfl⟩ := (u.sumCongr v).surjective s
    have hc : c ≠ M.miss (Marking.forget s) := by
      rcases s with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact fun h => hac (h.trans hx)
      · exact fun h => hbc (h.trans hx)
    have hmem : ∀ j : {i // col i = c}, Equiv.sumCongr u v s ∈
        Function.extend e (fun i => (M.curveWord a b i.1).map (Sum.map u v)) (fun _ => []) (e j) ↔
          M.On (Marking.forget s) j.1 := fun j => by
      rw [e.injective.extend_apply, ← Marking.mem_curveWord hab (j.2.symm ▸ hac) (j.2.symm ▸ hbc)]
      exact List.mem_map_of_injective hinj
    refine ⟨e ⟨M.curve (Marking.forget s) c, M.col_curve _ c hc⟩, (hmem _).2 (M.on_curve hc),
      fun i hi => ?_⟩
    by_cases hj : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hj
      have h := ((hmem j).1 hi).2
      rw [j.2] at h
      exact congrArg e (Subtype.ext h.symm)
    · simp only [Function.extend_apply' _ _ _ hj, List.not_mem_nil] at hi

/-- The trisection datum of genus `g` of a marking whose curves of each colour are numbered by
different numbers below `g`. The remaining numbers belong to curves without crossings. -/
def markingCode (M : Marking col X) {g : ℕ} (e : ∀ c, {i // col i = c} ↪ Fin g) :
    Trisection.Code g where
  numAB := Nat.card {x // M.miss x = 2}
  numBC := Nat.card {x // M.miss x = 0}
  numCA := Nat.card {x // M.miss x = 1}
  curveA := Function.extend (e 0) (fun i => (M.curveWord 2 1 i.1).map
    (Sum.map (Finite.equivFin _) (Finite.equivFin _))) fun _ => []
  curveB := Function.extend (e 1) (fun i => (M.curveWord 2 0 i.1).map
    (Sum.map (Finite.equivFin _) (Finite.equivFin _))) fun _ => []
  curveC := Function.extend (e 2) (fun i => (M.curveWord 0 1 i.1).map
    (Sum.map (Finite.equivFin _) (Finite.equivFin _))) fun _ => []
  signAB x := M.sign ((Finite.equivFin _).symm x).1
  signBC x := M.sign ((Finite.equivFin _).symm x).1
  signCA x := M.sign ((Finite.equivFin _).symm x).1
  curveA_once := once_extend_curveWord M (by decide) (by decide) (by decide) (e 0) _ _
  curveB_once := once_extend_curveWord M (by decide) (by decide) (by decide) (e 1) _ _
  curveC_once := once_extend_curveWord M (by decide) (by decide) (by decide) (e 2) _ _

variable [Finite I] {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
  (ΛA : A) (ΛB : B) (ΛC : C)

/-- The state sum of the trisection datum of a marking is the value of the marking, times the
counit of the element of its colour for every curve without crossings that was added. -/
theorem stateSum_markingCode (M : Marking col X) {g : ℕ}
    (e : ∀ c, {i // col i = c} ↪ Fin g) :
    (markingCode M e).stateSum P Q R ΛA ΛB ΛC =
      counit (R := k) ΛA ^ (g - Nat.card {i // col i = 0}) *
        counit (R := k) ΛB ^ (g - Nat.card {i // col i = 1}) *
        counit (R := k) ΛC ^ (g - Nat.card {i // col i = 2}) * M.value P Q R ΛA ΛB ΛC := by
  classical
  have := fun c => Fintype.ofFinite {x // M.miss x = c}
  let n : ∀ c, Fin (Nat.card {i // col i = c}) ≃ {i // col i = c} := fun c =>
    (Finite.equivFin _).symm
  let u : ∀ c, {x // M.miss x = c} ≃ Fin (Nat.card {x // M.miss x = c}) := fun c =>
    Finite.equivFin _
  let L : TripleCode (Nat.card {i // col i = 0}) (Nat.card {i // col i = 1})
      (Nat.card {i // col i = 2}) (Fin (Nat.card {x // M.miss x = 2}))
      (Fin (Nat.card {x // M.miss x = 0})) (Fin (Nat.card {x // M.miss x = 1})) :=
    ⟨fun i => ((M.toCode n).curveA i).map (Sum.map (u 2) (u 1)),
      fun i => ((M.toCode n).curveB i).map (Sum.map (u 2) (u 0)),
      fun i => ((M.toCode n).curveC i).map (Sum.map (u 0) (u 1)),
      fun x => M.sign ((u 2).symm x).1, fun x => M.sign ((u 0).symm x).1,
      fun x => M.sign ((u 1).symm x).1⟩
  have hL : L.value P Q R ΛA ΛB ΛC = M.value P Q R ΛA ΛB ΛC := by
    rw [M.value_eq_toCode P Q R ΛA ΛB ΛC n]
    refine TripleCode.value_equiv P Q R ΛA ΛB ΛC (M.toCode n) L (Equiv.refl _) (Equiv.refl _)
      (Equiv.refl _) (u 2) (u 0) (u 1) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun x => ?_) (fun x => ?_) fun x => ?_
    all_goals exact congrArg (fun y => M.sign (Subtype.val y)) (Equiv.symm_apply_apply _ x)
  have key : ∀ {c : Fin 3} {S : Type} (w : {i // col i = c} → List S) (i : Fin g),
      i ∉ Set.range ((n c).toEmbedding.trans (e c)) →
        Function.extend (e c) w (fun _ => []) i = [] := fun {c S} w i hi =>
    Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hi ⟨(n c).symm j, by simpa using hj⟩
  rw [← hL, ← TripleCode.value_ofCode]
  refine value_of_embedding P Q R ΛA ΛB ΛC L (TripleCode.ofCode (markingCode M e))
    ((n 0).toEmbedding.trans (e 0)) ((n 1).toEmbedding.trans (e 1))
    ((n 2).toEmbedding.trans (e 2)) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i hi => ?_)
    (fun i hi => ?_) (fun i hi => ?_) rfl rfl rfl <;>
    dsimp only [TripleCode.ofCode, markingCode]
  · exact (e 0).injective.extend_apply _ _ _
  · exact (e 1).injective.extend_apply _ _ _
  · exact (e 2).injective.extend_apply _ _ _
  · exact key _ i hi
  · exact key _ i hi
  · exact key _ i hi

/-- When a marking has `g` curves of each colour, its value is the state sum of its trisection
datum. -/
theorem value_eq_stateSum_markingCode (M : Marking col X) {g : ℕ}
    (e : ∀ c, {i // col i = c} ≃ Fin g) :
    M.value P Q R ΛA ΛB ΛC =
      (markingCode M fun c => (e c).toEmbedding).stateSum P Q R ΛA ΛB ΛC := by
  have h : ∀ c, Nat.card {i // col i = c} = g := fun c => by rw [Nat.card_congr (e c), Nat.card_fin]
  rw [stateSum_markingCode, h, h, h, Nat.sub_self, pow_zero, pow_zero, pow_zero, one_mul,
    one_mul, one_mul]

end MarkingCode

section CodeMarking

variable {g : ℕ} (D : Trisection.Code g)

/-- The colour that does not pass through a crossing of a trisection datum. -/
def missedColour : Fin D.numAB ⊕ Fin D.numBC ⊕ Fin D.numCA → Fin 3 :=
  Sum.elim (fun _ => 2) (Sum.elim (fun _ => 0) fun _ => 1)

/-- The crossings on a curve of a trisection datum, the three sets of crossings being joined. -/
def crossingsOn (D : Trisection.Code g) (c : Fin 3) (i : Fin g) :
    List (Fin D.numAB ⊕ Fin D.numBC ⊕ Fin D.numCA) :=
  match c with
  | 0 => (D.curveA i).map (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  | 1 => (D.curveB i).map (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl))
  | 2 => (D.curveC i).map (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr))

variable {D}

/-- No crossing is twice on a curve. -/
theorem nodup_crossingsOn (c : Fin 3) (i : Fin g) : (crossingsOn D c i).Nodup := by
  match c with
  | 0 =>
    refine (nodup_of_nodup_flatten D.curveA_once.1 i).map ?_
    rintro (x | x) (y | y) h <;> simp_all
  | 1 =>
    refine (nodup_of_nodup_flatten D.curveB_once.1 i).map ?_
    rintro (x | x) (y | y) h <;> simp_all
  | 2 =>
    refine (nodup_of_nodup_flatten D.curveC_once.1 i).map ?_
    rintro (x | x) (y | y) h <;> simp_all

/-- A member of a family of lists in which every element is listed once is in exactly one of the
lists. -/
theorem existsUnique_mem_of_once {S : Type*} {L : Fin g → List S}
    (hL : (List.ofFn L).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L).flatten) (x : S) :
    ∃! i, x ∈ L i := by
  obtain ⟨l, hl, hx⟩ := List.mem_flatten.1 (hL.2 x)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
  exact ⟨i, hx, fun j hj => by_contra fun h => notMem_of_nodup_flatten hL.1 h hx hj⟩

/-- A crossing lies on exactly one curve of each of its two colours. -/
theorem existsUnique_mem_crossingsOn (x : Fin D.numAB ⊕ Fin D.numBC ⊕ Fin D.numCA) (c : Fin 3)
    (hc : c ≠ missedColour D x) : ∃! i, x ∈ crossingsOn D c i := by
  match c, x with
  | 0, .inl x => simpa [crossingsOn] using existsUnique_mem_of_once D.curveA_once (.inl x)
  | 0, .inr (.inl x) => exact absurd rfl hc
  | 0, .inr (.inr x) => simpa [crossingsOn] using existsUnique_mem_of_once D.curveA_once (.inr x)
  | 1, .inl x => simpa [crossingsOn] using existsUnique_mem_of_once D.curveB_once (.inl x)
  | 1, .inr (.inl x) => simpa [crossingsOn] using existsUnique_mem_of_once D.curveB_once (.inr x)
  | 1, .inr (.inr x) => exact absurd rfl hc
  | 2, .inl x => exact absurd rfl hc
  | 2, .inr (.inl x) => simpa [crossingsOn] using existsUnique_mem_of_once D.curveC_once (.inl x)
  | 2, .inr (.inr x) => simpa [crossingsOn] using existsUnique_mem_of_once D.curveC_once (.inr x)

/-- The colour of a curve through a crossing is not the colour that the crossing misses. -/
theorem ne_missedColour_of_mem_crossingsOn {x : Fin D.numAB ⊕ Fin D.numBC ⊕ Fin D.numCA}
    {c : Fin 3} {i : Fin g} (hx : x ∈ crossingsOn D c i) : c ≠ missedColour D x := by
  match c, x with
  | 0, .inl x => simp [missedColour]
  | 0, .inr (.inl x) => simp [crossingsOn] at hx
  | 0, .inr (.inr x) => simp [missedColour]
  | 1, .inl x => simp [missedColour]
  | 1, .inr (.inl x) => simp [missedColour]
  | 1, .inr (.inr x) => simp [crossingsOn] at hx
  | 2, .inl x => simp [crossingsOn] at hx
  | 2, .inr (.inl x) => simp [missedColour]
  | 2, .inr (.inr x) => simp [missedColour]

/-- The number of the curve of the colour `c` through a crossing that does not miss `c`. -/
def curveNumber (x : Fin D.numAB ⊕ Fin D.numBC ⊕ Fin D.numCA) (c : Fin 3) : Fin g :=
  haveI : Nonempty (Fin g) :=
    ⟨(existsUnique_mem_crossingsOn x (missedColour D x + 1) (by simp)).choose⟩
  Classical.epsilon fun i => x ∈ crossingsOn D c i

/-- A crossing lies on the curve of each colour that it does not miss. -/
theorem mem_crossingsOn_curveNumber {x : Fin D.numAB ⊕ Fin D.numBC ⊕ Fin D.numCA} {c : Fin 3}
    (hc : c ≠ missedColour D x) : x ∈ crossingsOn D c (curveNumber x c) :=
  Classical.epsilon_spec (existsUnique_mem_crossingsOn x c hc).exists

/-- The curve of a colour through a crossing is the only one of this colour. -/
theorem curveNumber_eq {x : Fin D.numAB ⊕ Fin D.numBC ⊕ Fin D.numCA} {c : Fin 3} {i : Fin g}
    (hx : x ∈ crossingsOn D c i) : curveNumber x c = i :=
  have hc := ne_missedColour_of_mem_crossingsOn hx
  (existsUnique_mem_crossingsOn x c hc).unique (mem_crossingsOn_curveNumber hc) hx

variable (D)

/-- The marking of a trisection datum: the position of a crossing on a curve is its place in the
list of the curve. -/
def codeMarking : Marking (Sigma.fst : (Σ _ : Fin 3, Fin g) → Fin 3)
    (Fin D.numAB ⊕ Fin D.numBC ⊕ Fin D.numCA) where
  miss := missedColour D
  curve x c := ⟨c, curveNumber x c⟩
  time x c := @List.idxOf _ instBEqOfDecidableEq x (crossingsOn D c (curveNumber x c))
  sign := Sum.elim D.signAB (Sum.elim D.signBC D.signCA)
  col_curve _ _ _ := rfl
  time_inj x y c hx _ h ht := by
    have h' : curveNumber x c = curveNumber y c := by simpa using h
    rw [← h', Nat.cast_inj] at ht
    exact (@List.idxOf_inj _ instBEqOfDecidableEq _ _ _ _ (mem_crossingsOn_curveNumber hx)).1 ht

/-- The lists of the marking of a trisection datum are those of the datum. -/
theorem curveList_codeMarking (c : Fin 3) (i : Fin g) :
    crossingsOn D c i = (codeMarking D).curveList ⟨c, i⟩ := by
  refine Marking.eq_curveList (List.pairwise_iff_getElem.2 fun a b ha hb hab => ?_) fun x =>
    ⟨fun hx => ⟨ne_missedColour_of_mem_crossingsOn hx, Sigma.ext rfl (heq_of_eq
      (curveNumber_eq hx))⟩, fun hx => ?_⟩
  · have key : ∀ a (ha : a < (crossingsOn D c i).length),
        (codeMarking D).pos (crossingsOn D c i)[a] ⟨c, i⟩ = a := fun a ha => by
      simp only [Marking.pos, codeMarking, curveNumber_eq (List.getElem_mem ha), Nat.cast_inj]
      exact @List.Nodup.idxOf_getElem _ instBEqOfDecidableEq _ _ (nodup_crossingsOn c i) a ha
    rw [key a ha, key b hb]
    exact_mod_cast hab
  · have h : curveNumber x c = i := by simpa [codeMarking] using hx.2
    exact h ▸ mem_crossingsOn_curveNumber hx.1

/-- The state sum of a trisection datum is the value of its marking. -/
theorem value_codeMarking {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A]
    [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
    [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
    (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
    (ΛA : A) (ΛB : B) (ΛC : C) :
    (codeMarking D).value P Q R ΛA ΛB ΛC = D.stateSum P Q R ΛA ΛB ΛC := by
  refine Marking.value_eq_contraction P Q R ΛA ΛB ΛC D
    (Equiv.ofBijective (fun x => ⟨.inl x, rfl⟩)
      ⟨fun _ _ h => Sum.inl_injective (congrArg Subtype.val h), ?_⟩)
    (Equiv.ofBijective (fun x => ⟨.inr (.inl x), rfl⟩)
      ⟨fun _ _ h => Sum.inl_injective (Sum.inr_injective (congrArg Subtype.val h)), ?_⟩)
    (Equiv.ofBijective (fun x => ⟨.inr (.inr x), rfl⟩)
      ⟨fun _ _ h => Sum.inr_injective (Sum.inr_injective (congrArg Subtype.val h)), ?_⟩)
    (fun i => curveList_codeMarking D 0 i) (fun i => curveList_codeMarking D 1 i)
    (fun i => curveList_codeMarking D 2 i) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  · rintro ⟨x | x | x, hx⟩
    · exact ⟨x, rfl⟩
    · simp [codeMarking, missedColour] at hx
    · simp [codeMarking, missedColour] at hx
  · rintro ⟨x | x | x, hx⟩
    · simp [codeMarking, missedColour] at hx
    · exact ⟨x, rfl⟩
    · simp [codeMarking, missedColour] at hx
  · rintro ⟨x | x | x, hx⟩
    · simp [codeMarking, missedColour] at hx
    · simp [codeMarking, missedColour] at hx
    · exact ⟨x, rfl⟩

end CodeMarking

end Trisection

end Links

end Published2

end
