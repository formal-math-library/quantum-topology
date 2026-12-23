/-
Evaluation of surface data between words in a knowledgeable Frobenius object.
-/
import Canon.Lemmas.Frobenius.OpenClosed.StateSumNatural
import Canon.Lemmas.Frobenius.OpenClosed.StateSumWord
import Canon.Lemmas.OpenClosedTFT.Data.DisjointUnion

/-!
# The evaluation of surface data between words

A datum on the letters of two words `l` and `m` evaluates to the morphism from the object of `l`
to that of `m` whose pairing with the outgoing letters is the value of the datum.  Contractions
along a word become composites, disjoint unions become tensor products and reindexed cylinders
rearrange the factors.

## Main definitions and results

* `OpenClosedTFT.StateSum.eval`, `OpenClosedTFT.StateSum.eval_spec`,
  `OpenClosedTFT.StateSum.eval_eq`.
* `OpenClosedTFT.StateSum.eval_iso`, `OpenClosedTFT.StateSum.eval_comp`,
  `OpenClosedTFT.StateSum.eval_cylinder`, `OpenClosedTFT.StateSum.eval_union`.
-/

open CategoryTheory MonoidalCategory MonObj SymmetricWord Function
open OpenClosedTFT.SurfaceDatum (middleSwap cylinderDatum)

universe w v u

noncomputable section

namespace OpenClosedTFT

/-- Equality of the circles of a word is decided classically. -/
instance Circles.classicalDecEq (l : List (Fin 2)) : DecidableEq (Circles l) := Classical.decEq _

/-- Equality of the intervals of a word is decided classically. -/
instance Intervals.classicalDecEq (l : List (Fin 2)) : DecidableEq (Intervals l) := Classical.decEq _

namespace StateSum

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  (K : KnowledgeableFrobenius V)

section Pairing

variable (l : List (Fin 2))

/-- Every pairing with a word comes from a morphism into it. -/
theorem exists_pairing_eq {Y : V} (φ : Y ⊗ wordObj K l ⟶ 𝟙_ V) :
    ∃ g : Y ⟶ wordObj K l, g ▷ wordObj K l ≫ wordPairing K l = φ := by
  refine ⟨(ρ_ Y).inv ≫ Y ◁ wordCopairing K l ⊗≫ φ ▷ wordObj K l ≫ (λ_ _).hom, ?_⟩
  calc _ = 𝟙 _ ⊗≫ Y ◁ (wordCopairing K l ▷ wordObj K l) ⊗≫
        (φ ▷ (wordObj K l ⊗ wordObj K l) ≫ 𝟙_ V ◁ wordPairing K l) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ (wordCopairing K l ▷ wordObj K l ⊗≫ wordObj K l ◁ wordPairing K l) ⊗≫ φ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [word_zigzag_left]; monoidal

/-- A morphism into a word is determined by its pairing. -/
theorem wordPairing_cancel {Y : V} {f g : Y ⟶ wordObj K l}
    (h : f ▷ wordObj K l ≫ wordPairing K l = g ▷ wordObj K l ≫ wordPairing K l) : f = g := by
  have key : ∀ f : Y ⟶ wordObj K l, f = (ρ_ Y).inv ≫ Y ◁ wordCopairing K l ⊗≫
      (f ▷ wordObj K l ≫ wordPairing K l) ▷ wordObj K l ≫ (λ_ _).hom := by
    intro f
    symm
    calc _ = 𝟙 _ ⊗≫ ((Y ◁ wordCopairing K l) ≫ f ▷ (wordObj K l ⊗ wordObj K l)) ⊗≫
          wordPairing K l ▷ wordObj K l ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ f ▷ 𝟙_ V ⊗≫
          (wordObj K l ◁ wordCopairing K l ⊗≫ wordPairing K l ▷ wordObj K l) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [word_zigzag_right]; monoidal
  rw [key f, h, ← key g]

end Pairing

/-- The adjoint of `ι` followed by the counit is the counit. -/
theorem ιStar_counit : K.ιStar ≫ ComonObj.counit = (ComonObj.counit : K.A ⟶ 𝟙_ V) := by
  calc _ = (ρ_ K.A).inv ≫ K.A ◁ η[K.C] ≫ K.ιStar ▷ K.C ≫ pairing K.C := by
        rw [whisker_exchange_assoc]; simp [pairing, MonObj.mul_one_assoc]
    _ = (ρ_ K.A).inv ≫ K.A ◁ (η[K.C] ≫ K.ι) ≫ pairing K.A := by
        rw [duality_braided K.ι K.ιStar, whiskerLeft_comp, Category.assoc]
    _ = _ := by
        rw [IsMonHom.one_hom, pairing, MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]

variable {ν : Type w} [DecidableEq ν] {X : ν → V}

omit [DecidableEq ν] in
/-- A window or cycle counted in `C` counts as in `A`. -/
theorem counitC_pull (f : Multi X K.A) : counitC K (pull K f) = counitA K f := by
  rw [counitC, pull, Multi.map_map, ιStar_counit]

section Cylinder

variable {γ γ' α α' : Type} [Fintype γ] [Fintype γ'] [Fintype α] [Fintype α'] (ec : γ ≃ γ')
  (ea : α ≃ α') (P : γ → Multi X K.C) (P' : γ' → Multi X K.C) (Q : α → Multi X K.A)
  (Q' : α' → Multi X K.A)

/-- The value of a reindexed cylinder pairs every piece with its other end. -/
theorem value_cylinderDatum :
    value K (cylinderDatum ec ea) (Sum.elim P P') (Sum.elim Q Q') =
      (∏ c, counitC K (P c * P' (ec c))) * ∏ a, counitA K (Q a * Q' (ea a)) := by
  classical
  let : Fintype (cylinderDatum ec ea).Comp := inferInstanceAs (Fintype (γ ⊕ α))
  rw [value_eq]
  refine (Fintype.prod_sum_type _).trans (congrArg₂ (· * ·) ?_ ?_) <;>
    refine Finset.prod_congr rfl fun x _ => ?_
  · have hc : Finset.univ.filter (fun c => (cylinderDatum ec ea).circ c = Sum.inl x) =
        {Sum.inl x, Sum.inr (ec x)} := by
      ext (c | c) <;> erw [Finset.mem_filter] <;> simp [cylinderDatum, Equiv.symm_apply_eq]
    have hi : Finset.univ.filter (fun a => (cylinderDatum ec ea).intv a = Sum.inl x) = ∅ := by
      ext (c | c) <;> erw [Finset.mem_filter] <;> simp [cylinderDatum]
    unfold componentValue
    rw [show (cylinderDatum ec ea).genus (Sum.inl x) = 0 from rfl,
      show (cylinderDatum ec ea).windows (Sum.inl x) = 0 from rfl]
    erw [hc, hi]
    rw [← prod_map_eq_cycleProd (cycleValue_rotate K _) (Ls := []) (s := ∅) (by simp) (by simp)
      (by simp) (by simp), Finset.prod_pair (by simp)]
    simp
  · have hc : Finset.univ.filter (fun c => (cylinderDatum ec ea).circ c = Sum.inr x) = ∅ := by
      ext (c | c) <;> erw [Finset.mem_filter] <;> simp [cylinderDatum]
    have hi : Finset.univ.filter (fun a => (cylinderDatum ec ea).intv a = Sum.inr x) =
        {Sum.inl x, Sum.inr (ea x)} := by
      ext (c | c) <;> erw [Finset.mem_filter] <;> simp [cylinderDatum, Equiv.symm_apply_eq]
    unfold componentValue
    rw [show (cylinderDatum ec ea).genus (Sum.inr x) = 0 from rfl,
      show (cylinderDatum ec ea).windows (Sum.inr x) = 0 from rfl]
    erw [hc, hi]
    rw [← prod_map_eq_cycleProd (cycleValue_rotate K _) (Ls := [[Sum.inl x, Sum.inr (ea x)]])
      (s := {Sum.inl x, Sum.inr (ea x)}) ?_ (by simp) (by simp) (by simp)]
    · simp [cycleValue, ιStar_counit]
    · simp [IsCycleList, cylinderDatum, List.rotate_cons_succ]

end Cylinder

section Eval

variable {l m : List (Fin 2)}

/-- The morphism which evaluates a datum exists. -/
theorem exists_eval
    (d : SurfaceDatum.{0, 0, 0} (Circles l ⊕ Circles m) (Intervals l ⊕ Intervals m)) :
    ∃ g : wordObj K l ⟶ wordObj K m, Multi.map (wordPairing K m) (Multi.tensor
        (Multi.map g (wordArgs K l (fun c => circleArg K (Sum.inl c))
          fun a => intervalArg K (Sum.inl a)))
        (wordArgs K m (fun c => circleArg K (γ := Circles l ⊕ Circles m) (Sum.inr c))
          fun a => intervalArg K (α := Intervals l ⊕ Intervals m) (Sum.inr a))) =
      value K d (fun c => circleArg K c) fun a => intervalArg K a := by
  classical
  have hA := isArgs_wordArgs K l (Sum.inl : _ → Circles l ⊕ Circles m)
    (Sum.inl : _ → Intervals l ⊕ Intervals m) Sum.inl_injective Sum.inl_injective
  have hB := isArgs_wordArgs K m (Sum.inr : _ → Circles l ⊕ Circles m)
    (Sum.inr : _ → Intervals l ⊕ Intervals m) Sum.inr_injective Sum.inr_injective
  have hT := hA.tensor (by
    rw [Finset.disjoint_left]
    rintro z hz hz'
    simp only [Finset.mem_union, Finset.mem_image] at hz hz'
    rcases hz with ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩ <;> simp at hz') hB
  obtain ⟨φ, hφ⟩ := hT.exists_eq_map (g := value K d (fun c => circleArg K c)
    fun a => intervalArg K a) (by
      convert hasArgs_value K d using 1
      ext z
      rcases z with (c | c) | (a | a) <;> simp)
  obtain ⟨g, hg⟩ := exists_pairing_eq K m φ
  exact ⟨g, by rw [hφ, Multi.map_tensor, Multi.map_map, hg]⟩

/-- The evaluation of a datum on the letters of two words. -/
def eval (d : SurfaceDatum.{0, 0, 0} (Circles l ⊕ Circles m) (Intervals l ⊕ Intervals m)) :
    wordObj K l ⟶ wordObj K m :=
  (exists_eval K d).choose

variable (d : SurfaceDatum.{0, 0, 0} (Circles l ⊕ Circles m) (Intervals l ⊕ Intervals m))

/-- Paired with the outgoing letters, the evaluation is the value. -/
theorem eval_spec {P : Circles l → Multi X K.C} {Q : Intervals l → Multi X K.A}
    {P' : Circles m → Multi X K.C} {Q' : Intervals m → Multi X K.A}
    (hP : ∀ c, Multi.tensor (P c) (P c) = 0) (hQ : ∀ a, Multi.tensor (Q a) (Q a) = 0)
    (hP' : ∀ c, Multi.tensor (P' c) (P' c) = 0) (hQ' : ∀ a, Multi.tensor (Q' a) (Q' a) = 0) :
    Multi.map (wordPairing K m)
        (Multi.tensor (Multi.map (eval K d) (wordArgs K l P Q)) (wordArgs K m P' Q')) =
      value K d (Sum.elim P P') (Sum.elim Q Q') := by
  let u : ∀ z : (Circles l ⊕ Circles m) ⊕ (Intervals l ⊕ Intervals m), Multi X (pieceObj K z) :=
    fun z => match z with
    | Sum.inl c => Sum.elim P P' c
    | Sum.inr a => Sum.elim Q Q' a
  have hu : ∀ z, Multi.tensor (u z) (u z) = 0 := by
    rintro ((c | c) | (a | a))
    exacts [hP c, hP' c, hQ a, hQ' a]
  have h := congrArg (Multi.subst u) (exists_eval K d).choose_spec
  rw [Multi.subst_map, Multi.subst_tensor hu, Multi.subst_map, subst_wordArgs K hu,
    subst_wordArgs K hu, subst_value K d _ _ hu] at h
  have hc : ∀ c, Multi.subst u (circleArg K c) = Sum.elim P P' c :=
    fun c => Multi.subst_atom hu (Sum.inl c)
  have ha : ∀ a, Multi.subst u (intervalArg K a) = Sum.elim Q Q' a :=
    fun a => Multi.subst_atom hu (Sum.inr a)
  simp only [hc, ha, Sum.elim_inl, Sum.elim_inr] at h
  exact h

/-- The evaluation is the only morphism with this pairing, tested on the letters themselves. -/
theorem eval_eq {g : wordObj K l ⟶ wordObj K m}
    (h : Multi.map (wordPairing K m) (Multi.tensor
        (Multi.map g (wordArgs K l (fun c => circleArg K (Sum.inl c))
          fun a => intervalArg K (Sum.inl a)))
        (wordArgs K m (fun c => circleArg K (γ := Circles l ⊕ Circles m) (Sum.inr c))
          fun a => intervalArg K (α := Intervals l ⊕ Intervals m) (Sum.inr a))) =
      value K d (fun c => circleArg K c) fun a => intervalArg K a) :
    eval K d = g := by
  have he := (exists_eval K d).choose_spec.trans h.symm
  rw [Multi.map_tensor, Multi.map_tensor, Multi.map_map, Multi.map_map] at he
  refine wordPairing_cancel K m (((isArgs_wordArgs K l _ _ Sum.inl_injective
    Sum.inl_injective).tensor ?_ (isArgs_wordArgs K m _ _ Sum.inr_injective
      Sum.inr_injective)).map_injective he)
  rw [Finset.disjoint_left]
  rintro z hz hz'
  simp only [Finset.mem_union, Finset.mem_image] at hz hz'
  rcases hz with ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩ <;> simp at hz'

/-- Isomorphic data evaluate equally. -/
theorem eval_iso {e : SurfaceDatum.{0, 0, 0} (Circles l ⊕ Circles m) (Intervals l ⊕ Intervals m)}
    (i : d.Iso e) : eval K d = eval K e :=
  eval_eq K d (((exists_eval K e).choose_spec).trans (value_iso K e _ _ i.symm))

/-- A reindexed cylinder evaluates to a morphism which carries the letters along. -/
theorem eval_cylinder (ec : Circles l ≃ Circles m) (ea : Intervals l ≃ Intervals m)
    {g : wordObj K l ⟶ wordObj K m}
    (hg : Multi.map g (wordArgs K l
        (fun c => circleArg K (γ := Circles l ⊕ Circles m) (α := Intervals l ⊕ Intervals m)
          (Sum.inl c))
        fun a => intervalArg K (Sum.inl a)) =
      wordArgs K m (fun c => circleArg K (Sum.inl (ec.symm c)))
        fun a => intervalArg K (Sum.inl (ea.symm a))) :
    eval K (cylinderDatum ec ea) = g := by
  refine eval_eq K _ ?_
  rw [hg, map_wordPairing]
  have h := value_cylinderDatum K ec ea
    (fun c => circleArg K (γ := Circles l ⊕ Circles m) (α := Intervals l ⊕ Intervals m) (Sum.inl c))
    (fun c => circleArg K (Sum.inr c)) (fun a => intervalArg K (Sum.inl a))
    fun a => intervalArg K (Sum.inr a)
  refine Eq.trans ?_ (h.symm.trans ?_)
  · congr 1
    · exact Fintype.prod_equiv ec.symm _ _ fun c => by simp
    · exact Fintype.prod_equiv ea.symm _ _ fun a => by simp
  · congr 1 <;> funext z <;> rcases z with z | z <;> rfl

end Eval

section Comp

variable {l m n : List (Fin 2)}

/-- The pairs of the middle word are the pairs exchanged by the middle swap. -/
theorem isPairList_middle :
    IsPairList (middleSwap (Circles l) (Circles m) (Circles n))
      (middleSwap (Intervals l) (Intervals m) (Intervals n))
      (wordPairs m (fun c => Sum.inl (Sum.inr c)) (fun c => Sum.inr (Sum.inl c))
        (fun a => Sum.inl (Sum.inr a)) fun a => Sum.inr (Sum.inl a)) where
  nodup := by
    rw [List.nodup_flatMap, wordPairs]
    refine ⟨fun p hp => ?_, List.pairwise_map.2 ((nodup_wordPieces m).imp fun {x y} hxy => ?_)⟩
    · obtain ⟨q | q, -, rfl⟩ := List.mem_map.1 hp <;> simp [pairPieces]
    · rcases x with x | x <;> rcases y with y | y <;>
        simp_all [Function.onFun, pairPieces, List.disjoint_left]
  circle_eq c c' h := by
    obtain ⟨q | q, -, e⟩ := List.mem_map.1 h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj e)
      exact ⟨rfl, rfl⟩
    · cases e
  interval_eq a b h := by
    obtain ⟨q | q, -, e⟩ := List.mem_map.1 h
    · cases e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj e)
      exact ⟨rfl, rfl⟩
  circle_mem c hc := by
    rcases c with (c | c) | (c | c)
    · exact absurd rfl hc
    · exact List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨_, mem_wordPieces m (Sum.inl c), rfl⟩,
        by simp [pairPieces]⟩
    · exact List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨_, mem_wordPieces m (Sum.inl c), rfl⟩,
        by simp [pairPieces]⟩
    · exact absurd rfl hc
  interval_mem c hc := by
    rcases c with (c | c) | (c | c)
    · exact absurd rfl hc
    · exact List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨_, mem_wordPieces m (Sum.inr c), rfl⟩,
        by simp [pairPieces]⟩
    · exact List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨_, mem_wordPieces m (Sum.inr c), rfl⟩,
        by simp [pairPieces]⟩
    · exact absurd rfl hc

/-- **Contraction along a word is composition.** -/
theorem eval_comp {d : SurfaceDatum.{0, 0, 0} (Circles l ⊕ Circles m) (Intervals l ⊕ Intervals m)}
    {e : SurfaceDatum.{0, 0, 0} (Circles m ⊕ Circles n) (Intervals m ⊕ Intervals n)}
    {k : SurfaceDatum.{0, 0, 0} (Circles l ⊕ Circles n) (Intervals l ⊕ Intervals n)}
    (h : (d.disjointUnion e).IsContraction k (middleSwap _ _ _) (middleSwap _ _ _)
      (Sum.map Sum.inl Sum.inr) (Sum.map Sum.inl Sum.inr)) :
    eval K k = eval K d ≫ eval K e := by
  classical
  let γ₀ := (Circles l ⊕ Circles m) ⊕ (Circles m ⊕ Circles n)
  let α₀ := (Intervals l ⊕ Intervals m) ⊕ (Intervals m ⊕ Intervals n)
  let A := wordArgs K l (fun c => circleArg K (γ := γ₀) (Sum.inl (Sum.inl c)))
    fun a => intervalArg K (α := α₀) (Sum.inl (Sum.inl a))
  let B := wordArgs K m (fun c => circleArg K (γ := γ₀) (Sum.inl (Sum.inr c)))
    fun a => intervalArg K (α := α₀) (Sum.inl (Sum.inr a))
  let B' := wordArgs K m (fun c => circleArg K (γ := γ₀) (Sum.inr (Sum.inl c)))
    fun a => intervalArg K (α := α₀) (Sum.inr (Sum.inl a))
  let D := wordArgs K n (fun c => circleArg K (γ := γ₀) (Sum.inr (Sum.inr c)))
    fun a => intervalArg K (α := α₀) (Sum.inr (Sum.inr a))
  have sq : ∀ z, Multi.tensor (Multi.atom z : Multi (pieceObj K (γ := γ₀) (α := α₀)) _)
      (Multi.atom z) = 0 := Multi.atom_tensor_atom
  let L := wordPairs m (fun c => (Sum.inl (Sum.inr c) : γ₀)) (fun c => Sum.inr (Sum.inl c))
    (fun a => (Sum.inl (Sum.inr a) : α₀)) fun a => Sum.inr (Sum.inl a)
  have hglue := glueList_value K isPairList_middle h (nc := id) (na := id) injective_id injective_id
  simp only [Sum.map_id_id, Prod.map_id, List.map_id, id_eq] at hglue
  have hval : value K (d.disjointUnion e) (fun c => circleArg K c) (fun a => intervalArg K a) =
      Multi.map (wordPairing K m) (Multi.tensor (Multi.map (eval K d) A) B) *
        Multi.map (wordPairing K n) (Multi.tensor (Multi.map (eval K e) B') D) := by
    rw [eval_spec K d (fun c => sq _) (fun a => sq _) (fun c => sq _) (fun a => sq _),
      eval_spec K e (fun c => sq _) (fun a => sq _) (fun c => sq _) (fun a => sq _),
      ← value_disjointUnion]
    congr 1 <;> funext z <;> rcases z with (z | z) | (z | z) <;> rfl
  have hk : value K k (fun c => circleArg K (Sum.map Sum.inl Sum.inr c : γ₀))
      (fun a => intervalArg K (Sum.map Sum.inl Sum.inr a : α₀)) =
      Multi.map (wordPairing K n) (Multi.tensor (Multi.map (eval K k) A) D) := by
    rw [eval_spec K k (fun c => sq _) (fun a => sq _) (fun c => sq _) (fun a => sq _)]
    congr 1 <;> funext z <;> rcases z with z | z <;> rfl
  have hmem : ∀ z ∈ L.flatMap pairPieces,
      (∃ c, z = Sum.inl (Sum.inl (Sum.inr c)) ∨ z = Sum.inl (Sum.inr (Sum.inl c))) ∨
        ∃ a, z = Sum.inr (Sum.inl (Sum.inr a)) ∨ z = Sum.inr (Sum.inr (Sum.inl a)) := by
    intro z hz
    obtain ⟨p, hp, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨q | q, -, rfl⟩ := List.mem_map.1 hp
    · exact Or.inl ⟨q, by simpa [pairPieces] using hz⟩
    · exact Or.inr ⟨q, by simpa [pairPieces] using hz⟩
  have hA : ∀ z ∈ L.flatMap pairPieces, A.Avoids z := fun z hz => by
    refine avoids_wordArgs K z l _ _ (fun c e => ?_) (fun a e => ?_) <;>
      rcases hmem z hz with ⟨x, rfl | rfl⟩ | ⟨x, rfl | rfl⟩ <;> simp at e
  have hD : ∀ z ∈ L.flatMap pairPieces, D.Avoids z := fun z hz => by
    refine avoids_wordArgs K z n _ _ (fun c e => ?_) (fun a e => ?_) <;>
      rcases hmem z hz with ⟨x, rfl | rfl⟩ | ⟨x, rfl | rfl⟩ <;> simp at e
  have hB : glueList K L (Multi.tensor B B') = Multi.point (wordCopairing K m) := by
    refine glueList_wordPairs K m _ _ _ _ ?_ ?_ <;>
      rintro (x | x) (y | y) e <;> simp at e <;> rw [e]
  have hAD : Multi.IsArgs _ (Multi.tensor A D) :=
    (isArgs_wordArgs K l _ _ (Sum.inl_injective.comp Sum.inl_injective)
      (Sum.inl_injective.comp Sum.inl_injective)).tensor (by
        rw [Finset.disjoint_left]
        rintro z hz hz'
        simp only [Finset.mem_union, Finset.mem_image] at hz hz'
        rcases hz with ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩ <;> simp at hz')
      (isArgs_wordArgs K n _ _ (Sum.inr_injective.comp Sum.inr_injective)
        (Sum.inr_injective.comp Sum.inr_injective))
  refine wordPairing_cancel K n (hAD.map_injective ?_)
  rw [← Multi.map_map, ← Multi.map_tensor, ← hk, ← hglue, hval, Multi.map_tensor,
    Multi.map_tensor, Multi.map_map, Multi.map_map, Multi.mul_def, Multi.map_tensor_map,
    Multi.map_map]
  have hT : Multi.tensor (Multi.tensor A B) (Multi.tensor B' D) =
      Multi.map (wordObj K l ◁ (α_ (wordObj K m) (wordObj K m) (wordObj K n)).hom ≫
        (α_ (wordObj K l) (wordObj K m) (wordObj K m ⊗ wordObj K n)).inv)
        (Multi.tensor A (Multi.tensor (Multi.tensor B B') D)) := by
    rw [← Multi.map_map, ← Multi.tensor_map, Multi.tensor_assoc B, ← Multi.tensor_assoc A B,
      Multi.map_map]
    simp
  rw [hT, Multi.map_map, glueList_map, glueList_tensor_right K L _ hA,
    glueList_tensor_left K L _ hD, hB, Multi.point_tensor, Multi.tensor_map, Multi.map_map]
  congr 1
  have hμ : μ[𝟙_ V] = (λ_ (𝟙_ V)).hom := rfl
  calc _ = 𝟙 _ ⊗≫ (wordObj K l ◁ wordCopairing K m ≫
          eval K d ▷ (wordObj K m ⊗ wordObj K m)) ▷ wordObj K n ⊗≫
        wordPairing K m ▷ (wordObj K m ⊗ wordObj K n) ⊗≫
          eval K e ▷ wordObj K n ⊗≫ wordPairing K n := by
        rw [hμ, tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ eval K d ▷ wordObj K n ⊗≫
        (wordObj K m ◁ wordCopairing K m ⊗≫ wordPairing K m ▷ wordObj K m) ▷ wordObj K n ⊗≫
          eval K e ▷ wordObj K n ⊗≫ wordPairing K n := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [word_zigzag_right]; monoidal

end Comp

section Union

/-- The middle exchange of two products of two. -/
theorem tensor_tensor_comm {M N R S : V} (f : Multi X M) (g : Multi X N) (r : Multi X R)
    (s : Multi X S) :
    Multi.tensor (Multi.tensor f r) (Multi.tensor g s) =
      Multi.map ((α_ M N (R ⊗ S)).hom ≫ M ◁ (leftComm N R S).hom ≫ (α_ M R (N ⊗ S)).inv)
        (Multi.tensor (Multi.tensor f g) (Multi.tensor r s)) := by
  rw [← Multi.map_map, ← Multi.map_map, Multi.tensor_assoc, ← Multi.tensor_map,
    Multi.map_leftComm_tensor, ← Multi.tensor_assoc f r, Multi.map_map]
  simp

/-- The product of a concatenation, from the two products. -/
theorem wordArgs_append {m m' : List (Fin 2)} (P : Circles (m ++ m') → Multi X K.C)
    (Q : Intervals (m ++ m') → Multi X K.A) :
    wordArgs K (m ++ m') P Q = Multi.map (append (letterObj K) m m').inv (Multi.tensor
      (wordArgs K m (fun c => P ((Circles.append m m').symm (Sum.inl c)))
        fun i => Q ((Intervals.append m m').symm (Sum.inl i)))
      (wordArgs K m' (fun c => P ((Circles.append m m').symm (Sum.inr c)))
        fun i => Q ((Intervals.append m m').symm (Sum.inr i)))) := by
  rw [← map_append_wordArgs, Multi.map_map, Iso.hom_inv_id, Multi.map_id]

/-- The pairing of concatenations is the product of the pairings. -/
theorem map_wordPairing_append (m m' : List (Fin 2)) (f g : Multi X (wordObj K m))
    (f' g' : Multi X (wordObj K m')) :
    Multi.map (wordPairing K (m ++ m')) (Multi.tensor
        (Multi.map (append (letterObj K) m m').inv (Multi.tensor f f'))
        (Multi.map (append (letterObj K) m m').inv (Multi.tensor g g'))) =
      Multi.map (wordPairing K m) (Multi.tensor f g) *
        Multi.map (wordPairing K m') (Multi.tensor f' g') := by
  classical
  rw [Multi.mul_def, Multi.map_tensor_map, Multi.map_tensor_map, Multi.map_map, Multi.map_map,
    tensor_tensor_comm f f' g g', Multi.map_map]
  congr 1
  let γ₀ := (Circles m ⊕ Circles m') ⊕ (Circles m ⊕ Circles m')
  let α₀ := (Intervals m ⊕ Intervals m') ⊕ (Intervals m ⊕ Intervals m')
  let A := fun (c : Circles m ⊕ Circles m' → γ₀) (a : Intervals m ⊕ Intervals m' → α₀) =>
    Multi.tensor (wordArgs K m (fun x => circleArg K (c (Sum.inl x)))
        fun x => intervalArg K (a (Sum.inl x)))
      (wordArgs K m' (fun x => circleArg K (c (Sum.inr x)))
        fun x => intervalArg K (a (Sum.inr x)))
  let F := A Sum.inl Sum.inl
  let G := A Sum.inr Sum.inr
  have hsub : ∀ (c : Circles m ⊕ Circles m' → γ₀) (a : Intervals m ⊕ Intervals m' → α₀),
      Injective c → Injective a → Multi.IsArgs
        (Finset.univ.image (fun x => Sum.inl (c x)) ∪ Finset.univ.image (fun x => Sum.inr (a x)))
        (A c a) := by
    intro c a hc ha
    have h := (isArgs_wordArgs K m (fun x => c (Sum.inl x)) (fun x => a (Sum.inl x))
      (hc.comp Sum.inl_injective) (ha.comp Sum.inl_injective)).tensor ?_
      (isArgs_wordArgs K m' (fun x => c (Sum.inr x)) (fun x => a (Sum.inr x))
        (hc.comp Sum.inr_injective) (ha.comp Sum.inr_injective))
    · convert h using 1
      ext z
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Sum.exists]
      tauto
    · rw [Finset.disjoint_left]
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rintro z (⟨x, rfl⟩ | ⟨x, rfl⟩) (⟨y, e⟩ | ⟨y, e⟩)
      · exact Sum.inr_ne_inl (hc (Sum.inl.inj e))
      · exact Sum.inr_ne_inl e
      · exact Sum.inl_ne_inr e
      · exact Sum.inr_ne_inl (ha (Sum.inr.inj e))
  have hFG : Multi.IsArgs _ (Multi.tensor F G) :=
    (hsub _ _ Sum.inl_injective Sum.inl_injective).tensor (by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rintro z (⟨x, rfl⟩ | ⟨x, rfl⟩) (⟨y, e⟩ | ⟨y, e⟩) <;> simp at e)
      (hsub _ _ Sum.inr_injective Sum.inr_injective)
  refine hFG.map_injective ?_
  rw [← Multi.map_map, ← Multi.map_tensor_map]
  conv_rhs => rw [← Multi.map_map, ← tensor_tensor_comm, ← Multi.map_map, ← Multi.map_tensor_map]
  rw [← Multi.mul_def]
  have key : ∀ (c : Circles m ⊕ Circles m' → γ₀) (a : Intervals m ⊕ Intervals m' → α₀),
      Multi.map (append (letterObj K) m m').inv (A c a) =
        wordArgs K (m ++ m') (fun x => circleArg K (c (Circles.append m m' x)))
          fun x => intervalArg K (a (Intervals.append m m' x)) := by
    intro c a
    rw [wordArgs_append]
    simp only [A, Equiv.apply_symm_apply]
  rw [key, key, map_wordPairing, map_wordPairing, map_wordPairing, _root_.mul_mul_mul_comm]
  congr 1
  · exact (Fintype.prod_equiv (Circles.append m m') _
      (fun c => counitC K (circleArg K (Sum.inl c : γ₀) * circleArg K (Sum.inr c : γ₀)))
      fun _ => rfl).trans (Fintype.prod_sum_type _)
  · exact (Fintype.prod_equiv (Intervals.append m m') _
      (fun c => counitA K (intervalArg K (Sum.inl c : α₀) * intervalArg K (Sum.inr c : α₀)))
      fun _ => rfl).trans (Fintype.prod_sum_type _)

/-- **A disjoint union evaluates to the tensor product.** -/
theorem eval_union {l l' m m' : List (Fin 2)}
    (d : SurfaceDatum.{0, 0, 0} (Circles l ⊕ Circles m) (Intervals l ⊕ Intervals m))
    (e : SurfaceDatum.{0, 0, 0} (Circles l' ⊕ Circles m') (Intervals l' ⊕ Intervals m')) :
    eval K ((d.disjointUnion e).relabel
        ((Equiv.sumSumSumComm _ _ _ _).trans
          ((Circles.append l l').symm.sumCongr (Circles.append m m').symm))
        ((Equiv.sumSumSumComm _ _ _ _).trans
          ((Intervals.append l l').symm.sumCongr (Intervals.append m m').symm))) =
      (append (letterObj K) l l').hom ≫ (eval K d ⊗ₘ eval K e) ≫
        (append (letterObj K) m m').inv := by
  classical
  refine eval_eq K _ ?_
  rw [← Multi.map_map, map_append_wordArgs, ← Multi.map_map, ← Multi.map_tensor_map]
  conv_lhs => arg 2; arg 2; rw [wordArgs_append]
  rw [map_wordPairing_append, eval_spec K d ?_ ?_ ?_ ?_, eval_spec K e ?_ ?_ ?_ ?_,
    ← value_disjointUnion, value_relabel]
  rotate_left
  all_goals try exact fun _ => Multi.atom_tensor_atom _
  congr 1 <;> funext z <;> rcases z with (z | z) | (z | z) <;> rfl

end Union

end StateSum

end OpenClosedTFT
