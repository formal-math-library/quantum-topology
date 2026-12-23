import Canon.FoamCategories.Kirby.Satellite
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.Variables
import Canon.Lemmas.FoamCategories.Kirby.DottedTLMoves
import Canon.Lemmas.FoamCategories.Kirby.SatelliteUniqueness.GeneratorSpan

/-!
# Generators in one place of a tuple of shifted tensor powers

A tuple of shifted tensor powers is given by its shifts and its numbers of strands; a generator in
one place, with identities in the others, is what inserting that generator gives, up to the
equalities of objects.

## Main results

* `FoamCat.natural_of_lines`: natural in each place is natural.
* `FoamCat.natural_of_genAt`: natural on the generators in each place is natural.
* `FoamCat.ShiftedDottedTL.genAt`: the generator in one place.
* `FoamCat.ShiftedDottedTL.line_map_gen`: it is the inserted generator.
* `FoamCat.ShiftedDottedTL.genAt_comm`: generators in different places commute.
-/

noncomputable section

open CategoryTheory PresentedBicategory

namespace FoamCat

section Insert

variable {C : Type*} [Category C] {r : ℕ} (i : Fin r)

/-- The inserted place holds the inserted object. -/
theorem colourInsert_obj_self (P : ({j : Fin r // j ≠ i} → C) × C) :
    (colourInsert i).obj P i = P.2 :=
  congrArg (fun F : ({j : Fin r // j ≠ i} → C) × C ⥤ C => F.obj P) (dif_pos rfl)

/-- The other places hold the other objects. -/
theorem colourInsert_obj_other (P : ({j : Fin r // j ≠ i} → C) × C) {j : Fin r} (h : j ≠ i) :
    (colourInsert i).obj P j = P.1 ⟨j, h⟩ :=
  congrArg (fun F : ({j : Fin r // j ≠ i} → C) × C ⥤ C => F.obj P) (dif_neg h)

/-- The inserted place holds the inserted morphism. -/
theorem colourInsert_map_self {P Q : ({j : Fin r // j ≠ i} → C) × C} (φ : P ⟶ Q) :
    (colourInsert i).map φ i = eqToHom (colourInsert_obj_self i P) ≫ φ.2 ≫
      eqToHom (colourInsert_obj_self i Q).symm :=
  Functor.congr_hom (dif_pos rfl :
    (if h : i = i then CategoryTheory.Prod.snd ({l : Fin r // l ≠ i} → C) C
      else CategoryTheory.Prod.fst ({l : Fin r // l ≠ i} → C) C ⋙
        Pi.eval (fun _ => C) ⟨i, h⟩) = _) φ

/-- The other places hold the other morphisms. -/
theorem colourInsert_map_other {P Q : ({j : Fin r // j ≠ i} → C) × C} (φ : P ⟶ Q) {j : Fin r}
    (h : j ≠ i) :
    (colourInsert i).map φ j = eqToHom (colourInsert_obj_other i P h) ≫ φ.1 ⟨j, h⟩ ≫
      eqToHom (colourInsert_obj_other i Q h).symm :=
  Functor.congr_hom (dif_neg h :
    (if h : j = i then CategoryTheory.Prod.snd ({l : Fin r // l ≠ i} → C) C
      else CategoryTheory.Prod.fst ({l : Fin r // l ≠ i} → C) C ⋙
        Pi.eval (fun _ => C) ⟨j, h⟩) = _) φ

/-- A component of an equality of tuples. -/
theorem eqToHom_pi_apply {A B : Fin r → C} (h : A = B) (j : Fin r) :
    (eqToHom h : A ⟶ B) j = eqToHom (congrFun h j) := by
  subst h; rfl

/-- A tuple is put together from one entry and the others by an equality. -/
theorem colourInsertRestrictIso_eq_eqToHom (X : Fin r → C) :
    ∃ h, (colourInsertRestrictIso i X).hom = eqToHom h := by
  refine ⟨funext fun j => ?_, funext fun j => ?_⟩
  · rcases eq_or_ne j i with rfl | h
    · exact colourInsert_obj_self j (fun l => X l.1, X j)
    · exact colourInsert_obj_other i (fun l => X l.1, X i) h
  · erw [eqToHom_pi_apply]
    change Iso.hom (dite (j = i) _ _) = _
    rcases eq_or_ne j i with rfl | h
    · erw [dif_pos rfl]
      exact eqToHom_app _ _
    · erw [dif_neg h]
      exact eqToHom_app _ _

/-- A family of maps that is natural in each place, the others being fixed, is natural. -/
theorem natural_of_lines {E : Type*} [Category E] {Φ Φ' : (Fin r → C) ⥤ E}
    (α : ∀ X, Φ.obj X ⟶ Φ'.obj X)
    (h : ∀ (i : Fin r) (rest : {j : Fin r // j ≠ i} → C) {x y : C} (g : x ⟶ y),
      Φ.map ((Prod.sectR rest C ⋙ colourInsert i).map g) ≫ α _ =
        α _ ≫ Φ'.map ((Prod.sectR rest C ⋙ colourInsert i).map g))
    {A B : Fin r → C} (f : A ⟶ B) : Φ.map f ≫ α B = α A ≫ Φ'.map f := by
  let P {A B : Fin r → C} (f : A ⟶ B) : Prop := Φ.map f ≫ α B = α A ≫ Φ'.map f
  have hcomp : ∀ {A B D : Fin r → C} {f : A ⟶ B} {g : B ⟶ D}, P f → P g → P (f ≫ g) := by
    intro A B D f g hf hg
    change Φ.map (f ≫ g) ≫ α D = α A ≫ Φ'.map (f ≫ g)
    rw [Φ.map_comp, Φ'.map_comp, Category.assoc, hg, ← Category.assoc, hf, Category.assoc]
  have heq : ∀ {A B : Fin r → C} (e : A = B), P (eqToHom e) := fun e => by
    subst e; simp [P]
  have key : ∀ (S : Finset (Fin r)) {A B : Fin r → C} (f : A ⟶ B),
      (∀ j ∉ S, ∃ e, f j = eqToHom e) → P f := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro A B f hf
      choose e he using fun j => hf j (Finset.notMem_empty j)
      have : f = eqToHom (funext e) := funext fun j => (he j).trans (eqToHom_pi_apply _ j).symm
      rw [this]
      exact heq _
    | insert i S _ ih =>
      intro A B f hf
      let restA : {j : Fin r // j ≠ i} → C := fun j => A j
      let restB : {j : Fin r // j ≠ i} → C := fun j => B j
      let line : (colourInsert i).obj (restA, A i) ⟶ (colourInsert i).obj (restA, B i) :=
        (Prod.sectR restA C ⋙ colourInsert i).map (f i)
      let move : ((restA, B i) : _ × C) ⟶ (restB, B i) := Prod.mkHom (fun j => f j.1) (𝟙 (B i))
      have hmove : P ((colourInsert i).map move) := ih _ fun j hj => by
        rcases eq_or_ne j i with rfl | hne
        · refine ⟨(colourInsert_obj_self j (restA, B j)).trans
            (colourInsert_obj_self j (restB, B j)).symm, ?_⟩
          rw [colourInsert_map_self]
          simp [move]
        · obtain ⟨e, he⟩ := hf j (by simp [hne, hj])
          refine ⟨(colourInsert_obj_other i (restA, B i) hne).trans
            (e.trans (colourInsert_obj_other i (restB, B i) hne).symm), ?_⟩
          rw [colourInsert_map_other i _ hne]
          simp [move, he]
      obtain ⟨e₁, h₁⟩ := colourInsertRestrictIso_eq_eqToHom i A
      obtain ⟨e₂, h₂⟩ := colourInsertRestrictIso_eq_eqToHom i B
      have hf' : f = eqToHom e₁.symm ≫ line ≫ (colourInsert i).map move ≫ eqToHom e₂ := by
        rw [← h₂, ← inv_eqToHom e₁]
        simp only [← h₁]
        rw [IsIso.eq_inv_comp, ← colourInsertRestrictIso_naturality i f, ← Category.assoc]
        refine congrArg (· ≫ _) ?_
        refine Eq.trans ?_ ((colourInsert i).map_comp _ move)
        refine congrArg (colourInsert i).map (Prod.ext (funext fun j => ?_) ?_)
        · exact (Category.id_comp _).symm
        · exact (Category.comp_id _).symm
      rw [hf']
      exact hcomp (heq _) (hcomp (h i _ _) (hcomp hmove (heq _)))
  exact key Finset.univ f fun j hj => absurd (Finset.mem_univ j) hj

end Insert

namespace ShiftedDottedTL

variable {k : Type} [CommRing k] {r : ℕ}

/-- The shift and the number of strands determine an object. -/
theorem obj_inj {t s : ℤ} {n m : ℕ} (h : obj k t n = obj k s m) : t = s ∧ n = m :=
  ⟨congrArg Prod.snd h, by
    simpa [DottedTL.obj, DottedTL.word, homMk] using congrArg (fun X => X.1.1.length) h⟩

/-- A generator moves past equalities of objects. -/
theorem gen_eqToHom_comm {n m n' m' : ℕ} {t s t' s' : ℤ} (g : DottedTLGen) (a b : ℕ)
    (hn : a + g.dom + b = n) (hm : a + g.cod + b = m) (hd : g.degree = t - s)
    (hn' : a + g.dom + b = n') (hm' : a + g.cod + b = m') (hd' : g.degree = t' - s')
    (h : obj k t n = obj k t' n') (h' : obj k s m = obj k s' m') :
    gen g a b hn hm hd ≫ eqToHom h' = eqToHom h ≫ gen g a b hn' hm' hd' := by
  obtain ⟨rfl, rfl⟩ := obj_inj h
  obtain ⟨rfl, rfl⟩ := obj_inj h'
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Every tuple is a tuple of shifted tensor powers. -/
theorem exists_eq_powerTuple (X : Fin r → ShiftedDottedTL k) :
    ∃ t m, X = powerTuple k t m := by
  choose t m h using fun j => exists_eq_obj (X j)
  exact ⟨t, m, funext h⟩

/-- The shifts and the numbers of strands determine a tuple. -/
theorem powerTuple_inj {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
    (h : powerTuple k t m = powerTuple k t' m') : t = t' ∧ m = m' :=
  ⟨funext fun j => (obj_inj (congrFun h j)).1, funext fun j => (obj_inj (congrFun h j)).2⟩

variable {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}

/-- The generator in the place `i` read between any names of its two ends. -/
def genAt (i : Fin r) (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = m i)
    (hm : a + g.cod + b = m' i) (hd : g.degree = t i - t' i)
    (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j) : powerTuple k t m ⟶ powerTuple k t' m' :=
  tupleGen g t m i a b hn ≫ eqToHom (congrArg₂ (powerTuple k)
    (funext fun j => by
      rcases eq_or_ne j i with rfl | h
      · rw [Function.update_self]; omega
      · rw [Function.update_of_ne h]; exact (ho j h).1)
    (funext fun j => by
      rcases eq_or_ne j i with rfl | h
      · rw [Function.update_self]; exact hm
      · rw [Function.update_of_ne h]; exact (ho j h).2))

/-- A generator between the objects it is defined on, read between other names of them. -/
theorem eqToHom_gen_eqToHom {n m n' m' : ℕ} {t s t' s' : ℤ} (g : DottedTLGen) (a b : ℕ)
    (hn : a + g.dom + b = n) (hm : a + g.cod + b = m) (hd : g.degree = t - s)
    (hn' : a + g.dom + b = n') (hm' : a + g.cod + b = m') (hd' : g.degree = t' - s')
    (h : obj k t' n' = obj k t n) (h' : obj k s m = obj k s' m') :
    eqToHom h ≫ gen g a b hn hm hd ≫ eqToHom h' = gen g a b hn' hm' hd' := by
  obtain ⟨rfl, rfl⟩ := obj_inj h
  obtain ⟨rfl, rfl⟩ := obj_inj h'
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The generator in its place. -/
theorem genAt_self (i : Fin r) (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = m i)
    (hm : a + g.cod + b = m' i) (hd : g.degree = t i - t' i)
    (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j) :
    genAt (k := k) i g a b hn hm hd ho i = gen g a b hn hm hd := by
  rw [genAt]
  erw [Pi.comp_apply, eqToHom_pi_apply]
  rw [tupleGen, dif_pos rfl]
  simp only [Category.assoc, eqToHom_trans]
  exact eqToHom_gen_eqToHom g a b _ _ _ _ _ _ _ _

/-- The identities in the other places. -/
theorem genAt_other (i : Fin r) (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = m i)
    (hm : a + g.cod + b = m' i) (hd : g.degree = t i - t' i)
    (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j) {j : Fin r} (h : j ≠ i) :
    genAt (k := k) i g a b hn hm hd ho j = eqToHom (by simp [powerTuple, ho j h]) := by
  rw [genAt]
  erw [Pi.comp_apply, eqToHom_pi_apply]
  rw [tupleGen, dif_neg h]
  exact eqToHom_trans _ _

/-- The generators of the tuples are generators in one place. -/
theorem genAt_eq_tupleGen (i : Fin r) (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = m i) :
    genAt (k := k) (t' := Function.update t i (t i - g.degree))
      (m' := Function.update m i (a + g.cod + b)) i g a b hn (by simp) (by simp)
      (fun j hj => by simp [hj]) = tupleGen g t m i a b hn :=
  Category.comp_id _

/-- An inserted generator is a generator in one place. -/
theorem line_map_gen (i : Fin r) (g : DottedTLGen) (a b : ℕ) {n n' : ℕ} {u v : ℤ}
    (hn : a + g.dom + b = n) (hm : a + g.cod + b = n') (hd : g.degree = u - v)
    (rest : {j : Fin r // j ≠ i} → ShiftedDottedTL k) (ht : t i = u) (ht' : t' i = v)
    (hm₁ : m i = n) (hm₂ : m' i = n') (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j)
    (hr : ∀ j : {j : Fin r // j ≠ i}, rest j = obj k (t j) (m j)) :
    ∃ h₁ h₂, (Prod.sectR rest (ShiftedDottedTL k) ⋙ colourInsert i).map (gen g a b hn hm hd) =
      eqToHom h₁ ≫ genAt (t := t) (t' := t') (m := m) (m' := m') i g a b (hn.trans hm₁.symm)
        (hm.trans hm₂.symm) (by rw [ht, ht']; exact hd) ho ≫ eqToHom h₂ := by
  subst ht ht' hm₁ hm₂
  have h₁ : (Prod.sectR rest (ShiftedDottedTL k) ⋙ colourInsert i).obj (obj k (t i) (m i)) =
      powerTuple k t m := by
    funext j
    rcases eq_or_ne j i with rfl | h
    · exact colourInsert_obj_self j _
    · exact (colourInsert_obj_other i _ h).trans (hr ⟨j, h⟩)
  have h₂ : powerTuple k t' m' =
      (Prod.sectR rest (ShiftedDottedTL k) ⋙ colourInsert i).obj (obj k (t' i) (m' i)) := by
    funext j
    rcases eq_or_ne j i with rfl | h
    · exact (colourInsert_obj_self j (rest, obj k (t' j) (m' j))).symm
    · refine (Eq.trans ?_ (hr ⟨j, h⟩).symm).trans
        (colourInsert_obj_other i (rest, obj k (t' i) (m' i)) h).symm
      simp [powerTuple, ho j h]
  refine ⟨h₁, h₂, funext fun j => ?_⟩
  erw [Pi.comp_apply, Pi.comp_apply, eqToHom_pi_apply, eqToHom_pi_apply]
  change (colourInsert i).map _ j = _
  rcases eq_or_ne j i with rfl | h
  · rw [colourInsert_map_self, genAt_self]
    rfl
  · rw [colourInsert_map_other i _ h, genAt_other i g a b _ _ _ ho h]
    erw [Category.id_comp]
    exact (eqToHom_trans _ _).trans
      ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)).symm

variable {t₁ t₂ t₃ : Fin r → ℤ} {m₁ m₂ m₃ : Fin r → ℕ}

/-- Generators in different places commute. -/
theorem genAt_comm {i j : Fin r} (hij : i ≠ j) (g g' : DottedTLGen) {a b c d : ℕ}
    (hn : a + g.dom + b = m i) (hm : a + g.cod + b = m₁ i) (hd : g.degree = t i - t₁ i)
    (ho : ∀ l, l ≠ i → t l = t₁ l ∧ m l = m₁ l)
    (hn₁ : c + g'.dom + d = m₁ j) (hm₁ : c + g'.cod + d = m₃ j) (hd₁ : g'.degree = t₁ j - t₃ j)
    (ho₁ : ∀ l, l ≠ j → t₁ l = t₃ l ∧ m₁ l = m₃ l)
    (hn' : c + g'.dom + d = m j) (hm' : c + g'.cod + d = m₂ j) (hd' : g'.degree = t j - t₂ j)
    (ho' : ∀ l, l ≠ j → t l = t₂ l ∧ m l = m₂ l)
    (hn₂ : a + g.dom + b = m₂ i) (hm₂ : a + g.cod + b = m₃ i) (hd₂ : g.degree = t₂ i - t₃ i)
    (ho₂ : ∀ l, l ≠ i → t₂ l = t₃ l ∧ m₂ l = m₃ l) :
    genAt (k := k) (t := t) (t' := t₁) i g a b hn hm hd ho ≫
        genAt (t' := t₃) j g' c d hn₁ hm₁ hd₁ ho₁ =
      genAt (t' := t₂) j g' c d hn' hm' hd' ho' ≫ genAt i g a b hn₂ hm₂ hd₂ ho₂ := by
  funext l
  change genAt i g a b hn hm hd ho l ≫ _ = genAt j g' c d hn' hm' hd' ho' l ≫ _
  rcases eq_or_ne l i with rfl | hi
  · rw [genAt_self, genAt_self, genAt_other j g' c d hn₁ hm₁ hd₁ ho₁ hij,
      genAt_other j g' c d hn' hm' hd' ho' hij]
    exact gen_eqToHom_comm g a b _ _ _ _ _ _ _ _
  · rw [genAt_other i g a b hn hm hd ho hi, genAt_other i g a b hn₂ hm₂ hd₂ ho₂ hi]
    rcases eq_or_ne l j with rfl | hj
    · rw [genAt_self, genAt_self]
      exact (gen_eqToHom_comm g' c d _ _ _ _ _ _ _ _).symm
    · rw [genAt_other j g' c d hn₁ hm₁ hd₁ ho₁ hj, genAt_other j g' c d hn' hm' hd' ho' hj]
      exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm

/-- A cup in front commutes with a dot behind it, in one place. -/
theorem genAt_cup_dot {i : Fin r} {a b : ℕ}
    (hn : 0 + DottedTLGen.cup.dom + (a + 1 + b) = m i)
    (hm : 0 + DottedTLGen.cup.cod + (a + 1 + b) = m₁ i)
    (hd : DottedTLGen.cup.degree = t i - t i) (ho : ∀ l, l ≠ i → t l = t l ∧ m l = m₁ l)
    (hn₁ : (a + 2) + DottedTLGen.dot.dom + b = m₁ i)
    (hm₁ : (a + 2) + DottedTLGen.dot.cod + b = m₁ i)
    (hd₁ : DottedTLGen.dot.degree = t i - t' i) (ho₁ : ∀ l, l ≠ i → t l = t' l ∧ m₁ l = m₁ l)
    (hn' : a + DottedTLGen.dot.dom + b = m i) (hm' : a + DottedTLGen.dot.cod + b = m i)
    (ho' : ∀ l, l ≠ i → t l = t' l ∧ m l = m l)
    (hd₂ : DottedTLGen.cup.degree = t' i - t' i)
    (ho₂ : ∀ l, l ≠ i → t' l = t' l ∧ m l = m₁ l) :
    genAt (k := k) (t := t) (t' := t) i .cup 0 (a + 1 + b) hn hm hd ho ≫
        genAt (t' := t') i .dot (a + 2) b hn₁ hm₁ hd₁ ho₁ =
      genAt (t' := t') i .dot a b hn' hm' hd₁ ho' ≫
        genAt i .cup 0 (a + 1 + b) hn hm hd₂ ho₂ := by
  funext l
  change genAt (k := k) (t := t) (t' := t) i _ _ _ hn hm hd ho l ≫ _ =
    genAt i _ _ _ hn' hm' hd₁ ho' l ≫ _
  rcases eq_or_ne l i with rfl | h
  · rw [genAt_self, genAt_self, genAt_self, genAt_self]
    exact Subtype.ext (DottedTL.gen_interchange _ _ a b rfl
      (by simp only [DottedTLGen.cod]; omega) rfl (by simp only [DottedTLGen.dom]; omega) rfl rfl
      rfl hn hm hn₁ hm₁ hn' hm' hn hm)
  · rw [genAt_other i _ _ _ hn hm hd ho h, genAt_other i _ _ _ hn₁ hm₁ hd₁ ho₁ h,
      genAt_other i _ _ _ hn' hm' hd₁ ho' h, genAt_other i _ _ _ hn hm hd₂ ho₂ h]
    exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm

end ShiftedDottedTL

/-- The numbers of strands with two more in the place `i`. -/
def addTwo {r : ℕ} (m : Fin r → ℕ) (i : Fin r) : Fin r → ℕ := Function.update m i (m i + 2)

section Linear

open ShiftedDottedTL

variable {k : Type} [CommRing k] {r : ℕ} {C : Type*} [Category C] [Preadditive C] [Linear k C]

/-- The functors of one place are linear. -/
def LinearInEach (Φ : (Fin r → ShiftedDottedTL k) ⥤ C) : Prop :=
  ∀ (i : Fin r) (rest : {j : Fin r // j ≠ i} → ShiftedDottedTL k),
    (Prod.sectR rest (ShiftedDottedTL k) ⋙ colourInsert i ⋙ Φ).Additive ∧
      (Prod.sectR rest (ShiftedDottedTL k) ⋙ colourInsert i ⋙ Φ).Linear k

/-- A family of maps between functors linear in each place that commutes with the generators in
one place is natural. -/
theorem natural_of_genAt {Φ Φ' : (Fin r → ShiftedDottedTL k) ⥤ C} (hΦ : LinearInEach Φ)
    (hΦ' : LinearInEach Φ') (α : ∀ X, Φ.obj X ⟶ Φ'.obj X)
    (h : ∀ {i : Fin r} {g : DottedTLGen} {a b : ℕ} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ} (hn) (hm)
      (hd) (ho),
      Φ.map (genAt (k := k) (t := t) (t' := t') (m := m) (m' := m') i g a b hn hm hd ho) ≫ α _ =
        α _ ≫ Φ'.map (genAt i g a b hn hm hd ho))
    {X Y : Fin r → ShiftedDottedTL k} (f : X ⟶ Y) : Φ.map f ≫ α Y = α X ≫ Φ'.map f := by
  refine natural_of_lines α (fun i rest x y g => ?_) f
  have := (hΦ i rest).1
  have := (hΦ' i rest).1
  have := (hΦ i rest).2
  have := (hΦ' i rest).2
  refine naturality_of_gen (F := Prod.sectR rest (ShiftedDottedTL k) ⋙ colourInsert i ⋙ Φ)
    (G := Prod.sectR rest (ShiftedDottedTL k) ⋙ colourInsert i ⋙ Φ')
    (fun z => α ((Prod.sectR rest (ShiftedDottedTL k) ⋙ colourInsert i).obj z)) ?_ g
  intro u v n n' g' a b hn hm hd
  choose T M hTM using fun j => exists_eq_obj (rest j)
  let t (z : ℤ) : Fin r → ℤ := fun j => if h : j = i then z else T ⟨j, h⟩
  let m (z : ℕ) : Fin r → ℕ := fun j => if h : j = i then z else M ⟨j, h⟩
  obtain ⟨h₁, h₂, heq⟩ := line_map_gen (t := t u) (t' := t v) (m := m n) (m' := m n') i g' a b hn
    hm hd rest (dif_pos rfl) (dif_pos rfl) (dif_pos rfl) (dif_pos rfl)
    (fun j hj => by simp [t, m, hj]) fun j => by simp [t, m, hTM j, j.2]
  have onEq : ∀ {X Y : Fin r → ShiftedDottedTL k} (e : X = Y),
      Φ.map (eqToHom e) ≫ α Y = α X ≫ Φ'.map (eqToHom e) := fun e => by
    subst e; simp
  change Φ.map ((Prod.sectR rest (ShiftedDottedTL k) ⋙ colourInsert i).map
      (ShiftedDottedTL.gen g' a b hn hm hd)) ≫ α _ =
    α _ ≫ Φ'.map ((Prod.sectR rest (ShiftedDottedTL k) ⋙ colourInsert i).map
      (ShiftedDottedTL.gen g' a b hn hm hd))
  rw [heq, Φ.map_comp, Φ.map_comp, Φ'.map_comp, Φ'.map_comp, Category.assoc, Category.assoc,
    onEq, reassoc_of% (h _ _ _ _), reassoc_of% (onEq h₁)]
  rfl

end Linear

end FoamCat
