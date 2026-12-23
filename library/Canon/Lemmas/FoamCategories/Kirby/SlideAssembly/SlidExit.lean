/-
A cup at the slid component passes the map forth, from maps of the levels.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OtherSquares
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidCupAlgebra

/-!
# The cup at the slid component on the levels

A cup at the component beside the mark makes the band two wider.  If its map on the band sum,
followed by the saddles out, is saddles out to some level, a map to the same level of the wider
band, a cup beside the band, the saddle back and the saddles out, and if the middle map and the
saddles out after it are the map of the cup on the two components, then the cup passes the map
forth up to a unit, as band slides need.

## Main definitions

* `FoamCat.TangleMarking.ladderOut`: the saddle from a level to the straight one.

## Main results

* `FoamCat.TangleMarking.bandSaddle_ladderOut`: the saddle out through a level.
* `FoamCat.TangleMarking.exists_slidCup_bandFwd`: **the cup passes the map forth**.
-/

open CategoryTheory CategoryTheory.Limits BarNatan Diagram.Layered

attribute [local instance] FoamCat.Indization.preadditive FoamCat.Indization.linear

noncomputable section

namespace FoamCat.TangleMarking

open ShiftedDottedTL (degree_cup)

section Conjugation

variable {k : Type} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  {A A' B B' X X' Y : C}

/-- A conjugate of a map followed by a map, from the map followed through the identification. -/
theorem conj_comp_eq (θ : A ≅ X) (θ' : A' ≅ X') (f : A ⟶ A') (S : X' ⟶ Y) (rest : X ⟶ Y) (c : k)
    (h : f ≫ θ'.hom ≫ S = c • (θ.hom ≫ rest)) : (θ.inv ≫ f ≫ θ'.hom) ≫ S = c • rest := by
  simp [h]

/-- A map followed by a map, from the same read through an identification. -/
theorem comp_eq_of_comp_inv (θ : B ≅ X) (θ' : B' ≅ X') (f : B ⟶ B') (R : A ⟶ A') (S : A' ⟶ X')
    (S₀ : A ⟶ X) (c : k) (h : R ≫ S ≫ θ'.inv = c • (S₀ ≫ θ.inv ≫ f)) :
    R ≫ S = c • (S₀ ≫ θ.inv ≫ f ≫ θ'.hom) := by
  simpa using congrArg (· ≫ θ'.hom) h

/-- A square at the inverses of two identifications, read at the identifications. -/
theorem bot_hom_of_inv (η : B ≅ X) (η' : B' ≅ X') (τ : X ⟶ X') (Γ : B ⟶ B') (c : kˣ)
    (h : τ ≫ η'.inv = (c : k) • (η.inv ≫ Γ)) : Γ ≫ η'.hom = ((c⁻¹ : kˣ) : k) • (η.hom ≫ τ) := by
  have h' := congrArg (fun x => η.hom ≫ x ≫ η'.hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Linear.smul_comp, Linear.comp_smul,
    Iso.hom_inv_id_assoc] at h'
  rw [h', smul_smul, Units.inv_mul, one_smul]

/-- Two squares in a row before a chain of maps. -/
theorem comp_chain_of_squares {Z₁ Z₂ Z₃ Z₄ V : C} {τ : A ⟶ A'} {t' : A' ⟶ X'} {t : A ⟶ X}
    {Γ : X ⟶ X'} {S : X' ⟶ Y} {f₁ : X ⟶ Z₁} {f₂ : Z₁ ⟶ Z₂} {f₃ : Z₂ ⟶ Z₃} {f₄ : Z₃ ⟶ Z₄}
    {f₅ : Z₄ ⟶ Y} (b : Y ⟶ V) (c c' : kˣ) (h : τ ≫ t' = (c : k) • (t ≫ Γ))
    (h' : Γ ≫ S = (c' : k) • (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅)) :
    τ ≫ t' ≫ S ≫ b = ((c * c' : kˣ) : k) • (t ≫ f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ b) := by
  rw [reassoc_of% h]
  simp only [Linear.smul_comp, Category.assoc, reassoc_of% h', Linear.comp_smul, smul_smul,
    Units.val_mul]

/-- Two squares in a row after a map. -/
theorem comp_out_of_squares {R : A ⟶ A'} {S : A' ⟶ X'} {S₀ : A ⟶ X} {Γ : X ⟶ X'} {b' : X' ⟶ B'}
    {b : X ⟶ B} {τ : B ⟶ B'} (c c' : kˣ) (h : R ≫ S = (c : k) • (S₀ ≫ Γ))
    (h' : Γ ≫ b' = (c' : k) • (b ≫ τ)) :
    R ≫ S ≫ b' = ((c * c' : kˣ) : k) • (S₀ ≫ b ≫ τ) := by
  rw [reassoc_of% h]
  simp only [Linear.smul_comp, Category.assoc, h', Linear.comp_smul, smul_smul, Units.val_mul]

end Conjugation

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {u v : List Bool}
  {T T' : FramedTangle (n + 1) u v} {i : Fin (n + 1)} {J : Option (Fin (n + 1))}
  {M : TangleMarking T} {M' : TangleMarking T'} {P₀ : ℕ}
  (hsite : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i → M.IsBandSite m i a P₀)
  (hwidth : ∀ m : Fin (n + 1) → ℕ, (M.siteLevel m i)[M.besidePlace i P₀]? = some (cableBase m J))

/-- **The saddle out** of the level of `p` caps to the straight one. -/
abbrev ladderOut (t : Fin n → ℤ) (μ : Fin n → ℕ) (p : ℕ) (x : ℤ) (l N : ℕ) (hN : l + p = N) :
    ladderLevel (k := k) hsite hwidth t μ p x l ⟶
      ladderLevel (k := k) hsite hwidth t μ 0 (-(N : ℤ)) N :=
  (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandSaddle (hwidth _) k
    (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t))
    (show l + p = N + 0 by omega) p 0 (0 - x) (0 - -(N : ℤ))

omit [CharZero k] in
/-- **The saddle out of the level of all caps** is a saddle to a level and the saddle out of it. -/
theorem bandSaddle_ladderOut (t : Fin n → ℤ) (μ : Fin n → ℕ) (m p l N : ℕ)
    (hp : p ≤ cableBase (i.insertNth 0 μ) J) (hN : m + cableBase (i.insertNth 0 μ) J = N)
    (hl : l + p = N) :
    (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandSaddle (hwidth _) k
        (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t))
        (show m + cableBase (i.insertNth 0 μ) J = l + p by omega) (cableBase (i.insertNth 0 μ) J) p
        (0 - -(m : ℤ)) (0 - -(l : ℤ)) ≫
        ladderOut hsite hwidth t μ p (-(l : ℤ)) l N hl =
      ladderSaddle hsite hwidth t μ m N hN :=
  (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandSaddle_comp (hwidth _) _ _
    ⟨by omega, le_rfl⟩ ⟨by omega, hp⟩ ⟨by omega, by omega⟩ (Or.inr ⟨by omega, hp⟩) (by omega)
    (by omega)

/-- The colour beside the mark follows its component. -/
theorem cableBase_insertNth_slid {μ : Fin n → ℕ} {j : Fin n} (hJ : some (i.succAbove j) = J) :
    cableBase (i.insertNth 0 μ) J = μ j := by
  subst hJ
  simp [cableBase]

omit [CharZero k] in
/-- A generator at another place is one at the tuples with a place inserted. -/
theorem genPlace_insertNth {t : Fin n → ℤ} {μ : Fin n → ℕ} {j : Fin n} (g : DottedTLGen) (a b : ℕ)
    (hn : a + g.dom + b = μ j) (x : ℤ) (K : ℕ) :
    let t₁ := Function.update t j (t j - g.degree)
    let μ₁ := Function.update μ j (a + g.cod + b)
    a + g.dom + b = i.insertNth (α := fun _ => ℕ) K μ (i.succAbove j) ∧
      a + g.cod + b = i.insertNth (α := fun _ => ℕ) K μ₁ (i.succAbove j) ∧
      g.degree = i.insertNth (α := fun _ => ℤ) x t (i.succAbove j) -
        i.insertNth (α := fun _ => ℤ) x t₁ (i.succAbove j) ∧
      ∀ l, l ≠ i.succAbove j →
        i.insertNth (α := fun _ => ℤ) x t l = i.insertNth (α := fun _ => ℤ) x t₁ l ∧
        i.insertNth (α := fun _ => ℕ) K μ l = i.insertNth (α := fun _ => ℕ) K μ₁ l := by
  refine ⟨by simpa using hn, by simp, by simp, fun l hl => ?_⟩
  rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨q, rfl⟩
  · simp
  · have hq : q ≠ j := fun e => hl (e ▸ rfl)
    simp [hq]

omit [CharZero k] in
/-- The lines of stages of a functor linear in each place are linear. -/
theorem indLine_additive_linear
    {Φ : (Fin (n + 1) → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)}
    (hΦ : LinearInEach Φ) (t : Fin n → ℤ) (μ : Fin n → ℕ) :
    (indLine i Φ t μ).Additive ∧ (indLine i Φ t μ).Linear k := by
  have hya := Indization.yoneda_additive (A := TangleHomotopyCategory k (u.length + v.length))
  have hyl := Indization.yoneda_linear (k := k)
    (A := TangleHomotopyCategory k (u.length + v.length))
  have : ((insertPowers i Φ).flip.obj ((otherPlaces _ i).obj (powerTuple k t μ))).Additive :=
    (hΦ i _).1
  have : ((insertPowers i Φ).flip.obj ((otherPlaces _ i).obj (powerTuple k t μ))).Linear k :=
    (hΦ i _).2
  exact ⟨inferInstanceAs ((insertPowers i Φ).flip.obj _ ⋙ Ind.yoneda).Additive,
    inferInstanceAs (((insertPowers i Φ).flip.obj _ ⋙ Ind.yoneda).Linear k)⟩

variable {Φ Φ' : (Fin (n + 1) → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)}
  (e : ∀ t m, Φ.obj (powerTuple k t m) ≅ M.cableObj k t m)
  (e' : ∀ t m, Φ'.obj (powerTuple k t m) ≅ M'.cableObj k t m)
  (θ₀ : ∀ t μ x N, M.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
    ladderLevel (k := k) hsite hwidth t μ 0 x N)
  (θ₁ : ∀ t μ x N, M'.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
    ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) x N)
  (hbot : ∀ t μ, ∀ {N N' : ℕ} {x y : ℤ} (g : DottedTLGen) {a b a' b' : ℕ}
      (_ : a' = bif M.isMirrored i P₀ then b else a)
      (_ : b' = bif M.isMirrored i P₀ then a else b)
      (hn : a + g.dom + b = N) (hm : a + g.cod + b = N') (hd : g.degree = x - y)
      (hn' : a' + g.dom + b' = N) (hm' : a' + g.cod + b' = N'),
      ∃ c : kˣ, (TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩ ⋙ Ind.yoneda).map
          ((hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).levelGen (hwidth _) k
            (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t)) 0 0 g a b
            hn hm hd) ≫ (M.stageIso e i t μ (θ₀ t μ y N')).hom =
        (c : k) • ((M.stageIso e i t μ (θ₀ t μ x N)).hom ≫
          (indLine i Φ t μ).map (ShiftedDottedTL.gen g a' b' hn' hm' hd)))
  (htop : ∀ t μ, ∀ {N N' : ℕ} {x y : ℤ} (g : DottedTLGen) {a b a' b' : ℕ}
      (_ : a' = bif M.isMirrored i P₀ then b else a)
      (_ : b' = bif M.isMirrored i P₀ then a else b)
      (hn : a + g.dom + b = N) (hm : a + g.cod + b = N') (hd : g.degree = x - y)
      (hn' : a' + g.dom + b' = N) (hm' : a' + g.cod + b' = N'),
      ∃ c : kˣ, (TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩ ⋙ Ind.yoneda).map
          ((hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).levelGen (hwidth _) k
            (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t)) 0
            (cableBase (i.insertNth 0 μ) J) g a b hn hm hd) ≫
            (M'.stageIso e' i t μ (θ₁ t μ y N')).hom =
        (c : k) • ((M'.stageIso e' i t μ (θ₁ t μ x N)).hom ≫
          (indLine i Φ' t μ).map (ShiftedDottedTL.gen g a' b' hn' hm' hd)))

omit [CharZero k] in
/-- The saddles out of a level are one saddle. -/
theorem map_downs_slideLevels (t : Fin n → ℤ) (μ : Fin n → ℕ) (p : ℕ)
    (hp : p ≤ cableBase (i.insertNth 0 μ) J) {x : ℤ} {l N : ℕ} (hx : x - -(N : ℤ) = p)
    (hl : l + p = N) :
    (slideLevels hsite hwidth e e' θ₀ θ₁ hbot htop t μ).downs p hx hl =
      (TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩ ⋙ Ind.yoneda).map
        (ladderOut hsite hwidth t μ p x l N hl) :=
  haveI := indClasses_additive (k := k) (u := u) (v := v)
  haveI := indClasses_linear (k := k) (u := u) (v := v)
  (Category.comp_id _).symm.trans
    (((hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).map_downs (hwidth _) 0
      (TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩ ⋙ Ind.yoneda)
      (slideLevels hsite hwidth e e' θ₀ θ₁ hbot htop t μ) (fun _ _ _ => rfl)
      (fun _ {_ _ _ _} _ _ => (Category.comp_id _).trans (Category.id_comp _).symm) p hp hx
      hl).trans (Category.id_comp _))

/-- **A cup at the slid component passes the map forth**, from the maps of the levels. -/
theorem exists_slidCup_bandFwd (hΦ : LinearInEach Φ)
    (he : ∀ (g : DottedTLGen) (t : Fin (n + 1) → ℤ) (m : Fin (n + 1) → ℕ) (c : Fin (n + 1))
      (a b : ℕ) (hn : a + g.dom + b = m c),
      ∃ f, M.IsGenMap g c a t (Function.update t c (t c - g.degree)) m
          (Function.update m c (a + g.cod + b)) f ∧
        Φ.map (tupleGen g t m c a b hn) = (e t m).hom ≫ f ≫ (e _ _).inv)
    (he' : ∀ (g : DottedTLGen) (t : Fin (n + 1) → ℤ) (m : Fin (n + 1) → ℕ) (c : Fin (n + 1))
      (a b : ℕ) (hn : a + g.dom + b = m c),
      ∃ f, M'.IsGenMap g c a t (Function.update t c (t c - g.degree)) m
          (Function.update m c (a + g.cod + b)) f ∧
        Φ'.map (tupleGen g t m c a b hn) = (e' t m).hom ≫ f ≫ (e' _ _).inv)
    {j : Fin n} (hJ : some (i.succAbove j) = J) (t : Fin n → ℤ) (μ : Fin n → ℕ) (a b : ℕ)
    (hn : a + DottedTLGen.cup.dom + b = μ j) (m : ℕ) :
    let t₁ := Function.update t j (t j - DottedTLGen.cup.degree)
    let μ₁ := Function.update μ j (a + DottedTLGen.cup.cod + b)
    let w := cableBase (i.insertNth 0 μ) J
    ∀ (N N₁ : ℕ) (hN : m + w = N) (hN₁ : m + cableBase (i.insertNth 0 μ₁) J = N₁) (p l : ℕ)
      (_ : p ≤ w) (hl : l + p = N) (hl₁ : l + 1 + (p + 1) = N₁)
      (P : ladderLevel (k := k) hsite hwidth t μ w (-(m : ℤ)) m ⟶
        ladderLevel (k := k) hsite hwidth t μ p (-(l : ℤ)) l)
      (R : ladderLevel (k := k) hsite hwidth t μ p (-(l : ℤ)) l ⟶
        ladderLevel (k := k) hsite hwidth t₁ μ₁ p (-(l : ℤ)) l),
    (∃ c : kˣ, P ≫ ladderOut hsite hwidth t μ p (-(l : ℤ)) l N hl =
      (c : k) • ladderSaddle hsite hwidth t μ m N hN) →
    (∀ f, M'.IsGenMap DottedTLGen.cup (i.succAbove j) a (i.insertNth (-(m : ℤ)) t)
        (i.insertNth (-(m : ℤ)) t₁) (i.insertNth m μ) (i.insertNth m μ₁) f →
      ∃ c : kˣ, f ≫ (θ₁ t₁ μ₁ (-(m : ℤ)) m).hom ≫ ladderSaddle hsite hwidth t₁ μ₁ m N₁ hN₁ =
        (c : k) • ((θ₁ t μ (-(m : ℤ)) m).hom ≫ P ≫ R ≫
          (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)).levelGen (hwidth _) k
            (M.ladderShift i (i.insertNth 0 t₁)) (M.ladderShift' i (i.insertNth 0 t₁)) 0 p .cup
            0 l (t := -(l : ℤ)) (s := -(l : ℤ)) (n := l) (n' := l + 2)
            (by simp [DottedTLGen.dom]) (by simp [DottedTLGen.cod, Nat.add_comm])
            (degree_cup _) ≫
          (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)).levelBack (hwidth _) k
            (M.ladderShift i (i.insertNth 0 t₁)) (M.ladderShift' i (i.insertNth 0 t₁)) 0 p
            (t := -(l : ℤ)) (s := -(l : ℤ) - 1) (n := l + 1) (m' := l + 2)
            (sub_sub_cancel _ _) rfl ≫
          ladderOut hsite hwidth t₁ μ₁ (p + 1) (-(l : ℤ) - 1) (l + 1) N₁ hl₁)) →
    (∀ f, M.IsGenMap DottedTLGen.cup (i.succAbove j) a (i.insertNth (-(N : ℤ)) t)
        (i.insertNth (-(N : ℤ)) t₁) (i.insertNth N μ) (i.insertNth N μ₁) f →
      ∃ c : kˣ, R ≫ ladderOut hsite hwidth t₁ μ₁ p (-(l : ℤ)) l N hl ≫
          (θ₀ t₁ μ₁ (-(N : ℤ)) N).inv =
        (c : k) • (ladderOut hsite hwidth t μ p (-(l : ℤ)) l N hl ≫
          (θ₀ t μ (-(N : ℤ)) N).inv ≫ f)) →
    ∃ c : kˣ, (DottedTLGen.cup = DottedTLGen.dot → c = 1) ∧
      ∀ {Z : Ind (TangleHomotopyCategory k (u.length + v.length))}
        (h : ∀ l, (indLine i Φ t₁ μ₁).obj (strandPower k l) ⟶ Z),
      IsStepCocone (indLine i Φ t₁ μ₁) h →
      Ind.yoneda.map (((insertPowers i Φ').obj (strandPower k m)).map
          ((otherPlaces _ i).map (tupleGen DottedTLGen.cup t μ j a b hn)) ≫
          bandFwd (slideLevels hsite hwidth e e' θ₀ θ₁ hbot htop) t₁ μ₁ m) ≫
          h (m + cableBase (i.insertNth 0 μ₁) J) =
        (c : k) • (Ind.yoneda.map (bandFwd (slideLevels hsite hwidth e e' θ₀ θ₁ hbot htop) t μ m ≫
          ((insertPowers i Φ).obj (strandPower k (m + w))).map
            ((otherPlaces _ i).map (tupleGen DottedTLGen.cup t μ j a b hn))) ≫ h (m + w)) := by
  intro t₁ μ₁ w N N₁ hN hN₁ p l hp hl hl₁ P R hP hT hB
  subst hN hN₁
  have hw : cableBase (i.insertNth 0 μ₁) J = w + 2 := by
    simp only [DottedTLGen.dom] at hn
    simp only [w, μ₁, cableBase_insertNth_slid hJ, Function.update_self, DottedTLGen.cod]
    omega
  obtain ⟨hn', hm', hd', ho'⟩ := genPlace_insertNth (i := i) (t := t) .cup a b hn (-(m : ℤ)) m
  obtain ⟨hn'', hm'', hd'', ho''⟩ := genPlace_insertNth (i := i) (t := t) .cup a b hn
    (-((m + w : ℕ) : ℤ)) (m + w)
  obtain ⟨f', hf'⟩ := M'.exists_isGenMap (k := k) DottedTLGen.cup hn' hm' hd' ho'
  obtain ⟨f, hf⟩ := M.exists_isGenMap (k := k) DottedTLGen.cup hn'' hm'' hd'' ho''
  obtain ⟨c₁, -, h₁⟩ := M'.exists_otherStage e' i t μ he' .cup j a b hn (-(m : ℤ)) m
    (θ₁ t μ _ m) (θ₁ t₁ μ₁ _ m)
    ((θ₁ t μ _ m).inv ≫ f' ≫ (θ₁ t₁ μ₁ _ m).hom) 1 fun φ hφ => by
      obtain ⟨c, hc, rfl⟩ := M'.exists_unit_of_isGenMap _ hn' hm' hd' ho' hφ hf'
      exact ⟨c, hc, smul_comp_conj (θ₁ t μ _ m) (θ₁ t₁ μ₁ _ m) f' (c : k)⟩
  obtain ⟨c₃, -, h₃⟩ := M.exists_otherStage e i t μ he .cup j a b hn (-((m + w : ℕ) : ℤ)) (m + w)
    (θ₀ t μ _ _) (θ₀ t₁ μ₁ _ _)
    ((θ₀ t μ _ _).inv ≫ f ≫ (θ₀ t₁ μ₁ _ _).hom) 1 fun φ hφ => by
      obtain ⟨c, hc, rfl⟩ := M.exists_unit_of_isGenMap _ hn'' hm'' hd'' ho'' hφ hf
      exact ⟨c, hc, smul_comp_conj (θ₀ t μ _ _) (θ₀ t₁ μ₁ _ _) f (c : k)⟩
  obtain ⟨cP, hP⟩ := hP
  obtain ⟨cT, hT⟩ := hT f' hf'
  obtain ⟨cB, hB⟩ := hB f hf
  have := indClasses_additive (k := k) (u := u) (v := v)
  let G := TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩ ⋙ Ind.yoneda
  have : G.Linear k := indClasses_linear (k := k) (u := u) (v := v)
  let h₁' := hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)
  let L := slideLevels hsite hwidth e e' θ₀ θ₁ hbot htop t μ
  let L₁ := slideLevels hsite hwidth e e' θ₀ θ₁ hbot htop t₁ μ₁
  obtain ⟨_, _⟩ := indLine_additive_linear (i := i) hΦ t₁ μ₁
  have kT := conj_comp_eq (θ₁ t μ (-(m : ℤ)) m) (θ₁ t₁ μ₁ (-(m : ℤ)) m) f' _ _ (cT : k) hT
  have kB := comp_eq_of_comp_inv (θ₀ t μ _ _) (θ₀ t₁ μ₁ _ _) f _ _ _ (cB : k) hB
  have hw₁ : p ≤ cableBase (i.insertNth 0 μ₁) J := by omega
  have dp := map_downs_slideLevels hsite hwidth e e' θ₀ θ₁ hbot htop t μ p hp
    (x := -(l : ℤ)) (l := l) (N := m + w) (by omega) hl
  have dw := map_downs_slideLevels hsite hwidth e e' θ₀ θ₁ hbot htop t μ w le_rfl
    (x := -(m : ℤ)) (l := m) (N := m + w) (by omega) rfl
  have dw₁ := map_downs_slideLevels hsite hwidth e e' θ₀ θ₁ hbot htop t₁ μ₁ _ le_rfl
    (x := -(m : ℤ)) (l := m) (N := m + cableBase (i.insertNth 0 μ₁) J) (by omega) rfl
  have dp₁ := map_downs_slideLevels hsite hwidth e e' θ₀ θ₁ hbot htop t₁ μ₁ (p + 1) (by omega)
    (x := -(l : ℤ) - 1) (l := l + 1) (N := m + cableBase (i.insertNth 0 μ₁) J) (by omega) hl₁
  have dq₁ := map_downs_slideLevels hsite hwidth e e' θ₀ θ₁ hbot htop t₁ μ₁ p hw₁
    (x := -(l : ℤ)) (l := l) (N := m + w) (by omega) hl
  have eT : Ind.yoneda.map (((insertPowers i Φ').obj (strandPower k m)).map
      ((otherPlaces _ i).map (tupleGen DottedTLGen.cup t μ j a b hn))) ≫ (L₁.top _ _).inv =
      (c₁ : k) • ((L.top _ _).inv ≫
        G.map ((θ₁ t μ _ m).inv ≫ f' ≫ (θ₁ t₁ μ₁ _ m).hom)) := h₁
  have e₃ : Ind.yoneda.map (((insertPowers i Φ).obj (strandPower k (m + w))).map
      ((otherPlaces _ i).map (tupleGen DottedTLGen.cup t μ j a b hn))) ≫ (L₁.bot _ _).inv =
      (c₃ : k) • ((L.bot _ _).inv ≫
        G.map ((θ₀ t μ _ _).inv ≫ f ≫ (θ₀ t₁ μ₁ _ _).hom)) := h₃
  have eB : G.map ((θ₀ t μ _ _).inv ≫ f ≫ (θ₀ t₁ μ₁ _ _).hom) ≫ (L₁.bot _ _).hom =
      ((c₃⁻¹ : kˣ) : k) • ((L.bot _ _).hom ≫
        Ind.yoneda.map (((insertPowers i Φ).obj (strandPower k (m + w))).map
          ((otherPlaces _ i).map (tupleGen DottedTLGen.cup t μ j a b hn)))) :=
    bot_hom_of_inv _ _ _ _ c₃ e₃
  refine (L.exists_fwdMap_cup_natural L₁ hw (m := m)
    (Ind.yoneda.map (((insertPowers i Φ').obj (strandPower k m)).map
      ((otherPlaces _ i).map (tupleGen DottedTLGen.cup t μ j a b hn))))
    (Ind.yoneda.map (((insertPowers i Φ).obj (strandPower k (m + w))).map
      ((otherPlaces _ i).map (tupleGen DottedTLGen.cup t μ j a b hn))))
    hp (t := -(l : ℤ)) (s := -(l : ℤ) - 1) (n := l) (p := l + 2) (n' := l + 1)
    (by simp [DottedTLGen.dom]) (by simp [DottedTLGen.cod, Nat.add_comm]) (sub_sub_cancel _ _)
    rfl (by push_cast; omega) hl (by rw [hw] at hl₁ ⊢; push_cast; omega) hl₁
    (G.map P) (G.map R) ?_ ?_ ?_ ?_).elim fun c hc => ?_
  · refine ⟨cP, ?_⟩
    rw [dp, dw]
    exact (G.map_comp _ _).symm.trans ((congrArg G.map hP).trans (G.map_smul _ _))
  · intro x y hd
    obtain ⟨s, hs⟩ := h₁'.exists_levelDot_cup (hwidth _) (k := k)
      (q := M.ladderShift i (i.insertNth 0 t₁)) (q' := M.ladderShift' i (i.insertNth 0 t₁)) 0
      (j := p) (p := p) (show p ≤ cableBase (i.insertNth 0 μ₁) J by omega)
      (show p < cableBase (i.insertNth 0 μ₁) J by omega) (t := x) (s := y)
      (n := l) (m' := l + 2) (a := 0) (b := l) (by simp [DottedTLGen.dom])
      (by simp [DottedTLGen.cod, Nat.add_comm]) hd
    exact ⟨s, (G.map_comp _ _).symm.trans
      ((congrArg G.map hs).trans ((G.map_smul _ _).trans (congrArg (s • ·) (G.map_comp _ _))))⟩
  · refine ⟨c₁ * cT, ?_⟩
    rw [dw₁, dp₁]
    refine comp_chain_of_squares _ c₁ cT eT ?_
    refine ((G.map_comp _ _).symm.trans ((congrArg G.map kT).trans (G.map_smul _ _))).trans
      (congrArg ((cT : k) • ·) ?_)
    simp only [G.map_comp]
    rfl
  · refine ⟨cB * c₃⁻¹, ?_⟩
    rw [dq₁, dp]
    exact comp_out_of_squares cB c₃⁻¹ ((G.map_comp _ _).symm.trans ((congrArg G.map kB).trans
      ((G.map_smul _ _).trans (congrArg ((cB : k) • ·) (G.map_comp _ _))))) eB
  · refine ⟨c, fun hg => (nomatch hg), fun {Z} h hh => ?_⟩
    simp only [bandFwd, Functor.map_comp, Functor.map_preimage, Category.assoc]
    exact hc hh

end FoamCat.TangleMarking

end
