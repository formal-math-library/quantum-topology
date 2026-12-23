/-
Band slides from the two ends of the levels and the squares of the other components.
-/
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.Targets
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandSetup
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.FwdSquares
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.LineStages
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteLadder

/-!
# Band slides of two diagrams with levels between them

For each tuple of the other components the levels of the bands at the site join the cables of the
two diagrams, the shifts being those of the cables.  A generator at another component that
becomes, at both ends, maps of the levels passing the saddle between them commutes with the map
forth.

## Main definitions

* `FoamCat.TangleMarking.ladderLevel`: the levels at a tuple of the other components.
* `FoamCat.TangleMarking.ladderSaddle`: the saddle from the level of all caps to the straight one.

* `FoamCat.TangleMarking.slideLevels`: the levels from the identifications of the ends.

## Main results

* `FoamCat.TangleMarking.isCutShift_insertNth`: their shifts are those of the cables.
* `FoamCat.TangleMarking.fwdMap_slideLevels`: their map forth.
* `FoamCat.TangleMarking.exists_bandFwd_of_levels`: a generator that passes the saddle commutes
  with the map forth.
* `FoamCat.TangleMarking.exists_bandSlides_of_squares`: **band slides from the squares**.
-/

open CategoryTheory CategoryTheory.Limits BarNatan Diagram.Layered

attribute [local instance] FoamCat.Indization.preadditive FoamCat.Indization.linear

noncomputable section

namespace FoamCat.TangleMarking

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {u v : List Bool}
  {T T' : FramedTangle (n + 1) u v} {i : Fin (n + 1)} {J : Option (Fin (n + 1))}
  {M : TangleMarking T} {M' : TangleMarking T'} {P₀ : ℕ}
  (hsite : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i → M.IsBandSite m i a P₀)
  (hwidth : ∀ m : Fin (n + 1) → ℕ, (M.siteLevel m i)[M.besidePlace i P₀]? = some (cableBase m J))
  {Φ Φ' : (Fin (n + 1) → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)}
  (e : ∀ t m, Φ.obj (powerTuple k t m) ≅ M.cableObj k t m)
  (e' : ∀ t m, Φ'.obj (powerTuple k t m) ≅ M'.cableObj k t m)

/-- **The level of `j` caps** at a tuple of the other components. -/
abbrev ladderLevel (t : Fin n → ℤ) (μ : Fin n → ℕ) (j : ℕ) (x : ℤ) (N : ℕ) :
    (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩ :=
  (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandLevel (hwidth (i.insertNth 0 μ)) k
    (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t)) 0 j x N


omit [CharZero k] in
/-- **The shifts of the levels are those of the cables** at every shift of the slid over
component. -/
theorem isCutShift_insertNth (t : Fin n → ℤ) (x : ℤ) :
    M.IsCutShift i (i.insertNth x t) (M.ladderShift i (i.insertNth 0 t))
      (M.ladderShift' i (i.insertNth 0 t)) (0 - x) := by
  have e₁ := M.ladderShift_update i (i.insertNth 0 t) x
  rw [Fin.update_insertNth] at e₁
  rw [← e₁.1, ← e₁.2]
  have := M.isCutShift_ladderShift i (i.insertNth x t)
  rwa [Fin.insertNth_apply_same] at this

/-- **The saddle out** of the level of all caps to the straight one. -/
abbrev ladderSaddle (t : Fin n → ℤ) (μ : Fin n → ℕ) (m N : ℕ)
    (hN : m + cableBase (i.insertNth 0 μ) J = N) :
    ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) (-(m : ℤ)) m ⟶
      ladderLevel (k := k) hsite hwidth t μ 0 (-(N : ℤ)) N :=
  (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandSaddle (hwidth _) k
    (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t))
    (show m + cableBase (i.insertNth 0 μ) J = N + 0 by omega) (cableBase (i.insertNth 0 μ) J) 0
    (0 - -(m : ℤ)) (0 - -(N : ℤ))

omit [CharZero k] in
/-- The classes of the levels read in the ind-completion, additively. -/
theorem indClasses_additive :
    (TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩ ⋙
      (Ind.yoneda : TangleHomotopyCategory k (u.length + v.length) ⥤ _)).Additive :=
  have hya := Indization.yoneda_additive (A := TangleHomotopyCategory k (u.length + v.length))
  ⟨fun {_ _ _ _} => (congrArg Ind.yoneda.map
    (TangleBicat.homClasses_additive ⟨u.length⟩ ⟨v.length⟩).map_add).trans hya.map_add⟩

omit [CharZero k] in
/-- The same linearly. -/
theorem indClasses_linear :
    Functor.Linear k (TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩ ⋙
      (Ind.yoneda : TangleHomotopyCategory k (u.length + v.length) ⥤ _)) :=
  have hyl := Indization.yoneda_linear (k := k)
    (A := TangleHomotopyCategory k (u.length + v.length))
  ⟨fun {_ _} f c => (congrArg Ind.yoneda.map
    ((TangleBicat.homClasses_linear ⟨u.length⟩ ⟨v.length⟩).map_smul f c)).trans
      (hyl.map_smul _ c)⟩

/-- **The levels between the cables** of the two diagrams. -/
def slideLevels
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
    (t : Fin n → ℤ) (μ : Fin n → ℕ) :
    BandLevels k (Ind (TangleHomotopyCategory k (u.length + v.length)))
      (indLine i Φ' t μ) (indLine i Φ t μ) (cableBase (i.insertNth 0 μ) J) :=
  haveI := indClasses_additive (k := k) (u := u) (v := v)
  haveI := indClasses_linear (k := k) (u := u) (v := v)
  (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).endLevels
    (hwidth _) k (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t)) 0
    (TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩ ⋙ Ind.yoneda)
    (F := indLine i Φ' t μ) (F' := indLine i Φ t μ)
    (fun x N => M.stageIso e i t μ (θ₀ t μ x N)) (fun x N => M'.stageIso e' i t μ (θ₁ t μ x N))
    (hbot t μ) (htop t μ)

omit [CharZero k] in
/-- **Their map forth** is the saddle out, read through the cables. -/
theorem fwdMap_slideLevels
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
    (t : Fin n → ℤ) (μ : Fin n → ℕ) (m : ℕ) :
    (slideLevels hsite hwidth e e' θ₀ θ₁ hbot htop t μ).fwdMap m =
      (M'.stageIso e' i t μ (θ₁ t μ (-(m : ℤ)) m)).inv ≫
        (TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩ ⋙ Ind.yoneda).map
          (ladderSaddle hsite hwidth t μ m _ rfl) ≫ (M.stageIso e i t μ (θ₀ t μ _ _)).hom :=
  haveI := indClasses_additive (k := k) (u := u) (v := v)
  haveI := indClasses_linear (k := k) (u := u) (v := v)
  (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).fwdMap_endLevels _ _ _ _ _ _ _ m

omit [CharZero k] in
/-- **A generator whose maps at the two ends pass the saddle commutes with the map forth.** -/
theorem exists_bandFwd_of_levels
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
    (θ₀ : ∀ t μ x N, M.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
      ladderLevel (k := k) hsite hwidth t μ 0 x N)
    (θ₁ : ∀ t μ x N, M'.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
      ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) x N)
    (L : ∀ t μ, BandLevels k (Ind (TangleHomotopyCategory k (u.length + v.length)))
        (indLine i Φ' t μ) (indLine i Φ t μ) (cableBase (i.insertNth 0 μ) J))
    (hL : ∀ t μ m, (L t μ).fwdMap m = (M'.stageIso e' i t μ (θ₁ t μ (-(m : ℤ)) m)).inv ≫
        (TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩ ⋙ Ind.yoneda).map
          (ladderSaddle hsite hwidth t μ m _ rfl) ≫ (M.stageIso e i t μ (θ₀ t μ _ _)).hom)
    (j : Fin n) (g : DottedTLGen) (t : Fin n → ℤ) (μ : Fin n → ℕ) (a b : ℕ)
    (hn : a + g.dom + b = μ j) (m N : ℕ) (hN : m + cableBase (i.insertNth 0 μ) J = N)
    (hN₁ : m + cableBase (i.insertNth 0 (Function.update μ j (a + g.cod + b))) J = N)
    (hmaps : let t₁ := Function.update t j (t j - g.degree)
      let μ₁ := Function.update μ j (a + g.cod + b)
      ∃ (Γ : ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) (-(m : ℤ)) m ⟶
          ladderLevel (k := k) hsite hwidth t₁ μ₁ (cableBase (i.insertNth 0 μ₁) J) (-(m : ℤ)) m)
        (Γ' : ladderLevel (k := k) hsite hwidth t μ 0 (-(N : ℤ)) N ⟶
          ladderLevel (k := k) hsite hwidth t₁ μ₁ 0 (-(N : ℤ)) N),
        (∀ f, M'.IsGenMap g (i.succAbove j) a (i.insertNth (-(m : ℤ)) t)
            (i.insertNth (-(m : ℤ)) t₁) (i.insertNth m μ) (i.insertNth m μ₁) f →
          ∃ c : kˣ, (g = .dot → c = 1) ∧
            f ≫ (θ₁ t₁ μ₁ _ m).hom = (c : k) • ((θ₁ t μ _ m).hom ≫ Γ)) ∧
        (∃ c : kˣ, (g = .dot → c = 1) ∧ Γ ≫ ladderSaddle hsite hwidth t₁ μ₁ m N hN₁ =
          (c : k) • (ladderSaddle hsite hwidth t μ m N hN ≫ Γ')) ∧
        ∀ f, M.IsGenMap g (i.succAbove j) a (i.insertNth (-(N : ℤ)) t)
            (i.insertNth (-(N : ℤ)) t₁) (i.insertNth N μ) (i.insertNth N μ₁) f →
          ∃ c : kˣ, (g = .dot → c = 1) ∧
            f ≫ (θ₀ t₁ μ₁ _ N).hom = (c : k) • ((θ₀ t μ _ N).hom ≫ Γ')) :
    ∃ c : kˣ, (g = .dot → c = 1) ∧
      ∀ {Z : Ind (TangleHomotopyCategory k (u.length + v.length))}
        (h : ∀ l, (indLine i Φ (Function.update t j (t j - g.degree))
          (Function.update μ j (a + g.cod + b))).obj (strandPower k l) ⟶ Z),
      Ind.yoneda.map (((insertPowers i Φ').obj (strandPower k m)).map
          ((otherPlaces _ i).map (tupleGen g t μ j a b hn)) ≫ bandFwd L _ _ m) ≫
          h (m + cableBase (i.insertNth 0 (Function.update μ j (a + g.cod + b))) J) =
        (c : k) • (Ind.yoneda.map (bandFwd L t μ m ≫
          ((insertPowers i Φ).obj (strandPower k (m + cableBase (i.insertNth 0 μ) J))).map
            ((otherPlaces _ i).map (tupleGen g t μ j a b hn))) ≫
              h (m + cableBase (i.insertNth 0 μ) J)) := by
  subst hN
  obtain ⟨Γ, Γ', htop, ⟨c₂, hc₂, hs⟩, hbot⟩ := hmaps
  obtain ⟨c₁, hc₁, h₁⟩ := M'.exists_otherStage e' i t μ he' g j a b hn (-(m : ℤ)) m _ _ Γ 1 htop
  obtain ⟨c₃, hc₃, h₃⟩ := M.exists_otherStage e i t μ he g j a b hn
    (-((m + cableBase (i.insertNth 0 μ) J : ℕ) : ℤ)) _ _ _ Γ' 1 hbot
  refine ⟨c₁ * c₂ * c₃⁻¹, fun hg => by rw [hc₁ hg, hc₂ hg, hc₃ hg]; simp, fun {Z} h => ?_⟩
  let t₁ := Function.update t j (t j - g.degree)
  let μ₁ := Function.update μ j (a + g.cod + b)
  let G := TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩ ⋙ Ind.yoneda
  have key : ∀ (N : ℕ) (hN : m + cableBase (i.insertNth 0 μ₁) J = N), (L t₁ μ₁).fwdMap m =
      (M'.stageIso e' i t₁ μ₁ (θ₁ t₁ μ₁ (-(m : ℤ)) m)).inv ≫
        G.map (ladderSaddle hsite hwidth t₁ μ₁ m N hN) ≫
          (M.stageIso e i t₁ μ₁ (θ₀ t₁ μ₁ (-(N : ℤ)) N)).hom ≫
            eqToHom (by rw [hN]) := by
    rintro _ rfl
    rw [eqToHom_refl, Category.comp_id]
    exact hL t₁ μ₁ m
  have hyl := Indization.yoneda_linear (k := k)
    (A := TangleHomotopyCategory k (u.length + v.length))
  have hs' := (congrArg G.map hs).trans ((congrArg Ind.yoneda.map
    ((TangleBicat.homClasses_linear (k := k) ⟨u.length⟩ ⟨v.length⟩).map_smul
      (ladderSaddle hsite hwidth t μ m _ rfl ≫ Γ') (c₂ : k))).trans (hyl.map_smul _ _))
  rw [Functor.map_comp] at hs'
  exact exists_bandFwd_of_squares L _ (Nat.add_left_cancel hN₁) m _ _ _ _ (hL t μ m) (key _ hN₁)
    h₁
    (hs'.trans (congrArg ((c₂ : k) • ·) (G.map_comp _ _))) h₃ h

/-- **Band slides from the squares**: for levels whose map forth is the saddle out read through
the cables, the generators at the components off the bundles through squares at both ends and the
saddle, those at the slid component given. -/
theorem exists_bandSlides_of_squares
    (hΦ : LinearInEach Φ) (hΦ' : LinearInEach Φ')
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
    (θ₀ : ∀ t μ x N, M.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
      ladderLevel (k := k) hsite hwidth t μ 0 x N)
    (θ₁ : ∀ t μ x N, M'.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
      ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) x N)
    (L : ∀ t μ, BandLevels k (Ind (TangleHomotopyCategory k (u.length + v.length)))
        (indLine i Φ' t μ) (indLine i Φ t μ) (cableBase (i.insertNth 0 μ) J))
    (hL : ∀ t μ m, (L t μ).fwdMap m = (M'.stageIso e' i t μ (θ₁ t μ (-(m : ℤ)) m)).inv ≫
        (TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩ ⋙ Ind.yoneda).map
          (ladderSaddle hsite hwidth t μ m _ rfl) ≫ (M.stageIso e i t μ (θ₀ t μ _ _)).hom)
    (hother : ∀ (j : Fin n), some (i.succAbove j) ≠ J → ∀ (g : DottedTLGen) (t : Fin n → ℤ)
      (μ : Fin n → ℕ) (a b : ℕ), a + g.dom + b = μ j →
      let t₁ := Function.update t j (t j - g.degree)
      let μ₁ := Function.update μ j (a + g.cod + b)
      ∀ (m N : ℕ) (hN : m + cableBase (i.insertNth 0 μ) J = N)
        (hN₁ : m + cableBase (i.insertNth 0 μ₁) J = N),
      ∃ (Γ : ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) (-(m : ℤ)) m ⟶
          ladderLevel (k := k) hsite hwidth t₁ μ₁ (cableBase (i.insertNth 0 μ₁) J) (-(m : ℤ)) m)
        (Γ' : ladderLevel (k := k) hsite hwidth t μ 0 (-(N : ℤ)) N ⟶
          ladderLevel (k := k) hsite hwidth t₁ μ₁ 0 (-(N : ℤ)) N),
        (∀ f, M'.IsGenMap g (i.succAbove j) a (i.insertNth (-(m : ℤ)) t)
            (i.insertNth (-(m : ℤ)) t₁) (i.insertNth m μ) (i.insertNth m μ₁) f →
          ∃ c : kˣ, (g = .dot → c = 1) ∧
            f ≫ (θ₁ t₁ μ₁ _ m).hom = (c : k) • ((θ₁ t μ _ m).hom ≫ Γ)) ∧
        (∃ c : kˣ, (g = .dot → c = 1) ∧ Γ ≫ ladderSaddle hsite hwidth t₁ μ₁ m N hN₁ =
          (c : k) • (ladderSaddle hsite hwidth t μ m N hN ≫ Γ')) ∧
        ∀ f, M.IsGenMap g (i.succAbove j) a (i.insertNth (-(N : ℤ)) t)
            (i.insertNth (-(N : ℤ)) t₁) (i.insertNth N μ) (i.insertNth N μ₁) f →
          ∃ c : kˣ, (g = .dot → c = 1) ∧
            f ≫ (θ₀ t₁ μ₁ _ N).hom = (c : k) • ((θ₀ t μ _ N).hom ≫ Γ'))
    (hslid : ∀ (j : Fin n), some (i.succAbove j) = J → ∀ (g : DottedTLGen) (t : Fin n → ℤ)
      (μ : Fin n → ℕ) (a b : ℕ) (hn : a + g.dom + b = μ j) (m : ℕ), ∃ c : kˣ, (g = .dot → c = 1) ∧
      ∀ {Z : Ind (TangleHomotopyCategory k (u.length + v.length))}
        (h : ∀ l, (indLine i Φ (Function.update t j (t j - g.degree))
          (Function.update μ j (a + g.cod + b))).obj (strandPower k l) ⟶ Z),
        IsStepCocone (indLine i Φ (Function.update t j (t j - g.degree))
          (Function.update μ j (a + g.cod + b))) h →
      Ind.yoneda.map (((insertPowers i Φ').obj (strandPower k m)).map
          ((otherPlaces _ i).map (tupleGen g t μ j a b hn)) ≫ bandFwd L _ _ m) ≫
          h (m + cableBase (i.insertNth 0 (Function.update μ j (a + g.cod + b))) J) =
        (c : k) • (Ind.yoneda.map (bandFwd L t μ m ≫
          ((insertPowers i Φ).obj (strandPower k (m + cableBase (i.insertNth 0 μ) J))).map
            ((otherPlaces _ i).map (tupleGen g t μ j a b hn))) ≫
              h (m + cableBase (i.insertNth 0 μ) J))) :
    Nonempty (BandSlides i Φ' Φ fun μ => cableBase (i.insertNth 0 μ) J) := by
  refine exists_bandSlides hΦ' hΦ L (fun _ _ _ => 1) fun g t μ j a b hn m => ?_
  by_cases hJ : some (i.succAbove j) = J
  · obtain ⟨c, hc, h⟩ := hslid j hJ g t μ a b hn m
    exact ⟨c, hc, fun {Z} h' hh => h h' hh⟩
  have hw : cableBase (i.insertNth 0 (Function.update μ j (a + g.cod + b))) J =
      cableBase (i.insertNth 0 μ) J := by
    rcases J with _ | c
    · rfl
    rcases Fin.eq_self_or_eq_succAbove i c with rfl | ⟨l, rfl⟩
    · simp [cableBase]
    · have : l ≠ j := fun e => hJ (e ▸ rfl)
      simp [cableBase, this]
  obtain ⟨c, hc, h⟩ := exists_bandFwd_of_levels hsite hwidth e e' he he' θ₀ θ₁ L hL j g t μ a b hn
    m _ rfl (by rw [hw]) (hother j hJ g t μ a b hn m _ rfl (by rw [hw]))
  exact ⟨c, hc, fun {Z} h' _ => h h'⟩

end FoamCat.TangleMarking

end
