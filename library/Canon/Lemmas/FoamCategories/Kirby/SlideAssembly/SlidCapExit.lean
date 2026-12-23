/-
A cap at the slid component passes the map forth, from maps of the levels.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidExit
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidCapChain
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidAlgebra

/-!
# The cap at the slid component on the levels

A cap at the component beside the mark makes the band two narrower.  Its square with the map
forth follows from that of the fingers, so from steps that pass the saddles back one at a time:
maps between the levels of the two bands that end, without a band, in the cap of one component and,
with all caps, in the cap of the band sum.

## Main definitions

* `FoamCat.TangleMarking.ladderGen`, `FoamCat.TangleMarking.ladderBack`,
  `FoamCat.TangleMarking.ladderDown`: the maps of the levels at a tuple.

## Main results

* `FoamCat.TangleMarking.exists_slidCap_bandFwd`: **the cap passes the map forth**.
-/

open CategoryTheory CategoryTheory.Limits BarNatan Diagram.Layered

attribute [local instance] FoamCat.Indization.preadditive FoamCat.Indization.linear

noncomputable section

universe v' u'

namespace FoamCat

open ShiftedDottedTL (degree_cap)

namespace BandLevels

variable {k : Type} [Field k] [CharZero k] {E : Type u'} [Category.{v'} E] [Preadditive E]
  [Linear k E] {F F' F₁ F₁' : ShiftedDottedTL k ⥤ E} {W w p : ℕ} [F₁.Additive] [F₁.Linear k]

/-- The steps give natural fingers also if only the width of the wide band is known to be two
more. -/
theorem exists_bwdMap_cap_of_width (L : BandLevels k E F F' W) (hW : W = w + 2)
    (L₁ : BandLevels k E F₁ F₁' w) (K : ∀ (j : ℕ) (t : ℤ) (n : ℕ), L.X j t n ⟶ L₁.X j t n)
    (M : ∀ (j : ℕ) {t s : ℤ} {n n' : ℕ}, t - s = 1 → n' + 1 = n →
      (L.X (j + 1) t n ⟶ L₁.X j s n'))
    (G : ∀ (j : ℕ) (t : ℤ) (a b : ℕ) {n m : ℕ}, a + DottedTLGen.cap.dom + b = n →
      a + DottedTLGen.cap.cod + b = m → (L.X j t n ⟶ L.X j t m))
    (hG : ∀ (t : ℤ) {a b n m : ℕ} (hn : a + DottedTLGen.cap.dom + b = n)
      (hm : a + DottedTLGen.cap.cod + b = m),
      ∃ c : kˣ, G 0 t a b hn hm = (c : k) • L.gen 0 .cap a b hn hm (degree_cap t))
    (hcap : ∀ j < p, ∀ {t s : ℤ} {n n' m m' : ℕ} (a b : ℕ) (ht : t - s = 1)
      (hn₁ : n + 1 = n') (hm₁ : m + 1 = m') (hn : a + DottedTLGen.cap.dom + b = n)
      (hm : a + DottedTLGen.cap.cod + b = m) (hn' : a + 1 + DottedTLGen.cap.dom + b = n')
      (hm' : a + 1 + DottedTLGen.cap.cod + b = m'),
      ∃ c : kˣ, L.back j ht hn₁ ≫ G (j + 1) s a b hn hm =
        (c : k) • (G j t (a + 1) b hn' hm' ≫ L.back j ht hm₁))
    (hK : ∀ j < p, ∀ {t s : ℤ} {n n' : ℕ} (ht : t - s = 1) (hn : n + 1 = n'),
      ∃ c : kˣ, L.back j ht hn ≫ K (j + 1) s n = (c : k) • (K j t n' ≫ L₁.back j ht hn))
    (hMp : ∀ {t s : ℤ} {n n₁ n' b : ℕ} (ht : t - s = 1) (hn : n' + 1 = n) (hn₁ : n + 1 = n₁)
      (h₁ : 0 + DottedTLGen.cap.dom + b = n₁) (h₂ : 0 + DottedTLGen.cap.cod + b = n'),
      ∃ c : kˣ, M p ht hn =
        (c : k) • (L.down p ht hn₁ ≫ G p s 0 b h₁ h₂ ≫ K p s n'))
    (hM : ∀ j, p ≤ j → j < w → ∀ {t t₁ s : ℤ} {n m m' : ℕ} (ht : t - t₁ = 1) (hs : t₁ - s = 1)
      (hn : m + 1 = n) (hm : m' + 1 = m),
      ∃ c : kˣ, L.back (j + 1) ht hn ≫ M (j + 1) hs hm = (c : k) • (M j ht hn ≫ L₁.back j hs hm))
    (hmir : L₁.mirror = L.mirror) (τ : F ⟶ F₁) (τ' : F' ⟶ F₁') (hp : p ≤ w)
    (hK₀ : ∀ t n, ∃ c : kˣ, K 0 t n =
      (c : k) • ((L.bot t n).hom ≫ τ'.app (ShiftedDottedTL.obj k t n) ≫ (L₁.bot t n).inv))
    (htop : ∀ {t s : ℤ} {n N : ℕ} (ht : t - s = 1) (hn : n + 1 = N) (e : w + 1 + 1 = W),
      ∃ c : kˣ, L.back (w + 1) ht hn ≫ eqToHom (congrArg (fun q => L.X q s n) e) ≫
          (L.top s n).hom ≫ τ.app (ShiftedDottedTL.obj k s n) =
        (c : k) • (M w ht hn ≫ (L₁.top s n).hom)) (l : ℕ) :
    ∃ c : kˣ, ∀ {Z : E} {h : ∀ n, F₁.obj (strandPower k n) ⟶ Z}, IsStepCocone F₁ h →
      τ'.app (strandPower k l) ≫ L₁.bwdMap l ≫ h (l + w) =
        (c : k) • (L.bwdMap l ≫ τ.app (strandPower k (l + W)) ≫ h (l + W)) := by
  subst hW
  refine L.exists_bwdMap_cap_of_steps L₁ K M G hG hcap hK hMp hM hmir τ τ' hp hK₀
    (fun {t s n N} ht hn => ?_) l
  obtain ⟨c, hc⟩ := htop (t := t) (s := s) (n := n) (N := N) ht hn rfl
  exact ⟨c, by simpa using hc⟩

variable {A A' B B' X X' Y : E}

omit [CharZero k] in
/-- Maps that agree before the inverse of an identification agree through it. -/
theorem comp_hom_of_comp_inv (θ' : A' ≅ X') (R : Y ⟶ B) (s : B ⟶ X) (t : X ⟶ A) (f : A ⟶ A')
    (c : k) {S : Y ⟶ X'} (h : R ≫ s ≫ t ≫ f = c • (S ≫ θ'.inv)) :
    R ≫ s ≫ t ≫ f ≫ θ'.hom = c • S := by
  simpa using congrArg (· ≫ θ'.hom) h

omit [CharZero k] in
/-- A square at the inverses of two identifications after two maps, read at the identifications. -/
theorem top_of_inv (η : X ≅ A) (η' : X' ≅ A') (τ : A ⟶ A') (Γ : X ⟶ X') (R : Y ⟶ B)
    (s : B ⟶ X) (c₁ c : kˣ) {S : Y ⟶ X'} (h : τ ≫ η'.inv = (c₁ : k) • (η.inv ≫ Γ))
    (hR : R ≫ s ≫ Γ = (c : k) • S) :
    R ≫ s ≫ η.hom ≫ τ = ((c₁ * c : kˣ) : k) • (S ≫ η'.hom) := by
  have h' : η.hom ≫ τ = (c₁ : k) • (Γ ≫ η'.hom) := by
    simpa using congrArg (fun x => η.hom ≫ x ≫ η'.hom) h
  rw [h', Linear.comp_smul, Linear.comp_smul, reassoc_of% hR, Linear.smul_comp, smul_smul,
    Units.val_mul]

omit [CharZero k] in
/-- A square at the inverses of two identifications, read between them. -/
theorem smul_of_inv (η : X ≅ A) (η' : X' ≅ A') (τ : A ⟶ A') (Γ : X ⟶ X') (c c₁ : kˣ)
    (h : τ ≫ η'.inv = (c₁ : k) • (η.inv ≫ Γ)) :
    (c : k) • Γ = ((c * c₁⁻¹ : kˣ) : k) • (η.hom ≫ τ ≫ η'.inv) := by
  rw [h, Linear.comp_smul, Iso.hom_inv_id_assoc, smul_smul, ← Units.val_mul,
    inv_mul_cancel_right]

end BandLevels

namespace TangleMarking

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {u v : List Bool}
  {T T' : FramedTangle (n + 1) u v} {i : Fin (n + 1)} {J : Option (Fin (n + 1))}
  {M : TangleMarking T} {M' : TangleMarking T'} {P₀ : ℕ}
  (hsite : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i → M.IsBandSite m i a P₀)
  (hwidth : ∀ m : Fin (n + 1) → ℕ, (M.siteLevel m i)[M.besidePlace i P₀]? = some (cableBase m J))

/-- **The generators** at the levels of a tuple. -/
abbrev ladderGen (t : Fin n → ℤ) (μ : Fin n → ℕ) (q : ℕ) {x y : ℤ} {N N' : ℕ} (g : DottedTLGen)
    (a b : ℕ) (hn : a + g.dom + b = N) (hm : a + g.cod + b = N') (hd : g.degree = x - y) :
    ladderLevel (k := k) hsite hwidth t μ q x N ⟶
      ladderLevel (k := k) hsite hwidth t μ q y N' :=
  (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).levelGen (hwidth _) k
    (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t)) 0 q g a b hn hm hd

/-- **The saddle back** to the next level of a tuple. -/
abbrev ladderBack (t : Fin n → ℤ) (μ : Fin n → ℕ) (q : ℕ) {x y : ℤ} {N N' : ℕ} (hx : x - y = 1)
    (hN : N + 1 = N') :
    ladderLevel (k := k) hsite hwidth t μ q x N' ⟶
      ladderLevel (k := k) hsite hwidth t μ (q + 1) y N :=
  (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).levelBack (hwidth _) k
    (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t)) 0 q hx hN

/-- **The saddle out** to the level before at a tuple. -/
abbrev ladderDown (t : Fin n → ℤ) (μ : Fin n → ℕ) (q : ℕ) {x y : ℤ} {N N' : ℕ} (hx : x - y = 1)
    (hN : N + 1 = N') :
    ladderLevel (k := k) hsite hwidth t μ (q + 1) x N ⟶
      ladderLevel (k := k) hsite hwidth t μ q y N' :=
  (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)).levelDown (hwidth _) k
    (M.ladderShift i (i.insertNth 0 t)) (M.ladderShift' i (i.insertNth 0 t)) 0 q hx hN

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

/-- **A cap at the slid component passes the map forth**, from the steps on the levels. -/
theorem exists_slidCap_bandFwd (hΦ : LinearInEach Φ) (hΦ' : LinearInEach Φ')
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
    (hn : a + DottedTLGen.cap.dom + b = μ j) (m : ℕ) :
    let t₁ := Function.update t j (t j - DottedTLGen.cap.degree)
    let μ₁ := Function.update μ j (a + DottedTLGen.cap.cod + b)
    let w := cableBase (i.insertNth 0 μ₁) J
    ∀ (p : ℕ) (_ : p ≤ w)
      (K : ∀ (q : ℕ) (x : ℤ) (N : ℕ), ladderLevel (k := k) hsite hwidth t μ q x N ⟶
        ladderLevel (k := k) hsite hwidth t₁ μ₁ q x N)
      (S : ∀ (q : ℕ) {x y : ℤ} {N N' : ℕ}, x - y = 1 → N' + 1 = N →
        (ladderLevel (k := k) hsite hwidth t μ (q + 1) x N ⟶
          ladderLevel (k := k) hsite hwidth t₁ μ₁ q y N'))
      (C : ∀ (q : ℕ) (x : ℤ) (a' b' : ℕ) {N N' : ℕ}, a' + DottedTLGen.cap.dom + b' = N →
        a' + DottedTLGen.cap.cod + b' = N' →
        (ladderLevel (k := k) hsite hwidth t μ q x N ⟶
          ladderLevel (k := k) hsite hwidth t μ q x N')),
    (∀ (x : ℤ) {a' b' N N' : ℕ} (h₁ : a' + DottedTLGen.cap.dom + b' = N)
      (h₂ : a' + DottedTLGen.cap.cod + b' = N'),
      ∃ c : kˣ, C 0 x a' b' h₁ h₂ =
        (c : k) • ladderGen (k := k) hsite hwidth t μ 0 .cap a' b' h₁ h₂ (degree_cap x)) →
    (∀ q < p, ∀ {x y : ℤ} {N N' l l' : ℕ} (a' b' : ℕ) (hx : x - y = 1) (hN : N + 1 = N')
      (hl : l + 1 = l') (h₁ : a' + DottedTLGen.cap.dom + b' = N)
      (h₂ : a' + DottedTLGen.cap.cod + b' = l) (h₁' : a' + 1 + DottedTLGen.cap.dom + b' = N')
      (h₂' : a' + 1 + DottedTLGen.cap.cod + b' = l'),
      ∃ c : kˣ, ladderBack (k := k) hsite hwidth t μ q hx hN ≫
          C (q + 1) y a' b' h₁ h₂ =
        (c : k) • (C q x (a' + 1) b' h₁' h₂' ≫
          ladderBack (k := k) hsite hwidth t μ q hx hl)) →
    (∀ q < p, ∀ {x y : ℤ} {N N' : ℕ} (hx : x - y = 1) (hN : N + 1 = N'),
      ∃ c : kˣ, ladderBack (k := k) hsite hwidth t μ q hx hN ≫ K (q + 1) y N =
        (c : k) • (K q x N' ≫ ladderBack (k := k) hsite hwidth t₁ μ₁ q hx hN)) →
    (∀ {x y : ℤ} {N N₁ N' b' : ℕ} (hx : x - y = 1) (hN : N' + 1 = N) (hN₁ : N + 1 = N₁)
      (h₁ : 0 + DottedTLGen.cap.dom + b' = N₁) (h₂ : 0 + DottedTLGen.cap.cod + b' = N'),
      ∃ c : kˣ, S p hx hN = (c : k) • (ladderDown (k := k) hsite hwidth t μ p hx hN₁ ≫
        C p y 0 b' h₁ h₂ ≫ K p y N')) →
    (∀ q, p ≤ q → q < w → ∀ {x x₁ y : ℤ} {N l l' : ℕ} (hx : x - x₁ = 1) (hy : x₁ - y = 1)
      (hN : l + 1 = N) (hl : l' + 1 = l),
      ∃ c : kˣ, ladderBack (k := k) hsite hwidth t μ (q + 1) hx hN ≫ S (q + 1) hy hl =
        (c : k) • (S q hx hN ≫ ladderBack (k := k) hsite hwidth t₁ μ₁ q hy hl)) →
    (∀ (x : ℤ) (N : ℕ) f, M.IsGenMap DottedTLGen.cap (i.succAbove j) a (i.insertNth x t)
        (i.insertNth x t₁) (i.insertNth N μ) (i.insertNth N μ₁) f →
      ∃ c : kˣ, K 0 x N = (c : k) • ((θ₀ t μ x N).inv ≫ f ≫ (θ₀ t₁ μ₁ x N).hom)) →
    (∀ {x y : ℤ} {N N' : ℕ} (hx : x - y = 1) (hN : N + 1 = N')
      (hw : w + 1 + 1 = cableBase (i.insertNth 0 μ) J) f,
      M'.IsGenMap DottedTLGen.cap (i.succAbove j) a (i.insertNth y t)
        (i.insertNth y t₁) (i.insertNth N μ) (i.insertNth N μ₁) f →
      ∃ c : kˣ, ladderBack (k := k) hsite hwidth t μ (w + 1) hx hN ≫
          eqToHom (congrArg (fun q => ladderLevel (k := k) hsite hwidth t μ q y N) hw) ≫
          (θ₁ t μ y N).inv ≫ f =
        (c : k) • (S w hx hN ≫ (θ₁ t₁ μ₁ y N).inv)) →
    ∃ c : kˣ, (DottedTLGen.cap = DottedTLGen.dot → c = 1) ∧
      ∀ {Z : Ind (TangleHomotopyCategory k (u.length + v.length))}
        (h : ∀ l, (indLine i Φ t₁ μ₁).obj (strandPower k l) ⟶ Z),
      IsStepCocone (indLine i Φ t₁ μ₁) h →
      Ind.yoneda.map (((insertPowers i Φ').obj (strandPower k m)).map
          ((otherPlaces _ i).map (tupleGen DottedTLGen.cap t μ j a b hn)) ≫
          bandFwd (slideLevels hsite hwidth e e' θ₀ θ₁ hbot htop) t₁ μ₁ m) ≫
          h (m + w) =
        (c : k) • (Ind.yoneda.map (bandFwd (slideLevels hsite hwidth e e' θ₀ θ₁ hbot htop) t μ m ≫
          ((insertPowers i Φ).obj (strandPower k (m + cableBase (i.insertNth 0 μ) J))).map
            ((otherPlaces _ i).map (tupleGen DottedTLGen.cap t μ j a b hn))) ≫
              h (m + cableBase (i.insertNth 0 μ) J)) := by
  intro t₁ μ₁ w p hp K S C hC hcap hK hMp hM hK₀ hT
  have hw : cableBase (i.insertNth 0 μ) J = w + 2 := by
    simp only [DottedTLGen.dom] at hn
    simp only [w, μ₁, cableBase_insertNth_slid hJ, Function.update_self, DottedTLGen.cod]
    omega
  have := indClasses_additive (k := k) (u := u) (v := v)
  let G := TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩ ⋙ Ind.yoneda
  have : G.Linear k := indClasses_linear (k := k) (u := u) (v := v)
  obtain ⟨_, _⟩ := indLine_additive_linear (i := i) hΦ' t₁ μ₁
  have map₂ : ∀ {A B B' C : (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩} {f : A ⟶ B} {g : B ⟶ C}
      {f' : A ⟶ B'} {g' : B' ⟶ C} {c : k}, f ≫ g = c • (f' ≫ g') →
      G.map f ≫ G.map g = c • (G.map f' ≫ G.map g') := fun h =>
    (G.map_comp _ _).symm.trans ((congrArg G.map h).trans
      ((G.map_smul _ _).trans (congrArg (_ • ·) (G.map_comp _ _))))
  let L := slideLevels hsite hwidth e e' θ₀ θ₁ hbot htop t μ
  let L₁ := slideLevels hsite hwidth e e' θ₀ θ₁ hbot htop t₁ μ₁
  let gm := (otherPlaces (ShiftedDottedTL k) i).map (tupleGen DottedTLGen.cap t μ j a b hn)
  refine (exists_bandFwd_natural hΦ' hΦ (slideLevels hsite hwidth e e' θ₀ θ₁ hbot htop) gm
    (fun l => L.exists_bwdMap_cap_of_width hw L₁ (fun q x N => G.map (K q x N))
      (fun q {x y N N'} hx hN => G.map (S q hx hN))
      (fun q x a' b' {N N'} h₁ h₂ => G.map (C q x a' b' h₁ h₂)) ?_ ?_ ?_ ?_ ?_
      ((show L₁.mirror = M.isMirrored i P₀ from rfl).trans
        (show M.isMirrored i P₀ = L.mirror from rfl))
      (Functor.whiskerRight ((insertPowers i Φ').flip.map gm) Ind.yoneda)
      (Functor.whiskerRight ((insertPowers i Φ).flip.map gm) Ind.yoneda) hp ?_ ?_ l) m).elim
    fun c hc => ⟨c, fun hg => (nomatch hg), fun {Z} h hh => hc hh⟩
  · intro x a' b' N N' h₁ h₂
    obtain ⟨c, hc⟩ := hC x h₁ h₂
    exact ⟨c, (congrArg G.map hc).trans (G.map_smul _ _)⟩
  · intro q hq x y N N' l' l'' a' b' hx hN hl h₁ h₂ h₁' h₂'
    obtain ⟨c, hc⟩ := hcap q hq a' b' hx hN hl h₁ h₂ h₁' h₂'
    exact ⟨c, map₂ hc⟩
  · intro q hq x y N N' hx hN
    obtain ⟨c, hc⟩ := hK q hq hx hN
    exact ⟨c, map₂ hc⟩
  · intro x y N N₁ N' b' hx hN hN₁ h₁ h₂
    obtain ⟨c, hc⟩ := hMp hx hN hN₁ h₁ h₂
    refine ⟨c, (congrArg G.map hc).trans ((G.map_smul _ _).trans (congrArg (_ • ·) ?_))⟩
    exact (G.map_comp _ _).trans (congrArg (_ ≫ ·) (G.map_comp _ _))
  · intro q hq hq' x x₁ y N l' l'' hx hy hN hl
    obtain ⟨c, hc⟩ := hM q hq hq' hx hy hN hl
    exact ⟨c, map₂ hc⟩
  · intro x N
    obtain ⟨hn', hm', hd', ho'⟩ := genPlace_insertNth (i := i) (t := t) .cap a b hn x N
    obtain ⟨f, hf⟩ := M.exists_isGenMap (k := k) DottedTLGen.cap hn' hm' hd' ho'
    obtain ⟨c₃, -, h₃⟩ := M.exists_otherStage e i t μ he .cap j a b hn x N
      (θ₀ t μ x N) (θ₀ t₁ μ₁ x N) ((θ₀ t μ x N).inv ≫ f ≫ (θ₀ t₁ μ₁ x N).hom) 1 fun φ hφ => by
        obtain ⟨c, hc, rfl⟩ := M.exists_unit_of_isGenMap _ hn' hm' hd' ho' hφ hf
        exact ⟨c, hc, smul_comp_conj (θ₀ t μ x N) (θ₀ t₁ μ₁ x N) f (c : k)⟩
    obtain ⟨c, hc⟩ := hK₀ x N f hf
    have e₃ : (Functor.whiskerRight ((insertPowers i Φ).flip.map gm) Ind.yoneda).app
        (ShiftedDottedTL.obj k x N) ≫ (L₁.bot x N).inv =
        (c₃ : k) • ((L.bot x N).inv ≫
          G.map ((θ₀ t μ x N).inv ≫ f ≫ (θ₀ t₁ μ₁ x N).hom)) := h₃
    refine ⟨c * c₃⁻¹, (congrArg G.map hc).trans ((G.map_smul _ _).trans ?_)⟩
    exact BandLevels.smul_of_inv (L.bot x N) (L₁.bot x N) _ _ c c₃ e₃
  · intro x y N N' hx hN hw'
    obtain ⟨hn', hm', hd', ho'⟩ := genPlace_insertNth (i := i) (t := t) .cap a b hn y N
    obtain ⟨f, hf⟩ := M'.exists_isGenMap (k := k) DottedTLGen.cap hn' hm' hd' ho'
    obtain ⟨c₁, -, h₁⟩ := M'.exists_otherStage e' i t μ he' .cap j a b hn y N
      (θ₁ t μ y N) (θ₁ t₁ μ₁ y N) ((θ₁ t μ y N).inv ≫ f ≫ (θ₁ t₁ μ₁ y N).hom) 1 fun φ hφ => by
        obtain ⟨c, hc, rfl⟩ := M'.exists_unit_of_isGenMap _ hn' hm' hd' ho' hφ hf
        exact ⟨c, hc, smul_comp_conj (θ₁ t μ y N) (θ₁ t₁ μ₁ y N) f (c : k)⟩
    obtain ⟨c, hc⟩ := hT hx hN hw' f hf
    have e₁ : (Functor.whiskerRight ((insertPowers i Φ').flip.map gm) Ind.yoneda).app
        (ShiftedDottedTL.obj k y N) ≫ (L₁.top y N).inv =
        (c₁ : k) • ((L.top y N).inv ≫
          G.map ((θ₁ t μ y N).inv ≫ f ≫ (θ₁ t₁ μ₁ y N).hom)) := h₁
    have hb : L.back (w + 1) hx hN ≫ eqToHom (congrArg (fun q => L.X q y N) hw') ≫
        G.map ((θ₁ t μ y N).inv ≫ f ≫ (θ₁ t₁ μ₁ y N).hom) = (c : k) • G.map (S w hx hN) := by
      refine (congrArg (_ ≫ ·) (congrArg (· ≫ _) (eqToHom_map G
        (congrArg (fun q => ladderLevel (k := k) hsite hwidth t μ q y N) hw')).symm)).trans ?_
      refine (congrArg (_ ≫ ·) (G.map_comp _ _).symm).trans ((G.map_comp _ _).symm.trans ?_)
      exact (congrArg G.map (BandLevels.comp_hom_of_comp_inv (θ₁ t₁ μ₁ y N) _ _ _ _ (c : k)
        hc)).trans (G.map_smul _ _)
    refine ⟨c₁ * c, ?_⟩
    exact BandLevels.top_of_inv (L.top y N) (L₁.top y N) _ _ _ _ c₁ c e₁ hb

end TangleMarking

end FoamCat

end
