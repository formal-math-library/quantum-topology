/-
The cap of the component slid over, from the diagrams with it run the other way.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidCap
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidCapFlip

/-!
# The cap of the slid component from the reversed diagrams

The maps of the levels for a cap at the component beside the mark may be those of the diagram with
the component slid over run the other way, read at the same cables.  So where, through the same
identifications, the cap of the band sum is the ring of the band sum closed there, the cap passes
the map forth here.

## Main results

* `FoamCat.TangleMarking.exists_slidCap_of_top_reverse`: **the cap passes the map forth from the
  reversed diagrams**.
-/

open CategoryTheory CategoryTheory.Limits BarNatan Diagram.Layered

attribute [local instance] FoamCat.Indization.preadditive FoamCat.Indization.linear

noncomputable section

namespace FoamCat.TangleMarking

open ShiftedDottedTL (degree_cap)

section Site

variable {k : Type} [Field k] [CharZero k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {M : TangleMarking T} {m m' : Fin r → ℕ} {i c : Fin r} {a₀ a₀' a₁ a₁' P₀ w w' p : ℕ}
  (h : M.IsBandSite m i a₀ P₀) (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w)
  (hr : (M.reverseComponent i).IsBandSite m i a₀' P₀)
  (hwr : ((M.reverseComponent i).siteLevel m i)[(M.reverseComponent i).besidePlace i P₀]? = some w)
  (hc : M.point c = ((M.point i).1, M.besidePlace i P₀)) (hci : c ≠ i) (hmc : m c = w)
  (ew : w' = w + 2) (hm' : m' = Function.update m c w') (h₁ : M.IsBandSite m' i a₁ P₀)
  (hw₁ : (M.siteLevel m' i)[M.besidePlace i P₀]? = some w')
  (hr₁ : (M.reverseComponent i).IsBandSite m' i a₁' P₀)
  (hwr₁ : ((M.reverseComponent i).siteLevel m' i)[(M.reverseComponent i).besidePlace i P₀]? =
    some w') {q q' qr qr' : ℕ → ℤ}

include h hw hr hwr hc hci hmc ew hm' h₁ hw₁ hr₁ hwr₁

/-- **The squares of a cap at the slid component from the reversed diagram**: those squares, with
the caps at the free parallels read there, and at all caps any maps that are the rings of the band
sums closed there. -/
theorem IsBandSite.exists_slidCapSquares_reverse (eq : qr = q) (eq' : qr' = q') (hpw : p ≤ w)
    (g₀ : ℤ) (hcut : ∀ x : ℤ, ∃ τ, M.IsCutShift i τ q q' (g₀ - x))
    {X X' : ℤ → ℕ → ((⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩)}
    (θ : ∀ y N, h₁.bandLevel hw₁ k q q' g₀ w' y N ⟶ X y N)
    (θ' : ∀ y N, h.bandLevel hw k q q' g₀ w y N ⟶ X' y N)
    (P : ∀ y N, (X y N ⟶ X' y N) → Prop)
    (hring : ∀ y N f, P y N f →
      ∀ (hw₂ : ((M.reverseComponent i).siteLevel m' i)[(M.reverseComponent i).besidePlace i P₀]? =
          some (w + 2))
        (e : h₁.bandLevel hw₁ k q q' g₀ w' y N =
          hr₁.bandArrow hw₂ k qr qr' (N + w + 2) (w + 2) (g₀ - y))
        (e' : hr.bandLevel hwr k qr qr' g₀ w y N = h.bandLevel hw k q q' g₀ w y N),
      ∃ F, hr.IsBandSumRingDeath k hwr hr₁ hw₂ (c := c) qr qr' p (N + w) F ∧
        EqUpToUnit k (eqToHom e.symm ≫ θ y N ≫ f) (F ≫ eqToHom e' ≫ θ' y N)) :
    ∃ (K : ∀ (j : ℕ) (t : ℤ) (n : ℕ),
        h₁.bandLevel hw₁ k q q' g₀ j t n ⟶ h.bandLevel hw k q q' g₀ j t n)
      (S : ∀ (j : ℕ) {t s : ℤ} {n n' : ℕ}, t - s = 1 → n' + 1 = n →
        (h₁.bandLevel hw₁ k q q' g₀ (j + 1) t n ⟶ h.bandLevel hw k q q' g₀ j s n'))
      (G : ∀ (j : ℕ) (t : ℤ) (a b : ℕ) {n l : ℕ}, a + DottedTLGen.cap.dom + b = n →
        a + DottedTLGen.cap.cod + b = l →
        (h₁.bandLevel hw₁ k q q' g₀ j t n ⟶ h₁.bandLevel hw₁ k q q' g₀ j t l)),
      (∀ (t : ℤ) {a b n l : ℕ} (hn : a + DottedTLGen.cap.dom + b = n)
        (hl : a + DottedTLGen.cap.cod + b = l),
        ∃ e : kˣ, G 0 t a b hn hl = (e : k) •
          h₁.levelGen hw₁ k q q' g₀ 0 .cap a b (t := t) (s := t) hn hl (degree_cap t)) ∧
      (∀ j < p, ∀ {t s : ℤ} {a b n n' l l' : ℕ} (ht : t - s = 1) (hn₁ : n + 1 = n')
        (hl₁ : l + 1 = l') (hn : a + DottedTLGen.cap.dom + b = n)
        (hl : a + DottedTLGen.cap.cod + b = l) (hn' : a + 1 + DottedTLGen.cap.dom + b = n')
        (hl' : a + 1 + DottedTLGen.cap.cod + b = l'),
        ∃ e : kˣ, h₁.levelBack hw₁ k q q' g₀ j ht hn₁ ≫ G (j + 1) s a b hn hl =
          (e : k) • (G j t (a + 1) b hn' hl' ≫ h₁.levelBack hw₁ k q q' g₀ j ht hl₁)) ∧
      (∀ j < p, ∀ {t s : ℤ} {n n' : ℕ} (ht : t - s = 1) (hn : n + 1 = n'),
        ∃ e : kˣ, h₁.levelBack hw₁ k q q' g₀ j ht hn ≫ K (j + 1) s n =
          (e : k) • (K j t n' ≫ h.levelBack hw k q q' g₀ j ht hn)) ∧
      (∀ {t s : ℤ} {n n₁ n' b : ℕ} (ht : t - s = 1) (hn : n' + 1 = n) (hn₁ : n + 1 = n₁)
        (h₂ : 0 + DottedTLGen.cap.dom + b = n₁) (h₃ : 0 + DottedTLGen.cap.cod + b = n'),
        ∃ e : kˣ, S p ht hn = (e : k) • (h₁.levelDown hw₁ k q q' g₀ p ht hn₁ ≫
          G p s 0 b h₂ h₃ ≫ K p s n')) ∧
      (∀ j, p ≤ j → j < w → ∀ {t t₁ s : ℤ} {n l l' : ℕ} (ht : t - t₁ = 1) (hs : t₁ - s = 1)
        (hn : l + 1 = n) (hl : l' + 1 = l),
        ∃ e : kˣ, h₁.levelBack hw₁ k q q' g₀ (j + 1) ht hn ≫ S (j + 1) hs hl =
          (e : k) • (S j ht hn ≫ h.levelBack hw k q q' g₀ j hs hl)) ∧
      (∀ t N, ∃ (hJ : M.IsBandSite (Function.update m i N) c 0 P₀)
        (hwJ : (M.siteLevel (Function.update m i N) c)[M.besidePlace c P₀]? = some N)
        (E : h₁.bandLevel hw₁ k q q' g₀ 0 t N = hJ.bandLevel hwJ k q q' g₀ 0 t w')
        (E' : hJ.bandLevel hwJ k q q' g₀ 0 t w = h.bandLevel hw k q q' g₀ 0 t N)
        (R : hJ.bandLevel hwJ k q q' g₀ 0 t w' ⟶ hJ.bandLevel hwJ k q q' g₀ 0 t w),
        hJ.IsLevelCap hwJ k q q' g₀ 0 (M.ringPlace c P₀ 0 p (w - p)) R ∧
          EqUpToUnit k (K 0 t N) (eqToHom E ≫ R ≫ eqToHom E')) ∧
      ∀ {t s : ℤ} {n n' : ℕ} (ht : t - s = 1) (hn : n' + 1 = n) (hw₂ : w + 1 + 1 = w') f,
        P s n' f → ∃ e : kˣ, h₁.levelBack hw₁ k q q' g₀ (w + 1) ht hn ≫
            eqToHom (congrArg (fun j => h₁.bandLevel hw₁ k q q' g₀ j s n') hw₂) ≫ θ s n' ≫ f =
          (e : k) • (S w ht hn ≫ θ' s n') := by
  subst ew qr qr'
  obtain ⟨K, S, G, hG, hcap, h₀, hK, hS₀, hS, htop⟩ :=
    h.exists_slidCapMaps_reverse hw hr hwr hc hci hmc hm' h₁ hw₁ hr₁ hwr₁ (k := k) rfl rfl hpw g₀
      hcut
  refine ⟨K, S, G, hG, fun j hj => hcap j (by omega), hK, hS₀, hS, fun t N => ?_,
    fun {t s n n'} ht hn hw₂ f hf => ?_⟩
  · obtain ⟨F, hF⟩ := h.exists_slidCap hw hc hci hmc hm' h₁ hw₁ (k := k) (q := q) (q' := q')
      (g₀ := g₀) (j := 0) (t := t) (N := N + 0) (Nat.zero_le p) hpw (Nat.zero_le _)
    have key := h₀ t N F hF
    obtain ⟨hJ, hwJ, E, E', R, hR, rfl⟩ := hF
    exact ⟨hJ, hwJ, E, E', R, hR, key⟩
  · have eE : h₁.bandLevel hw₁ k q q' g₀ (w + 2) s n' =
        hr₁.bandArrow hwr₁ k q q' (n' + w + 2) (w + 2) (g₀ - s) := by
      rw [h₁.bandArrow_reverse hw₁ hr₁ hwr₁]
      show h₁.bandArrow hw₁ k q q' (n' + (w + 2)) (w + 2) (g₀ - s) = _
      rw [Nat.add_assoc]
    obtain ⟨F, hF, hθ⟩ := hring s n' f hf hwr₁ eE
      (h.bandArrow_reverse hw hr hwr (n' + w) w (g₀ - s))
    have s₁ := hθ.comp_left (h₁.levelBack hw₁ k q q' g₀ (w + 1) ht hn ≫ eqToHom eE)
    have s₂ := (htop ht hn hn eE (h.bandArrow_reverse hw hr hwr (n' + w) w (g₀ - s)) hF).comp_right
      (θ' s n')
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at s₁ s₂ ⊢
    exact s₁.trans s₂

end Site

section Steps

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {u v : List Bool}
  {T T' : FramedTangle (n + 1) u v} {i : Fin (n + 1)} {J : Option (Fin (n + 1))}
  {M : TangleMarking T} {M' : TangleMarking T'} {P₀ : ℕ}
  (hsite : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i → M.IsBandSite m i a P₀)
  (hwidth : ∀ m : Fin (n + 1) → ℕ, (M.siteLevel m i)[M.besidePlace i P₀]? = some (cableBase m J))
  (hsiter : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i →
    (M.reverseComponent i).IsBandSite m i a P₀)
  (hwidthr : ∀ m : Fin (n + 1) → ℕ,
    ((M.reverseComponent i).siteLevel m i)[(M.reverseComponent i).besidePlace i P₀]? =
      some (cableBase m J))
  (θ₀ : ∀ t μ x N, M.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
    ladderLevel (k := k) hsite hwidth t μ 0 x N)
  (θ₁ : ∀ t μ x N, M'.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
    ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) x N)
  (hwin : ∀ t μ x N, IsWindowIso (2 * (M.point i).1) 1 3 (θ₀ t μ x N).hom)

include hwin

/-- The hypotheses of the exit of the cap, from the reversed diagrams. -/
theorem exists_slidCap_steps_reverse {j : Fin n}
    (hJ : some (i.succAbove j) = J)
    (hc : M.point (i.succAbove j) = ((M.point i).1, M.besidePlace i P₀))
    (t : Fin n → ℤ) {t₁ : Fin n → ℤ} (ht : t₁ = t) (μ : Fin n → ℕ) (a b : ℕ)
    (hn : a + DottedTLGen.cap.dom + b = μ j)
    (hring : let μ₁ := Function.update μ j (a + DottedTLGen.cap.cod + b)
      let w := cableBase (i.insertNth 0 μ₁) J
      let M₂ := M.reverseComponent i
      ∀ (y : ℤ) (N : ℕ) (f : M'.colourArrow k (i.insertNth y t) (i.insertNth N μ) ⟶
          M'.colourArrow k (i.insertNth y t₁) (i.insertNth N μ₁)),
        M'.IsGenMap DottedTLGen.cap (i.succAbove j) a (i.insertNth y t) (i.insertNth y t₁)
          (i.insertNth N μ) (i.insertNth N μ₁) f →
      ∀ (hw₂ : (M₂.siteLevel (i.insertNth 0 μ) i)[M₂.besidePlace i P₀]? = some (w + 2))
        (e : ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) y N =
          (hsiter (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandArrow hw₂ k
            (M₂.ladderShift i (i.insertNth 0 t₁)) (M₂.ladderShift' i (i.insertNth 0 t₁))
            (N + w + 2) (w + 2) (0 - y))
        (e₁ : ladderLevel (k := k) hsiter hwidthr t₁ μ₁ w y N =
          ladderLevel (k := k) hsite hwidth t₁ μ₁ w y N),
      ∃ F, (hsiter (i.insertNth 0 μ₁) 0 (Nat.zero_le _)).IsBandSumRingDeath k (hwidthr _)
          (hsiter (i.insertNth 0 μ) 0 (Nat.zero_le _)) hw₂ (c := i.succAbove j)
          (M₂.ladderShift i (i.insertNth 0 t₁)) (M₂.ladderShift' i (i.insertNth 0 t₁))
          (M₂.ringPlace (i.succAbove j) P₀ 0 a b) (N + w) F ∧
        EqUpToUnit k (eqToHom e.symm ≫ (θ₁ t μ y N).inv ≫ f)
          (F ≫ eqToHom e₁ ≫ (θ₁ t₁ μ₁ y N).inv)) :
    let μ₁ := Function.update μ j (a + DottedTLGen.cap.cod + b)
    let w := cableBase (i.insertNth 0 μ₁) J
    ∃ (p : ℕ) (_ : p ≤ w)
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
        (c : k) • ladderGen (k := k) hsite hwidth t μ 0 .cap a' b' h₁ h₂ (degree_cap x)) ∧
    (∀ q < p, ∀ {x y : ℤ} {N N' l l' : ℕ} (a' b' : ℕ) (hx : x - y = 1) (hN : N + 1 = N')
      (hl : l + 1 = l') (h₁ : a' + DottedTLGen.cap.dom + b' = N)
      (h₂ : a' + DottedTLGen.cap.cod + b' = l) (h₁' : a' + 1 + DottedTLGen.cap.dom + b' = N')
      (h₂' : a' + 1 + DottedTLGen.cap.cod + b' = l'),
      ∃ c : kˣ, ladderBack (k := k) hsite hwidth t μ q hx hN ≫
          C (q + 1) y a' b' h₁ h₂ =
        (c : k) • (C q x (a' + 1) b' h₁' h₂' ≫
          ladderBack (k := k) hsite hwidth t μ q hx hl)) ∧
    (∀ q < p, ∀ {x y : ℤ} {N N' : ℕ} (hx : x - y = 1) (hN : N + 1 = N'),
      ∃ c : kˣ, ladderBack (k := k) hsite hwidth t μ q hx hN ≫ K (q + 1) y N =
        (c : k) • (K q x N' ≫ ladderBack (k := k) hsite hwidth t₁ μ₁ q hx hN)) ∧
    (∀ {x y : ℤ} {N N₁ N' b' : ℕ} (hx : x - y = 1) (hN : N' + 1 = N) (hN₁ : N + 1 = N₁)
      (h₁ : 0 + DottedTLGen.cap.dom + b' = N₁) (h₂ : 0 + DottedTLGen.cap.cod + b' = N'),
      ∃ c : kˣ, S p hx hN = (c : k) • (ladderDown (k := k) hsite hwidth t μ p hx hN₁ ≫
        C p y 0 b' h₁ h₂ ≫ K p y N')) ∧
    (∀ q, p ≤ q → q < w → ∀ {x x₁ y : ℤ} {N l l' : ℕ} (hx : x - x₁ = 1) (hy : x₁ - y = 1)
      (hN : l + 1 = N) (hl : l' + 1 = l),
      ∃ c : kˣ, ladderBack (k := k) hsite hwidth t μ (q + 1) hx hN ≫ S (q + 1) hy hl =
        (c : k) • (S q hx hN ≫ ladderBack (k := k) hsite hwidth t₁ μ₁ q hy hl)) ∧
    (∀ (x : ℤ) (N : ℕ) f, M.IsGenMap DottedTLGen.cap (i.succAbove j) a (i.insertNth x t)
        (i.insertNth x t₁) (i.insertNth N μ) (i.insertNth N μ₁) f →
      ∃ c : kˣ, K 0 x N = (c : k) • ((θ₀ t μ x N).inv ≫ f ≫ (θ₀ t₁ μ₁ x N).hom)) ∧
    (∀ {x y : ℤ} {N N' : ℕ} (hx : x - y = 1) (hN : N + 1 = N')
      (hw : w + 1 + 1 = cableBase (i.insertNth 0 μ) J) f,
      M'.IsGenMap DottedTLGen.cap (i.succAbove j) a (i.insertNth y t)
        (i.insertNth y t₁) (i.insertNth N μ) (i.insertNth N μ₁) f →
      ∃ c : kˣ, ladderBack (k := k) hsite hwidth t μ (w + 1) hx hN ≫
          eqToHom (congrArg (fun q => ladderLevel (k := k) hsite hwidth t μ q y N) hw) ≫
          (θ₁ t μ y N).inv ≫ f =
        (c : k) • (S w hx hN ≫ (θ₁ t₁ μ₁ y N).inv)) := by
  subst ht
  intro μ₁ w
  obtain ⟨p, hp⟩ : ∃ p, p = M.ringPlace (i.succAbove j) P₀ 0 a b := ⟨_, rfl⟩
  have hw : cableBase (i.insertNth 0 μ₁) J = μ₁ j := cableBase_insertNth_slid hJ
  have hab : a + b = μ₁ j ∧ μ₁ j + 2 = μ j := by
    simp only [DottedTLGen.dom] at hn
    simp only [μ₁, Function.update_self, DottedTLGen.cod]
    omega
  have hpw : p ≤ cableBase (i.insertNth 0 μ₁) J ∧
      M.ringPlace (i.succAbove j) P₀ 0 p (cableBase (i.insertNth 0 μ₁) J - p) = a := by
    subst hp
    simp only [ringPlace]
    cases M.isMirrored (i.succAbove j) P₀ <;> simp <;> omega
  have hpr : (M.reverseComponent i).ringPlace (i.succAbove j) P₀ 0 a b = p := by
    rw [IsBandSite.ringPlace_reverse, if_neg (Fin.succAbove_ne i j)]
    exact hp.symm
  have hw₁ : cableBase (i.insertNth 0 μ) J = cableBase (i.insertNth 0 μ₁) J + 2 := by
    rw [cableBase_insertNth_slid hJ, hw, hab.2]
  have hm : i.insertNth (α := fun _ => ℕ) 0 μ = Function.update (i.insertNth 0 μ₁) (i.succAbove j)
      (cableBase (i.insertNth 0 μ) J) := by
    rw [cableBase_insertNth_slid hJ]
    funext l
    rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨q, rfl⟩
    · simp
    · rcases eq_or_ne q j with rfl | hq
      · simp
      · simp [μ₁, hq]
  dsimp only at hring
  rw [hpr] at hring
  obtain ⟨K, S, G, hG, hcap, hK, hS₀, hS, h₀, htop'⟩ :=
    (hsite (i.insertNth 0 μ₁) 0 (Nat.zero_le _)).exists_slidCapSquares_reverse (hwidth _)
      (hsiter (i.insertNth 0 μ₁) 0 (Nat.zero_le _)) (hwidthr _) hc (Fin.succAbove_ne i j)
      (Eq.trans (Fin.insertNth_apply_succAbove (α := fun _ => ℕ) i 0 μ₁ j) hw.symm) hw₁ hm
      (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _)
      (hsiter (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidthr _)
      (IsBandSite.ladderShift_reverse M i _).1 (IsBandSite.ladderShift_reverse M i _).2 hpw.1 0
      (fun x => ⟨_, isCutShift_insertNth t₁ x⟩)
      (fun y N => (θ₁ t₁ μ y N).inv) (fun y N => (θ₁ t₁ μ₁ y N).inv)
      (fun y N f => M'.IsGenMap DottedTLGen.cap (i.succAbove j) a (i.insertNth y t₁)
        (i.insertNth y t₁) (i.insertNth N μ) (i.insertNth N μ₁) f) hring
  refine ⟨p, hpw.1, K, S, fun q x a' b' _ _ h₁ h₂ => G q x a' b' h₁ h₂, hG,
    fun q hq x y N N' l l' a' b' hx hN hl h₁ h₂ h₁' h₂' => hcap q hq hx hN hl h₁ h₂ h₁' h₂',
    hK, hS₀, hS, ?_, htop'⟩
  show ∀ (x : ℤ) (N : ℕ) f, M.IsGenMap DottedTLGen.cap (i.succAbove j) a (i.insertNth x t₁)
      (i.insertNth x t₁) (i.insertNth N μ) (i.insertNth N μ₁) f →
      EqUpToUnit k (K 0 x N) ((θ₀ t₁ μ x N).inv ≫ f ≫ (θ₀ t₁ μ₁ x N).hom)
  intro x N f hf
  obtain ⟨hJs, hwJ, E, E', R, hR, e⟩ := h₀ x N
  refine e.trans ?_
  have key : ∀ {A B : ℕ} (_ : A = μ j) (_ : B = μ₁ j)
      {R : hJs.bandLevel hwJ k (M.ladderShift i (i.insertNth 0 t₁))
          (M.ladderShift' i (i.insertNth 0 t₁)) 0 0 x A ⟶
        hJs.bandLevel hwJ k (M.ladderShift i (i.insertNth 0 t₁))
          (M.ladderShift' i (i.insertNth 0 t₁)) 0 0 x B}
      (_ : hJs.IsLevelCap hwJ k (M.ladderShift i (i.insertNth 0 t₁))
        (M.ladderShift' i (i.insertNth 0 t₁)) 0 0 a R)
      (E : ladderLevel (k := k) hsite hwidth t₁ μ 0 x N = _)
      (E' : _ = ladderLevel (k := k) hsite hwidth t₁ μ₁ 0 x N),
      EqUpToUnit k (eqToHom E ≫ R ≫ eqToHom E')
        ((θ₀ t₁ μ x N).inv ≫ f ≫ (θ₀ t₁ μ₁ x N).hom) := by
    rintro _ _ rfl rfl R hR E E'
    exact eqUpToUnit_slidCap_bottom hsite hwidth θ₀ hwin hJ hc t₁ rfl hab.2
      (by simp [μ₁]) x N hJs hwJ E E' hR hf
  rw [hpw.2] at hR
  exact key (hw₁.trans (by omega)) hw hR E E'


end Steps

section Exit

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {u v : List Bool}
  {T T' : FramedTangle (n + 1) u v} {i : Fin (n + 1)} {J : Option (Fin (n + 1))}
  {M : TangleMarking T} {M' : TangleMarking T'} {P₀ : ℕ}
  (hsite : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i → M.IsBandSite m i a P₀)
  (hwidth : ∀ m : Fin (n + 1) → ℕ, (M.siteLevel m i)[M.besidePlace i P₀]? = some (cableBase m J))
  (hsiter : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i →
    (M.reverseComponent i).IsBandSite m i a P₀)
  (hwidthr : ∀ m : Fin (n + 1) → ℕ,
    ((M.reverseComponent i).siteLevel m i)[(M.reverseComponent i).besidePlace i P₀]? =
      some (cableBase m J))
  {Φ Φ' : (Fin (n + 1) → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)}
  (e : ∀ t m, Φ.obj (powerTuple k t m) ≅ M.cableObj k t m)
  (e' : ∀ t m, Φ'.obj (powerTuple k t m) ≅ M'.cableObj k t m)
  (θ₀ : ∀ t μ x N, M.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
    ladderLevel (k := k) hsite hwidth t μ 0 x N)
  (θ₁ : ∀ t μ x N, M'.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
    ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) x N)
  (hwin : ∀ t μ x N, IsWindowIso (2 * (M.point i).1) 1 3 (θ₀ t μ x N).hom)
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

include hwin

/-- **The cap of the slid component passes the map forth from the reversed diagrams**: once the
cap of the band sum is, through the same identifications, the ring of the band sum closed there at
the levels of all caps. -/
theorem exists_slidCap_of_top_reverse (hΦ : LinearInEach Φ) (hΦ' : LinearInEach Φ')
    (he : M.IsSatelliteAt Φ e) (he' : M'.IsSatelliteAt Φ' e') {j : Fin n}
    (hJ : some (i.succAbove j) = J)
    (hc : M.point (i.succAbove j) = ((M.point i).1, M.besidePlace i P₀))
    (t : Fin n → ℤ) (μ : Fin n → ℕ) (a b : ℕ) (hn : a + DottedTLGen.cap.dom + b = μ j) (m : ℕ)
    (hring : let t₁ := Function.update t j (t j - DottedTLGen.cap.degree)
      let μ₁ := Function.update μ j (a + DottedTLGen.cap.cod + b)
      let w := cableBase (i.insertNth 0 μ₁) J
      let M₂ := M.reverseComponent i
      ∀ (y : ℤ) (N : ℕ) (f : M'.colourArrow k (i.insertNth y t) (i.insertNth N μ) ⟶
          M'.colourArrow k (i.insertNth y t₁) (i.insertNth N μ₁)),
        M'.IsGenMap DottedTLGen.cap (i.succAbove j) a (i.insertNth y t) (i.insertNth y t₁)
          (i.insertNth N μ) (i.insertNth N μ₁) f →
      ∀ (hw₂ : (M₂.siteLevel (i.insertNth 0 μ) i)[M₂.besidePlace i P₀]? = some (w + 2))
        (e : ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) y N =
          (hsiter (i.insertNth 0 μ) 0 (Nat.zero_le _)).bandArrow hw₂ k
            (M₂.ladderShift i (i.insertNth 0 t₁)) (M₂.ladderShift' i (i.insertNth 0 t₁))
            (N + w + 2) (w + 2) (0 - y))
        (e₁ : ladderLevel (k := k) hsiter hwidthr t₁ μ₁ w y N =
          ladderLevel (k := k) hsite hwidth t₁ μ₁ w y N),
      ∃ F, (hsiter (i.insertNth 0 μ₁) 0 (Nat.zero_le _)).IsBandSumRingDeath k (hwidthr _)
          (hsiter (i.insertNth 0 μ) 0 (Nat.zero_le _)) hw₂ (c := i.succAbove j)
          (M₂.ladderShift i (i.insertNth 0 t₁)) (M₂.ladderShift' i (i.insertNth 0 t₁))
          (M₂.ringPlace (i.succAbove j) P₀ 0 a b) (N + w) F ∧
        EqUpToUnit k (eqToHom e.symm ≫ (θ₁ t μ y N).inv ≫ f)
          (F ≫ eqToHom e₁ ≫ (θ₁ t₁ μ₁ y N).inv)) :
    let t₁ := Function.update t j (t j - DottedTLGen.cap.degree)
    let μ₁ := Function.update μ j (a + DottedTLGen.cap.cod + b)
    ∃ c : kˣ, (DottedTLGen.cap = DottedTLGen.dot → c = 1) ∧
      ∀ {Z : Ind (TangleHomotopyCategory k (u.length + v.length))}
        (h : ∀ l, (indLine i Φ t₁ μ₁).obj (strandPower k l) ⟶ Z),
      IsStepCocone (indLine i Φ t₁ μ₁) h →
      Ind.yoneda.map (((insertPowers i Φ').obj (strandPower k m)).map
          ((otherPlaces _ i).map (tupleGen DottedTLGen.cap t μ j a b hn)) ≫
          bandFwd (slideLevels hsite hwidth e e' θ₀ θ₁ hbot htop) t₁ μ₁ m) ≫
          h (m + cableBase (i.insertNth 0 μ₁) J) =
        (c : k) • (Ind.yoneda.map (bandFwd (slideLevels hsite hwidth e e' θ₀ θ₁ hbot htop) t μ m ≫
          ((insertPowers i Φ).obj (strandPower k (m + cableBase (i.insertNth 0 μ) J))).map
            ((otherPlaces _ i).map (tupleGen DottedTLGen.cap t μ j a b hn))) ≫
              h (m + cableBase (i.insertNth 0 μ) J)) := by
  obtain ⟨p, hp, K, S, C, hC, hcap, hK, hMp, hM, hK₀, hT⟩ :=
    exists_slidCap_steps_reverse hsite hwidth hsiter hwidthr θ₀ θ₁ hwin hJ hc t
      (t₁ := Function.update t j (t j - DottedTLGen.cap.degree))
      (by simp [DottedTLGen.degree]) μ a b hn hring
  exact exists_slidCap_bandFwd hsite hwidth e e' θ₀ θ₁ hbot htop hΦ hΦ' he he' hJ t μ a b hn m p
    hp K S C hC hcap hK hMp hM hK₀ hT

end Exit

end FoamCat.TangleMarking

end
