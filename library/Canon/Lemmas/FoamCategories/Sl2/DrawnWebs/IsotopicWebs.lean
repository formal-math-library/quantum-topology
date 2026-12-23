/-
Webs that a homeomorphism of the plane carries onto each other are isomorphic.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Degrees
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.WebSums
import Canon.Lemmas.FoamCategories.Sl2.ColouringCounts
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.CarriedColourings

/-!
# Isotopic webs

A homeomorphism of the plane that carries one web onto another one carries the colourings. Every web
is the sum of `2 ^ n` shifts of a ladder of cups above caps, which is known from the numbers of
colourings. So the two webs are isomorphic in the 2-category of all webs and foams.

* `FoamCat.Sl2.IsWeb.exists_normalLadder`: the ladder of cups above caps.
* `FoamCat.Sl2.AllWebs.exists_iso_of_card_eq`: webs with the same colourings are isomorphic.
* `FoamCat.Sl2.AllWebs.exists_iso_of_isCarried`: **the 1-morphism of a drawn web is unique up to
  isomorphism.**
-/

open CategoryTheory PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

variable {m n k : ℕ} {ℓ ℓ' s t : Labels m} {W V V' : ℤ × ℤ → ℤ} {v w : List (Rung m)}

section Strips

variable {K : Type} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K}

/-- Sums of shifts of sums of shifts. -/
theorem StripMultiple.trans (h : StripMultiple φ V W n) (h' : StripMultiple φ V' V k) :
    StripMultiple φ V' W (n + k) := by
  induction h with
  | iso hW h => simpa using h'.of_iso hW h
  | split hW h _ ih => simpa [add_right_comm] using StripMultiple.split hW h ih

/-- The web of a ladder that is a sum of shifts of another one. -/
theorem IsMultiple.exists_stripMultiple_ladderWeb (hφ : φ (X 0) ≠ φ (X 1))
    (h0 : φ (X 0) + φ (X 1) = 0) (hv : wordAct Rung.act v (some ℓ) = some ℓ')
    (h : IsMultiple (some ℓ) v w) :
    ∃ n, StripMultiple φ (ladderWeb ℓ (v.map some)) (ladderWeb ℓ (w.map some)) n := by
  have hw := h.act_eq hv
  have hact : ∀ {w : List (Rung m)}, wordAct Rung.act w (some ℓ) = some ℓ' →
      wordAct Rung.act (w.map some).reduceOption (some ℓ) = some ℓ' := fun hw => by
    rwa [reduceOption_map_some]
  have hwith : ∀ {u : List (Rung m)}, wordAct Rung.act u (some ℓ) = some ℓ' →
      withLadder ℓ (u.map some) (ladderWeb ℓ (w.map some)) = ladderWeb ℓ (u.map some) := by
    intro u hu
    funext ⟨i, j⟩
    rw [withLadder, ladderWeb_of_nonpos _ _ le_rfl, zero_add]
    split_ifs with hi
    · rfl
    · rcases lt_or_ge i 0 with h | h
      · rw [ladderWeb_of_nonpos _ _ h.le, ladderWeb_of_nonpos _ _ h.le]
      · have : (m : ℤ) ≤ i := by
          simp only at hi
          omega
        rw [ladderWeb_of_le (hact hw) this, ladderWeb_of_le (hact hu) this]
  obtain ⟨n, hn⟩ := h.exists_stripMultiple hφ h0 hv (isPlaneWeb_ladderWeb (hact hw))
    ⟨fun j => by rw [ladderWeb_of_nonpos _ _ le_rfl, ladderWeb_of_nonpos _ _ le_rfl], fun j => by
      rw [ladderWeb_of_le (hact hw) le_rfl, ladderWeb_of_nonpos _ _ le_rfl, zero_add]⟩
  exact ⟨n, by rwa [hwith hv, hwith hw] at hn⟩

/-- **Every web is the sum of shifts of a ladder** that is one of cups above caps, conjugated by
sorting. -/
theorem IsWeb.exists_normalLadder (hφ : φ (X 0) ≠ φ (X 1)) (h0 : φ (X 0) + φ (X 1) = 0)
    (hW : IsWeb ℓ ℓ' W) {P Q : List (Rung m)} (hP : Sorting ℓ s P) (hQ : Sorting ℓ' t Q) :
    ∃ N n, NormalLadder s t N ∧
      StripMultiple φ (ladderWeb ℓ ((revWord Q ++ N ++ P).map some)) W n := by
  obtain ⟨v, n, hv, hn⟩ := hW.exists_stripMultiple hφ h0
  obtain ⟨N, hN, h⟩ := (exists_reduces hv hP hQ).exists_isMultiple
  have h₁ := hP.inversePair
  have h₂ := hQ.inversePair
  have h₃ : LadderIso (some ℓ) v (revWord Q ++ (Q ++ v ++ revWord P) ++ P) := by
    have a₁ := h₂.iso.whisk_right v hv
    have a₂ := h₁.iso.whisk_left (revWord Q ++ Q ++ v)
    simp only [List.append_assoc, List.nil_append, List.append_nil] at a₁ a₂ ⊢
    exact (a₂.trans a₁).symm
  obtain ⟨k, hk⟩ := ((h.whisk (revWord Q) h₁.act).of_iso h₃
    (LadderIso.refl _ _)).exists_stripMultiple_ladderWeb hφ h0 (ℓ' := ℓ') (by
      rw [wordAct_append, wordAct_append, h₁.act, hN.act, h₂.act'])
  exact ⟨N, n + k, hN, hn.trans hk⟩

end Strips

namespace AllWebs

attribute [local instance] InducedLinear.homPreadditive AllWebs.grading

open Bicategory Grading

/-- The number of colourings with given ends of a web that is a direct sum by its evaluations. -/
theorem card_between_of_evaluation {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
    (y : Fin 2 → K) {z : Option Level} {u v : List Row} {σ τ : ι → Cell}
    (hσ : ∀ i, σ i ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod z u v)
    (hτ : ∀ i, τ i ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod z v u)
    (h₁ : ∀ s, IsPath fits rowStep z u s →
      evaluation y (∑ i, σ i * τ i) (single s 1) = single s 1)
    (h₂ : ∀ i j s, IsPath fits rowStep z v s →
      evaluation y (τ i * σ j) (single s 1) = if i = j then single s 1 else 0) {M : Pair}
    (hM : fits z M) (L : Pair) :
    Nat.card (Between rowStep u L M) = Fintype.card ι * Nat.card (Between rowStep v L M) := by
  have hc : ∀ w : List Row, Nat.card {s | IsPath fits rowStep z w s ∧
      s.head? = some L ∧ s.getLast? = some M} = Nat.card (Between rowStep w L M) := fun w =>
    Nat.card_congr (Equiv.subtypeEquivRight fun s =>
      ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, M, h.2.2, hM⟩, h.2⟩⟩)
  rw [← hc, ← hc]
  exact card_paths_eq_mul (fun _ _ _ _ => fits_act) (value_gen_mem y) hσ hτ h₁ h₂ _ _

/-- **The number of colourings** with given ends of a direct sum. -/
theorem card_between_eq_mul {ι : Type} [Fintype ι] [DecidableEq ι] {x y : AllWebs m False ℤ}
    {f g : x ⟶ y} {P : ι → (g ⟶ f)} {Q : ι → (f ⟶ g)} (h₁ : ∑ i, P i ≫ Q i = 𝟙 g)
    (h₂ : ∀ i j, Q i ≫ P j = if i = j then 𝟙 f else 0) {M : Pair}
    (hM : fits (Option.map labelLevel x) M) (L : Pair) :
    Nat.card (Between rowStep g.hom.1 L M) =
      Fintype.card ι * Nat.card (Between rowStep f.hom.1 L M) := by
  choose σ hσ hP using fun i => Hom₂.exists_mk (R := relations False) (P i).hom
  choose τ hτ hQ using fun i => Hom₂.exists_mk (R := relations False) (Q i).hom
  have e₁ := fun i => mul_mem_cells (hσ i) (hτ i)
  have e₂ := fun i j => mul_mem_cells (hτ i) (hσ j)
  refine card_between_of_evaluation oppositeVars hσ hτ (fun s hs => ?_) (fun i j s hs => ?_) hM L
  · have h := Hom₂.mk_eq_mk_iff.1 ((sum_mk _ _ e₁).symm.trans (Eq.trans (by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ =>
        (congrArg₂ (Hom₂.comp (R := relations False)) (hP i) (hQ i)).symm)
      (congrArg (InducedLinear.homAddEquiv g g) h₁)))
    exact evaluation_sub_one_eq_zero_iff.1 ((mem_ideal_iff_evaluation
      (sub_mem (sum_mem fun i _ => e₁ i) (one_mem_cells _ _))).1 h s hs)
  · have h := (congrArg₂ (Hom₂.comp (R := relations False)) (hQ i) (hP j)).symm.trans
      (congrArg InducedBicategory.Hom₂.hom (h₂ i j))
    split_ifs at h ⊢
    · exact evaluation_sub_one_eq_zero_iff.1 ((mem_ideal_iff_evaluation
        (sub_mem (e₂ i j) (one_mem_cells _ _))).1 (Hom₂.mk_eq_mk_iff.1 h) s hs)
    · exact (mem_ideal_iff_evaluation (e₂ i j)).1 (Hom₂.mk_eq_zero_iff.1 h) s hs

/-- The number of colourings of a ladder as a web. -/
theorem card_between_map_rungRow {L R : Colouring m}
    (hv : wordAct Rung.act v (some (Colouring.labels R)) = some ℓ') :
    Nat.card (Between rowStep (v.map rungRow) (pairOf L) (pairOf R)) = count v L R := by
  have hinj := Option.map_injective (pairOf_injective (m := m))
  refine (Nat.card_congr (Equiv.ofBijective
    (fun s : Between Colouring.rungMove v L R => (⟨s.1.map pairOf,
      ((isPath_map_rungRow hv).2 ⟨s.1, ⟨s.2.1, R, s.2.2.2, rfl⟩, rfl⟩).1, by
        rw [List.head?_map, s.2.2.1, Option.map_some], by
        rw [List.getLast?_map, s.2.2.2, Option.map_some]⟩ :
      Between rowStep (v.map rungRow) (pairOf L) (pairOf R)))
    ⟨fun s t h => Subtype.ext (List.map_injective_iff.2 pairOf_injective
      (congrArg Subtype.val h)), fun s => ?_⟩)).symm
  obtain ⟨t, ht, hs⟩ := (isPath_map_rungRow hv).1
    ⟨s.2.1, pairOf R, s.2.2.2, fits_labelLevel_iff.2 ⟨R, rfl, rfl⟩⟩
  have hL := s.2.2.1
  have hR := s.2.2.2
  rw [hs, List.head?_map, ← Option.map_some] at hL
  rw [hs, List.getLast?_map, ← Option.map_some] at hR
  exact ⟨⟨t, ht.1, hinj hL, hinj hR⟩, Subtype.ext hs.symm⟩

/-- The number of colourings of a web that is the sum of shifts of a ladder. -/
theorem card_between_of_stripMultiple {φ : MvPolynomial (Fin 2) ℤ →+* RatFunc ℚ}
    (hφ : (fun i => φ (X i)) = oppositeVars) {u : List Row} {R : Colouring m}
    (hR : Colouring.labels R = ℓ)
    (hu : wordAct Row.act u (some (labelLevel ℓ)) = some (labelLevel ℓ'))
    (hv : wordAct Rung.act v (some ℓ) = some ℓ')
    (h : StripMultiple φ (ladderWeb ℓ (v.map some)) (height (labelLevel ℓ) u) n)
    (L : Colouring m) :
    Nat.card (Between rowStep u (pairOf L) (pairOf R)) = 2 ^ n * count v L R := by
  subst hR
  obtain ⟨ι, _, _, t, hι, ht⟩ := exists_isOperatorSum (ℓ := Colouring.labels R) (ℓ' := ℓ')
    (ne_and_add_eq_zero hφ).1 n
  let x : AllWebs m False ℤ := some (Colouring.labels R)
  let y : AllWebs m False ℤ := some ℓ'
  let f : x ⟶ y := InducedBicategory.mkHom ⟨v.map rungRow, wordAct_map_rungRow hv⟩
  let g : x ⟶ y := InducedBicategory.mkHom ⟨u, hu⟩
  obtain ⟨P, Q, -, -, h₁, h₂⟩ := exists_orthogonal_of_isOperatorSum (f := f) (g := g) hφ rfl rfl hv
    rfl (ht (isWeb_height hu).1 h)
  have := card_between_eq_mul h₁ h₂ (fits_labelLevel_iff.2 ⟨R, rfl, rfl⟩) (pairOf L)
  rwa [hι, show f.hom.1 = v.map rungRow from rfl, card_between_map_rungRow hv] at this

variable {Z : Prop} {k : Type} [CommRing k] {x y : AllWebs m Z k}

/-- The levels above and below a web. -/
theorem act_hom (hx : x = some ℓ) (hy : y = some ℓ') (f : x ⟶ y) :
    wordAct Row.act f.hom.1 (some (labelLevel ℓ)) = some (labelLevel ℓ') := by
  subst hx hy
  exact f.hom.2

/-- Webs that are sums of the same shifts of one ladder are isomorphic. -/
theorem exists_iso_of_stripMultiple {φ : MvPolynomial (Fin 2) ℤ →+* RatFunc ℚ}
    (hφ : (fun i => φ (X i)) = oppositeVars) (hx : x = some ℓ) (hy : y = some ℓ') {f g : x ⟶ y}
    (hv : wordAct Rung.act v (some ℓ) = some ℓ')
    (hf : StripMultiple φ (ladderWeb ℓ (v.map some)) (height (labelLevel ℓ) f.hom.1) n)
    (hg : StripMultiple φ (ladderWeb ℓ (v.map some)) (height (labelLevel ℓ) g.hom.1) n) :
    ∃ e : f ≅ g, e.hom ∈ deg f g 0 ∧ e.inv ∈ deg g f 0 := by
  have hweb := fun f : x ⟶ y => (isWeb_height (act_hom hx hy f)).1
  obtain ⟨ι, _, _, t, -, ht⟩ := exists_isOperatorSum (ℓ := ℓ) (ℓ' := ℓ') (ne_and_add_eq_zero hφ).1 n
  let h : x ⟶ y := InducedBicategory.mkHom
    ⟨v.map rungRow, by rw [hx, hy]; exact wordAct_map_rungRow hv⟩
  obtain ⟨P, Q, hP, hQ, h₁, h₂⟩ := exists_orthogonal_of_isOperatorSum (f := h) (g := f) hφ hx hy hv
    rfl (ht (hweb f) hf)
  obtain ⟨P', Q', hP', hQ', h₁', h₂'⟩ := exists_orthogonal_of_isOperatorSum (f := h) (g := g) hφ hx
    hy hv rfl (ht (hweb g) hg)
  let b : Limits.Bicone fun _ : ι => h := ⟨f, P, Q, by simp [h₂]⟩
  let b' : Limits.Bicone fun _ : ι => h := ⟨g, P', Q', by simp [h₂']⟩
  exact ⟨(Limits.isBilimitOfTotal b h₁).isLimit.conePointUniqueUpToIso
      (Limits.isBilimitOfTotal b' h₁').isLimit,
    sum_mem fun i _ => mem_of_eq (add_neg_cancel _) (comp_mem (hP i) (hQ' i)),
    sum_mem fun i _ => mem_of_eq (add_neg_cancel _) (comp_mem (hP' i) (hQ i))⟩

/-- Webs with the same colourings are isomorphic. -/
theorem exists_iso_of_card_eq (hx : x = some ℓ) (hy : y = some ℓ') {f g : x ⟶ y}
    (h : ∀ L R : Colouring m, Colouring.labels R = ℓ →
      Nat.card (Between rowStep f.hom.1 (pairOf L) (pairOf R)) =
        Nat.card (Between rowStep g.hom.1 (pairOf L) (pairOf R))) :
    ∃ e : f ≅ g, e.hom ∈ deg f g 0 ∧ e.inv ∈ deg g f 0 := by
  have hact := fun f : x ⟶ y => act_hom hx hy f
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (Fin 2) ℤ →+* RatFunc ℚ, (fun i => φ (X i)) = oppositeVars :=
    ⟨MvPolynomial.eval₂Hom (Int.castRingHom _) oppositeVars,
      funext fun i => MvPolynomial.eval₂Hom_X' _ _ i⟩
  obtain ⟨hne, h0⟩ := ne_and_add_eq_zero hφ
  obtain ⟨s, P, hP⟩ := exists_sorting ℓ
  obtain ⟨t, Q, hQ⟩ := exists_sorting ℓ'
  obtain ⟨N₁, n₁, hN₁, h₁⟩ := (isWeb_height (hact f)).1.exists_normalLadder hne h0 hP hQ
  obtain ⟨N₂, n₂, hN₂, h₂⟩ := (isWeb_height (hact g)).1.exists_normalLadder hne h0 hP hQ
  have hladder : ∀ {N}, NormalLadder s t N →
      wordAct Rung.act (revWord Q ++ N ++ P) (some ℓ) = some ℓ' := fun hN => by
    rw [wordAct_append, wordAct_append, hP.inversePair.act, hN.act, hQ.inversePair.act']
  have key : ∀ {N n}, NormalLadder s t N →
      StripMultiple φ (ladderWeb ℓ ((revWord Q ++ N ++ P).map some))
        (height (labelLevel ℓ) g.hom.1) n →
      n₁ = n ∧ LadderIso (some ℓ) (revWord Q ++ N₁ ++ P) (revWord Q ++ N ++ P) := fun hN hn =>
    hP.eq_and_ladderIso hQ hN₁ hN fun L R hR => by
      rw [← card_between_of_stripMultiple hφ hR (hact f) (hladder hN₁) h₁,
        ← card_between_of_stripMultiple hφ hR (hact g) (hladder hN) hn, h L R hR]
  obtain ⟨j, hj⟩ := (IsMultiple.iso (key hN₂ h₂).2.symm).exists_stripMultiple_ladderWeb hne
    h0 (hladder hN₁)
  have hg := h₂.trans hj
  rw [← (key hN₁ hg).1] at hg
  exact exists_iso_of_stripMultiple hφ hx hy (hladder hN₁) h₁ hg

/-- **Isotopic webs are isomorphic.** -/
theorem exists_iso_of_image (hx : x = some ℓ) (hy : y = some ℓ') {f g : x ⟶ y}
    {Φ : (ℝ × ℝ) ≃ₜ ℝ × ℝ} {R : ℝ} (hΦ : ∀ z, R ≤ |z.2| → Φ z = z)
    (h : Φ '' thinPart (height (labelLevel ℓ) f.hom.1) = thinPart (height (labelLevel ℓ) g.hom.1)) :
    ∃ e : f ≅ g, e.hom ∈ deg f g 0 ∧ e.inv ∈ deg g f 0 := by
  have hact := fun f : x ⟶ y => act_hom hx hy f
  refine exists_iso_of_card_eq hx hy fun L R hR => ?_
  have hM : fits (some (labelLevel ℓ)) (pairOf R) := fits_labelLevel_iff.2 ⟨R, hR, rfl⟩
  obtain ⟨F, hF⟩ := exists_between_of_image (hact f) (hact g) hΦ h (L := pairOf L) hM
  obtain ⟨G, hG⟩ := exists_between_of_image (hact g) (hact f) (φ := Φ.symm)
    (fun z hz => Φ.symm_apply_eq.2 (hΦ z hz).symm) (by
      rw [← h, ← Set.image_comp]
      simp) (L := pairOf L) hM
  obtain ⟨e⟩ := Function.Embedding.antisymm ⟨F, hF⟩ ⟨G, hG⟩
  exact Nat.card_congr e

/-- One follows an edge labelled `1` exactly at its points. -/
theorem leads_iff_mem_thinPart (hW : IsPlaneWeb W) {z : ℝ × ℝ} :
    (brickSegments W).Leads 1 Set.univ z z ↔ z ∈ thinPart W := by
  constructor
  · intro h
    obtain ⟨q, ⟨e, a, b, he, ha, hab, hb, hz, -⟩, -⟩ := Relation.TransGen.head'_iff.1 h
    have hz := ThickSegments.mem_carrier.2 ⟨a, ⟨ha, hab.trans hb⟩, hz⟩
    rw [carrier_brickSegments, mem_segment_iff] at hz
    have he : (W (leftBrick e.1) - W (rightBrick e.1)).natAbs = 1 := he
    exact ⟨_, _, hz.1, hz.2, Int.natAbs_odd.1 (he.symm ▸ odd_one)⟩
  · rintro ⟨p, q, hp, hq, ho⟩
    have ho := Int.odd_iff.1 ho
    obtain ⟨s, hs⟩ := (isNearBrick_of_mem hp hq).exists_segment (by
      rintro rfl
      omega)
    have h₁ : (W (leftBrick s) - W (rightBrick s)).natAbs = 1 := by
      have := hW s
      rcases hs with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] at this ⊢ <;> omega
    let e : (brickSegments W).Index := ⟨s, fun h => by omega⟩
    have hz : z ∈ (brickSegments W).carrier e := by
      rw [carrier_brickSegments, mem_segment_iff]
      rcases hs with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
      exacts [⟨hp, hq⟩, ⟨hq, hp⟩]
    obtain ⟨t, ht, hz⟩ := ThickSegments.mem_carrier.1 hz
    exact .single ⟨e, t, t, h₁, ht.1, le_rfl, ht.2, hz, hz, fun _ _ => Set.mem_univ _⟩

/-- **The 1-morphism of a drawn web is unique up to isomorphism.** So isotopic webs are
isomorphic. -/
theorem exists_iso_of_isCarried (hx : x = some ℓ) (hy : y = some ℓ') {f g : x ⟶ y}
    {S : ThickSegments} {Φ Ψ : (ℝ × ℝ) ≃ₜ ℝ × ℝ} (hΦ : ∃ R, ∀ z, R ≤ |z.2| → Φ z = z)
    (hΨ : ∃ R, ∀ z, R ≤ |z.2| → Ψ z = z)
    (hf : IsCarried Φ S (brickSegments (height (labelLevel ℓ) f.hom.1)))
    (hg : IsCarried Ψ S (brickSegments (height (labelLevel ℓ) g.hom.1))) :
    ∃ e : f ≅ g, e.hom ∈ deg f g 0 ∧ e.inv ∈ deg g f 0 := by
  obtain ⟨R, hR⟩ := hΦ
  obtain ⟨R', hR'⟩ := hΨ
  refine exists_iso_of_image hx hy (Φ := Φ.symm.trans Ψ) (R := max R R') (fun z hz => ?_) ?_
  · have h₁ : Φ.symm z = z := Φ.symm_apply_eq.2 (hR z ((le_max_left _ _).trans hz)).symm
    exact (congrArg Ψ h₁).trans (hR' z ((le_max_right _ _).trans hz))
  · ext w
    obtain ⟨z, rfl⟩ := (Φ.symm.trans Ψ).surjective w
    rw [(Φ.symm.trans Ψ).injective.mem_set_image,
      ← leads_iff_mem_thinPart (isWeb_height (act_hom hx hy f)).1.isPlaneWeb,
      ← leads_iff_mem_thinPart (isWeb_height (act_hom hx hy g)).1.isPlaneWeb, (hf.symm.trans hg),
      Set.image_univ, Homeomorph.range_coe]

end AllWebs

end FoamCat.Sl2
