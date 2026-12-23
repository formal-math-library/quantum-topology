/-
The polygons of a code around a bordered code are those of that code away from its extra point.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Basic

/-!
# A bordered code inside a closed code

Let the crossings of a bordered code other than the extra point be crossings of a closed code,
with the same arcs between them.  If the marked corners of the closed code are those at the other
crossings and those whose face in the bordered code is marked or reaches the extra point, then
its empty bigons and squares between two tuples that differ only on the bordered code are the
counted polygons of that code without corners at the extra point.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsInnerCorner`: a corner on a face away from both.
* `FloerTheory.BorderedUniqueness.IsLeftEmbedding`: a bordered code inside a closed one.

## Main results

* `FloerTheory.BorderedUniqueness.IsLeftEmbedding.polygonCount_eq_labelCount`: the counts agree.
-/

namespace FloerTheory.BorderedUniqueness

open Finset Function HeegaardFloer BorderedFloer BorderedFloer.CodeGluing

variable {m n : ℕ}

/-- A corner whose face neither is marked nor has a corner at the extra point. -/
def IsInnerCorner (p₁ : Fin m) (edge₁ : Fin m × ZMod 4 → Fin m × ZMod 4)
    (P₁ : Finset (Fin m × ZMod 4)) (d : Fin m × ZMod 4) : Prop :=
  d ∉ P₁ ∧ ∀ j, (p₁, j) ∉ faceOf edge₁ d

/-- A map of the crossings of a bordered code, the extra point aside, into those of a closed code,
which keeps the arcs between them and has for its unmarked corners the inner ones. -/
structure IsLeftEmbedding (p₁ : Fin m) (edge₁ : Fin m × ZMod 4 → Fin m × ZMod 4)
    (P₁ : Finset (Fin m × ZMod 4)) (edge : Fin n × ZMod 4 → Fin n × ZMod 4)
    (B : Finset (Fin n × ZMod 4)) (ι : Fin m → Fin n) : Prop where
  /-- Different crossings go to different ones. -/
  injOn : Set.InjOn ι {p | p ≠ p₁}
  /-- The arcs between them are kept. -/
  edge_eq : ∀ d, d.1 ≠ p₁ → (edge₁ d).1 ≠ p₁ →
    edge (ι d.1, d.2) = (ι (edge₁ d).1, (edge₁ d).2)
  /-- The unmarked corners at these crossings are the inner ones. -/
  mem_iff : ∀ d, d.1 ≠ p₁ → ((ι d.1, d.2) ∈ B ↔ ¬IsInnerCorner p₁ edge₁ P₁ d)
  /-- All corners at the other crossings are marked. -/
  mem_of_notMem : ∀ q, (∀ p ≠ p₁, ι p ≠ q) → ∀ j, (q, j) ∈ B

/-- A map on crossings as one on corners. -/
def cornerMap (ι : Fin m → Fin n) (d : Fin m × ZMod 4) : Fin n × ZMod 4 :=
  (ι d.1, d.2)

/-- A set that an injective map carries into itself contains what it carries there. -/
theorem mem_of_apply_mem {α : Type*} [DecidableEq α] {f : α → α} (hf : Injective f)
    {s : Finset α} (h : ∀ a ∈ s, f a ∈ s) {a : α} (ha : f a ∈ s) : a ∈ s := by
  have he : s.image f = s := eq_of_subset_of_card_le (image_subset_iff.2 h)
    (card_image_of_injective s hf).ge
  rw [← he] at ha
  obtain ⟨b, hb, e⟩ := mem_image.1 ha
  exact hf e ▸ hb

namespace IsLeftEmbedding

variable {p₁ : Fin m} {edge₁ : Fin m × ZMod 4 → Fin m × ZMod 4}
  {P₁ S : Finset (Fin m × ZMod 4)} {edge : Fin n × ZMod 4 → Fin n × ZMod 4}
  {B T : Finset (Fin n × ZMod 4)} {ι : Fin m → Fin n} (h : IsLeftEmbedding p₁ edge₁ P₁ edge B ι)

include h

/-- Corners away from the extra point are told apart. -/
theorem injOn_cornerMap : Set.InjOn (cornerMap ι) {d | d.1 ≠ p₁} := fun _ hd _ he hde =>
  Prod.ext (h.injOn hd he (congrArg Prod.fst hde :)) (congrArg Prod.snd hde :)

/-- A face without a corner at the extra point goes to the face of the image. -/
theorem faceOf_cornerMap (hedge₁ : ∀ d, edge₁ (edge₁ d) = d) (hedge : ∀ d, edge (edge d) = d)
    {d : Fin m × ZMod 4} (hd : ∀ j, (p₁, j) ∉ faceOf edge₁ d) :
    faceOf edge (cornerMap ι d) = (faceOf edge₁ d).image (cornerMap ι) := by
  have hit : ∀ k, (faceNext edge)^[k] (cornerMap ι d) =
      cornerMap ι ((faceNext edge₁)^[k] d) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hne : ∀ i, ((faceNext edge₁)^[i] d).1 ≠ p₁ := fun i e => hd ((faceNext edge₁)^[i] d).2
        (by rw [← e]; exact (mem_faceOf_iff hedge₁).2 ⟨i, rfl⟩)
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      have h1 := h.edge_eq _ (hne k) (fun e => hne (k + 1) (by
        rw [iterate_succ_apply']; exact e))
      simp only [faceNext, cornerMap, h1]
  ext e
  rw [mem_faceOf_iff hedge, mem_image]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨_, (mem_faceOf_iff hedge₁).2 ⟨k, rfl⟩, (hit k).symm⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨k, rfl⟩ := (mem_faceOf_iff hedge₁).1 ha
    exact ⟨k, hit k⟩

variable (hedge₁ : ∀ d, edge₁ (edge₁ d) = d) (hS : IsFaceUnion edge₁ P₁ S)
  (hne : ∀ d ∈ S, d.1 ≠ p₁)

omit h
include hedge₁ hS hne

/-- The corners of a union of faces away from the extra point are inner. -/
theorem isInnerCorner_of_mem {d : Fin m × ZMod 4} (hd : d ∈ S) :
    IsInnerCorner p₁ edge₁ P₁ d :=
  ⟨hS.2 d hd, fun _ hj => hne _ (CodeGluing.faceOf_subset hedge₁ hS.1 hd hj) rfl⟩

include h

omit hedge₁ hS in
/-- The image of such a union. -/
theorem mem_image_iff {d : Fin m × ZMod 4} (hd : d.1 ≠ p₁) :
    (ι d.1, d.2) ∈ S.image (cornerMap ι) ↔ d ∈ S := by
  refine ⟨fun hm => ?_, fun hm => mem_image.2 ⟨d, hm, rfl⟩⟩
  obtain ⟨e, he, hed⟩ := mem_image.1 hm
  exact h.injOn_cornerMap (hne e he) hd hed ▸ he

/-- The image is a union of faces away from the marks. -/
theorem isFaceUnion_image (hedge : ∀ d, edge (edge d) = d) :
    IsFaceUnion edge B (S.image (cornerMap ι)) := by
  have hfwd : ∀ e ∈ S.image (cornerMap ι), faceNext edge e ∈ S.image (cornerMap ι) := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := mem_image.1 he
    have hn := (hS.1 d).2 hd
    refine mem_image.2 ⟨_, hn, ?_⟩
    have h1 := h.edge_eq d (hne d hd) (hne _ hn :)
    simp only [faceNext, cornerMap, h1]
  refine ⟨fun e => ⟨mem_of_apply_mem (faceNext_injective hedge) hfwd, hfwd e⟩, fun e he hB => ?_⟩
  obtain ⟨d, hd, rfl⟩ := mem_image.1 he
  exact (h.mem_iff d (hne d hd)).1 hB (isInnerCorner_of_mem hedge₁ hS hne hd)

omit hedge₁ hS in
/-- The corners at the image of a crossing. -/
theorem cornerCount_image {p : Fin m} (hp : p ≠ p₁) :
    cornerCount (S.image (cornerMap ι)) (ι p) = cornerCount S p :=
  congrArg Finset.card (filter_congr fun j _ => mem_image_iff h hne (d := (p, j)) hp)

omit h hedge₁ hS in
/-- There are none elsewhere. -/
theorem notMem_image {q : Fin n} (hq : ∀ p ≠ p₁, ι p ≠ q) (j : ZMod 4) :
    (q, j) ∉ S.image (cornerMap ι) := fun hm => by
  obtain ⟨d, hd, hdq⟩ := mem_image.1 hm
  exact hq d.1 (hne d hd) (congrArg Prod.fst hdq)

/-- The image is an embedded disc exactly when the union is one. -/
theorem isEmbeddedDisc_image (hedge : ∀ d, edge (edge d) = d) :
    IsEmbeddedDisc edge (S.image (cornerMap ι)) ↔ IsEmbeddedDisc edge₁ S := by
  set T := S.image (cornerMap ι)
  have hmem := fun {d : Fin m × ZMod 4} => mem_image_iff h hne (d := d)
  have hinj : Set.InjOn (cornerMap ι) S := h.injOn_cornerMap.mono hne
  have himage : ∀ A B : Finset (Fin m × ZMod 4), A ⊆ S → B ⊆ S →
      A.image (cornerMap ι) = B.image (cornerMap ι) → A = B := fun A B hA hB e =>
    coe_injective ((hinj.image_eq_image_iff (coe_subset.2 hA) (coe_subset.2 hB)).1
      (by rw [← coe_image, ← coe_image, e]))
  have hfst : (T.image Prod.fst).card = (S.image Prod.fst).card := by
    rw [show T.image Prod.fst = (S.image Prod.fst).image ι by
      simp only [T, image_image]; rfl]
    refine card_image_of_injOn (h.injOn.mono fun p hp => ?_)
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hp
    exact hne d hd
  have hface : (T.image (faceOf edge)).card = (S.image (faceOf edge₁)).card := by
    rw [show T.image (faceOf edge) =
        (S.image (faceOf edge₁)).image (Finset.image (cornerMap ι)) by
      simp only [T, image_image]
      exact image_congr fun d hd =>
        h.faceOf_cornerMap hedge₁ hedge (isInnerCorner_of_mem hedge₁ hS hne hd).2]
    refine card_image_of_injOn fun F hF G hG e => ?_
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hF
    obtain ⟨d', hd', rfl⟩ := mem_image.1 hG
    exact himage _ _ (CodeGluing.faceOf_subset hedge₁ hS.1 hd)
      (CodeGluing.faceOf_subset hedge₁ hS.1 hd') e
  have hends : (univ.filter fun d => d ∈ T ∨ (d.1, d.2 - 1) ∈ T).card =
      (univ.filter fun d => d ∈ S ∨ (d.1, d.2 - 1) ∈ S).card := by
    have hne' : ∀ d ∈ univ.filter fun d => d ∈ S ∨ (d.1, d.2 - 1) ∈ S, d.1 ≠ p₁ :=
      fun d hd => (mem_filter.1 hd).2.elim (hne d) (hne (d.1, d.2 - 1))
    rw [← card_image_of_injOn (s := univ.filter fun d => d ∈ S ∨ (d.1, d.2 - 1) ∈ S)
      (h.injOn_cornerMap.mono hne')]
    refine congrArg Finset.card (ext fun e => ⟨fun he => ?_, fun he => ?_⟩)
    · rcases (mem_filter.1 he).2 with he | he <;> obtain ⟨d, hd, hde⟩ := mem_image.1 he
      · exact mem_image.2 ⟨d, by simp [hd], hde⟩
      · refine mem_image.2 ⟨(d.1, d.2 + 1), by simp [hd], Prod.ext (congrArg Prod.fst hde :) ?_⟩
        have : d.2 = e.2 - 1 := congrArg Prod.snd hde
        simp [cornerMap, this]
    · obtain ⟨d, hd, rfl⟩ := mem_image.1 he
      refine mem_filter.2 ⟨mem_univ _, (mem_filter.1 hd).2.imp (fun hm => ?_) fun hm => ?_⟩ <;>
        exact mem_image.2 ⟨_, hm, rfl⟩
  have hopp : (∀ q j, (q, j) ∈ T → (q, j + 2) ∈ T → (q, j + 1) ∈ T ∨ (q, j + 3) ∈ T) ↔
      ∀ p j, (p, j) ∈ S → (p, j + 2) ∈ S → (p, j + 1) ∈ S ∨ (p, j + 3) ∈ S := by
    constructor
    · intro H p j h1 h2
      have hp : p ≠ p₁ := hne _ h1
      exact (H (ι p) j ((hmem (d := (p, j)) hp).2 h1) ((hmem (d := (p, j + 2)) hp).2 h2)).imp
        (hmem (d := (p, j + 1)) hp).1 (hmem (d := (p, j + 3)) hp).1
    · intro H q j h1 h2
      obtain ⟨⟨p, j'⟩, hd, e⟩ := mem_image.1 h1
      simp only [cornerMap, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have hp : p ≠ p₁ := hne _ hd
      exact (H p j' hd ((hmem (d := (p, j' + 2)) hp).1 h2)).imp
        (hmem (d := (p, j' + 1)) hp).2 (hmem (d := (p, j' + 3)) hp).2
  have hgrow : ∀ A ⊆ S, grow edge T (A.image (cornerMap ι)) =
      (grow edge₁ S A).image (cornerMap ι) := by
    intro A hA
    have hAm : ∀ {d : Fin m × ZMod 4}, d.1 ≠ p₁ →
        ((ι d.1, d.2) ∈ A.image (cornerMap ι) ↔ d ∈ A) := fun {d} hd =>
      ⟨fun hm => by
        obtain ⟨e, he, hed⟩ := mem_image.1 hm
        exact h.injOn_cornerMap (hne e (hA he)) hd hed ▸ he,
        fun hm => mem_image.2 ⟨d, hm, rfl⟩⟩
    have hstep : ∀ d ∈ S, (∃ e ∈ A.image (cornerMap ι), faceNext edge e = cornerMap ι d) ↔
        ∃ e ∈ A, faceNext edge₁ e = d := by
      intro d hd
      constructor
      · rintro ⟨_, he, hed⟩
        obtain ⟨a, ha, rfl⟩ := mem_image.1 he
        have hn := (hS.1 a).2 (hA ha)
        have h1 := h.edge_eq a (hne a (hA ha)) (hne _ hn :)
        simp only [faceNext, cornerMap, h1] at hed
        exact ⟨a, ha, h.injOn_cornerMap (hne _ hn) (hne d hd) hed⟩
      · rintro ⟨a, ha, rfl⟩
        have h1 := h.edge_eq a (hne a (hA ha)) (hne _ hd :)
        exact ⟨_, mem_image_of_mem _ ha, by simp only [faceNext, cornerMap, h1]⟩
    have hnb : ∀ d ∈ S, (cornerMap ι d ∈ A.image (cornerMap ι) ∨
        (ι d.1, d.2 + 1) ∈ A.image (cornerMap ι) ∨ (ι d.1, d.2 - 1) ∈ A.image (cornerMap ι) ∨
        ∃ e ∈ A.image (cornerMap ι), faceNext edge e = cornerMap ι d) ↔
        (d ∈ A ∨ (d.1, d.2 + 1) ∈ A ∨ (d.1, d.2 - 1) ∈ A ∨ ∃ e ∈ A, faceNext edge₁ e = d) :=
      fun d hd => or_congr (hAm (hne d hd)) (or_congr (hAm (d := (d.1, d.2 + 1)) (hne d hd))
        (or_congr (hAm (d := (d.1, d.2 - 1)) (hne d hd)) (hstep d hd)))
    ext e
    constructor
    · intro he
      obtain ⟨heT, hc⟩ := mem_filter.1 he
      obtain ⟨d, hd, rfl⟩ := mem_image.1 heT
      exact mem_image_of_mem _ (mem_filter.2 ⟨hd, (hnb d hd).1 hc⟩)
    · intro he
      obtain ⟨d, hd, rfl⟩ := mem_image.1 he
      obtain ⟨hdS, hc⟩ := mem_filter.1 hd
      exact mem_filter.2 ⟨mem_image_of_mem _ hdS, (hnb d hdS).2 hc⟩
  have hiter : ∀ (k : ℕ), ∀ d ∈ S, (grow edge₁ S)^[k] {d} ⊆ S ∧
      (grow edge T)^[k] {cornerMap ι d} = ((grow edge₁ S)^[k] {d}).image (cornerMap ι) := by
    intro k d hd
    induction k with
    | zero => exact ⟨singleton_subset_iff.2 hd, (image_singleton _ _).symm⟩
    | succ k ih =>
      simp only [iterate_succ_apply', ih.2, hgrow _ ih.1, and_true]
      exact filter_subset _ _
  have hcard : T.card = S.card := card_image_of_injOn hinj
  simp only [IsEmbeddedDisc, hfst, hface, hends, hopp, hcard]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨e, he, hgr⟩
    obtain ⟨d, hd, rfl⟩ := mem_image.1 he
    exact ⟨d, hd, himage _ _ (hiter _ d hd).1 subset_rfl ((hiter _ d hd).2.symm.trans hgr)⟩
  · rintro ⟨d, hd, hgr⟩
    exact ⟨_, mem_image_of_mem _ hd, by rw [(hiter _ d hd).2, hgr]⟩

/-- **The image is an empty bigon or square exactly when the union is a counted polygon**, for
tuples that differ only on the bordered code. -/
theorem isEmptyPolygon_image_iff (hedge : ∀ d, edge (edge d) = d) {x y : Finset (Fin n)}
    {x₁ y₁ : Finset (Fin m)} (hx : ∀ p ≠ p₁, ι p ∈ x ↔ p ∈ x₁)
    (hy : ∀ p ≠ p₁, ι p ∈ y ↔ p ∈ y₁)
    (hout : ∀ q, (∀ p ≠ p₁, ι p ≠ q) → (q ∈ x ↔ q ∈ y)) :
    (IsEmptyPolygon edge B 1 (S.image (cornerMap ι)) x y ∨
      IsEmptyPolygon edge B 2 (S.image (cornerMap ι)) x y) ↔
      IsCountedPolygon p₁ edge₁ S x₁ y₁ := by
  have hU := isFaceUnion_image h hedge₁ hS hne hedge
  have hmem := fun {d : Fin m × ZMod 4} => mem_image_iff h hne (d := d)
  have hcount := fun {p : Fin m} => cornerCount_image h hne (p := p)
  have hp₁ : ∀ j, (p₁, j) ∉ S := fun j hj => hne _ hj rfl
  have hc₁ : cornerCount S p₁ = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ => hp₁ j)
  have hq : ∀ {q}, (∀ p ≠ p₁, ι p ≠ q) → cornerCount (S.image (cornerMap ι)) q = 0 := fun hq =>
    card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ => notMem_image hne hq j)
  have hturn : (univ.filter fun q => cornerCount (S.image (cornerMap ι)) q = 1).card =
      (univ.filter fun p => cornerCount S p = 1).card := by
    have hne' : ∀ p ∈ univ.filter fun p => cornerCount S p = 1, p ≠ p₁ := fun p hp e => by
      rw [e] at hp
      simp [hc₁] at hp
    rw [← card_image_of_injOn (h.injOn.mono hne')]
    refine congrArg Finset.card (ext fun q => ⟨fun hm => ?_, fun hm => ?_⟩)
    · by_cases hr : ∃ p, p ≠ p₁ ∧ ι p = q
      · obtain ⟨p, hp, rfl⟩ := hr
        exact mem_image_of_mem _ (by simpa [hcount hp] using hm)
      · push Not at hr
        simp [hq hr] at hm
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hm
      simpa [hcount (hne' p hp)] using hp
  have hthree : (∀ q, cornerCount (S.image (cornerMap ι)) q ≠ 3) ↔
      ∀ p, p ≠ p₁ → cornerCount S p ≠ 3 := by
    refine ⟨fun H p hp => hcount hp ▸ H (ι p), fun H q => ?_⟩
    by_cases hr : ∃ p, p ≠ p₁ ∧ ι p = q
    · obtain ⟨p, hp, rfl⟩ := hr
      exact hcount hp ▸ H p hp
    · push Not at hr
      simp [hq hr]
  have hfour : (∀ q, q ∈ x ∪ y → cornerCount (S.image (cornerMap ι)) q ≠ 4) ↔
      ∀ p, p ∈ x₁ ∪ y₁ → cornerCount S p ≠ 4 := by
    constructor
    · intro H p hp
      by_cases hp' : p = p₁
      · simp [hp', hc₁]
      · exact hcount hp' ▸ H _ (by simpa [hx p hp', hy p hp'] using hp)
    · intro H q hm
      by_cases hr : ∃ p, p ≠ p₁ ∧ ι p = q
      · obtain ⟨p, hp, rfl⟩ := hr
        exact hcount hp ▸ H p (by simpa [hx p hp, hy p hp] using hm)
      · push Not at hr
        simp [hq hr]
  have hdom : HeegaardFloer.IsDomain edge B
      (fun d => if d ∈ S.image (cornerMap ι) then 1 else 0) x y ↔
      ∀ p, p ≠ p₁ →
        (if (p, 1) ∈ S then 1 else 0) + (if (p, 3) ∈ S then 1 else 0) -
            (if (p, 0) ∈ S then 1 else 0) - (if (p, 2) ∈ S then (1 : ℤ) else 0) =
          (if p ∈ y₁ then 1 else 0) - (if p ∈ x₁ then 1 else 0) := by
    constructor
    · intro H p hp
      have hH := H.2.2 (ι p)
      simpa only [hmem (d := (p, _)) hp, hx p hp, hy p hp] using hH
    · refine fun H => ⟨fun d => if_congr (hU.1 d) rfl rfl,
        fun d hd => if_neg fun hm => hU.2 d hm hd, fun q => ?_⟩
      by_cases hr : ∃ p, p ≠ p₁ ∧ ι p = q
      · obtain ⟨p, hp, rfl⟩ := hr
        simpa only [hmem (d := (p, _)) hp, hx p hp, hy p hp] using H p hp
      · push Not at hr
        simp only [notMem_image hne hr, if_false, hout q hr]
        ring
  simp only [IsEmptyPolygon, IsCountedPolygon, hdom, hturn, hthree, hfour,
    isEmbeddedDisc_image h hedge₁ hS hne hedge, hc₁, if_true, hp₁, not_false_eq_true, true_and]
  tauto

omit hedge₁ hS hne

/-- **The counts of the two codes agree.** -/
theorem polygonCount_eq_labelCount (hedge₁ : ∀ d, edge₁ (edge₁ d) = d)
    (hedge : ∀ d, edge (edge d) = d) (hB : ∀ d, faceNext edge d ∈ B ↔ d ∈ B)
    {x y : Finset (Fin n)} {x₁ y₁ : Finset (Fin m)} (hx : ∀ p ≠ p₁, ι p ∈ x ↔ p ∈ x₁)
    (hy : ∀ p ≠ p₁, ι p ∈ y ↔ p ∈ y₁)
    (hout : ∀ q, (∀ p ≠ p₁, ι p ≠ q) → (q ∈ x ↔ q ∈ y)) :
    (polygonCount edge B x y : ZMod 2) = labelCount p₁ edge₁ P₁ ∅ x₁ y₁ := by
  classical
  rw [polygonCount, labelCount, card_eq_sum_ones]
  refine congrArg Nat.cast ((sum_faces_eq hedge hB
    (fun T => IsEmptyPolygon edge B 1 T x y ∨ IsEmptyPolygon edge B 2 T x y) fun _ => 1).trans ?_)
  rw [← card_eq_sum_ones]
  symm
  have hlabel : ∀ {S : Finset (Fin m × ZMod 4)}, pointLabels p₁ S = ∅ ↔ ∀ d ∈ S, d.1 ≠ p₁ :=
    fun {S} => by
      simp only [pointLabels, filter_eq_empty_iff, mem_univ, forall_const]
      exact ⟨fun H d hd e => H (x := d.2) (by rw [← e]; exact hd), fun H j hj => H _ hj rfl⟩
  refine card_bij (fun S _ => S.image (cornerMap ι)) (fun S hS => ?_) (fun S hS S' hS' e => ?_)
    fun T hT => ?_
  · obtain ⟨-, hU, hc, hl⟩ := mem_filter.1 hS
    exact mem_filter.2 ⟨mem_univ _, isFaceUnion_image h hedge₁ hU (hlabel.1 hl) hedge,
      (isEmptyPolygon_image_iff h hedge₁ hU (hlabel.1 hl) hedge hx hy hout).2 hc⟩
  · have hne := hlabel.1 (mem_filter.1 hS).2.2.2
    have hne' := hlabel.1 (mem_filter.1 hS').2.2.2
    have hsub : ∀ {A B : Finset (Fin m × ZMod 4)}, (∀ d ∈ A, d.1 ≠ p₁) → (∀ d ∈ B, d.1 ≠ p₁) →
        A.image (cornerMap ι) = B.image (cornerMap ι) → A ⊆ B := fun hA hB e d hd => by
      obtain ⟨b, hb, hbd⟩ := mem_image.1 (e ▸ mem_image_of_mem (cornerMap ι) hd)
      exact h.injOn_cornerMap (hB b hb) (hA d hd) hbd ▸ hb
    exact (hsub hne hne' e).antisymm (hsub hne' hne e.symm)
  obtain ⟨-, hU, hp⟩ := mem_filter.1 hT
  set S : Finset (Fin m × ZMod 4) := univ.filter fun d => d.1 ≠ p₁ ∧ cornerMap ι d ∈ T with hSdef
  have hne : ∀ d ∈ S, d.1 ≠ p₁ := fun d hd => (mem_filter.1 hd).2.1
  have hin : ∀ d ∈ S, IsInnerCorner p₁ edge₁ P₁ d := fun d hd => by
    obtain ⟨-, hd1, hd2⟩ := mem_filter.1 hd
    exact not_not.1 fun hn => hU.2 _ hd2 ((h.mem_iff d hd1).2 hn)
  have hfwd : ∀ d ∈ S, faceNext edge₁ d ∈ S := fun d hd => by
    obtain ⟨-, hd1, hd2⟩ := mem_filter.1 hd
    have hn : (edge₁ d).1 ≠ p₁ := fun e => (hin d hd).2 ((faceNext edge₁ d).2) (by
      rw [← e]; exact (mem_faceOf_iff hedge₁).2 ⟨1, rfl⟩)
    refine mem_filter.2 ⟨mem_univ _, hn, ?_⟩
    have := (hU.1 (cornerMap ι d)).2 hd2
    simpa [faceNext, cornerMap, h.edge_eq d hd1 hn] using this
  have hUS : IsFaceUnion edge₁ P₁ S :=
    ⟨fun d => ⟨mem_of_apply_mem (faceNext_injective hedge₁) hfwd, hfwd d⟩,
      fun d hd => (hin d hd).1⟩
  have hST : S.image (cornerMap ι) = T := by
    ext ⟨q, j⟩
    constructor
    · intro hm
      obtain ⟨d, hd, hde⟩ := mem_image.1 hm
      exact hde ▸ (mem_filter.1 hd).2.2
    · intro hm
      by_cases hr : ∃ p, p ≠ p₁ ∧ ι p = q
      · obtain ⟨p, hp, rfl⟩ := hr
        exact mem_image.2 ⟨(p, j), mem_filter.2 ⟨mem_univ _, hp, hm⟩, rfl⟩
      · push Not at hr
        exact absurd (h.mem_of_notMem q hr j) (hU.2 _ hm)
  refine ⟨S, mem_filter.2 ⟨mem_univ _, hUS, ?_, hlabel.2 hne⟩, hST⟩
  exact (isEmptyPolygon_image_iff h hedge₁ hUS hne hedge hx hy hout).1 (hST.symm ▸ hp)

end IsLeftEmbedding

end FloerTheory.BorderedUniqueness
