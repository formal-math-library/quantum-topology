/-
The exchange of the terms of two complexes of blocks of distant colours.
-/
import Canon.Lemmas.FoamCategories.Invariance.FarModels

/-!
# Exchanging the terms of complexes of blocks of distant colours

Of two complexes of blocks of distant colours the composites of the terms in the two orders are
isomorphic (`FoamCat.blockExchangeIso`), naturally in the two differentials
(`FoamCat.blockExchangeIso_natural_left`, `FoamCat.blockExchangeIso_natural_right`).
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory Idempotents KacMoody

noncomputable section

namespace FoamCat

section Zero

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B]
  {a b c : B}

/-- A composite with a zero object on the left is zero. -/
theorem isZero_karComp_left {P : Karoubi (Mat_ (a ⟶ b))} (Q : Karoubi (Mat_ (b ⟶ c)))
    (hP : Limits.IsZero P) : Limits.IsZero (karComp P Q) := by
  rw [Limits.IsZero.iff_id_eq_zero, ← karCompMap_id, (Limits.IsZero.iff_id_eq_zero P).1 hP]
  exact (AddMonoidHom.mk' (fun f : P ⟶ P => karCompMap f (𝟙 Q))
    fun f f' => karCompMap_add_left f f' _).map_zero

/-- A composite with a zero object on the right is zero. -/
theorem isZero_karComp_right (P : Karoubi (Mat_ (a ⟶ b))) {Q : Karoubi (Mat_ (b ⟶ c))}
    (hQ : Limits.IsZero Q) : Limits.IsZero (karComp P Q) := by
  rw [Limits.IsZero.iff_id_eq_zero, ← karCompMap_id, (Limits.IsZero.iff_id_eq_zero Q).1 hQ]
  exact (AddMonoidHom.mk' (fun g : Q ⟶ Q => karCompMap (𝟙 P) g)
    fun g g' => karCompMap_add_right _ g g').map_zero

/-- Isomorphic factors give isomorphic composites. -/
def karCompIsoOfIso {P P' : Karoubi (Mat_ (a ⟶ b))} {Q Q' : Karoubi (Mat_ (b ⟶ c))} (e : P ≅ P')
    (f : Q ≅ Q') : karComp P Q ≅ karComp P' Q' where
  hom := karCompMap e.hom f.hom
  inv := karCompMap e.inv f.inv
  hom_inv_id := by rw [← karCompMap_comp, e.hom_inv_id, f.hom_inv_id, karCompMap_id]
  inv_hom_id := by rw [← karCompMap_comp, e.inv_hom_id, f.inv_hom_id, karCompMap_id]

variable {P P' : Karoubi (Mat_ (a ⟶ b))} {R R' : Karoubi (Mat_ (a ⟶ b))}
  {Q Q' : Karoubi (Mat_ (b ⟶ c))} {S S' : Karoubi (Mat_ (b ⟶ c))}

/-- A morphism of the left factor between given forms of the factors. -/
theorem karCompMap_hom_left (e : P ≅ R) (e' : P' ≅ R') (f : Q ≅ S) (d : P ⟶ P') :
    karCompMap d (𝟙 Q) ≫ karCompMap e'.hom f.hom =
      karCompMap e.hom f.hom ≫ karCompMap (e.inv ≫ d ≫ e'.hom) (𝟙 S) := by
  simp [← karCompMap_comp]

/-- A morphism of the right factor between given forms of the factors. -/
theorem karCompMap_hom_right (e : P ≅ R) (f : Q ≅ S) (f' : Q' ≅ S') (d : Q ⟶ Q') :
    karCompMap (𝟙 P) d ≫ karCompMap e.hom f'.hom =
      karCompMap e.hom f.hom ≫ karCompMap (𝟙 R) (f.inv ≫ d ≫ f'.hom) := by
  simp [← karCompMap_comp]

/-- A morphism of the left factor back from given forms of the factors. -/
theorem karCompMap_inv_left (e : P ≅ R) (e' : P' ≅ R') (f : Q ≅ S) (d : P ⟶ P') :
    karCompMap (e.inv ≫ d ≫ e'.hom) (𝟙 S) ≫ karCompMap e'.inv f.inv =
      karCompMap e.inv f.inv ≫ karCompMap d (𝟙 Q) := by
  simp [← karCompMap_comp]

/-- A morphism of the right factor back from given forms of the factors. -/
theorem karCompMap_inv_right (e : P ≅ R) (f : Q ≅ S) (f' : Q' ≅ S') (d : Q ⟶ Q') :
    karCompMap (𝟙 R) (f.inv ≫ d ≫ f'.hom) ≫ karCompMap e.inv f'.inv =
      karCompMap e.inv f.inv ≫ karCompMap (𝟙 P) d := by
  simp [← karCompMap_comp]

/-- A square between conjugated morphisms. -/
theorem conj_comm {D : Type*} [Category D] {A A' E E' a a' b b' : D} {d : A ⟶ A'} {d' : E ⟶ E'}
    {u : A ⟶ a} {u' : A' ⟶ a'} {f : a ⟶ b} {f' : a' ⟶ b'} {v : b ⟶ E} {v' : b' ⟶ E'}
    {δ : a ⟶ a'} {δ' : b ⟶ b'} (h₁ : d ≫ u' = u ≫ δ) (h : δ ≫ f' = f ≫ δ')
    (h₂ : δ' ≫ v' = v ≫ d') : d ≫ u' ≫ f' ≫ v' = (u ≫ f ≫ v) ≫ d' := by
  rw [reassoc_of% h₁, reassoc_of% h, h₂]
  simp

end Zero

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)]
  {C : QuantumGroup.CartanDatum I} {hα : ∀ i j, h i (α j) = C.cartan i j}
  {hQ0 : ∀ i, Q i i = 0}
  {hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j))}
  {i j : I} {S : BlockShape k α h Q c i} {T : BlockShape k α h Q c j} {x y y' z : X}
  {K : CochainComplex (UdotHom k α h Q c C hα hQ0 hQ x y) ℤ}
  {L : CochainComplex (UdotHom k α h Q c C hα hQ0 hQ y z) ℤ}
  {L' : CochainComplex (UdotHom k α h Q c C hα hQ0 hQ x y') ℤ}
  {K' : CochainComplex (UdotHom k α h Q c C hα hQ0 hQ y' z) ℤ}
  (M : BlockModel S x y K) (N : BlockModel T y z L) (N' : BlockModel T x y' L')
  (M' : BlockModel S y' z K') (hd : IsDistant Q C i j)

omit [Fact (IsBubbleCompatible α h Q c)] in
/-- Sequences of two patterns of distant colours are distant. -/
theorem BlockShape.isDistantSeq (S : BlockShape k α h Q c i) (T : BlockShape k α h Q c j)
    (hd : IsDistant Q C i j) (p q : ℤ) : IsDistantSeq Q C (S.word p) (T.word q) :=
  fun s hs t ht => by rw [S.colour p s hs, T.colour q t ht]; exact hd

open scoped Classical in
/-- **The exchange of the terms in two degrees.** -/
def blockExchangeIso (p q : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    karComp (K.X p) (L.X q) ≅ karComp (L'.X q) (K'.X p) :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  if hpq : S.live p ∧ T.live q then
    karCompIsoOfIso (M.iso p hpq.1) (N.iso q hpq.2) ≪≫
      farExchangeIso C hα hQ0 hQ (S.isDistantSeq T hd p q) (M.weight p hpq.1) (N.weight q hpq.2)
        (N'.weight q hpq.2) (M'.weight p hpq.1) (S.qShift p) (T.qShift q) ≪≫
      (karCompIsoOfIso (N'.iso q hpq.2) (M'.iso p hpq.1)).symm
  else
    Limits.IsZero.iso
      ((not_and_or.1 hpq).elim (fun hp => isZero_karComp_left _ (M.isZero p hp))
        (fun hq => isZero_karComp_right _ (N.isZero q hq)))
      ((not_and_or.1 hpq).elim (fun hp => isZero_karComp_right _ (M'.isZero p hp))
        (fun hq => isZero_karComp_left _ (N'.isZero q hq)))

open scoped Classical in
/-- The exchange of two non-zero terms. -/
theorem blockExchangeIso_hom {p q : ℤ} (hp : S.live p) (hq : T.live q) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (blockExchangeIso M N N' M' hd p q).hom =
      karCompMap (M.iso p hp).hom (N.iso q hq).hom ≫
        (farExchangeIso C hα hQ0 hQ (S.isDistantSeq T hd p q) (M.weight p hp) (N.weight q hq)
          (N'.weight q hq) (M'.weight p hp) (S.qShift p) (T.qShift q)).hom ≫
        karCompMap (N'.iso q hq).inv (M'.iso p hp).inv :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  (congrArg Iso.hom (dif_pos (⟨hp, hq⟩ : S.live p ∧ T.live q))).trans rfl

/-- The exchange commutes with the differentials of the first factor. -/
theorem blockExchangeIso_natural_left {p p' : ℤ} (hp : p + 1 = p') (q : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    karCompMap (K.d p p') (𝟙 (L.X q)) ≫ (blockExchangeIso M N N' M' hd p' q).hom =
      (blockExchangeIso M N N' M' hd p q).hom ≫ karCompMap (𝟙 (L'.X q)) (K'.d p p') := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  by_cases hq : T.live q
  swap
  · exact (isZero_karComp_right _ (N.isZero q hq)).eq_of_src _ _
  by_cases hl : S.live p
  swap
  · exact (isZero_karComp_left _ (M.isZero p hl)).eq_of_src _ _
  by_cases hl' : S.live p'
  swap
  · exact (isZero_karComp_right _ (M'.isZero p' hl')).eq_of_tgt _ _
  have key := farExchangeIso_natural_left (C := C) (hα := hα) (hQ0 := hQ0) (hQ := hQ)
    (hWV := S.isDistantSeq T hd p q) (hW₁V := S.isDistantSeq T hd p' q)
    (hW := M.weight p hl) (hW₁ := M.weight p' hl') (hV := N.weight q hq) (hV' := N'.weight q hq)
    (hW' := M'.weight p hl) (hW₁' := M'.weight p' hl') (t := S.qShift p) (t₁ := S.qShift p')
    (t' := T.qShift q) (M := S.span p) (S.mem p p' hp hl hl')
    (fun l hlm => by
      obtain ⟨t, ht, e⟩ := exists_of_mem_plainWord hlm
      exact S.passes p p' hp hl hl' x l (by rw [e, T.colour q t ht]; exact hd.toIsFarPair))
    (M.entry p p' hp hl hl') (M'.entry p p' hp hl hl')
  rw [blockExchangeIso_hom M N N' M' hd hl' hq, blockExchangeIso_hom M N N' M' hd hl hq]
  exact conj_comm (karCompMap_hom_left (M.iso p hl) (M.iso p' hl') (N.iso q hq) (K.d p p')) key
    (karCompMap_inv_right (N'.iso q hq) (M'.iso p hl) (M'.iso p' hl') (K'.d p p'))

/-- The exchange commutes with the differentials of the second factor. -/
theorem blockExchangeIso_natural_right (p : ℤ) {q q' : ℤ} (hq : q + 1 = q') :
    letI := U.grading k α h Q c C hα hQ0 hQ
    karCompMap (𝟙 (K.X p)) (L.d q q') ≫ (blockExchangeIso M N N' M' hd p q').hom =
      (blockExchangeIso M N N' M' hd p q).hom ≫ karCompMap (L'.d q q') (𝟙 (K'.X p)) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  by_cases hp : S.live p
  swap
  · exact (isZero_karComp_left _ (M.isZero p hp)).eq_of_src _ _
  by_cases hl : T.live q
  swap
  · exact (isZero_karComp_right _ (N.isZero q hl)).eq_of_src _ _
  by_cases hl' : T.live q'
  swap
  · exact (isZero_karComp_left _ (N'.isZero q' hl')).eq_of_tgt _ _
  have key := farExchangeIso_natural_right (C := C) (hα := hα) (hQ0 := hQ0) (hQ := hQ)
    (hWV := S.isDistantSeq T hd p q) (hWV₁ := S.isDistantSeq T hd p q')
    (hW := M.weight p hp) (hV := N.weight q hl) (hV₁ := N.weight q' hl') (hV' := N'.weight q hl)
    (hV₁' := N'.weight q' hl') (hW' := M'.weight p hp) (t := S.qShift p) (t' := T.qShift q)
    (t₁' := T.qShift q') (N := T.span q) (T.mem q q' hq hl hl')
    (fun l hlm => by
      obtain ⟨t, ht, e⟩ := exists_of_mem_plainWord hlm
      exact T.passes q q' hq hl hl' x l (by rw [e, S.colour p t ht]; exact hd.toIsFarPair.symm))
    (N.entry q q' hq hl hl') (N'.entry q q' hq hl hl')
  rw [blockExchangeIso_hom M N N' M' hd hp hl', blockExchangeIso_hom M N N' M' hd hp hl]
  exact conj_comm (karCompMap_hom_right (M.iso p hp) (N.iso q hl) (N.iso q' hl') (L.d q q')) key
    (karCompMap_inv_left (N'.iso q hl) (N'.iso q' hl') (M'.iso p hp) (L'.d q q'))

end FoamCat

end
