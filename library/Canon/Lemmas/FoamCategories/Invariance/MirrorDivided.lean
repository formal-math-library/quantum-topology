/-
The mirror image in a vertical axis of products of divided powers.
-/
import Canon.Lemmas.FoamCategories.Invariance.MirrorStrands

/-!
# The mirror image of a product of divided powers

The mirror image of the idempotent `e_w` of a signed sequence with divided powers `w` is, up to
relations, the product of the mirror images of its blocks on the reversed sequence
(`FoamCat.mirrorU_seqOf_sub_mem`).  It absorbs the idempotent of the reversed sequence and is
absorbed by it (`FoamCat.homMap_divIdem_absorb`), so the two have isomorphic images.

* `FoamCat.reverseHom_divHom`: the word of the reversed sequence.
* `FoamCat.homMap_divIdem_absorb`: the absorption.
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c c' : X → I → kˣ}

omit [AddCommGroup X] in
/-- The plain word of the reversed sequence is the reversed plain word. -/
theorem plainWord_reverse (w : List (ℤˣ × I × ℕ)) :
    plainWord w.reverse = (plainWord w).reverse := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    simp [plainWord, List.flatMap_append] at ih ⊢
    rw [ih]

/-- The reversed sequence leads from minus the target to minus the source. -/
theorem neg_add_wtDiv_reverse {w : List (ℤˣ × I × ℕ)} {lam mu : X}
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    -mu + QuantumGroup.Udot.wtDiv α w.reverse = -lam := by
  rw [QuantumGroup.Udot.wtDiv, List.map_reverse, List.sum_reverse, ← hw,
    QuantumGroup.Udot.wtDiv]
  abel

section Seq

variable {Ex : Type*} (A : X → ℤˣ → I → ℕ → List (Letter I) → List (Letter I) →
  PreCell k (Letter I) (Gen I X Ex))

/-- The product of the blocks of a sequence with one letter more on the right. -/
theorem seqOf_append_singleton {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
    (hA : IsBlockFamily α regEx domEx codEx A) (s : ℤˣ × I × ℕ) (lam : X)
    (w : List (ℤˣ × I × ℕ)) (u : List (Letter I)) :
    seqOf A lam (w ++ [s]) u =
      whisk k [] (List.replicate s.2.2 (s.1, s.2.1))
          (seqOf A (wordAct (act α) (List.replicate s.2.2 (s.1, s.2.1)) lam) w u) *
        A lam s.1 s.2.1 s.2.2 (u ++ plainWord w) [] := by
  induction w generalizing u with
  | nil => simp [seqOf, plainWord]
  | cons t w ih =>
    rw [List.cons_append, seqOf, ih, seqOf, map_mul,
      hA.whisk_eq t.1 t.2.1 t.2.2 [] (List.replicate s.2.2 (s.1, s.2.1)) u (plainWord w) rfl]
    simp [plainWord, mul_assoc]

end Seq

variable (hm : IsMirror k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
  (relU α h Q c) (relU α h Q c') Neg.neg (mirrorGen α) (mirrorSign k))

include hm in
/-- The mirror image of a product of blocks is the product of the mirror images on the reversed
sequence, up to relations. -/
theorem mirrorU_seqOf_sub_mem {A : X → ℤˣ → I → ℕ → List (Letter I) → List (Letter I) →
      PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hA : IsBlockFamily α leftReg leftDom leftCod A) (lam : X) (w : List (ℤˣ × I × ℕ)) :
    mirrorU α (seqOf A lam w []) -
        seqOf (mirrorBlock α A) (-wordAct (act α) (plainWord w) lam) w.reverse [] ∈
      idealU α h Q c' (-wordAct (act α) (plainWord w) lam) (plainWord w).reverse
        (plainWord w).reverse := by
  have hA' := isBlockFamily_mirrorBlock hm hA
  induction w with
  | nil => simp [seqOf]
  | cons s w ih =>
    obtain ⟨r, hr⟩ : ∃ r, r = List.replicate s.2.2 (s.1, s.2.1) := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = -wordAct (act α) (plainWord (s :: w)) lam := ⟨_, rfl⟩
    have hpw : plainWord (s :: w) = r ++ plainWord w := by simp [plainWord, hr]
    have hM' : wordAct (act α) r M = -wordAct (act α) (plainWord w) lam := by
      have := wordAct_reverse (act_mirror (α := α)) r (wordAct (act α) (plainWord w) lam)
      rwa [hr, List.reverse_replicate, ← hr, ← wordAct_append, ← hpw, ← hM] at this
    have hb : mirrorU α (A lam s.1 s.2.1 s.2.2 [] (plainWord w)) =
        mirrorBlock α A M s.1 s.2.1 s.2.2 (plainWord w).reverse [] := by
      have := wordAct_reverse (act_mirror (α := α)) (plainWord (s :: w)) lam
      rw [← hM, hpw, List.reverse_append, hr, List.reverse_replicate] at this
      simp only [mirrorBlock, List.append_nil, List.reverse_nil, List.reverse_reverse, this,
        neg_neg]
    have hY : seqOf (mirrorBlock α A) (wordAct (act α) r M) w.reverse [] ∈ cells k (act α)
        (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) (wordAct (act α) r M)
          (plainWord w).reverse (plainWord w).reverse := by
      simpa [plainWord_reverse] using hA'.seqOf_mem_cells (wordAct (act α) r M) w.reverse []
    have hB : mirrorBlock α A M s.1 s.2.1 s.2.2 [] [] ∈ cells k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) M r r := by
      simpa [hr] using hA'.mem_cells M s.1 s.2.1 s.2.2 [] []
    have hB' : mirrorBlock α A M s.1 s.2.1 s.2.2 (plainWord w).reverse [] ∈ cells k (act α)
        (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) M ((plainWord w).reverse ++ r)
          ((plainWord w).reverse ++ r) := by
      simpa [hr] using hA'.mem_cells M s.1 s.2.1 s.2.2 (plainWord w).reverse []
    rw [← hM'] at ih
    have h1 := whisk_mem_ideal (a := M) [] r ih
    have h2 := comm_mem_ideal (R := relU α h Q c') (lam := M) hB hY
    rw [map_sub, List.nil_append] at h1
    rw [hA'.whisk_eq (lam := M) s.1 s.2.1 s.2.2 (plainWord w).reverse [] [] [] (wordAct_nil M),
      List.append_nil, List.append_nil] at h2
    have hs : seqOf A lam (s :: w) [] =
        A lam s.1 s.2.1 s.2.2 [] (plainWord w) * whisk k r [] (seqOf A lam w []) := by
      rw [seqOf, hA.whisk_seqOf, List.append_nil, List.nil_append, hr]
    have hs' : seqOf (mirrorBlock α A) M (s :: w).reverse [] =
        whisk k [] r (seqOf (mirrorBlock α A) (wordAct (act α) r M) w.reverse []) *
          mirrorBlock α A M s.1 s.2.1 s.2.2 (plainWord w).reverse [] := by
      rw [List.reverse_cons, seqOf_append_singleton _ hA', plainWord_reverse, ← hr,
        List.nil_append]
    rw [← hM, hs, hs', map_mul, hb, mirrorCell_whisk, List.reverse_nil, hr,
      List.reverse_replicate, ← hr, hpw, List.reverse_append, hr, List.reverse_replicate, ← hr]
    have h3 := add_mem (mul_mem_ideal_of_mem_cells' hB' h1) (neg_mem h2)
    rw [mul_sub, neg_sub, sub_add_sub_cancel] at h3
    exact h3

variable {lam mu : X} {w : List (ℤˣ × I × ℕ)}

/-- The mirror image of the 1-morphism of a sequence is that of the reversed sequence. -/
theorem reverseHom_divHom (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    reverseHom (R' := relU α h Q c') hm.act_neg
        (divHom w lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
          (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) (relU α h Q c)) ⟶
            PresentedBicategory.mk mu) =
      divHom w.reverse (-mu) (-lam) (neg_add_wtDiv_reverse hw) :=
  Subtype.ext (plainWord_reverse w).symm

/-- Conjugated to the 1-morphism of the reversed sequence, the mirror image of the idempotent of
a sequence and the idempotent of the reversed sequence absorb each other. -/
theorem homMap_divIdem_absorb (hQ0 : ∀ i, Q i i = 0)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu)
    {E : (divHom w.reverse (-mu) (-lam) (neg_add_wtDiv_reverse hw) :
      (PresentedBicategory.mk (-mu) : PresentedBicategory k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) (relU α h Q c')) ⟶ PresentedBicategory.mk (-lam)) ⟶
      divHom w.reverse (-mu) (-lam) (neg_add_wtDiv_reverse hw)}
    (hE : E = eqToHom (reverseHom_divHom hm hw).symm ≫
      hm.homMap (KacMoody.divIdem w lam mu hw :
        (divHom w lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
          (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) (relU α h Q c)) ⟶
            PresentedBicategory.mk mu) ⟶ divHom w lam mu hw) ≫
        eqToHom (reverseHom_divHom hm hw)) :
    E ≫ KacMoody.divIdem w.reverse (-mu) (-lam) (neg_add_wtDiv_reverse hw) =
        KacMoody.divIdem w.reverse (-mu) (-lam) (neg_add_wtDiv_reverse hw) ∧
      KacMoody.divIdem w.reverse (-mu) (-lam) (neg_add_wtDiv_reverse hw) ≫ E = E := by
  let f : (PresentedBicategory.mk (-mu) : PresentedBicategory k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) (relU α h Q c')) ⟶ PresentedBicategory.mk (-lam) :=
    divHom w.reverse (-mu) (-lam) (neg_add_wtDiv_reverse hw)
  have hB := isBlockFamily_blockIdem (k := k) (α := α) (regEx := (leftReg : LeftGen I X → X))
    (domEx := leftDom) (codEx := leftCod)
  have hM := isBlockFamily_mirrorBlock hm hB
  have hf : f.1 = [] ++ plainWord w.reverse := (List.nil_append _).symm
  have hloc : ∀ (ε : ℤˣ) (i : I) (m : ℕ) (u v : List (Letter I)),
      f.1 = u ++ List.replicate m (ε, i) ++ v →
        toEnd f (mirrorBlock α (blockIdem k α) (-mu) ε i m u v *
            blockIdem k α (-mu) ε i m u v) = toEnd f (blockIdem k α (-mu) ε i m u v) ∧
          toEnd f (blockIdem k α (-mu) ε i m u v *
            mirrorBlock α (blockIdem k α) (-mu) ε i m u v) =
              toEnd f (mirrorBlock α (blockIdem k α) (-mu) ε i m u v) :=
    fun ε i m u v hf' =>
      ⟨(hM.mul hB).toEnd_eq_of_sub_mem_ideal hB
          (fun nu => (mirrorBlock_blockIdem_mul_sub_mem hm hQ0 nu ε i m).1) f u v hf',
        (hB.mul hM).toEnd_eq_of_sub_mem_ideal hM
          (fun nu => (mirrorBlock_blockIdem_mul_sub_mem hm hQ0 nu ε i m).2) f u v hf'⟩
  have h1 := (hB.toEnd_seqOf_mul hM f w.reverse [] hf).trans
    ((hM.mul hB).toEnd_seqOf_congr hB f (fun ε i m u v hf' => (hloc ε i m u v hf').1) w.reverse []
      hf)
  have h2 := (hM.toEnd_seqOf_mul hB f w.reverse [] hf).trans
    ((hB.mul hM).toEnd_seqOf_congr hM f (fun ε i m u v hf' => (hloc ε i m u v hf').2) w.reverse []
      hf)
  have he : toEnd f (seqOf (blockIdem k α) (-mu) w.reverse []) =
      KacMoody.divIdem w.reverse (-mu) (-lam) (neg_add_wtDiv_reverse hw) := by
    rw [← seqIdem_eq_seqOf]
    exact toEnd_of_mem f _
  have hEm : E = toEnd f (seqOf (mirrorBlock α (blockIdem k α)) (-mu) w.reverse []) := by
    have hmem := seqIdem_mem_cells (k := k) (α := α) (regEx := (leftReg : LeftGen I X → X))
      (domEx := leftDom) (codEx := leftCod) lam w []
    have h3 := mirrorU_seqOf_sub_mem (c' := c') hm hB lam w
    rw [wordAct_plainWord, hw] at h3
    have hfv : f.1 = (plainWord w).reverse := plainWord_reverse w
    have hmir : mirrorU α (seqOf (blockIdem k α) lam w []) ∈ cells k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) (-mu) f.1 f.1 := by
      rw [hfv]
      refine hm.mem_cells_of_eq (by rw [wordAct_plainWord, hw]) ?_
      rw [← seqIdem_eq_seqOf]
      exact hmem
    rw [← hfv] at h3
    refine hE.trans (Eq.trans ?_ ((toEnd_eq_of_sub_mem f hmir h3)))
    rw [toEnd_of_mem f hmir]
    have key : ∀ {g g' : (PresentedBicategory.mk (-mu) : PresentedBicategory k (act α)
        (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) (relU α h Q c')) ⟶
          PresentedBicategory.mk (-lam)} (e : g = g')
        (x x' : PreCell k (Letter I) (Gen I X (LeftGen I X))) (_ : x = x')
        (hx : x ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
          (-mu) g.1 g.1)
        (hx' : x' ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
          (-mu) g'.1 g'.1),
        eqToHom e.symm ≫ cell g g x hx ≫ eqToHom e = cell g' g' x' hx' := by
      intro g g' e x x' hxx hx hx'
      subst e hxx
      simp
    rw [KacMoody.divIdem, hm.homMap_cell]
    exact key _ _ _ (congrArg (mirrorU α) (seqIdem_eq_seqOf k α lam w [])) _ hmir
  rw [he, ← hEm] at h1 h2
  exact ⟨h1, h2⟩

end FoamCat
