/-
The translated mirror image of products of divided powers.
-/
import Canon.Lemmas.FoamCategories.Invariance.MirrorDivided
import Canon.Lemmas.FoamCategories.Invariance.MirrorTranslate

/-!
# The translated mirror image of a product of divided powers

Moving the regions and rescaling the cups and caps fix the idempotents of products of divided
powers, so the translated mirror image of such an idempotent and the idempotent of the reversed
sequence absorb each other (`FoamCat.homMap_translated_divIdem_absorb`).
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c c' : X → I → kˣ}

/-- A map of algebras that carries the dots, crossings, units and counits over `lam` to those over
`lam'` carries the idempotents of sequences with divided powers along. -/
theorem algHom_seqIdem {lam lam' : X}
    (φ : PreCell k (Letter I) (Gen I X (LeftGen I X)) →ₐ[k]
      PreCell k (Letter I) (Gen I X (LeftGen I X)))
    (hd : ∀ u i v, φ (gen k α lam u (Gen.dot i) v) = gen k α lam' u (Gen.dot i) v)
    (hx : ∀ u i j v, φ (gen k α lam u (Gen.cross i j) v) = gen k α lam' u (Gen.cross i j) v)
    (hu : ∀ u i v, φ (gen k α lam u (Gen.unit i) v) = gen k α lam' u (Gen.unit i) v)
    (hn : ∀ u i v, φ (gen k α lam u (Gen.counit i) v) = gen k α lam' u (Gen.counit i) v)
    (w : List (ℤˣ × I × ℕ)) (u : List (Letter I)) :
    φ (seqIdem k α lam w u) = seqIdem k α lam' w u := by
  have hdot : ∀ ε i u v, φ (strandDot k α lam ε i u v) = strandDot k α lam' ε i u v := by
    intro ε i u v
    unfold strandDot
    split_ifs
    · exact hd _ _ _
    · simp only [map_mul, hd, hu, hn]
  have hcross : ∀ ε i u v, φ (strandCross k α lam ε i u v) = strandCross k α lam' ε i u v := by
    intro ε i u v
    unfold strandCross
    split_ifs
    · exact hx _ _ _ _
    · simp only [map_mul, hx, hu, hn]
  induction w generalizing u with
  | nil => exact map_one φ
  | cons s w ih =>
    simp only [seqIdem, blockIdem, stairDots, longCross, map_mul, map_smul, map_list_prod,
      List.map_map, Function.comp_def, map_pow, hdot, hcross, ih]

/-- Conjugating a class by an equality of 1-morphisms gives the class. -/
theorem eqToHom_conj_cell {L : Type*} {G : Type*} {Y : Type*} {actY : L → Y → Y} {reg : G → Y}
    {dom cod : G → List L} {R : Y → List L → List L → Set (PreCell k L G)}
    {a b : PresentedBicategory k actY reg dom cod R} {g g' : a ⟶ b} (e : g = g')
    {x x' : PreCell k L G} (hxx : x = x') (hx : x ∈ cells k actY reg dom cod a.as g.1 g.1)
    (hx' : x' ∈ cells k actY reg dom cod a.as g'.1 g'.1) :
    eqToHom e.symm ≫ cell g g x hx ≫ eqToHom e = cell g' g' x' hx' := by
  subst e hxx
  simp

variable {v : X}
  (hm' : IsMirror k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
    (relU α h Q c) (relU α h Q c') (fun lam => v - lam) (translatedMirrorGen α v)
    (translatedMirrorSign α c c' v))
  {w : List (ℤˣ × I × ℕ)} {lam mu : X}

/-- The reversed sequence leads from `v` minus the target to `v` minus the source. -/
theorem sub_add_wtDiv_reverse (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    v - mu + QuantumGroup.Udot.wtDiv α w.reverse = v - lam := by
  rw [sub_eq_add_neg, add_assoc, neg_add_wtDiv_reverse hw, ← sub_eq_add_neg]

/-- The translated mirror image of the 1-morphism of a sequence is that of the reversed
sequence. -/
theorem reverseHom_translated_divHom (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    reverseHom (R' := relU α h Q c') hm'.act_neg
        (divHom w lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
          (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) (relU α h Q c)) ⟶
            PresentedBicategory.mk mu) =
      divHom w.reverse (v - mu) (v - lam) (sub_add_wtDiv_reverse hw) :=
  Subtype.ext (plainWord_reverse w).symm

/-- The translated mirror image of the idempotent of a sequence and the idempotent of the
reversed sequence absorb each other. -/
theorem homMap_translated_divIdem_absorb (hv : ∀ i, h i v = 0)
    (hb : IsBubbleCompatible α h Q c) (hb' : IsBubbleCompatible α h Q c')
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    (hQ0 : ∀ i, Q i i = 0) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu)
    {E : (divHom w.reverse (v - mu) (v - lam) (sub_add_wtDiv_reverse hw) :
      (PresentedBicategory.mk (v - mu) : PresentedBicategory k (act α) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod) (relU α h Q c')) ⟶ PresentedBicategory.mk (v - lam)) ⟶
      divHom w.reverse (v - mu) (v - lam) (sub_add_wtDiv_reverse hw)}
    (hE : E = eqToHom (reverseHom_translated_divHom hm' hw).symm ≫
      hm'.homMap (KacMoody.divIdem w lam mu hw :
        (divHom w lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
          (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) (relU α h Q c)) ⟶
            PresentedBicategory.mk mu) ⟶ divHom w lam mu hw) ≫
        eqToHom (reverseHom_translated_divHom hm' hw)) :
    E ≫ KacMoody.divIdem w.reverse (v - mu) (v - lam) (sub_add_wtDiv_reverse hw) =
        KacMoody.divIdem w.reverse (v - mu) (v - lam) (sub_add_wtDiv_reverse hw) ∧
      KacMoody.divIdem w.reverse (v - mu) (v - lam) (sub_add_wtDiv_reverse hw) ≫ E = E := by
  subst hE
  have hm := isMirror_gen (k := k) α h Q c (fun mu i => (c (-mu) i)⁻¹) (fun _ _ => rfl) hQs
  obtain ⟨p₁, p₂⟩ := homMap_divIdem_absorb hm hQ0 hw rfl
  have hmem := seqIdem_mem_cells (k := k) (α := α) (regEx := (leftReg : LeftGen I X → X))
    (domEx := leftDom) (codEx := leftCod) lam w []
  have hS : mirrorCell k (mirrorGen α) (mirrorSign k) (seqIdem k α lam w []) ∈ cells k (act α)
      (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) (-mu) (plainWord w.reverse) (plainWord w.reverse) := by
    rw [plainWord_reverse]
    exact hm.mem_cells_of_eq (by rw [wordAct_plainWord, hw]) hmem
  have hS' : mirrorCell k (translatedMirrorGen α v) (translatedMirrorSign α c c' v)
      (seqIdem k α lam w []) ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) (v - mu) (plainWord w.reverse) (plainWord w.reverse) := by
    rw [plainWord_reverse]
    exact hm'.mem_cells_of_eq (by rw [wordAct_plainWord, hw]) hmem
  simp only [KacMoody.divIdem, IsMirror.homMap_cell] at p₁ p₂ ⊢
  erw [eqToHom_conj_cell (reverseHom_divHom hm hw) rfl _ hS, cell_comp_cell, cell_eq_cell_iff]
    at p₁ p₂
  erw [eqToHom_conj_cell (reverseHom_translated_divHom hm' hw) rfl _ hS', cell_comp_cell,
    cell_comp_cell, cell_eq_cell_iff, cell_eq_cell_iff]
  have hT : mirrorCell k (translatedMirrorGen α v) (translatedMirrorSign α c c' v)
      (seqIdem k α lam w []) = rescale (bubbleScale (fun nu i => (c (v - nu) i)⁻¹) c')
        (lift (act α) regionGen (-mu + v)
          (mirrorCell k (mirrorGen α) (mirrorSign k) (seqIdem k α lam w []))) := by
    rw [translatedMirror_eq_rescale_lift hmem, List.nil_append, wordAct_plainWord, hw,
      neg_add_eq_sub]
  have he : rescale (bubbleScale (fun nu i => (c (v - nu) i)⁻¹) c')
      (lift (act α) regionGen (-mu + v) (seqIdem k α (-mu) w.reverse [] :
        PreCell k (Letter I) (Gen I X (LeftGen I X)))) = seqIdem k α (v - mu) w.reverse [] := by
    rw [algHom_seqIdem (lam' := v - mu) (lift (act α) regionGen (-mu + v))
      (fun _ _ _ => by rw [lift_regionGen_dot, neg_add_eq_sub])
      (fun _ _ _ _ => by rw [lift_regionGen_cross, neg_add_eq_sub])
      (fun _ _ _ => by rw [lift_regionGen_unit, neg_add_eq_sub])
      (fun _ _ _ => by rw [lift_regionGen_counit, neg_add_eq_sub])]
    exact algHom_seqIdem _ (fun _ _ _ => rescale_bubbleScale_dot _ _ _ _ _ _)
      (fun _ _ _ _ => rescale_bubbleScale_cross _ _ _ _ _ _ _)
      (fun _ _ _ => rescale_bubbleScale_unit _ _ _ _ _ _)
      (fun _ _ _ => rescale_bubbleScale_counit _ _ _ _ _ _) _ _
  have push : ∀ {m : PreCell k (Letter I) (Gen I X (LeftGen I X))} {x y : List (Letter I)},
      m ∈ idealU α h Q (fun nu i => (c (-nu) i)⁻¹) (-mu) x y →
      rescale (bubbleScale (fun nu i => (c (v - nu) i)⁻¹) c')
        (lift (act α) regionGen (-mu + v) m) ∈ idealU α h Q c' (v - mu) x y := fun hm₀ => by
    rw [← neg_add_eq_sub mu v]
    exact (rescaling_bubbleScale (isBubbleCompatible_mirror v hb) hb').rescale_mem_ideal
      (lift_regionGen_mem_idealU hv (fun nu i => by simp only [sub_add_cancel_right]) hm₀)
  constructor
  · have := push p₁
    rwa [map_sub, map_sub, map_mul, map_mul, he, ← hT] at this
  · have := push p₂
    rwa [map_sub, map_sub, map_mul, map_mul, he, ← hT] at this

end FoamCat
