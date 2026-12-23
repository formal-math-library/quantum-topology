/-
The reflection of a Rickard complex.
-/
import Canon.Lemmas.FoamCategories.Invariance.NegatedComplex
import Canon.Lemmas.FoamCategories.Invariance.ReflectBlocks
import Canon.Lemmas.FoamCategories.Invariance.RickardOrder
import Canon.Lemmas.KacMoody.Canonical.ReflectionClasses

/-!
# The reflection of a Rickard complex

The reflection of the 2-morphisms keeps the divided powers and negates their shifts
(`FoamCat.reflectDivPowIso`).  It carries `T_i 1_λ`, with the degrees negated, to
`T_i^{-1} 1_λ` (`FoamCat.nonempty_negated_rickardComplex`).

## Main results

* `FoamCat.reflectDivPowIso`, `FoamCat.nonempty_negated_rickardComplex`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody Opposite

noncomputable section

namespace FoamCat

/-- The entry of the image of a morphism under a symmetry reversing the 2-morphisms, between
two further morphisms. -/
theorem singleEntry_completed_conj {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [Grading B] (S : Grading.Symmetry B) {a b : B} {f g f' g' : a ⟶ b} {s t s' t' : ℤ}
    {e : f ⟶ f} {he : e ≫ e = e} {hd : e ∈ Grading.deg f f 0} {d : g ⟶ g} {hd₁ : d ≫ d = d}
    {hd₂ : d ∈ Grading.deg g g 0} {e' : f' ⟶ f'} {he' : e' ≫ e' = e'}
    {hed' : e' ∈ Grading.deg f' f' 0} {d' : g' ⟶ g'} {hd₁' : d' ≫ d' = d'}
    {hd₂' : d' ∈ Grading.deg g' g' 0}
    (φ : Shifted.idemObj f s e he hd ⟶ Shifted.idemObj g t d hd₁ hd₂)
    (x : Shifted.idemObj g' t' d' hd₁' hd₂' ⟶ Shifted.idemObj g (-t) (S.dual d)
      ((S.dual_comp d d).symm.trans (congrArg S.dual hd₁)) (S.dual_mem hd₂))
    (y : Shifted.idemObj f (-s) (S.dual e) ((S.dual_comp e e).symm.trans (congrArg S.dual he))
      (S.dual_mem hd) ⟶ Shifted.idemObj f' s' e' he' hed') :
    singleEntry (x ≫ (S.completed (Shifted.mk a) (Shifted.mk b)).map φ.op ≫ y) =
      singleEntry x ≫ S.dual (singleEntry φ) ≫ singleEntry y := by
  let ψ : Shifted.idemObj g (-t) (S.dual d) ((S.dual_comp d d).symm.trans (congrArg S.dual hd₁))
      (S.dual_mem hd₂) ⟶ Shifted.idemObj f (-s) (S.dual e)
        ((S.dual_comp e e).symm.trans (congrArg S.dual he)) (S.dual_mem hd) :=
    (S.completed (Shifted.mk a) (Shifted.mk b)).map φ.op
  exact (singleEntry_comp x (ψ ≫ y)).trans (congrArg (_ ≫ ·) (singleEntry_comp ψ y))

/-- A square turned round by a contravariant functor, between two isomorphisms. -/
theorem map_turned_square {V : Type*} [Category V] (G : Vᵒᵖ ⥤ V) {A A' B B' P P' : V}
    (f : A ⟶ A') (g : B ⟶ B') (φ : B ⟶ A) (φ' : B' ⟶ A') (e : φ ≫ f = g ≫ φ')
    (θ : G.obj (op B) ≅ P) (θ' : G.obj (op B') ≅ P') (d : P' ⟶ P)
    (hθ : θ'.inv ≫ G.map g.op ≫ θ.hom = d) :
    G.map f.op ≫ G.map φ.op ≫ θ.hom = (G.map φ'.op ≫ θ'.hom) ≫ d := by
  rw [← hθ, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, ← G.map_comp, ← op_comp, e,
    op_comp, G.map_comp, Category.assoc]

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)]
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- The reflection on the completed category of 1-morphisms between two weights. -/
abbrev reflectCompleted (lam mu : X) :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  (U.reflectionSymmetry (c := c) C hα hQ0 hQ).completed (Shifted.mk (U.obj k α h Q c lam))
    (Shifted.mk (U.obj k α h Q c mu))

section Iso

variable {lam mu : X} (w : List (ℤˣ × I × ℕ))
  (hw : lam + QuantumGroup.Udot.wtDiv α w = mu)

/-- The reflection of a product of divided powers is the product with the opposite shift. -/
def reflectDivPowIso {t t' : ℤ} (ht : t + t' = 0) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (reflectCompleted C hα hQ0 hQ lam mu).obj
        (op (U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw t)) ≅
      U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw t' :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  let he := U.divIdem_comp_self k α h Q c hQ0 w lam mu hw
  let hd := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ w lam mu hw
  let hre : U.reflect (U.divIdem k α h Q c w lam mu hw) ≫
      U.reflect (U.divIdem k α h Q c w lam mu hw) =
        U.reflect (U.divIdem k α h Q c w lam mu hw) := by
    rw [← U.reflect_comp, he]
  let hrd := U.reflectionSymmetry_mem C hα hQ0 hQ hd
  let hLS := wordLong_comp_wordStair (k := k) (h := h) (Q := Q) (c := c) hQ0 w hw
  let hSL := wordStair_comp_wordLong (k := k) (h := h) (Q := Q) (c := c) hQ0 w hw
  { hom := idemMap (t := -(divShift C w + t)) (t' := divShift C w + t')
      (he := hre) (hd := hrd) (he' := he) (hd' := hd)
      (wordStair w hw ≫ U.divIdem k α h Q c w lam mu hw)
      (Grading.mem_of_eq (by linear_combination ht)
        (Grading.comp_mem (wordStair_mem_deg hα hQ0 hQ w hw) hd))
      (by simp only [← hSL, Category.assoc, reassoc_of% hLS, he])
    inv := idemMap (t := divShift C w + t') (t' := -(divShift C w + t))
      (he := he) (hd := hd) (he' := hre) (hd' := hrd)
      (U.divIdem k α h Q c w lam mu hw ≫ wordLong w hw)
      (Grading.mem_of_eq (by linear_combination -ht)
        (Grading.comp_mem hd (wordLong_mem_deg hα hQ0 hQ w hw)))
      (by simp only [← hSL, Category.assoc, reassoc_of% hLS, reassoc_of% he])
    hom_inv_id := singleEntry_injective ((singleEntry_comp _ _).trans (by
      refine Eq.trans ?_ singleEntry_id.symm
      show (wordStair w hw ≫ _) ≫ _ ≫ wordLong w hw = _
      simp only [Category.assoc, reassoc_of% he]
      rw [← hLS, Category.assoc, ← Category.assoc (wordStair w hw) (wordLong w hw), hSL, hre, hLS]))
    inv_hom_id := singleEntry_injective ((singleEntry_comp _ _).trans (by
      refine Eq.trans ?_ singleEntry_id.symm
      show (_ ≫ wordLong w hw) ≫ wordStair w hw ≫ _ = _
      simp only [Category.assoc, reassoc_of% hLS, he])) }

/-- The entry of a reflected morphism between these isomorphisms. -/
theorem divEntry_reflect_conj (w' : List (ℤˣ × I × ℕ))
    (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu) {t t₀ s s₀ : ℤ} (ht : t + t₀ = 0)
    (hs : s + s₀ = 0)
    (φ : U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ w' lam mu hw' s) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    divEntry ((reflectDivPowIso C hα hQ0 hQ w' hw' hs).inv ≫
        (reflectCompleted C hα hQ0 hQ lam mu).map φ.op ≫
          (reflectDivPowIso C hα hQ0 hQ w hw ht).hom) =
      (U.divIdem k α h Q c w' lam mu hw' ≫ wordLong w' hw') ≫ U.reflect (divEntry φ) ≫
        wordStair w hw ≫ U.divIdem k α h Q c w lam mu hw :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  singleEntry_completed_conj (U.reflectionSymmetry (c := c) C hα hQ0 hQ) φ
    (reflectDivPowIso C hα hQ0 hQ w' hw' hs).inv (reflectDivPowIso C hα hQ0 hQ w hw ht).hom

end Iso

/-- The reflection is linear. -/
theorem reflect_smul {p q : U k α h Q c} {f g : p ⟶ q} (r : k) (x : f ⟶ g) :
    U.reflect (r • x) = r • U.reflect x :=
  map_smul (Hom₂.flipMap (isReflection_gen α h Q c) p.as f.1 g.1) r x

section Rickard

variable (i : I) (lam : X)

/-- The blocks of `T_i^{-1} 1_λ` are those of `T_i 1_λ`, in the other order unless
`⟨h_i, λ⟩ = 0`. -/
theorem rickardInvSign_cases (m : ℤ) :
    rickardInvSign m = -rickardSign m ∨ rickardInvSign m = rickardSign m ∧ m = 0 := by
  unfold rickardInvSign rickardSign
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · exact Or.inl (by rw [if_neg (by omega), if_neg (by omega)])
  · exact Or.inr ⟨by simp, rfl⟩
  · exact Or.inl (by rw [if_pos hm, if_pos hm.le, neg_neg])

variable {k : Type w} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)] (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- The blocks in the two orders, compatibly with the cups, for the two signs. -/
theorem exists_invOrderIso (ε ε' : ℤˣ)
    (hε : ε' = -ε ∨ ε' = ε ∧ h i lam = 0) :
    letI := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
      (hQ := hQ) lam (lam - h i lam • α i)
    ∃ Φ : ∀ (a b : ℕ) (hab : (ε : ℤ) * h i lam = (b : ℤ) - a)
        (hab' : (ε' : ℤ) * h i lam = (a : ℤ) - b) (t : ℤ),
        blocksObj k α h Q c C hα hQ0 hQ ε' i lam b a hab' t ≅
          blocksObj k α h Q c C hα hQ0 hQ ε i lam a b hab t,
      ∀ (a b : ℕ) (hab : (ε : ℤ) * h i lam = (b : ℤ) - a)
        (hab' : (ε' : ℤ) * h i lam = (a : ℤ) - b) (t t' : ℤ)
        (ht : t - t' = (C.d i : ℤ)), ∃ u : kˣ,
        cupHom k α h Q c C hα hQ0 hQ hab' t t' ht ≫
            (Φ (a + 1) (b + 1) (succ_sub_succ h hab) (succ_sub_succ h hab') t').hom =
          (u : k) • ((Φ a b hab hab' t).hom ≫ cupHom k α h Q c C hα hQ0 hQ hab t t' ht) := by
  let _ := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
    (hQ := hQ) lam (lam - h i lam • α i)
  rcases hε with rfl | ⟨rfl, h0⟩
  · exact exists_orderIso ε
  · refine ⟨fun a b hab hab' t => eqToIso ?_, fun a b hab hab' t t' ht => ⟨1, ?_⟩⟩
    · obtain rfl : a = b := by rw [h0, mul_zero] at hab; omega
      rfl
    · obtain rfl : a = b := by rw [h0, mul_zero] at hab; omega
      simp

/-- A reflected multiple of the cup between two blocks is a multiple of the cap. -/
theorem exists_reflect_cupHom {ε : ℤˣ} {a b : ℕ} (hab : (ε : ℤ) * h i lam = (b : ℤ) - a)
    {t t' s s' : ℤ} (ht : t - t' = (C.d i : ℤ)) (hts : t + s = 0) (hts' : t' + s' = 0) (r : kˣ) :
    letI := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
      (hQ := hQ) lam (lam - h i lam • α i)
    ∃ u : kˣ, (reflectDivPowIso C hα hQ0 hQ _ (add_wtDiv_twoBlock α h (succ_sub_succ h hab))
        hts').inv ≫ (reflectCompleted C hα hQ0 hQ lam (lam - h i lam • α i)).map
          ((r : k) • cupHom k α h Q c C hα hQ0 hQ hab t t' ht).op ≫
            (reflectDivPowIso C hα hQ0 hQ _ (add_wtDiv_twoBlock α h hab) hts).hom =
      (u : k) • capHom k α h Q c C hα hQ0 hQ hab s' s (by linear_combination ht - hts + hts') := by
  let _ := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
    (hQ := hQ) lam (lam - h i lam • α i)
  let _ := U.grading k α h Q c C hα hQ0 hQ
  obtain ⟨u, hu⟩ := exists_reflect_blocksCup (α := α) (k := k) (h := h) (Q := Q) (c := c) hQ0 hab
  refine ⟨r * u, singleEntry_injective (he := U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)
    (hd := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ _ _ _)
    (he' := U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)
    (hd' := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ _ _ _) ?_⟩
  refine (divEntry_reflect_conj (c := c) C hα hQ0 hQ _ _ _ _ hts hts' _).trans ?_
  show (_ ≫ _) ≫ U.reflect ((r : k) • blocksCup k α h Q c ε i lam a b hab) ≫ _ ≫ _ =
    ((r * u : kˣ) : k) • blocksCap k α h Q c ε i lam a b hab
  rw [reflect_smul]
  rw [Category.assoc, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, hu, smul_smul,
    Units.val_mul]

/-- One differential of the reflected `T_i 1_λ`, with the blocks in the two orders. -/
theorem exists_reflect_step {ε ε' : ℤˣ} {a b : ℕ} (hab : (ε : ℤ) * h i lam = (b : ℤ) - a)
    (hab' : (ε' : ℤ) * h i lam = (a : ℤ) - b) {t t' s s' : ℤ} (ht : t - t' = (C.d i : ℤ))
    (hts : t + s = 0) (hts' : t' + s' = 0)
    (φ : blocksObj k α h Q c C hα hQ0 hQ ε' i lam b a hab' t ≅
      blocksObj k α h Q c C hα hQ0 hQ ε i lam a b hab t)
    (φ' : blocksObj k α h Q c C hα hQ0 hQ ε' i lam (b + 1) (a + 1) (succ_sub_succ h hab') t' ≅
      blocksObj k α h Q c C hα hQ0 hQ ε i lam (a + 1) (b + 1) (succ_sub_succ h hab) t') (u : kˣ) :
    letI := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
      (hQ := hQ) lam (lam - h i lam • α i)
    cupHom k α h Q c C hα hQ0 hQ hab' t t' ht ≫ φ'.hom =
        (u : k) • (φ.hom ≫ cupHom k α h Q c C hα hQ0 hQ hab t t' ht) →
      ∃ v : kˣ, (reflectCompleted C hα hQ0 hQ lam (lam - h i lam • α i)).map
          (cupHom k α h Q c C hα hQ0 hQ hab t t' ht).op ≫
          ((reflectCompleted C hα hQ0 hQ lam (lam - h i lam • α i)).mapIso φ.op ≪≫
            reflectDivPowIso C hα hQ0 hQ _ (add_wtDiv_twoBlock α h hab') hts).hom =
        (v : k) • (((reflectCompleted C hα hQ0 hQ lam (lam - h i lam • α i)).mapIso φ'.op ≪≫
            reflectDivPowIso C hα hQ0 hQ _ (add_wtDiv_twoBlock α h (succ_sub_succ h hab'))
              hts').hom ≫
          capHom k α h Q c C hα hQ0 hQ hab' s' s (by linear_combination ht - hts + hts')) := by
  let _ := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
    (hQ := hQ) lam (lam - h i lam • α i)
  intro hu
  let G := reflectCompleted C hα hQ0 hQ (c := c) lam (lam - h i lam • α i)
  let θ := reflectDivPowIso C hα hQ0 hQ (c := c) _ (add_wtDiv_twoBlock α h hab') hts
  let θ' := reflectDivPowIso C hα hQ0 hQ (c := c) _
    (add_wtDiv_twoBlock α h (succ_sub_succ h hab')) hts'
  obtain ⟨v, hv⟩ := exists_reflect_cupHom C hα i lam hQ0 hQ (c := c) hab' ht hts hts' u⁻¹
  refine ⟨v, ?_⟩
  have e : φ.hom ≫ cupHom k α h Q c C hα hQ0 hQ hab t t' ht =
      (((u⁻¹ : kˣ) : k) • cupHom k α h Q c C hα hQ0 hQ hab' t t' ht) ≫ φ'.hom := by
    rw [Linear.smul_comp, hu, smul_smul, Units.inv_mul, one_smul]
  exact (map_turned_square G _ _ _ _ e θ θ' _ hv).trans (Linear.comp_smul _ _ _ _ _ _)

/-- The terms of the reflected `T_i 1_λ`, compatibly with the differentials. -/
theorem exists_reflect_terms :
    letI := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
      (hQ := hQ) lam (lam - h i lam • α i)
    ∃ η : ∀ s : ℕ, (reflectCompleted C hα hQ0 hQ lam (lam - h i lam • α i)).obj
        (op (blocksObj k α h Q c C hα hQ0 hQ (rickardSign (h i lam)) i lam
          ((h i lam).natAbs + s) s (rickardSign_mul _ s) (-((C.d i : ℤ) * s)))) ≅
      blocksObj k α h Q c C hα hQ0 hQ (rickardInvSign (h i lam)) i lam s ((h i lam).natAbs + s)
        (rickardInvSign_mul _ s) ((C.d i : ℤ) * s),
      ∀ s : ℕ, ∃ v : kˣ, (reflectCompleted C hα hQ0 hQ lam (lam - h i lam • α i)).map
          (cupHom k α h Q c C hα hQ0 hQ (rickardSign_mul (h i lam) s) (-((C.d i : ℤ) * s))
            (-((C.d i : ℤ) * (s + 1 : ℕ))) (by push_cast; ring)).op ≫ (η s).hom =
        (v : k) • ((η (s + 1)).hom ≫ capHom k α h Q c C hα hQ0 hQ
          (rickardInvSign_mul (h i lam) s) ((C.d i : ℤ) * (s + 1 : ℕ)) ((C.d i : ℤ) * s)
          (by push_cast; ring)) := by
  let _ := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
    (hQ := hQ) lam (lam - h i lam • α i)
  obtain ⟨Φ, hΦ⟩ := exists_invOrderIso C hα i lam hQ0 hQ (c := c) (rickardSign (h i lam))
    (rickardInvSign (h i lam)) (rickardInvSign_cases (h i lam))
  refine ⟨fun s => (reflectCompleted C hα hQ0 hQ lam (lam - h i lam • α i)).mapIso
      (Φ _ s (rickardSign_mul _ s) (rickardInvSign_mul _ s) _).op ≪≫
    reflectDivPowIso C hα hQ0 hQ _ (add_wtDiv_twoBlock α h (rickardInvSign_mul (h i lam) s))
      (neg_add_cancel _), fun s => ?_⟩
  have ht : -((C.d i : ℤ) * s) - -((C.d i : ℤ) * (s + 1 : ℕ)) = C.d i := by push_cast; ring
  exact (hΦ ((h i lam).natAbs + s) s (rickardSign_mul (h i lam) s) (rickardInvSign_mul (h i lam) s)
    (-((C.d i : ℤ) * s)) (-((C.d i : ℤ) * (s + 1 : ℕ))) ht).elim fun u hu =>
      exists_reflect_step C hα i lam hQ0 hQ (c := c) (rickardSign_mul (h i lam) s)
        (rickardInvSign_mul (h i lam) s) ht (neg_add_cancel _) (neg_add_cancel _)
        (Φ ((h i lam).natAbs + s) s (rickardSign_mul _ s) (rickardInvSign_mul _ s) _)
        (Φ ((h i lam).natAbs + s + 1) (s + 1) (succ_sub_succ h (rickardSign_mul _ s))
          (succ_sub_succ h (rickardInvSign_mul _ s)) _) u hu

/-- **The reflection of `T_i 1_λ`**, with the degrees negated, is `T_i^{-1} 1_λ`. -/
theorem nonempty_negated_rickardComplex :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Nonempty (negatedComplex (reflectCompleted C hα hQ0 hQ lam (lam - h i lam • α i))
        (rickardComplex k α h Q c C hα hQ0 hQ i lam) ≅
      rickardComplexInv k α h Q c C hα hQ0 hQ i lam) := by
  let _ := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
    (hQ := hQ) lam (lam - h i lam • α i)
  let G := reflectCompleted C hα hQ0 hQ (c := c) lam (lam - h i lam • α i)
  exact (exists_reflect_terms C hα i lam hQ0 hQ (c := c)).elim fun η hη => by
    refine nonempty_iso_of_units (k := k) _ _ (fun p => match p with
      | .ofNat 0 => η 0
      | .ofNat (_ + 1) => (Functor.map_isZero G
          (isZero_reflectZero k α h Q c C hα hQ0 hQ i lam).op).iso
            (isZero_reflectZero k α h Q c C hα hQ0 hQ i lam)
      | .negSucc s => η (s + 1)) fun p => ?_
    rcases p with p | (_ | s)
    · exact ⟨1, (isZero_reflectZero k α h Q c C hα hQ0 hQ i lam).eq_of_tgt _ _⟩
    · refine (hη 0).elim fun v hv => ⟨v, ?_⟩
      exact ((congrArg (fun z => G.map (Quiver.Hom.op z) ≫ (η 0).hom)
        (CochainComplex.of_d (rickardTerm k α h Q c C hα hQ0 hQ i lam)
          (rickardDiff k α h Q c C hα hQ0 hQ i lam) (Int.ofNat 0))).trans hv).trans
        (congrArg (fun z => (v : k) • ((η (0 + 1)).hom ≫ z))
          (CochainComplex.of_d (rickardInvTerm k α h Q c C hα hQ0 hQ i lam)
            (rickardInvDiff k α h Q c C hα hQ0 hQ i lam) (Int.negSucc 0)).symm)
    · refine (hη (s + 1)).elim fun v hv => ⟨v, ?_⟩
      exact ((congrArg (fun z => G.map (Quiver.Hom.op z) ≫ (η (s + 1)).hom)
        (CochainComplex.of_d (rickardTerm k α h Q c C hα hQ0 hQ i lam)
          (rickardDiff k α h Q c C hα hQ0 hQ i lam) (Int.ofNat (s + 1)))).trans hv).trans
        (congrArg (fun z => (v : k) • ((η (s + 1 + 1)).hom ≫ z))
          (CochainComplex.of_d (rickardInvTerm k α h Q c C hα hQ0 hQ i lam)
            (rickardInvDiff k α h Q c C hα hQ0 hQ i lam) (Int.negSucc (s + 1))).symm)

end Rickard

end FoamCat

end
