/-
The pentagon phases as a coboundary over the nerve of flux sectors.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.PhaseCocycle

/-!
# Comparison of associativity isomorphisms of flux sectors

Let the pentagons of chosen associativity isomorphisms of flux sectors fail by phases over the
4-simplices of the nerve of `Aut^br(C)`.  Every other associativity isomorphism of products of flux
sectors differs from the chosen one by a scalar, and where such isomorphisms satisfy the pentagon
the coboundary of these scalars is the phase.

* `FurtherTheory.SectorFamily.exists_isInduced`: two choices of sectors are joined by equivalences
  that carry all products through the same isomorphism to each other.
* `FurtherTheory.SectorFamily.IsProduct S c e`: `c` presents a product of module categories and
  carries the isomorphisms of the sectors through `e`.
* `FurtherTheory.FourthInvariant.AutSectors.exists_comparison`: the scalars and their coboundary.
-/

noncomputable section

namespace FurtherTheory

open TensorCat CategoryTheory CategoryTheory.Limits MonoidalCategory FourthInvariant

open SemisimpleModuleCat (TransportData)

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
  [inst : BraidedCategory C.carrier] [IsFusion k C.carrier]

/-- A presentation of a sector as the product of two sectors, as module categories, that carries
their isomorphisms `b ⊙ m ≅ F(b) ⊙ m` through `e`. -/
def SectorFamily.IsProduct {J : Type t} {L : Discrete J ⥤ BraidedAutGroupoid k C.carrier}
    (S : SectorFamily L) {i j l : J}
    (c : FinBimodCat.Composite (S.module i).revBimod (S.module j).revBimod (S.module l).revBimod)
    (e : L.obj ⟨i⟩ ⊗ L.obj ⟨j⟩ ⟶ L.obj ⟨l⟩) : Prop :=
  @SemisimpleModuleCat.IsModuleComposite k _ C (reverseBraiding C.carrier) _ _ _ c ∧ S.Carries c e

omit inst in
/-- When an associativity isomorphism is multiplied by a scalar, so is its comparison with another
one. -/
theorem change_scalar_smul {M₁ M₂ M₃ M₁₂ M₂₃ X M₁' M₂' M₃' M₁₂' M₂₃' X' : FinBimodCat k C C}
    {cP : FinBimodCat.Composite M₁ M₂ M₁₂} {cX : FinBimodCat.Composite M₁₂ M₃ X}
    {cQ : FinBimodCat.Composite M₂ M₃ M₂₃} {cY : FinBimodCat.Composite M₁ M₂₃ X}
    {cP' : FinBimodCat.Composite M₁' M₂' M₁₂'} {cX' : FinBimodCat.Composite M₁₂' M₃' X'}
    {cQ' : FinBimodCat.Composite M₂' M₃' M₂₃'} {cY' : FinBimodCat.Composite M₁' M₂₃' X'}
    {F₁ : M₁ ⟶ M₁'} {F₂ : M₂ ⟶ M₂'} {F₃ : M₃ ⟶ M₃'} {F₁₂ : M₁₂ ⟶ M₁₂'}
    {F₂₃ : M₂₃ ⟶ M₂₃'} {FX : X ⟶ X'} (hFX : FX.toFunctor.IsEquivalence)
    (hX : X.IsInvertible) {e : BimodClass.AssocIso cP cX cQ cY}
    {e' : BimodClass.AssocIso cP' cX' cQ' cY'}
    {θP : ∀ u v, F₁₂.toFunctor.obj ((cP.functor.functor.obj u).obj v) ≅
      (cP'.functor.functor.obj (F₁.toFunctor.obj u)).obj (F₂.toFunctor.obj v)}
    {θX : ∀ u v, FX.toFunctor.obj ((cX.functor.functor.obj u).obj v) ≅
      (cX'.functor.functor.obj (F₁₂.toFunctor.obj u)).obj (F₃.toFunctor.obj v)}
    {θQ : ∀ u v, F₂₃.toFunctor.obj ((cQ.functor.functor.obj u).obj v) ≅
      (cQ'.functor.functor.obj (F₂.toFunctor.obj u)).obj (F₃.toFunctor.obj v)}
    {θY : ∀ u v, FX.toFunctor.obj ((cY.functor.functor.obj u).obj v) ≅
      (cY'.functor.functor.obj (F₁.toFunctor.obj u)).obj (F₂₃.toFunctor.obj v)} {r β β' : kˣ}
    (h : ∀ m n x,
      FX.toFunctor.map (e.iso m n x).hom ≫ (θY m ((cQ.functor.functor.obj n).obj x)).hom ≫
          (cY'.functor.functor.obj (F₁.toFunctor.obj m)).map (θQ n x).hom =
        (β : k) • ((θX ((cP.functor.functor.obj m).obj n) x).hom ≫
          (cX'.functor.functor.map (θP m n).hom).app (F₃.toFunctor.obj x) ≫
            (e'.iso (F₁.toFunctor.obj m) (F₂.toFunctor.obj n) (F₃.toFunctor.obj x)).hom))
    (h' : ∀ m n x,
      FX.toFunctor.map ((e.smul r).iso m n x).hom ≫
          (θY m ((cQ.functor.functor.obj n).obj x)).hom ≫
            (cY'.functor.functor.obj (F₁.toFunctor.obj m)).map (θQ n x).hom =
        (β' : k) • ((θX ((cP.functor.functor.obj m).obj n) x).hom ≫
          (cX'.functor.functor.map (θP m n).hom).app (F₃.toFunctor.obj x) ≫
            (e'.iso (F₁.toFunctor.obj m) (F₂.toFunctor.obj n) (F₃.toFunctor.obj x)).hom)) :
    β' = r * β := by
  have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
  obtain ⟨p, hp⟩ := hX.exists_not_isZero
  obtain ⟨q, y, π, hπ⟩ := cX.exists_epi_pure p
  obtain ⟨m, n, π', hπ'⟩ := cP.exists_epi_pure q
  have := cX.epi_map_app π' y
  obtain ⟨_, _, -⟩ := FX.isRightExactLinear
  have hne : ¬ IsZero (FX.toFunctor.obj
      ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj y)) := fun h => by
    refine hp (IsZero.of_epi ((cX.functor.functor.map π').app y ≫ π)
      ((IsZero.iff_id_eq_zero _).2 (FX.toFunctor.map_injective ?_)))
    rw [CategoryTheory.Functor.map_id, Functor.map_zero]
    exact (IsZero.iff_id_eq_zero _).1 h
  have h₂ := h m n y
  have h₁ := h' m n y
  rw [BimodClass.AssocIso.smul_iso_hom, Functor.map_smul, Linear.smul_comp, h₂, smul_smul] at h₁
  exact Units.ext (BimodClass.smul_iso_hom_injective hne (θX ((cP.functor.functor.obj m).obj n) y ≪≫
    (cX'.functor.functor.mapIso (θP m n)).app (F₃.toFunctor.obj y) ≪≫
      e'.iso (F₁.toFunctor.obj m) (F₂.toFunctor.obj n) (F₃.toFunctor.obj y)) h₁.symm)

/-- **Flux sectors are joined to those of all autoequivalences** by equivalences that carry products
to products, when both carry the isomorphisms through the same isomorphism of autoequivalences. -/
theorem SectorFamily.exists_isInduced [IsAlgClosed k] [CharZero k] {J : Type t}
    {L : Discrete J ⥤ BraidedAutGroupoid k C.carrier} (S : SectorFamily L) (S' : AutSectors C) :
    ∃ Φ : ∀ i, (S.module i).revBimod ⟶ (S'.module (L.obj ⟨i⟩)).revBimod,
      (∀ i, (Φ i).toFunctor.IsEquivalence) ∧
        ∀ {i j l : J} {c : FinBimodCat.Composite (S.module i).revBimod (S.module j).revBimod
            (S.module l).revBimod}
          {c' : FinBimodCat.Composite (S'.module (L.obj ⟨i⟩)).revBimod
            (S'.module (L.obj ⟨j⟩)).revBimod (S'.module (L.obj ⟨l⟩)).revBimod} {e},
          @SemisimpleModuleCat.IsModuleComposite k _ C (reverseBraiding C.carrier) _ _ _ c →
            @SemisimpleModuleCat.IsModuleComposite k _ C (reverseBraiding C.carrier) _ _ _ c' →
              S.Carries c e → S'.Carries c' e → c.IsInduced c' (Φ i) (Φ j) (Φ l) := by
  obtain ⟨D⟩ := SectorFamily.nonempty_revData S
  obtain ⟨D'⟩ := SectorFamily.nonempty_revData S'
  have hC' := hasTrivialMugerCenter_reverseBraiding S.isNondegenerate.2
  have hS := S.isInvertible
  have hS' := S'.isInvertible
  let χ (i) := D.hom i ≫ inv (D'.hom (L.obj ⟨i⟩))
  choose Φ hΦ hΦ' hΦn using fun i => @TransportData.exists_equivalence_names k _ C
    (reverseBraiding C.carrier) _ _ (D.data i) (D'.data (L.obj ⟨i⟩)) _ _ _ hC'
    (@TransportData.isEquivalent_of_hom k _ _ _ C (reverseBraiding C.carrier) _ hC' _ _ (hS i)
      (hS' _) (D.data i) (D'.data (L.obj ⟨i⟩)) (χ i)) (χ i)
  refine ⟨Φ, hΦ', fun {i j l c c' e} hc hc' h h' => ?_⟩
  obtain ⟨ν, hν⟩ := @TransportData.exists_tensors k _ C (reverseBraiding C.carrier) _ _ _
    (D.data i) (D.data j) (D.data l) c
  obtain ⟨ν', hν'⟩ := @TransportData.exists_tensors k _ C (reverseBraiding C.carrier) _ _ _
    (D'.data (L.obj ⟨i⟩)) (D'.data (L.obj ⟨j⟩)) (D'.data (L.obj ⟨l⟩)) c'
  have hνT := (carries_iff D e hν).1 h
  have hνT' := (carries_iff D' e hν').1 h'
  obtain ⟨H, hH, hH'⟩ := FinBimodCat.Composite.exists_isInduced_isEquivalence
    c c' (Φ i) (Φ j) (hΦ' i) (hΦ' j)
  obtain ⟨u, hu⟩ := @TransportData.exists_names k _ C (reverseBraiding C.carrier) _ _
    (D.data l) (D'.data (L.obj ⟨l⟩)) H hH'
  have hn := @TransportData.tensors_naturality k _ C (reverseBraiding C.carrier) _ _ _ _ _ _
    (D.data i) (D.data j) (D.data l) (D'.data _) (D'.data _) (D'.data _) _ _ _ _ _ (hΦ i) hH' hH
    _ _ _ (hΦn i) (hΦn j) hu _ _ hν hν'
  obtain rfl : u = χ l := by
    rw [← cancel_epi ν, hn]
    simp only [χ, ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
    rw [← Category.assoc ν, hνT, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    rw [← cancel_mono (D'.hom (L.obj ⟨l⟩)), Category.assoc, hνT', Category.assoc,
      IsIso.inv_hom_id, Category.comp_id, tensorHom_comp_tensorHom_assoc]
    simp
  obtain ⟨i'⟩ := @TransportData.nonempty_iso_of_names k _ C (reverseBraiding C.carrier) _ _
    (D.data l) (D'.data (L.obj ⟨l⟩)) _ _ _ _ _ hC'
    (@SemisimpleModuleCat.isModuleFunctor_of_isInduced k _ C (reverseBraiding C.carrier) _ _ _ _ _ _
      _ _ _ _ _ hc hc' (hΦ i) (hΦ j) hH)
    (hΦ l) hH' (hΦ' l) hu (hΦn l)
  exact IsInducedFunctor.of_iso i' hH

/-- Flux sectors are invertible bimodule categories. -/
theorem SectorFamily.isInvertible_bimod [IsAlgClosed k] [CharZero k] {J : Type t}
    {L : Discrete J ⥤ BraidedAutGroupoid k C.carrier} (S : SectorFamily L) (j : J) :
    (S.module j).revBimod.IsInvertible :=
  @SemisimpleModuleCat.IsInvertible.toBimod k _ _ _ C (reverseBraiding C.carrier) _ (S.module j)
    (hasTrivialMugerCenter_reverseBraiding S.isNondegenerate.2) (S.isInvertible j)

namespace FourthInvariant.AutSectors

variable [IsAlgClosed k] [CharZero k] {S' : AutSectors C} {t' : S'.Identifications}
  {J : Type t} {L : Discrete J ⥤ BraidedAutGroupoid k C.carrier}

/-- **Associativity isomorphisms of products of flux sectors differ from chosen ones by scalars**,
and over a 4-simplex on which they satisfy the pentagon the coboundary of the scalars is the phase
by which the pentagon of the chosen ones fails. -/
theorem exists_comparison (S : SectorFamily L) (a' : t'.Associators) :
    ∃ β : ∀ {j₁ j₂ j₃ j₁₂ j₂₃ j : J}
        {cP : FinBimodCat.Composite (S.module j₁).revBimod (S.module j₂).revBimod
          (S.module j₁₂).revBimod}
        {cX : FinBimodCat.Composite (S.module j₁₂).revBimod (S.module j₃).revBimod
          (S.module j).revBimod}
        {cQ : FinBimodCat.Composite (S.module j₂).revBimod (S.module j₃).revBimod
          (S.module j₂₃).revBimod}
        {cY : FinBimodCat.Composite (S.module j₁).revBimod (S.module j₂₃).revBimod
          (S.module j).revBimod} {eP eX eQ eY},
        S.IsProduct cP eP → S.IsProduct cX eX → S.IsProduct cQ eQ → S.IsProduct cY eY →
          BimodClass.AssocIso cP cX cQ cY → kˣ,
      (∀ {j₁ j₂ j₃ j₁₂ j₂₃ j : J}
        {cP : FinBimodCat.Composite (S.module j₁).revBimod (S.module j₂).revBimod
          (S.module j₁₂).revBimod}
        {cX : FinBimodCat.Composite (S.module j₁₂).revBimod (S.module j₃).revBimod
          (S.module j).revBimod}
        {cQ : FinBimodCat.Composite (S.module j₂).revBimod (S.module j₃).revBimod
          (S.module j₂₃).revBimod}
        {cY : FinBimodCat.Composite (S.module j₁).revBimod (S.module j₂₃).revBimod
          (S.module j).revBimod} {eP eX eQ eY}
        (hP : S.IsProduct cP eP) (hX : S.IsProduct cX eX) (hQ : S.IsProduct cQ eQ)
        (hY : S.IsProduct cY eY) (a : BimodClass.AssocIso cP cX cQ cY) (r : kˣ),
          β hP hX hQ hY (a.smul r) = r * β hP hX hQ hY a) ∧
      ∀ (M : ∀ i j : Fin 5, i ≤ j → J)
        (t : ∀ {i j l : Fin 5} (p : i ≤ j) (q : j ≤ l),
          FinBimodCat.Composite (S.module (M i j p)).revBimod
            (S.module (M j l q)).revBimod (S.module (M i l (p.trans q))).revBimod)
        (e : ∀ {i j l : Fin 5} (p : i ≤ j) (q : j ≤ l),
          L.obj ⟨M i j p⟩ ⊗ L.obj ⟨M j l q⟩ ⟶ L.obj ⟨M i l (p.trans q)⟩)
        (ht : ∀ {i j l : Fin 5} (p : i ≤ j) (q : j ≤ l), S.IsProduct (t p q) (e p q))
        (a : ∀ {i j l m : Fin 5} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m),
          BimodClass.AssocIso (t p q) (t (p.trans q) r) (t q r) (t p (q.trans r)))
        (he he') {z z' : kˣ} (h₁ : (0 : Fin 5) ≤ 1) (h₂ : (1 : Fin 5) ≤ 2) (h₃ : (2 : Fin 5) ≤ 3)
        (h₄ : (3 : Fin 5) ≤ 4),
        (∀ u v m n, ((a (h₁.trans h₂) h₃ h₄).iso
              (((t h₁ h₂).functor.functor.obj u).obj v) m n).hom ≫
            ((a h₁ h₂ (h₃.trans h₄)).iso u v (((t h₃ h₄).functor.functor.obj m).obj n)).hom =
          (z : k) •
            (((t ((h₁.trans h₂).trans h₃) h₄).functor.functor.map
                ((a h₁ h₂ h₃).iso u v m).hom).app n ≫
              ((a h₁ (h₂.trans h₃) h₄).iso u (((t h₂ h₃).functor.functor.obj v).obj m) n).hom ≫
                ((t h₁ ((h₂.trans h₃).trans h₄)).functor.functor.obj u).map
                  ((a h₂ h₃ h₄).iso v m n).hom)) →
        IsPhase a' ⟨fun i j p => L.obj ⟨M i j p⟩, e, he, he'⟩ z' →
          z' * (β (ht _ _) (ht _ _) (ht _ _) (ht _ _) (a h₁ h₂ (h₃.trans h₄)) *
              β (ht _ _) (ht _ _) (ht _ _) (ht _ _) (a (h₁.trans h₂) h₃ h₄)) =
            z * (β (ht _ _) (ht _ _) (ht _ _) (ht _ _) (a h₂ h₃ h₄) *
              β (ht _ _) (ht _ _) (ht _ _) (ht _ _) (a h₁ (h₂.trans h₃) h₄) *
              β (ht _ _) (ht _ _) (ht _ _) (ht _ _) (a h₁ h₂ h₃)) := by
  have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
  obtain ⟨Φ, hΦ, hind⟩ := SectorFamily.exists_isInduced S S'
  have hθ : ∀ {i j l : J}
      {c : FinBimodCat.Composite (S.module i).revBimod (S.module j).revBimod (S.module l).revBimod}
      {e : L.obj ⟨i⟩ ⊗ L.obj ⟨j⟩ ⟶ L.obj ⟨l⟩}, S.IsProduct c e →
        ∃ θ, c.IsInducedIso (t'.1 e) (Φ i) (Φ j) (Φ l) θ :=
    fun h => hind h.1 (t'.2 _).1 h.2 (t'.2 _).2
  choose θ hθ using @hθ
  choose β hβ using fun {j₁ j₂ j₃ j₁₂ j₂₃ j : J}
      {cP : FinBimodCat.Composite (S.module j₁).revBimod (S.module j₂).revBimod
        (S.module j₁₂).revBimod}
      {cX : FinBimodCat.Composite (S.module j₁₂).revBimod (S.module j₃).revBimod
        (S.module j).revBimod}
      {cQ : FinBimodCat.Composite (S.module j₂).revBimod (S.module j₃).revBimod
        (S.module j₂₃).revBimod}
      {cY : FinBimodCat.Composite (S.module j₁).revBimod (S.module j₂₃).revBimod
        (S.module j).revBimod} {eP eX eQ eY}
      (hP : S.IsProduct cP eP) (hX : S.IsProduct cX eX) (hQ : S.IsProduct cQ eQ)
      (hY : S.IsProduct cY eY) (a : BimodClass.AssocIso cP cX cQ cY) =>
    BimodClass.AssocIso.exists_change_scalar_of_isEquivalence (hΦ j) (S.isInvertible_bimod j) a
      (a' eP eQ eX eY (SectorFamily.carries_assoc hP.1 a hP.2 hX.2 hQ.2 hY.2)) _ (hθ hP) _ (hθ hX) _
      (hθ hQ) _ (hθ hY)
  refine ⟨β, fun hP hX hQ hY a r => ?_,
    fun M t e ht a he he' z z' h₁ h₂ h₃ h₄ hz hz' => ?_⟩
  · exact change_scalar_smul (hΦ _) (S.isInvertible_bimod _) (hβ hP hX hQ hY a)
      (hβ hP hX hQ hY (a.smul r))
  · exact eq_mul_differential_order
      (M := fun {i j} p => (S.module (M i j p)).revBimod)
      (M' := fun {i j} p => (S'.module (L.obj ⟨M i j p⟩)).revBimod)
      (t := t) (t' := fun p q => t'.1 (e p q))
      (a := a) (a' := fun p q r => a' _ _ _ _ (he p q r))
      (fun p => S.isInvertible_bimod _)
      (fun p => Φ _) (fun p => hΦ _) (fun p q => θ (ht p q)) (fun p q => hθ (ht p q))
      (fun p q r => β (ht _ _) (ht _ _) (ht _ _) (ht _ _) (a p q r))
      (fun p q r u v m => hβ (ht _ _) (ht _ _) (ht _ _) (ht _ _) (a p q r) u v m)
      h₁ h₂ h₃ h₄ hz (hz' h₁ h₂ h₃ h₄)

end FourthInvariant.AutSectors

end FurtherTheory

end
