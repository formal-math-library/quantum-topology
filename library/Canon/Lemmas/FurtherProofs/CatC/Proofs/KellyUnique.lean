/-
Uniqueness of Kelly products.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.DeligneKellyGenerators
import Canon.Lemmas.FurtherProofs.CatC.Proofs.KellyEquiv

/-!
# Uniqueness of Kelly products

A Kelly product of two variables is equivalent to every Deligne–Kelly product of these.

## Main results

* `FurtherProofs.CatC.IsKelly.exists_isEquivalence`
-/

open CategoryTheory CategoryTheory.Limits HigherFusion TensorCat

namespace FurtherProofs.CatC

/-- Right exact functors on a Kelly product are isomorphic when their restrictions are. -/
theorem IsKelly.nonempty_iso {ι : Type} {A : ι → Type} [∀ i, SmallCategory (A i)]
    [∀ i, Preadditive (A i)] [∀ i, Linear ℂ (A i)] {S : Set ι} {K : Type*} [Category.{0} K]
    [Preadditive K] [Linear ℂ K] {q : (∀ i, A i) ⥤ K} (hq : IsKelly S q) {E : Type 1}
    [Category.{0} E] [Preadditive E] [Linear ℂ E] {G G' : K ⥤ E} (hG : IsRex G) (hG' : IsRex G')
    (e : q ⋙ G ≅ q ⋙ G') : Nonempty (G ≅ G') := by
  obtain ⟨α, hα⟩ := (hq.bijective_whiskerLeft hG hG').2 e.hom
  obtain ⟨β, hβ⟩ := (hq.bijective_whiskerLeft hG' hG).2 e.inv
  exact ⟨⟨α, β, (hq.bijective_whiskerLeft hG hG).1 (by simp [hα, hβ]),
    (hq.bijective_whiskerLeft hG' hG').1 (by simp [hα, hβ])⟩⟩

variable {A : Fin 2 → Type} [∀ i, SmallCategory (A i)] {C D : Type 1} [Category.{0} C]
  [Category.{0} D] (e₁ : A 0 ⥤ C) (e₂ : A 1 ⥤ D)

/-- Two functors as a functor of two variables. -/
abbrev pair : (∀ i, A i) ⥤ C × D :=
  (Pi.eval A 0 ⋙ e₁).prod' (Pi.eval A 1 ⋙ e₂)

variable [e₁.IsEquivalence] [e₂.IsEquivalence]

theorem isEquivalence_pair : (pair e₁ e₂).IsEquivalence where
  faithful := ⟨fun h => funext (Fin.forall_fin_two.2
    ⟨e₁.map_injective (congrArg Prod.fst h), e₂.map_injective (congrArg Prod.snd h)⟩)⟩
  full := ⟨fun f => ⟨Fin.cons (e₁.preimage f.1) (Fin.cons (e₂.preimage f.2) finZeroElim),
    Prod.ext (e₁.map_preimage f.1) (e₂.map_preimage f.2)⟩⟩
  essSurj := ⟨fun z => ⟨Fin.cons (e₁.objPreimage z.1) (Fin.cons (e₂.objPreimage z.2) finZeroElim),
    ⟨(e₁.objObjPreimageIso z.1).prod (e₂.objObjPreimageIso z.2)⟩⟩⟩

variable [∀ i, Preadditive (A i)] [∀ i, Linear ℂ (A i)] [Preadditive C] [Linear ℂ C] [Preadditive D]
  [Linear ℂ D] [e₁.Additive] [e₁.Linear ℂ] [e₂.Additive] [e₂.Linear ℂ] {S : Set (Fin 2)}
  {P : Type 1} [Category.{0} P] [Preadditive P] [Linear ℂ P]

/-- Functors that are right exact in each of two variables. -/
theorem isMultiRex_pair {T : C ⥤ D ⥤ P} (hT : rexBifunctors ℂ C D P T) (hS : ∀ i, i ∈ S) :
    IsMultiRex S (pair e₁ e₂ ⋙ Functor.uncurry.obj T) where
  isRex i _ := by
    revert i
    refine Fin.forall_fin_two.2 ⟨fun _ φ hφ => ?_, fun _ φ hφ => ?_⟩
    · obtain ⟨a⟩ := hφ.eval
      obtain ⟨b, ⟨b'⟩⟩ := hφ.const 1 (by decide)
      obtain ⟨h₁, h₂, h₃⟩ := hT.2 (e₂.obj b)
      let i : e₁ ⋙ T.flip.obj (e₂.obj b) ≅
          e₁.prod' ((Functor.const _).obj (e₂.obj b)) ⋙ Functor.uncurry.obj T :=
        NatIso.ofComponents (fun _ => Iso.refl _) (by simp)
      exact ((IsRex.of_isEquivalence e₁).comp ⟨h₁, h₂, h₃⟩).of_iso (i ≪≫ Functor.isoWhiskerRight
        ((prodFunctorToFunctorProd _ _ _).mapIso ((Functor.isoWhiskerRight a.symm e₁).prod
          ((Functor.constComp _ b e₂).symm ≪≫ Functor.isoWhiskerRight b'.symm e₂)))
            (Functor.uncurry.obj T))
    · obtain ⟨a⟩ := hφ.eval
      obtain ⟨b, ⟨b'⟩⟩ := hφ.const 0 (by decide)
      obtain ⟨h₁, h₂, h₃⟩ := hT.1 (e₁.obj b)
      let i : e₂ ⋙ T.obj (e₁.obj b) ≅
          ((Functor.const _).obj (e₁.obj b)).prod' e₂ ⋙ Functor.uncurry.obj T :=
        NatIso.ofComponents (fun _ => Iso.refl _) (by simp)
      exact ((IsRex.of_isEquivalence e₂).comp ⟨h₁, h₂, h₃⟩).of_iso (i ≪≫ Functor.isoWhiskerRight
        ((prodFunctorToFunctorProd _ _ _).mapIso (((Functor.constComp _ b e₁).symm ≪≫
          Functor.isoWhiskerRight b'.symm e₁).prod (Functor.isoWhiskerRight a.symm e₂)))
            (Functor.uncurry.obj T))
  isIso_map f hf := by
    have : IsIso ((pair e₁ e₂).map f) := (isIso_prod_iff _ _).2
      ⟨have := hf 0 (hS 0); inferInstanceAs (IsIso (e₁.map (f 0))),
        have := hf 1 (hS 1); inferInstanceAs (IsIso (e₂.map (f 1)))⟩
    exact inferInstanceAs (IsIso ((Functor.uncurry.obj T).map ((pair e₁ e₂).map f)))

/-- A functor of two variables that is right exact in each. -/
theorem rexBifunctors_pair {q : (∀ i, A i) ⥤ P} (hq : IsMultiRex S q) (hS : ∀ i, i ∈ S)
    {w : C × D ⥤ ∀ i, A i} (ε : w ⋙ pair e₁ e₂ ≅ 𝟭 _) :
    rexBifunctors ℂ C D P (Functor.curry.obj (w ⋙ q)) := by
  refine ⟨fun c => ?_, fun d => ?_⟩
  · have h : IsSlot 1 (e₂ ⋙ Prod.sectR c D ⋙ w) :=
      ⟨⟨Functor.fullyFaithfulCancelRight e₂ (Functor.isoWhiskerLeft (e₂ ⋙ Prod.sectR c D)
        (Functor.isoWhiskerRight ε (CategoryTheory.Prod.snd C D)))⟩,
      Fin.forall_fin_two.2 ⟨fun _ => ⟨e₁.objPreimage c, ⟨Functor.fullyFaithfulCancelRight e₁
        (Functor.isoWhiskerLeft (e₂ ⋙ Prod.sectR c D)
          (Functor.isoWhiskerRight ε (CategoryTheory.Prod.fst C D)) ≪≫
            (Functor.const (A 1)).mapIso (e₁.objObjPreimageIso c).symm ≪≫
              (Functor.constComp (A 1) (e₁.objPreimage c) e₁).symm)⟩⟩, fun h => (h rfl).elim⟩⟩
    obtain ⟨h₁, h₂, h₃⟩ := ((IsRex.inv e₂).comp (hq.isRex 1 (hS 1) _ h)).of_iso
      (Functor.isoWhiskerRight e₂.asEquivalence.counitIso (Prod.sectR c D ⋙ w ⋙ q))
    exact ⟨h₁, h₂, h₃⟩
  · have h : IsSlot 0 (e₁ ⋙ Prod.sectL C d ⋙ w) :=
      ⟨⟨Functor.fullyFaithfulCancelRight e₁ (Functor.isoWhiskerLeft (e₁ ⋙ Prod.sectL C d)
        (Functor.isoWhiskerRight ε (CategoryTheory.Prod.fst C D)))⟩,
      Fin.forall_fin_two.2 ⟨fun h => (h rfl).elim, fun _ => ⟨e₂.objPreimage d,
        ⟨Functor.fullyFaithfulCancelRight e₂ (Functor.isoWhiskerLeft (e₁ ⋙ Prod.sectL C d)
          (Functor.isoWhiskerRight ε (CategoryTheory.Prod.snd C D)) ≪≫
            (Functor.const (A 0)).mapIso (e₂.objObjPreimageIso d).symm ≪≫
              (Functor.constComp (A 0) (e₂.objPreimage d) e₂).symm)⟩⟩⟩⟩
    obtain ⟨h₁, h₂, h₃⟩ := ((IsRex.inv e₁).comp (hq.isRex 0 (hS 0) _ h)).of_iso
      (Functor.isoWhiskerRight e₁.asEquivalence.counitIso (Prod.sectL C d ⋙ w ⋙ q))
    exact ⟨h₁, h₂, h₃⟩

/-- **Kelly products of two variables** are equivalent to the Deligne–Kelly products of these. -/
theorem IsKelly.exists_isEquivalence {K : Type*} [Category.{0} K] [Preadditive K] [Linear ℂ K]
    {q : (∀ i, A i) ⥤ K} (hq : IsKelly S q) (hS : ∀ i, i ∈ S) {L : Type 1} [Category.{0} L]
    [Preadditive L] [Linear ℂ L] [HasFiniteColimits L] {u : K ⥤ L} [u.IsEquivalence] (hu : IsRex u)
    {T : C ⥤ D ⥤ P} (hT : IsDeligneKellyProduct ℂ T) :
    ∃ G : K ⥤ P, G.IsEquivalence ∧ IsRex G ∧
      Nonempty (q ⋙ G ≅ pair e₁ e₂ ⋙ Functor.uncurry.obj T) := by
  have := hT.hasFiniteColimits
  have := isEquivalence_pair e₁ e₂
  have := hu.additive
  have := hu.linear
  let w := (pair e₁ e₂).asEquivalence
  let U := Functor.uncurry.obj T
  let κ {E : Type 1} [Category.{0} E] (X : P ⥤ E) :
      T ⋙ (Functor.whiskeringRight D P E).obj X ≅ Functor.curry.obj (U ⋙ X) :=
    Functor.isoWhiskerRight (Functor.currying.unitIso.app T) ((Functor.whiskeringRight D P E).obj X)
  obtain ⟨G, hG, ⟨i⟩⟩ := hq.exists_extension (isMultiRex_pair e₁ e₂ hT.rexBifunctor hS)
  obtain ⟨H, ⟨h₁, h₂, h₃⟩, ⟨j⟩⟩ := exists_factorization_of_isDeligneKellyProduct hT _
    (rexBifunctors_pair e₁ e₂ (hq.isMultiRex.comp hu) hS w.counitIso)
  let j' : U ⋙ H ≅ w.inverse ⋙ q ⋙ u := Functor.fullyFaithfulCurry.preimageIso ((κ H).symm ≪≫ j)
  have hH : IsRex H := ⟨h₁, h₂, h₃⟩
  obtain ⟨η⟩ := hq.nonempty_iso hu (hG.comp hH) (Functor.isoWhiskerRight w.unitIso (q ⋙ u) ≪≫
    Functor.isoWhiskerLeft w.functor j'.symm ≪≫ Functor.isoWhiskerRight i.symm H)
  obtain ⟨h₄, h₅, h₆⟩ := (hH.comp (.inv u)).comp hG
  obtain ⟨ε, -⟩ := exists_natIso_of_isDeligneKellyProduct hT ⟨h₄, h₅, h₆⟩
    ⟨inferInstance, inferInstance, inferInstance⟩ (κ ((H ⋙ u.inv) ⋙ G) ≪≫ Functor.curry.mapIso
      (Functor.isoWhiskerRight j' (u.inv ⋙ G) ≪≫ Functor.isoWhiskerLeft (w.inverse ⋙ q)
        (Functor.isoWhiskerRight u.asEquivalence.unitIso.symm G) ≪≫
          Functor.isoWhiskerLeft w.inverse i ≪≫ Functor.isoWhiskerRight w.counitIso U) ≪≫
            (κ (𝟭 P)).symm)
  exact ⟨G, .mk' (H ⋙ u.inv) (u.asEquivalence.unitIso ≪≫ Functor.isoWhiskerRight η u.inv) ε, hG,
    ⟨i⟩⟩

end FurtherProofs.CatC
