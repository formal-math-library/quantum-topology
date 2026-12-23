import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.SatakeTheory.Factorisation.DiscSplit
import Canon.Lemmas.SatakeTheory.Factorisation.TorsorPieces

/-!
# Punctured discs around groups of points that do not meet

The spectrum of the functions on the punctured disc around a tuple of points in groups whose graphs
do not meet is the disjoint union of those for the groups.

## Main results

* `AlgebraicGeometry.Scheme.bijective_app_of_pieces`: functions on a scheme in pieces.
* `LanglandsStatement.PuncturedDiscData.isPieces_functions`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ClassicalLanglands Opposite
open Scheme (IdealSheafData)
open SatakeTheory.Factorisation (IsPieces)

namespace AlgebraicGeometry.Scheme

variable {W : Scheme.{u}} {α : Type} {V : α → Scheme.{u}} (i : ∀ a, V a ⟶ W)
  [∀ a, IsOpenImmersion (i a)]

/-- Functions on an open part of a scheme in pieces are families of functions on its pieces. -/
theorem bijective_app_of_pieces (hc : ∀ w, ∃ a v, i a v = w)
    (hd : ∀ {a b v v'}, i a v = i b v' → a = b) (U : W.Opens) :
    Function.Bijective fun (s : Γ(W, U)) a => (i a).app U s := by
  let O : α → W.Opens := fun a => i a ''ᵁ i a ⁻¹ᵁ U
  have hO : ∀ a, O a ≤ U := fun a => Scheme.Hom.image_preimage_le _ _
  have hcover : U ≤ iSup O := fun w hw => by
    obtain ⟨a, v, rfl⟩ := hc w
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨a, v, hw, rfl⟩
  have hres : ∀ a (s : Γ(W, U)), W.presheaf.map (homOfLE (hO a)).op s =
      ((i a).appIso (i a ⁻¹ᵁ U)).inv ((i a).app U s) := fun a s => by
    rw [← ConcreteCategory.comp_apply, Scheme.Hom.app_appIso_inv]
    rfl
  constructor
  · intro s t h
    refine W.sheaf.eq_of_locally_eq' O U (fun a => homOfLE (hO a)) hcover s t fun a => ?_
    exact (hres a s).trans ((congrArg _ (congrFun h a)).trans (hres a t).symm)
  · intro c
    obtain ⟨s, hs, -⟩ := W.sheaf.existsUnique_gluing' O U (fun a => homOfLE (hO a)) hcover
      (fun a => ((i a).appIso (i a ⁻¹ᵁ U)).inv (c a)) (fun a b => by
        by_cases h : a = b
        · subst h
          rfl
        · have : O a ⊓ O b = ⊥ := by
            refine eq_bot_iff.2 fun w hw => ?_
            obtain ⟨⟨v, -, hv⟩, v', -, hv'⟩ := hw
            exact h (hd (hv.trans hv'.symm))
          have := CommRingCat.subsingleton_of_isTerminal (W.sheaf.isTerminalOfEqEmpty this)
          exact Subsingleton.elim _ _)
    refine ⟨s, funext fun a => ?_⟩
    refine ((i a).appIso (i a ⁻¹ᵁ U)).commRingCatIsoToRingEquiv.symm.injective ?_
    exact (hres a s).symm.trans (hs a)

variable [Finite α] {A : CommRingCat.{u}} {C : α → CommRingCat.{u}} {φ : ∀ a, A ⟶ C a}

omit V i in
/-- Maps of rings whose product is bijective cut the spectrum in open pieces. -/
theorem specMap_of_bijective (h : Function.Bijective fun (r : A) a => φ a r) :
    (∀ a, IsOpenImmersion (Spec.map (φ a))) ∧ (∀ p, ∃ a q, Spec.map (φ a) q = p) ∧
      ∀ {a b q q'}, Spec.map (φ a) q = Spec.map (φ b) q' → a = b := by
  have := Fintype.ofFinite α
  let ψ : A ⟶ CommRingCat.of (∀ a, C a) := CommRingCat.ofHom (RingHom.pi fun a => (φ a).hom)
  have : IsIso ψ := (ConcreteCategory.isIso_iff_bijective _).2 h
  have e : ∀ a, Spec.map (φ a) =
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun b => C b) a)) ≫ Spec.map ψ := fun a => by
    rw [← Spec.map_comp]
    rfl
  refine ⟨fun a => ?_, fun p => ?_, fun {a b q q'} hq => ?_⟩
  · rw [e]
    infer_instance
  · obtain ⟨q, rfl⟩ := (Spec.map ψ).surjective p
    obtain ⟨⟨a, z⟩, rfl⟩ := (PrimeSpectrum.sigmaToPi_bijective fun a => C a).2 q
    exact ⟨a, z, by rw [e]; rfl⟩
  · have : Spec.map ψ (PrimeSpectrum.sigmaToPi (fun c => C c) ⟨a, q⟩) =
        Spec.map ψ (PrimeSpectrum.sigmaToPi (fun c => C c) ⟨b, q'⟩) := hq
    exact congrArg Sigma.fst (PrimeSpectrum.sigmaToPi_injective _
      ((Spec.map ψ).isOpenEmbedding.injective this))

end AlgebraicGeometry.Scheme

namespace LanglandsStatement.PuncturedDiscData

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {R : CommAlgCat.{u} k} {α : Type} [Finite α] {s p : Finset (testScheme R ⟶ X)}
  {t q : α → Finset (testScheme R ⟶ X)} {hp : p ⊆ s} {hq : ∀ a, q a ⊆ t a}

/-- Finite sets of points whose graphs do not meet have ideals that generate the unit ideal. -/
theorem graphsIdeal_sup_of_off {t₁ t₂ : Finset (testScheme R ⟶ X)}
    (h : ∀ y ∈ t₁, ∀ z ∈ t₂, LiesOffGraphs (fun _ : PUnit.{1} => y.left) (𝟙 _) z.left) :
    graphsIdeal (fun y : {y // y ∈ t₁} => y.1) ⊔ graphsIdeal (fun y : {y // y ∈ t₂} => y.1) =
      ⊤ := by
  rw [← IdealSheafData.support_eq_bot_iff, IdealSheafData.support_sup]
  refine TopologicalSpace.Closeds.ext (Set.disjoint_iff_inter_eq_empty.1 ?_)
  rw [support_graphsIdeal (fun y : {y // y ∈ t₂} => y.1), Set.disjoint_iUnion_right]
  exact fun z => LiesOffGraphs.disjoint_range fun _ y => h y.1 y.2 z.1 z.2 _ ⟨⟩

variable (hs : ∀ y, y ∈ s ↔ ∃ a, y ∈ t a)
  (hoff : ∀ a b, a ≠ b → ∀ y ∈ t a, ∀ z ∈ t b,
    LiesOffGraphs (fun _ : PUnit.{1} => y.left) (𝟙 _) z.left)

omit [IsProper X.hom] [Finite α] in
include hs hoff in
/-- The ideal of the graphs of points in groups that do not meet is the product of those of the
groups. -/
theorem graphsIdeal_eq_prod_of_off [Fintype α] :
    graphsIdeal (fun y : {y // y ∈ s} => y.1) =
      ∏ a, graphsIdeal (fun y : {y // y ∈ t a} => y.1) := by
  classical
  rcases isEmpty_or_nonempty ↥(testScheme R).left with h | ⟨⟨z⟩⟩
  · have : IsEmpty ↥(pullback X.hom (testScheme R).hom) :=
      Function.isEmpty (pullback.snd X.hom (testScheme R).hom)
    have key : ∀ I : (pullback X.hom (testScheme R).hom).IdealSheafData, I = ⊤ := fun I =>
      (IdealSheafData.support_eq_bot_iff I).1 (TopologicalSpace.Closeds.ext (Subsingleton.elim _ _))
    rw [key (graphsIdeal _), key (∏ a, _)]
  · have hd : Set.PairwiseDisjoint ↑(Finset.univ : Finset α) t := fun a _ b _ hab =>
      Finset.disjoint_left.2 fun y ha hb => hoff a b hab y ha y hb z ⟨⟩ (by rw [Category.id_comp])
    have e : s = Finset.univ.biUnion t := by
      ext y
      simp [hs]
    let K : (testScheme R ⟶ X) → (pullback X.hom (testScheme R).hom).IdealSheafData := fun y =>
      (pullback.lift y.left (𝟙 (testScheme R).left) ((Over.w y).trans (Category.id_comp _).symm) :
        (testScheme R).left ⟶ pullback X.hom (testScheme R).hom).ker
    have hK : ∀ v : Finset (testScheme R ⟶ X),
        graphsIdeal (fun y : {y // y ∈ v} => y.1) = ∏ y ∈ v, K y := fun v =>
      Finset.prod_coe_sort v K
    simp only [hK]
    rw [e, Finset.prod_biUnion hd]

variable (hsub : ∀ a, q a ⊆ p)
  (f : ∀ a, (⟨R, s, p, hp⟩ : PuncturedDiscData X) ⟶ ⟨R, t a, q a, hq a⟩)
  (hf : ∀ a, (f a).map = 𝟙 R)

omit [Finite α] in
include hf hsub in
/-- The part of a group of points over the punctured disc is its punctured disc. -/
theorem preimage_puncturedAt_of_subset (a : α) :
    Spec.map (isSubtuple (f a)).discMap ⁻¹ᵁ puncturedAt (⟨R, s, p, hp⟩ : PuncturedDiscData X).tuple
        (⟨R, s, p, hp⟩ : PuncturedDiscData X).puncturedLabels =
      puncturedAt (⟨R, t a, q a, hq a⟩ : PuncturedDiscData X).tuple
        (⟨R, t a, q a, hq a⟩ : PuncturedDiscData X).puncturedLabels := by
  refine le_antisymm (fun z hz hmem => hz ?_) (puncturedAt_le (f a))
  obtain ⟨j, hj, hz⟩ := Set.mem_iUnion₂.1 hmem
  have h := (isSubtuple (f a)).map_pointDiscIdeal (i := ⟨j.1, hp (hsub a hj)⟩) (j := j)
    (by rw [hf a, testHom_id]; exact Category.id_comp _)
  exact Set.mem_iUnion₂.2 ⟨⟨j.1, hp (hsub a hj)⟩, hsub a hj,
    Ideal.map_le_iff_le_comap.1 (h.le.trans hz)⟩

include hs hoff hsub hf in
/-- **The functions on a punctured disc around groups of points that do not meet are the product of
those on the punctured discs of the groups.** -/
theorem bijective_functionsMap :
    Function.Bijective fun r a => functionsMap (f a) r := by
  have := Fintype.ofFinite α
  have hi : ∀ a, IsSubtuple (𝟙 (testScheme R)) (⟨R, s, p, hp⟩ : PuncturedDiscData X).tuple
      (⟨R, t a, q a, hq a⟩ : PuncturedDiscData X).tuple := fun a => by
    rw [← testHom_id, ← hf a]
    exact isSubtuple (f a)
  have he : ∀ a, (isSubtuple (f a)).discMap = (hi a).discMap := fun a => by
    have key : ∀ {g : testScheme R ⟶ testScheme R} (h : IsSubtuple g
        (⟨R, s, p, hp⟩ : PuncturedDiscData X).tuple
        (⟨R, t a, q a, hq a⟩ : PuncturedDiscData X).tuple), g = 𝟙 _ →
          h.discMap = (hi a).discMap := by
      rintro g h rfl
      rfl
    exact key _ (by rw [hf a, testHom_id])
  obtain ⟨h₁, h₂, h₃⟩ := Scheme.specMap_of_bijective
    (SatakeTheory.Factorisation.bijective_discSplit hi (graphsIdeal_eq_prod_of_off hs hoff)
      fun a b hab => graphsIdeal_sup_of_off (hoff a b hab))
  simp only [← he] at h₁ h₂ h₃
  let e : ∀ a, Γ(Spec (discRing (⟨R, t a, q a, hq a⟩ : PuncturedDiscData X).tuple), _) ≅
      puncturedAtFunctions (⟨R, t a, q a, hq a⟩ : PuncturedDiscData X).tuple _ := fun a =>
    (Spec _).presheaf.mapIso (eqToIso (preimage_puncturedAt_of_subset hsub f hf a).symm).op
  exact (Equiv.piCongrRight fun a =>
    (e a).commRingCatIsoToRingEquiv.toEquiv).bijective.comp
      (Scheme.bijective_app_of_pieces (fun a => Spec.map (isSubtuple (f a)).discMap) h₂ h₃ _)

include hs hoff hsub hf in
/-- **A punctured disc around groups of points that do not meet is cut in open pieces by those of
the groups.** -/
theorem isPieces_functions : IsPieces fun a => testHom (functionsFunctor.map (f a)) := by
  obtain ⟨h₁, h₂, h₃⟩ := Scheme.specMap_of_bijective (bijective_functionsMap hs hoff hsub f hf)
  exact ⟨h₁, h₂, h₃⟩

end LanglandsStatement.PuncturedDiscData

end
