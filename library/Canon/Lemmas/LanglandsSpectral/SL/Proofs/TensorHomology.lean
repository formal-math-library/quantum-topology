import Canon.Lemmas.LanglandsSpectral.HK.Proofs.LeftAdjointClauses
import Canon.Lemmas.LanglandsSpectral.SL.DiagonalEnlargements
import Canon.Lemmas.LanglandsSpectral.SL.DiagonalTensor
import Canon.Lemmas.LanglandsSpectral.SL.ExtendableStrict
import Canon.Lemmas.LanglandsSpectral.SL.LeftProjectionUniversal
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours

/-!
# Homology of extendable sheaves is monoidal

Let `p : P ⟶ S` carry pairs and enlargements as the finite subsets of a curve over `S` do, let
`p` and the first projection from the pairs be universally left adjointable, the pairs have the
sheaves of the fibre product, and pullback to the enlargements of pairs from their smaller end be
full.  Then the left adjoint of pullback along `p` takes tensor products of extendable sheaves to
tensor products.

## Main results

* `LanglandsSpectral.IsExtendableSheaf`: extendable sheaves, closed under tensor products.
* `LanglandsSpectral.isUniversalArrowTo_tensorHom_of_extendable`: the theorem.
* `LanglandsSpectral.isUniversalArrowTo_ε`: the left adjoint keeps the unit.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory Functor.LaxMonoidal
open DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {P S : Prestack k} {p : P ⟶ S}
  (E : DiagonalEnlargements p)

/-- A sheaf that extends along enlargements, trivially along the trivial one. -/
def IsExtendableSheaf (A : sheafColours P) : Prop :=
  ∃ ξ : (colourPullback E.src).obj A ⟶ (colourPullback E.tgt).obj A,
    eqToHom (colourPullback_obj_eq_self E.trivial_src A).symm ≫
      (colourPullback E.trivial).map ξ ≫
        eqToHom (colourPullback_obj_eq_self E.trivial_tgt A) = 𝟙 A

/-- Extendable sheaves are the extendable objects for any isomorphisms with identifications as
components. -/
theorem isExtendable_iff {a : colourPullback E.src ⋙ colourPullback E.trivial ≅ 𝟭 (sheafColours P)}
    (ha : ∀ A, a.hom.app A = eqToHom (colourPullback_obj_eq_self E.trivial_src A))
    {b : colourPullback E.tgt ⋙ colourPullback E.trivial ≅ 𝟭 (sheafColours P)}
    (hb : ∀ A, b.hom.app A = eqToHom (colourPullback_obj_eq_self E.trivial_tgt A))
    (C : sheafColours P) : IsExtendable a b C ↔ IsExtendableSheaf E C := by
  simp only [IsExtendable, IsExtendableSheaf, inv_app_eq_eqToHom (ha C), hb C]

/-- Extendable sheaves are closed under tensor products. -/
theorem IsExtendableSheaf.tensor {A B : sheafColours P} (hA : IsExtendableSheaf E A)
    (hB : IsExtendableSheaf E B) : IsExtendableSheaf E (A ⊗ B) := by
  obtain ⟨a, _, ha⟩ := exists_colourPullback_id E.trivial_src
  obtain ⟨b, _, hb⟩ := exists_colourPullback_id E.trivial_tgt
  exact (isExtendable_iff E ha hb _).1
    (((isExtendable_iff E ha hb A).2 hA).tensor a b ((isExtendable_iff E ha hb B).2 hB))

/-- A member of a pair of an extendable sheaf is extendable along enlargements of pairs. -/
theorem isExtendable_member {q : E.pairs ⟶ P} {π : E.enlargedPairs ⟶ E.enlarged}
    (hs : E.srcPair ≫ q = π ≫ E.src) (ht : E.tgtPair ≫ q = π ≫ E.tgt)
    (hτ : E.trivialPair ≫ π = q ≫ E.trivial)
    {a₀ : colourPullback E.srcPair ⋙ colourPullback E.trivialPair ≅ 𝟭 (sheafColours E.pairs)}
    (ha₀ : ∀ A, a₀.hom.app A = eqToHom (colourPullback_obj_eq_self E.trivialPair_srcPair A))
    {b₀ : colourPullback E.tgtPair ⋙ colourPullback E.trivialPair ≅ 𝟭 (sheafColours E.pairs)}
    (hb₀ : ∀ A, b₀.hom.app A = eqToHom (colourPullback_obj_eq_self E.trivialPair_tgtPair A))
    {F : sheafColours P} (hF : IsExtendableSheaf E F) :
    IsExtendable a₀ b₀ ((colourPullback q).obj F) := by
  obtain ⟨a, _, ha⟩ := exists_colourPullback_id E.trivial_src
  obtain ⟨b, _, hb⟩ := exists_colourPullback_id E.trivial_tgt
  obtain ⟨c, _, hc⟩ := exists_colourPullback_square hs
  obtain ⟨c', _, hc'⟩ := exists_colourPullback_square ht
  obtain ⟨d, _, hd⟩ := exists_colourPullback_square hτ
  exact IsExtendable.map_of_eqToHom c c' d (fun A => ⟨_, ha A⟩) (fun A => ⟨_, hb A⟩)
    (fun A => ⟨_, ha₀ A⟩) (fun A => ⟨_, hb₀ A⟩) (fun A => ⟨_, hc A⟩) (fun A => ⟨_, hc' A⟩)
    (fun A => ⟨_, hd A⟩) ((isExtendable_iff E ha hb F).2 hF)

/-- Pullbacks along a composite of three maps equal to another one agree on objects. -/
theorem colourPullback_obj_eq₃ {W V V' : Prestack k} {a : W ⟶ V} {b : V ⟶ P} {a' : W ⟶ V'}
    {b' : V' ⟶ P} (w : a ≫ b ≫ p = a' ≫ b' ≫ p) (A : sheafColours S) :
    (colourPullback a).obj ((colourPullback b).obj ((colourPullback p).obj A)) =
      (colourPullback a').obj ((colourPullback b').obj ((colourPullback p).obj A)) :=
  Subtype.ext (congrArg (fun f : _ ⟶ _ =>
    (Truncated.mapHomotopyCategory ((truncation 2).map f)).obj A.1)
      (((congrArg (· ≫ Prestack.pullback a) (pullback_comp b p)).symm.trans
        (pullback_comp a (b ≫ p)).symm).trans ((congrArg Prestack.pullback w).trans
          ((pullback_comp a' (b' ≫ p)).trans
            (congrArg (· ≫ Prestack.pullback a') (pullback_comp b' p))))))

/-- Restriction to the diagonal is bijective on maps from an exterior product of extendable
sheaves to pullbacks from the base. -/
theorem bijective_map_diag (hsrc : (sheafPullback E.srcPair).Full) {F G : sheafColours P}
    (hF : IsExtendableSheaf E F) (hG : IsExtendableSheaf E G) (A : sheafColours S) :
    Function.Bijective ((colourPullback E.diag).map :
      ((colourPullback E.fst).obj F ⊗ (colourPullback E.snd).obj G ⟶
        (colourPullback E.fst).obj ((colourPullback p).obj A)) → _) := by
  have := full_colourPullback E.srcPair
  obtain ⟨a₀, _, ha₀⟩ := exists_colourPullback_id E.trivialPair_srcPair
  obtain ⟨b₀, _, hb₀⟩ := exists_colourPullback_id E.trivialPair_tgtPair
  obtain ⟨a₁, _, ha₁⟩ := exists_colourPullback_id E.toUnion_srcPair
  obtain ⟨b₁, _, hb₁⟩ := exists_colourPullback_square E.toUnion_tgtPair
  obtain ⟨γ, _, hγ⟩ := exists_colourPullback_id E.diag_union
  obtain ⟨c, _, hc⟩ := exists_colourPullback_square E.diag_toUnion
  exact bijective_map_of_isExtendable_of_eqToHom a₁ b₁ γ c (fun B => ⟨_, ha₀ B⟩)
    (fun B => ⟨_, hb₀ B⟩) (fun B => ⟨_, ha₁ B⟩) (fun B => ⟨_, hb₁ B⟩) (fun B => ⟨_, hγ B⟩)
    (fun B => ⟨_, hc B⟩)
    (IsExtendable.tensor a₀ b₀
      (isExtendable_member E E.srcPair_fst E.tgtPair_fst E.trivialPair_enlargedFst ha₀ hb₀ hF)
      (isExtendable_member E E.srcPair_snd E.tgtPair_snd E.trivialPair_enlargedSnd ha₀ hb₀ hG))
    (colourPullback_obj_eq₃ E.srcPair_comp A)

/-- The exterior product of universal arrows out of sheaves is universal. -/
theorem isUniversalArrowTo_exterior_sheaves (hp : IsUniversallyLeftAdjointable p)
    (hfst : IsUniversallyLeftAdjointable E.fst)
    (hc : (sheafPullback (fibreProduct.lift E.snd E.fst E.fst_comp)).IsEquivalence)
    {e : colourPullback p ⋙ colourPullback E.snd ≅ colourPullback p ⋙ colourPullback E.fst}
    (he : ∀ A, e.hom.app A = eqToHom (colourPullback_obj_eq E.fst_comp A))
    {F G : sheafColours P} {R R' : sheafColours S} {η : F ⟶ (colourPullback p).obj R}
    (hη : (colourPullback p).IsUniversalArrowTo η) {θ : G ⟶ (colourPullback p).obj R'}
    (hθ : (colourPullback p).IsUniversalArrowTo θ) :
    (colourPullback p ⋙ colourPullback E.fst).IsUniversalArrowTo (exteriorArrow e η θ) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨_, _, hf, ⟨l, ⟨adj⟩⟩, hlin⟩ := hasLinearLeftAdjoint_pullback hp
  obtain ⟨_, _, hf₁, ⟨l₁, ⟨adj₁⟩⟩, hlin₁⟩ := hasLinearLeftAdjoint_pullback hfst
  refine isUniversalArrowTo_exterior e (fun v hv X => ?_) (fun v hv X => ?_) hη ?_
  · exact isUniversalArrowTo_whiskerRight_of_leftProjectionFormula
      (isSymmetricMonoidalFunctor_pullback p) adj (hlin l adj) hv X
  · exact (Functor.IsUniversalArrowTo.whiskerRight_iff v X).1
      (isUniversalArrowTo_whiskerRight_of_leftProjectionFormula
        (isSymmetricMonoidalFunctor_pullback E.fst) adj₁ (hlin₁ l₁ adj₁) hv X)
  · exact isUniversalArrowTo_colourPullback_push E.fst_comp (fun ζ hζ =>
      isKeptUniversal_of_isEquivalence (hp.isLeftAdjointableAt_field (𝟙 S)) E.fst_comp hζ) hθ he

/-- **Homology of extendable sheaves is monoidal**: the tensor product of universal arrows out of
extendable sheaves to pullbacks from the base is universal. -/
theorem isUniversalArrowTo_tensorHom_of_extendable (hp : IsUniversallyLeftAdjointable p)
    (hfst : IsUniversallyLeftAdjointable E.fst)
    (hc : (sheafPullback (fibreProduct.lift E.snd E.fst E.fst_comp)).IsEquivalence)
    (hsrc : (sheafPullback E.srcPair).Full)
    {F G : sheafColours P} (hF : IsExtendableSheaf E F) (hG : IsExtendableSheaf E G)
    {R R' : sheafColours S} {η : F ⟶ (colourPullback p).obj R}
    (hη : (colourPullback p).IsUniversalArrowTo η) {θ : G ⟶ (colourPullback p).obj R'}
    (hθ : (colourPullback p).IsUniversalArrowTo θ) :
    (colourPullback p).IsUniversalArrowTo ((η ⊗ₘ θ) ≫ μ (colourPullback p) R R') := by
  obtain ⟨γ₁, _, hγ₁⟩ := exists_colourPullback_id E.diag_fst
  obtain ⟨γ₂, _, hγ₂⟩ := exists_colourPullback_id E.diag_snd
  obtain ⟨e, _, he⟩ := exists_colourPullback_square E.fst_comp
  exact isUniversalArrowTo_tensorHom_of_bijective e γ₁ γ₂
    (map_app_comp_of_eqToHom (fun A => ⟨_, he A⟩) (fun A => ⟨_, hγ₁ A⟩) fun A => ⟨_, hγ₂ A⟩)
    (isUniversalArrowTo_exterior_sheaves E hp hfst hc he hη hθ) (bijective_map_diag E hsrc hF hG)

/-- Extendability of sheaves does not change along isomorphisms. -/
theorem IsExtendableSheaf.of_iso {A B : sheafColours P} (hA : IsExtendableSheaf E A) (i : A ≅ B) :
    IsExtendableSheaf E B := by
  obtain ⟨a, _, ha⟩ := exists_colourPullback_id E.trivial_src
  obtain ⟨b, _, hb⟩ := exists_colourPullback_id E.trivial_tgt
  exact (isExtendable_iff E ha hb _).1 (((isExtendable_iff E ha hb A).2 hA).of_iso a b i)

/-- Pullbacks from the base are extendable. -/
theorem isExtendableSheaf_pullback (X : sheafColours S) :
    IsExtendableSheaf E ((colourPullback p).obj X) :=
  exists_extension_of_eq (q := colourPullback p) (src := colourPullback E.src)
    (tgt := colourPullback E.tgt) (s := colourPullback E.trivial)
    (colourPullback_obj_eq_self E.trivial_src _)
    (colourPullback_obj_eq_self E.trivial_tgt _) (colourPullback_obj_eq E.src_comp X)

/-- The unit is extendable. -/
theorem isExtendableSheaf_unit : IsExtendableSheaf E (𝟙_ (sheafColours P)) :=
  (isExtendableSheaf_pullback E (𝟙_ (sheafColours S))).of_iso E
    (Functor.Monoidal.εIso (colourPullback p)).symm

omit E in
/-- **Homology keeps the unit** where pullback from the base is fully faithful. -/
theorem isUniversalArrowTo_ε [(sheafPullback p).Full] [(sheafPullback p).Faithful] :
    (colourPullback p).IsUniversalArrowTo (ε (colourPullback p)) := by
  have := full_colourPullback p
  have := faithful_colourPullback p
  intro W
  refine ⟨fun φ φ' h => (colourPullback p).map_injective
    ((cancel_epi (ε (colourPullback p))).1 h), fun ψ => ?_⟩
  obtain ⟨φ, hφ⟩ := (colourPullback p).map_surjective
    (Functor.OplaxMonoidal.η (colourPullback p) ≫ ψ)
  exact ⟨φ, by simp [hφ]⟩

end LanglandsSpectral
