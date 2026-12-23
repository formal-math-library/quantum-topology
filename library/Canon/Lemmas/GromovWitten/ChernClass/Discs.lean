/-
Discs at infinity in the homotopy quotient of the cone.
-/
import Canon.Lemmas.GromovWitten.ChernClass.CharacterSection
import Canon.Lemmas.GromovWitten.ChernClass.Cone
import Canon.Lemmas.RelativeCohomology.Excision

/-!
# Discs at infinity

The pairs of a vector other than zero and a number form a line bundle over the homotopy quotient of
these vectors, which is a neighbourhood of the divisor at infinity in the homotopy quotient of the
cone.  So classes of degree two relative to the pairs with a number other than zero are determined
by their values on the lines of this bundle.

## Main definitions

* `GromovWitten.NonzeroVector V`: the vectors other than zero.
* `GromovWitten.discBundleMap`: the line bundle in the homotopy quotient of the cone.

## Main results

* `GromovWitten.isOpenEmbedding_discBundleMap`.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon OpenCochains

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

/-- **Excision** for an open embedding, in the form of injectivity. -/
theorem injective_map_of_isOpenEmbedding {R : Type} [CommRing R] {W X : Type} [TopologicalSpace W]
    [TopologicalSpace X] {ι : C(W, X)} (hι : IsOpenEmbedding ι) {S : Set W} {T : Set X}
    (hS : S = ι ⁻¹' T) (hT : IsOpen T) (h : ∀ x, x ∈ range ι ∨ x ∈ T) (n : ℕ) (hm : MapsTo ι S T) :
    Function.Injective (relativeCohomology.map R R n ι hm) := by
  subst hS
  refine (relativeCohomology.bijective_map_excision R R ι hι.isEmbedding T ?_ n hm).1
  rw [hι.isOpen_range.interior_eq, hT.interior_eq]
  exact eq_univ_of_forall h

/-- The character by which the multiplicative group acts on the numbers. -/
abbrev scalarCharacter : (⊤ : Subgroup (Unit → ℂˣ)) →* ℂˣ :=
  (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()).comp (⊤ : Subgroup (Unit → ℂˣ)).subtype

/-- The vectors other than zero. -/
def NonzeroVector (V : Type) [MulAction ℂ V] : Type :=
  {x : V // (0 : ℂ) • x ≠ x}

namespace NonzeroVector

variable {V : Type} [MulAction ℂ V]

instance : MulAction (Unit → ℂˣ) (NonzeroVector V) where
  smul t x := ⟨(t () : ℂ) • x.1, zero_smul_smul_ne x.2 (t ()).ne_zero⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)

variable [TopologicalSpace V]

instance : TopologicalSpace (NonzeroVector V) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

instance [ContinuousSMul ℂ V] : ContinuousSMul (Unit → ℂˣ) (NonzeroVector V) :=
  ⟨((Units.continuous_val.comp ((continuous_apply ()).comp continuous_fst)).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

/-- A vector other than zero and a number. -/
def pair (V : Type) [MulAction ℂ V] [TopologicalSpace V] :
    C(NonzeroVector V × ℂ, CompletionCone V) :=
  ⟨fun p => ⟨(p.1.1, p.2), Or.inl p.1.2⟩,
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _⟩

/-- The pairs with a vector other than zero are open. -/
theorem isOpenMap_pair [T2Space V] [ContinuousSMul ℂ V] : IsOpenMap (pair V) := by
  have h : IsOpen {x : V | (0 : ℂ) • x ≠ x} :=
    isOpen_ne_fun (continuous_const_smul _) continuous_id
  intro O hO
  have h' : pair V '' O = (fun q : CompletionCone V => q.1) ⁻¹'
      (Prod.map (fun x : NonzeroVector V => x.1) id '' O) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, h⟩
      exact ⟨p, hp, Subtype.ext h⟩
  rw [h']
  exact ((h.isOpenMap_subtype_val.prodMap IsOpenMap.id) O hO).preimage continuous_subtype_val

end NonzeroVector

variable (V : Type) [MulAction ℂ V] [TopologicalSpace V]

/-- The line bundle of the pairs of a vector other than zero and a number. -/
abbrev DiscBundle : Type :=
  CharacterLine ⊤ scalarCharacter (NonzeroVector V × (Unit → NonzeroSeq))

/-- The line bundle in the homotopy quotient of the cone. -/
def discBundleMap : C(DiscBundle V, HomotopyQuotient Unit (CompletionCone V)) :=
  ⟨Quotient.lift (fun a : (NonzeroVector V × (Unit → NonzeroSeq)) × ℂ =>
      toHomotopyQuotient (NonzeroVector.pair V (a.1.1, a.2), a.1.2)) fun _ _ ⟨t, h1, h2⟩ =>
      toOrbitSpace_eq_iff.2 ⟨t, Prod.ext (Subtype.ext (Prod.ext
        (congrArg (fun c => c.1.1) h1) h2)) (congrArg (fun c => c.2) h1)⟩,
    (toHomotopyQuotient.continuous.comp (((NonzeroVector.pair V).continuous.comp
      (continuous_fst.fst.prodMk continuous_snd)).prodMk continuous_fst.snd)).quotient_lift _⟩

/-- The line bundle is an open part of the homotopy quotient. -/
theorem isOpenEmbedding_discBundleMap [T2Space V] [ContinuousSMul ℂ V] :
    IsOpenEmbedding (discBundleMap V) := by
  refine .of_continuous_injective_isOpenMap (ContinuousMap.continuous _) ?_ ?_
  · intro a b h
    obtain ⟨⟨⟨x, e⟩, s⟩, rfl⟩ := Quotient.mk_surjective a
    obtain ⟨⟨⟨x', e'⟩, s'⟩, rfl⟩ := Quotient.mk_surjective b
    obtain ⟨t, ht⟩ := toOrbitSpace_eq_iff.1 h
    exact characterLineMk_eq_iff.2 ⟨t, Prod.ext (Subtype.ext (congrArg (fun c => c.1.1.1) ht))
      (congrArg (fun c => c.2) ht), congrArg (fun c => c.1.1.2) ht⟩
  · intro O hO
    have h : discBundleMap V '' O = toHomotopyQuotient '' (Prod.map (NonzeroVector.pair V) id ''
        ((fun a : (NonzeroVector V × ℂ) × (Unit → NonzeroSeq) =>
          characterLineMk ((a.1.1, a.2), a.1.2)) ⁻¹' O)) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨⟨⟨x, e⟩, s⟩, rfl⟩ := Quotient.mk_surjective y
        exact ⟨_, ⟨((x, s), e), hy, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨_, ha, rfl⟩
    rw [h]
    exact (isOpenQuotientMap_toOrbitSpace (⊤ : Subgroup (Unit → ℂˣ))).isOpenMap _
      ((NonzeroVector.isOpenMap_pair.prodMap IsOpenMap.id) _ (hO.preimage (by fun_prop)))

/-- The zero section is the divisor at infinity. -/
theorem preimage_discBundleMap :
    StableMappingClass.Recon.offZero (NonzeroVector V × (Unit → NonzeroSeq)) ⊤ scalarCharacter =
      discBundleMap V ⁻¹' CompletionCone.borelFinite V := by
  ext a
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective a
  exact mem_offZero_iff.trans (CompletionCone.mem_borelFinite_iff
    (q := NonzeroVector.pair V (a.1.1, a.2)) (e := a.1.2)).symm

/-- The line of a vector other than zero and a sequence. -/
def discFibre (x : NonzeroVector V) (e : Unit → NonzeroSeq) :
    C(ℂ, HomotopyQuotient Unit (CompletionCone V)) :=
  (discBundleMap V).comp (characterFibre ⊤ scalarCharacter (x, e))

/-- The line respects the finite part. -/
theorem mapsTo_discFibre (x : NonzeroVector V) (e : Unit → NonzeroSeq) :
    MapsTo (discFibre V x e) ({0}ᶜ : Set ℂ) (CompletionCone.borelFinite V) :=
  fun _ hz => CompletionCone.mem_borelFinite_iff.2 hz

variable {V} in
/-- **A class relative to the finite part is determined by its values on the lines.** -/
theorem eq_of_forall_discFibre [T2Space V] [ContinuousSMul ℂ V] {R : Type} [CommRing R]
    {a b : relativeCohomology R _ R (CompletionCone.borelFinite V) 2}
    (ha : ∀ x e, relativeCohomology.map R R 2 (discFibre V x e) (mapsTo_discFibre V x e) a =
      complexClass R)
    (hb : ∀ x e, relativeCohomology.map R R 2 (discFibre V x e) (mapsTo_discFibre V x e) b =
      complexClass R) : a = b := by
  have hm : MapsTo (discBundleMap V) (StableMappingClass.Recon.offZero _ ⊤ scalarCharacter)
      (CompletionCone.borelFinite V) := fun _ h => by rwa [preimage_discBundleMap] at h
  have key : ∀ c : relativeCohomology R _ R (CompletionCone.borelFinite V) 2,
      (∀ x e, relativeCohomology.map R R 2 (discFibre V x e) (mapsTo_discFibre V x e) c =
        complexClass R) → relativeCohomology.map R R 2 (discBundleMap V) hm c =
          (coordinateFrame (P := NonzeroVector V) ⊤ ()).lineAtlas.thomClass R := fun c hc =>
    eq_thomClass_of_characterFibre _ fun x =>
      (relativeCohomology.map_map R R 2 _ _ _ _ _ _).trans (hc x.1 x.2)
  refine injective_map_of_isOpenEmbedding (isOpenEmbedding_discBundleMap V)
    (preimage_discBundleMap V) ((CompletionCone.isOpen_finitePart V).preimage
      (CompletionCone.borelToCompletion V).continuous) (fun z => ?_) 2 hm
    ((key a ha).trans (key b hb).symm)
  obtain ⟨⟨q, e⟩, rfl⟩ := Quotient.mk_surjective z
  exact q.2.imp (fun h => ⟨characterLineMk ((⟨q.1.1, h⟩, e), q.1.2), rfl⟩)
    CompletionCone.mem_borelFinite_iff.2

end GromovWitten
