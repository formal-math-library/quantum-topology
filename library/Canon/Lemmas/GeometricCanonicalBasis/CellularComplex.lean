import Canon.Lemmas.GeometricCanonicalBasis.DirectSummand
import Canon.Lemmas.GeometricCanonicalBasis.IdempotentComplete
import Canon.Lemmas.GeometricCanonicalBasis.LiftBiproduct
import Canon.Lemmas.GeometricCanonicalBasis.LinePurity
import Canon.Lemmas.GeometricCanonicalBasis.LineUnit
import Canon.Lemmas.GeometricCanonicalBasis.StoutCover
import Canon.FurtherNotions.GeometricCanonicalBasis.ShiftSums

/-!
# Cellular complexes

Let a scheme `X` have a cellular cover by affine spaces over `S`. A complex on `X` is cellular if
its restrictions to these affine spaces are inverse images of constructible complexes on `S`.

## Main definitions

* `AdicComplex.IsCellular`: cellular complexes.

## Main results

* `nonempty_iso_of_isCellular`: two cellular complexes that are direct sums of shifts of perverse
  sheaves are isomorphic if their restrictions to the first affine space are.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

/-- Let every morphism from `F K` to `F L` be the image of one from `K` to `L`, and let `G` be a
retraction of `F`. Then `G` is injective on the morphisms from `F K` to `F L`. -/
theorem injective_map_of_comp_iso_id {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {G : D ⥤ C} (e : F ⋙ G ≅ 𝟭 C) {K L : C} (h : Function.Surjective (F.map : (K ⟶ L) → _)) :
    Function.Injective (G.map : (F.obj K ⟶ F.obj L) → _) := by
  intro f g hfg
  obtain ⟨f, rfl⟩ := h f
  obtain ⟨g, rfl⟩ := h g
  have h₁ := NatIso.naturality_1 e f
  have h₂ := NatIso.naturality_1 e g
  rw [Functor.comp_map, hfg] at h₁
  exact congrArg F.map (h₁.symm.trans h₂)

variable {ℓ : ℕ} [Fact ℓ.Prime] {S V X Y : Scheme.{u}} {J : Type u}

/-- Let `f` have a section with image in `V`. If every morphism between the inverse images of `L`
and `L'` along `f` comes from a morphism from `L` to `L'`, then these morphisms are determined on
`V`. -/
theorem injective_pullback_map {f : Y ⟶ S} {j : V ⟶ Y} {z : S ⟶ V} (hz : z ≫ j ≫ f = 𝟙 S)
    {L L' : AdicComplex ℓ S}
    (h : Function.Surjective ((AdicComplex.pullback ℓ f).map : (L ⟶ L') → _)) :
    Function.Injective ((AdicComplex.pullback ℓ j).map : ((AdicComplex.pullback ℓ f).obj L ⟶
      (AdicComplex.pullback ℓ f).obj L') → _) := by
  have e : AdicComplex.pullback ℓ f ⋙ AdicComplex.pullback ℓ j ⋙ AdicComplex.pullback ℓ z ≅
      𝟭 (AdicComplex ℓ S) := by
    refine Functor.isoWhiskerLeft _ (AdicComplex.pullbackComp ℓ z j) ≪≫
      AdicComplex.pullbackComp ℓ _ f ≪≫ eqToIso (congrArg _ ?_) ≪≫ AdicComplex.pullbackId ℓ
    rw [Category.assoc, hz]
  exact Function.Injective.of_comp (f := (AdicComplex.pullback ℓ z).map)
    (injective_map_of_comp_iso_id e h)

variable {κ : Type*} (φ : κ → (𝔸(J; S) ⟶ X))

/-- A complex is cellular with respect to a family of affine spaces over `S` if its restrictions to
them are inverse images of constructible complexes on `S`. -/
def AdicComplex.IsCellular (K : AdicComplex ℓ X) : Prop :=
  ∀ σ, ∃ L : AdicComplex ℓ S, L.IsConstructible ∧ Nonempty
    ((AdicComplex.pullback ℓ (φ σ)).obj K ≅ (AdicComplex.pullback ℓ (𝔸(J; S) ↘ S)).obj L)

variable {φ} {K K' : AdicComplex ℓ X}

/-- Shifts of cellular complexes are cellular. -/
theorem AdicComplex.IsCellular.shift (hK : K.IsCellular φ) (n : ℤ) : (K⟦n⟧).IsCellular φ := by
  intro σ
  obtain ⟨L, hL, ⟨e⟩⟩ := hK σ
  exact ⟨L⟦n⟧, isConstructible_shift hL n, ⟨((AdicComplex.pullback ℓ (φ σ)).commShiftIso n).app K ≪≫
    (shiftFunctor _ n).mapIso e ≪≫ (((AdicComplex.pullback ℓ _).commShiftIso n).app L).symm⟩⟩

/-- There are no morphisms of negative degree between the restrictions of perverse sheaves. -/
theorem eq_zero_of_isPerverse_pullback {k : Type u} [Field k] (a : X ⟶ Spec (.of k))
    [LocallyOfFiniteType a] [NoetherianSpace X] (j : V ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (hK : K.IsPerverse) (hK' : K'.IsPerverse) {n n' m : ℤ} (h : n' + m < n)
    (f : (AdicComplex.pullback ℓ j).obj (K⟦n⟧) ⟶ ((AdicComplex.pullback ℓ j).obj (K'⟦n'⟧))⟦m⟧) :
    f = 0 := by
  let F := AdicComplex.pullback ℓ j
  let e : (F.obj (K'⟦n'⟧))⟦m⟧ ≅ (F.obj K')⟦n' + m⟧ :=
    (shiftFunctor _ m).mapIso ((F.commShiftIso n').app K') ≪≫
      ((shiftFunctorAdd _ n' m).app (F.obj K')).symm
  rw [← cancel_mono e.hom, ← cancel_epi ((F.commShiftIso n).inv.app K), zero_comp, comp_zero]
  exact (hK.pullback_of_isOpenImmersion a j).eq_zero_of_lt (hK'.pullback_of_isOpenImmersion a j) h _

variable {k : Type u} [Field k] [IsAlgClosed k] [NeZero (ℓ : k)] (s : S ⟶ Spec (.of k))
  [IsNoetherian S] [Finite J]

include s

/-- Retracts of cellular complexes are cellular. -/
theorem AdicComplex.IsCellular.of_retract (hK : K.IsCellular φ) (r : Retract K' K) :
    K'.IsCellular φ := by
  intro σ
  obtain ⟨L, hL, ⟨e⟩⟩ := hK σ
  have h := isFullyFaithfulAt_affineSpace (J := J) ((hL.isGenerated s).hasLineInvariance s) L
  obtain ⟨N, ⟨r'⟩, ⟨e'⟩⟩ := exists_retract_of_isNilpotent
    ((r.map (AdicComplex.pullback ℓ (φ σ))).trans (.ofIso e))
    (fun g hg => ⟨1, (pow_one g).trans (h.1 (hg.trans (Functor.map_zero _ _ _).symm))⟩) h.2
  exact ⟨N, ObjectProperty.prop_of_retract _ r' hL, ⟨e'.symm⟩⟩

/-- On one of the affine spaces, a morphism between cellular complexes is determined by its
restriction to the open set where some coordinate out of a nonempty set `A` is invertible. -/
theorem AdicComplex.IsCellular.injective_map (hK : K.IsCellular φ) (hK' : K'.IsCellular φ) (σ : κ)
    {i : V ⟶ 𝔸(J; S)} [IsOpenImmersion i] {A : Set J} (hA : A.Nonempty)
    (hi : ∀ x, x ∈ Set.range i ↔ ∃ a ∈ A, x ∈ 𝔸(J; S).basicOpen (AffineSpace.coord S a)) :
    Function.Injective ((AdicComplex.pullback ℓ i).map : ((AdicComplex.pullback ℓ (φ σ)).obj K ⟶
      (AdicComplex.pullback ℓ (φ σ)).obj K') → _) := by
  obtain ⟨L, hL, ⟨e⟩⟩ := hK σ
  obtain ⟨L', hL', ⟨e'⟩⟩ := hK' σ
  obtain ⟨z, hz⟩ := exists_section_of_nonempty i hA hi
  exact injective_map_of_retract _ (.ofIso e) (.ofIso e')
    (injective_pullback_map hz
      (isFullyFaithfulAt_affineSpace ((hL'.isGenerated s).hasLineInvariance s) L).2)

/-- On one of the affine spaces, a morphism between cellular complexes over the open set where some
coordinate out of `A` is invertible extends to the whole space, if there are no morphisms of degree
`1 - 2 * |A|` between the two complexes. -/
theorem AdicComplex.IsCellular.surjective_map (hK : K.IsCellular φ) (hK' : K'.IsCellular φ) (σ : κ)
    {i : V ⟶ 𝔸(J; S)} [IsOpenImmersion i] [QuasiCompact i] {A : Set J}
    (hi : ∀ x, x ∈ Set.range i ↔ ∃ a ∈ A, x ∈ 𝔸(J; S).basicOpen (AffineSpace.coord S a))
    (h : ∀ f : (AdicComplex.pullback ℓ (φ σ)).obj K ⟶
      ((AdicComplex.pullback ℓ (φ σ)).obj K')⟦(1 - 2 * A.ncard : ℤ)⟧, f = 0) :
    Function.Surjective ((AdicComplex.pullback ℓ i).map : ((AdicComplex.pullback ℓ (φ σ)).obj K ⟶
      (AdicComplex.pullback ℓ (φ σ)).obj K') → _) := by
  obtain ⟨L, hL, ⟨e⟩⟩ := hK σ
  obtain ⟨L', hL', ⟨e'⟩⟩ := hK' σ
  have hA := ((isConstructible_shift hL' (1 - 2 * A.ncard : ℤ)).isGenerated s).hasLineInvariance s
  refine surjective_map_of_retract _ (.ofIso e) (.ofIso e')
    (surjective_map_pullback (hL'.hasLinePurity s) hi hA fun f => ?_)
  refine (isFullyFaithfulAt_affineSpace (J := J) hA L).1 ?_
  rw [Functor.map_zero, ← cancel_mono ((((AdicComplex.pullback ℓ _).commShiftIso _).app L').hom ≫
    (shiftFunctor _ (1 - 2 * A.ncard : ℤ)).map e'.inv), ← cancel_epi e.hom]
  simp only [zero_comp, comp_zero]
  exact h _

variable (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] [NoetherianSpace X] [IsLocallyNoetherian X]
  [∀ σ, IsOpenImmersion (φ σ)] {b : κ} (hφ : IsCellularCover φ b)

include a hφ

/-- Let two cellular complexes be direct sums of shifts of perverse sheaves. If their restrictions
to the first member of a cellular cover are isomorphic, then they are isomorphic. -/
theorem nonempty_iso_of_isCellular (hK : K.IsCellular φ) (hK' : K'.IsCellular φ)
    (hP : shiftSums AdicComplex.IsPerverse K) (hP' : shiftSums AdicComplex.IsPerverse K')
    (e : (AdicComplex.pullback ℓ (φ b)).obj K ≅ (AdicComplex.pullback ℓ (φ b)).obj K') :
    Nonempty (K ≅ K') := by
  have hz {A B : AdicComplex ℓ X} {n n' : ℤ} (hA : A.IsPerverse) (hB : B.IsPerverse) (hn : n' < n)
      (f : (AdicComplex.pullback ℓ (φ b)).obj (A⟦n⟧) ⟶ (AdicComplex.pullback ℓ (φ b)).obj (B⟦n'⟧)) :
      f = 0 := by
    rw [← cancel_mono ((shiftFunctorZero _ ℤ).inv.app _), zero_comp]
    exact eq_zero_of_isPerverse_pullback a _ hA hB (by lia) _
  have hs {A B : AdicComplex ℓ X} {n n' : ℤ} (hA : A.IsPerverse) (hB : B.IsPerverse) (hn : n = n')
      (hA' : (A⟦n⟧).IsCellular φ) (hB' : (B⟦n'⟧).IsCellular φ) : Function.Surjective
        ((AdicComplex.pullback ℓ (φ b)).map : (A⟦n⟧ ⟶ B⟦n'⟧) → _) :=
    hφ.surjective_map fun σ V i _ C hC hi => by
      have := isLocallyNoetherian_of_isOpenImmersion (φ σ)
      have := (Set.ncard_pos (Set.toFinite C)).2 hC
      exact hA'.surjective_map s hB' σ hi fun f =>
        eq_zero_of_isPerverse_pullback a _ hA hB (by lia) f
  have hn {A : AdicComplex ℓ X} (hA : A.IsCellular φ) (g : End A)
      (hg : (AdicComplex.pullback ℓ (φ b)).map g = 0) : IsNilpotent g :=
    hφ.isNilpotent (fun σ V i _ C hC hi => hA.injective_map s hA σ hC hi) hg
  obtain ⟨m, P, n, hP, ⟨f⟩⟩ := hP
  obtain ⟨m', P', n', hP', ⟨f'⟩⟩ := hP'
  have hr {m : ℕ} {A : Fin m → AdicComplex ℓ X} (hA : (⨁ A).IsCellular φ) (r) :
      (A r).IsCellular φ :=
    hA.of_retract s ⟨biproduct.ι A r, biproduct.π A r, biproduct.ι_π_self A r⟩
  have hK := hK.of_retract s (.ofIso f.symm)
  have hK' := hK'.of_retract s (.ofIso f'.symm)
  refine (nonempty_iso_biproduct_of_isNilpotent (F := AdicComplex.pullback ℓ (φ b)) n n'
    ((AdicComplex.pullback ℓ (φ b)).mapIso f.symm ≪≫ e ≪≫ (AdicComplex.pullback ℓ (φ b)).mapIso f')
    (fun r s f h => hz (hP r) (hP' s) h f) (fun s r f h => hz (hP' s) (hP r) h f)
    (fun r s h => hs (hP r) (hP' s) h (hr hK r) (hr hK' s))
    (fun s r h => hs (hP' s) (hP r) h.symm (hr hK' s) (hr hK r)) (hn hK) (hn hK')).map
      fun g => f ≪≫ g ≪≫ f'.symm

end ComparisonTheorems.GeometricCanonicalBasis
