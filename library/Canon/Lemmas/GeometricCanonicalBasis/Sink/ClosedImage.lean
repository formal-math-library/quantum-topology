import Canon.Lemmas.GeometricCanonicalBasis.FlagIrreducible
import Canon.Lemmas.GeometricCanonicalBasis.LowerShriekBundle
import Canon.Lemmas.GeometricCanonicalBasis.LowerShriekConstant
import Canon.Lemmas.GeometricCanonicalBasis.LowerShriekFiltration
import Canon.Lemmas.GeometricCanonicalBasis.Sink.Frame
import Canon.Lemmas.GeometricCanonicalBasis.Sink.Position
import Canon.Lemmas.GeometricCanonicalBasis.Sink.Restriction
import Canon.Lemmas.GeometricCanonicalBasis.Sink.Sequence

/-!
# Lusztig's complexes on the closed strata at a sink

Let `i` be a sink of a quiver. The restriction of Lusztig's complexes to the closed subset where the
image at `i` has codimension at least `n` is built from the complexes of the sequences whose divided
powers lie in `θ_i^n f`. This is shown by induction on the strata: the flags over a stratum are put
together from bundles of affine spaces over the flags of these sequences.

## Main results

* `prop_pushforward_pullback_sinkLocus`, `IsFrame.deepPart_pullback`: this statement.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace QuantumGroup
open AlgebraicGeometry.Scheme.IdealSheafData

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] {S T T' X Y Z : Scheme.{u}}

/-- A morphism from a reduced scheme with values in a closed subscheme factors through it. -/
theorem exists_lift_of_isClosedImmersion [IsReduced T] (i : Z ⟶ X) [IsClosedImmersion i]
    (f : T ⟶ X) (h : Set.range f ⊆ Set.range i) : ∃ g : T ⟶ Z, g ≫ i = f := by
  have : Surjective (pullback.snd i f) := ⟨by
    rw [← Set.range_eq_univ, Scheme.Pullback.range_snd, Set.eq_univ_iff_forall]
    exact fun t => h ⟨t, rfl⟩⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd i f)
  exact ⟨inv (pullback.snd i f) ≫ pullback.fst i f, by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

/-- For a good morphism the direct image with compact support of the constant sheaf is the direct
image. -/
theorem nonempty_lowerShriek_constant_iso {f : X ⟶ S} (hf : IsGood ℓ k f)
    [h : IsCompactifiable ℓ k f] : Nonempty ((AdicComplex.lowerShriek ℓ k f).obj (.constant ℓ X) ≅
      (AdicComplex.pushforward ℓ f).obj (.constant ℓ X)) := by
  obtain ⟨s, _, _⟩ := h.exists_locallyOfFiniteType
  have := hf.keepsConstructible s
  obtain ⟨e⟩ := nonempty_lowerShriek_iso_pushforward hf
  exact ⟨(ObjectProperty.ι _).mapIso (e.app (constructibleConstant X))⟩

section Shriek

variable {P : ObjectProperty (AdicComplex ℓ S)}

/-- A property of the direct image with compact support carries over to an equal morphism. -/
theorem prop_lowerShriek_congr {a b : T ⟶ S} (h : a = b) [IsCompactifiable ℓ k a]
    [IsCompactifiable ℓ k b] {K : AdicComplex ℓ T}
    (hK : P ((AdicComplex.lowerShriek ℓ k a).obj K)) :
    P ((AdicComplex.lowerShriek ℓ k b).obj K) := by
  subst h
  exact hK

variable [P.IsClosedUnderIsomorphisms]

/-- If the direct image with compact support of the constant sheaf along `g` is a shift of the
constant sheaf, then the direct images of the constant sheaves along `p` and `g ≫ p` agree up to
this shift. -/
theorem IsConstantImage.prop_comp [P.IsStableUnderShift ℤ] {g : X ⟶ Y} {m : ℤ}
    (hg : IsConstantImage ℓ k g ((AdicComplex.constant ℓ Y)⟦m⟧)) (p : Y ⟶ S)
    [IsCompactifiable ℓ k p] [IsCompactifiable ℓ k (g ≫ p)]
    (h : P ((AdicComplex.lowerShriek ℓ k p).obj (.constant ℓ Y))) :
    P ((AdicComplex.lowerShriek ℓ k (g ≫ p)).obj (.constant ℓ X)) := by
  obtain ⟨_, ⟨e⟩⟩ := hg.comp p
  exact P.prop_of_iso (e ≪≫ ((AdicComplex.lowerShriek ℓ k p).commShiftIso m).app _).symm
    (P.le_shift m _ h)

/-- If the direct images of the constant sheaf on `X` and on a closed subscheme have a property,
then so has the direct image with compact support from the complement. -/
theorem prop_lowerShriek_of_isOpenImmersion [P.IsTriangulated] (i : Z ⟶ X) (j : Y ⟶ X)
    [IsClosedImmersion i] [IsOpenImmersion j] (h : IsCompl (Set.range i) (Set.range j)) (f : X ⟶ S)
    [IsCompactifiable ℓ k f] (h₁ : P ((AdicComplex.lowerShriek ℓ k f).obj (.constant ℓ X)))
    (h₂ : P ((AdicComplex.lowerShriek ℓ k (i ≫ f)).obj (.constant ℓ Z))) :
    P ((AdicComplex.lowerShriek ℓ k (j ≫ f)).obj (.constant ℓ Y)) := by
  obtain ⟨s, _, _⟩ := IsCompactifiable.exists_locallyOfFiniteType_source (k := k) ℓ f
  have := isNoetherian_of_finiteType s
  have : NoetherianSpace Y := j.isEmbedding.isInducing.noetherianSpace
  have : QuasiCompact j := quasiCompact_of_noetherianSpace_source j
  obtain ⟨_, _, _, hT⟩ := AdicComplex.exists_triangle_lowerShriek (k := k) h f
    (isConstructible_constant (ℓ := ℓ) (X := X))
  exact P.prop_of_iso ((AdicComplex.lowerShriek ℓ k (j ≫ f)).mapIso
    (AdicComplex.pullbackConstantIso ℓ j)) (P.ext_of_isTriangulatedClosed₁ _ hT h₁ (P.prop_of_iso
      ((AdicComplex.lowerShriek ℓ k (i ≫ f)).mapIso (AdicComplex.pullbackConstantIso ℓ i)).symm h₂))

end Shriek

section Sink

variable {I Ω : Type u} [Finite I] [Finite Ω] {out inn : Ω → I} {d : I → ℕ} {i : I}
  [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0) (hi : ∀ h, out h ≠ i)
  {P : ℕ → ObjectProperty (AdicComplex ℓ (repSpace out inn k d))} [∀ n, (P n).IsTriangulated]
  [∀ n, (P n).IsClosedUnderIsomorphisms] (hP : Antitone P)
  (hL : ∀ {m : ℕ} (a : Fin m → ℕ) (ν : Fin m → I × ℕ), ∑ r, flagType (sinkSequence i a ν) r = d →
    P (∑ r, a r) (flagComplex out inn k ℓ d (sinkSequence i a ν)))

include hℓ hi

include hP hL in
/-- The direct image of the constant sheaf on the flags over a closed stratum. -/
theorem prop_lowerShriek_sinkLocus (n : ℕ) {m : ℕ} (ν : Fin m → I × ℕ)
    (hν : ∑ r, flagType ν r = d) {κ : Fin m → I → ℕ} (hκ : κ = flagType ν) {D : Scheme.{u}}
    (u : D ⟶ flagScheme out inn k d κ) [IsClosedImmersion u]
    (hu : Set.range u = flagMap out inn k d κ ⁻¹' sinkLocus out inn k d i n)
    {g : D ⟶ repSpace out inn k d} (hg : u ≫ flagMap out inn k d κ = g) [IsCompactifiable ℓ k g] :
    P n ((AdicComplex.lowerShriek ℓ k g).obj (.constant ℓ D)) := by
  obtain ⟨c, hc⟩ : ∃ c, d i < n + c := ⟨d i + 1, by omega⟩
  have hgood {m : ℕ} (ν : Fin m → I → ℕ) : IsGood ℓ k (flagMap out inn k d ν) :=
    isGood_flagMap hℓ ν
  have := fun {m : ℕ} (ν : Fin m → I → ℕ) =>
    (hgood ν).isCompactifiable (repSpace out inn k d ↘ Spec (.of k))
  induction c generalizing n m D with
  | zero =>
    have : IsEmpty D := ⟨fun x => by
      have h : flagMap out inn k d κ (u x) ∈ sinkLocus out inn k d i n := hu.le ⟨x, rfl⟩
      rw [mem_sinkLocus_iff hi] at h
      omega⟩
    exact (P n).prop_of_isZero ((AdicComplex.lowerShriek ℓ k g).map_isZero
      isZero_constant_of_isEmpty)
  | succ c ih =>
    have ih {m : ℕ} (ν : Fin m → I × ℕ) (hν : ∑ r, flagType ν r = d) {κ : Fin m → I → ℕ}
      (hκ : κ = flagType ν) {D : Scheme.{u}} (u : D ⟶ flagScheme out inn k d κ)
      [IsClosedImmersion u]
      (hu : Set.range u = flagMap out inn k d κ ⁻¹' sinkLocus out inn k d i (n + 1))
      {g : D ⟶ repSpace out inn k d} (hg : u ≫ flagMap out inn k d κ = g)
      [IsCompactifiable ℓ k g] := hP n.le_succ _ (ih (n + 1) ν hν hκ u hu hg (by omega))
    obtain ⟨N, C, v, a, b, hC, hv, hb, hbv, ha, haw, hd, hU, hcl⟩ :=
      exists_sink_pieces (inn := inn) (k := k) (d := d) κ hi n
    have hinj : Function.Injective u := u.isClosedEmbedding.injective
    -- the part over the smaller stratum
    let W : Closeds D := ⟨u ⁻¹' (flagMap out inn k d κ ⁻¹' sinkLocus out inn k d i (n + 1)),
      ((sinkLocus out inn k d i (n + 1)).isClosed.preimage
        (flagMap out inn k d κ).continuous).preimage u.continuous⟩
    let t := (vanishingIdeal W).subschemeι
    have ht : Set.range t = u ⁻¹' (flagMap out inn k d κ ⁻¹' sinkLocus out inn k d i (n + 1)) := by
      rw [range_subschemeι, coe_support_vanishingIdeal]
      rfl
    have htu : Set.range (t ≫ u) = flagMap out inn k d κ ⁻¹' sinkLocus out inn k d i (n + 1) := by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, ht, Set.image_preimage_eq_iff, hu]
      exact Set.preimage_mono (sinkLocus_antitone hi n.le_succ)
    -- the pieces
    have hvu (j) : Set.range (v j) ⊆ Set.range u := by
      rw [hu]
      exact (Set.subset_iUnion_of_subset j le_rfl).trans (hU.le.trans fun y hy => hy.1)
    choose w hw using fun j => exists_lift_of_isClosedImmersion u (v j) (hvu j)
    have hw' (j) : Set.range (w j) = u ⁻¹' Set.range (v j) := by
      rw [← hw, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
        Set.preimage_image_eq _ hinj]
    have : ∀ j, IsImmersion (w j) := fun j => by
      have : IsImmersion (w j ≫ u) := hw j ▸ hv j
      exact .of_comp (w j) u
    refine AdicComplex.prop_lowerShriek_of_isImmersion t w (fun j => ?_) (fun j j' h => ?_) ?_
      (fun n' => ?_) g (P n) isConstructible_constant ?_ fun j => ?_
    · rw [ht, hw']
      refine Disjoint.preimage _ (Set.disjoint_left.2 fun y hy hy' => ?_)
      exact (hU.le (Set.mem_iUnion.2 ⟨j, hy'⟩)).2 hy
    · simp only [hw']
      exact (hd h).preimage _
    · rw [ht]
      simp only [hw']
      rw [← Set.preimage_iUnion, hU, ← Set.preimage_union, ← Set.preimage_union]
      refine Set.eq_univ_of_forall fun x => ?_
      have h : flagMap out inn k d κ (u x) ∈ (sinkLocus out inn k d i n : Set _) := hu.le ⟨x, rfl⟩
      exact or_iff_not_imp_left.2 fun h' => ⟨h, h'⟩
    · rw [ht]
      simp only [hw']
      exact (hcl n').preimage u.continuous
    · exact (P n).prop_of_iso ((AdicComplex.lowerShriek ℓ k (t ≫ g)).mapIso
        (AdicComplex.pullbackConstantIso ℓ t)).symm (ih ν hν hκ (t ≫ u) htu (by
          rw [Category.assoc, hg]))
    · refine (P n).prop_of_iso ((AdicComplex.lowerShriek ℓ k (w j ≫ g)).mapIso
        (AdicComplex.pullbackConstantIso ℓ (w j))).symm ?_
      have hκ' : sinkType i (a j) κ = flagType (sinkSequence i (a j) ν) := by
        rw [hκ, flagType_sinkSequence (hκ ▸ haw j)]
      have hν' : ∑ r, flagType (sinkSequence i (a j) ν) r = d := by
        rw [← hκ', sum_sinkType (haw j), hκ, hν]
      let h := flagMap out inn k d (sinkType i (a j) κ)
      let W' : Closeds (flagScheme out inn k d (sinkType i (a j) κ)) :=
        ⟨h ⁻¹' sinkLocus out inn k d i (n + 1),
          (sinkLocus out inn k d i (n + 1)).isClosed.preimage h.continuous⟩
      let t' := (vanishingIdeal W').subschemeι
      have ht' : Set.range t' = h ⁻¹' sinkLocus out inn k d i (n + 1) := by
        rw [range_subschemeι, coe_support_vanishingIdeal]
        rfl
      let Y := h ⁻¹ᵁ (sinkLocus out inn k d i (n + 1)).compl
      have hw'' : b j ≫ Y.ι ≫ h = w j ≫ g := by
        rw [← hg, ← Category.assoc (w j), hw]
        exact hbv j
      obtain ⟨e, he⟩ := hb j
      have : IsCompactifiable ℓ k (b j ≫ Y.ι ≫ h) := hw'' ▸ inferInstance
      have : IsProper h := (hgood _).isProper
      obtain ⟨s, _, _⟩ := IsCompactifiable.exists_locallyOfFiniteType_source (k := k) ℓ h
      have := isNoetherian_of_finiteType s
      have := IsCompactifiable.of_comp (ℓ := ℓ) (k := k) (b j) (Y.ι ≫ h)
      have : IrreducibleSpace (flagScheme out inn k d (sinkType i (a j) κ)) :=
        irreducibleSpace_flagScheme _ _ _ fun l => by
          rw [← hν', ← hκ', Finset.sum_apply]
      have := Y.ι.isOpenEmbedding.preirreducibleSpace
      have : NeZero (ℓ : k) := ⟨hℓ⟩
      refine prop_lowerShriek_congr hw'' (he.isConstantImage.prop_comp (Y.ι ≫ h)
        (prop_lowerShriek_of_isOpenImmersion t' Y.ι ?_ h ?_ (ih _ hν' hκ' t' ht' rfl)))
      · rw [ht', Scheme.Opens.range_ι]
        exact isCompl_compl
      · obtain ⟨e₁⟩ := nonempty_iso_flagComplex out inn k ℓ d _ hν' hκ'
        obtain ⟨e₂⟩ := nonempty_lowerShriek_constant_iso (hgood (sinkType i (a j) κ))
        have h' := hL (a j) ν hν'
        rw [ha] at h'
        exact (P n).prop_of_iso ((shiftFunctor _ _).mapIso e₁ ≪≫ shiftShiftNeg _ _ ≪≫ e₂.symm)
          ((P n).le_shift (-(Nat.card (ChartIndex out inn (sinkType i (a j) κ)) : ℤ)) _ h')

include hP hL in
/-- The restriction of Lusztig's complexes to a closed stratum. -/
theorem prop_pushforward_pullback_sinkLocus (n : ℕ) {Z : Scheme.{u}}
    (ι : Z ⟶ repSpace out inn k d) [IsClosedImmersion ι]
    (hι : Set.range ι = sinkLocus out inn k d i n) {m : ℕ} (ν : Fin m → I × ℕ)
    (hν : ∑ r, flagType ν r = d) : P n ((AdicComplex.pushforward ℓ ι).obj
      ((AdicComplex.pullback ℓ ι).obj (flagComplex out inn k ℓ d ν))) := by
  let f := flagMap out inn k d (flagType ν)
  have hf : IsGood ℓ k f := isGood_flagMap hℓ _
  have h := IsPullback.of_hasPullback f ι
  have hg : IsGood ℓ k (pullback.snd f ι ≫ ι) := MorphismProperty.comp_mem (@IsGood ℓ _ k _) _ _
    (MorphismProperty.of_isPullback h hf) (.of_isClosedImmersion ι)
  have := hg.isCompactifiable (repSpace out inn k d ↘ Spec (.of k))
  obtain ⟨e₁⟩ := nonempty_iso_flagComplex out inn k ℓ d ν hν rfl
  obtain ⟨e₂⟩ := hf.nonempty_iso_constant (repSpace out inn k d ↘ Spec (.of k)) h
  obtain ⟨e₃⟩ := nonempty_lowerShriek_constant_iso hg
  have key := prop_lowerShriek_sinkLocus hℓ hi hP hL n ν hν rfl (pullback.fst f ι)
    (by rw [Scheme.Pullback.range_fst, hι]) h.w
  let F := AdicComplex.pullback ℓ ι ⋙ AdicComplex.pushforward ℓ ι
  exact (P n).prop_of_iso (F.mapIso e₁ ≪≫ (F.commShiftIso _).app _ ≪≫ (shiftFunctor _ _).mapIso
    ((AdicComplex.pushforward ℓ ι).mapIso e₂ ≪≫ (AdicComplex.pushforwardComp' rfl).app _ ≪≫
      e₃.symm)).symm ((P n).le_shift _ _ key)

/-- Let `M` be a frame. The restriction of Lusztig's complexes to the closed stratum of `n` is built
from the members of `M` in `θ_i^n f`. -/
theorem IsFrame.deepPart_pullback {C : CartanDatum I}
    {M : CanonicalMember C d → AdicComplex ℓ (repSpace out inn k d)} (hM : IsFrame C M) (n : ℕ)
    {Z : Scheme.{u}} (ι : Z ⟶ repSpace out inn k d) [IsClosedImmersion ι]
    (hι : Set.range ι = sinkLocus out inn k d i n) {m : ℕ} (ν : Fin m → I × ℕ)
    (hν : ∑ r, flagType ν r = d) : deepPart C i n M ((AdicComplex.pushforward ℓ ι).obj
      ((AdicComplex.pullback ℓ ι).obj (flagComplex out inn k ℓ d ν))) :=
  prop_pushforward_pullback_sinkLocus hℓ hi (antitone_deepPart C M)
    (fun _ _ h => hM.deepPart_flagComplex _ h (theta_pow_dvd_dividedMonomial_sinkSequence C))
    n ι hι ν hν

end Sink

end ComparisonTheorems.GeometricCanonicalBasis
