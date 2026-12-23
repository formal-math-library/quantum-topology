import Canon.Lemmas.GeometricCanonicalBasis.AffineBundleContractible
import Canon.Lemmas.GeometricCanonicalBasis.ContractibleMorphism
import Canon.Lemmas.GeometricCanonicalBasis.FlagSorted
import Canon.Lemmas.GeometricCanonicalBasis.LineConstant
import Canon.Lemmas.GeometricCanonicalBasis.Sink.ClosedImage
import Canon.Lemmas.GeometricCanonicalBasis.Sink.ClosedSubset
import Canon.Lemmas.GeometricCanonicalBasis.Sink.Generation
import Canon.Lemmas.GeometricCanonicalBasis.Sink.Induction
import Canon.Lemmas.GeometricCanonicalBasis.SmoothPair.Purity

/-!
# Direct images over the strata at a sink

Let `i` be a sink of a graph, and let `M` be a frame. We show that the part of Lusztig's complexes
with support in the closed stratum of `n` is built from the members of `M` in `θ_i^n f`.

## Main results

* `prop_pushforward_of_sink`: the direct images from the complements of the closed strata are built
  from each other.
* `IsFrame.deepPart_upperShriek`: the statement on Lusztig's complexes.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace QuantumGroup Scheme IdealSheafData
  LusztigAlgebraB

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard isNoetherian_repSpace

open AdicComplex

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- If the part of the constant sheaf with support in a closed subscheme is a shift of the constant
sheaf, then a direct image is built from the direct images from the closed subscheme and from its
complement. -/
theorem prop_pushforward_constant {X Z U E : Scheme.{u}} {Q : ObjectProperty (AdicComplex ℓ E)}
    [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms] {i : Z ⟶ X} {j : U ⟶ X}
    (h : IsRecollement (pullbackPushforwardAdjunction ℓ i) (pullbackPushforwardAdjunction ℓ j))
    {S : AdicComplex ℓ X ⥤ AdicComplex ℓ Z} (adj : pushforward ℓ i ⊣ S) {n : ℤ}
    (e : S.obj (constant ℓ X) ≅ (constant ℓ Z)⟦n⟧) (f : X ⟶ E)
    (hi : Q ((pushforward ℓ (i ≫ f)).obj (constant ℓ Z)))
    (hj : Q ((pushforward ℓ (j ≫ f)).obj (constant ℓ U))) :
    Q ((pushforward ℓ f).obj (constant ℓ X)) := by
  obtain ⟨δ, hT⟩ := h.exists_triangle_unit adj (constant ℓ X)
  refine Q.ext_of_isTriangulatedClosed₂ _ ((pushforward ℓ f).map_distinguished _ hT) ?_ ?_
  · exact Q.prop_of_iso (((pushforward ℓ (i ≫ f)).commShiftIso n).symm.app _ ≪≫
      (pushforward ℓ (i ≫ f)).mapIso e.symm ≪≫ ((pushforwardComp ℓ i f).app _).symm)
        (Q.le_shift n _ hi)
  · exact Q.prop_of_iso ((pushforward ℓ (j ≫ f)).mapIso (pullbackConstantIso ℓ j).symm ≪≫
      ((pushforwardComp ℓ j f).app _).symm) hj

variable {I Ω : Type u} [Finite I] [Finite Ω] {out inn : Ω → I} {k : Type u} [Field k] {d : I → ℕ}
  {i : I}

/-- Flags of a type that belongs to a stratum lie over this stratum. -/
theorem range_flagMap_sinkType_subset {m : ℕ} {a : Fin m → ℕ} {w : Fin m → I → ℕ}
    (hw : ∑ r, w r = d) (h : ∀ r, a r ≤ w r i) :
    Set.range (flagMap out inn k d (sinkType i a w)) ⊆ sinkLocus out inn k d i (∑ r, a r) := by
  classical
  have h₁ : ∑ r, Pi.single i (a r) = (Pi.single i (∑ r, a r) : I → ℕ) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have h₂ := sum_sinkType h
  rw [sinkType, Fin.sum_univ_add] at h₂
  simp only [Fin.append_left, Fin.append_right] at h₂
  refine range_flagMap_append_subset (h₂.trans hw) h₁.symm ?_
  rw [← hw, ← h₂, h₁]
  exact funext fun j ↦ Nat.add_sub_cancel_left _ _

/-- The closed stratum of `n` is empty as soon as `n` exceeds the dimension at the sink. -/
theorem sinkLocus_eq_bot (hi : ∀ h, out h ≠ i) {n : ℕ} (h : d i < n) :
    sinkLocus out inn k d i n = ⊥ := by
  refine SetLike.coe_injective (Set.eq_empty_of_forall_notMem fun x hx ↦ ?_)
  have := (mem_sinkLocus_iff hi (𝟙 _) x).1 hx
  omega

variable [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0) (hi : ∀ h, out h ≠ i)

include hℓ hi

/-- The direct image of the constant sheaf from the scheme of flags over the complement of the
closed stratum of `n + 1` is built from the one over the complement of the closed stratum of `n` and
from those of the types that begin with `n i`. -/
theorem prop_pushforward_of_sink {Q : ObjectProperty (AdicComplex ℓ (repSpace out inn k d))}
    [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms] {m : ℕ} {w : Fin m → I → ℕ} {n : ℕ}
    (h : ∀ a : Fin m → ℕ, ∑ r, a r = n → (∀ r, a r ≤ w r i) →
      Q ((pushforward ℓ ((flagMap out inn k d (sinkType i a w) ⁻¹ᵁ
        (sinkLocus out inn k d i (n + 1)).compl).ι ≫ flagMap out inn k d (sinkType i a w))).obj
          (constant ℓ _)))
    (h' : Q ((pushforward ℓ ((flagMap out inn k d w ⁻¹ᵁ (sinkLocus out inn k d i n).compl).ι ≫
      flagMap out inn k d w)).obj (constant ℓ _))) :
    Q ((pushforward ℓ ((flagMap out inn k d w ⁻¹ᵁ (sinkLocus out inn k d i (n + 1)).compl).ι ≫
      flagMap out inn k d w)).obj (constant ℓ _)) := by
  have hsmooth {m : ℕ} (v : Fin m → I → ℕ) :
      Smooth (flagMap out inn k d v ≫ repSpace out inn k d ↘ Spec (.of k)) :=
    have := smoothOfRelativeDimension_flagScheme out inn k d v
    SmoothOfRelativeDimension.smooth (Nat.card (ChartIndex out inn v)) _
  refine prop_of_sink_pieces (S := fun X f ↦ Q ((pushforward ℓ f).obj (constant ℓ X))) ?_ ?_ hi h h'
  · intro m v V Z U c j _ _ hcompl _ _ h₁ h₂
    have := hsmooth v
    let s := V.ι ≫ flagMap out inn k d v ≫ repSpace out inn k d ↘ Spec (.of k)
    have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian s
    obtain ⟨n, ⟨e⟩⟩ : ∃ n : ℤ, Nonempty ((upperShriek ℓ c).obj (constant ℓ V) ≅
        (constant ℓ Z)⟦n⟧) := by
      obtain hZ | hZ := isEmpty_or_nonempty Z
      · exact ⟨0, ⟨(isZero_of_isEmpty _).iso (isZero_of_isEmpty _)⟩⟩
      · have : IrreducibleSpace Z := ⟨hZ⟩
        exact exists_upperShriek_constant_iso (fun N _ ↦
          have := LocallyOfFiniteType.isLocallyNoetherian (𝔸(N; Spec (.of k)) ↘ Spec (.of k))
          hasLinePurity_constant hℓ (𝔸(N; _) ↘ _)) c s
    exact prop_pushforward_constant (isRecollement hcompl) (upperShriekAdjunction ℓ c) e _ h₁ h₂
  · intro m v V X g e hg h₁
    have := hsmooth v
    let s := V.ι ≫ flagMap out inn k d v ≫ repSpace out inn k d ↘ Spec (.of k)
    have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian s
    have : IsIso (constantUnit ℓ g) :=
      isIso_constantUnit_of_isContractible hℓ s g hg.exists_isContractible
    exact Q.prop_of_iso ((pushforward ℓ (V.ι ≫ flagMap out inn k d v)).mapIso
      (asIso (constantUnit ℓ g)) ≪≫ (pushforwardComp ℓ g _).app _) h₁

/-- Let `M` be a frame. The part of Lusztig's complexes with support in the closed stratum of `n` is
built from the members of `M` in `θ_i^n f`. -/
theorem IsFrame.deepPart_upperShriek {C : CartanDatum I}
    {M : CanonicalMember C d → AdicComplex ℓ (repSpace out inn k d)} (hM : IsFrame C M) (n : ℕ)
    {m : ℕ} (ν : Fin m → I × ℕ) (hν : ∑ r, flagType ν r = d) :
    deepPart C i (n + 1) M
      ((pushforward ℓ (vanishingIdeal (sinkLocus out inn k d i (n + 1))).subschemeι).obj
        ((upperShriek ℓ (vanishingIdeal (sinkLocus out inn k d i (n + 1))).subschemeι).obj
          (flagComplex out inn k ℓ d ν))) := by
  let T (n : ℕ) := deepPart C i n M
  let Φ (n : ℕ) := upperShriek ℓ (vanishingIdeal (sinkLocus out inn k d i n)).subschemeι ⋙
    pushforward ℓ (vanishingIdeal (sinkLocus out inn k d i n)).subschemeι
  suffices h : ∀ ν : FlagSequence d, T (n + 1) ((Φ (n + 1)).obj
      ((pushforward ℓ (flagMap out inn k d (flagType ν.2.1))).obj (constant ℓ _))) from
    (T (n + 1)).prop_of_iso (((Φ (n + 1)).commShiftIso _).symm.app _)
      ((T (n + 1)).le_shift _ _ (h ⟨m, ν, hν⟩))
  intro ν
  refine prop_part_of_pieces (L := fun ν : FlagSequence d ↦
      (pushforward ℓ (flagMap out inn k d (flagType ν.2.1))).obj (constant ℓ _))
    (J := fun n ν ↦ (pushforward ℓ ((flagMap out inn k d (flagType ν.2.1) ⁻¹ᵁ
      (sinkLocus out inn k d i (n + 1)).compl).ι ≫ flagMap out inn k d (flagType ν.2.1))).obj
        (constant ℓ _))
    (s := fun n ν ↦ theta C i ^ n ∣ dividedMonomial C ν.2.1 ∧
      Set.range (flagMap out inn k d (flagType ν.2.1)) ⊆ sinkLocus out inn k d i n)
    Φ (T := T) (N := max n (d i)) (fun n ν Q _ _ h ↦ ?_) (fun n ν Q _ _ h h' ↦ ?_) (fun n ν ↦ ?_)
      (fun n ν h ↦ ?_) (fun n ν ↦ ?_) (fun ν ↦ ?_) (antitone_deepPart C M) (fun n ν h ↦ ?_)
        (le_max_left _ _) ν
  · refine (prop_pushforward_iff_of_upperShriek _ _ _ h).trans (Q.prop_iff_of_iso ?_)
    exact (pushforward ℓ _).mapIso (pullbackConstantIso ℓ _)
  · refine prop_pushforward_of_sink hℓ hi (fun a ha ha' ↦ ?_) h'
    have key {κ : Fin (ν.1 + ν.1) → I → ℕ} (hκ : flagType (sinkSequence i a ν.2.1) = κ)
        (hκ' : ∑ r, κ r = d) (hκ'' : Set.range (flagMap out inn k d κ) ⊆
          sinkLocus out inn k d i (n + 1)) : Q ((pushforward ℓ ((flagMap out inn k d κ ⁻¹ᵁ
            (sinkLocus out inn k d i (n + 1 + 1)).compl).ι ≫ flagMap out inn k d κ)).obj
              (constant ℓ _)) := by
      subst hκ
      exact h ⟨_, sinkSequence i a ν.2.1, hκ'⟩
        ⟨ha ▸ theta_pow_dvd_dividedMonomial_sinkSequence C, hκ''⟩
    exact key (flagType_sinkSequence ha') ((sum_sinkType ha').trans ν.2.2)
      (ha ▸ range_flagMap_sinkType_subset ν.2.2 ha')
  · have h₁ := isZero_upperShriek_pushforward (flagMap out inn k d (flagType ν.2.1))
      (sinkLocus out inn k d i (n + 1)) (constant ℓ _)
    exact (pushforward ℓ (vanishingIdeal
      (sinkLocus out inn k d i (n + 1))).subschemeι).map_isZero h₁
  · have h₁ := isZero_pullback_pushforward_of_subset (flagMap out inn k d (flagType ν.2.1))
      (sinkLocus out inn k d i n) h.2 (constant ℓ _)
    exact nonempty_upperShriek_iso_of_isZero h₁
  · have h₁ : Set.range (vanishingIdeal (sinkLocus out inn k d i (n + 1))).subschemeι ⊆
        sinkLocus out inn k d i n := by
      rw [range_subschemeι, coe_support_vanishingIdeal]
      exact sinkLocus_antitone hi n.le_succ
    have h₂ := isZero_pullback_pushforward_of_subset (ℓ := ℓ) _ _ h₁
    exact nonempty_upperShriek_iso_of_isZero (h₂ _)
  · have h : sinkLocus out inn k d i (max n (d i) + 1) = ⊥ :=
      sinkLocus_eq_bot hi ((le_max_right _ _).trans_lt (Nat.lt_succ_self _))
    have : IsEmpty (vanishingIdeal (sinkLocus out inn k d i (max n (d i) + 1))).subscheme :=
      h ▸ isEmpty_subscheme_bot
    exact (pushforward ℓ (vanishingIdeal (sinkLocus out inn k d i
      (max n (d i) + 1))).subschemeι).map_isZero (isZero_of_isEmpty _)
  · have h₁ := hM.deepPart_flagComplex ν.2.1 ν.2.2 h.1
    exact ((T n).prop_shift_iff_of_isStableUnderShift _ _).1 h₁

end ComparisonTheorems.GeometricCanonicalBasis
