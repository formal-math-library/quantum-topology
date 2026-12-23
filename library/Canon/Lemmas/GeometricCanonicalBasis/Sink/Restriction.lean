import Canon.Lemmas.GeometricCanonicalBasis.FlagComplex
import Canon.Lemmas.GeometricCanonicalBasis.FlagGood
import Canon.Lemmas.GeometricCanonicalBasis.PavedImage
import Canon.Lemmas.GeometricCanonicalBasis.Sink.OpenStratum
import Canon.Lemmas.GeometricCanonicalBasis.Sink.FrameTransfer

/-!
# Lusztig's complexes on the stratum of maximal rank at a sink

Let `i` be a sink of a quiver and let `0 → W → V → T → 0` be a family of exact sequences of
representations such that `T` is concentrated at `i`, has dimension `n` there, and such that `W` is
the image of `V` at `i`. The complex of a sequence of dimension vectors that begins with `n i`
restricts to the family as the complex of the other dimension vectors for `W`, up to a shift. If the
sequence begins with `(n + 1) i`, then the restriction is zero. So the members of a frame for `V`
restrict to members of a frame for `W`.

## Main results

* `nonempty_iso_of_sink`, `isZero_of_sink`: the restrictions of Lusztig's complexes.
* `nonempty_iso_member_of_sink`: the restrictions of the members of a frame.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

/-- The shifts of an object have the same class with respect to the shifts of the family. -/
theorem HasClass.shift {D B V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V] {v : B → V}
    [Category* D] [Preadditive D] [HasFiniteBiproducts D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] {M : B → D} {X : D} {x : V} (h : HasClass v M X x)
    (m : ℤ) : HasClass v (fun b => (M b)⟦m⟧) (X⟦m⟧) x := by
  obtain ⟨n, b, s, ⟨e⟩, hx⟩ := h
  exact ⟨n, b, s, ⟨(shiftFunctor D m).mapIso e ≪≫ (shiftFunctor D m).mapBiproduct _ ≪≫
    biproduct.mapIso fun r => shiftComm (M (b r)) (s r) m⟩, hx⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] {S X Y X' Y' : Scheme.{u}}

/-- The direct image of the constant sheaf along a good morphism commutes with base change. -/
theorem IsGood.nonempty_iso_constant {f : Y ⟶ X} (hf : IsGood ℓ k f) (x : X ⟶ Spec (.of k))
    [LocallyOfFiniteType x] [QuasiCompact x] {g : X' ⟶ X} {g' : Y' ⟶ Y} {f' : Y' ⟶ X'}
    (sq : IsPullback g' f' f g) [LocallyOfFiniteType g] [QuasiCompact g] :
    Nonempty ((AdicComplex.pullback ℓ g).obj ((AdicComplex.pushforward ℓ f).obj (.constant ℓ Y)) ≅
      (AdicComplex.pushforward ℓ f').obj (.constant ℓ Y')) := by
  have hc : (AdicComplex.constant ℓ Y).IsConstructible := isConstructible_single
    (isConstructible_of_iso unitIsoFree.symm (isConstructible_free _)) 0
  have := hf.isIso_baseChange (.of_id_fst (f := f)) sq x hc
  exact ⟨asIso ((AdicComplex.baseChange sq.w).app (.constant ℓ Y)) ≪≫
    (AdicComplex.pushforward ℓ f').mapIso (AdicComplex.pullbackConstantIso ℓ g')⟩

variable [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0) {I Ω : Type u} [Finite I] [Finite Ω] {out inn : Ω → I}
  {t w : I → ℕ} {i : I} {n : ℕ}

include hℓ

section

variable {d : I → ℕ} {x : S ⟶ repSpace out inn k d} [LocallyOfFiniteType x] [QuasiCompact x]

/-- Lusztig's complexes are zero where the representations have no stable flags. -/
theorem isZero_pullback_flagComplex {m : ℕ} {ν : Fin m → I × ℕ} (hν : ∑ r, flagType ν r = d)
    (hx : ∀ p, x p ∉ Set.range (flagMap out inn k d (flagType ν))) :
    IsZero ((AdicComplex.pullback ℓ x).obj (flagComplex out inn k ℓ d ν)) := by
  obtain ⟨f⟩ := nonempty_iso_flagComplex out inn k ℓ d ν hν rfl
  have h := IsPullback.of_hasPullback (flagMap out inn k d (flagType ν)) x
  obtain ⟨g⟩ := (isGood_flagMap hℓ _).nonempty_iso_constant
    (repSpace out inn k d ↘ Spec (.of k)) h
  have : IsEmpty (pullback (flagMap out inn k d (flagType ν)) x :) :=
    ⟨fun q => hx (pullback.snd _ x q) ⟨pullback.fst _ x q, congrArg (fun f => f q) h.w⟩⟩
  exact ((shiftFunctor _ _).map_isZero (((AdicComplex.pushforward ℓ _).map_isZero
    isZero_constant_of_isEmpty).of_iso g)).of_iso
      ((AdicComplex.pullback ℓ x).mapIso f ≪≫ ((AdicComplex.pullback ℓ x).commShiftIso _).app _)

end

variable (ht : flagType ![(i, n)] 0 = t) {κ : Fin 2 → I → ℕ} (hκ₀ : κ 0 i = t i + 1)
  (hκ₁ : κ 1 i = w i - 1) (hκ : ∀ j ≠ i, κ 0 j = 0 ∧ κ 1 j = w j)

include ht hκ₀ hκ₁ hκ

/-- The complex of a sequence that begins with `(n + 1) i` is zero where the image at `i` has at
least the codimension `n`. -/
theorem isZero_of_sink {x : S ⟶ repSpace out inn k (t + w)}
    (hx : ∀ p, x p ∉ Set.range (flagMap out inn k (t + w) κ)) [LocallyOfFiniteType x]
    [QuasiCompact x] {m : ℕ} (ν : Fin m → I × ℕ)
    (hν : ∑ r, flagType (Fin.append ![(i, n + 1)] ν) r = t + w) :
    IsZero ((AdicComplex.pullback ℓ x).obj
      (flagComplex out inn k ℓ (t + w) (Fin.append ![(i, n + 1)] ν))) := by
  refine isZero_pullback_flagComplex hℓ hν fun p hp => hx p ?_
  have hν' : ∑ r, flagType ![(i, n + 1)] r + ∑ r, flagType ν r = t + w := by
    rw [← hν, sum_flagType_append_single, Fin.sum_univ_one]
  rw [flagType_append] at hp
  refine range_flagMap_append_subset hν' (funext fun j => ?_) (funext fun j => ?_) hp
  · obtain rfl | hj := eq_or_ne j i
    · simp [hκ₀, ← ht, flagType]
    · simp [hκ j hj, flagType, hj]
  · have := congrFun hν' j
    obtain rfl | hj := eq_or_ne j i
    · simp [← ht, flagType] at this ⊢
      omega
    · simp [← ht, flagType, hj] at this ⊢
      simp [this, hκ j hj]

variable (hi : ∀ h, out h ≠ i) {s : S ⟶ sequenceScheme out inn k t w}
  {x : S ⟶ repSpace out inn k (t + w)}
  (hs : (s ≫ imageMap out inn k t w) ≫ flagMap out inn k (t + w) ![t, w] = x)
  (hx : ∀ p, x p ∉ Set.range (flagMap out inn k (t + w) κ))
  [LocallyOfFiniteType x] [QuasiCompact x] [LocallyOfFiniteType (s ≫ subMap out inn k t w)]
  [QuasiCompact (s ≫ subMap out inn k t w)]

include hi hs hx

/-- The complex of a sequence that begins with `n i` is the complex of the other dimension vectors
for the image `W` where this image has the codimension `n` at `i`, up to a shift. -/
theorem nonempty_iso_of_sink {m : ℕ} (ν : Fin m → I × ℕ) (hν : ∑ r, flagType ν r = w) :
    Nonempty ((AdicComplex.pullback ℓ x).obj
      (flagComplex out inn k ℓ (t + w) (Fin.append ![(i, n)] ν)) ≅
        ((AdicComplex.pullback ℓ (s ≫ subMap out inn k t w)).obj
          (flagComplex out inn k ℓ w ν))⟦(inductionShift out inn t w : ℤ)⟧) := by
  have ht' (j : I) (hj : j ≠ i) : t j = 0 := by
    simp [← ht, flagType, hj]
  obtain ⟨Q, e, e', q, h, h'⟩ := exists_isPullback_of_sink hi ht' hκ₀ hκ₁ hκ ht hν hs hx
  have hd : ∑ r, flagType (Fin.append ![(i, n)] ν) r = t + w := by
    rw [sum_flagType_append_single, ht, hν]
  obtain ⟨f⟩ := nonempty_iso_flagComplex out inn k ℓ (t + w) (Fin.append ![(i, n)] ν) hd
    (flagType_append ..).symm
  obtain ⟨f'⟩ := nonempty_iso_flagComplex out inn k ℓ w ν hν rfl
  have hg (d : I → ℕ) {m : ℕ} (ν : Fin m → I → ℕ) : IsGood ℓ k (flagMap out inn k d ν) :=
    isGood_flagMap hℓ ν
  obtain ⟨g⟩ := (hg _ _).nonempty_iso_constant (repSpace out inn k (t + w) ↘ Spec (.of k)) h
  obtain ⟨g'⟩ := (hg _ _).nonempty_iso_constant (repSpace out inn k w ↘ Spec (.of k)) h'
  have hN := card_chartIndex_append out inn (ν := flagType ![(i, n)]) (by simpa using ht) hν
  have hN' : Nat.card (ChartIndex out inn (flagType ![(i, n)])) = 0 := by
    have := Fintype.ofFinite I
    have := Fintype.ofFinite Ω
    rw [card_chartIndex]
    simp [ht, ht' _ (hi _)]
  exact ⟨(AdicComplex.pullback ℓ x).mapIso f ≪≫
    ((AdicComplex.pullback ℓ x).commShiftIso _).app _ ≪≫ (shiftFunctor _ _).mapIso (g ≪≫ g'.symm) ≪≫
    (shiftFunctorAdd' _ _ _ _ (by rw [hN, hN']; push_cast; ring)).app _ ≪≫
    (shiftFunctor _ _).mapIso ((((AdicComplex.pullback ℓ _).commShiftIso _).app _).symm ≪≫
        (AdicComplex.pullback ℓ _).mapIso f'.symm)⟩

open QuantumGroup LusztigAlgebraB FurtherTheorems.CanonicalBasis in
/-- The member `b` of a frame restricts to the member `c` of a frame for the image `W` if `b` is the
product of a divided power of `θ_i` and `c` up to multiples of a higher power. -/
theorem nonempty_iso_member_of_sink {C : CartanDatum I}
    {M : CanonicalMember C (t + w) → AdicComplex ℓ (repSpace out inn k (t + w))} (hM : IsFrame C M)
    {M' : CanonicalMember C w → AdicComplex ℓ (repSpace out inn k w)} (hM' : IsFrame C M')
    {N : CanonicalMember C w → AdicComplex ℓ S}
    (hN : ∀ c, N c = ((AdicComplex.pullback ℓ (s ≫ subMap out inn k t w)).obj
      (M' c))⟦(inductionShift out inn t w : ℤ)⟧)
    (hN₁ : ∀ c, ¬ IsZero (N c) → IsLocalRing (End (N c)))
    (hN₂ : ∀ c c' (s : ℤ), ¬ IsZero (N c) → Nonempty (N c ≅ (N c')⟦s⟧) → s = 0)
    {b : CanonicalMember C (t + w)} {c : CanonicalMember C w}
    (hbc : theta C i ^ (n + 1) ∣ b.1 - dividedPower C (i, n) * c.1) :
    Nonempty ((AdicComplex.pullback ℓ x).obj (M b) ≅ N c) := by
  obtain rfl : N = _ := funext hN
  refine nonempty_iso_of_dvd_sub ht (R := fun b => (AdicComplex.pullback ℓ x).obj (M b)) hN₁ hN₂
    (fun ν => ?_) (fun ν => ?_) hbc
  · have h : HasClass (fun b => b.1) M _ _ := hM.exists_iso (Fin.append ![(i, n)] ν.2.1) (by
      rw [sum_flagType_append_single, ht, ν.2.2])
    have h' : HasClass (fun b => b.1) M' _ _ := hM'.exists_iso ν.2.1 ν.2.2
    obtain ⟨e⟩ := nonempty_iso_of_sink hℓ ht hκ₀ hκ₁ hκ hi hs hx ν.2.1 ν.2.2
    exact ⟨_, h.map _, ((h'.map _).shift _).of_iso e⟩
  · have h : HasClass (fun b => b.1) M _ _ := hM.exists_iso _ ν.2
    exact ⟨_, isZero_of_sink hℓ ht hκ₀ hκ₁ hκ hx ν.1.2 ν.2, h.map _⟩

end ComparisonTheorems.GeometricCanonicalBasis
