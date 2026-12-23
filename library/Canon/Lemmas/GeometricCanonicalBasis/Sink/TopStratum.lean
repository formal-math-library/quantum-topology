import Canon.Lemmas.GeometricCanonicalBasis.Sink.Charts
import Canon.Lemmas.GeometricCanonicalBasis.Sink.Frame
import Canon.Lemmas.GeometricCanonicalBasis.Sink.Locus
import Canon.Lemmas.GeometricCanonicalBasis.Sink.Restriction
import Canon.Lemmas.GeometricCanonicalBasis.StoutAffineSpace
import Canon.Lemmas.GeometricCanonicalBasis.StoutClosed
import Canon.Lemmas.GeometricCanonicalBasis.StoutCover

/-!
# The members of a frame on the stratum of maximal rank at a sink

Let `i` be a sink of a quiver and let `b` be a member of the canonical basis that is divisible by
`θ_i ^ n` and not by `θ_i ^ (n + 1)`. If the members of a frame for a smaller dimension vector are
stout, then the complex of `b` is stout or zero on the representations whose image at `i` has at
most the codimension `n`.

## Main results

* `isStout_or_isZero_sinkLocus`: this statement.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry QuantumGroup LusztigAlgebraB
  TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k]

/-- A complex with support in a closed subscheme is stout or zero if its restriction is. -/
theorem isStout_or_isZero_of_isClosedImmersion {X Z : Scheme.{u}} [NoetherianSpace X]
    (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] (i : Z ⟶ X) [IsClosedImmersion i]
    {K : AdicComplex ℓ X} (h₀ : ∀ U : X.Opens, Disjoint (Set.range i) U →
      IsZero ((AdicComplex.pullback ℓ U.ι).obj K))
    (h : ((AdicComplex.pullback ℓ i).obj K).IsStout ∨ IsZero ((AdicComplex.pullback ℓ i).obj K)) :
    K.IsStout ∨ IsZero K := by
  obtain ⟨U, _, hU⟩ := exists_isCompl_of_isClosedImmersion i
  have := (isRecollement hU).isIso_unit_app (K := K) (h₀ U (U.range_ι ▸ hU.disjoint))
  let e := asIso ((AdicComplex.pullbackPushforwardAdjunction ℓ i).unit.app K)
  exact h.imp (fun h => isStout_of_iso e.symm (h.pushforward a i))
    fun h => ((AdicComplex.pushforward ℓ i).map_isZero h).of_iso e

variable {I Ω : Type u} [Finite I] [Finite Ω] {out inn : Ω → I} {t w : I → ℕ} {i : I} {n : ℕ}
  {C : CartanDatum I} {M : CanonicalMember C (t + w) → AdicComplex ℓ (repSpace out inn k (t + w))}
  {M' : CanonicalMember C w → AdicComplex ℓ (repSpace out inn k w)}

omit [Finite Ω] in
/-- A representation with a stable flag has a stable subspace, the first step of the flag. -/
theorem range_flagMap_subset {m : ℕ} {ν : Fin (m + 1) → I → ℕ} {d : I → ℕ} (h : ∑ r, ν r = d)
    {κ : Fin 2 → I → ℕ} (h₀ : κ 0 = ν 0) (h₁ : κ 0 + κ 1 = d) :
    Set.range (flagMap out inn k d ν) ⊆ Set.range (flagMap out inn k d κ) := by
  have key {m m' : ℕ} (e : m = m') (ν : Fin m' → I → ℕ) :
      Set.range (flagMap out inn k d (ν ∘ Fin.cast e)) = Set.range (flagMap out inn k d ν) := by
    subst e
    rfl
  have e : ν ∘ Fin.cast (add_comm 1 m) = Fin.append ![ν 0] fun r => ν r.succ := by
    rw [Fin.append_left_eq_cons]
    exact congrArg (· ∘ _) (Fin.cons_self_tail ν).symm
  rw [← key (add_comm 1 m), e]
  rw [Fin.sum_univ_succ] at h
  refine range_flagMap_append_subset (by simpa using h) (by simpa using h₀) ?_
  rw [← h, h₀] at h₁
  exact add_left_cancel h₁

omit [Finite Ω] in
/-- A member of the canonical basis of weight `d` is not divisible by `θ_i ^ n` if `n > d i`. -/
theorem IsFrame.le_of_dvd {d : I → ℕ}
    {M : CanonicalMember C d → AdicComplex ℓ (repSpace out inn k d)} (hM : IsFrame C M)
    {b : CanonicalMember C d} (hb : theta C i ^ n ∣ b.1) : n ≤ d i := by
  obtain ⟨m, ν, r, hν, hν', -⟩ := hM.exists_retract hb
  have h := congrFun hν' i
  rw [Fin.sum_univ_succ] at h
  simp [flagType, hν] at h
  omega

variable [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0)

include hℓ

/-- The inverse image of a stout perverse sheaf along the projection from an affine space over an
open subscheme is stout up to a shift, or zero. -/
theorem AdicComplex.IsStout.pullback_affineSpace_comp {S S₀ : Scheme.{u}} [NoetherianSpace S]
    (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] {P : AdicComplex ℓ S} (hP : P.IsStout)
    (ι : S₀ ⟶ S) [IsOpenImmersion ι] (J : Type u) [Finite J] :
    AdicComplex.IsStout
      (((AdicComplex.pullback ℓ (𝔸(J; S₀) ↘ S₀ ≫ ι)).obj P)⟦(Nat.card J : ℤ)⟧) ∨
      IsZero (((AdicComplex.pullback ℓ (𝔸(J; S₀) ↘ S₀ ≫ ι)).obj P)⟦(Nat.card J : ℤ)⟧) := by
  have : NoetherianSpace S₀ := ι.isOpenEmbedding.isInducing.noetherianSpace
  let e := (shiftFunctor _ (Nat.card J : ℤ)).mapIso
    ((AdicComplex.pullbackComp ℓ (𝔸(J; S₀) ↘ S₀) ι).app P)
  by_cases h : IsZero ((AdicComplex.pullback ℓ ι).obj P)
  · exact .inr (((shiftFunctor _ _).map_isZero ((AdicComplex.pullback ℓ _).map_isZero h)).of_iso
      e.symm)
  · exact .inl (isStout_of_iso e ((hP.pullback_of_isOpenImmersion s ι h).pullback_affineSpace
      hℓ (ι ≫ s) J))

/-- The complex of a member `b` of the canonical basis that is divisible by `θ_i ^ n` is zero where
there is no stable subspace of codimension `n` at `i`. -/
theorem IsFrame.isZero_pullback {S : Scheme.{u}} {d : I → ℕ}
    {M : CanonicalMember C d → AdicComplex ℓ (repSpace out inn k d)} (hM : IsFrame C M)
    {b : CanonicalMember C d} (hb : theta C i ^ n ∣ b.1) {κ : Fin 2 → I → ℕ}
    (h₀ : κ 0 = flagType ![(i, n)] 0) (h₁ : κ 0 + κ 1 = d) {x : S ⟶ repSpace out inn k d}
    [LocallyOfFiniteType x] [QuasiCompact x]
    (hx : ∀ p, x p ∉ Set.range (flagMap out inn k d κ)) :
    IsZero ((AdicComplex.pullback ℓ x).obj (M b)) := by
  obtain ⟨m, ν, r, hν, hν', ⟨e⟩⟩ := hM.exists_retract hb
  have h := isZero_pullback_flagComplex (x := x) hℓ hν' fun p hp =>
    hx p (range_flagMap_subset hν' (h₀.trans (by simp [flagType, hν])) h₁ hp)
  exact IsZero.of_mono_eq_zero (e.map (AdicComplex.pullback ℓ x)).i
    ((((shiftFunctor _ r).map_isZero h).of_iso
      (((AdicComplex.pullback ℓ x).commShiftIso r).app _)).eq_of_tgt _ _)

/-- The complex of a member `b` of the canonical basis is stout or zero where the image at the sink
`i` has at most the codimension `n`, if `b` is divisible by `θ_i ^ n` and not by `θ_i ^ (n + 1)`. -/
theorem isStout_or_isZero_of_sink (hM : IsFrame C M) (hM' : IsFrame C M')
    (hS : ∀ c, (M' c).IsStout) (hi : ∀ h, out h ≠ i) (ht : flagType ![(i, n)] 0 = t)
    {κ : Fin 2 → I → ℕ} (hκ₀ : κ 0 i = t i + 1) (hκ₁ : κ 1 i = w i - 1)
    (hκ : ∀ j ≠ i, κ 0 j = 0 ∧ κ 1 j = w j) {U : Scheme.{u}}
    (j : U ⟶ repSpace out inn k (t + w)) [IsOpenImmersion j]
    (hj : Set.range j = (Set.range (flagMap out inn k (t + w) κ))ᶜ) {b : CanonicalMember C (t + w)}
    (hb : theta C i ^ n ∣ b.1) (hb' : ¬ theta C i ^ (n + 1) ∣ b.1) :
    ((AdicComplex.pullback ℓ j).obj (M b)).IsStout ∨
      IsZero ((AdicComplex.pullback ℓ j).obj (M b)) := by
  classical
  have ht' (l : I) (hl : l ≠ i) : t l = 0 := by simp [← ht, flagType, hl]
  obtain ⟨c, hc⟩ := exists_canonicalMember_dvd_sub ht b hb hb'
  obtain ⟨S₀, P, ι, j', κ', ψ, hψ, _, sq, hκ', ⟨b₀, hb₀⟩, hs⟩ :=
    exists_isCellularCover_of_sink hi ht' hκ₀ hκ₁ hκ j hj
  choose s hs₁ hs₂ using hs
  -- finiteness
  have h₁ := noetherianSpace_of_locallyOfFiniteType (repSpace out inn k (t + w) ↘ Spec (.of k))
  have h₁' := noetherianSpace_of_locallyOfFiniteType (repSpace out inn k w ↘ Spec (.of k))
  have h₂ : NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  have h₃ : NoetherianSpace P := κ'.isClosedEmbedding.isInducing.noetherianSpace
  have h₄ : NoetherianSpace S₀ := ι.isOpenEmbedding.isInducing.noetherianSpace
  let J := {a : ChartIndex out inn ![t, w] // a ∉ Set.range quotIndex ∧ a ∉ Set.range subIndex}
  have h₅ : NoetherianSpace 𝔸(J; S₀) := (ψ b₀).isOpenEmbedding.isInducing.noetherianSpace
  have h₆ (σ) : QuasiCompact (ψ σ) := quasiCompact_of_noetherianSpace_source _
  -- the complexes on the charts
  let N (σ) (c : CanonicalMember C w) := ((AdicComplex.pullback ℓ (s σ ≫ subMap out inn k t w)).obj
    (M' c))⟦(inductionShift out inn t w : ℤ)⟧
  have hN (σ c) : (N σ c).IsStout ∨ IsZero (N σ c) := by
    simp only [N, hs₂, ← card_chartIndex_compl]
    exact (hS c).pullback_affineSpace_comp hℓ (repSpace out inn k w ↘ Spec (.of k)) ι _
  have key (σ) : Nonempty ((AdicComplex.pullback ℓ (ψ σ ≫ κ' ≫ j)).obj (M b) ≅ N σ c) := by
    have : QuasiCompact (ψ σ ≫ κ' ≫ j) := quasiCompact_of_noetherianSpace_source _
    have : QuasiCompact (s σ ≫ subMap out inn k t w) := quasiCompact_of_noetherianSpace_source _
    have : LocallyOfFiniteType (s σ ≫ subMap out inn k t w) := by
      rw [hs₂]
      infer_instance
    refine nonempty_iso_member_of_sink hℓ ht hκ₀ hκ₁ hκ hi (s := s σ) ?_ (fun p => ?_) hM hM'
      (N := N σ) (fun c => rfl) (fun c h => ?_) (fun c c' m h e => ?_) hc
    · rw [hs₁, Category.assoc, sq.w]
    · exact hj.le ⟨(ψ σ ≫ κ') p, rfl⟩
    · exact ((hN σ c).resolve_right h).isLocalRing_end
    · obtain ⟨e⟩ := e
      have h' : ¬ IsZero (N σ c') := fun h' => h (((shiftFunctor _ m).map_isZero h').of_iso e)
      exact eq_of_isPerverse_shift h' (isPerverse_of_iso e ((hN σ c).resolve_right h).isPerverse)
        (isPerverse_of_iso ((shiftFunctorZero _ ℤ).symm.app _)
          ((hN σ c').resolve_right h').isPerverse)
  have key' (σ) : Nonempty ((AdicComplex.pullback ℓ (ψ σ)).obj ((AdicComplex.pullback ℓ κ').obj
      ((AdicComplex.pullback ℓ j).obj (M b))) ≅ N σ c) := by
    obtain ⟨e⟩ := key σ
    exact ⟨(AdicComplex.pullback ℓ (ψ σ)).mapIso ((AdicComplex.pullbackComp ℓ κ' j).app (M b)) ≪≫
      (AdicComplex.pullbackComp ℓ (ψ σ) (κ' ≫ j)).app (M b) ≪≫ e⟩
  refine isStout_or_isZero_of_isClosedImmersion (j ≫ repSpace out inn k (t + w) ↘ Spec (.of k)) κ'
    (fun V hV => ?_) ?_
  · have : NoetherianSpace V := V.ι.isOpenEmbedding.isInducing.noetherianSpace
    have : QuasiCompact (V.ι ≫ j) := quasiCompact_of_noetherianSpace_source _
    refine (hM.isZero_pullback hℓ hb (κ := ![t, w]) ht.symm rfl fun v hv => ?_).of_iso
      ((AdicComplex.pullbackComp ℓ V.ι j).app (M b))
    have h : V.ι v ∈ Set.range κ' := by
      rw [range_of_isPullback sq.flip]
      exact hv
    exact Set.disjoint_left.1 hV h (V.range_ι.le ⟨v, rfl⟩)
  · refine hb₀.isStout_or_isZero (κ' ≫ j ≫ repSpace out inn k (t + w) ↘ Spec (.of k))
      (fun σ => ?_) fun σ => ?_
    · obtain ⟨e⟩ := key' σ
      exact (hN σ c).imp (isStout_of_iso e.symm) fun h => h.of_iso e
    · obtain ⟨e⟩ := key' σ
      exact ⟨((AdicComplex.pullback ℓ ι).obj (M' c))⟦(inductionShift out inn t w : ℤ)⟧,
        ⟨e ≪≫ (shiftFunctor _ _).mapIso ((eqToIso (congrArg _ (hs₂ σ))).app (M' c) ≪≫
          (AdicComplex.pullbackComp ℓ _ ι).symm.app (M' c)) ≪≫
          (((AdicComplex.pullback ℓ _).commShiftIso _).app _).symm⟩⟩

/-- Let `b` be a member of the canonical basis that is divisible by `θ_i ^ n` and not by
`θ_i ^ (n + 1)`. If the members of the frame for the remaining dimension vector are stout, then the
complex of `b` is stout or zero outside the closed stratum of `n + 1`. -/
theorem isStout_or_isZero_sinkLocus {d : I → ℕ}
    {M : CanonicalMember C d → AdicComplex ℓ (repSpace out inn k d)}
    (hM : IsFrame C M) (hM' : IsFrame C M') (hS : ∀ c, (M' c).IsStout)
    (hi : ∀ h, out h ≠ i) (hd : flagType ![(i, n)] 0 + w = d) {b : CanonicalMember C d}
    (hb : theta C i ^ n ∣ b.1) (hb' : ¬ theta C i ^ (n + 1) ∣ b.1) :
    let j := Scheme.Opens.ι (sinkLocus out inn k d i (n + 1)).compl
    ((AdicComplex.pullback ℓ j).obj (M b)).IsStout ∨
      IsZero ((AdicComplex.pullback ℓ j).obj (M b)) := by
  classical
  subst hd
  refine isStout_or_isZero_of_sink hℓ hM hM' hS hi rfl
    (κ := ![Pi.single i (n + 1), flagType ![(i, n)] 0 + w - Pi.single i (n + 1)])
    (by simp [flagType]) ?_ (by simp +contextual [flagType]) _ ?_ hb hb'
  · simp [flagType]
    omega
  · rw [Scheme.Opens.range_ι]
    rfl

end ComparisonTheorems.GeometricCanonicalBasis
