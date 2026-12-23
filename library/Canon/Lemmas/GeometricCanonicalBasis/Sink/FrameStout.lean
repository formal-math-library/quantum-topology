import Canon.Lemmas.GeometricCanonicalBasis.Sink.DirectImage
import Canon.Lemmas.GeometricCanonicalBasis.Sink.StoutStep
import Canon.Lemmas.GeometricCanonicalBasis.Sink.TopStratum

/-!
# Frames of stout perverse sheaves at a sink

Let `i` be a sink of a quiver, and let `M` be a frame. If there are frames of stout perverse sheaves
for all smaller dimension vectors, then the members of `M` that belong to `θ_i f` are stout. This is
shown by induction on the strata of the space of representations, starting with the deepest one.

## Main results

* `IsFrame.isStout_of_sink`: this statement.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry QuantumGroup LusztigAlgebraB
  TopologicalSpace ObjectProperty Scheme.IdealSheafData

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard isNoetherian_repSpace

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] {I Ω : Type u} [Finite I] [Finite Ω]
  {out inn : Ω → I} {d : I → ℕ} {i : I} {n : ℕ} {C : CartanDatum I}
  {M : CanonicalMember C d → AdicComplex ℓ (repSpace out inn k d)} [IsAlgClosed k]
  (hℓ : (ℓ : k) ≠ 0)

include hℓ

/-- The complex of a member `b` of the canonical basis that is divisible by `θ_i ^ n` has its
support in the closed stratum of `n`. -/
theorem IsFrame.isZero_pullback_sinkLocus (hM : IsFrame C M) {b : CanonicalMember C d}
    (hb : theta C i ^ n ∣ b.1) {S : Scheme.{u}} {x : S ⟶ repSpace out inn k d}
    [LocallyOfFiniteType x] [QuasiCompact x]
    (hx : Disjoint (Set.range x) (sinkLocus out inn k d i n)) :
    IsZero ((AdicComplex.pullback ℓ x).obj (M b)) := by
  classical
  let κ : Fin 2 → I → ℕ := ![Pi.single i n, d - Pi.single i n]
  have h₀ : κ 0 = flagType ![(i, n)] 0 := by simp [κ, flagType]
  have h₁ : κ 0 + κ 1 = d := by
    funext j
    obtain rfl | hj := eq_or_ne j i
    · simp [κ, hM.le_of_dvd hb]
    · simp [κ, hj]
  refine hM.isZero_pullback hℓ hb h₀ h₁ fun p hp => ?_
  have : x p ∈ (sinkLocus out inn k d i n : Set _) := hp
  exact Set.disjoint_left.1 hx ⟨p, rfl⟩ this

/-- Let `b` be a member of the canonical basis that is divisible by `θ_i ^ n` and not by
`θ_i ^ (n + 1)`. The complex of `b` is stout if the members of a frame for the remaining dimension
vector are, and the members of the given frame that are divisible by `θ_i ^ (n + 1)`. -/
theorem IsFrame.isStout_of_sink_step (hM : IsFrame C M) (hi : ∀ h, out h ≠ i) {w : I → ℕ}
    {M' : CanonicalMember C w → AdicComplex ℓ (repSpace out inn k w)} (hM' : IsFrame C M')
    (hS : ∀ c, (M' c).IsStout) (hd : flagType ![(i, n)] 0 + w = d)
    (hdeep : ∀ c : CanonicalMember C d, theta C i ^ (n + 1) ∣ c.1 → (M c).IsStout)
    {b : CanonicalMember C d} (hb : theta C i ^ n ∣ b.1) (hb' : ¬ theta C i ^ (n + 1) ∣ b.1) :
    (M b).IsStout := by
  classical
  have := noetherianSpace_of_locallyOfFiniteType (repSpace out inn k d ↘ Spec (.of k))
  let ι := (vanishingIdeal (sinkLocus out inn k d i (n + 1))).subschemeι
  have hι : Set.range ι = sinkLocus out inn k d i (n + 1) := by
    rw [range_subschemeι, coe_support_vanishingIdeal]
  let U : (repSpace out inn k d).Opens := (sinkLocus out inn k d i (n + 1)).compl
  have hU : IsCompl (Set.range ι) (Set.range U.ι) := by
    rw [hι, Scheme.Opens.range_ι]
    exact isCompl_compl
  have : NoetherianSpace U := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact U.ι := quasiCompact_of_noetherianSpace_source _
  let N (c : {c : CanonicalMember C d // theta C i ^ (n + 1) ∣ c.1}) := M c
  have hN : IsSimpleMinded N :=
    ⟨fun b c => hM.isSimpleMinded.eq_zero b c, fun b c => hM.isSimpleMinded.isIso b c⟩
  have hN' (c) : IsIso ((AdicComplex.pullbackPushforwardAdjunction ℓ ι).unit.app (N c)) :=
    (isRecollement hU).isIso_unit_app
      (hM.isZero_pullback_sinkLocus hℓ c.2 (hι ▸ hU.symm.disjoint))
  have hbN (c) (m : ℤ) (hm : m ≤ 0) (f : M b ⟶ (N c)⟦m⟧) : f = 0 :=
    hM.eq_zero f (hm.lt_or_eq.imp_right fun h => ⟨h, by rintro rfl; exact hb' c.2⟩)
  have hNb (c) (m : ℤ) (hm : m ≤ 0) (f : N c ⟶ (M b)⟦m⟧) : f = 0 :=
    hM.eq_zero f (hm.lt_or_eq.imp_right fun h => ⟨h, by rintro rfl; exact hb' c.2⟩)
  obtain ⟨m, ν, r, hν, hν', ⟨e⟩⟩ := hM.exists_retract hb
  have key (F : AdicComplex ℓ (repSpace out inn k d) ⥤ AdicComplex ℓ (repSpace out inn k d))
      [F.CommShift ℤ] (hF : deepPart C i (n + 1) M (F.obj (flagComplex out inn k ℓ d ν))) :
      deepPart C i (n + 1) M (F.obj (M b)) :=
    prop_of_retract _ (e.map F) (prop_of_iso _ ((F.commShiftIso r).symm.app _) (le_shift _ r _ hF))
  have hs := key (AdicComplex.pullback ℓ ι ⋙ AdicComplex.pushforward ℓ ι)
    (hM.deepPart_pullback hℓ hi (n + 1) ι hι ν hν')
  have hs' := key (AdicComplex.upperShriek ℓ ι ⋙ AdicComplex.pushforward ℓ ι)
    (hM.deepPart_upperShriek hℓ hi n ν hν')
  refine isStout_of_retractClosure (repSpace out inn k d ↘ Spec (.of k)) hU hN
    (fun c => hdeep c c.2) hN' ?_ hs hs' hbN hNb
  refine (isStout_or_isZero_sinkLocus hℓ hM hM' hS hi hd hb hb').resolve_right fun h => ?_
  -- the complex cannot be zero outside the stratum
  have := (isRecollement hU).isIso_unit_app h
  obtain ⟨Y, hY, ⟨t⟩⟩ := prop_of_iso _
    (asIso ((AdicComplex.pullbackPushforwardAdjunction ℓ ι).unit.app (M b))).symm
    (hN.retractClosure_unit _ hN' hs hbN)
  have hY' : extensionClosure (shiftsIn N (Set.Ioi 0)) ≤
      (ObjectProperty.singleton (M b)).leftOrthogonal := by
    refine extensionClosure_le (shiftsIn_le fun c m hm Z f hZ => ?_)
    obtain ⟨⟩ := hZ
    rw [← cancel_mono ((shiftFunctorZero _ ℤ).inv.app (M b)), zero_comp]
    exact hM.isSimpleMinded.shift_eq_zero hm _
  refine hM.not_isZero b ((IsZero.iff_id_eq_zero _).2 ?_)
  exact t.retract.symm.trans ((congrArg (t.i ≫ ·) (hY' Y hY t.r ⟨⟨⟩⟩)).trans comp_zero)

/-- Let `i` be a sink. If there are frames of stout perverse sheaves for the smaller dimension
vectors, then the members of a frame that belong to `θ_i f` are stout. -/
theorem IsFrame.isStout_of_sink (hM : IsFrame C M) (hi : ∀ h, out h ≠ i)
    (h : ∀ d' < d, ∃ M' : CanonicalMember C d' → AdicComplex ℓ (repSpace out inn k d'),
      IsFrame C M' ∧ ∀ b, (M' b).IsStout) {b : CanonicalMember C d} (hb : theta C i ∣ b.1) :
    (M b).IsStout := by
  classical
  suffices key : ∀ (m n : ℕ), d i < n + m → 1 ≤ n → ∀ b : CanonicalMember C d,
      theta C i ^ n ∣ b.1 → (M b).IsStout from
    key (d i) 1 (by omega) le_rfl b (by rwa [pow_one])
  intro m
  induction m with
  | zero =>
    intro n hn _ b hb
    exact absurd (hM.le_of_dvd hb) (by omega)
  | succ m ih =>
    intro n hn hn' b hb
    by_cases hb' : theta C i ^ (n + 1) ∣ b.1
    · exact ih (n + 1) (by omega) (by omega) b hb'
    have h₀ := hM.le_of_dvd hb
    have hd : flagType ![(i, n)] 0 + (d - Pi.single i n) = d := by
      funext j
      obtain rfl | hj := eq_or_ne j i
      · simp [flagType, h₀]
      · simp [flagType, hj]
    obtain ⟨M', hM', hS⟩ := h (d - Pi.single i n) (Pi.lt_def.2
      ⟨fun j => Nat.sub_le _ _, i, by simp; omega⟩)
    exact hM.isStout_of_sink_step hℓ hi hM' hS hd
      (fun c hc => ih (n + 1) (by omega) (by omega) c hc) hb hb'

end ComparisonTheorems.GeometricCanonicalBasis
