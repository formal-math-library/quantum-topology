import Canon.Lemmas.LanglandsSpectral.HK.RelativeDet.CarriesWedge

/-!
# Passing between two stages of the relative determinant

For lattices whose agreeing pairs are those of an injective correspondence, a stage below another
has as extra quotient the agreeing pairs between them on both sides.  So a map at the larger stage
determines one at the smaller, and conversely.

## Main results

* `LanglandsSpectral.isCompatible_iff`: compatibility is carrying from each stage to those below.
* `LanglandsSpectral.existsUnique_carries_down`, `LanglandsSpectral.existsUnique_carries_up`.
* `LanglandsSpectral.Carries.of_top`: carrying composes.
-/

noncomputable section

universe u

open scoped ExteriorAlgebra
open exteriorPower LanglandsStatement LanglandsStatement.RankedDet

namespace LanglandsSpectral

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {N₀ N₁ : Type u} [AddCommGroup N₀]
  [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁] [Module A N₁] [Module R N₁]
  [IsScalarTower R A N₁] {J : Ideal A} {Γ : Submodule A (N₀ × N₁)}

/-- The maps at the stage `s` and at a smaller stage `t` correspond by wedging with agreeing pairs
of the stage `s`. -/
def Carries (s t : Stage R J Γ)
    (φ : ⋀[R]^s.1.2 (N₀ ⧸ s.1.1.map (LinearMap.fst A N₀ N₁)) →ₗ[R]
      ⋀[R]^s.1.2 (N₁ ⧸ s.1.1.map (LinearMap.snd A N₀ N₁)))
    (ψ : ⋀[R]^t.1.2 (N₀ ⧸ t.1.1.map (LinearMap.fst A N₀ N₁)) →ₗ[R]
      ⋀[R]^t.1.2 (N₁ ⧸ t.1.1.map (LinearMap.snd A N₀ N₁))) : Prop :=
  ∀ (m : ℕ), s.1.2 + m = t.1.2 → ∀ w : Fin m → N₀ × N₁, (∀ i, w i ∈ s.1.1) →
    ∀ (x : ⋀[R]^s.1.2 N₀) (y : ⋀[R]^s.1.2 N₁) (X : ⋀[R]^t.1.2 N₀) (Y : ⋀[R]^t.1.2 N₁),
      (X : ExteriorAlgebra R N₀) = wedgeRight s.1.2 (fun i => (w i).1) x →
      (Y : ExteriorAlgebra R N₁) = wedgeRight s.1.2 (fun i => (w i).2) y →
      φ (exteriorPower.map s.1.2
          ((s.1.1.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R) x) =
        exteriorPower.map s.1.2 ((s.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R) y →
      ψ (exteriorPower.map t.1.2
          ((t.1.1.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R) X) =
        exteriorPower.map t.1.2 ((t.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R) Y

/-- The product of some vectors and of others is the product of all. -/
theorem coe_ιMulti_append {M : Type u} [AddCommGroup M] [Module R M] {m m' : ℕ} (w : Fin m → M)
    (v : Fin m' → M) :
    (ιMulti R (m + m') (Fin.append w v) : ExteriorAlgebra R M) =
      (ιMulti R m w : ExteriorAlgebra R M) * (ιMulti R m' v : ExteriorAlgebra R M) :=
  (congrArg Subtype.val (wedgeRight_ιMulti w v)).symm

/-- Two surjections with one kernel have identified targets. -/
theorem exists_equiv_of_ker_eq {P Q S : Type u} [AddCommGroup P] [Module R P] [AddCommGroup Q]
    [Module R Q] [AddCommGroup S] [Module R S] (a : S →ₗ[R] P) (b : S →ₗ[R] Q)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (h : LinearMap.ker a = LinearMap.ker b) : ∃ ε : P ≃ₗ[R] Q, ∀ p, ε (a p) = b p :=
  ⟨(a.quotKerEquivOfSurjective ha).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ h ≪≫ₗ
    b.quotKerEquivOfSurjective hb, fun p => by
      rw [← a.quotKerEquivOfSurjective_apply_mk ha p]
      simp⟩

/-- Carrying along surjections, read on lifts of the vectors. -/
theorem carriesWedge_iff_lift {L₀ L₁ M₀ M₁ M₀'' M₁'' : Type u} [AddCommGroup L₀] [Module R L₀]
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁]
    [Module R M₁] [AddCommGroup M₀''] [Module R M₀''] [AddCommGroup M₁''] [Module R M₁'']
    {n m : ℕ} {π₀ : L₀ →ₗ[R] M₀} {π₁ : L₁ →ₗ[R] M₁} (hπ₀ : Function.Surjective π₀)
    (hπ₁ : Function.Surjective π₁) {q₀ : M₀ →ₗ[R] M₀''} {q₁ : M₁ →ₗ[R] M₁''}
    {p₀ : L₀ →ₗ[R] M₀''} {p₁ : L₁ →ₗ[R] M₁''} (hp₀ : p₀ = q₀ ∘ₗ π₀) (hp₁ : p₁ = q₁ ∘ₗ π₁)
    {ε : LinearMap.ker q₀ ≃ₗ[R] LinearMap.ker q₁} {W : Set (L₀ × L₁)}
    (hW : ∀ p ∈ W, ∃ a : LinearMap.ker q₀, (a : M₀) = π₀ p.1 ∧ (ε a : M₁) = π₁ p.2)
    (hW' : ∀ a : LinearMap.ker q₀, ∃ p ∈ W, (a : M₀) = π₀ p.1)
    (φ : ⋀[R]^n M₀'' →ₗ[R] ⋀[R]^n M₁'') (ψ : ⋀[R]^(n + m) M₀ →ₗ[R] ⋀[R]^(n + m) M₁) :
    (∀ w : Fin m → L₀ × L₁, (∀ i, w i ∈ W) → ∀ (x : ⋀[R]^n L₀) (y : ⋀[R]^n L₁),
      φ (exteriorPower.map n p₀ x) = exteriorPower.map n p₁ y →
      ψ (exteriorPower.map (n + m) π₀ (wedgeRight n (fun i => (w i).1) x)) =
        exteriorPower.map (n + m) π₁ (wedgeRight n (fun i => (w i).2) y)) ↔
      CarriesWedge q₀ q₁ ε φ ψ := by
  subst hp₀ hp₁
  constructor
  · intro hc x' y' a hxy
    obtain ⟨x, rfl⟩ := exteriorPower.map_surjective hπ₀ x'
    obtain ⟨y, rfl⟩ := exteriorPower.map_surjective hπ₁ y'
    choose p hp hpa using fun i => hW' (a i)
    choose a' ha hεa using fun i => hW (p i) (hp i)
    obtain rfl : a' = a := funext fun i => Subtype.ext ((ha i).trans (hpa i).symm)
    have := hc p hp x y (by rw [exteriorPower.map_comp, exteriorPower.map_comp]; exact hxy)
    rw [map_wedgeRight, map_wedgeRight] at this
    rw [funext hpa, funext hεa]
    exact this
  · intro hc w hw x y hxy
    choose a ha hεa using fun i => hW (w i) (hw i)
    rw [exteriorPower.map_comp, exteriorPower.map_comp] at hxy
    have := hc _ _ a hxy
    rw [funext ha, funext hεa] at this
    rw [map_wedgeRight, map_wedgeRight]
    exact this

variable {s t : Stage R J Γ}

/-- The pairs between two stages identify the two kernels of the maps of their quotients. -/
theorem exists_kerEquiv (hΓ₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (hΓ₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
    (hts : t.1.1 ≤ s.1.1) :
    ∃ ε : LinearMap.ker ((Submodule.factor
        (Submodule.map_mono (f := LinearMap.fst A N₀ N₁) hts)).restrictScalars R) ≃ₗ[R]
      LinearMap.ker ((Submodule.factor
        (Submodule.map_mono (f := LinearMap.snd A N₀ N₁) hts)).restrictScalars R),
      ∀ p ∈ s.1.1, ∀ a : LinearMap.ker ((Submodule.factor
        (Submodule.map_mono (f := LinearMap.fst A N₀ N₁) hts)).restrictScalars R),
        (a : N₀ ⧸ t.1.1.map (LinearMap.fst A N₀ N₁)) = Submodule.Quotient.mk p.1 →
        (ε a : N₁ ⧸ t.1.1.map (LinearMap.snd A N₀ N₁)) = Submodule.Quotient.mk p.2 := by
  let S := s.1.1.restrictScalars R
  let a₀ : S →ₗ[R] _ := LinearMap.codRestrict
    (LinearMap.ker ((Submodule.factor
      (Submodule.map_mono (f := LinearMap.fst A N₀ N₁) hts)).restrictScalars R))
    (((t.1.1.map (LinearMap.fst A N₀ N₁)).mkQ ∘ₗ LinearMap.fst A N₀ N₁).restrictScalars R ∘ₗ
      S.subtype) fun p => (Submodule.Quotient.mk_eq_zero _).2 ⟨p.1, p.2, rfl⟩
  let a₁ : S →ₗ[R] _ := LinearMap.codRestrict
    (LinearMap.ker ((Submodule.factor
      (Submodule.map_mono (f := LinearMap.snd A N₀ N₁) hts)).restrictScalars R))
    (((t.1.1.map (LinearMap.snd A N₀ N₁)).mkQ ∘ₗ LinearMap.snd A N₀ N₁).restrictScalars R ∘ₗ
      S.subtype) fun p => (Submodule.Quotient.mk_eq_zero _).2 ⟨p.1, p.2, rfl⟩
  have hs₀ : Function.Surjective a₀ := by
    rintro ⟨a, ha⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨p, hp, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 ha
    exact ⟨⟨p, hp⟩, rfl⟩
  have hs₁ : Function.Surjective a₁ := by
    rintro ⟨a, ha⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨p, hp, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 ha
    exact ⟨⟨p, hp⟩, rfl⟩
  have hker : LinearMap.ker a₀ = LinearMap.ker a₁ := by
    ext p
    simp only [LinearMap.mem_ker, Subtype.ext_iff]
    refine Iff.trans (Submodule.Quotient.mk_eq_zero _) (Iff.trans ?_
      (Submodule.Quotient.mk_eq_zero _).symm)
    constructor
    · rintro ⟨p', hp', e⟩
      exact ⟨p', hp', congrArg Prod.snd (sub_eq_zero.1 (hΓ₀ _ (sub_mem (t.2.1 hp') (s.2.1 p.2))
        (sub_eq_zero.2 e)))⟩
    · rintro ⟨p', hp', e⟩
      exact ⟨p', hp', congrArg Prod.fst (sub_eq_zero.1 (hΓ₁ _ (sub_mem (t.2.1 hp') (s.2.1 p.2))
        (sub_eq_zero.2 e)))⟩
  obtain ⟨ε, hε⟩ := exists_equiv_of_ker_eq a₀ a₁ hs₀ hs₁ hker
  refine ⟨ε, fun p hp a ha => ?_⟩
  obtain rfl : a = a₀ ⟨p, hp⟩ := Subtype.ext ha
  exact congrArg Subtype.val (hε ⟨p, hp⟩)

/-- Carrying, for a smaller stage of rank written as a sum, in terms of the quotient maps. -/
theorem carries_iff_carriesWedge {m : ℕ} {K : Submodule A (N₀ × N₁)}
    (h : IsStage R J Γ K (s.1.2 + m)) (hts : K ≤ s.1.1)
    (ε : LinearMap.ker ((Submodule.factor
        (Submodule.map_mono (f := LinearMap.fst A N₀ N₁) hts)).restrictScalars R) ≃ₗ[R]
      LinearMap.ker ((Submodule.factor
        (Submodule.map_mono (f := LinearMap.snd A N₀ N₁) hts)).restrictScalars R))
    (hε : ∀ p ∈ s.1.1, ∀ a : LinearMap.ker ((Submodule.factor
        (Submodule.map_mono (f := LinearMap.fst A N₀ N₁) hts)).restrictScalars R),
        (a : N₀ ⧸ K.map (LinearMap.fst A N₀ N₁)) = Submodule.Quotient.mk p.1 →
        (ε a : N₁ ⧸ K.map (LinearMap.snd A N₀ N₁)) = Submodule.Quotient.mk p.2)
    (φ : ⋀[R]^s.1.2 (N₀ ⧸ s.1.1.map (LinearMap.fst A N₀ N₁)) →ₗ[R]
      ⋀[R]^s.1.2 (N₁ ⧸ s.1.1.map (LinearMap.snd A N₀ N₁)))
    (ψ : ⋀[R]^(s.1.2 + m) (N₀ ⧸ K.map (LinearMap.fst A N₀ N₁)) →ₗ[R]
      ⋀[R]^(s.1.2 + m) (N₁ ⧸ K.map (LinearMap.snd A N₀ N₁))) :
    Carries s ⟨(K, s.1.2 + m), h⟩ φ ψ ↔
      CarriesWedge ((Submodule.factor
          (Submodule.map_mono (f := LinearMap.fst A N₀ N₁) hts)).restrictScalars R)
        ((Submodule.factor
          (Submodule.map_mono (f := LinearMap.snd A N₀ N₁) hts)).restrictScalars R) ε φ ψ := by
  refine Iff.trans ?_ (carriesWedge_iff_lift
    (π₀ := (K.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R)
    (π₁ := (K.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R)
    (Submodule.Quotient.mk_surjective _) (Submodule.Quotient.mk_surjective _)
    (p₀ := (s.1.1.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R)
    (p₁ := (s.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R)
    (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl) (ε := ε) (W := {p | p ∈ s.1.1})
    (fun p hp => ⟨⟨Submodule.Quotient.mk p.1, (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.mem_map_of_mem (f := LinearMap.fst A N₀ N₁) hp)⟩, rfl, hε p hp _ rfl⟩)
    (fun a => ?_) φ ψ)
  · exact ⟨fun hc w hw x y => hc m rfl w hw x y _ _ rfl rfl,
      fun hc k hk w hw x y X Y hX hY hxy => by
        obtain rfl : k = m := Nat.add_left_cancel hk
        obtain rfl := Subtype.ext hX
        obtain rfl := Subtype.ext hY
        exact hc w hw x y hxy⟩
  · obtain ⟨a, ha⟩ := a
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨p, hp, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 ha
    exact ⟨p, hp, rfl⟩

/-- The map of the quotients of two nested sublattices is surjective over the base ring. -/
theorem factor_restrictScalars_surjective {N : Type u} [AddCommGroup N] [Module A N] [Module R N]
    [IsScalarTower R A N] {T S : Submodule A N} (h : T ≤ S) :
    Function.Surjective ((Submodule.factor h).restrictScalars R) :=
  Submodule.factor_surjective h

/-- A map at a stage determines one at each smaller stage. -/
theorem existsUnique_carries_down (hΓ₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0)
    (hΓ₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0) (hts : t.1.1 ≤ s.1.1) {m : ℕ} (hm : s.1.2 + m = t.1.2)
    (φ : ⋀[R]^s.1.2 (N₀ ⧸ s.1.1.map (LinearMap.fst A N₀ N₁)) →ₗ[R]
      ⋀[R]^s.1.2 (N₁ ⧸ s.1.1.map (LinearMap.snd A N₀ N₁))) :
    ∃! ψ, Carries s t φ ψ := by
  obtain ⟨⟨K, k⟩, h⟩ := t
  obtain rfl : s.1.2 + m = k := hm
  obtain ⟨ε, hε⟩ := exists_kerEquiv hΓ₀ hΓ₁ hts
  obtain ⟨_, ⟨_, _, r₀⟩, ⟨_, _, r₁⟩, _⟩ := s.2
  obtain ⟨_, ⟨_, _, t₀⟩, ⟨_, _, t₁⟩, _⟩ := id h
  refine (existsUnique_congr fun ψ => carries_iff_carriesWedge h hts ε hε φ ψ).2 ?_
  exact existsUnique_carriesWedge_down (factor_restrictScalars_surjective _)
    (factor_restrictScalars_surjective _) ε t₀ t₁ r₀ r₁ φ

/-- A map at a stage comes from exactly one at each larger stage. -/
theorem existsUnique_carries_up (hΓ₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0)
    (hΓ₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0) (hts : t.1.1 ≤ s.1.1) {m : ℕ} (hm : s.1.2 + m = t.1.2)
    (ψ : ⋀[R]^t.1.2 (N₀ ⧸ t.1.1.map (LinearMap.fst A N₀ N₁)) →ₗ[R]
      ⋀[R]^t.1.2 (N₁ ⧸ t.1.1.map (LinearMap.snd A N₀ N₁))) :
    ∃! φ, Carries s t φ ψ := by
  obtain ⟨⟨K, k⟩, h⟩ := t
  obtain rfl : s.1.2 + m = k := hm
  obtain ⟨ε, hε⟩ := exists_kerEquiv hΓ₀ hΓ₁ hts
  obtain ⟨_, ⟨_, _, r₀⟩, ⟨_, _, r₁⟩, _⟩ := s.2
  obtain ⟨_, ⟨_, _, t₀⟩, ⟨_, _, t₁⟩, _⟩ := id h
  refine (existsUnique_congr fun φ => carries_iff_carriesWedge h hts ε hε φ ψ).2 ?_
  exact existsUnique_carriesWedge_up (factor_restrictScalars_surjective _)
    (factor_restrictScalars_surjective _) ε t₀ t₁ r₀ r₁ ψ

/-- A larger stage has at most the rank of a smaller one, over a nonzero ring. -/
theorem exists_rank_add [Nontrivial R] (hts : t.1.1 ≤ s.1.1) : ∃ m, s.1.2 + m = t.1.2 := by
  obtain ⟨_, ⟨_, _, r₀⟩, _, _⟩ := s.2
  obtain ⟨_, ⟨_, _, t₀⟩, _, _⟩ := t.2
  let q := (Submodule.factor
    (Submodule.map_mono (f := LinearMap.fst A N₀ N₁) hts)).restrictScalars R
  have hq : Function.Surjective q := factor_restrictScalars_surjective _
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property q LinearMap.id hq
  let r := (LinearMap.id - σ ∘ₗ q).codRestrict (LinearMap.ker q) fun x => by
    simp [show ∀ y, q (σ y) = y from LinearMap.congr_fun hσ]
  have hr : ∀ y : LinearMap.ker q, r y = y := fun y => Subtype.ext (by
    simp [r, LinearMap.mem_ker.1 y.2])
  have : Module.Finite R (LinearMap.ker q) := Module.Finite.of_surjective r fun y => ⟨y, hr y⟩
  have : Module.Projective R (LinearMap.ker q) :=
    Module.Projective.of_split (LinearMap.ker q).subtype r (LinearMap.ext hr)
  obtain ⟨e, -⟩ := (LinearMap.exact_subtype_ker_map q).splitSurjectiveEquiv
    Subtype.val_injective ⟨σ, hσ⟩
  obtain ⟨P⟩ : Nonempty (PrimeSpectrum R) := inferInstance
  refine ⟨Module.rankAtStalk (R := R) (LinearMap.ker q) P, ?_⟩
  have h := congrFun (Module.rankAtStalk_eq_of_equiv e) P
  rw [Module.rankAtStalk_prod, Pi.add_apply, t₀, r₀] at h
  omega

/-- Wedging with pairs of a stage, read below it, only sees the image at that stage. -/
theorem map_mul_eq_of_map_eq {N : Type u} [AddCommGroup N] [Module A N] [Module R N]
    [IsScalarTower R A N] {T S : Submodule A N} (h : T ≤ S) {n m : ℕ}
    [Module.Finite R (N ⧸ T)] [Module.Projective R (N ⧸ T)] [Module.Finite R (N ⧸ S)]
    [Module.Projective R (N ⧸ S)] (hT : ∀ p, Module.rankAtStalk (R := R) (N ⧸ T) p = n + m)
    (hS : ∀ p, Module.rankAtStalk (R := R) (N ⧸ S) p = n) {x x' : ⋀[R]^n N}
    (hx : exteriorPower.map n (S.mkQ.restrictScalars R) x =
      exteriorPower.map n (S.mkQ.restrictScalars R) x') {w : Fin m → N} (hw : ∀ i, w i ∈ S) :
    exteriorPower.map (n + m) (T.mkQ.restrictScalars R) (wedgeRight n w x) =
      exteriorPower.map (n + m) (T.mkQ.restrictScalars R) (wedgeRight n w x') := by
  rw [map_wedgeRight, map_wedgeRight]
  refine wedgeRight_eq_of_map_eq (q := (Submodule.factor h).restrictScalars R)
    (factor_restrictScalars_surjective h) hT hS ?_
    fun i => (Submodule.Quotient.mk_eq_zero _).2 (hw i)
  rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, ← LinearMap.comp_apply,
    ← exteriorPower.map_comp]
  exact hx

/-- Wedging with pairs of a stage is, below it, a linear map of the exterior powers of the
quotients. -/
theorem exists_wedgeMap {N : Type u} [AddCommGroup N] [Module A N] [Module R N]
    [IsScalarTower R A N] {T S : Submodule A N} (h : T ≤ S) {n m : ℕ}
    [Module.Finite R (N ⧸ T)] [Module.Projective R (N ⧸ T)] [Module.Finite R (N ⧸ S)]
    [Module.Projective R (N ⧸ S)] (hT : ∀ p, Module.rankAtStalk (R := R) (N ⧸ T) p = n + m)
    (hS : ∀ p, Module.rankAtStalk (R := R) (N ⧸ S) p = n) {w : Fin m → N} (hw : ∀ i, w i ∈ S) :
    ∃ L : ⋀[R]^n (N ⧸ S) →ₗ[R] ⋀[R]^(n + m) (N ⧸ T), ∀ x,
      L (exteriorPower.map n (S.mkQ.restrictScalars R) x) =
        exteriorPower.map (n + m) (T.mkQ.restrictScalars R) (wedgeRight n w x) := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (S.mkQ.restrictScalars R) LinearMap.id
    (Submodule.Quotient.mk_surjective S)
  refine ⟨exteriorPower.map (n + m) (T.mkQ.restrictScalars R) ∘ₗ wedgeRight n w ∘ₗ
    exteriorPower.map n σ, fun x => map_mul_eq_of_map_eq h hT hS ?_ hw⟩
  rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, hσ, exteriorPower.map_id,
    LinearMap.id_apply]

/-- Wedging twice is wedging with all the vectors. -/
theorem coe_wedgeRight_wedgeRight {M : Type u} [AddCommGroup M] [Module R M] {n m m' : ℕ}
    (w : Fin m → M) (v : Fin m' → M) (u : Fin (m + m') → M) (hu : u = Fin.append w v)
    (x : ⋀[R]^n M) :
    (wedgeRight (n + m) v (wedgeRight n w x) : ExteriorAlgebra R M) =
      (wedgeRight n u x : ExteriorAlgebra R M) := by
  subst hu
  exact (mul_assoc _ _ _).trans (congrArg _ (coe_ιMulti_append w v).symm)

set_option maxHeartbeats 400000 in -- dependent quotient types of three nested stages
/-- **Carrying composes**: if the top stage carries to both lower ones, so does the middle to the
lowest. -/
theorem Carries.of_top {u : Stage R J Γ} (hts : t.1.1 ≤ s.1.1) (hut : u.1.1 ≤ t.1.1) {m : ℕ}
    (hm : s.1.2 + m = t.1.2) {φ ψ χ} (hst : Carries s t φ ψ) (hsu : Carries s u φ χ) :
    Carries t u ψ χ := by
  obtain ⟨⟨K, k⟩, h⟩ := t
  obtain rfl : s.1.2 + m = k := hm
  intro m' hm' v hv Z Z' X Y hX hY hZ
  obtain ⟨⟨K', k'⟩, h'⟩ := u
  obtain rfl : s.1.2 + m + m' = k' := hm'
  obtain rfl := Subtype.ext hX
  obtain rfl := Subtype.ext hY
  obtain ⟨-, ⟨_, _, t₀⟩, ⟨_, _, t₁⟩, -⟩ := id h
  obtain ⟨-, ⟨_, _, u₀⟩, ⟨_, _, u₁⟩, -⟩ := id h'
  obtain ⟨-, ⟨_, _, r₀⟩, ⟨_, _, r₁⟩, -⟩ := s.2
  obtain ⟨L₀, hL₀⟩ := exists_wedgeMap (R := R)
    (Submodule.map_mono (f := LinearMap.fst A N₀ N₁) hut) u₀ t₀ (w := fun i => (v i).1)
    fun i => Submodule.mem_map_of_mem (f := LinearMap.fst A N₀ N₁) (hv i)
  obtain ⟨L₁, hL₁⟩ := exists_wedgeMap (R := R)
    (Submodule.map_mono (f := LinearMap.snd A N₀ N₁) hut) u₁ t₁ (w := fun i => (v i).2)
    fun i => Submodule.mem_map_of_mem (f := LinearMap.snd A N₀ N₁) (hv i)
  suffices hL : χ ∘ₗ L₀ = L₁ ∘ₗ ψ by
    have := LinearMap.congr_fun hL (exteriorPower.map _
      ((K.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R) Z)
    exact (congrArg χ (hL₀ Z)).symm.trans (this.trans ((congrArg L₁ hZ).trans (hL₁ Z')))
  refine LinearMap.ext_on (span_wedgeRight (factor_restrictScalars_surjective
    (Submodule.map_mono (f := LinearMap.fst A N₀ N₁) hts)) t₀ r₀) ?_
  rintro _ ⟨⟨x', a⟩, rfl⟩
  obtain ⟨x, rfl⟩ := exteriorPower.map_surjective
    (f := (K.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R)
    (Submodule.Quotient.mk_surjective _) x'
  have hp : ∀ i, ∃ p ∈ s.1.1, Submodule.Quotient.mk p.1 =
      (a i : N₀ ⧸ K.map (LinearMap.fst A N₀ N₁)) := fun i => by
    obtain ⟨b, hb⟩ := a i
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    obtain ⟨p, hp, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 hb
    exact ⟨p, hp, rfl⟩
  choose w hw hwa using hp
  obtain ⟨y, hy⟩ := exteriorPower.map_surjective
    (f := (s.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R)
    (Submodule.Quotient.mk_surjective _) (φ (exteriorPower.map s.1.2
      ((s.1.1.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R) x))
  have hv' : ∀ i, Fin.append w v i ∈ s.1.1 :=
    Fin.addCases (fun i => by simpa using hw i) fun i => by simpa using hts (hv i)
  have e₁ := hst m rfl w hw x y _ _ rfl rfl hy.symm
  have e₂ := hsu (m + m') (add_assoc _ _ _).symm (Fin.append w v) hv' x y
    (wedgeRight _ (fun i => (v i).1) (wedgeRight _ (fun i => (w i).1) x))
    (wedgeRight _ (fun i => (v i).2) (wedgeRight _ (fun i => (w i).2) y))
    (coe_wedgeRight_wedgeRight _ _ _ (funext fun i => Fin.addCases (by simp) (by simp) i) x)
    (coe_wedgeRight_wedgeRight _ _ _ (funext fun i => Fin.addCases (by simp) (by simp) i) y)
    hy.symm
  have e : wedgeRight s.1.2 (fun i => (a i : N₀ ⧸ K.map (LinearMap.fst A N₀ N₁)))
      (exteriorPower.map _ ((K.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R) x) =
        exteriorPower.map _ ((K.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R)
          (wedgeRight s.1.2 (fun i => (w i).1) x) := by
    rw [map_wedgeRight]
    exact congrArg (fun f => wedgeRight s.1.2 f _) (funext fun i => (hwa i).symm)
  exact (congrArg (fun z => χ (L₀ z)) e).trans ((congrArg χ (hL₀ _)).trans
    (e₂.trans ((hL₁ _).symm.trans (congrArg L₁ ((congrArg ψ e).trans e₁).symm))))

/-- Compatibility is carrying from each stage to those below it. -/
theorem isCompatible_iff {ω : Family R J Γ} :
    IsCompatible ω ↔ ∀ s t : Stage R J Γ, t.1.1 ≤ s.1.1 → Carries s t (ω s) (ω t) := by
  refine ⟨fun hω s t hts m hm w hw x y X Y hX hY hxy => ?_, fun hω s m K' h hK w hw x => ?_⟩
  · obtain ⟨⟨K, k⟩, h⟩ := t
    obtain rfl : s.1.2 + m = k := hm
    obtain rfl := Subtype.ext hX
    obtain rfl := Subtype.ext hY
    obtain ⟨y', hy, hy'⟩ := hω s m K h hts w hw x
    obtain ⟨-, -, ⟨_, _, r₁⟩, -⟩ := s.2
    obtain ⟨-, -, ⟨_, _, t₁⟩, -⟩ := id h
    exact hy'.trans (map_mul_eq_of_map_eq (Submodule.map_mono hts) t₁ r₁ (hy.symm.trans hxy)
      fun i => Submodule.mem_map_of_mem (f := LinearMap.snd A N₀ N₁) (hw i))
  · obtain ⟨y, hy⟩ := exteriorPower.map_surjective
      (f := (s.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R)
      (Submodule.Quotient.mk_surjective _) (ω s (exteriorPower.map s.1.2
      ((s.1.1.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R) x))
    exact ⟨y, hy.symm, hω s ⟨(K', s.1.2 + m), h⟩ hK m rfl w hw x y _ _ rfl rfl hy.symm⟩

end LanglandsSpectral
