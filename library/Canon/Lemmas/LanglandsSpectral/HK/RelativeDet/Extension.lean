import Canon.Lemmas.LanglandsSpectral.HK.RelativeDet.Line

/-!
# Recognising extensions of relative determinants to larger discs

Lattices on a larger disc restrict surjectively to those on a smaller one, and the pairs that
restrict into the agreeing ones agree.  An element there extends one on the smaller disc as soon as
it does so at arbitrarily small pairs of stages.

## Main results

* `LanglandsSpectral.isExtensionOf_of_small_stages`.
-/

noncomputable section

universe u

open scoped ExteriorAlgebra
open exteriorPower LanglandsStatement LanglandsStatement.RankedDet

namespace LanglandsSpectral

variable {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  {N₀ N₁ P₀ P₁ : Type u} [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
  [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] [AddCommGroup P₀]
  [Module B P₀] [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁] [Module B P₁] [Module R P₁]
  [IsScalarTower R B P₁] {J : Ideal A} {Γ : Submodule A (N₀ × N₁)} {JB : Ideal B}
  {ΓB : Submodule B (P₀ × P₁)} {π₀ : P₀ →ₗ[R] N₀} {π₁ : P₁ →ₗ[R] N₁}

/-- The family `ω` at the stage `t` extends `ω'` at the stage `s` of the smaller disc. -/
def ExtendsAt (π₀ : P₀ →ₗ[R] N₀) (π₁ : P₁ →ₗ[R] N₁) (ω : Family R JB ΓB) (ω' : Family R J Γ)
    (s : Stage R J Γ) (t : Stage R JB ΓB) : Prop :=
  ∀ m, s.1.2 + m = t.1.2 →
    ∀ w : Fin m → P₀ × P₁, (∀ i, w i ∈ ΓB ∧ (π₀ (w i).1, π₁ (w i).2) ∈ s.1.1) →
      ∀ x y (X : ⋀[R]^t.1.2 P₀) (Y : ⋀[R]^t.1.2 P₁),
        (X : ExteriorAlgebra R P₀) = wedgeRight s.1.2 (fun i => (w i).1) x →
        (Y : ExteriorAlgebra R P₁) = wedgeRight s.1.2 (fun i => (w i).2) y →
        Relates ω' s (exteriorPower.map _ π₀ x) (exteriorPower.map _ π₁ y) → Relates ω t X Y

/-- Two products wedged with the same vectors have images with the same wedge, read in any
equal degree. -/
theorem wedgeRight_map_eq_of_coe {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (f : M →ₗ[R] N) {n e k : ℕ} (hk : n + e = k) (b : Fin e → M) (Z W : ⋀[R]^n M)
    (U V : ⋀[R]^k M) (hU : (U : ExteriorAlgebra R M) = wedgeRight n b Z)
    (hV : (V : ExteriorAlgebra R M) = wedgeRight n b W)
    (h : exteriorPower.map k f U = exteriorPower.map k f V) :
    wedgeRight n (fun i => f (b i)) (exteriorPower.map n f Z) =
      wedgeRight n (fun i => f (b i)) (exteriorPower.map n f W) := by
  subst hk
  obtain rfl := Subtype.ext hU
  obtain rfl := Subtype.ext hV
  rwa [map_wedgeRight, map_wedgeRight] at h

/-- Mapping twice is mapping along the composite. -/
theorem map_map_apply {L M N : Type u} [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : L →ₗ[R] M) (g : M →ₗ[R] N) {k : ℕ} (x : ⋀[R]^k L) :
    exteriorPower.map k g (exteriorPower.map k f x) = exteriorPower.map k (g ∘ₗ f) x := by
  rw [exteriorPower.map_comp]; rfl

/-- A surjection of lattices descends to quotients whose submodules it respects. -/
theorem exists_quotientMap {M N : Type u} [AddCommGroup M] [Module B M] [Module R M]
    [IsScalarTower R B M] [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
    {π : M →ₗ[R] N} (hπ : Function.Surjective π) (T : Submodule B M) (S : Submodule A N)
    [Module.Projective R (M ⧸ T)] (h : ∀ u ∈ T, π u ∈ S) :
    ∃ q : (M ⧸ T) →ₗ[R] N ⧸ S, Function.Surjective q ∧
      ∀ u, q (Submodule.Quotient.mk u) = Submodule.Quotient.mk (π u) := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (T.mkQ.restrictScalars R) LinearMap.id
    (Submodule.Quotient.mk_surjective T)
  have hq : ∀ u, (S.mkQ.restrictScalars R ∘ₗ π ∘ₗ σ) (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (π u) := fun u => by
    refine (Submodule.Quotient.eq S).2 ?_
    change π (σ _) - π u ∈ S
    rw [← map_sub]
    exact h _ ((Submodule.Quotient.eq T).1 (LinearMap.congr_fun hσ (Submodule.Quotient.mk u)))
  refine ⟨_, fun v => ?_, hq⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨u, rfl⟩ := hπ z
  exact ⟨_, hq u⟩

/-- Source and target of a surjection of finite projective modules of constant rank have ranks
differing by a natural number. -/
theorem exists_rank_add_of_surjective [Nontrivial R] {M M'' : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup M''] [Module R M''] [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R M''] [Module.Projective R M''] {q : M →ₗ[R] M''} (hq : Function.Surjective q)
    {k n : ℕ} (hM : ∀ p, Module.rankAtStalk (R := R) M p = k)
    (hM'' : ∀ p, Module.rankAtStalk (R := R) M'' p = n) : ∃ m, n + m = k := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property q LinearMap.id hq
  obtain ⟨e, -⟩ := (LinearMap.exact_subtype_ker_map q).splitSurjectiveEquiv
    Subtype.val_injective ⟨σ, hσ⟩
  let r := (LinearMap.id - σ ∘ₗ q).codRestrict (LinearMap.ker q) fun x => by
    simp [show ∀ y, q (σ y) = y from LinearMap.congr_fun hσ]
  have hr : ∀ y : LinearMap.ker q, r y = y := fun y => Subtype.ext (by
    simp [r, LinearMap.mem_ker.1 y.2])
  have : Module.Finite R (LinearMap.ker q) := Module.Finite.of_surjective r fun y => ⟨y, hr y⟩
  have : Module.Projective R (LinearMap.ker q) :=
    Module.Projective.of_split (LinearMap.ker q).subtype r (LinearMap.ext hr)
  obtain ⟨P⟩ : Nonempty (PrimeSpectrum R) := inferInstance
  refine ⟨Module.rankAtStalk (R := R) (LinearMap.ker q) P, ?_⟩
  have h := congrFun (Module.rankAtStalk_eq_of_equiv e) P
  rw [Module.rankAtStalk_prod, Pi.add_apply, hM, hM''] at h
  omega

variable (hπ₀ : Function.Surjective π₀) (hπ₁ : Function.Surjective π₁)
  (hres : ∀ p ∈ ΓB, (π₀ p.1, π₁ p.2) ∈ Γ)
  (hfull₀ : ∀ u, (∃ q ∈ Γ, q.1 = π₀ u) → ∃ p ∈ ΓB, p.1 = u)
  (hfull₁ : ∀ u, (∃ q ∈ Γ, q.2 = π₁ u) → ∃ p ∈ ΓB, p.2 = u)
  (hΓ₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (hΓ₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
  (hΓB₀ : ∀ p ∈ ΓB, p.1 = 0 → p = 0) (hΓB₁ : ∀ p ∈ ΓB, p.2 = 0 → p = 0)

include hres hfull₀ hfull₁ hΓ₀ hΓ₁ hΓB₀ hΓB₁ in
/-- The pairs restricting into a stage identify the kernels of the maps to its quotients. -/
theorem exists_extensionKerEquiv {s : Stage R J Γ} {t : Stage R JB ΓB}
    {q₀ : (P₀ ⧸ t.1.1.map (LinearMap.fst B P₀ P₁)) →ₗ[R] N₀ ⧸ s.1.1.map (LinearMap.fst A N₀ N₁)}
    {q₁ : (P₁ ⧸ t.1.1.map (LinearMap.snd B P₀ P₁)) →ₗ[R] N₁ ⧸ s.1.1.map (LinearMap.snd A N₀ N₁)}
    (hq₀ : ∀ u, q₀ (Submodule.Quotient.mk u) = Submodule.Quotient.mk (π₀ u))
    (hq₁ : ∀ u, q₁ (Submodule.Quotient.mk u) = Submodule.Quotient.mk (π₁ u)) :
    (∀ a : LinearMap.ker q₀, ∃ p, (p ∈ ΓB ∧ (π₀ p.1, π₁ p.2) ∈ s.1.1) ∧
      (a : P₀ ⧸ t.1.1.map (LinearMap.fst B P₀ P₁)) = Submodule.Quotient.mk p.1) ∧
    (∀ a : LinearMap.ker q₁, ∃ p, (p ∈ ΓB ∧ (π₀ p.1, π₁ p.2) ∈ s.1.1) ∧
      (a : P₁ ⧸ t.1.1.map (LinearMap.snd B P₀ P₁)) = Submodule.Quotient.mk p.2) ∧
    ∃ ε : LinearMap.ker q₀ ≃ₗ[R] LinearMap.ker q₁,
      ∀ p, p ∈ ΓB ∧ (π₀ p.1, π₁ p.2) ∈ s.1.1 → ∃ a : LinearMap.ker q₀,
        (a : P₀ ⧸ t.1.1.map (LinearMap.fst B P₀ P₁)) = Submodule.Quotient.mk p.1 ∧
          (ε a : P₁ ⧸ t.1.1.map (LinearMap.snd B P₀ P₁)) = Submodule.Quotient.mk p.2 := by
  let W : Submodule R (P₀ × P₁) :=
    ΓB.restrictScalars R ⊓ (s.1.1.restrictScalars R).comap (π₀.prodMap π₁)
  let a₀ : W →ₗ[R] LinearMap.ker q₀ := LinearMap.codRestrict (LinearMap.ker q₀)
    (((t.1.1.map (LinearMap.fst B P₀ P₁)).mkQ ∘ₗ LinearMap.fst B P₀ P₁).restrictScalars R ∘ₗ
      W.subtype) fun p => (hq₀ _).trans ((Submodule.Quotient.mk_eq_zero _).2 ⟨_, p.2.2, rfl⟩)
  let a₁ : W →ₗ[R] LinearMap.ker q₁ := LinearMap.codRestrict (LinearMap.ker q₁)
    (((t.1.1.map (LinearMap.snd B P₀ P₁)).mkQ ∘ₗ LinearMap.snd B P₀ P₁).restrictScalars R ∘ₗ
      W.subtype) fun p => (hq₁ _).trans ((Submodule.Quotient.mk_eq_zero _).2 ⟨_, p.2.2, rfl⟩)
  have hs₀ : Function.Surjective a₀ := by
    rintro ⟨a, ha⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨z, hz, hzu⟩ := (Submodule.Quotient.mk_eq_zero _).1 ((hq₀ u).symm.trans ha)
    obtain ⟨p, hp, rfl⟩ := hfull₀ u ⟨z, s.2.1 hz, hzu⟩
    refine ⟨⟨p, hp, ?_⟩, rfl⟩
    have : z = (π₀ p.1, π₁ p.2) := sub_eq_zero.1
      (hΓ₀ _ (sub_mem (s.2.1 hz) (hres p hp)) (sub_eq_zero.2 hzu))
    exact (show (π₀ p.1, π₁ p.2) ∈ s.1.1 from this ▸ hz)
  have hs₁ : Function.Surjective a₁ := by
    rintro ⟨a, ha⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨z, hz, hzu⟩ := (Submodule.Quotient.mk_eq_zero _).1 ((hq₁ u).symm.trans ha)
    obtain ⟨p, hp, rfl⟩ := hfull₁ u ⟨z, s.2.1 hz, hzu⟩
    refine ⟨⟨p, hp, ?_⟩, rfl⟩
    have : z = (π₀ p.1, π₁ p.2) := sub_eq_zero.1
      (hΓ₁ _ (sub_mem (s.2.1 hz) (hres p hp)) (sub_eq_zero.2 hzu))
    exact (show (π₀ p.1, π₁ p.2) ∈ s.1.1 from this ▸ hz)
  have hker : LinearMap.ker a₀ = LinearMap.ker a₁ := by
    ext p
    simp only [LinearMap.mem_ker, Subtype.ext_iff]
    refine Iff.trans (Submodule.Quotient.mk_eq_zero _) (Iff.trans ?_
      (Submodule.Quotient.mk_eq_zero _).symm)
    constructor
    · rintro ⟨p', hp', e⟩
      exact ⟨p', hp', congrArg Prod.snd (sub_eq_zero.1 (hΓB₀ _ (sub_mem (t.2.1 hp') p.2.1)
        (sub_eq_zero.2 e)))⟩
    · rintro ⟨p', hp', e⟩
      exact ⟨p', hp', congrArg Prod.fst (sub_eq_zero.1 (hΓB₁ _ (sub_mem (t.2.1 hp') p.2.1)
        (sub_eq_zero.2 e)))⟩
  obtain ⟨ε, hε⟩ := exists_equiv_of_ker_eq a₀ a₁ hs₀ hs₁ hker
  exact ⟨fun a => (hs₀ a).elim fun p hp => ⟨p, p.2, (congrArg Subtype.val hp).symm⟩,
    fun a => (hs₁ a).elim fun p hp => ⟨p, p.2, (congrArg Subtype.val hp).symm⟩,
    ε, fun p hp => ⟨a₀ ⟨p, hp⟩, rfl, congrArg Subtype.val (hε ⟨p, hp⟩)⟩⟩

set_option maxHeartbeats 400000 in -- dependent quotient types of two discs
include hπ₀ hπ₁ hres hfull₀ hfull₁ hΓ₀ hΓ₁ hΓB₀ hΓB₁ in
/-- Extending at a stage of the smaller disc gives extending at each larger one. -/
theorem ExtendsAt.of_le [Nontrivial R] {ω : Family R JB ΓB} {ω' : Family R J Γ}
    (hω' : IsCompatible ω') {s s' : Stage R J Γ} {t : Stage R JB ΓB} (hle : s'.1.1 ≤ s.1.1)
    (ht : ∀ p ∈ t.1.1, (π₀ p.1, π₁ p.2) ∈ s'.1.1) (h : ExtendsAt π₀ π₁ ω ω' s' t) :
    ExtendsAt π₀ π₁ ω ω' s t := by
  intro m hm w hw x y X Y hX hY hxy
  obtain ⟨⟨T, k⟩, hT⟩ := t
  obtain rfl : s.1.2 + m = k := hm
  obtain rfl := Subtype.ext hX
  obtain rfl := Subtype.ext hY
  obtain ⟨l, hl⟩ := exists_rank_add hle
  obtain ⟨⟨K', k'⟩, hK'⟩ := s'
  obtain rfl : s.1.2 + l = k' := hl
  obtain ⟨-, ⟨_, _, r₀⟩, ⟨_, _, r₁⟩, -⟩ := s.2
  obtain ⟨-, ⟨_, _, a₀⟩, ⟨_, _, a₁⟩, -⟩ := id hK'
  obtain ⟨-, ⟨_, _, t₀⟩, ⟨_, _, t₁⟩, -⟩ := id hT
  obtain ⟨q₀, hq₀s, hq₀⟩ := exists_quotientMap hπ₀ (T.map (LinearMap.fst B P₀ P₁))
    (s.1.1.map (LinearMap.fst A N₀ N₁)) fun u ⟨p, hp, e⟩ => ⟨_, hle (ht p hp), congrArg π₀ e⟩
  obtain ⟨q₁, hq₁s, hq₁⟩ := exists_quotientMap hπ₁ (T.map (LinearMap.snd B P₀ P₁))
    (s.1.1.map (LinearMap.snd A N₀ N₁)) fun u ⟨p, hp, e⟩ => ⟨_, hle (ht p hp), congrArg π₁ e⟩
  obtain ⟨Q₁, hQ₁s, hQ₁⟩ := exists_quotientMap hπ₁ (T.map (LinearMap.snd B P₀ P₁))
    (K'.map (LinearMap.snd A N₀ N₁)) fun u ⟨p, hp, e⟩ => ⟨_, ht p hp, congrArg π₁ e⟩
  obtain ⟨Q₀, -, hQ₀⟩ := exists_quotientMap hπ₀ (T.map (LinearMap.fst B P₀ P₁))
    (K'.map (LinearMap.fst A N₀ N₁)) fun u ⟨p, hp, e⟩ => ⟨_, ht p hp, congrArg π₀ e⟩
  obtain ⟨hlift₀, -, ε, hε⟩ := exists_extensionKerEquiv hres hfull₀ hfull₁ hΓ₀ hΓ₁ hΓB₀ hΓB₁
    (t := ⟨(T, s.1.2 + m), hT⟩) hq₀ hq₁
  obtain ⟨φ, hφ, -⟩ := existsUnique_carriesWedge_up hq₀s hq₁s ε t₀ t₁ r₀ r₁
    (ω ⟨(T, s.1.2 + m), hT⟩)
  have key := (carriesWedge_iff_lift (Submodule.Quotient.mk_surjective _)
    (Submodule.Quotient.mk_surjective _)
    (π₀ := (T.map (LinearMap.fst B P₀ P₁)).mkQ.restrictScalars R)
    (π₁ := (T.map (LinearMap.snd B P₀ P₁)).mkQ.restrictScalars R)
    (p₀ := (s.1.1.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R ∘ₗ π₀)
    (p₁ := (s.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R ∘ₗ π₁)
    (LinearMap.ext fun u => (hq₀ u).symm) (LinearMap.ext fun u => (hq₁ u).symm) hε hlift₀ φ _).2 hφ
  suffices hφω : φ = ω' s by
    refine key w hw x y ?_
    rw [hφω, exteriorPower.map_comp, exteriorPower.map_comp]
    exact hxy
  refine (existsUnique_carries_up hΓ₀ hΓ₁ hle (t := ⟨(K', s.1.2 + l), hK'⟩) rfl
    (ω' ⟨(K', s.1.2 + l), hK'⟩)).unique ?_ (isCompatible_iff.1 hω' s _ hle)
  intro l' hl' v hv x' y' X' Y' hX' hY' hxy'
  obtain rfl : l' = l := Nat.add_left_cancel hl'
  obtain rfl := Subtype.ext hX'
  obtain rfl := Subtype.ext hY'
  obtain ⟨e, he⟩ := exists_rank_add_of_surjective hQ₁s t₁ a₁
  obtain ⟨x, rfl⟩ := exteriorPower.map_surjective hπ₀ x'
  obtain ⟨y, rfl⟩ := exteriorPower.map_surjective hπ₁ y'
  have hvl : ∀ i, ∃ p ∈ ΓB, (π₀ p.1, π₁ p.2) = v i := fun i => by
    obtain ⟨u, hu⟩ := hπ₀ (v i).1
    obtain ⟨p, hp, rfl⟩ := hfull₀ u ⟨v i, s.2.1 (hv i), hu.symm⟩
    exact ⟨p, hp, sub_eq_zero.1
      (hΓ₀ _ (sub_mem (hres p hp) (s.2.1 (hv i))) (sub_eq_zero.2 hu))⟩
  choose vl hvlΓ hvl using hvl
  obtain ⟨Z, hZ⟩ := exteriorPower.map_surjective
    (f := (K'.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R ∘ₗ π₁)
    ((Submodule.Quotient.mk_surjective _).comp hπ₁)
    (ω' ⟨(K', s.1.2 + l'), hK'⟩ (exteriorPower.map (s.1.2 + l')
      ((K'.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R ∘ₗ π₀)
      (wedgeRight s.1.2 (fun i => (vl i).1) x)))
  have hX'' : exteriorPower.map (s.1.2 + l') π₀ (wedgeRight s.1.2 (fun i => (vl i).1) x) =
      wedgeRight s.1.2 (fun i => (v i).1) (exteriorPower.map _ π₀ x) := by
    rw [map_wedgeRight]
    exact congrArg (fun f => wedgeRight s.1.2 f _) (funext fun i => congrArg Prod.fst (hvl i))
  have hY'' : exteriorPower.map (s.1.2 + l') π₁ (wedgeRight s.1.2 (fun i => (vl i).2) y) =
      wedgeRight s.1.2 (fun i => (v i).2) (exteriorPower.map _ π₁ y) := by
    rw [map_wedgeRight]
    exact congrArg (fun f => wedgeRight s.1.2 f _) (funext fun i => congrArg Prod.snd (hvl i))
  have hrelZ : Relates ω' ⟨(K', s.1.2 + l'), hK'⟩
      (exteriorPower.map _ π₀ (wedgeRight s.1.2 (fun i => (vl i).1) x))
      (exteriorPower.map _ π₁ Z) := by
    exact (congrArg (ω' _) (map_map_apply _ _ _)).trans (hZ.symm.trans (map_map_apply _ _ _).symm)
  rw [← hX'', ← hY'']
  refine hrelZ.trans (sub_eq_zero.1 ?_)
  rw [← map_sub, ← map_sub, map_map_apply,
    show (K'.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R ∘ₗ π₁ =
      Q₁ ∘ₗ (T.map (LinearMap.snd B P₀ P₁)).mkQ.restrictScalars R from
        LinearMap.ext fun u => (hQ₁ u).symm,
    ← map_map_apply]
  obtain ⟨-, hlift₁, -⟩ := exists_extensionKerEquiv hres hfull₀ hfull₁ hΓ₀ hΓ₁ hΓB₀ hΓB₁
    (s := ⟨(K', s.1.2 + l'), hK'⟩) (t := ⟨(T, s.1.2 + m), hT⟩) hQ₀ hQ₁
  obtain rfl : m = l' + e := Nat.add_left_cancel (he.symm.trans (add_assoc _ _ _))
  refine map_eq_zero_of_wedgeRight_eq_zero hQ₁s (fun p => (t₁ p).trans he.symm) a₁
    (Submodule.span_univ (R := R)) fun a _ => ?_
  choose b hb hab using fun i => hlift₁ (a i)
  have hv₁ : ∀ i, Fin.append vl b i ∈ ΓB ∧
      (π₀ (Fin.append vl b i).1, π₁ (Fin.append vl b i).2) ∈ s.1.1 :=
    Fin.addCases (fun i => by simpa [hvl i] using And.intro (hvlΓ i) (hv i))
      fun i => by simpa using And.intro (hb i).1 (hle (hb i).2)
  have e₁ := key (Fin.append vl b) hv₁ x y (by
    rw [exteriorPower.map_comp, exteriorPower.map_comp]
    exact hxy')
  let Y₂ : ⋀[R]^(s.1.2 + (l' + e)) P₁ :=
    ⟨(wedgeRight _ (fun i => (b i).2) Z : ExteriorAlgebra R P₁),
      add_assoc s.1.2 l' e ▸ (wedgeRight (s.1.2 + l') (fun i => (b i).2) Z).2⟩
  have e₂ := h e (add_assoc _ _ _) b hb (wedgeRight s.1.2 (fun i => (vl i).1) x) Z
    (wedgeRight s.1.2 (fun i => (Fin.append vl b i).1) x) Y₂
    (coe_wedgeRight_wedgeRight _ _ _ (funext fun i => Fin.addCases (by simp) (by simp) i) x).symm
    rfl hrelZ
  rw [map_sub, map_sub, sub_eq_zero, funext hab]

  exact wedgeRight_map_eq_of_coe _ (add_assoc _ _ _) (fun i => (b i).2) Z
    (wedgeRight s.1.2 (fun i => (vl i).2) y) Y₂
    (wedgeRight s.1.2 (fun i => (Fin.append vl b i).2) y) rfl
    (coe_wedgeRight_wedgeRight _ _ _ (funext fun i => Fin.addCases (by simp) (by simp) i) y).symm
    (e₂.symm.trans e₁)

include hπ₀ hπ₁ hres hfull₀ hfull₁ hΓ₀ hΓ₁ hΓB₀ hΓB₁ in
/-- **Recognising an extension.** An element extends one on the smaller disc once it does so at
smaller pairs of stages. -/
theorem isExtensionOf_of_small_stages {ω : Family R JB ΓB} {ω' : Family R J Γ}
    (hω : IsCompatible ω) (hω' : IsCompatible ω')
    (h : ∀ (s : Stage R J Γ) (K : Stage R JB ΓB), ∃ (s' : Stage R J Γ) (t : Stage R JB ΓB),
      s'.1.1 ≤ s.1.1 ∧ t.1.1 ≤ K.1.1 ∧ (∀ p ∈ t.1.1, (π₀ p.1, π₁ p.2) ∈ s'.1.1) ∧
        ExtendsAt π₀ π₁ ω ω' s' t) :
    IsExtensionOf π₀ π₁ ω ω' := by
  intro s m K hK hKs w hw x y hxy
  cases subsingleton_or_nontrivial R
  · exact (Module.subsingleton R _).elim _ _
  obtain ⟨s', ⟨⟨T, k⟩, hT⟩, hle, htK, ht, hext⟩ := h s ⟨(K, s.1.2 + m), hK⟩
  obtain ⟨l, hl⟩ := exists_rank_add (s := ⟨(K, s.1.2 + m), hK⟩) (t := ⟨(T, k), hT⟩) htK
  obtain rfl : s.1.2 + m + l = k := hl
  have hS := ExtendsAt.of_le hπ₀ hπ₁ hres hfull₀ hfull₁ hΓ₀ hΓ₁ hΓB₀ hΓB₁ hω' hle ht hext
  obtain ⟨-, -, ⟨_, _, r₁⟩, -⟩ := id hK
  obtain ⟨-, -, ⟨_, _, t₁⟩, -⟩ := id hT
  let ρ := (T.map (LinearMap.snd B P₀ P₁)).mkQ.restrictScalars R
  let q := (Submodule.factor
    (Submodule.map_mono (f := LinearMap.snd B P₀ P₁) htK)).restrictScalars R
  obtain ⟨Y, hY⟩ := exteriorPower.map_surjective
    (f := (K.map (LinearMap.snd B P₀ P₁)).mkQ.restrictScalars R)
    (Submodule.Quotient.mk_surjective _) (ω ⟨(K, s.1.2 + m), hK⟩ (exteriorPower.map (s.1.2 + m)
      ((K.map (LinearMap.fst B P₀ P₁)).mkQ.restrictScalars R)
      (wedgeRight _ (fun i => (w i).1) x)))
  refine hY.symm.trans (sub_eq_zero.1 ?_)
  rw [show (K.map (LinearMap.snd B P₀ P₁)).mkQ.restrictScalars R = q ∘ₗ ρ from
      LinearMap.ext fun _ => rfl, ← map_map_apply, ← map_map_apply, ← map_sub]
  refine map_eq_zero_of_wedgeRight_eq_zero (factor_restrictScalars_surjective _) t₁ r₁
    (S := Set.univ) (Submodule.span_univ (R := R)) fun a _ => ?_
  have hv : ∀ i, ∃ v ∈ K, ρ v.2 = (a i : P₁ ⧸ T.map (LinearMap.snd B P₀ P₁)) := fun i => by
    obtain ⟨b, hb⟩ := a i
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    obtain ⟨v, hv, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 hb
    exact ⟨v, hv, rfl⟩
  choose v hv hva using hv
  have hu : ∀ i, Fin.append w v i ∈ ΓB ∧
      (π₀ (Fin.append w v i).1, π₁ (Fin.append w v i).2) ∈ s.1.1 :=
    Fin.addCases (fun i => by simpa using hw i)
      fun i => by simpa using And.intro (hK.1 (hv i)) (hKs _ (hv i))
  have e₁ := isCompatible_iff.1 hω ⟨(K, s.1.2 + m), hK⟩ ⟨(T, s.1.2 + m + l), hT⟩ htK l rfl v hv
    (wedgeRight _ (fun i => (w i).1) x) Y _ _ rfl rfl hY.symm
  have e₂ := hS (m + l) (add_assoc _ _ _).symm (Fin.append w v) hu x y
    (wedgeRight _ (fun i => (v i).1) (wedgeRight _ (fun i => (w i).1) x))
    (wedgeRight _ (fun i => (v i).2) (wedgeRight _ (fun i => (w i).2) y))
    (coe_wedgeRight_wedgeRight _ _ _ (funext fun i => Fin.addCases (by simp) (by simp) i) x)
    (coe_wedgeRight_wedgeRight _ _ _ (funext fun i => Fin.addCases (by simp) (by simp) i) y) hxy
  have h' := e₁.symm.trans e₂
  rw [map_wedgeRight, map_wedgeRight] at h'
  rw [map_sub, sub_eq_zero, ← funext hva]
  exact h'

end LanglandsSpectral
