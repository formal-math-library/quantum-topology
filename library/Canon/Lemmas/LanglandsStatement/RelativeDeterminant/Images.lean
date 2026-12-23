import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Lattices
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Push

/-!
# Relative determinants and images of common lattices

When the quotients by lattices are extended over new scalars, being carried to images for one pair
of lattices is being carried for a smaller pair.

## Main results

* `LanglandsStatement.RelativeDet.carriesImages_iff_of_le`
-/

noncomputable section

universe u

open scoped TensorProduct

namespace LanglandsStatement.RelativeDet

open ExteriorAlgebra

variable {R R' : Type u} [CommRing R] [CommRing R'] {σ : R →+* R'} {A A' : Type u} [CommRing A]
  [Algebra R A] [CommRing A'] [Algebra R' A'] {N₀ N₁ N₀' N₁' : Type u}
    [AddCommGroup N₀] [Module A N₀]
  [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁] [Module A N₁] [Module R N₁]
  [IsScalarTower R A N₁] [AddCommGroup N₀'] [Module A' N₀'] [Module R' N₀']
    [IsScalarTower R' A' N₀']
  [AddCommGroup N₁'] [Module A' N₁'] [Module R' N₁'] [IsScalarTower R' A' N₁'] {J : Ideal A}
  {J' : Ideal A'} {Γ : Submodule A (N₀ × N₁)} {Γ' : Submodule A' (N₀' × N₁')}

/-- The maps of the quotients by a lattice and by its image. -/
theorem IsExtendedQuotient.exists_map {f : N₀ →ₛₗ[σ] N₀'} {L : Submodule A N₀}
    {L' : Submodule A' N₀'}
    (h : IsExtendedQuotient f L L') : letI := σ.toAlgebra
    ∃ (g : (N₀ ⧸ L) →ₛₗ[σ] N₀' ⧸ L') (Λ : R' ⊗[R] (N₀ ⧸ L) →ₗ[R'] N₀' ⧸ L'),
      (∀ v, g (L.mkQ v) = L'.mkQ (f v)) ∧ Function.Bijective Λ ∧ ∀ q, Λ (1 ⊗ₜ q) = g q := by
  let _ := σ.toAlgebra
  let _ : Module R (N₀' ⧸ L') := Module.compHom _ σ
  have _ : IsScalarTower R R' (N₀' ⧸ L') := ⟨fun r s v => mul_smul (σ r) s v⟩
  obtain ⟨g, hg, hb⟩ := h
  exact ⟨{ toFun := g, map_add' := map_add g, map_smul' := map_smul g }, hb.equiv.toLinearMap, hg,
    hb.equiv.bijective, fun q => (hb.equiv_tmul 1 q).trans (one_smul _ _)⟩

variable (f₀ : N₀ →ₛₗ[σ] N₀') (f₁ : N₁ →ₛₗ[σ] N₁')

/-- The map for `L'` carries the images of what the map for `L` carries. -/
def CarriesImages (ω : Family R J Γ) (L : CommonLattice R J Γ) (ω' : Family R' J' Γ')
    (L' : CommonLattice R' J' Γ') : Prop :=
  ∀ x y, Carries ω L x y → Carries ω' L' (exteriorMap f₀ x) (exteriorMap f₁ y)

variable {f₀ f₁}

theorem carriesImages_iff {ω : Family R J Γ} {L : CommonLattice R J Γ} {ω' : Family R' J' Γ'}
    {L' : CommonLattice R' J' Γ'} {g₀ : (N₀ ⧸ L.left) →ₛₗ[σ] N₀' ⧸ L'.left}
    {g₁ : (N₁ ⧸ L.right) →ₛₗ[σ] N₁' ⧸ L'.right} (hg₀ : ∀ v, g₀ (L.left.mkQ v) = L'.left.mkQ (f₀ v))
    (hg₁ : ∀ v, g₁ (L.right.mkQ v) = L'.right.mkQ (f₁ v)) :
    CarriesImages f₀ f₁ ω L ω' L' ↔ IsPush g₀ g₁ (ω L) (ω' L') := by
  have e₀ x : exteriorMap g₀ (classOf L.left x) = classOf L'.left (exteriorMap f₀ x) :=
    exteriorMap_map (i := L.left.mkQ.restrictScalars R) (i' := L'.left.mkQ.restrictScalars R') hg₀ x
  have e₁ y : exteriorMap g₁ (classOf L.right y) = classOf L'.right (exteriorMap f₁ y) :=
    exteriorMap_map (i := L.right.mkQ.restrictScalars R)
      (i' := L'.right.mkQ.restrictScalars R') hg₁ y
  refine ⟨fun h x y hxy => ?_, fun h x y hxy => ?_⟩
  · obtain ⟨x, rfl⟩ := surjective_classOf L.left x
    obtain ⟨y, rfl⟩ := surjective_classOf L.right y
    rw [e₀, e₁]
    exact h x y hxy
  · have := h _ _ hxy
    rw [e₀, e₁] at this
    exact this

section Pairs

variable {K M : Submodule A (N₀ × N₁)} {K' M' : Submodule A' (N₀' × N₁')}

/-- The map of quotients of lattices. -/
def pairsMap (hK : ∀ p ∈ K, (f₀ p.1, f₁ p.2) ∈ K') (hM : ∀ p ∈ M, (f₀ p.1, f₁ p.2) ∈ M') :
    (K ⧸ M.submoduleOf K) →ₛₗ[σ] K' ⧸ M'.submoduleOf K' :=
  let f : K →+ K' ⧸ M'.submoduleOf K' :=
    { toFun := fun p => Submodule.Quotient.mk ⟨(f₀ p.1.1, f₁ p.1.2), hK _ p.2⟩
      map_zero' := congrArg Submodule.Quotient.mk
        (Subtype.ext (Prod.ext (map_zero f₀) (map_zero f₁)))
      map_add' := fun p q => congrArg Submodule.Quotient.mk
        (Subtype.ext (Prod.ext (map_add f₀ p.1.1 q.1.1) (map_add f₁ p.1.2 q.1.2))) }
  let g : (K ⧸ M.submoduleOf K) →+ K' ⧸ M'.submoduleOf K' :=
    QuotientAddGroup.lift (M.submoduleOf K).toAddSubgroup f fun p hp =>
      (Submodule.Quotient.mk_eq_zero _).2 (hM _ hp)
  { toFun := g
    map_add' := map_add g
    map_smul' := fun r q => by
      obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact congrArg Submodule.Quotient.mk (Subtype.ext (Prod.ext (map_smulₛₗ f₀ r p.1.1)
        (map_smulₛₗ f₁ r p.1.2))) }

end Pairs

variable (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (h₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
  (h₀' : ∀ p ∈ Γ', p.1 = 0 → p = 0) (h₁' : ∀ p ∈ Γ', p.2 = 0 → p = 0)

include h₀ h₁ h₀' h₁' in
/-- **Images are carried for two lattices together.** -/
theorem carriesImages_iff_of_le {ω : Family R J Γ} (hω : IsCompatible ω) {ω' : Family R' J' Γ'}
    (hω' : IsCompatible ω') {L M : CommonLattice R J Γ} {L' M' : CommonLattice R' J' Γ'}
    (hL : L.IsImage f₀ f₁ L') (hM : M.IsImage f₀ f₁ M') (h : M.pairs ≤ L.pairs)
    (h' : M'.pairs ≤ L'.pairs) : CarriesImages f₀ f₁ ω L ω' L' ↔ CarriesImages f₀ f₁ ω M ω' M' := by
  let _ := σ.toAlgebra
  have := L.2.2.1.1
  have := L.2.2.1.2.1
  have := M.2.2.1.1
  have := M.2.2.1.2.1
  have := L'.2.2.1.1
  have := L'.2.2.1.2.1
  have := L'.2.2.2.1
  have := L'.2.2.2.2.1
  have := M'.2.2.1.1
  have := M'.2.2.1.2.1
  obtain ⟨g₀, Λg, hg₀, hΛg, hΛg₀⟩ := hL.2.1.exists_map
  obtain ⟨g₁, Λg₁, hg₁, hΛg₁, hΛgg₁⟩ := hL.2.2.exists_map
  obtain ⟨b₀, Λb, hb₀, hΛb, hΛb₀⟩ := hM.2.1.exists_map
  obtain ⟨b₁, Λb₁, hb₁, hΛb₁, hΛbb₁⟩ := hM.2.2.exists_map
  rw [carriesImages_iff hg₀ hg₁, carriesImages_iff hb₀ hb₁]
  have hi := injective_subquotientMap (R := R) (f := LinearMap.fst A N₀ N₁) h₀ L.2.1 h
  have hi' := injective_subquotientMap (R := R') (f := LinearMap.fst A' N₀' N₁') h₀' L'.2.1 h'
  obtain ⟨_, _⟩ := finite_projective_of_exact hi (exact_subquotientMap h)
    (surjective_quotientFactor _)
  obtain ⟨_, _⟩ := finite_projective_of_exact hi' (exact_subquotientMap h')
    (surjective_quotientFactor _)
  refine isPush_iff_of_corresponds (a := pairsMap hL.1 hM.1) Λb hΛb hΛb₀ Λg hΛg hΛg₀ hi
    (exact_subquotientMap h) (surjective_quotientFactor _) (surjective_quotientFactor _) hi'
    (exact_subquotientMap h') (surjective_quotientFactor _)
    (injective_subquotientMap h₁' L'.2.1 h') (exact_subquotientMap h') (surjective_quotientFactor _)
    (fun q => ?_) (fun q => ?_) (fun q => ?_) (fun q => ?_) (span_range_eq_top Λb₁ hΛb₁ hΛbb₁)
      (span_range_eq_top Λg₁ hΛg₁ hΛgg₁)
    ((isCompatible_iff h₁).1 hω L M h) ((isCompatible_iff h₁').1 hω' L' M' h')
  all_goals obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  · exact hb₀ v.1.1
  · exact hb₁ v.1.2
  · exact (hg₀ v).trans (congrArg (quotientFactor R' (Submodule.map_mono h')) (hb₀ v)).symm
  · exact (hg₁ v).trans (congrArg (quotientFactor R' (Submodule.map_mono h')) (hb₁ v)).symm

include h₀' in
/-- A lattice contained in another one with the same quotient is the same. -/
theorem eq_of_isImage_of_le {L : CommonLattice R J Γ} {L' L'' : CommonLattice R' J' Γ'}
    (hL' : L.IsImage f₀ f₁ L') (hL'' : L.IsImage f₀ f₁ L'') (h : L''.pairs ≤
      L'.pairs) : L'' = L' := by
  let _ := σ.toAlgebra
  obtain ⟨g, Λ, hg, hΛ, hΛg⟩ := hL'.2.1.exists_map
  obtain ⟨g', Λ', hg', hΛ', hΛg'⟩ := hL''.2.1.exists_map
  let q := quotientFactor R' (Submodule.map_mono (f := LinearMap.fst A' N₀' N₁') h)
  have e t : q (Λ' t) = Λ t := by
    induction t with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul r v =>
      obtain ⟨v, rfl⟩ := L.left.mkQ_surjective v
      rw [← mul_one r, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul,
        map_smul, map_smul, hΛg',
        hΛg, hg, hg']
      rfl
  have hq : Function.Injective q := by
    have : Function.Injective (q ∘ Λ') := (funext e : q ∘ Λ' = Λ) ▸ hΛ.1
    exact (Function.Injective.of_comp_iff' q hΛ').1 this
  refine Subtype.ext (le_antisymm h fun p hp => ?_)
  have hp₀ : Submodule.Quotient.mk (p := L''.left) p.1 = 0 := hq (by
    rw [map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨p, hp, rfl⟩)
  obtain ⟨p', hp', e'⟩ := (Submodule.Quotient.mk_eq_zero _).1 hp₀
  exact sub_eq_zero.1 (h₀' _ (sub_mem (L''.2.1 hp') (L'.2.1 hp)) (sub_eq_zero.2 e')) ▸ hp'


omit h₀ h₁ h₀' h₁' in
/-- Being carried to images for one lattice is a map of modules identified with the modules of maps
of determinants. -/
theorem exists_imageMap {X X' : Type u} [AddCommMonoid X] [Module R X] [AddCommMonoid X']
    [Module R' X'] {L : CommonLattice R J Γ} {L' : CommonLattice R' J' Γ'} (hL : L.IsImage f₀ f₁ L')
    {E : X →ₗ[R] determinant R (N₀ ⧸ L.left) →ₗ[R] determinant R (N₁ ⧸ L.right)}
    (hE : Function.Bijective E)
    {E' : X' →ₗ[R'] determinant R' (N₀' ⧸ L'.left) →ₗ[R'] determinant R' (N₁' ⧸ L'.right)}
    (hE' : Function.Bijective E') : ∃ p : X →ₛₗ[σ] X', Submodule.span R' (Set.range p) = ⊤ ∧
      ∀ x z (ω : Family R J Γ) (ω' : Family R' J' Γ'), ω L = E x → ω' L' = E' z →
        (CarriesImages f₀ f₁ ω L ω' L' ↔ z = p x) := by
  let _ := σ.toAlgebra
  have := L.2.2.1.1
  have := L.2.2.1.2.1
  have := L.2.2.2.1
  have := L.2.2.2.2.1
  obtain ⟨g₀, Λ₀, hg₀, hΛ₀, hΛg₀⟩ := hL.2.1.exists_map
  obtain ⟨g₁, Λ₁, hg₁, hΛ₁, hΛg₁⟩ := hL.2.2.exists_map
  obtain ⟨p, hp, h⟩ := exists_pushMap_of_bijective Λ₀ hΛ₀ hΛg₀ Λ₁ hΛ₁ hΛg₁ hE hE'
  exact ⟨p, hp, fun x z ω ω' hx hz => by rw [carriesImages_iff hg₀ hg₁, hx, hz, h]⟩

include h₀ h₁ h₀' h₁' in
/-- **Being carried to images for one lattice is a map of relative determinants.** -/
theorem exists_lineMap
    (hdir : ∀ L M : CommonLattice R J Γ, ∃ K : CommonLattice R J Γ,
      K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs)
    (hdir' : ∀ L M : CommonLattice R' J' Γ', ∃ K : CommonLattice R' J' Γ',
      K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs) {L : CommonLattice R J Γ} {L' : CommonLattice R' J' Γ'}
    (hL : L.IsImage f₀ f₁ L') : ∃ p : relativeDetLine R J Γ →ₛₗ[σ] relativeDetLine R' J' Γ',
      Submodule.span R' (Set.range p) = ⊤ ∧
        ∀ ω ω', CarriesImages f₀ f₁ ω.1 L ω'.1 L' ↔ ω' = p ω :=
  (exists_imageMap hL (bijective_valueAt h₀ h₁ hdir L) (bijective_valueAt h₀' h₁' hdir' L')).imp
    fun _ hp => ⟨hp.1, fun ω ω' => hp.2 ω ω' _ _ rfl rfl⟩

end LanglandsStatement.RelativeDet
