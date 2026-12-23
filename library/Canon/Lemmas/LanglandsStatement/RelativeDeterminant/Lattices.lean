import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Transfer

/-!
# The relative determinant at one common lattice

## Main results

* `LanglandsStatement.RelativeDet.bijective_valueAt`
-/

noncomputable section

universe u

open scoped TensorProduct

namespace LanglandsStatement.RelativeDet

open ExteriorAlgebra

section Subquotient

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
  {E N : Type u} [AddCommGroup E] [Module A E] [Module R E] [IsScalarTower R A E]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N] (f : E →ₗ[A] N)
  {Γ K K' : Submodule A E}

theorem le_comap_subtype : K'.submoduleOf K ≤ (K'.map f).comap (f ∘ₗ K.subtype) :=
  fun p hp => ⟨p.1, hp, rfl⟩

variable (R K K') in
/-- The map of a quotient of lattices to the quotient by the smaller one. -/
def subquotientMap : (K ⧸ K'.submoduleOf K) →ₗ[R] N ⧸ K'.map f :=
  LinearMap.restrictScalars R
    ((K'.submoduleOf K).mapQ (K'.map f) (f ∘ₗ K.subtype) (le_comap_subtype f))

variable (R) in
/-- The map of the quotient by a lattice to the quotient by a larger one. -/
def quotientFactor {S T : Submodule A N} (h : S ≤ T) : (N ⧸ S) →ₗ[R] N ⧸ T :=
  LinearMap.restrictScalars R (S.mapQ T LinearMap.id h)

theorem surjective_quotientFactor {S T : Submodule A N} (h : S ≤ T) :
    Function.Surjective (quotientFactor R h) := fun a => by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact ⟨Submodule.Quotient.mk v, rfl⟩

variable {f}

theorem injective_subquotientMap (hf : ∀ p ∈ Γ, f p = 0 → p = 0) (hK : K ≤ Γ) (h : K' ≤ K) :
    Function.Injective (subquotientMap R f K K') := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨p', hp', e⟩ := (Submodule.Quotient.mk_eq_zero _).1 ha
  have h₀ : p' - p.1 = 0 := hf _ (sub_mem (hK (h hp')) (hK p.2)) (by
    rw [map_sub, sub_eq_zero]; exact e)
  have h₁ : p.1 ∈ K' := (sub_eq_zero.1 h₀) ▸ hp'
  exact (Submodule.Quotient.mk_eq_zero _).2 h₁

theorem exact_subquotientMap (h : K' ≤ K) :
    Function.Exact (subquotientMap R f K K')
      (quotientFactor R (Submodule.map_mono (f := f) h)) := by
  intro a
  constructor
  · intro ha
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨p, hp, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 ha
    exact ⟨Submodule.Quotient.mk ⟨p, hp⟩, rfl⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨p.1, p.2, rfl⟩

end Subquotient

/-- The kernel of a surjection of finite projective modules is finite projective. -/
theorem finite_projective_of_exact {R L M N : Type u} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R M]
    [Module.Projective R M] [Module.Projective R N] {i : L →ₗ[R] M} {q : M →ₗ[R] N}
    (hi : Function.Injective i) (h : Function.Exact i q) (hq : Function.Surjective q) :
    Module.Finite R L ∧ Module.Projective R L := by
  obtain ⟨-, r, -, hri, -, -⟩ := exists_splitting hi h hq
  exact ⟨Module.Finite.of_surjective r fun v => ⟨i v, LinearMap.congr_fun hri v⟩,
    Module.Projective.of_split i r hri⟩

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A] {N₀ N₁ : Type u}
  [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁]
  [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] {J : Ideal A} {Γ : Submodule A (N₀ × N₁)}

/-- Maps of the determinants for a lattice and for a smaller one correspond when the second is the
first times the identity of the determinant of the quotient of the lattices. -/
def IsStep (L L' : CommonLattice R J Γ) (h : L'.pairs ≤ L.pairs)
    (φ : determinant R (N₀ ⧸ L.left) →ₗ[R] determinant R (N₁ ⧸ L.right))
    (ψ : determinant R (N₀ ⧸ L'.left) →ₗ[R] determinant R (N₁ ⧸ L'.right)) : Prop :=
  Corresponds (subquotientMap R (LinearMap.fst A N₀ N₁) L.pairs L'.pairs)
    (quotientFactor R (Submodule.map_mono (f := LinearMap.fst A N₀ N₁) h))
    (subquotientMap R (LinearMap.snd A N₀ N₁) L.pairs L'.pairs)
    (quotientFactor R (Submodule.map_mono (f := LinearMap.snd A N₀ N₁) h)) φ ψ

variable (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (h₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)

include h₀ h₁ in
theorem exists_stepEquiv {L L' : CommonLattice R J Γ} (h : L'.pairs ≤ L.pairs) :
    ∃ T : (determinant R (N₀ ⧸ L.left) →ₗ[R] determinant R (N₁ ⧸ L.right)) ≃ₗ[R]
        (determinant R (N₀ ⧸ L'.left) →ₗ[R] determinant R (N₁ ⧸ L'.right)),
      ∀ φ ψ, IsStep L L' h φ ψ ↔ ψ = T φ := by
  have := L.2.2.1.1
  have := L.2.2.1.2.1
  have := L.2.2.2.1
  have := L.2.2.2.2.1
  have := L'.2.2.1.1
  have := L'.2.2.1.2.1
  obtain ⟨_, _⟩ := finite_projective_of_exact
    (injective_subquotientMap (R := R) (f := LinearMap.fst A N₀ N₁) h₀ L.2.1 h)
    (exact_subquotientMap h) (surjective_quotientFactor _)
  exact exists_correspondence
    (injective_subquotientMap h₀ L.2.1 h) (exact_subquotientMap h)
    (surjective_quotientFactor _) (injective_subquotientMap h₁ L.2.1 h)
    (exact_subquotientMap h) (surjective_quotientFactor _)

/-- Linear maps from a quotient agree if they agree on classes. -/
theorem ext_mk {E F : Type u} [AddCommGroup E] [Module A E] [Module R E] [IsScalarTower R A E]
    [AddCommGroup F] [Module R F] {S : Submodule A E} {f g : (E ⧸ S) →ₗ[R] F}
    (h : ∀ v, f (Submodule.Quotient.mk v) = g (Submodule.Quotient.mk v)) : f = g :=
  LinearMap.ext fun a => by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    exact h v

include h₀ in
theorem IsStep.trans {L L' L'' : CommonLattice R J Γ} {h : L'.pairs ≤ L.pairs}
    {h' : L''.pairs ≤ L'.pairs} {φ ψ χ} (H : IsStep L L' h φ ψ) (H' : IsStep L' L'' h' ψ χ) :
    IsStep L L'' (h'.trans h) φ χ := by
  have := L.2.2.1.1
  have := L.2.2.1.2.1
  have := L'.2.2.1.1
  have := L'.2.2.1.2.1
  have := L''.2.2.1.1
  have := L''.2.2.1.2.1
  obtain ⟨_, _⟩ := finite_projective_of_exact
    (injective_subquotientMap (R := R) (f := LinearMap.fst A N₀ N₁) h₀ L.2.1 h)
    (exact_subquotientMap h) (surjective_quotientFactor _)
  obtain ⟨_, _⟩ := finite_projective_of_exact
    (injective_subquotientMap (R := R) (f := LinearMap.fst A N₀ N₁) h₀ L'.2.1 h')
    (exact_subquotientMap h') (surjective_quotientFactor _)
  let j : (L'.pairs ⧸ L''.pairs.submoduleOf L'.pairs) →ₗ[R]
      L.pairs ⧸ L''.pairs.submoduleOf L.pairs := LinearMap.restrictScalars R
    ((L''.pairs.submoduleOf L'.pairs).mapQ (L''.pairs.submoduleOf L.pairs)
      (Submodule.inclusion h) fun _ hp => hp)
  let r : (L.pairs ⧸ L''.pairs.submoduleOf L.pairs) →ₗ[R]
      L.pairs ⧸ L'.pairs.submoduleOf L.pairs :=
    quotientFactor R (Submodule.comap_mono (f := L.pairs.subtype) h')
  have hj : Function.Injective j := (injective_iff_map_eq_zero _).2 fun a ha => by
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    exact (Submodule.Quotient.mk_eq_zero _).2 ((Submodule.Quotient.mk_eq_zero _).1 ha : _ ∈ _)
  have hjr : Function.Exact j r := fun a => by
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    refine ⟨fun ha => ?_, ?_⟩
    · have hp : p ∈ L'.pairs.submoduleOf L.pairs := (Submodule.Quotient.mk_eq_zero _).1 ha
      exact ⟨Submodule.Quotient.mk ⟨p.1, hp⟩, rfl⟩
    · rintro ⟨b, hb⟩
      obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      rw [← hb]
      have hq : (⟨q.1, h q.2⟩ : L.pairs) ∈ L'.pairs.submoduleOf L.pairs := q.2
      exact (Submodule.Quotient.mk_eq_zero _).2 hq
  have f₀ : quotientFactor R (Submodule.map_mono (f := LinearMap.fst A N₀ N₁) h') ∘ₗ
      subquotientMap R (LinearMap.fst A N₀ N₁) L.pairs L''.pairs =
    subquotientMap R (LinearMap.fst A N₀ N₁) L.pairs L'.pairs ∘ₗ r := ext_mk fun _ => rfl
  have f₁ : quotientFactor R (Submodule.map_mono (f := LinearMap.snd A N₀ N₁) h') ∘ₗ
      subquotientMap R (LinearMap.snd A N₀ N₁) L.pairs L''.pairs =
    subquotientMap R (LinearMap.snd A N₀ N₁) L.pairs L'.pairs ∘ₗ r := ext_mk fun _ => rfl
  have e₀ : subquotientMap R (LinearMap.fst A N₀ N₁) L.pairs L''.pairs ∘ₗ j =
    subquotientMap R (LinearMap.fst A N₀ N₁) L'.pairs L''.pairs := ext_mk fun _ => rfl
  have e₁ : subquotientMap R (LinearMap.snd A N₀ N₁) L.pairs L''.pairs ∘ₗ j =
    subquotientMap R (LinearMap.snd A N₀ N₁) L'.pairs L''.pairs := ext_mk fun _ => rfl
  have g₀ : quotientFactor R (Submodule.map_mono (f := LinearMap.fst A N₀ N₁) h) ∘ₗ
      quotientFactor R (Submodule.map_mono (f := LinearMap.fst A N₀ N₁) h') =
    quotientFactor R (Submodule.map_mono (f := LinearMap.fst A N₀ N₁) (h'.trans h)) :=
      ext_mk fun _ => rfl
  have g₁ : quotientFactor R (Submodule.map_mono (f := LinearMap.snd A N₀ N₁) h) ∘ₗ
      quotientFactor R (Submodule.map_mono (f := LinearMap.snd A N₀ N₁) h') =
    quotientFactor R (Submodule.map_mono (f := LinearMap.snd A N₀ N₁) (h'.trans h)) :=
      ext_mk fun _ => rfl
  exact Corresponds.trans hj hjr (surjective_quotientFactor _) e₀ e₁ f₀ f₁ g₀ g₁ H H'

theorem classOf_factor {N : Type u} [AddCommGroup N] [Module A N] [Module R N]
    [IsScalarTower R A N] {S T : Submodule A N} (h : S ≤ T) (x : ExteriorAlgebra R N) :
    map (quotientFactor R h) (classOf S x) = classOf T x := by
  rw [classOf, map_map]
  rfl

theorem classOf_fst (L L' : CommonLattice R J Γ) (u : ExteriorAlgebra R L.pairs) :
    classOf L'.left (map (.fst R N₀ N₁ ∘ₗ L.pairs.subtype.restrictScalars R) u) =
      map (subquotientMap R (LinearMap.fst A N₀ N₁) L.pairs L'.pairs)
        (classOf (L'.pairs.submoduleOf L.pairs) u) := by
  rw [classOf, classOf, map_map, map_map]
  rfl

theorem classOf_snd (L L' : CommonLattice R J Γ) (u : ExteriorAlgebra R L.pairs) :
    classOf L'.right (map (.snd R N₀ N₁ ∘ₗ L.pairs.subtype.restrictScalars R) u) =
      map (subquotientMap R (LinearMap.snd A N₀ N₁) L.pairs L'.pairs)
        (classOf (L'.pairs.submoduleOf L.pairs) u) := by
  rw [classOf, classOf, map_map, map_map]
  rfl

theorem surjective_classOf {N : Type u} [AddCommGroup N] [Module A N] [Module R N]
    [IsScalarTower R A N] (S : Submodule A N) :
    Function.Surjective (classOf (R := R) S) :=
  map_surjective_iff.2 (Submodule.Quotient.mk_surjective _)

include h₁ in
/-- Being compatible is corresponding at every two lattices. -/
theorem isCompatible_iff {ω : Family R J Γ} : IsCompatible ω ↔
    ∀ (L L' : CommonLattice R J Γ) (h : L'.pairs ≤ L.pairs), IsStep L L' h (ω L) (ω L') := by
  constructor
  · intro hω L L' h x y u hu hxy
    obtain ⟨x, rfl⟩ := surjective_classOf L'.left x
    obtain ⟨y, rfl⟩ := surjective_classOf L'.right y
    obtain ⟨u, rfl⟩ := surjective_classOf _ u
    rw [classOf_factor, classOf_factor] at hxy
    obtain ⟨hx, hxy⟩ := hxy
    obtain ⟨y', ⟨_, hy'⟩, hy''⟩ := hω L L' h u hu x hx
    have := L.2.2.2.2.1
    have hyy : classOf L'.right y' * map (subquotientMap R (LinearMap.snd A N₀ N₁) L.pairs L'.pairs)
        (classOf (L'.pairs.submoduleOf L.pairs) u) = classOf L'.right y *
          map (subquotientMap R (LinearMap.snd A N₀ N₁) L.pairs L'.pairs)
            (classOf (L'.pairs.submoduleOf L.pairs) u) :=
      mul_map_eq (injective_subquotientMap h₁ L.2.1 h) (exact_subquotientMap h)
        (surjective_quotientFactor _)
        ((classOf_factor _ _).trans ((hy'.symm.trans hxy).trans (classOf_factor _ _).symm)) hu
    rw [← hyy, ← classOf_fst, ← classOf_snd, ← map_mul, ← map_mul]
    exact hy''
  · intro hω L L' h u hu x hx
    obtain ⟨y, hy⟩ := surjective_classOf L.right (ω L ⟨_, hx⟩).1
    refine ⟨y, ⟨hx, hy.symm⟩, ?_⟩
    have := hω L L' h (classOf L'.left x) (classOf L'.right y) _ hu (by
      rw [classOf_factor, classOf_factor]
      exact ⟨hx, hy.symm⟩)
    rw [← classOf_fst, ← classOf_snd, ← map_mul, ← map_mul] at this
    exact this

include h₁ in
/-- What is carried for a lattice is carried for a smaller one after multiplying. -/
theorem Carries.mul {ω : Family R J Γ} (hω : IsCompatible ω) {L L' : CommonLattice R J Γ}
    (h : L'.pairs ≤ L.pairs) {x : ExteriorAlgebra R N₀} {y : ExteriorAlgebra R N₁}
    (hxy : Carries ω L x y) {u : ExteriorAlgebra R L.pairs}
    (hu : classOf (L'.pairs.submoduleOf L.pairs) u ∈ determinant R (L.pairs ⧸ _)) :
    Carries ω L' (x * ExteriorAlgebra.map (.fst R N₀ N₁ ∘ₗ L.pairs.subtype.restrictScalars R) u)
      (y * ExteriorAlgebra.map (.snd R N₀ N₁ ∘ₗ L.pairs.subtype.restrictScalars R) u) := by
  have := (isCompatible_iff h₁).1 hω L L' h (classOf L'.left x) (classOf L'.right y) _ hu (by
    rw [classOf_factor, classOf_factor]
    exact hxy)
  rw [← classOf_fst, ← classOf_snd, ← map_mul, ← map_mul] at this
  exact this

variable (hdir : ∀ L M : CommonLattice R J Γ, ∃ K : CommonLattice R J Γ,
  K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs)

include h₀ h₁ hdir in
/-- A map at one common lattice is the value there of exactly one compatible family. -/
theorem existsUnique_isCompatible (L₀ : CommonLattice R J Γ) (φ₀) :
    ∃! ω : Family R J Γ, IsCompatible ω ∧ ω L₀ = φ₀ := by
  have down {L M : CommonLattice R J Γ} (h : M.pairs ≤ L.pairs) φ : ∃! ψ, IsStep L M h φ ψ :=
    (exists_stepEquiv h₀ h₁ h).elim fun T hT => ⟨T φ, (hT _ _).2 rfl, fun _ hψ => (hT _ _).1 hψ⟩
  have up {L M : CommonLattice R J Γ} (h : M.pairs ≤ L.pairs) ψ : ∃! φ, IsStep L M h φ ψ :=
    (exists_stepEquiv h₀ h₁ h).elim fun T hT => ⟨T.symm ψ, (hT _ _).2 (T.apply_symm_apply ψ).symm,
      fun _ hφ => T.eq_symm_apply.2 ((hT _ _).1 hφ).symm⟩
  have tr {L M K : CommonLattice R J Γ} (h : M.pairs ≤ L.pairs) (h' : K.pairs ≤ M.pairs) {φ ψ χ}
      (H : IsStep L M h φ ψ) (H' : IsStep L K (h'.trans h) φ χ) : IsStep M K h' ψ χ := by
    obtain ⟨χ', hχ', -⟩ := down h' ψ
    exact (down (h'.trans h) φ).unique (H.trans h₀ hχ') H' ▸ hχ'
  have h : ∀ L, ∃ φ, ∀ (K : CommonLattice R J Γ) (hK : K.pairs ≤ L.pairs) (hK₀ : K.pairs ≤ L₀.pairs)
      ψ, IsStep L₀ K hK₀ φ₀ ψ → IsStep L K hK φ ψ := by
    intro L
    obtain ⟨M, hM, hM₀⟩ := hdir L L₀
    obtain ⟨ψM, hψM, -⟩ := down hM₀ φ₀
    obtain ⟨φ, hφ, -⟩ := up hM ψM
    refine ⟨φ, fun K hK hK₀ ψ hψ => ?_⟩
    obtain ⟨P, hPM, hPK⟩ := hdir M K
    obtain ⟨ψP, hψP, -⟩ := down (hPM.trans hM₀) φ₀
    obtain ⟨ψ', hψ', -⟩ := down hK φ
    have e₁ : IsStep L P (hPM.trans hM) φ ψP := hφ.trans h₀ (tr hM₀ hPM hψM hψP)
    have e₂ : IsStep K P hPK ψ ψP := tr hK₀ hPK hψ hψP
    exact (up hPK ψP).unique (tr hK hPK hψ' e₁) e₂ ▸ hψ'
  choose ω hω using h
  have hω₀ : ω L₀ = φ₀ := by
    obtain ⟨ψ, hψ, -⟩ := down le_rfl φ₀
    exact (up le_rfl ψ).unique (hω L₀ L₀ le_rfl le_rfl ψ hψ) hψ
  refine ⟨ω, ⟨(isCompatible_iff h₁).2 fun L M h => ?_, hω₀⟩, fun ω' hω' => funext fun L => ?_⟩
  · obtain ⟨K, hKM, hK₀⟩ := hdir M L₀
    obtain ⟨ψ, hψ, -⟩ := down hK₀ φ₀
    obtain ⟨χ, hχ, -⟩ := down h (ω L)
    exact (up hKM ψ).unique (tr h hKM hχ (hω L K (hKM.trans h) hK₀ ψ hψ)) (hω M K hKM hK₀ ψ hψ) ▸ hχ
  · obtain ⟨K, hKL, hK₀⟩ := hdir L L₀
    have hc := (isCompatible_iff h₁).1 hω'.1
    have hψ : IsStep L₀ K hK₀ φ₀ (ω' K) := hω'.2 ▸ hc L₀ K hK₀
    exact (up hKL (ω' K)).unique (hc L K hKL) (hω L K hKL hK₀ _ hψ)

/-- The value at a common lattice of an element of the relative determinant. -/
def valueAt (L : CommonLattice R J Γ) : relativeDetLine R J Γ →ₗ[R]
    determinant R (N₀ ⧸ L.left) →ₗ[R] determinant R (N₁ ⧸ L.right) where
  toFun ω := ω.1 L
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include h₀ h₁ hdir in
/-- **The relative determinant at one common lattice.** Taking the value at a common lattice is a
bijection onto the maps of determinants. -/
theorem bijective_valueAt (L : CommonLattice R J Γ) : Function.Bijective (valueAt L) :=
  ⟨fun ω ω' h => Subtype.ext ((existsUnique_isCompatible h₀ h₁ hdir L (ω.1 L)).unique
    ⟨ω.2, rfl⟩ ⟨ω'.2, h.symm⟩), fun φ => (existsUnique_isCompatible h₀ h₁ hdir L φ).exists.elim
      fun ω hω => ⟨⟨ω, hω.1⟩, hω.2⟩⟩

end LanglandsStatement.RelativeDet
