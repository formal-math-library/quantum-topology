import Canon.Lemmas.FurtherTheorems.TangleCobordism.Diagonal

/-!
# Maps of complexes of factorizations and their composites with the diagonal

A complex of factorizations is a module with two commuting differentials, one odd for the parity and
one odd for the height.  The maps to it from another one are a complex again, and a chain map is
null-homotopic when its composite with the diagonal is a boundary there.
-/

open TensorProduct

noncomputable section

namespace FurtherTheorems.TangleCobordism

/-- The module `A` is a complex of factorizations: `d` is the differential of the factorizations,
`δ` that of the complex, `θ` the sign of the parity and `χ` that of the height. -/
structure IsComplex {T A : Type} [CommRing T] [AddCommGroup A] [Module T A]
    (d δ θ χ : A →ₗ[T] A) : Prop where
  parity_parity : ∀ m, θ (θ m) = m
  height_height : ∀ m, χ (χ m) = m
  parity_height : ∀ m, θ (χ m) = χ (θ m)
  parity_d : ∀ m, θ (d m) = -d (θ m)
  parity_δ : ∀ m, θ (δ m) = δ (θ m)
  height_d : ∀ m, χ (d m) = d (χ m)
  height_δ : ∀ m, χ (δ m) = -δ (χ m)
  δ_d : ∀ m, δ (d m) = d (δ m)

namespace IsComplex

theorem baseChange {T A : Type} [CommRing T] [AddCommGroup A] [Module T A] {d δ θ χ : A →ₗ[T] A}
    (h : IsComplex d δ θ χ) (T' : Type) [CommRing T'] [Algebra T T'] :
    IsComplex (d.baseChange T') (δ.baseChange T') (θ.baseChange T') (χ.baseChange T') := by
  have key : ∀ {f f' g g' : A →ₗ[T] A}, (∀ m, f (g m) = f' (g' m)) → ∀ z : T' ⊗[T] A,
      f.baseChange T' (g.baseChange T' z) = f'.baseChange T' (g'.baseChange T' z) := by
    intro f f' g g' h z
    have e : f ∘ₗ g = f' ∘ₗ g' := LinearMap.ext h
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_comp, e]
  have key' : ∀ {f f' g g' : A →ₗ[T] A}, (∀ m, f (g m) = -f' (g' m)) → ∀ z : T' ⊗[T] A,
      f.baseChange T' (g.baseChange T' z) = -f'.baseChange T' (g'.baseChange T' z) := by
    intro f f' g g' h z
    have e : f ∘ₗ g = -(f' ∘ₗ g') := LinearMap.ext h
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_comp, e, LinearMap.baseChange_neg, LinearMap.neg_apply]
  have key₁ : ∀ {f : A →ₗ[T] A}, (∀ m, f (f m) = m) → ∀ z : T' ⊗[T] A,
      f.baseChange T' (f.baseChange T' z) = z := by
    intro f h z
    have e : f ∘ₗ f = LinearMap.id := LinearMap.ext h
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, e, LinearMap.baseChange_id,
      LinearMap.id_apply]
  exact ⟨key₁ h.1, key₁ h.2, key h.3, key' h.4, key h.5, key h.6, key' h.7, key h.8⟩

section hom

variable {T A B : Type} [CommRing T] [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B]
  {d δ θ χ : A →ₗ[T] A} {e ε ϑ ξ : B →ₗ[T] B}

variable (d θ e ϑ) in
/-- The differential of a map between modules with differentials and signs. -/
def homDifferential : (A →ₗ[T] B) →ₗ[T] (A →ₗ[T] B) :=
  LinearMap.llcomp T A B B e + LinearMap.llcomp T A B B ϑ ∘ₗ LinearMap.lcomp T B (d ∘ₗ θ)

theorem homDifferential_apply (a : A →ₗ[T] B) (m : A) :
    homDifferential d θ e ϑ a m = e (a m) + ϑ (a (d (θ m))) := rfl

/-- The map with the signs before and after it. -/
def conjugate (θ : A →ₗ[T] A) (ϑ : B →ₗ[T] B) : (A →ₗ[T] B) →ₗ[T] (A →ₗ[T] B) :=
  LinearMap.llcomp T A B B ϑ ∘ₗ LinearMap.lcomp T B θ

theorem conjugate_apply (a : A →ₗ[T] B) (m : A) : conjugate θ ϑ a m = ϑ (a (θ m)) := rfl

omit [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B] in
/-- An equation between boundaries holds in the eigenspaces of an involution. -/
theorem exists_eigenvectors {H : Type} [AddCommGroup H] [Module T H] {h : T} (hh : h + h = 1)
    {P D E : H →ₗ[T] H} (hP : ∀ a, P (P a) = a) {u v s : ℤ} (hu : u * u = 1) (hv : v * v = 1)
    (hs : s * s = 1) (hD : ∀ a, D (P a) = u • P (D a)) (hE : ∀ a, E (P a) = v • P (E a))
    {G x z : H} (hG : P G = s • G) (e : G = D x + E z) (hz : D z = 0) :
    ∃ x' z', G = D x' + E z' ∧ D z' = 0 ∧ P x' = (u * s) • x' ∧ P z' = (v * s) • z' ∧
      ∀ (Q : H →ₗ[T] H) (q r : ℤ), (∀ a, Q (P a) = P (Q a)) → Q x = q • x → Q z = r • z →
        Q x' = q • x' ∧ Q z' = r • z' := by
  have sq : ∀ {u : ℤ}, u * u = 1 → (u * s) * (u * s) = 1 := fun hu => by
    rw [mul_mul_mul_comm, hu, hs, one_mul]
  have eig : ∀ (x : H) {u : ℤ}, u * u = 1 →
      P (h • (x + (u * s) • P x)) = (u * s) • h • (x + (u * s) • P x) := fun x u hu => by
    rw [map_smul, map_add, map_zsmul, hP, smul_comm (u * s) h, smul_add (u * s), smul_smul (u * s),
      sq hu, one_smul, add_comm]
  have com : ∀ (x : H) (u : ℤ) (Q : H →ₗ[T] H) (q : ℤ), (∀ a, Q (P a) = P (Q a)) →
      Q x = q • x → Q (h • (x + (u * s) • P x)) = q • h • (x + (u * s) • P x) :=
    fun x u Q q hQ hx => by
      rw [map_smul, map_add, map_zsmul, hQ, hx, map_zsmul, smul_comm q h, smul_add q,
        smul_comm q (u * s)]
  refine ⟨h • (x + (u * s) • P x), h • (z + (v * s) • P z), ?_, ?_, eig x hu, eig z hv,
    fun Q q r hQ hx hz => ⟨com x u Q q hQ hx, com z v Q r hQ hz⟩⟩
  · have e₁ : D (h • (x + (u * s) • P x)) = h • (D x + s • P (D x)) := by
      rw [map_smul, map_add, map_zsmul, hD, smul_smul, mul_right_comm, hu, one_mul]
    have e₂ : E (h • (z + (v * s) • P z)) = h • (E z + s • P (E z)) := by
      rw [map_smul, map_add, map_zsmul, hE, smul_smul, mul_right_comm, hv, one_mul]
    rw [e₁, e₂, ← smul_add, add_add_add_comm, ← e, ← smul_add, ← map_add, ← e, hG, smul_smul, hs,
      one_smul, smul_add, ← add_smul, hh, one_smul]
  · rw [map_smul, map_add, map_zsmul, hD, hz, map_zero, smul_zero, smul_zero, add_zero, smul_zero]

variable (hA : IsComplex d δ θ χ) (hB : IsComplex e ε ϑ ξ)

include hA hB

theorem conjugate_conjugate (a : A →ₗ[T] B) : conjugate θ ϑ (conjugate θ ϑ a) = a :=
  LinearMap.ext fun m => by
    rw [conjugate_apply, conjugate_apply, hA.parity_parity, hB.parity_parity]

theorem conjugate_conjugate_height (a : A →ₗ[T] B) : conjugate χ ξ (conjugate χ ξ a) = a :=
  LinearMap.ext fun m => by
    rw [conjugate_apply, conjugate_apply, hA.height_height, hB.height_height]

theorem homDifferential_conjugate (a : A →ₗ[T] B) : homDifferential d θ e ϑ (conjugate θ ϑ a) =
    (-1 : ℤ) • conjugate θ ϑ (homDifferential d θ e ϑ a) := LinearMap.ext fun m => by
  simp only [conjugate_apply, homDifferential_apply, map_add, hB.parity_d,
    hA.parity_d, hA.parity_parity, hB.parity_parity, map_neg, neg_smul, one_smul, neg_add, neg_neg,
    LinearMap.neg_apply]

theorem homDifferential_conjugate_height (a : A →ₗ[T] B) :
    homDifferential d θ e ϑ (conjugate χ ξ a) =
      (1 : ℤ) • conjugate χ ξ (homDifferential d θ e ϑ a) := LinearMap.ext fun m => by
  simp only [conjugate_apply, homDifferential_apply, map_add, hB.height_d,
    hA.height_d, hA.parity_height, hB.parity_height, one_smul]

theorem homDifferential_height_conjugate (a : A →ₗ[T] B) :
    homDifferential δ χ ε ξ (conjugate θ ϑ a) =
      (1 : ℤ) • conjugate θ ϑ (homDifferential δ χ ε ξ a) := LinearMap.ext fun m => by
  simp only [conjugate_apply, homDifferential_apply, map_add, hB.parity_δ,
    hA.parity_δ, hA.parity_height, hB.parity_height, one_smul]

theorem homDifferential_height_conjugate_height (a : A →ₗ[T] B) :
    homDifferential δ χ ε ξ (conjugate χ ξ a) =
      (-1 : ℤ) • conjugate χ ξ (homDifferential δ χ ε ξ a) := LinearMap.ext fun m => by
  simp only [conjugate_apply, homDifferential_apply, map_add, hB.height_δ,
    hA.height_δ, hA.height_height, hB.height_height, map_neg, neg_smul, one_smul, neg_add, neg_neg,
    LinearMap.neg_apply]

/-- When a map of even height is a boundary, it is one of maps of the right degrees. -/
theorem exists_eq_of_eq_homDifferential {h : T} (hh : h + h = 1) {s : ℤ} (hs : s * s = 1)
    {G x z : A →ₗ[T] B} (hθ : conjugate θ ϑ G = s • G) (hχ : conjugate χ ξ G = G)
    (hG : G = homDifferential d θ e ϑ x + homDifferential δ χ ε ξ z)
    (hz : homDifferential d θ e ϑ z = 0) :
    ∃ x' z' : A →ₗ[T] B, (∀ m, z' (d m) = s • e (z' m)) ∧
      ∀ m, G m = (e (x' m) + s • x' (d m)) + (ε (z' m) + z' (δ m)) := by
  obtain ⟨x₁, z₁, h₁, h₂, h₃, h₄, -⟩ := exists_eigenvectors hh (conjugate_conjugate hA hB)
    (by norm_num) (by norm_num) hs (homDifferential_conjugate hA hB)
    (homDifferential_height_conjugate hA hB) hθ hG hz
  obtain ⟨x₂, z₂, k₁, k₂, k₃, k₄, k⟩ := exists_eigenvectors hh (conjugate_conjugate_height hA hB)
    (by norm_num) (by norm_num) (one_mul 1) (homDifferential_conjugate_height hA hB)
    (homDifferential_height_conjugate_height hA hB) (hχ.trans (one_smul ℤ G).symm) h₁ h₂
  obtain ⟨h₃, h₄⟩ := k (conjugate θ ϑ) _ _ (fun a => LinearMap.ext fun m => by
    simp only [conjugate_apply, hA.parity_height, hB.parity_height]) h₃ h₄
  have p₁ : ∀ m, ϑ (x₂ (d (θ m))) = s • x₂ (d m) := fun m => by
    have := LinearMap.congr_fun h₃ (d m)
    rw [conjugate_apply, hA.parity_d, map_neg, map_neg, LinearMap.smul_apply, neg_one_mul,
      neg_smul, neg_inj] at this
    exact this
  have p₂ : ∀ m, ϑ (z₂ (d (θ m))) = -(s • z₂ (d m)) := fun m => by
    have := LinearMap.congr_fun h₄ (d m)
    rw [conjugate_apply, hA.parity_d, map_neg, map_neg, LinearMap.smul_apply, one_mul] at this
    rw [← this, neg_neg]
  have p₃ : ∀ m, ξ (z₂ (δ (χ m))) = z₂ (δ m) := fun m => by
    have := LinearMap.congr_fun k₄ (δ m)
    rw [conjugate_apply, hA.height_δ, map_neg, map_neg, LinearMap.smul_apply, neg_one_mul,
      neg_smul, one_smul, neg_inj] at this
    exact this
  refine ⟨x₂, z₂, fun m => ?_, fun m => ?_⟩
  · have := LinearMap.congr_fun k₂ m
    rw [homDifferential_apply, p₂, LinearMap.zero_apply, ← sub_eq_add_neg, sub_eq_zero] at this
    rw [this, smul_smul, hs, one_smul]
  · have := LinearMap.congr_fun k₁ m
    rw [LinearMap.add_apply, homDifferential_apply, homDifferential_apply, p₁, p₃] at this
    exact this

end hom

end IsComplex

section diagonal

open IsComplex

variable {S R M N : Type} [CommRing S] [CommRing R] [Algebra S R] [AddCommGroup M] [Module R M]
  [Module S M] [IsScalarTower S R M] [AddCommGroup N] [Module S N] {d δ θ χ : M →ₗ[R] M}
  {e ε ϑ ξ : N →ₗ[S] N} {u : M →ₗ[R] R ⊗[S] M} {σ τ : ℤ}

/-- The diagonal is a cycle of factorizations. -/
theorem IsDiagonal.homDifferential_eq_zero (hu : IsDiagonal σ d u) (hA : IsComplex d δ θ χ)
    (hθ : ∀ m, inner S θ (u m) = σ • u (θ m)) :
    homDifferential d θ (inner S d) (inner S θ) u = 0 := LinearMap.ext fun m => by
  rw [homDifferential_apply, hθ, hA.parity_d, hA.parity_parity, map_neg, hu.apply_d, smul_neg,
    smul_smul, hu.sign, one_smul, add_neg_cancel, LinearMap.zero_apply]

/-- The differential of the complex takes the diagonal to a boundary of factorizations. -/
theorem IsDiagonal.exists_homDifferential_eq (hu : IsDiagonal σ d u) (hA : IsComplex d δ θ χ)
    {h : R} (hh : h + h = 1) (hθ : ∀ m, inner S θ (u m) = σ • u (θ m))
    (hχ : ∀ m, inner S χ (u m) = u (χ m)) :
    ∃ x, homDifferential d θ (inner S d) (inner S θ) x =
      homDifferential δ χ (inner S δ) (inner S χ) u := by
  obtain ⟨k, hk⟩ := hu.isNull_comm δ hA.δ_d
  have hB : IsComplex (inner S d) (inner S δ) (inner S θ) (inner S χ) :=
    IsComplex.baseChange (T := S) (d := d.restrictScalars S) (δ := δ.restrictScalars S)
      (θ := θ.restrictScalars S) (χ := χ.restrictScalars S)
      ⟨hA.1, hA.2, hA.3, hA.4, hA.5, hA.6, hA.7, hA.8⟩ R
  have e₁ : ∀ m, homDifferential δ χ (inner S δ) (inner S χ) u m =
      inner S d (k m) + σ • k (d m) := fun m => by
    rw [← hk, homDifferential_apply, hχ, hA.height_δ, hA.height_height, map_neg, ← sub_eq_add_neg]
    rfl
  have e₂ : ∀ m, inner S θ (inner S δ (u (θ m)) - u (δ (θ m))) =
      σ • (inner S δ (u m) - u (δ m)) := fun m => by
    rw [map_sub, hB.parity_δ, hθ, hθ, hA.parity_parity, hA.parity_δ, hA.parity_parity, map_zsmul,
      smul_sub]
  refine ⟨h • (k - σ • conjugate θ (inner S θ) k), LinearMap.ext fun m => ?_⟩
  have e₃ := e₂ m
  have hk' : ∀ m, inner S δ (u m) - u (δ m) = inner S d (k m) + σ • k (d m) := hk
  rw [hk', hk', map_add, map_zsmul, hB.parity_d] at e₃
  have e₄ := congrArg (σ • ·) e₃
  rw [smul_smul σ σ (_ + _), hu.sign, one_smul, smul_add, smul_smul σ σ, hu.sign, one_smul,
    smul_neg] at e₄
  rw [e₁]
  simp only [homDifferential_apply, LinearMap.smul_apply, LinearMap.sub_apply, conjugate_apply,
    map_smul, map_sub, map_zsmul, hA.parity_d, hA.parity_parity, map_neg, hB.parity_parity]
  calc _ = h • (inner S d (k m) + σ • k (d m) + (-(σ • inner S d (inner S θ (k (θ m)))) +
        inner S θ (k (d (θ m))))) := by rw [smul_neg]; congr 1; abel
    _ = _ := by rw [e₄, smul_add, ← add_smul, hh, one_smul]

/-- A chain map whose composite with the diagonal is a boundary is null-homotopic. -/
theorem IsDiagonal.exists_nullHomotopy (hu : IsDiagonal σ d u) (hA : IsComplex d δ θ χ)
    (hB : IsComplex e ε ϑ ξ) {h : R} (hh : h + h = 1) (hτ : τ * τ = 1)
    (hθ : ∀ m, inner S θ (u m) = σ • u (θ m)) (hχ : ∀ m, inner S χ (u m) = u (χ m))
    {g : M →ₗ[S] N} (hg : ∀ m, g (d m) = τ • e (g m)) (hgθ : ∀ m, ϑ (g m) = τ • g (θ m))
    (hgχ : ∀ m, ξ (g m) = g (χ m)) {x z : M →ₗ[R] R ⊗[S] N}
    (hx : g.baseChange R ∘ₗ u = homDifferential d θ (e.baseChange R) (ϑ.baseChange R) x +
      homDifferential δ χ (ε.baseChange R) (ξ.baseChange R) z)
    (hz : homDifferential d θ (e.baseChange R) (ϑ.baseChange R) z = 0) :
    ∃ η K : M →ₗ[S] N, (∀ m, η (d m) = τ • e (η m)) ∧
      ∀ m, g m = ε (η m) + η (δ m) + (e (K m) + τ • K (d m)) := by
  have hs : (σ * τ) * (σ * τ) = 1 := by rw [mul_mul_mul_comm, hu.sign, hτ, one_mul]
  have k₁ : ∀ z, ϑ.baseChange R (g.baseChange R z) = τ • g.baseChange R (inner S θ z) := fun z => by
    have e : ϑ ∘ₗ g = τ • g ∘ₗ θ.restrictScalars S := LinearMap.ext hgθ
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, e, ← LinearMap.comp_apply,
      ← LinearMap.baseChange_comp]
    have : ∀ f : M →ₗ[S] N, (τ • f).baseChange R = τ • f.baseChange R := fun f =>
      map_zsmul (LinearMap.baseChangeHom S R M N) τ f
    rw [this, LinearMap.smul_apply]
  have k₂ : ∀ z, ξ.baseChange R (g.baseChange R z) = g.baseChange R (inner S χ z) := fun z => by
    have e : ξ ∘ₗ g = g ∘ₗ χ.restrictScalars S := LinearMap.ext hgχ
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, e, ← LinearMap.comp_apply,
      ← LinearMap.baseChange_comp]
  obtain ⟨x', z', h₁, h₂⟩ := exists_eq_of_eq_homDifferential hA (hB.baseChange R) hh hs
    (G := g.baseChange R ∘ₗ u)
    (LinearMap.ext fun m => by
      rw [conjugate_apply, LinearMap.comp_apply, k₁, hθ, hA.parity_parity, map_zsmul, smul_smul,
        mul_comm τ, LinearMap.smul_apply, LinearMap.comp_apply])
    (LinearMap.ext fun m => by
      rw [conjugate_apply, LinearMap.comp_apply, k₂, hχ, hA.height_height, LinearMap.comp_apply])
    hx hz
  obtain ⟨η, h₃, K, hK⟩ := hu.exists_isNull_sub (e := e) (ε := ε) (ν := 1) hτ hA.δ_d hB.δ_d hg h₁
    ⟨x', fun m => by
      rw [LinearMap.sub_apply, h₂, LinearMap.add_apply, LinearMap.smul_apply, one_smul]
      exact add_sub_cancel_right _ _⟩
  refine ⟨η, K, h₃, fun m => ?_⟩
  have := hK m
  rw [LinearMap.sub_apply, sub_eq_iff_eq_add, LinearMap.add_apply, LinearMap.smul_apply,
    one_smul] at this
  rw [this, add_comm]
  rfl

end diagonal

end FurtherTheorems.TangleCobordism
