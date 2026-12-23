import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Module.Projective

/-!
# The cohomology of a cone from kernels and cokernels

Let `δ`, `δ'` be a map from a two-term complex `D : A → A'` of vector spaces to another
`D' : B → B'`, inducing `ℓ` on the kernels and `ℓ'` on the cokernels.  The cone
`A → B × A' → B'` has the kernel of `ℓ`, the sum of the cokernel of `ℓ` and the kernel of `ℓ'`,
and the cokernel of `ℓ'` as its cohomology.

## Main results

* `LanglandsSpectral.nonempty_cone_cohomology_of_legs`.
-/

namespace LanglandsSpectral

variable {R A A' B B' P N Q M : Type*} [Field R] [AddCommGroup A] [Module R A] [AddCommGroup A']
  [Module R A'] [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B'] [AddCommGroup P]
  [Module R P] [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q] [AddCommGroup M]
  [Module R M]

/-- An extension of vector spaces is their product. -/
theorem nonempty_equiv_prod_of_exact {Z : Type*} [AddCommGroup Z] [Module R Z] (i : N →ₗ[R] Z)
    (p : Z →ₗ[R] M) (hi : Function.Injective i) (hp : Function.Surjective p)
    (h : LinearMap.range i = LinearMap.ker p) : Nonempty ((N × M) ≃ₗ[R] Z) := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective p (LinearMap.range_eq_top.2 hp)
  have hps : ∀ m, p (s m) = m := fun m => LinearMap.congr_fun hs m
  have hpi : ∀ n, p (i n) = 0 := fun n => LinearMap.mem_ker.1 (h.le ⟨n, rfl⟩)
  refine ⟨LinearEquiv.ofBijective (i.coprod s) ⟨?_, fun z => ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).2 fun ⟨n, m⟩ hnm => ?_
    simp only [LinearMap.coprod_apply] at hnm
    have hm : m = 0 := by simpa [hps, hpi] using congrArg p hnm
    subst hm
    rw [map_zero, add_zero, map_eq_zero_iff i hi] at hnm
    rw [hnm]
    rfl
  · obtain ⟨n, hn⟩ := h.ge (LinearMap.mem_ker.2 (show p (z - s (p z)) = 0 by simp [hps]))
    exact ⟨(n, p z), by simp [LinearMap.coprod_apply, hn]⟩

variable {D : A →ₗ[R] A'} {D' : B →ₗ[R] B'} {δ : A →ₗ[R] B} {δ' : A' →ₗ[R] B'}

/-- **The cohomology of the cone of a map of two-term complexes of vector spaces**, from
descriptions of the kernels and cokernels. -/
theorem nonempty_cone_cohomology_of_legs (hc : D' ∘ₗ δ = δ' ∘ₗ D) {ι : P →ₗ[R] A}
    (hι : Function.Injective ι) (hιr : LinearMap.range ι = LinearMap.ker D) {ι' : N →ₗ[R] B}
    (hι' : Function.Injective ι') (hι'r : LinearMap.range ι' = LinearMap.ker D')
    {π : A' →ₗ[R] Q} (hπ : Function.Surjective π) (hπk : LinearMap.ker π = LinearMap.range D)
    {π' : B' →ₗ[R] M} (hπ' : Function.Surjective π') (hπ'k : LinearMap.ker π' = LinearMap.range D')
    {ℓ : P →ₗ[R] N} (hℓ : δ ∘ₗ ι = ι' ∘ₗ ℓ) {ℓ' : Q →ₗ[R] M} (hℓ' : ℓ' ∘ₗ π = π' ∘ₗ δ') :
    Nonempty (LinearMap.ker (δ.prod D) ≃ₗ[R] LinearMap.ker ℓ) ∧
      Nonempty ((LinearMap.ker (D'.coprod (-δ')) ⧸
          (LinearMap.range (δ.prod D)).comap (LinearMap.ker (D'.coprod (-δ'))).subtype) ≃ₗ[R]
        (N ⧸ LinearMap.range ℓ) × LinearMap.ker ℓ') ∧
      Nonempty ((B' ⧸ LinearMap.range (D'.coprod (-δ'))) ≃ₗ[R] M ⧸ LinearMap.range ℓ') := by
  have hDι : ∀ x, D (ι x) = 0 := fun x => LinearMap.mem_ker.1 (hιr.le ⟨x, rfl⟩)
  have hD'ι : ∀ x, D' (ι' x) = 0 := fun x => LinearMap.mem_ker.1 (hι'r.le ⟨x, rfl⟩)
  have hπD : ∀ x, π (D x) = 0 := fun x => LinearMap.mem_ker.1 (hπk.ge ⟨x, rfl⟩)
  have hπD' : ∀ x, π' (D' x) = 0 := fun x => LinearMap.mem_ker.1 (hπ'k.ge ⟨x, rfl⟩)
  have hl : ∀ x, δ (ι x) = ι' (ℓ x) := LinearMap.congr_fun hℓ
  have hl' : ∀ x, ℓ' (π x) = π' (δ' x) := LinearMap.congr_fun hℓ'
  have hc' : ∀ x, D' (δ x) = δ' (D x) := LinearMap.congr_fun hc
  refine ⟨?_, ?_, ?_⟩
  · let f : LinearMap.ker ℓ →ₗ[R] LinearMap.ker (δ.prod D) :=
      (ι ∘ₗ (LinearMap.ker ℓ).subtype).codRestrict _ fun x => by
        simp [LinearMap.mem_ker.1 x.2, hDι, hl]
    refine ⟨(LinearEquiv.ofBijective f ⟨fun x y h => Subtype.ext (hι (congrArg Subtype.val h)),
      fun x => ?_⟩).symm⟩
    obtain ⟨hx₁, hx₂⟩ : δ x.1 = 0 ∧ D x.1 = 0 := Prod.mk.inj (LinearMap.mem_ker.1 x.2)
    obtain ⟨y, hy⟩ := hιr.ge (LinearMap.mem_ker.2 hx₂)
    exact ⟨⟨y, LinearMap.mem_ker.2 (hι' (by rw [map_zero, ← hl, hy, hx₁]))⟩, Subtype.ext hy⟩
  · let Z := LinearMap.ker (D'.coprod (-δ'))
    let S : Submodule R Z := (LinearMap.range (δ.prod D)).comap Z.subtype
    have hZ : ∀ z : Z, D' z.1.1 = δ' z.1.2 := fun z =>
      sub_eq_zero.1 ((sub_eq_add_neg _ _).trans (LinearMap.mem_ker.1 z.2))
    let i : N →ₗ[R] Z ⧸ S := S.mkQ ∘ₗ
      ((LinearMap.inl R B A' ∘ₗ ι').codRestrict Z fun x => by simp [Z, hD'ι])
    let p₀ : Z →ₗ[R] LinearMap.ker ℓ' := (π ∘ₗ LinearMap.snd R B A' ∘ₗ Z.subtype).codRestrict _
      fun z => by simp [hl', ← hZ, hπD']
    have hp₀ : S ≤ LinearMap.ker p₀ := fun z ⟨a, ha⟩ => Subtype.ext (by
      change π z.1.2 = 0
      rw [← show D a = z.1.2 from congrArg Prod.snd ha, hπD])
    let p : Z ⧸ S →ₗ[R] LinearMap.ker ℓ' := S.liftQ p₀ hp₀
    have hi : LinearMap.ker i = LinearMap.range ℓ := by
      refine le_antisymm (fun x hx => ?_) ?_
      · obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero S).1 (LinearMap.mem_ker.1 hx)
        obtain ⟨ha₁, ha₂⟩ : δ a = ι' x ∧ D a = 0 := Prod.mk.inj ha
        obtain ⟨y, rfl⟩ := hιr.ge (LinearMap.mem_ker.2 ha₂)
        exact ⟨y, hι' (by rw [← hl, ha₁])⟩
      · rintro _ ⟨y, rfl⟩
        exact LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero S).2
          ⟨ι y, Prod.ext (hl y) (hDι y)⟩)
    have hip : LinearMap.range i = LinearMap.ker p := by
      refine le_antisymm ?_ fun z hz => ?_
      · rintro _ ⟨x, rfl⟩
        exact LinearMap.mem_ker.2 (Subtype.ext (map_zero π))
      · obtain ⟨⟨⟨b, a⟩, hba⟩, rfl⟩ := Submodule.Quotient.mk_surjective S z
        obtain ⟨a₀, ha₀⟩ : a ∈ LinearMap.range D :=
          hπk.le (congrArg Subtype.val (LinearMap.mem_ker.1 hz))
        obtain ⟨x, hx⟩ := hι'r.ge (LinearMap.mem_ker.2 (show D' (b - δ a₀) = 0 by
          rw [map_sub, hc', ha₀, sub_eq_zero]; exact hZ ⟨(b, a), hba⟩))
        refine ⟨x, (Submodule.Quotient.eq S).2 ⟨-a₀, ?_⟩⟩
        refine Prod.ext ?_ ?_
        · change δ (-a₀) = ι' x - b
          rw [hx, map_neg]
          abel
        · change D (-a₀) = (0 : A') - a
          rw [map_neg, ha₀, zero_sub]
    have hp : Function.Surjective p := fun ⟨q, hq⟩ => by
      obtain ⟨a, rfl⟩ := hπ q
      obtain ⟨b, hb⟩ := hπ'k.le (LinearMap.mem_ker.2
        ((hl' a).symm.trans (LinearMap.mem_ker.1 hq)))
      exact ⟨S.mkQ ⟨(b, a), by simp [Z, hb]⟩, Subtype.ext rfl⟩
    let j := (LinearMap.range ℓ).liftQ i hi.ge
    obtain ⟨e⟩ := nonempty_equiv_prod_of_exact j p
      (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ hi.le)) hp
      (by rw [Submodule.range_liftQ, hip])
    exact ⟨e.symm⟩
  · let f : B' →ₗ[R] M ⧸ LinearMap.range ℓ' := (LinearMap.range ℓ').mkQ ∘ₗ π'
    have hf : LinearMap.ker f = LinearMap.range (D'.coprod (-δ')) := by
      refine le_antisymm (fun y hy => ?_) ?_
      · obtain ⟨q, hq⟩ := (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 hy)
        obtain ⟨a, rfl⟩ := hπ q
        obtain ⟨b, hb⟩ := hπ'k.le (LinearMap.mem_ker.2 (show π' (y - δ' a) = 0 by
          rw [map_sub, ← hl', hq, sub_self]))
        exact ⟨(b, -a), by simp [hb]⟩
      · rintro _ ⟨⟨b, a⟩, rfl⟩
        refine LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2 ⟨π (-a), ?_⟩)
        simp [hl', hπD']
    exact ⟨(Submodule.quotEquivOfEq _ _ hf.symm).trans
      (f.quotKerEquivOfSurjective ((LinearMap.range ℓ').mkQ_surjective.comp hπ'))⟩

end LanglandsSpectral
