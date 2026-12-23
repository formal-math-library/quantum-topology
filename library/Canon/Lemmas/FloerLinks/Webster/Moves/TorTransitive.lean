/-
Vanishing of higher Tor against a composite of two bimodules.
-/
import Canon.Lemmas.FloerLinks.Webster.TorAcyclicBimodule

/-!
# Higher Tor against a composite of bimodules

For a right module `M`, a bimodule `X` and a left module `N`: if `M` and `X`, `X` and `N` and
`M ⊗ X` and `N` have no higher `Tor`, then neither have `M` and `X ⊗ N`. This is the mirror image
of `IsTorAcyclic.tensor`.

## Main results

* `FloerLinks.Webster.TorVanishes.of_shortExact_quotient`: a cokernel as second factor.
* `FloerLinks.Webster.IsTorAcyclic.tensor_right`: the vanishing against the composite.
-/

noncomputable section

universe u

open MulOpposite BalancedTensorProduct

namespace FloerLinks.Webster

section ShortExact

variable {A : Type u} [Ring A] {M : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M] {K F N : Type u}
  [AddCommGroup K] [Module A K] [AddCommGroup F] [Module A F] [AddCommGroup N] [Module A N]
  {i : K →ₗ[A] F} {p : F →ₗ[A] N}

/-- If `Tor_1(M, F)` vanishes and `i` stays injective on `M`, then `Tor_1` of `M` and the
cokernel of `i` vanishes. -/
theorem torOneVanishes_of_injective_right (hip : Function.Exact i p) (hp : Function.Surjective p)
    (hinj : Function.Injective (map (LinearMap.id : M →ₗ[Aᵐᵒᵖ] M) i))
    (hF : TorOneVanishes A M F) : TorOneVanishes A M N := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨w, rfl⟩ := map_surjective
    (φ := (LinearMap.id : ↥(syzygy Aᵐᵒᵖ M) →ₗ[Aᵐᵒᵖ] ↥(syzygy Aᵐᵒᵖ M)))
    (fun x => ⟨x, rfl⟩) hp z
  rw [map_map, LinearMap.id_comp, LinearMap.comp_id] at hz
  obtain ⟨y, hy⟩ := (exact_map_right hip hp (map (rightInc A M) LinearMap.id w)).1
    (by rw [map_map, LinearMap.id_comp, LinearMap.comp_id, hz])
  have hy0 : map (cover Aᵐᵒᵖ M) LinearMap.id y = 0 := by
    refine hinj ?_
    have h1 := congrArg (map (cover Aᵐᵒᵖ M) (LinearMap.id : F →ₗ[A] F)) hy
    rw [(exact_map_left (M := syzygy Aᵐᵒᵖ M) (M' := M →₀ Aᵐᵒᵖ) (f := rightInc A M)
      (g := cover Aᵐᵒᵖ M) (exact_rightInc M) (cover_surjective _ M)).apply_apply_eq_zero, map_map,
      LinearMap.id_comp, LinearMap.comp_id] at h1
    rw [map_zero, map_map, LinearMap.comp_id, LinearMap.id_comp, h1]
  obtain ⟨v, rfl⟩ := (exact_map_left (M := syzygy Aᵐᵒᵖ M) (M' := M →₀ Aᵐᵒᵖ) (f := rightInc A M)
      (g := cover Aᵐᵒᵖ M) (exact_rightInc M) (cover_surjective _ M) y).1 hy0
  have hw : map LinearMap.id i v = w := by
    refine hF ?_
    rw [map_map, ← hy, map_map]
    simp
  rw [← hw]
  exact (exact_map_right hip hp).apply_apply_eq_zero v

/-- The cokernel of an injection as second factor keeps the vanishing. -/
theorem TorVanishes.of_shortExact_quotient (hi : Function.Injective i) (hip : Function.Exact i p)
    (hp : Function.Surjective p) {n : ℕ} (hK : TorVanishes A M n K)
    (hF : TorVanishes A M (n + 1) F) : TorVanishes A M (n + 1) N := by
  induction n generalizing M with
  | zero =>
    rw [torVanishes_syzygy_iff] at hF ⊢
    refine torOneVanishes_of_injective_right hip hp (fun x y e => hK ?_) hF
    refine injective_map_of_projective_left hi ?_
    simpa only [map_map, LinearMap.id_comp, LinearMap.comp_id] using
      congrArg (map (rightInc A M) LinearMap.id) e
  | succ n ih =>
    rw [torVanishes_syzygy_iff] at hK hF ⊢
    exact ih hK hF

end ShortExact

variable {A B : Type u} [Ring A] [Ring B] {M : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M]
  {X : Type u} [AddCommGroup X] [Module A X] [Module Bᵐᵒᵖ X] [SMulCommClass A Bᵐᵒᵖ X]
  {N : Type u} [AddCommGroup N] [Module B N]

attribute [local instance] tensorLeftModule tensorRightModule

/-- A bimodule tensored with a free module has the vanishing of the bimodule. -/
theorem torVanishes_tensor_free {ι : Type u} {n : ℕ} (h : TorVanishes A M n X) :
    TorVanishes A M n (BalancedTensorProduct B X (ι →₀ B)) := by
  let s : BalancedTensorProduct B X (ι →₀ B) →ₗ[A] (ι →₀ X) :=
    { toFun := freeRight B X ι
      map_add' := map_add _
      map_smul' := fun a z => DFunLike.congr_fun (addHom_ext
        (φ := (freeRight B X ι).comp (leftAction a))
        (ψ := (DistribSMul.toAddMonoidHom (ι →₀ X) a).comp (freeRight B X ι)) fun x c => by
          induction c using Finsupp.induction_linear with
          | zero => simp
          | add b b' hb hb' => simp_all
          | single j r => simp [freeRight, smul_comm a]) z }
  let r : (ι →₀ X) →ₗ[A] BalancedTensorProduct B X (ι →₀ B) :=
    Finsupp.lsum ℕ fun j =>
      { toFun := fun x => tmulHom B X _ x (Finsupp.single j 1)
        map_add' := fun x y => by simp
        map_smul' := fun a x => rfl }
  refine (h.finsupp_right ι).of_retract_right s r (LinearMap.ext fun z => ?_)
  refine DFunLike.congr_fun (addHom_ext (φ := (r ∘ₗ s).toAddMonoidHom)
    (ψ := AddMonoidHom.id (BalancedTensorProduct B X (ι →₀ B))) fun x c => ?_) z
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add b b' hb hb' => simp_all
  | single j t =>
    simp [r, s, freeRight]
    show tmulHom B X _ (op t • x) (Finsupp.single j 1) = _
    rw [tmulHom_balanced, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- If `M` and `X`, `X` and `N`, and `M ⊗ X` and `N` have no higher `Tor`, then neither have `M`
and `X ⊗ N`. -/
theorem IsTorAcyclic.tensor_right (h₁ : IsTorAcyclic A M X) (hX : IsTorAcyclic B X N)
    (h : IsTorAcyclic B (BalancedTensorProduct A M X) N) :
    IsTorAcyclic A M (BalancedTensorProduct B X N) := by
  intro n
  induction n generalizing N with
  | zero =>
    let i := mapLeftLinear (A := A) (X := X) (N := syzygy B N) (N' := N →₀ B) (leftInc B N)
    let p := mapLeftLinear (A := A) (X := X) (N := N →₀ B) (N' := N) (cover B N)
    have hinj : Function.Injective (map (LinearMap.id : M →ₗ[Aᵐᵒᵖ] M) i) := fun x y e => by
      obtain ⟨x, rfl⟩ := (tensorAssoc A B M X _).surjective x
      obtain ⟨y, rfl⟩ := (tensorAssoc A B M X _).surjective y
      rw [← tensorAssoc_map_right, ← tensorAssoc_map_right] at e
      rw [torOneVanishes_iff_syzygy.1 (h 0) ((tensorAssoc A B M X _).injective e)]
    exact torOneVanishes_of_injective_right (i := i) (p := p)
      (exact_map_right (exact_leftInc N) (cover_surjective B N))
      (map_surjective Function.surjective_id (cover_surjective B N)) hinj
      (torVanishes_tensor_free (h₁ 0))
  | succ n ih =>
    let i := mapLeftLinear (A := A) (X := X) (N := syzygy B N) (N' := N →₀ B) (leftInc B N)
    let p := mapLeftLinear (A := A) (X := X) (N := N →₀ B) (N' := N) (cover B N)
    exact TorVanishes.of_shortExact_quotient (i := i) (p := p)
      (torOneVanishes_iff_syzygy.1 (hX 0))
      (exact_map_right (exact_leftInc N) (cover_surjective B N))
      (map_surjective Function.surjective_id (cover_surjective B N))
      (ih (N := syzygy B N) (fun j => hX (j + 1)) fun j => h (j + 1))
      (torVanishes_tensor_free (h₁ (n + 1)))

end FloerLinks.Webster

end
