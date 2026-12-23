/-
The module induced from a representation of a subalgebra with a complementary subalgebra.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Parabolic
import Canon.Lemmas.Lie.EnvelopingCyclic
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Induced modules

Let a Lie algebra `L` be the sum of complementary subalgebras `u` and `p`, and let `τ` be a
representation of `p` on `X`.  Then `U(u) ⊗ X` carries a representation of `L` in which `u` acts by
multiplication on the left and `p` acts on `1 ⊗ X` by `τ`.

## Main results

* `exists_lieHom_induced`: this representation.
* `exists_hom_of_induced`: its universal property.
* `lTensor_induced`: it is natural in the representation of `p`.
* `isCompl_parabolic`: the parabolic subalgebra of a grading has a complementary subalgebra.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module LieAlgebra LieAlgebra.IsKilling TensorProduct UniversalEnvelopingAlgebra

namespace FurtherTheory.GinzburgKazhdan.Generation

section Induced

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Induction on `U(u) ⊗ X` from the left. -/
theorem induction_tensor {u : LieSubalgebra K L} {X : Type*} [AddCommGroup X] [Module K X]
    {motive : UniversalEnvelopingAlgebra K u ⊗[K] X → Prop}
    (one_tmul : ∀ x, motive (1 ⊗ₜ[K] x)) (add : ∀ a b, motive a → motive b → motive (a + b))
    (ι_smul : ∀ (y : u) a, motive a → motive (ι K y • a))
    (t : UniversalEnvelopingAlgebra K u ⊗[K] X) : motive t := by
  have key (w : UniversalEnvelopingAlgebra K u) : ∀ x, motive (w ⊗ₜ[K] x) := by
    induction w using induction_left with
    | one => exact one_tmul
    | add a b ha hb => exact fun x ↦ by rw [add_tmul]; exact add _ _ (ha x) (hb x)
    | smul c a ha => exact fun x ↦ by rw [smul_tmul]; exact ha (c • x)
    | ι_mul y a ha => exact fun x ↦ ι_smul y _ (ha x)
  induction t using TensorProduct.induction_on with
  | zero => simpa using one_tmul 0
  | add a b ha hb => exact add a b ha hb
  | tmul w x => exact key w x

/-- **Induced modules.** A representation `τ` of a subalgebra with a complementary subalgebra `u`
extends to a representation of the Lie algebra on `U(u) ⊗ X`. -/
theorem exists_lieHom_induced (u p : LieSubalgebra K L) (hc : IsCompl u.toSubmodule p.toSubmodule)
    {X : Type*} [AddCommGroup X] [Module K X] (τ : p →ₗ⁅K⁆ Module.End K X) :
    ∃ ρ : L →ₗ⁅K⁆ Module.End K (UniversalEnvelopingAlgebra K u ⊗[K] X),
      (∀ (y : u) w x, ρ (y : L) (w ⊗ₜ[K] x) = (UniversalEnvelopingAlgebra.ι K y * w) ⊗ₜ[K] x) ∧
      ∀ (z : p) x, ρ (z : L) ((1 : UniversalEnvelopingAlgebra K u) ⊗ₜ[K] x) = 1 ⊗ₜ[K] τ z x := by
  let U := UniversalEnvelopingAlgebra K u
  let M := U ⊗[K] X
  let pu : L →ₗ[K] u := u.toSubmodule.projectionOnto p.toSubmodule hc
  let pp : L →ₗ[K] p := p.toSubmodule.projectionOnto u.toSubmodule hc.symm
  let φ₀ : X →ₗ[K] L →ₗ[K] M :=
    (TensorProduct.mk K U X ∘ₗ (ι K).toLinearMap ∘ₗ pu).flip +
      (TensorProduct.mk K U X 1).compRight K ∘ₗ (τ.toLinearMap ∘ₗ pp).flip
  have hφ₀ (x z) : φ₀ x z = ι K (pu z) ⊗ₜ x + 1 ⊗ₜ τ (pp z) x := rfl
  let T₀ : u →ₗ[K] Module.End K (L →ₗ[K] M) :=
    { toFun := fun y ↦ (Algebra.lsmul K K M (ι K y)).compRight K -
        (LieAlgebra.ad K L (y : L)).lcomp K M
      map_add' := fun y y' ↦ LinearMap.ext₂ fun φ z ↦ by
        change ι K (y + y') • φ z - φ ⁅(y : L) + y', z⁆ =
          ι K y • φ z - φ ⁅(y : L), z⁆ + (ι K y' • φ z - φ ⁅(y' : L), z⁆)
        rw [map_add, add_smul, add_lie, map_add]
        abel
      map_smul' := fun c y ↦ LinearMap.ext₂ fun φ z ↦ by
        change ι K (c • y) • φ z - φ ⁅c • (y : L), z⁆ = c • (ι K y • φ z - φ ⁅(y : L), z⁆)
        rw [map_smul, smul_assoc, smul_lie, map_smul, smul_sub] }
  have hT₀ (y : u) (φ : L →ₗ[K] M) (z : L) : T₀ y φ z = ι K y • φ z - φ ⁅(y : L), z⁆ := rfl
  let T : u →ₗ⁅K⁆ Module.End K (L →ₗ[K] M) :=
    { T₀ with
      map_lie' := fun {x y} ↦ LinearMap.ext₂ fun φ z ↦ by
        have h (t : M) : ι K ⁅x, y⁆ • t = ι K x • ι K y • t - ι K y • ι K x • t := by
          rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, sub_smul, mul_smul, mul_smul]
        change T₀ ⁅x, y⁆ φ z = T₀ x (T₀ y φ) z - T₀ y (T₀ x φ) z
        simp only [hT₀]
        rw [h, LieSubalgebra.coe_bracket, lie_lie, map_sub, smul_sub, smul_sub]
        abel }
  let act : L →ₗ[K] Module.End K M :=
    (TensorProduct.lift (LinearMap.flip (LinearMap.flip (lift K T).toLinearMap ∘ₗ φ₀))).flip
  have hact (z : L) (w : U) (x : X) : act z (w ⊗ₜ x) = lift K T w (φ₀ x) z := rfl
  have hone (z : L) (x : X) : act z (1 ⊗ₜ x) = φ₀ x z := by rw [hact, map_one]; rfl
  have hstep (y : u) (z : L) (t : M) :
      act z (ι K y • t) = ι K y • act z t - act ⁅(y : L), z⁆ t := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero, sub_zero]
    | add s t hs ht => rw [smul_add, map_add, map_add, map_add, hs, ht, smul_add]; abel
    | tmul w x =>
      rw [smul_tmul', smul_eq_mul, hact, map_mul, lift_ι_apply]
      rfl
  have hpu (y : u) : pu (y : L) = y := Submodule.projectionOnto_apply_left hc y
  have hpu' (z : p) : pu (z : L) = 0 := Submodule.projectionOnto_apply_of_mem_right hc z.2
  have hpp (z : p) : pp (z : L) = z := Submodule.projectionOnto_apply_left hc.symm z
  have hpp' (y : u) : pp (y : L) = 0 := Submodule.projectionOnto_apply_of_mem_right hc.symm y.2
  have hu (y : u) (t : M) : act (y : L) t = ι K y • t := by
    induction t using induction_tensor generalizing y with
    | one_tmul x =>
      rw [hone, hφ₀, hpu, hpp', map_zero, LinearMap.zero_apply, tmul_zero, add_zero, smul_tmul',
        smul_eq_mul, mul_one]
    | add a b ha hb => rw [map_add, ha, hb, smul_add]
    | ι_smul w a ha =>
      rw [hstep, ha, ← LieSubalgebra.coe_bracket, ha, LieHom.map_lie,
        LieRing.of_associative_ring_bracket, sub_smul, mul_smul, mul_smul, sub_sub_cancel]
  have hp (z : p) (x : X) : act (z : L) (1 ⊗ₜ x) = 1 ⊗ₜ τ z x := by
    rw [hone, hφ₀, hpu', hpp, map_zero, zero_tmul, zero_add]
  have key (t : M) (z w : L) : act ⁅z, w⁆ t = act z (act w t) - act w (act z t) := by
    induction t using induction_tensor generalizing z w with
    | one_tmul x =>
      have h1 {y : L} (hy : y ∈ u) (w : L) : act ⁅y, w⁆ (1 ⊗ₜ x) =
          act y (act w (1 ⊗ₜ x)) - act w (act y (1 ⊗ₜ x)) := by
        rw [hu ⟨y, hy⟩, hu ⟨y, hy⟩, hstep, sub_sub_cancel]
      have h2 {z w : L} (hz : z ∈ p) (hw : w ∈ p) : act ⁅z, w⁆ (1 ⊗ₜ x) =
          act z (act w (1 ⊗ₜ x)) - act w (act z (1 ⊗ₜ x)) := by
        rw [hp ⟨z, hz⟩, hp ⟨w, hw⟩, hp ⟨z, hz⟩, hp ⟨w, hw⟩, ← tmul_sub]
        refine (hp ⁅(⟨z, hz⟩ : p), ⟨w, hw⟩⁆ x).trans ?_
        rw [LieHom.map_lie]
        rfl
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.1
        (hc.sup_eq_top ▸ Submodule.mem_top : z ∈ u.toSubmodule ⊔ p.toSubmodule)
      obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.1
        (hc.sup_eq_top ▸ Submodule.mem_top : w ∈ u.toSubmodule ⊔ p.toSubmodule)
      have h3 := h1 hw₁ z₂
      rw [← lie_skew, map_neg, LinearMap.neg_apply] at h3
      simp only [add_lie, lie_add, map_add, LinearMap.add_apply]
      linear_combination (norm := abel) h1 hz₁ w₁ + h1 hz₁ w₂ - h3 + h2 hz₂ hw₂
    | add a b ha hb => simp only [map_add, ha, hb]; abel
    | ι_smul y a ha =>
      rw [hstep, hstep, hstep, map_sub, map_sub, hstep, hstep, leibniz_lie, map_add,
        LinearMap.add_apply, ha z w, ha ⁅(y : L), z⁆ w, ha z ⁅(y : L), w⁆, smul_sub]
      abel
  refine ⟨{ act with map_lie' := fun {z w} ↦ LinearMap.ext fun t ↦ key t z w }, fun y w x ↦ ?_, hp⟩
  exact (hu y _).trans (smul_tmul' _ _ _)

variable {u p : LieSubalgebra K L} {X Y : Type*} [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] {τ : p →ₗ⁅K⁆ Module.End K X} {σ : p →ₗ⁅K⁆ Module.End K Y}
  {ρ : L →ₗ⁅K⁆ Module.End K (UniversalEnvelopingAlgebra K u ⊗[K] X)}
  {ρ' : L →ₗ⁅K⁆ Module.End K (UniversalEnvelopingAlgebra K u ⊗[K] Y)}

/-- The subalgebra `u` acts by multiplication on the left. -/
theorem induced_apply
    (hρ : ∀ (y : u) w x, ρ (y : L) (w ⊗ₜ[K] x) = (UniversalEnvelopingAlgebra.ι K y * w) ⊗ₜ[K] x)
    (y : u) (t : UniversalEnvelopingAlgebra K u ⊗[K] X) : ρ (y : L) t = ι K y • t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero]
  | add s t hs ht => rw [map_add, hs, ht, smul_add]
  | tmul w x => rw [hρ, smul_tmul', smul_eq_mul]

/-- A linear map that commutes with `u` everywhere and with `p` on the copy of `X` commutes with the
Lie algebra. -/
theorem map_induced (hc : IsCompl u.toSubmodule p.toSubmodule)
    (hρ : ∀ (y : u) w x, ρ (y : L) (w ⊗ₜ[K] x) = (UniversalEnvelopingAlgebra.ι K y * w) ⊗ₜ[K] x)
    {A : Type*} [AddCommGroup A] [Module K A] {R : L →ₗ⁅K⁆ Module.End K A}
    {Φ : UniversalEnvelopingAlgebra K u ⊗[K] X →ₗ[K] A}
    (hu : ∀ (y : u) t, Φ (ι K y • t) = R (y : L) (Φ t))
    (hp : ∀ (z : p) x, Φ (ρ (z : L) (1 ⊗ₜ[K] x)) = R (z : L) (Φ (1 ⊗ₜ[K] x))) (y : L)
    (t : UniversalEnvelopingAlgebra K u ⊗[K] X) : Φ (ρ y t) = R y (Φ t) := by
  induction t using induction_tensor generalizing y with
  | one_tmul x =>
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1
      (hc.sup_eq_top ▸ Submodule.mem_top : y ∈ u.toSubmodule ⊔ p.toSubmodule)
    have h := hu ⟨y, hy⟩ (1 ⊗ₜ x)
    rw [← induced_apply hρ] at h
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, h, hp ⟨z, hz⟩]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | ι_smul w a ha =>
    have h1 : ρ y (ρ (w : L) a) = ρ (w : L) (ρ y a) + ρ ⁅y, (w : L)⁆ a := by
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
      simp
    have h2 : R y (R (w : L) (Φ a)) = R (w : L) (R y (Φ a)) + R ⁅y, (w : L)⁆ (Φ a) := by
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
      simp
    rw [← induced_apply hρ, h1, map_add, ha, induced_apply hρ, hu, ha, induced_apply hρ, hu, h2]

/-- **The universal property of an induced module.** -/
theorem exists_hom_of_induced (hc : IsCompl u.toSubmodule p.toSubmodule)
    (hρ : ∀ (y : u) w x, ρ (y : L) (w ⊗ₜ[K] x) = (UniversalEnvelopingAlgebra.ι K y * w) ⊗ₜ[K] x)
    (hτ : ∀ (z : p) x, ρ (z : L) ((1 : UniversalEnvelopingAlgebra K u) ⊗ₜ[K] x) = 1 ⊗ₜ[K] τ z x)
    {A : Type*} [AddCommGroup A] [Module K A] {R : L →ₗ⁅K⁆ Module.End K A}
    (φ : X →ₗ[K] A) (hφ : ∀ (z : p) x, R (z : L) (φ x) = φ (τ z x)) :
    ∃ Φ : UniversalEnvelopingAlgebra K u ⊗[K] X →ₗ[K] A,
      (∀ y t, Φ (ρ y t) = R y (Φ t)) ∧ ∀ x, Φ (1 ⊗ₜ[K] x) = φ x := by
  let Ψ := UniversalEnvelopingAlgebra.lift K (R.comp u.incl)
  let Φ : UniversalEnvelopingAlgebra K u ⊗[K] X →ₗ[K] A :=
    TensorProduct.lift (LinearMap.flip (LinearMap.flip Ψ.toLinearMap ∘ₗ φ))
  have hΦ (w x) : Φ (w ⊗ₜ x) = Ψ w (φ x) := rfl
  have h1 (x) : Φ (1 ⊗ₜ x) = φ x := by rw [hΦ, map_one, Module.End.one_apply]
  refine ⟨Φ, map_induced hc hρ (fun y t ↦ ?_) fun z x ↦ by rw [hτ, h1, h1, hφ], h1⟩
  induction t using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | add s t hs ht => rw [smul_add, map_add, hs, ht, map_add, map_add]
  | tmul w x =>
    rw [smul_tmul', smul_eq_mul, hΦ, map_mul, lift_ι_apply]
    rfl

/-- The copy of `X` generates the induced module. -/
theorem eq_top_of_forall_one_tmul_mem
    (hρ : ∀ (y : u) w x, ρ (y : L) (w ⊗ₜ[K] x) = (UniversalEnvelopingAlgebra.ι K y * w) ⊗ₜ[K] x)
    (N : Submodule K (UniversalEnvelopingAlgebra K u ⊗[K] X)) (hN : ∀ y, ∀ t ∈ N, ρ y t ∈ N)
    (hX : ∀ x, (1 : UniversalEnvelopingAlgebra K u) ⊗ₜ[K] x ∈ N) : N = ⊤ :=
  Submodule.eq_top_iff'.2 fun t ↦ induction_tensor hX (fun _ _ ↦ add_mem)
    (fun y a ha ↦ induced_apply hρ y a ▸ hN y a ha) t

/-- **The induced module is natural** in the representation of the subalgebra. -/
theorem lTensor_induced (hc : IsCompl u.toSubmodule p.toSubmodule)
    (hρ : ∀ (y : u) w x, ρ (y : L) (w ⊗ₜ[K] x) = (UniversalEnvelopingAlgebra.ι K y * w) ⊗ₜ[K] x)
    (hτ : ∀ (z : p) x, ρ (z : L) ((1 : UniversalEnvelopingAlgebra K u) ⊗ₜ[K] x) = 1 ⊗ₜ[K] τ z x)
    (hρ' : ∀ (y : u) w x, ρ' (y : L) (w ⊗ₜ[K] x) = (UniversalEnvelopingAlgebra.ι K y * w) ⊗ₜ[K] x)
    (hσ : ∀ (z : p) x, ρ' (z : L) ((1 : UniversalEnvelopingAlgebra K u) ⊗ₜ[K] x) = 1 ⊗ₜ[K] σ z x)
    (d : X →ₗ[K] Y) (hd : ∀ z x, d (τ z x) = σ z (d x)) (y : L)
    (t : UniversalEnvelopingAlgebra K u ⊗[K] X) :
    d.lTensor (UniversalEnvelopingAlgebra K u) (ρ y t) =
      ρ' y (d.lTensor (UniversalEnvelopingAlgebra K u) t) := by
  refine map_induced hc hρ (fun y t ↦ ?_) (fun z x ↦ ?_) y t
  · rw [induced_apply hρ']
    induction t using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | add s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add]
    | tmul w x => rfl
  · rw [hτ, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, hd, hσ]

end Induced

/-- **The parabolic subalgebra of a grading** has the part of negative degree as a complement. -/
theorem isCompl_parabolic {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
    [IsTriangularizable K H L] (b : (rootSystem H).Base) {θ : H}
    (hθ : ∀ i ∈ b.support, ∃ n : ℤ, (rootSystem H).root i θ = n) :
    IsCompl (oppositeRadical (K := K) (θ : L)).toSubmodule
      (parabolic (K := K) (θ : L)).toSubmodule := by
  have hint (α : H.root) : ∃ n : ℤ, (rootSystem H).root α θ = n := by
    obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int α
    choose! n hn using hθ
    refine ⟨∑ i ∈ b.support, f i * n i, ?_⟩
    rw [hf, LinearMap.sum_apply, Int.cast_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [LinearMap.smul_apply, hn i hi, zsmul_eq_mul, Int.cast_mul]
  have hind := (End.eigenspaces_iSupIndep (ad K L (θ : L))).comp Int.cast_injective
  refine ⟨hind.disjoint_biSup_biSup (Set.disjoint_left.2 fun n (hn : n < 0) (hn' : 0 ≤ n) ↦
    not_lt.2 hn' hn), codisjoint_iff_le_sup.2 ?_⟩
  have hmem {n : ℤ} {x : L} (hx : ⁅(θ : L), x⁆ = (n : K) • x) :
      x ∈ (oppositeRadical (K := K) (θ : L)).toSubmodule ⊔
        (parabolic (K := K) (θ : L)).toSubmodule := by
    have hx' : x ∈ (ad K L (θ : L)).eigenspace ((n : ℤ) : K) := End.mem_eigenspace_iff.2 hx
    rcases lt_or_ge n 0 with hn | hn
    · exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn hx'))
    · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn hx'))
  have htop := congrArg LieSubmodule.toSubmodule
    (cartan_sup_iSup_rootSpace_eq_top (K := K) (L := L) (H := H))
  rw [LieSubmodule.top_toSubmodule, LieSubmodule.sup_toSubmodule] at htop
  rw [← htop]
  refine sup_le (fun x hx ↦ hmem (n := 0) ?_) ?_
  · have h : ⁅θ, (⟨x, hx⟩ : H)⁆ = 0 := LieModule.IsTrivial.trivial _ _
    rw [Int.cast_zero, zero_smul]
    exact congrArg Subtype.val h
  · rw [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun α ↦ ?_
    rw [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun hα x hx ↦ ?_
    obtain ⟨n, hn⟩ := hint ⟨α, Finset.mem_filter.2 ⟨Finset.mem_univ _, hα⟩⟩
    exact hmem (n := n) ((lie_eq_smul_of_mem_rootSpace hx θ).trans (congrArg (· • x) hn))

end FurtherTheory.GinzburgKazhdan.Generation
