/-
Vanishing of higher Tor over rings that need not commute.
-/
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferTorTensor
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Vanishing of higher Tor

For a right module `M` and a left module `N` over a ring `A`, `TorVanishes A M n N` says that
`Tor_{n + 1}(M, N)` vanishes: for `n = 0` the relations of the free cover of `M` stay injective
after tensoring with `N`, and then by dimension shifting along the free covers of `N`. Any
projective presentation of either module gives the same.

## Main results

* `FloerLinks.Webster.torVanishes_succ_iff_left`,
  `FloerLinks.Webster.torVanishes_succ_iff_right`: dimension shifting along any presentation.
* `FloerLinks.Webster.TorVanishes.of_shortExact_left`,
  `FloerLinks.Webster.TorVanishes.of_shortExact_right`: short exact sequences in the first
  variable.
-/

noncomputable section

universe u

open MulOpposite BalancedTensorProduct

namespace FloerLinks.Webster

section Syzygy

variable (R : Type u) [Ring R] (N : Type u) [AddCommGroup N] [Module R N]

/-- The free module on the elements of a module, onto the module. -/
abbrev cover : (N →₀ R) →ₗ[R] N := Finsupp.linearCombination R (id : N → N)

/-- The relations of the free cover of a module. -/
abbrev syzygy : Submodule R (N →₀ R) := LinearMap.ker (cover R N)

theorem cover_surjective : Function.Surjective (cover R N) := fun x =>
  ⟨Finsupp.single x 1, by simp⟩

theorem exact_subtype_cover : Function.Exact (syzygy R N).subtype (cover R N) :=
  LinearMap.exact_subtype_ker_map _

end Syzygy

variable (A : Type u) [Ring A] (M : Type u) [AddCommGroup M] [Module Aᵐᵒᵖ M]

/-- The inclusion of the relations of the free cover of a right module. -/
def rightInc : ↥(syzygy Aᵐᵒᵖ M) →ₗ[Aᵐᵒᵖ] (M →₀ Aᵐᵒᵖ) := (syzygy Aᵐᵒᵖ M).subtype

/-- The inclusion of the relations of the free cover of a left module. -/
def leftInc (N : Type u) [AddCommGroup N] [Module A N] : ↥(syzygy A N) →ₗ[A] (N →₀ A) :=
  (syzygy A N).subtype

/-- `Tor_1(M, N)` vanishes: the relations of the free cover of `M` stay injective after tensoring
with `N`. -/
def TorOneVanishes (N : Type u) [AddCommGroup N] [Module A N] : Prop :=
  Function.Injective
    (map (M := syzygy Aᵐᵒᵖ M) (M' := M →₀ Aᵐᵒᵖ) (rightInc A M) (LinearMap.id : N →ₗ[A] N))

/-- `Tor_{n + 1}(M, N)` vanishes, by dimension shifting along the free covers of `N`. -/
def TorVanishes : ℕ → ∀ (N : Type u) [AddCommGroup N] [Module A N], Prop
  | 0, N, _, _ => TorOneVanishes A M N
  | n + 1, N, _, _ => TorVanishes n (syzygy A N)

/-- All higher `Tor` of `M` and `N` vanish. -/
def IsTorAcyclic (N : Type u) [AddCommGroup N] [Module A N] : Prop :=
  ∀ n, TorVanishes A M n N

variable {A M} {M' M'' : Type u} [AddCommGroup M'] [Module Aᵐᵒᵖ M'] [AddCommGroup M'']
  [Module Aᵐᵒᵖ M''] {N N' N'' : Type u} [AddCommGroup N] [Module A N] [AddCommGroup N']
  [Module A N'] [AddCommGroup N''] [Module A N'']

theorem rightInc_injective (M : Type u) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    Function.Injective (rightInc A M) := Subtype.val_injective

theorem leftInc_injective (N : Type u) [AddCommGroup N] [Module A N] :
    Function.Injective (leftInc A N) := Subtype.val_injective

theorem exact_rightInc (M : Type u) [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    Function.Exact (rightInc A M) (cover Aᵐᵒᵖ M) := exact_subtype_cover _ M

theorem exact_leftInc (N : Type u) [AddCommGroup N] [Module A N] :
    Function.Exact (leftInc A N) (cover A N) := exact_subtype_cover A N

theorem torVanishes_zero : TorVanishes A M 0 N ↔ TorOneVanishes A M N := Iff.rfl

theorem torVanishes_succ {n : ℕ} : TorVanishes A M (n + 1) N ↔ TorVanishes A M n (syzygy A N) :=
  Iff.rfl

/-- Tensoring a projective right module keeps injective maps. -/
theorem injective_map_of_projective_left [Module.Projective Aᵐᵒᵖ M] {g : N →ₗ[A] N'}
    (hg : Function.Injective g) :
    Function.Injective (map (LinearMap.id : M →ₗ[Aᵐᵒᵖ] M) g) := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 (inferInstance : Module.Projective Aᵐᵒᵖ M)
  intro x y h
  have h1 := injective_map_of_free_left M hg (a₁ := map s LinearMap.id x)
    (a₂ := map s LinearMap.id y) (by
      have := congrArg (map s (LinearMap.id : N' →ₗ[A] N')) h
      simpa only [map_map, LinearMap.id_comp, LinearMap.comp_id] using this)
  have h2 := congrArg (map (cover Aᵐᵒᵖ M) (LinearMap.id : N →ₗ[A] N)) h1
  simp only [map_map, LinearMap.id_comp, hs, map_id] at h2
  exact h2

/-- Tensoring a projective left module keeps injective maps. -/
theorem injective_map_of_projective_right [Module.Projective A N] {f : M →ₗ[Aᵐᵒᵖ] M'}
    (hf : Function.Injective f) :
    Function.Injective (map f (LinearMap.id : N →ₗ[A] N)) := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 (inferInstance : Module.Projective A N)
  intro x y h
  have h1 := injective_map_of_free_right N hf (a₁ := map LinearMap.id s x)
    (a₂ := map LinearMap.id s y) (by
      have := congrArg (map (LinearMap.id : M' →ₗ[Aᵐᵒᵖ] M') s) h
      simpa only [map_map, LinearMap.id_comp, LinearMap.comp_id] using this)
  have h2 := congrArg (map (LinearMap.id : M →ₗ[Aᵐᵒᵖ] M) (cover A N)) h1
  simp only [map_map, LinearMap.id_comp, hs, map_id] at h2
  exact h2

section Presentations

variable {R G K F : Type u} [AddCommGroup R] [Module Aᵐᵒᵖ R] [AddCommGroup G] [Module Aᵐᵒᵖ G]
  [AddCommGroup K] [Module A K] [AddCommGroup F] [Module A F]
  {f : R →ₗ[Aᵐᵒᵖ] G} {g : G →ₗ[Aᵐᵒᵖ] M} {i : K →ₗ[A] F} {p : F →ₗ[A] N}

/-- A short exact sequence stays exact after tensoring with `N` if the relations of a projective
presentation of `N` stay injective on its cokernel. -/
theorem injective_map_left_of_right [Module.Projective A F] (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hip : Function.Exact i p) (hp : Function.Surjective p)
    (h : Function.Injective (map (LinearMap.id : M →ₗ[Aᵐᵒᵖ] M) i)) :
    Function.Injective (map f (LinearMap.id : N →ₗ[A] N)) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨w, rfl⟩ := map_surjective (φ := (LinearMap.id : R →ₗ[Aᵐᵒᵖ] R)) Function.surjective_id
    hp z
  rw [map_map, LinearMap.id_comp, LinearMap.comp_id] at hz
  obtain ⟨y, hy⟩ := (exact_map_right hip hp (map f LinearMap.id w)).1
    (by rw [map_map, LinearMap.id_comp, LinearMap.comp_id, hz])
  have hy0 : map g LinearMap.id y = 0 := by
    refine h ?_
    have h1 := congrArg (map g (LinearMap.id : F →ₗ[A] F)) hy
    rw [(exact_map_left hfg hg).apply_apply_eq_zero, map_map, LinearMap.id_comp,
      LinearMap.comp_id] at h1
    rw [map_zero, map_map, LinearMap.comp_id, LinearMap.id_comp, h1]
  obtain ⟨v, rfl⟩ := (exact_map_left hfg hg y).1 hy0
  have hw : map LinearMap.id i v = w := by
    refine injective_map_of_projective_right hf ?_
    rw [map_map, ← hy, map_map]
    simp
  rw [← hw]
  exact (exact_map_right hip hp).apply_apply_eq_zero v

/-- Balance of `Tor_1`: presentations of the two factors give the same. -/
theorem injective_iff_of_presentations [Module.Projective Aᵐᵒᵖ G] [Module.Projective A F]
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hi : Function.Injective i) (hip : Function.Exact i p) (hp : Function.Surjective p) :
    Function.Injective (map f (LinearMap.id : N →ₗ[A] N)) ↔
      Function.Injective (map (LinearMap.id : M →ₗ[Aᵐᵒᵖ] M) i) :=
  ⟨injective_map_of_presentation hfg hg hip hp (injective_map_of_projective_left hi),
    injective_map_left_of_right hf hfg hg hip hp⟩

theorem torOneVanishes_iff_right [Module.Projective A F] (hi : Function.Injective i)
    (hip : Function.Exact i p) (hp : Function.Surjective p) :
    TorOneVanishes A M N ↔ Function.Injective (map (LinearMap.id : M →ₗ[Aᵐᵒᵖ] M) i) :=
  injective_iff_of_presentations (R := syzygy Aᵐᵒᵖ M) (G := M →₀ Aᵐᵒᵖ)
    (rightInc_injective M) (exact_rightInc M)
    (cover_surjective _ M) hi hip hp

theorem torOneVanishes_iff_syzygy : TorOneVanishes A M N ↔
    Function.Injective (map (N := syzygy A N) (N' := N →₀ A)
      (LinearMap.id : M →ₗ[Aᵐᵒᵖ] M) (leftInc A N)) :=
  torOneVanishes_iff_right (leftInc_injective N) (exact_leftInc N) (cover_surjective A N)

theorem torOneVanishes_iff_left [Module.Projective Aᵐᵒᵖ G] (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    TorOneVanishes A M N ↔ Function.Injective (map f (LinearMap.id : N →ₗ[A] N)) :=
  torOneVanishes_iff_syzygy.trans
      (injective_iff_of_presentations (K := syzygy A N) (F := N →₀ A)
        hf hfg hg (leftInc_injective N)
        (exact_leftInc N) (cover_surjective A N)).symm

/-- Dimension shifting from one factor to the other. -/
theorem torOneVanishes_shift [Module.Projective Aᵐᵒᵖ G] [Module.Projective A F]
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hi : Function.Injective i) (hip : Function.Exact i p) (hp : Function.Surjective p) :
    TorOneVanishes A R N ↔ TorOneVanishes A M K := by
  rw [torOneVanishes_iff_right hi hip hp, torOneVanishes_iff_left hf hfg hg]
  have h : ∀ z, map f (LinearMap.id : F →ₗ[A] F) (map LinearMap.id i z) =
      map (LinearMap.id : G →ₗ[Aᵐᵒᵖ] G) i (map f LinearMap.id z) := fun z => by
    simp [map_map]
  constructor
  · refine fun h' x y e => h' (injective_map_of_projective_right hf ?_)
    rw [h, h, e]
  · refine fun h' x y e => h' (injective_map_of_projective_left hi ?_)
    rw [← h, ← h, e]

/-- Dimension shifting along a presentation of the first factor. -/
theorem torVanishes_succ_iff_left [Module.Projective Aᵐᵒᵖ G] (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    ∀ (n : ℕ) {N : Type u} [AddCommGroup N] [Module A N],
      TorVanishes A M (n + 1) N ↔ TorVanishes A R n N
  | 0, N, _, _ => (torOneVanishes_shift (K := syzygy A N) (F := N →₀ A)
      hf hfg hg (leftInc_injective N)
      (exact_leftInc N) (cover_surjective A N)).symm
  | n + 1, N, _, _ => by
    rw [torVanishes_succ, torVanishes_succ_iff_left hf hfg hg n, ← torVanishes_succ]

theorem torVanishes_syzygy_iff (n : ℕ) (M : Type u) [AddCommGroup M] [Module Aᵐᵒᵖ M] (N : Type u)
    [AddCommGroup N] [Module A N] :
    TorVanishes A M (n + 1) N ↔ TorVanishes A (syzygy Aᵐᵒᵖ M) n N :=
  torVanishes_succ_iff_left (R := syzygy Aᵐᵒᵖ M) (G := M →₀ Aᵐᵒᵖ)
    (rightInc_injective M) (exact_rightInc M)
    (cover_surjective _ M) n

/-- Dimension shifting along a presentation of the second factor. -/
theorem torVanishes_succ_iff_right [Module.Projective A F] (hi : Function.Injective i)
    (hip : Function.Exact i p) (hp : Function.Surjective p) (n : ℕ) :
    TorVanishes A M (n + 1) N ↔ TorVanishes A M n K := by
  rw [torVanishes_syzygy_iff]
  induction n generalizing M with
  | zero =>
    exact torOneVanishes_shift (R := syzygy Aᵐᵒᵖ M) (G := M →₀ Aᵐᵒᵖ)
      (rightInc_injective M) (exact_rightInc M)
      (cover_surjective _ M) hi hip hp
  | succ n ih =>
    rw [torVanishes_syzygy_iff n M K, torVanishes_syzygy_iff n (syzygy Aᵐᵒᵖ M) N]
    exact ih

end Presentations

/-- A projective right module has no higher `Tor`. -/
theorem isTorAcyclic_of_projective_left [Module.Projective Aᵐᵒᵖ M] : IsTorAcyclic A M N := by
  intro n
  induction n generalizing N with
  | zero =>
    rw [torVanishes_zero, torOneVanishes_iff_syzygy]
    exact injective_map_of_projective_left (A := A) (M := M) (N := syzygy A N) (N' := N →₀ A)
      (leftInc_injective N)
  | succ n ih => exact ih

/-- A projective left module has no higher `Tor`. -/
theorem isTorAcyclic_of_projective_right [Module.Projective A N] : IsTorAcyclic A M N := by
  intro n
  induction n generalizing M with
  | zero =>
    exact injective_map_of_projective_right (A := A) (N := N) (M := syzygy Aᵐᵒᵖ M)
      (M' := M →₀ Aᵐᵒᵖ) (rightInc_injective M)
  | succ n ih => exact (torVanishes_syzygy_iff n M N).2 ih

/-! ### Retracts -/

/-- A retract of the second factor keeps the vanishing. -/
theorem TorVanishes.of_retract_right {n : ℕ} (s : N →ₗ[A] N') (r : N' →ₗ[A] N)
    (h : r ∘ₗ s = LinearMap.id) (hN : TorVanishes A M n N') : TorVanishes A M n N := by
  induction n generalizing N N' with
  | zero =>
    intro x y e
    have e1 := hN (a₁ := map LinearMap.id s x) (a₂ := map LinearMap.id s y) (by
      simpa only [map_map, LinearMap.id_comp, LinearMap.comp_id] using
        congrArg (map LinearMap.id s) e)
    simpa only [map_map, LinearMap.id_comp, h, map_id] using congrArg (map LinearMap.id r) e1
  | succ n ih =>
    let lift : ∀ {X Y : Type u} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
        (φ : X →ₗ[A] Y), syzygy A X →ₗ[A] syzygy A Y := fun φ =>
      (Finsupp.lmapDomain A A φ).restrict fun z hz => by
        simp only [LinearMap.mem_ker, Finsupp.lmapDomain_apply,
          Finsupp.linearCombination_mapDomain] at hz ⊢
        rw [← map_zero φ, ← hz, Finsupp.apply_linearCombination]
        rfl
    refine ih (lift s) (lift r) (LinearMap.ext fun z => Subtype.ext ?_) hN
    show Finsupp.mapDomain r (Finsupp.mapDomain s z.1) = z.1
    rw [← Finsupp.mapDomain_comp, ← LinearMap.coe_comp, h]
    exact Finsupp.mapDomain_id

/-- A retract of the first factor keeps the vanishing. -/
theorem TorVanishes.of_retract_left {n : ℕ} (s : M →ₗ[Aᵐᵒᵖ] M') (r : M' →ₗ[Aᵐᵒᵖ] M)
    (h : r ∘ₗ s = LinearMap.id) (hM : TorVanishes A M' n N) : TorVanishes A M n N := by
  induction n generalizing N with
  | zero =>
    rw [torVanishes_zero, torOneVanishes_iff_syzygy] at hM ⊢
    intro x y e
    have e1 := hM (a₁ := map s LinearMap.id x) (a₂ := map s LinearMap.id y) (by
      simpa only [map_map, LinearMap.id_comp, LinearMap.comp_id] using
        congrArg (map s LinearMap.id) e)
    simpa only [map_map, LinearMap.id_comp, h, map_id] using congrArg (map r LinearMap.id) e1
  | succ n ih => exact ih hM

theorem TorVanishes.congr_right {n : ℕ} (e : N ≃ₗ[A] N') (h : TorVanishes A M n N) :
    TorVanishes A M n N' :=
  h.of_retract_right e.symm.toLinearMap e.toLinearMap (by ext; simp)

theorem TorVanishes.congr_left {n : ℕ} (e : M ≃ₗ[Aᵐᵒᵖ] M') (h : TorVanishes A M n N) :
    TorVanishes A M' n N :=
  h.of_retract_left e.symm.toLinearMap e.toLinearMap (by ext; simp)

/-! ### Sums -/

section Finsupp

variable (ι : Type u)

/-- `M ⊗ (ι →₀ N)` as sums of copies of `M ⊗ N`. -/
def tensorFinsupp : BalancedTensorProduct A M (ι →₀ N) →+ (ι →₀ BalancedTensorProduct A M N) :=
  lift (AddMonoidHom.mk' (fun m => Finsupp.mapRange.addMonoidHom (tmulHom A M N m))
      fun a b => AddMonoidHom.ext fun c => Finsupp.ext fun j => by simp)
    fun m r c => Finsupp.ext fun j => by simp [tmulHom_balanced]

theorem tensorFinsupp_injective :
    Function.Injective (tensorFinsupp (A := A) (M := M) (N := N) ι) := by
  let inv : (ι →₀ BalancedTensorProduct A M N) →+ BalancedTensorProduct A M (ι →₀ N) :=
    Finsupp.liftAddHom fun j => map LinearMap.id (Finsupp.lsingle j)
  refine Function.LeftInverse.injective (g := inv) fun z => ?_
  refine DFunLike.congr_fun (addHom_ext (φ := inv.comp (tensorFinsupp ι))
    (ψ := AddMonoidHom.id _) fun m c => ?_) z
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp_all
  | single j x => simp [inv, tensorFinsupp]

/-- The vanishing passes to sums of copies of the second factor. -/
theorem TorVanishes.finsupp_right {n : ℕ} (h : TorVanishes A M n N) :
    TorVanishes A M n (ι →₀ N) := by
  induction n generalizing M with
  | zero =>
    intro x y e
    refine tensorFinsupp_injective ι (Finsupp.ext fun j => h ?_)
    have key : ∀ z, tensorFinsupp ι
        (map (M := syzygy Aᵐᵒᵖ M) (M' := M →₀ Aᵐᵒᵖ) (rightInc A M) LinearMap.id z) =
        Finsupp.mapRange.addMonoidHom (map (M := syzygy Aᵐᵒᵖ M) (M' := M →₀ Aᵐᵒᵖ) (rightInc A M)
          (LinearMap.id : N →ₗ[A] N)) (tensorFinsupp ι z) :=
      DFunLike.congr_fun (addHom_ext (φ := (tensorFinsupp ι).comp (map _ _))
        (ψ := (Finsupp.mapRange.addMonoidHom _).comp (tensorFinsupp ι))
          fun m c => Finsupp.ext fun j => by simp [tensorFinsupp])
    have := DFunLike.congr_fun (congrArg (tensorFinsupp ι) e) j
    simpa [key] using this
  | succ n ih => exact (torVanishes_syzygy_iff n M _).2 (ih ((torVanishes_syzygy_iff n M N).1 h))

/-- `(ι →₀ M) ⊗ N` as sums of copies of `M ⊗ N`. -/
def finsuppTensor : BalancedTensorProduct A (ι →₀ M) N →+ (ι →₀ BalancedTensorProduct A M N) :=
  lift (AddMonoidHom.mk' (fun c => AddMonoidHom.mk'
        (fun x => c.mapRange (fun m => tmulHom A M N m x) (by simp))
        fun a b => Finsupp.ext fun j => by simp)
      fun a b => AddMonoidHom.ext fun x => Finsupp.ext fun j => by simp)
    fun c r x => Finsupp.ext fun j => by simp [tmulHom_balanced]

theorem finsuppTensor_injective :
    Function.Injective (finsuppTensor (A := A) (M := M) (N := N) ι) := by
  let inv : (ι →₀ BalancedTensorProduct A M N) →+ BalancedTensorProduct A (ι →₀ M) N :=
    Finsupp.liftAddHom fun j => map (Finsupp.lsingle j) LinearMap.id
  refine Function.LeftInverse.injective (g := inv) fun z => ?_
  refine DFunLike.congr_fun (addHom_ext (φ := inv.comp (finsuppTensor ι))
    (ψ := AddMonoidHom.id _) fun c x => ?_) z
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp_all
  | single j m => simp [inv, finsuppTensor]

/-- The vanishing passes to sums of copies of the first factor. -/
theorem TorVanishes.finsupp_left {n : ℕ} (h : TorVanishes A M n N) :
    TorVanishes A (ι →₀ M) n N := by
  induction n generalizing N with
  | zero =>
    rw [torVanishes_zero, torOneVanishes_iff_syzygy] at h ⊢
    intro x y e
    refine finsuppTensor_injective ι (Finsupp.ext fun j => h ?_)
    have key : ∀ z, finsuppTensor ι
        (map (N := syzygy A N) (N' := N →₀ A) LinearMap.id (leftInc A N) z) =
        Finsupp.mapRange.addMonoidHom (map (N := syzygy A N) (N' := N →₀ A)
          (LinearMap.id : M →ₗ[Aᵐᵒᵖ] M) (leftInc A N)) (finsuppTensor ι z) :=
      DFunLike.congr_fun (addHom_ext (φ := (finsuppTensor ι).comp (map _ _))
        (ψ := (Finsupp.mapRange.addMonoidHom _).comp (finsuppTensor ι))
          fun c z => Finsupp.ext fun j => by simp [finsuppTensor])
    have := DFunLike.congr_fun (congrArg (finsuppTensor ι) e) j
    simpa [key] using this
  | succ n ih => exact ih h

end Finsupp

/-! ### Short exact sequences in the first factor -/

section ShortExact

variable {f : M' →ₗ[Aᵐᵒᵖ] M} {g : M →ₗ[Aᵐᵒᵖ] M''}

/-- If `f` stays injective after tensoring with `N` and `Tor_1(M, N)` vanishes, then so does
`Tor_1(M'', N)`. -/
theorem torOneVanishes_of_injective (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hinj : Function.Injective (map f (LinearMap.id : N →ₗ[A] N)))
    (hM : TorOneVanishes A M N) : TorOneVanishes A M'' N := by
  rw [torOneVanishes_iff_syzygy] at hM ⊢
  exact injective_map_of_presentation hfg hg (exact_leftInc N) (cover_surjective A N)
    hM hinj

/-- The vanishing of `Tor_1` of the cokernel keeps the injectivity. -/
theorem injective_map_of_torOneVanishes (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (h : TorOneVanishes A M'' N) :
    Function.Injective (map f (LinearMap.id : N →ₗ[A] N)) := by
  rw [torOneVanishes_iff_syzygy] at h
  exact injective_map_left_of_right (K := syzygy A N) (F := N →₀ A) hf hfg hg (exact_leftInc N)
    (cover_surjective A N) h

/-- The kernel of a surjection keeps the vanishing. -/
theorem TorVanishes.of_shortExact_left (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) {n : ℕ} (hM : TorVanishes A M n N)
    (hM'' : TorVanishes A M'' (n + 1) N) : TorVanishes A M' n N := by
  induction n generalizing N with
  | zero =>
    rw [torVanishes_zero, torOneVanishes_iff_syzygy] at hM ⊢
    have h' := injective_map_of_torOneVanishes hf hfg hg hM''
    intro x y e
    refine h' (hM ?_)
    simpa only [map_map, LinearMap.id_comp, LinearMap.comp_id] using
      congrArg (map f LinearMap.id) e
  | succ n ih => exact ih hM hM''

/-- The cokernel of an injection keeps the vanishing. -/
theorem TorVanishes.of_shortExact_right (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) {n : ℕ} (hM' : TorVanishes A M' n N)
    (hM : TorVanishes A M (n + 1) N) : TorVanishes A M'' (n + 1) N := by
  induction n generalizing N with
  | zero =>
    rw [torVanishes_zero, torOneVanishes_iff_syzygy] at hM'
    refine torOneVanishes_of_injective hfg hg (fun x y e => hM' ?_) hM
    refine injective_map_of_projective_right hf ?_
    simpa only [map_map, LinearMap.id_comp, LinearMap.comp_id] using
      congrArg (map (N := syzygy A N) (N' := N →₀ A) LinearMap.id (leftInc A N)) e
  | succ n ih => exact ih hM' hM

/-- An injection that stays injective has an acyclic cokernel if both modules are acyclic. -/
theorem IsTorAcyclic.of_injective (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (hinj : Function.Injective (map f (LinearMap.id : N →ₗ[A] N)))
    (hM' : IsTorAcyclic A M' N) (hM : IsTorAcyclic A M N) : IsTorAcyclic A M'' N
  | 0 => torOneVanishes_of_injective hfg hg hinj (hM 0)
  | n + 1 => (hM' n).of_shortExact_right hf hfg hg (hM (n + 1))

/-- The kernel of a surjection of acyclic modules is acyclic. -/
theorem IsTorAcyclic.of_surjective (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (hM : IsTorAcyclic A M N) (hM'' : IsTorAcyclic A M'' N) :
    IsTorAcyclic A M' N :=
  fun n => (hM n).of_shortExact_left hf hfg hg (hM'' (n + 1))

end ShortExact

end FloerLinks.Webster

end
