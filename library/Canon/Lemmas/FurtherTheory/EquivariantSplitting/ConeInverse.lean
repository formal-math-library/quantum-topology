import Canon.Lemmas.FurtherTheory.EquivariantSplitting.ConeField
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Inverting the Lie derivative of the contraction

The orbit maps `u ↦ u w` generate the cochains on the unipotent radical, with values in a
representation, under the coordinates and the generators.  So these cochains are sums of
eigenvectors of the Lie derivative along the contraction.  Its kernel consists of the orbit maps,
and the sum of it and the projection to the orbit maps is invertible.

## Main definitions

* `FurtherTheory.EquivariantSplitting.orbitC`: the orbit maps.
* `FurtherTheory.EquivariantSplitting.valueC`: the value at the identity.
* `FurtherTheory.EquivariantSplitting.coneC`: the Lie derivative plus the projection to the orbit
  maps.

## Main results

* `FurtherTheory.EquivariantSplitting.bijective_coneEnd`: it is invertible.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory.EquivariantSplitting

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  {hR : IsAlgebraicGroup R₀} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}

/-- The forms with values in a subspace. -/
def valuedIn {S : BorelSpace G R₀ n ℓ} (V : Submodule ℂ W) : Submodule ℂ (S.cochains W) where
  carrier := {m | ∀ T z, m.1 T z ∈ V}
  add_mem' hm hm' T z := V.add_mem (hm T z) (hm' T z)
  zero_mem' _ _ := V.zero_mem
  smul_mem' c _ hm T z := V.smul_mem c (hm T z)

variable (hR) in
/-- The orbit map of a vector. -/
def orbitC (hρ : IsRationalRep R₀ ρ) :
    W →ₗ[ℂ] (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W where
  toFun w := ⟨Forms.single ∅ fun u => ρ u.1 w, single_mem_cochains ∅
    (comp_mem_regularMaps (fun u : unipotents G n ℓ => u.1)
      (fun _ ha => restrict_mem_unipotentRing ha) (hρ w))⟩
  map_add' _ _ := Subtype.ext (funext fun T => funext fun _ => by
    by_cases h : T = ∅ <;> simp [Forms.single, h])
  map_smul' _ _ := Subtype.ext (funext fun T => funext fun _ => by
    by_cases h : T = ∅ <;> simp [Forms.single, h])

theorem coe_orbitC (hρ : IsRationalRep R₀ ρ) (w : W) :
    (orbitC hR hρ w).1 = Forms.single ∅ fun u => ρ u.1 w :=
  rfl

/-- The orbit maps are killed by the differential. -/
theorem ceC_orbitC (hρ : IsRationalRep R₀ ρ) (w : W) : ceC hρ (orbitC hR hρ w) = 0 := by
  refine Subtype.ext ?_
  rw [coe_ceC, coe_orbitC, ce, ceOn_single_empty]
  refine Finset.sum_eq_zero fun b _ => ?_
  have h : (unipotentSpace (n := n) (ℓ := ℓ) hR).lie ρ b (fun u => ρ u.1 w) = 0 := by
    have e : (fun t => (unipotentSpace (n := n) (ℓ := ℓ) hR).mapRep ρ (rootSubgroup b t)
        fun u => ρ u.1 w) = fun _ => fun u => ρ u.1 w := by
      funext t u
      show ρ (rootSubgroup b t) (ρ (leftMove (rootSubgroup b t)⁻¹ u).1 w) = _
      rw [rootSubgroup_inv, coe_leftMove_rootSubgroup, ← rootSubgroup_inv, ← Module.End.mul_apply,
        ← map_mul, mul_inv_cancel_left]
    exact (congrArg curveDeriv e).trans (curveDeriv_const _)
  rw [h]
  funext T z
  rw [ext_coeff]
  split_ifs <;> simp [Forms.single]

theorem contrC_orbitC (hρ : IsRationalRep R₀ ρ)
    (φ : Root n ℓ → (unipotentSpace (n := n) (ℓ := ℓ) hR).ring) (w : W) :
    contrC φ (orbitC hR hρ w) = 0 := by
  rw [contrC, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  have h : intC a (orbitC hR hρ w) = 0 := by
    refine Subtype.ext ?_
    rw [coe_intC, coe_orbitC, Forms.int_single, if_neg (Finset.notMem_empty a)]
    rfl
  rw [Module.End.mul_apply, h, map_zero]

theorem cartanC_orbitC (hρ : IsRationalRep R₀ ρ) (w : W) :
    cartanC hρ (coneField hR) (orbitC hR hρ w) = 0 := by
  rw [cartanC_apply, contrC_orbitC, ceC_orbitC, map_zero, map_zero, add_zero]

/-- The orbit maps of the vectors of a subrepresentation generate the forms with values in it. -/
theorem orbit_induction (hρ : IsRationalRep R₀ ρ) {V : Submodule ℂ W}
    (hV : ∀ h, ∀ w ∈ V, ρ h w ∈ V)
    {P : (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W → Prop}
    (orbit : ∀ w ∈ V, P (orbitC hR hρ w)) (add : ∀ m m', P m → P m' → P (m + m'))
    (smul : ∀ (c : ℂ) m, P m → P (c • m))
    (mul : ∀ (a : Root n ℓ) m, P m → P (mulC (entryC hR a.copy a.row a.col) m))
    (ext : ∀ a m, P m → P (extC a m)) {m : (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W}
    (hm : m ∈ valuedIn V) : P m := by
  let Ψ : (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains V →
      (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W := fun x =>
    ⟨fun T u => ρ u.1 (x.1 T u), fun T => apply_mem_regularMaps
      (S := unipotentSpace (n := n) (ℓ := ℓ) hR) (L := fun u => (ρ u.1).comp V.subtype)
      (fun w => comp_mem_regularMaps (fun u : unipotents G n ℓ => u.1)
        (fun _ ha => restrict_mem_unipotentRing ha) (hρ w)) (x.2 T)⟩
  have hmul : ∀ (g : unipotents G n ℓ → ℂ) (hg : g ∈ unipotentRing G n ℓ) m, P m →
      P (mulC (S := unipotentSpace (n := n) (ℓ := ℓ) hR) ⟨g, hg⟩ m) := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact mul a
    | algebraMap c => exact smul c
    | add x y hx hy ihx ihy =>
      intro m hm
      convert add _ _ (ihx m hm) (ihy m hm) using 1
      exact Subtype.ext (funext fun T => funext fun z => add_smul _ _ _)
    | mul x y hx hy ihx ihy =>
      intro m hm
      convert ihx _ (ihy m hm) using 1
      exact Subtype.ext (funext fun T => funext fun z => mul_smul _ _ _)
  have hΨ : ∀ x, P (Ψ x) := by
    intro x
    induction x using cochains_induction with
    | const w =>
      convert orbit w.1 w.2 using 1
      refine Subtype.ext (funext fun T => funext fun u => ?_)
      by_cases h : T = ∅ <;> simp [Ψ, coe_orbitC, Forms.single, h]
    | add x y hx hy =>
      convert add _ _ hx hy using 1
      exact Subtype.ext (funext fun T => funext fun u => map_add (ρ u.1) _ _)
    | mul g x hx =>
      convert hmul g.1 g.2 _ hx using 1
      exact Subtype.ext (funext fun T => funext fun u => map_smul (ρ u.1) _ _)
    | ext a x hx =>
      convert ext a _ hx using 1
      refine Subtype.ext (funext fun T => funext fun u => ?_)
      by_cases h : a ∈ T <;> simp [Ψ, ext_coeff, h]
  let x : (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains V :=
    ⟨fun T u => ⟨ρ u.1⁻¹ (m.1 T u), hV _ _ (hm T u)⟩, fun T => codRestrict_mem_regularMaps
      (apply_mem_regularMaps (S := unipotentSpace (n := n) (ℓ := ℓ) hR) (L := fun u => ρ u.1⁻¹)
        (fun w => comp_mem_regularMaps (fun u : unipotents G n ℓ => u.1⁻¹)
          (fun _ ha => restrict_inv_mem_unipotentRing ha) (hρ w)) (m.2 T))
      fun u => hV _ _ (hm T u)⟩
  have hx : Ψ x = m := Subtype.ext (funext fun T => funext fun u => by
    show ρ u.1 (ρ u.1⁻¹ (m.1 T u)) = _
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply])
  exact hx ▸ hΨ x

variable (hR) in
/-- The value at the identity of the part of degree zero. -/
def valueC : (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W →ₗ[ℂ] W where
  toFun m := m.1 ∅ (1 : unipotents G n ℓ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem valueC_apply (m : (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W) :
    valueC hR m = m.1 ∅ (1 : unipotents G n ℓ) :=
  rfl

theorem valueC_orbitC (hρ : IsRationalRep R₀ ρ) (w : W) : valueC hR (orbitC hR hρ w) = w := by
  rw [valueC_apply, coe_orbitC, Forms.single_apply_self]
  show ρ 1 w = w
  simp

theorem ceC_coeff_empty {S : BorelSpace G R₀ n ℓ} (hρ : IsRationalRep R₀ ρ) (m : S.cochains W)
    (z : S.Point) : (ceC hρ m).1 ∅ z = 0 := by
  rw [coe_ceC, ce, ceOn, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Pi.sub_apply, Pi.sub_apply, ext_coeff, if_neg (Finset.notMem_empty a), bracketForm,
    Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_zero fun j _ => ?_, sub_zero]
  rw [ext_coeff, if_neg (Finset.notMem_empty _)]

theorem coneField_one (a : Root n ℓ) : (coneField hR a).1 (1 : unipotents G n ℓ) = 0 := by
  show -coneMat (1 : unipotents G n ℓ) a.copy a.row a.col = 0
  have h : coneMat (1 : unipotents G n ℓ) a.copy = Matrix.diagonal fun i : Fin n => (i : ℂ) := by
    have := coneMat_mul (1 : unipotents G n ℓ) a.copy
    rwa [show borelMat n ((1 : unipotents G n ℓ).1.2.1 a.copy) = 1 from map_one _, mul_one,
      one_mul] at this
  rw [h, Matrix.diagonal_apply_ne _ a.row_lt_col.ne, neg_zero]

theorem contrC_coneField_coeff_one (m : (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W)
    (T : Finset (Root n ℓ)) : (contrC (coneField hR) m).1 T (1 : unipotents G n ℓ) = 0 := by
  rw [contrC, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
    Finset.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  show (coneField hR a).1 1 • (intC a m).1 T 1 = 0
  rw [coneField_one, zero_smul]

theorem valueC_cartanC (hρ : IsRationalRep R₀ ρ)
    (m : (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W) :
    valueC hR (cartanC hρ (coneField hR) m) = 0 := by
  rw [cartanC_apply, map_add, valueC_apply, valueC_apply, ceC_coeff_empty,
    contrC_coneField_coeff_one, add_zero]

/-! ### Eigenvectors -/

theorem mulC_mem_valuedIn {S : BorelSpace G R₀ n ℓ} {V : Submodule ℂ W} (g : S.ring)
    {m : S.cochains W} (hm : m ∈ valuedIn V) : mulC g m ∈ valuedIn V :=
  fun T z => V.smul_mem _ (hm T z)

theorem extC_mem_valuedIn {S : BorelSpace G R₀ n ℓ} {V : Submodule ℂ W} (a : Root n ℓ)
    {m : S.cochains W} (hm : m ∈ valuedIn V) : extC a m ∈ valuedIn V := fun T z => by
  rw [coe_extC, ext_coeff]
  split_ifs
  · exact V.smul_mem _ (hm _ _)
  · exact V.zero_mem

theorem orbitC_mem_valuedIn (hρ : IsRationalRep R₀ ρ) {V : Submodule ℂ W}
    (hV : ∀ h, ∀ w ∈ V, ρ h w ∈ V) {w : W} (hw : w ∈ V) : orbitC hR hρ w ∈ valuedIn V :=
  fun T u => by
    rw [coe_orbitC]
    by_cases h : T = ∅
    · rw [h, Forms.single_apply_self]
      exact hV _ w hw
    · rw [Forms.single_apply_ne h]
      exact V.zero_mem

/-- The forms with values in a subrepresentation are sums of orbit maps and of eigenvectors of the
Lie derivative. -/
theorem valuedIn_le (hρ : IsRationalRep R₀ ρ) {V : Submodule ℂ W} (hV : ∀ h, ∀ w ∈ V, ρ h w ∈ V) :
    (valuedIn V : Submodule ℂ ((unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W)) ≤
      V.map (orbitC hR hρ) ⊔ ⨆ k : ℕ,
        (cartanC hρ (coneField hR)).eigenspace ((k + 1 : ℕ) : ℂ) ⊓ valuedIn V := by
  set E := V.map (orbitC hR hρ) ⊔ ⨆ k : ℕ,
    (cartanC hρ (coneField hR)).eigenspace ((k + 1 : ℕ) : ℂ) ⊓ valuedIn V with hE
  have hmem : ∀ (k : ℕ) m, 0 < k → cartanC hρ (coneField hR) m = (k : ℂ) • m → m ∈ valuedIn V →
      m ∈ E := fun k m hk h hm => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem k
      ⟨Module.End.mem_eigenspace_iff.2 h, hm⟩)
  have hstab : ∀ (A : Module.End ℂ ((unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W)) (k : ℕ),
      0 < k → (∀ m ∈ valuedIn V, A m ∈ valuedIn V) →
      (∀ m, cartanC hρ (coneField hR) (A m) = (k : ℂ) • A m + A (cartanC hρ (coneField hR) m)) →
      ∀ m ∈ E, A m ∈ E := by
    intro A k hk hA h m hm
    refine (Submodule.map_le_iff_le_comap.1 ?_ : E ≤ E.comap A) hm
    rw [hE, Submodule.map_sup, Submodule.map_iSup, ← hE]
    refine sup_le ?_ (iSup_le fun j => ?_)
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine hmem k _ hk ?_ (hA _ (orbitC_mem_valuedIn hρ hV hw))
      rw [h, cartanC_orbitC, map_zero, add_zero]
    · rintro _ ⟨m, hm, rfl⟩
      refine hmem (k + (j + 1)) _ (by omega) ?_ (hA _ hm.2)
      rw [h, Module.End.mem_eigenspace_iff.1 hm.1, map_smul, ← add_smul, ← Nat.cast_add]
  intro m hm
  refine orbit_induction hρ hV (P := fun m => m ∈ E)
    (fun w hw => Submodule.mem_sup_left ⟨w, hw, rfl⟩) (fun _ _ => E.add_mem)
    (fun c _ => E.smul_mem c) (fun a m hm => ?_) (fun a m hm => ?_) hm
  · exact hstab _ _ (rootHeight_pos a) (fun _ => mulC_mem_valuedIn _)
      (cartanC_coordinate hR hρ a) m hm
  · exact hstab _ _ (rootHeight_pos a) (fun _ => extC_mem_valuedIn a)
      (cartanC_generator hR hρ a) m hm

/-! ### The inverse -/

variable (hR) in
/-- The Lie derivative along the contraction, plus the projection to the orbit maps. -/
def coneEnd (hρ : IsRationalRep R₀ ρ) :
    Module.End ℂ ((unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W) :=
  cartanC hρ (coneField hR) + orbitC hR hρ ∘ₗ valueC hR

theorem coneEnd_apply (hρ : IsRationalRep R₀ ρ)
    (m : (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W) :
    coneEnd hR hρ m = cartanC hρ (coneField hR) m + orbitC hR hρ (valueC hR m) :=
  rfl

theorem exists_coneEnd_eq (hρ : IsRationalRep R₀ ρ) {V : Submodule ℂ W}
    (hV : ∀ h, ∀ w ∈ V, ρ h w ∈ V) {m : (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W}
    (hm : m ∈ valuedIn V) : ∃ m' ∈ valuedIn V, coneEnd hR hρ m' = m := by
  refine (?_ : _ ≤ (valuedIn V).map (coneEnd hR hρ)) (valuedIn_le hρ hV hm)
  refine sup_le ?_ (iSup_le fun k => ?_)
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨orbitC hR hρ w, orbitC_mem_valuedIn hρ hV hw, by
      rw [coneEnd_apply, cartanC_orbitC, valueC_orbitC, zero_add]⟩
  · rintro m ⟨hm, hmV⟩
    replace hm := Module.End.mem_eigenspace_iff.1 hm
    have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.succ_ne_zero
    have h0 : valueC hR m = 0 := by
      have h := valueC_cartanC hρ m
      rw [hm, map_smul] at h
      exact (smul_eq_zero.1 h).resolve_left hk
    refine ⟨((k + 1 : ℕ) : ℂ)⁻¹ • m, Submodule.smul_mem _ _ hmV, ?_⟩
    rw [map_smul, coneEnd_apply, hm, h0, map_zero, add_zero, smul_smul, inv_mul_cancel₀ hk,
      one_smul]

theorem bijective_coneEnd (hρ : IsRationalRep R₀ ρ) :
    Function.Bijective (coneEnd (n := n) (ℓ := ℓ) hR hρ) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro m hm
    have h0 : valueC hR m = 0 := by
      have h := congrArg (valueC hR) hm
      rwa [coneEnd_apply, map_add, valueC_cartanC, valueC_orbitC, zero_add, map_zero] at h
    have hL : cartanC hρ (coneField hR) m = 0 := by
      rwa [coneEnd_apply, h0, map_zero, add_zero] at hm
    have hmV : m ∈ valuedIn (⊤ : Submodule ℂ W) := fun _ _ => trivial
    obtain ⟨_, ⟨w, -, rfl⟩, m', hm', e⟩ := Submodule.mem_sup.1
      (valuedIn_le hρ (V := ⊤) (fun _ _ _ => trivial) hmV)
    have hm₀ : cartanC hρ (coneField hR) m' = 0 := by
      rwa [← e, map_add, cartanC_orbitC, zero_add] at hL
    have hz : m' = 0 := by
      refine Submodule.disjoint_def.1 ((cartanC hρ (coneField hR)).eigenspaces_iSupIndep 0) m'
        (Module.End.mem_eigenspace_iff.2 (by rw [hm₀, zero_smul])) ?_
      refine (iSup_le fun k => ?_ : _ ≤ ⨆ μ, ⨆ (_ : μ ≠ (0 : ℂ)),
        (cartanC hρ (coneField hR)).eigenspace μ) hm'
      exact inf_le_left.trans (le_iSup₂_of_le ((k + 1 : ℕ) : ℂ)
        (Nat.cast_ne_zero.2 k.succ_ne_zero) le_rfl)
    rw [hz, add_zero] at e
    rw [← e, valueC_orbitC] at h0
    rw [← e, h0, map_zero]
  · intro m
    have hmV : m ∈ valuedIn (⊤ : Submodule ℂ W) := fun _ _ => trivial
    obtain ⟨m', -, h⟩ := exists_coneEnd_eq hρ (V := ⊤) (fun _ _ _ => trivial) hmV
    exact ⟨m', h⟩

end FurtherTheory.EquivariantSplitting
