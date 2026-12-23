/-
The loops of `sl_N` acting on functions of linear forms, modulo those that vanish on a set which is
stable under the flows of the root loops.
-/
import Canon.Lemmas.ConformalBlock.Integrable.VacuumUniversal
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Flow

/-!
# The module of functions on a set of linear forms

Let affine `sl_N` act on a smooth module `W` on which the root loops are locally nilpotent, and let
`𝒯` be a set of linear forms on `W` that is stable under the flows of the root loops for small
times.  The cylinder functions that vanish on `𝒯` are stable under all loops, so the restrictions
of the cylinder functions to `𝒯` form a module.

## Main definitions

* `LaszloVacuum.IsFlowStable`: stability under the flows for small times.
* `LaszloVacuum.vanishingFunctions`: the functions that vanish on a set.
* `LaszloVacuum.functionModule`: the quotient, as a module of the given level.
-/

noncomputable section

open LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear Module Topology
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloVacuum

variable {n : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm} {ℓ : ℂ}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : LevelModule hκ hκs ℓ W}

/-- The flows of the root loops keep the linear forms of `𝒯` in `𝒯` for small times. -/
def IsFlowStable (hnil : ∀ (i j : Fin (n + 2)) (h : i ≠ j) (m : ℤ) (w : W),
      ∃ k, (ρ.toLieHom (rootLoop hκ hκs i j h m) ^ k) w = 0) (𝒯 : Set (Dual ℂ W)) : Prop :=
  ∀ T ∈ 𝒯, ∀ (i j : Fin (n + 2)) (h : i ≠ j) (m : ℤ),
    ∀ᶠ a in 𝓝 (0 : ℂ), T ∘ₗ flow (hnil i j h m) a ∈ 𝒯

variable {S 𝒯 : Set (Dual ℂ W)} {hS : IsLineOpen S} {c : ℂ}

/-- The homogeneous cylinder functions that vanish on `𝒯`. -/
def vanishingFunctions (hS : IsLineOpen S) (c : ℂ) (𝒯 : Set (Dual ℂ W)) :
    Submodule ℂ (homogeneousFunctions hS c) where
  carrier := {f | ∀ T ∈ 𝒯, f.1 T = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hf hf' T hT => (congrArg₂ (· + ·) (hf T hT) (hf' T hT)).trans (add_zero 0)
  smul_mem' := fun a _ hf T hT => (congrArg (a * ·) (hf T hT)).trans (mul_zero a)

/-- The derivative of a cylinder function depends only on the images of finitely many vectors. -/
theorem exists_along_congr {f : Dual ℂ W → ℂ} (hf : IsCylinderFunction S f) (hS : IsLineOpen S) :
    ∃ u : Finset W, ∀ A B : End ℂ W, (∀ w ∈ u, A w = B w) → along S A f = along S B f := by
  classical
  obtain ⟨ι, _, u, H, h⟩ := hf
  refine ⟨Finset.univ.image u, fun A B hAB => funext fun T => ?_⟩
  by_cases hT : T ∈ S
  · rw [h.along_apply hS A hT, h.along_apply hS B hT]
    congr 1
    exact funext fun r => congrArg T (hAB _ (Finset.mem_image_of_mem u (Finset.mem_univ r)))
  · rw [along_of_notMem hT, along_of_notMem hT]

/-- A loop agrees on finitely many vectors of a smooth module with a Laurent polynomial. -/
theorem exists_finset_loop_eq (hρ : IsSmoothModule ρ) (u : Finset W) (f : LaurentSeries ℂ)
    (x : sl (Fin (n + 2)) ℂ) : ∃ s : Finset ℤ, ∀ w ∈ u, ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) w =
      ρ.toLieHom (∑ j ∈ s, f.coeff j • loop hκ hκs (HahnSeries.single j (1 : ℂ) ⊗ₜ x)) w := by
  classical
  choose N hN using hρ
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ w ∈ u, N w ≤ M := by
    obtain ⟨M, hM⟩ := (u.image N).bddAbove
    exact ⟨M, fun w hw => hM (Finset.mem_coe.2 (Finset.mem_image_of_mem N hw))⟩
  refine ⟨Finset.Icc f.order M, fun w hw => ?_⟩
  set s := ∑ j ∈ Finset.Icc f.order M, f.coeff j • HahnSeries.single j (1 : ℂ)
  have hs : ∀ j, s.coeff j = if j ∈ Finset.Icc f.order M then f.coeff j else 0 := fun j => by
    simp [s, HahnSeries.coeff_sum, HahnSeries.coeff_single]
  have htail : ρ.toLieHom (loop hκ hκs ((f - s) ⊗ₜ x)) w = 0 := hN w _ x fun j hj => by
    rw [HahnSeries.coeff_sub, hs]
    split_ifs with hmem
    · exact sub_self _
    · rw [sub_zero]
      refine HahnSeries.coeff_eq_zero_of_lt_order ?_
      have h1 := hM w hw
      simp only [Finset.mem_Icc] at hmem
      omega
  have h2 : ∑ j ∈ Finset.Icc f.order M, f.coeff j • loop hκ hκs
      (HahnSeries.single j (1 : ℂ) ⊗ₜ x) = loop hκ hκs (s ⊗ₜ x) := by
    rw [TensorProduct.sum_tmul, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← TensorProduct.smul_tmul', map_smul]
  rw [h2, ← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, ← map_sub, ← TensorProduct.sub_tmul,
    htail]

/-- The loops acting on the homogeneous cylinder functions. -/
def loopRep (ρ : LevelModule hκ hκs ℓ W) (hS : IsLineOpen S) (c : ℂ) :
    AffineLaurent κ hκ hκs →ₗ⁅ℂ⁆ End ℂ (homogeneousFunctions hS c) :=
  (fieldRep hS c).comp ρ.toLieHom

/-- The centre acts on the functions of degree `c` by the product of the level and `c`. -/
theorem loopRep_center : loopRep ρ hS c (center hκ hκs) = (ℓ * c) • 1 := by
  rw [loopRep, LieHom.comp_apply, ρ.map_center, map_smul, mul_smul]
  congr 1
  ext1 f
  exact Subtype.ext f.2.2.2

/-- **The functions that vanish on a flow-stable set are stable under the loops.** -/
theorem loopRep_mem_vanishingFunctions
    (htr : ∀ X Y : sl (Fin (n + 2)) ℂ, κ X Y = (X.1 * Y.1).trace) (hρ : IsSmoothModule ρ)
    {hnil : ∀ (i j : Fin (n + 2)) (h : i ≠ j) (m : ℤ) (w : W),
      ∃ k, (ρ.toLieHom (rootLoop hκ hκs i j h m) ^ k) w = 0} (h𝒯 : IsFlowStable hnil 𝒯)
    (h𝒯S : 𝒯 ⊆ S) (X : AffineLaurent κ hκ hκs) {f : homogeneousFunctions hS c}
    (hf : f ∈ vanishingFunctions hS c 𝒯) : loopRep ρ hS c X f ∈ vanishingFunctions hS c 𝒯 := by
  let P : Submodule ℂ (AffineLaurent κ hκ hκs) :=
    { carrier := {X | ∀ f ∈ vanishingFunctions hS c 𝒯, loopRep ρ hS c X f ∈
        vanishingFunctions hS c 𝒯}
      zero_mem' := fun f _ => by rw [map_zero]; exact zero_mem _
      add_mem' := fun hX hY f hf => by rw [map_add]; exact add_mem (hX f hf) (hY f hf)
      smul_mem' := fun a X hX f hf => by rw [map_smul]; exact Submodule.smul_mem _ a (hX f hf) }
  have hlie : ∀ X ∈ P, ∀ Y ∈ P, ⁅X, Y⁆ ∈ P := fun X hX Y hY f hf => by
    rw [LieHom.map_lie]
    exact sub_mem (hX _ (hY f hf)) (hY _ (hX f hf))
  have hcenter : center hκ hκs ∈ P := fun f hf => by
    rw [loopRep_center]
    exact Submodule.smul_mem _ _ hf
  have hroot : ∀ (i j : Fin (n + 2)) (h : i ≠ j) (m : ℤ), rootLoop hκ hκs i j h m ∈ P := by
    intro i j h m f hf T hT
    have hev := h𝒯 T hT i j h m
    have h1 := f.2.1.hasDerivAt_flow hS (hnil i j h m) (T := T) (a := 0)
      (hev.mono fun b hb => h𝒯S hb)
    rw [flow_zero] at h1
    refine h1.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq ?_)
    exact hev.mono fun b hb => hf _ hb
  have hcoroot : ∀ (i j : Fin (n + 2)) (m : ℤ), corootLoop hκ hκs i j m ∈ P := by
    intro i j m
    rcases eq_or_ne i j with rfl | hij
    · rw [corootLoop, show singleSubSingle i i (1 : ℂ) = 0 from Subtype.ext (sub_self _),
        TensorProduct.tmul_zero, map_zero]
      exact zero_mem _
    · have h1 := hlie _ (hroot i j hij m) _ (hroot j i hij.symm 0)
      rw [rootLoop_lie_rootLoop_symm htr, add_zero] at h1
      exact (P.add_mem_iff_left (P.smul_mem _ hcenter)).1 h1
  have hmono : ∀ (m : ℤ) (x : sl (Fin (n + 2)) ℂ),
      loop hκ hκs (HahnSeries.single m (1 : ℂ) ⊗ₜ x) ∈ P := by
    intro m
    let Q : Submodule ℂ (sl (Fin (n + 2)) ℂ) := P.comap
      ((loop hκ hκs).comp (TensorProduct.mk ℂ _ _ (HahnSeries.single m (1 : ℂ))))
    have hQ : Q = ⊤ := by
      rw [eq_top_iff, ← diagonalPart_sup_span_single_eq_top]
      refine sup_le (diagonalPart_le_span_singleSubSingle.trans (Submodule.span_le.2 ?_))
        (Submodule.span_le.2 ?_)
      · rintro _ ⟨i, rfl⟩
        exact hcoroot i _ m
      · rintro _ ⟨p, rfl⟩
        exact hroot _ _ p.2 m
    exact fun x => (hQ ▸ Submodule.mem_top : x ∈ Q)
  have hloop : ∀ (s : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), loop hκ hκs (s ⊗ₜ x) ∈ P := by
    intro s x f hf
    obtain ⟨u, hu⟩ := exists_along_congr f.2.1 hS
    obtain ⟨t, ht⟩ := exists_finset_loop_eq hρ u s x
    have h1 : loopRep ρ hS c (loop hκ hκs (s ⊗ₜ x)) f = loopRep ρ hS c
        (∑ j ∈ t, s.coeff j • loop hκ hκs (HahnSeries.single j (1 : ℂ) ⊗ₜ x)) f :=
      Subtype.ext (hu _ _ ht)
    rw [h1]
    exact (sum_mem fun j _ => P.smul_mem _ (hmono j x) :
      ∑ j ∈ t, s.coeff j • loop hκ hκs (HahnSeries.single j (1 : ℂ) ⊗ₜ x) ∈ P) f hf
  exact (eq_top_of_loop_mem hloop hcenter ▸ Submodule.mem_top : X ∈ P) f hf

/-- **The restrictions to a flow-stable set of the homogeneous cylinder functions**, as a module
over affine `sl_N`. -/
def functionModule (htr : ∀ X Y : sl (Fin (n + 2)) ℂ, κ X Y = (X.1 * Y.1).trace)
    (hρ : IsSmoothModule ρ)
    {hnil : ∀ (i j : Fin (n + 2)) (h : i ≠ j) (m : ℤ) (w : W),
      ∃ k, (ρ.toLieHom (rootLoop hκ hκs i j h m) ^ k) w = 0} (h𝒯 : IsFlowStable hnil 𝒯)
    (hS : IsLineOpen S) (h𝒯S : 𝒯 ⊆ S) {ℓ' : ℂ} (hℓ : ℓ * c = ℓ') :
    LevelModule hκ hκs ℓ' (homogeneousFunctions hS c ⧸ vanishingFunctions hS c 𝒯) :=
  ⟨{ toFun := fun X => Submodule.mapQ _ _ (loopRep ρ hS c X) fun _ hf =>
        loopRep_mem_vanishingFunctions htr hρ h𝒯 h𝒯S X hf
     map_add' := fun X Y => Submodule.linearMap_qext _ (LinearMap.ext fun f => by simp)
     map_smul' := fun a X => Submodule.linearMap_qext _ (LinearMap.ext fun f => by simp)
     map_lie' := fun {X Y} => Submodule.linearMap_qext _ (LinearMap.ext fun f => by
      simp [LieRing.of_associative_ring_bracket]) },
    Submodule.linearMap_qext _ (LinearMap.ext fun f => by
      rw [← hℓ]
      simp [loopRep_center])⟩

/-- The value at a linear form of `𝒯`. -/
def valueAt (hS : IsLineOpen S) (c : ℂ) {T : Dual ℂ W} (hT : T ∈ 𝒯) :
    (homogeneousFunctions hS c ⧸ vanishingFunctions hS c 𝒯) →ₗ[ℂ] ℂ :=
  Submodule.liftQ _ ((LinearMap.proj T).comp (homogeneousFunctions hS c).subtype) fun _ hf =>
    hf T hT

end LaszloVacuum

end
