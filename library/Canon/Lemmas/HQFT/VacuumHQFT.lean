import Canon.AlgebraicTopology.HQFT.Basic
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# The vacuum HQFT

A homotopy quantum field theory that vanishes on every non-empty X-manifold: the module of an
X-manifold `M` is `K` when `M` is empty and `0` otherwise, and the homomorphism of an X-cobordism
`W` is the identity of `K` when `W` is empty and `0` otherwise.

The module of `M` is realised as the free module on `PLift (IsEmpty M)`, a type with one point
when `M` is empty and with no point otherwise, so that every structure map is a map of free
modules induced by a map of index types and every axiom is checked on basis vectors.

## Main definitions

* `HQFT.Model.vacuumHQFT X x n K`: the vacuum HQFT.

## Main statements

* `HQFT.Model.subsingleton_space_vacuumHQFT`: its module of a non-empty X-manifold is zero.
* `HQFT.Model.vacuumHQFT_τ_of_nonempty`: its homomorphism of a non-empty X-cobordism is zero.
-/

open scoped TensorProduct

noncomputable section

namespace HQFT.Model

universe v w

variable (X : Type v) [TopologicalSpace X] (x : X) (n : ℕ) (K : Type w) [CommRing K]

/-- The module `K` when the type `α` is empty and `0` otherwise: the free `K`-module on the type
`PLift (IsEmpty α)`, which has one point when `α` is empty and none otherwise. -/
abbrev VacuumSpace (α : Type) : Type w := PLift (IsEmpty α) →₀ K

variable {K} in
/-- Every basis vector of `VacuumSpace K α` with a given coefficient is the same vector. -/
theorem vacuumSpace_single_eq_single {α : Type} (i j : PLift (IsEmpty α)) (r : K) :
    (Finsupp.single i r : VacuumSpace K α) = Finsupp.single j r := by
  rw [Subsingleton.elim i j]

/-- The module `VacuumSpace K α` is zero when `α` is not empty. -/
theorem subsingleton_vacuumSpace (α : Type) [Nonempty α] : Subsingleton (VacuumSpace K α) :=
  have : IsEmpty (PLift (IsEmpty α)) := ⟨fun h => not_isEmpty_of_nonempty α h.down⟩
  Unique.instSubsingleton

/-- The map `VacuumSpace K α → VacuumSpace K β` carrying the basis vector to the basis vector,
defined when `β` is empty as soon as `α` is. -/
def vacuumMap {α β : Type} (h : IsEmpty α → IsEmpty β) : VacuumSpace K α →ₗ[K] VacuumSpace K β :=
  Finsupp.lmapDomain K K (PLift.map h)

variable {K} in
/-- The map `vacuumMap` carries a basis vector to any basis vector with the same coefficient. -/
theorem vacuumMap_single {α β : Type} (h : IsEmpty α → IsEmpty β) (i : PLift (IsEmpty α))
    (j : PLift (IsEmpty β)) (r : K) :
    vacuumMap K h (Finsupp.single i r) = Finsupp.single j r := by
  rw [vacuumMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact vacuumSpace_single_eq_single _ _ r

/-- The maps `vacuumMap` compose. -/
theorem vacuumMap_comp {α β γ : Type} (h : IsEmpty α → IsEmpty β) (h' : IsEmpty β → IsEmpty γ) :
    vacuumMap K h' ∘ₗ vacuumMap K h = vacuumMap K (h' ∘ h) :=
  Finsupp.lhom_ext fun i r => by
    rw [LinearMap.comp_apply, vacuumMap_single h i (PLift.map h i),
      vacuumMap_single h' _ (PLift.map (h' ∘ h) i), vacuumMap_single (h' ∘ h) i (PLift.map _ i)]

/-- The map `vacuumMap` of an implication from `IsEmpty α` to itself is the identity. -/
theorem vacuumMap_self {α : Type} (h : IsEmpty α → IsEmpty α) : vacuumMap K h = LinearMap.id :=
  Finsupp.lhom_ext fun i r => vacuumMap_single h i i r

/-- The identification `VacuumSpace K α ≃ VacuumSpace K β` of two types that are empty together. -/
def vacuumEquiv {α β : Type} (h : IsEmpty α → IsEmpty β) (h' : IsEmpty β → IsEmpty α) :
    VacuumSpace K α ≃ₗ[K] VacuumSpace K β :=
  LinearEquiv.ofLinearMap (vacuumMap K h) (vacuumMap K h')
    ((vacuumMap_comp K h' h).trans (vacuumMap_self K _))
    ((vacuumMap_comp K h h').trans (vacuumMap_self K _))

/-- The index types of the vacuum modules of a disjoint union and of its two pieces: the union is
empty exactly when both pieces are. -/
def vacuumIndexEquiv {M N L : XManifold.{0} X x n} (D : M.DisjointUnion N L) :
    PLift (IsEmpty L.M) ≃ PLift (IsEmpty M.M) × PLift (IsEmpty N.M) where
  toFun l := (⟨⟨fun m => l.down.false (D.i m)⟩⟩, ⟨⟨fun m => l.down.false (D.j m)⟩⟩)
  invFun p := ⟨⟨fun l => by
    rcases (Set.ext_iff.1 D.isCompl_range.sup_eq_top l).2 trivial with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact p.1.down.false m
    · exact p.2.down.false m⟩⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- The identification of the vacuum module of a disjoint union with the tensor product of the
vacuum modules of the pieces: `K ≅ K ⊗ K` when everything is empty, `0 ≅ 0` otherwise. -/
def vacuumTensorIso {M N L : XManifold.{0} X x n} (D : M.DisjointUnion N L) :
    VacuumSpace K L.M ≃ₗ[K] VacuumSpace K M.M ⊗[K] VacuumSpace K N.M :=
  (Finsupp.domLCongr (vacuumIndexEquiv X x n D)).trans (finsuppTensorFinsupp' K _ _).symm

variable {X x n K} in
/-- The identification `vacuumTensorIso` carries a basis vector to the tensor product of any two
basis vectors. -/
theorem vacuumTensorIso_single {M N L : XManifold.{0} X x n} (D : M.DisjointUnion N L)
    (l : PLift (IsEmpty L.M)) (a : PLift (IsEmpty M.M)) (b : PLift (IsEmpty N.M)) (r : K) :
    vacuumTensorIso X x n K D (Finsupp.single l r) = Finsupp.single a 1 ⊗ₜ Finsupp.single b r := by
  rw [vacuumTensorIso, LinearEquiv.trans_apply, Finsupp.domLCongr_single,
    finsuppTensorFinsupp'_symm_single_eq_single_one_tmul, vacuumSpace_single_eq_single _ a,
    vacuumSpace_single_eq_single _ b]

/-- The homomorphism of an X-cobordism `W` in the vacuum theory: the identification of the vacuum
modules of its two bases when `W` is empty, and zero otherwise. -/
def vacuumTau (W : XCobordism.{0} X x n) :
    VacuumSpace K W.xBase₀.M →ₗ[K] VacuumSpace K W.xBase₁.M :=
  open Classical in
  if h : IsEmpty W.W then vacuumMap K fun _ => ⟨fun m => h.false (W.incl₁ m)⟩ else 0

variable {X x n} in
/-- The homomorphism `vacuumTau` of an empty X-cobordism carries a basis vector to any basis
vector with the same coefficient. -/
theorem vacuumTau_single (W : XCobordism.{0} X x n) (h : IsEmpty W.W)
    (i : PLift (IsEmpty W.xBase₀.M)) (j : PLift (IsEmpty W.xBase₁.M)) (r : K) :
    vacuumTau X x n K W (Finsupp.single i r) = Finsupp.single j r := by
  rw [vacuumTau, dif_pos h]
  exact vacuumMap_single _ i j r

variable {X x n} in
/-- The homomorphism `vacuumTau` of a non-empty X-cobordism is zero. -/
theorem vacuumTau_of_not_isEmpty (W : XCobordism.{0} X x n) (h : ¬ IsEmpty W.W) :
    vacuumTau X x n K W = 0 := by
  rw [vacuumTau, dif_neg h]

/-- The HQFT that vanishes on every non-empty X-manifold: `A_M = K` when `M` is empty and `A_M = 0`
otherwise; `τ(W)` is the identity of `K` when `W` is empty and zero otherwise. -/
def vacuumHQFT : HQFT.{0} X x n K where
  space M := ModuleCat.of K (VacuumSpace K M.M)
  act f := vacuumEquiv K f.toDiffeomorph.toEquiv.isEmpty_congr.1
    f.toDiffeomorph.toEquiv.isEmpty_congr.2
  τ W := vacuumTau X x n K W
  projective M := inferInstanceAs (Module.Projective K (VacuumSpace K M.M))
  finite M := inferInstanceAs (Module.Finite K (VacuumSpace K M.M))
  act_comp f g h _ := LinearEquiv.toLinearMap_injective (vacuumMap_comp K _ _).symm
  act_isotopic f g _ := rfl
  tensorIso D := vacuumTensorIso X x n K D
  tensorIso_natural D D' f g h _ _ := Finsupp.lhom_ext fun l r => by
    have a := (vacuumIndexEquiv X x n D l).1
    have b := (vacuumIndexEquiv X x n D l).2
    have a' : PLift (IsEmpty _) := ⟨f.toDiffeomorph.toEquiv.isEmpty_congr.1 a.down⟩
    have b' : PLift (IsEmpty _) := ⟨g.toDiffeomorph.toEquiv.isEmpty_congr.1 b.down⟩
    have l' : PLift (IsEmpty _) := ⟨h.toDiffeomorph.toEquiv.isEmpty_congr.1 l.down⟩
    change vacuumTensorIso X x n K D' (vacuumMap K _ (Finsupp.single l r)) =
      TensorProduct.map (vacuumMap K _) (vacuumMap K _)
        (vacuumTensorIso X x n K D (Finsupp.single l r))
    rw [vacuumMap_single _ l l', vacuumTensorIso_single D' l' a' b', vacuumTensorIso_single D l a b,
      TensorProduct.map_tmul, vacuumMap_single _ a a', vacuumMap_single _ b b']
  tensorIso_swap D D' _ _ := Finsupp.lhom_ext fun l r => by
    have a := (vacuumIndexEquiv X x n D l).1
    have b := (vacuumIndexEquiv X x n D l).2
    change vacuumTensorIso X x n K D' (Finsupp.single l r) =
      TensorProduct.comm K _ _ (vacuumTensorIso X x n K D (Finsupp.single l r))
    rw [vacuumTensorIso_single D' l b a, vacuumTensorIso_single D l a b, TensorProduct.comm_tmul,
      ← Finsupp.smul_single_one _ r, ← Finsupp.smul_single_one _ r, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
  tensorIso_assoc D₁ D₂ E₁ E₂ _ _ _ := Finsupp.lhom_ext fun l r => by
    have ab := (vacuumIndexEquiv X x n D₂ l).1
    have a := (vacuumIndexEquiv X x n D₁ ab).1
    have b := (vacuumIndexEquiv X x n D₁ ab).2
    have c := (vacuumIndexEquiv X x n D₂ l).2
    have bc := (vacuumIndexEquiv X x n E₂ l).2
    change TensorProduct.assoc K _ _ _ (TensorProduct.map (vacuumTensorIso X x n K D₁).toLinearMap
        LinearMap.id (vacuumTensorIso X x n K D₂ (Finsupp.single l r))) =
      TensorProduct.map LinearMap.id (vacuumTensorIso X x n K E₁).toLinearMap
        (vacuumTensorIso X x n K E₂ (Finsupp.single l r))
    rw [vacuumTensorIso_single D₂ l ab c, vacuumTensorIso_single E₂ l a bc, TensorProduct.map_tmul,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
      LinearEquiv.coe_coe, vacuumTensorIso_single D₁ ab a b, vacuumTensorIso_single E₁ bc b c,
      TensorProduct.assoc_tmul]
  unitIso M h := LinearEquiv.ofLinearMap (Finsupp.lapply ⟨h⟩) (Finsupp.lsingle ⟨h⟩)
    (LinearMap.ext fun r => Finsupp.single_eq_same)
    (Finsupp.lhom_ext fun i r => by
      rw [LinearMap.comp_apply, Finsupp.lapply_apply, Finsupp.lsingle_apply, LinearMap.id_apply,
        Subsingleton.elim i ⟨h⟩, Finsupp.single_eq_same])
  tensorIso_unit_right D hN e _ := Finsupp.lhom_ext fun l r => by
    have a := (vacuumIndexEquiv X x n D l).1
    change TensorProduct.rid K _ (TensorProduct.map LinearMap.id (Finsupp.lapply ⟨hN⟩)
      (vacuumTensorIso X x n K D (Finsupp.single l r))) = vacuumMap K _ (Finsupp.single l r)
    rw [vacuumTensorIso_single D l a ⟨hN⟩, TensorProduct.map_tmul, LinearMap.id_apply,
      Finsupp.lapply_apply, Finsupp.single_eq_same, TensorProduct.rid_tmul, Finsupp.smul_single,
      smul_eq_mul, mul_one, vacuumMap_single _ l a]
  tensorIso_unit_left D hM e _ := Finsupp.lhom_ext fun l r => by
    have b := (vacuumIndexEquiv X x n D l).2
    change TensorProduct.lid K _ (TensorProduct.map (Finsupp.lapply ⟨hM⟩) LinearMap.id
      (vacuumTensorIso X x n K D (Finsupp.single l r))) = vacuumMap K _ (Finsupp.single l r)
    rw [vacuumTensorIso_single D l ⟨hM⟩ b, TensorProduct.map_tmul, LinearMap.id_apply,
      Finsupp.lapply_apply, Finsupp.single_eq_same, TensorProduct.lid_tmul, one_smul,
      vacuumMap_single _ l b]
  τ_natural {W W'} F := by
    change vacuumTau X x n K W' ∘ₗ vacuumMap K _ = vacuumMap K _ ∘ₗ vacuumTau X x n K W
    by_cases hW : IsEmpty W.W
    · have hW' : IsEmpty W'.W := F.toDiffeomorph.toEquiv.isEmpty_congr.1 hW
      refine Finsupp.lhom_ext fun i r => ?_
      have i' : PLift (IsEmpty W'.xBase₀.M) := ⟨⟨fun m => hW'.false (W'.incl₀ m)⟩⟩
      have j : PLift (IsEmpty W.xBase₁.M) := ⟨⟨fun m => hW.false (W.incl₁ m)⟩⟩
      have j' : PLift (IsEmpty W'.xBase₁.M) := ⟨⟨fun m => hW'.false (W'.incl₁ m)⟩⟩
      rw [LinearMap.comp_apply, LinearMap.comp_apply, vacuumMap_single _ i i',
        vacuumTau_single K W' hW' i' j', vacuumTau_single K W hW i j, vacuumMap_single _ j j']
    · have hW' : ¬ IsEmpty W'.W := fun h => hW (F.toDiffeomorph.toEquiv.isEmpty_congr.2 h)
      rw [vacuumTau_of_not_isEmpty K W hW, vacuumTau_of_not_isEmpty K W' hW',
        LinearMap.zero_comp, LinearMap.comp_zero]
  τ_disjointUnion {W₁ W₂ W} D := by
    change (vacuumTensorIso X x n K D.base₁).toLinearMap ∘ₗ vacuumTau X x n K W =
      TensorProduct.map (vacuumTau X x n K W₁) (vacuumTau X x n K W₂) ∘ₗ
        (vacuumTensorIso X x n K D.base₀).toLinearMap
    by_cases hW : IsEmpty W.W
    · have h₁ : IsEmpty W₁.W := ⟨fun w => hW.false (D.i w)⟩
      have h₂ : IsEmpty W₂.W := ⟨fun w => hW.false (D.j w)⟩
      refine Finsupp.lhom_ext fun l r => ?_
      have l' : PLift (IsEmpty W.xBase₁.M) := ⟨⟨fun m => hW.false (W.incl₁ m)⟩⟩
      have a : PLift (IsEmpty W₁.xBase₀.M) := ⟨⟨fun m => h₁.false (W₁.incl₀ m)⟩⟩
      have a' : PLift (IsEmpty W₁.xBase₁.M) := ⟨⟨fun m => h₁.false (W₁.incl₁ m)⟩⟩
      have b : PLift (IsEmpty W₂.xBase₀.M) := ⟨⟨fun m => h₂.false (W₂.incl₀ m)⟩⟩
      have b' : PLift (IsEmpty W₂.xBase₁.M) := ⟨⟨fun m => h₂.false (W₂.incl₁ m)⟩⟩
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        vacuumTau_single K W hW l l', vacuumTensorIso_single D.base₁ l' a' b',
        vacuumTensorIso_single D.base₀ l a b, TensorProduct.map_tmul,
        vacuumTau_single K W₁ h₁ a a', vacuumTau_single K W₂ h₂ b b']
    · rw [vacuumTau_of_not_isEmpty K W hW, LinearMap.comp_zero]
      obtain ⟨w⟩ := not_isEmpty_iff.1 hW
      rcases (Set.ext_iff.1 D.isCompl_range.sup_eq_top w).2 trivial with ⟨w₁, -⟩ | ⟨w₂, -⟩
      · rw [vacuumTau_of_not_isEmpty K W₁ (not_isEmpty_iff.2 ⟨w₁⟩), TensorProduct.map_zero_left,
          LinearMap.zero_comp]
      · rw [vacuumTau_of_not_isEmpty K W₂ (not_isEmpty_iff.2 ⟨w₂⟩), TensorProduct.map_zero_right,
          LinearMap.zero_comp]
  τ_gluing {W₀ W₁ W} f G := by
    change vacuumTau X x n K W ∘ₗ vacuumMap K _ =
      vacuumMap K _ ∘ₗ vacuumTau X x n K W₁ ∘ₗ vacuumMap K _ ∘ₗ vacuumTau X x n K W₀
    by_cases hW : IsEmpty W.W
    · have h₀ : IsEmpty W₀.W := ⟨fun w => hW.false (G.j₀ w)⟩
      have h₁ : IsEmpty W₁.W := ⟨fun w => hW.false (G.j₁ w)⟩
      refine Finsupp.lhom_ext fun i r => ?_
      have i' : PLift (IsEmpty W.xBase₀.M) := ⟨⟨fun m => hW.false (W.incl₀ m)⟩⟩
      have j' : PLift (IsEmpty W.xBase₁.M) := ⟨⟨fun m => hW.false (W.incl₁ m)⟩⟩
      have a : PLift (IsEmpty W₀.xBase₁.M) := ⟨⟨fun m => h₀.false (W₀.incl₁ m)⟩⟩
      have b : PLift (IsEmpty W₁.xBase₀.M) := ⟨⟨fun m => h₁.false (W₁.incl₀ m)⟩⟩
      have c : PLift (IsEmpty W₁.xBase₁.M) := ⟨⟨fun m => h₁.false (W₁.incl₁ m)⟩⟩
      simp only [LinearMap.comp_apply]
      rw [vacuumMap_single _ i i', vacuumTau_single K W hW i' j', vacuumTau_single K W₀ h₀ i a,
        vacuumMap_single _ a b, vacuumTau_single K W₁ h₁ b c, vacuumMap_single _ c j']
    · rw [vacuumTau_of_not_isEmpty K W hW, LinearMap.zero_comp]
      obtain ⟨w⟩ := not_isEmpty_iff.1 hW
      rcases (Set.ext_iff.1 G.range_union w).2 trivial with ⟨w₀, -⟩ | ⟨w₁, -⟩
      · rw [vacuumTau_of_not_isEmpty K W₀ (not_isEmpty_iff.2 ⟨w₀⟩), LinearMap.comp_zero,
          LinearMap.comp_zero, LinearMap.comp_zero]
      · rw [vacuumTau_of_not_isEmpty K W₁ (not_isEmpty_iff.2 ⟨w₁⟩), LinearMap.zero_comp,
          LinearMap.comp_zero]
  τ_cylinder {M W} C := Finsupp.lhom_ext fun i r => by
    have hW : IsEmpty W.W := ⟨fun w => i.down.false (C.toDiffeomorph.symm w).1⟩
    have i' : PLift (IsEmpty W.xBase₀.M) := ⟨⟨fun m => hW.false (W.incl₀ m)⟩⟩
    have j' : PLift (IsEmpty W.xBase₁.M) := ⟨⟨fun m => hW.false (W.incl₁ m)⟩⟩
    change vacuumTau X x n K W (vacuumMap K _ (Finsupp.single i r)) =
      vacuumMap K _ (Finsupp.single i r)
    rw [vacuumMap_single _ i i', vacuumTau_single K W hW i' j', vacuumMap_single _ i j']
  τ_homotopy W g h₀ h₁ _ e₀ e₁ _ _ := by
    change vacuumTau X x n K (XCobordism.mk W.toCobordism g h₀ h₁) ∘ₗ vacuumMap K _ =
      vacuumMap K _ ∘ₗ vacuumTau X x n K W
    by_cases hW : IsEmpty W.W
    · have hW' : IsEmpty (XCobordism.mk W.toCobordism g h₀ h₁).W := hW
      refine Finsupp.lhom_ext fun i r => ?_
      have i' : PLift (IsEmpty (XCobordism.mk W.toCobordism g h₀ h₁).xBase₀.M) := i
      have j : PLift (IsEmpty W.xBase₁.M) := ⟨⟨fun m => hW.false (W.incl₁ m)⟩⟩
      have j' : PLift (IsEmpty (XCobordism.mk W.toCobordism g h₀ h₁).xBase₁.M) := j
      rw [LinearMap.comp_apply, LinearMap.comp_apply, vacuumMap_single _ i i',
        vacuumTau_single K _ hW' i' j', vacuumTau_single K W hW i j, vacuumMap_single _ j j']
    · have hW' : ¬ IsEmpty (XCobordism.mk W.toCobordism g h₀ h₁).W := hW
      rw [vacuumTau_of_not_isEmpty K W hW, vacuumTau_of_not_isEmpty K _ hW',
        LinearMap.zero_comp, LinearMap.comp_zero]

/-- The module of a non-empty X-manifold in the theory `vacuumHQFT` is zero. -/
theorem subsingleton_space_vacuumHQFT (M : XManifold.{0} X x n) [Nonempty M.M] :
    Subsingleton ((vacuumHQFT X x n K).space M) :=
  subsingleton_vacuumSpace K M.M

/-- The homomorphism of a non-empty X-cobordism in the theory `vacuumHQFT` is zero, also when
both of its bases are empty. -/
theorem vacuumHQFT_τ_of_nonempty (W : XCobordism.{0} X x n) [Nonempty W.W] :
    (vacuumHQFT X x n K).τ W = 0 :=
  vacuumTau_of_not_isEmpty K W (not_isEmpty_of_nonempty W.W)

end HQFT.Model

end
