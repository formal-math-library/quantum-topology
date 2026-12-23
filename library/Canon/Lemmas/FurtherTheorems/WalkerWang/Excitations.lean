/-
The excitations at the ends of strings in Walker–Wang models.
-/
import Canon.Lemmas.AdditionalLemmas.WalkerWang.FiniteFamily
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathViolation
import Canon.Lemmas.FurtherTheorems.WalkerWang.StringEnergy
import Canon.Lemmas.FurtherNotions.BoundaryStrings.NumberedPaths
import Canon.Lemmas.FurtherNotions.BoundaryStrings.VertexTerms
import Canon.FurtherNotions.BoundaryStrings.Excitations

/-!
# The excitations at the ends of strings

An open string with a label other than the unit makes point excitations at its ends. It commutes
with the Hamiltonian except at its ends if it runs just above the surface or has a transparent
label. Then its energy does not grow with its length, and the excitations are deconfined.

## Main results

* `FurtherNotions.BoundaryStrings.CreatesExcitations.vertexProj_ne_iff`
* `FurtherNotions.BoundaryStrings.StringPath.createsExcitations_op`
* `FurtherNotions.BoundaryStrings.SurfacePath.commutesExceptAt_op`
* `FurtherNotions.BoundaryStrings.hasEnergyAtEndsOnly_surface`
* `FurtherTheorems.WalkerWang.BulkPath.commutesExceptAt_op`
* `FurtherTheorems.WalkerWang.BulkPath.createsDeconfinedExcitations_op`
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures FurtherTheorems.WalkerWang
  FurtherNotions.BoundaryStrings FurtherNotions.WalkerWang

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F P Q : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} {B : T.Braiding} {Γ : CombinatorialMapB D V E F}
  {L : PlaquetteCurves Γ P} {K : PlaquetteCurves Γ Q} {i : P → Q}
  {b : {dir : E → D // Γ.IsBranching dir}} {s : M}

/-- The excitations are the vertices at which the state of an operator that makes excitations is
violated. -/
theorem FurtherNotions.BoundaryStrings.CreatesExcitations.vertexProj_ne_iff
    {W : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} {u v : V}
    (h : CreatesExcitations L T B b W u v)
    {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hΩ : Ω ∈ L.groundSpace T B b)
    (h0 : Ω ≠ 0) (w : V) : T.vertexProj Γ b w (W Ω) ≠ W Ω ↔ w = u ∨ w = v :=
  h.2 Ω hΩ h0 w

/-- **The ends of an open string are excitations**, if its label is not the unit. -/
theorem FurtherNotions.BoundaryStrings.StringPath.createsExcitations_op (C : StringPath K)
    (hK : ∃ f, IsSubsystem i L K f) (hL : ∀ d, L.HasPassage d)
    (once : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p, x.2.1 = false → y.2.1 = false →
      Γ.edge x.1 = Γ.edge y.1 → x = y) (hC : C.IsOpenPath) (hs : s ≠ T.one) :
    CreatesExcitations L T B b (C.op T B b s) C.source C.target := by
  obtain ⟨f, hf⟩ := hK
  have : Finite Q := by
    have : Finite (Γ.SidePoint K.mid K.corner) := by
      first | infer_instance | (unfold CombinatorialMapB.SidePoint; infer_instance)
    exact Finite.of_injective K.start fun p q h =>
      (K.cover (K.start p)).unique ⟨0, Or.inl rfl⟩ ⟨0, Or.inl h.symm⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  -- the same curves and the same path, with the curves numbered
  let K' : PlaquetteCurves Γ (Fin n) :=
    { K with
      start := fun k => K.start (e.symm k)
      start_mid := fun k => K.start_mid (e.symm k)
      cover := fun x => by
        obtain ⟨q, hq, h⟩ := K.cover x
        obtain ⟨k, rfl⟩ := e.symm.surjective q
        exact ⟨k, hq, fun l hl => e.symm.injective (h (e.symm l) hl)⟩ }
  let C' : StringPath K' := { C with }
  have hf' : IsSubsystem (e ∘ i) L K' f := by
    have hi : (fun p => e.symm (e (i p))) = i := funext fun p => e.symm_apply_apply (i p)
    rw [← hi] at hf
    first
      | exact hf
      | exact ⟨Function.Injective.of_comp (f := e.symm) hf.1, hf.2⟩
      | (cases hf; constructor <;> assumption)
  have hop : C'.op T B b s = C.op T B b s := by
    first
      | rfl
      | (set_option smartUnfolding false in rfl)
  refine ⟨⟨n, K', e ∘ i, C', s, 1, ⟨f, hf'⟩, ⟨hC.1, hC.2⟩, rfl,
    fun Ω _ => (DFunLike.congr_fun hop Ω).symm.trans (one_smul ℂ _).symm⟩,
    fun Ω hΩ h0 w => ⟨fun h => ?_, ?_⟩⟩
  · by_contra! hw
    exact h (vertexProj_apply_eq_of_commute (C.commute_op_vertexProj T B b s hw.1 hw.2) hΩ)
  · obtain ⟨h, h'⟩ := C.vertexProj_op_ne_of_ne hL once hC.1 hC.2 hs hΩ h0
    rintro (rfl | rfl)
    exacts [h, h']

/-- **A string just above the surface** commutes with the Hamiltonian except at its ends. -/
theorem FurtherNotions.BoundaryStrings.SurfacePath.commutesExceptAt_op
    {Y : Type*} [TopologicalSpace Y] {S : LatticeIn L Y} {q : Q} (C : SurfacePath S K i q)
    (once : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p, x.2.1 = false → y.2.1 = false →
      Γ.edge x.1 = Γ.edge y.1 → x = y) :
    CommutesExceptAt L T B b (C.op T B b s) C.source C.target where
  vertexProj _ h h' := C.commute_op_vertexProj T B b s h h'
  plaquetteOp p h h' := SurfacePath.commute_op_plaquetteOp T B b once s
    ((C.mem_sourceCells p).not.2 h) ((C.mem_targetCells p).not.2 h')

/-- The strings just above the surface cost energy at their ends only. -/
theorem FurtherNotions.BoundaryStrings.hasEnergyAtEndsOnly_surface :
    HasEnergyAtEndsOnly T B s true := by
  intro D V E F P Q X _ _ _ _ _ _ _ _ Γ L K i S C b hC hne Ω hΩ
  rw [Set.ncard_pair hne.2, Nat.cast_ofNat]
  obtain ⟨q, C, rfl⟩ := hC
  exact C.inner_hamiltonian_op_le hΩ

/-- The operator of an open string whose type costs energy at its ends only lays such a string. -/
theorem FurtherNotions.BoundaryStrings.StringPath.laysDeconfinedString_op {X : Type*}
    [TopologicalSpace X] {S : LatticeIn L X} {C : StringPath K} {w : Bool} (hC : C.RunsIn S i w)
    (hne : C.IsOpenPath) (hs : HasEnergyAtEndsOnly T B s w) :
    LaysDeconfinedString S T B b (C.op T B b s) C.source C.target := by
  cases w with
  | false =>
    obtain ⟨C, rfl⟩ := hC
    obtain ⟨n, K', i', C', h₁, h₂, h₃, h⟩ := C.exists_fin (M := M)
    exact ⟨n, K', i', C'.toStringPath, false, s, 1, ⟨C', rfl⟩, ⟨h₃.not.2 hne.1, h₁ ▸ h₂ ▸ hne.2⟩,
      by rw [h₁, h₂], hs, fun Ω _ => by rw [one_smul, h]⟩
  | true =>
    obtain ⟨q, C, rfl⟩ := hC
    obtain ⟨n, K', i', q', C', h₁, h₂, h₃, h⟩ := C.exists_fin (M := M)
    exact ⟨n, K', i', C'.toStringPath, true, s, 1, ⟨q', C', rfl⟩,
      ⟨h₃.not.2 hne.1, h₁ ▸ h₂ ▸ hne.2⟩, by rw [h₁, h₂], hs, fun Ω _ => by rw [one_smul, h]⟩

/-- **The ends of an open string just above the surface** are excitations of a deconfined type, if
its label is not the unit. -/
theorem FurtherNotions.BoundaryStrings.SurfacePath.createsExcitations_op {X : Type*}
    [TopologicalSpace X] {S : LatticeIn L X} {q : Q} (C : SurfacePath S K i q)
    (hK : ∃ f, IsSubsystem i L K f) (hL : ∀ d, L.HasPassage d)
    (once : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p, x.2.1 = false → y.2.1 = false →
      Γ.edge x.1 = Γ.edge y.1 → x = y) (hC : C.IsOpenPath) (hs : s ≠ T.one) :
    CreatesExcitations L T B b (C.op T B b s) C.source C.target ∧
      LaysDeconfinedString S T B b (C.op T B b s) C.source C.target :=
  ⟨C.toStringPath.createsExcitations_op hK hL once hC hs,
    StringPath.laysDeconfinedString_op (w := true) ⟨q, C, rfl⟩ hC hasEnergyAtEndsOnly_surface⟩

namespace FurtherTheorems.WalkerWang.BulkPath

variable (C : BulkPath L K i) (once : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p, x.2.1 = false →
  y.2.1 = false → Γ.edge x.1 = Γ.edge y.1 → x = y)
include once

/-- **A transparent string** commutes with the Hamiltonian except at its ends. -/
theorem commutesExceptAt_op (hs : IsTransparent B s) :
    CommutesExceptAt L T B b (C.op T B b s) C.source C.target where
  vertexProj _ h h' := C.commute_op_vertexProj T B b s h h'
  plaquetteOp p h h' := C.commute_op_plaquetteOp once hs
    ((C.mem_sourceCells p).not.2 h) ((C.mem_targetCells p).not.2 h')

end FurtherTheorems.WalkerWang.BulkPath

/-- Transparent strings in the bulk cost energy at their ends only. -/
theorem FurtherNotions.BoundaryStrings.hasEnergyAtEndsOnly_bulk (hs : IsTransparent B s) :
    HasEnergyAtEndsOnly T B s false := by
  intro D V E F P Q X _ _ _ _ _ _ _ _ Γ L K i S C b hC hne Ω hΩ
  rw [Set.ncard_pair hne.2, Nat.cast_ofNat]
  obtain ⟨C, rfl⟩ := hC
  exact C.inner_hamiltonian_op_le hΩ S.once hs

namespace FurtherTheorems.WalkerWang.BulkPath

/-- **The ends of an open transparent string are deconfined excitations**, if its label is not the
unit. -/
theorem createsDeconfinedExcitations_op {X : Type*} [TopologicalSpace X] (S : LatticeIn L X)
    (C : BulkPath L K i) (hC : C.IsOpenPath) (hs : s ≠ T.one) (hs' : IsTransparent B s) :
    CreatesDeconfinedExcitations L T B b (C.op T B b s) C.source C.target :=
  ⟨C.commutesExceptAt_op S.once hs',
    C.createsExcitations_op C.isSubsystem S.hasPassage S.once hC hs,
    StringPath.laysDeconfinedString_op (w := false) ⟨C, rfl⟩ hC (hasEnergyAtEndsOnly_bulk hs')⟩

end FurtherTheorems.WalkerWang.BulkPath
