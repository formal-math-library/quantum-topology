/-
Deconfined pairs of point excitations in Walker–Wang models.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.Excitations
import Canon.Lemmas.FurtherTheorems.WalkerWang.GrowingEnergy
import Canon.Lemmas.FurtherNotions.BoundaryStrings.StringSource
import Canon.Lemmas.FurtherNotions.BoundaryStrings.ViolatedEnds
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.GroundDimension

/-!
# Deconfined pairs of point excitations

In the bulk a string costs energy at its ends only, however long it is, if and only if its label is
transparent. So a string with an end inside the region makes a deconfined pair if and only if its
label is transparent. In the model of a modular category every deconfined pair is pinned to the
boundary surface.

## Main results

* `FurtherNotions.BoundaryStrings.hasEnergyAtEndsOnly_bulk_iff`
* `FurtherNotions.BoundaryStrings.hasEnergyAtEndsOnly_iff_exists`
* `FurtherNotions.BoundaryStrings.createsDeconfinedExcitations_op_iff`
* `FurtherNotions.BoundaryStrings.CreatesDeconfinedExcitations.exists_mem_outside`
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures FurtherTheorems.WalkerWang
  FurtherNotions.WalkerWang

namespace FurtherNotions.BoundaryStrings

universe u

section Ends

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F P Q Q' : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} {B : T.Braiding} {Γ : CombinatorialMapB D V E F}
  {L : PlaquetteCurves Γ P} {K : PlaquetteCurves Γ Q} {K' : PlaquetteCurves Γ Q'}
  {b : {dir : E → D // Γ.IsBranching dir}} {s s' : M} {a : ℂ}
  {W : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} {u v : V}
  {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}

/-- If the operator of a string makes excitations, then the string is open, they are its ends, and
its label is not the unit. -/
theorem CreatesExcitations.isOpenPath (h : CreatesExcitations L T B b W u v)
    (hΩ : Ω ∈ L.groundSpace T B b) (h0 : Ω ≠ 0) {C : StringPath K}
    (hW : W Ω = a • C.op T B b s Ω) :
    C.IsOpenPath ∧ s(u, v) = s(C.source, C.target) ∧ s ≠ T.one := by
  have huv : u ≠ v := by
    obtain ⟨⟨n, K', i', C', s', a', -, hC', he, -⟩, -⟩ := h
    rintro rfl
    exact hC'.2 (Sym2.mk_isDiag_iff.1 (he ▸ Sym2.mk_isDiag_iff.2 rfl))
  obtain ⟨h₁, h₂, h₃⟩ := C.ends_of_vertexProj_op_ne (vertexProj_of_mem_groundSpace hΩ) huv
    fun w hw h' => (h.vertexProj_ne_iff hΩ h0 w).2 hw (by rw [hW, map_smul, h'])
  exact ⟨⟨h₁, h₂⟩, h₃⟩

/-- The label of a string is determined by the state that it makes of a ground state, up to the
sense of the string. -/
theorem StringPath.eq_or_eq_dual (hL : ∀ d, L.HasPassage d) (once : ∀ p, ∀ x ∈ L.loop p,
    ∀ y ∈ L.loop p, x.2.1 = false → y.2.1 = false → Γ.edge x.1 = Γ.edge y.1 → x = y)
    (hΩ : Ω ∈ L.groundSpace T B b) (h0 : Ω ≠ 0) {C : StringPath K} (hC : C.IsOpenPath)
    {C' : StringPath K'} (hC' : C'.IsOpenPath) (hs : s ≠ T.one)
    (he : s(C.source, C.target) = s(C'.source, C'.target))
    (h : C.op T B b s Ω = a • C'.op T B b s' Ω) : s = s' ∨ s = T.dual s' := by
  have hadm := vertexProj_of_mem_groundSpace hΩ
  have hv : C.source = Γ.vert (Γ.flip C.start.1) := C.source_eq
  obtain ⟨c, hc, hempty⟩ := C.exists_config_op_source (s := s) (B := B) hC.1 hC.2 hs hadm
    (emptyPart_ne_zero B b hL once hadm (fun p _ => plaquetteOp_of_mem_groundSpace hΩ p) h0)
  have h₁ := (C.exists_config_of_op_apply_ne_zero hC.1 hC.2 hadm hc).1
  obtain ⟨h₂, h₃⟩ := C'.exists_config_of_op_apply_ne_zero hC'.1 hC'.2 hadm (c' := c) (s := s')
    fun h' => hc (by rw [h, PiLp.smul_apply, h', smul_zero])
  rw [hv] at h₁ hempty
  rw [eq_dartLabel_of_config B K.trivalent h₁ hempty]
  obtain he | he := Sym2.mem_iff.1 (he ▸ Sym2.mem_mk_left C.source C.target)
  · rw [← he, hv] at h₂
    exact .inl (eq_dartLabel_of_config B K.trivalent h₂ hempty).symm
  · rw [← he, hv] at h₃
    exact .inr (eq_dartLabel_of_config B K.trivalent h₃ hempty).symm

end Ends

/-- The Walker–Wang model of a modular category has a ground state. -/
theorem exists_groundState_of_isNondegenerate {M D : Type u} [Fintype M] [DecidableEq M]
    {T : FusionTheory M} {B : T.Braiding} {V E F P : Type*} [Fintype D] [DecidableEq D] [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P] {Γ : CombinatorialMapB D V E F}
    (L : PlaquetteCurves Γ P) (b : {dir : E → D // Γ.IsBranching dir}) (hB : B.IsNondegenerate) :
    ∃ Ω ∈ L.groundSpace T B b, Ω ≠ 0 := by
  have := Fintype.ofFinite (Quot L.AreAdjacent)
  have h₀ : (Finset.univ : Finset M).Nonempty := ⟨T.one, Finset.mem_univ _⟩
  refine (Submodule.ne_bot_iff (L.groundSpace T B b)).1 fun h => ?_
  have h₁ := finrank_groundSpace_eq_prod (T := T) L b hB
  rw [h, finrank_bot, Nat.cast_zero] at h₁
  exact h₁.not_lt (Finset.prod_pos fun c _ => Finset.sum_pos (fun a _ => zpow_pos (div_pos
    (pow_pos (T.qdim_pos a) 2) (Finset.sum_pos (fun a _ => mul_pos (T.qdim_pos a) (T.qdim_pos a))
      h₀)) _) h₀)

variable {M : Type} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding} {s : M}

/-- In the bulk strings cost energy at their ends only if and only if the label is transparent. -/
theorem hasEnergyAtEndsOnly_bulk_iff : HasEnergyAtEndsOnly T B s false ↔ IsTransparent B s :=
  ⟨fun h => isTransparent_of_inner_hamiltonian_le (fun n => (2 : ℕ) + n) fun S C b h₁ h₂ =>
    Set.ncard_pair h₂ ▸ h S C.toStringPath b ⟨C, rfl⟩ ⟨h₁, h₂⟩, hasEnergyAtEndsOnly_bulk⟩

/-- **The energy is independent of the separation** of the ends already if it has any bound that
depends on the number of the two-cells at the ends alone. -/
theorem hasEnergyAtEndsOnly_iff_exists {w : Bool} : HasEnergyAtEndsOnly T B s w ↔
    ∃ c : ℕ → ℝ, ∀ {D V E F P Q X : Type} [Fintype D]
      [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
      [TopologicalSpace X] {Γ : CombinatorialMapB D V E F} {L : PlaquetteCurves Γ P}
      {K : PlaquetteCurves Γ Q} {i : P → Q} (S : LatticeIn L X) (C : StringPath K)
      (b : {dir : E → D // Γ.IsBranching dir}), C.RunsIn S i w → C.IsOpenPath →
        ∀ Ω ∈ L.groundSpace T B b,
          (inner ℂ (C.op T B b s Ω) (L.hamiltonian T B b (C.op T B b s Ω))).re ≤
            (c {p | C.source ∈ L.plaquetteVertices p ∨ C.target ∈ L.plaquetteVertices p}.ncard
              - (Fintype.card V + Fintype.card P)) * ‖C.op T B b s Ω‖ ^ 2 := by
  refine ⟨fun h => ⟨fun n => (2 : ℕ) + n, fun S C b hC hne =>
    Set.ncard_pair hne.2 ▸ h S C b hC hne⟩, fun ⟨c, hc⟩ => ?_⟩
  cases w with
  | false => exact hasEnergyAtEndsOnly_bulk (isTransparent_of_inner_hamiltonian_le c
      fun S C b h₁ h₂ => hc S C.toStringPath b ⟨C, rfl⟩ ⟨h₁, h₂⟩)
  | true => exact hasEnergyAtEndsOnly_surface

variable {D : Type} {V E F P Q X : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] [TopologicalSpace X] {Γ : CombinatorialMapB D V E F}
  {L : PlaquetteCurves Γ P} {K : PlaquetteCurves Γ Q} {i : P → Q}
  {b : {dir : E → D // Γ.IsBranching dir}} {S : LatticeIn L X} {u v w : V}
  {W : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
  {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}

/-- A deconfined pair lies on the boundary surface, or its string has a transparent label. -/
theorem CreatesDeconfinedExcitations.exists_isTransparent
    (h : CreatesDeconfinedExcitations L T B b W u v S) (hΩ : Ω ∈ L.groundSpace T B b) (h0 : Ω ≠ 0)
    (hw : w = u ∨ w = v) (hS : ∀ g : L.Gap, Γ.vert g.1 = w → Quot.mk L.AreAdjacent g ∉ S.outside) :
    ∃ (n : ℕ) (K : PlaquetteCurves Γ (Fin n)) (C : StringPath K) (s : M) (a : ℂ),
      C.IsOpenPath ∧ s(u, v) = s(C.source, C.target) ∧ s ≠ T.one ∧ IsTransparent B s ∧
        W Ω = a • C.op T B b s Ω := by
  obtain ⟨-, h, n, K, i, C, p, s, a, hC, hC', he, hs, hW⟩ := h
  obtain ⟨-, -, hs'⟩ := h.isOpenPath hΩ h0 (hW Ω hΩ)
  cases p with
  | false => exact ⟨n, K, C, s, a, hC', he, hs', hasEnergyAtEndsOnly_bulk_iff.1 hs, hW Ω hΩ⟩
  | true =>
    obtain ⟨q, C, rfl⟩ := hC
    obtain ⟨g, hg, hg'⟩ := C.exists_mem_outside (Sym2.mem_iff.1 (he ▸ Sym2.mem_iff.2 hw))
    exact absurd hg' (hS g hg)

/-- **A string with an end inside the region** makes deconfined excitations if and only if its label
is transparent, however short the string is, in a lattice with a ground state. -/
theorem createsDeconfinedExcitations_op_iff (C : BulkPath L K i) (hC : C.IsOpenPath)
    (hs : s ≠ T.one) (hΩ : Ω ∈ L.groundSpace T B b) (h0 : Ω ≠ 0) (hw : w = C.source ∨ w = C.target)
    (hS : ∀ g : L.Gap, Γ.vert g.1 = w → Quot.mk L.AreAdjacent g ∉ S.outside) :
    CreatesDeconfinedExcitations L T B b (C.op T B b s) C.source C.target S ↔
      IsTransparent B s := by
  refine ⟨fun h => ?_, C.createsDeconfinedExcitations_op S hC hs⟩
  obtain ⟨n, K', C', s', a, hC', he, -, hs', hop⟩ := h.exists_isTransparent hΩ h0 hw hS
  obtain rfl | rfl := StringPath.eq_or_eq_dual S.hasPassage S.once hΩ h0 hC hC' hs he hop
  exacts [hs', R_dual_mul_R B hs']

/-- **Pinned to the boundary.** In the model of a modular category every deconfined pair of point
excitations lies on the boundary surface. -/
theorem CreatesDeconfinedExcitations.exists_mem_outside [Fintype P] (hB : B.IsNondegenerate)
    (h : CreatesDeconfinedExcitations L T B b W u v S) (hw : w = u ∨ w = v) :
    ∃ g : L.Gap, Γ.vert g.1 = w ∧ Quot.mk L.AreAdjacent g ∈ S.outside := by
  by_contra! hS
  obtain ⟨Ω, hΩ, h0⟩ := exists_groundState_of_isNondegenerate L b hB
  obtain ⟨n, K, C, s, a, -, -, hs, hs', -⟩ := h.exists_isTransparent hΩ h0 hw hS
  obtain ⟨a, c, hac⟩ := hB s hs
  exact hac (hs' a c)

end FurtherNotions.BoundaryStrings
