/-
Manifolds with a surface of cone angle `π`, given by local equations.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RootChange

/-!
# Local equations of singular surfaces

A submanifold of codimension two along which a manifold has the cone angle `π` is given by local
equations: smooth complex functions with simple zeros which agree up to factors and complex
conjugation.  The smooth maps under which all equations have square roots are the branched double
covers; they are determined by the equations.

## Main definitions

* `FurtherProofs.Orbifold.ConeStructure J M`: the local equations.
* `Manifold.IsEquationSystem.coneStructure`: those of a closed submanifold.
* `FurtherProofs.Orbifold.ConeStructure.IsCoverAt`: branched double covers.

## Main result

* `FurtherProofs.Orbifold.ConeStructure.IsCoverAt.exists_openPartialHomeomorph`: local
  diffeomorphisms over the identity.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]

/-- A submanifold of codimension two with local equations. -/
structure ConeStructure (J : ModelWithCorners ℝ F K) (M : Type*) [TopologicalSpace M]
    [ChartedSpace K M] where
  /-- The submanifold. -/
  zeros : Set M
  /-- The index set of the equations. -/
  Index : Type
  /-- The domain of an equation. -/
  source : Index → Set M
  /-- The equations. -/
  equation : Index → M → ℂ
  isEquationSystem : IsEquationSystem J zeros source equation
  exists_mem_source (x : M) : ∃ k, x ∈ source k

variable {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M] {x : M}

/-- Off the submanifold an equation is a factor. -/
private theorem isConformalAt_one {S : Set M} {ι : Type*} {U : ι → Set M} {f : ι → M → ℂ}
    (h : IsEquationSystem J S U f) {i : ι} (hi : x ∈ U i) (hx : x ∉ S) :
    IsConformalAt J (f i) 1 x := by
  refine ⟨f i, ?_, mt (h.eq_zero_iff hi).1 hx, .inl (.of_forall fun y => (mul_one (f i y)).symm)⟩
  filter_upwards [(h.isOpen i).mem_nhds hi] with y hy
  exact (h.contMDiffOn i).contMDiffAt ((h.isOpen i).mem_nhds hy)

/-- Local equations of a closed submanifold, with the constant equation off it. -/
def _root_.Manifold.IsEquationSystem.coneStructure {S : Set M} {ι : Type} {U : ι → Set M}
    {f : ι → M → ℂ} (h : IsEquationSystem J S U f) (hS : IsClosed S) (hU : S ⊆ ⋃ i, U i) :
    ConeStructure J M where
  zeros := S
  Index := Option ι
  source i := i.elim Sᶜ U
  equation i := i.elim 1 f
  isEquationSystem :=
    { isOpen := fun
        | none => hS.isOpen_compl
        | some i => h.isOpen i
      contMDiffOn := fun
        | none => contMDiffOn_const
        | some i => h.contMDiffOn i
      eq_zero_iff := fun {i _} hx => match i with
        | none => iff_of_false one_ne_zero hx
        | some _ => h.eq_zero_iff hx
      surjective := fun {i _} hx hS => match i with
        | none => absurd hS hx
        | some _ => h.surjective hx hS
      isConformalAt := fun {i j _} hi hj => match i, j with
        | none, none => .refl _ _
        | none, some _ => (isConformalAt_one h hj hi).symm
        | some _, none => isConformalAt_one h hi hj
        | some _, some _ => h.isConformalAt hi hj }
  exists_mem_source x := by
    by_cases hx : x ∈ S
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hU hx)
      exact ⟨some i, hi⟩
    · exact ⟨none, hx⟩

namespace ConeStructure

variable (D : ConeStructure J M)

theorem eventually_contMDiffAt {k : D.Index} (hx : x ∈ D.source k) :
    ∀ᶠ z in 𝓝 x, ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (D.equation k) z := by
  filter_upwards [(D.isEquationSystem.isOpen k).mem_nhds hx] with z hz
  exact (D.isEquationSystem.contMDiffOn k).contMDiffAt ((D.isEquationSystem.isOpen k).mem_nhds hz)

theorem surjective_mfderiv {k : D.Index} (hx : x ∈ D.source k) (h0 : D.equation k x = 0) :
    Surjective (mfderiv J 𝓘(ℝ, ℂ) (D.equation k) x) :=
  D.isEquationSystem.surjective hx ((D.isEquationSystem.eq_zero_iff hx).1 h0)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {p : N → M}
  {y : N} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N' : Type*} [TopologicalSpace N']
  [ChartedSpace H' N'] {p' : N' → M} {z : N'}

/-- Near `y` the map `p` is the double cover which is branched along the zeros of the equations. -/
def IsCoverAt (I : ModelWithCorners ℝ E H) (p : N → M) (y : N) : Prop :=
  ∃ k w, p y ∈ D.source k ∧ IsRootAt I J p (D.equation k) w y

variable {D}

/-- Branched double covers are carried along local diffeomorphisms. -/
theorem IsCoverAt.comp {φ : N' → N} (h : D.IsCoverAt I p (φ z))
    (hφ : IsLocalDiffeomorphAt I' I ∞ φ z) : D.IsCoverAt I' (p ∘ φ) z := by
  obtain ⟨k, w, hk, hw⟩ := h
  exact ⟨k, _, hk, hw.comp hφ⟩

/-- Branched double covers for equivalent equations on another manifold. -/
theorem IsCoverAt.postcomp {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {K' : Type*}
    [TopologicalSpace K'] {J' : ModelWithCorners ℝ F' K'} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace K' M'] {D' : ConeStructure J' M'} {ψ : M → M'} (h : D.IsCoverAt I p y)
    (hψ : IsLocalDiffeomorphAt J J' ∞ ψ (p y)) {k : D.Index} {l : D'.Index}
    (hk : p y ∈ D.source k) (hl : ψ (p y) ∈ D'.source l)
    (he : IsConformalAt J (D'.equation l ∘ ψ) (D.equation k) (p y)) :
    D'.IsCoverAt I (ψ ∘ p) y := by
  obtain ⟨k', w, hk', hw⟩ := h
  obtain ⟨w', hw'⟩ := hw.exists_of_isConformalAt (D.isEquationSystem.isConformalAt hk hk')
  obtain ⟨w'', hw''⟩ := hw'.exists_of_isConformalAt he
  exact ⟨l, w'', hl, hw''.postcomp hψ⟩

theorem IsCoverAt.congr {q : N → M} (h : D.IsCoverAt I p y) (hq : q =ᶠ[𝓝 y] p) :
    D.IsCoverAt I q y := by
  obtain ⟨k, w, hk, hw⟩ := h
  exact ⟨k, w, hq.self_of_nhds ▸ hk, hw.congr hq⟩

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] [FiniteDimensional ℝ E']
  [I'.Boundaryless] [IsManifold I' ∞ N'] [FiniteDimensional ℝ F] [J.Boundaryless]
  [IsManifold J ∞ M]

/-- **The branched double cover is determined** up to diffeomorphisms over the identity. -/
theorem IsCoverAt.exists_openPartialHomeomorph (h : D.IsCoverAt I p y) (h' : D.IsCoverAt I' p' z)
    (e : p' z = p y) (hE : finrank ℝ E = finrank ℝ F) (hE' : finrank ℝ E' = finrank ℝ F) :
    ∃ φ : OpenPartialHomeomorph N N', y ∈ φ.source ∧ φ y = z ∧ ContMDiffOn I I' ∞ φ φ.source ∧
      ContMDiffOn I' I ∞ φ.symm φ.target ∧ ∀ u ∈ φ.source, p' (φ u) = p u := by
  obtain ⟨k, w, hk, h⟩ := h
  obtain ⟨l, w', hl, h'⟩ := h'
  rw [e] at hl
  obtain ⟨w'', h''⟩ := h.exists_of_isConformalAt (D.isEquationSystem.isConformalAt hl hk)
  exact h''.exists_openPartialHomeomorph h' e hE hE' (D.eventually_contMDiffAt hl)
    (D.surjective_mfderiv hl)

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ N'] in
/-- **The branched double cover is injective** off the submanifold. -/
theorem IsCoverAt.exists_injOn_iff (h : D.IsCoverAt I p y) (hE : finrank ℝ E = finrank ℝ F) :
    (∃ V ∈ 𝓝 y, InjOn p V) ↔ p y ∉ D.zeros := by
  obtain ⟨k, w, hk, h⟩ := h
  rw [h.exists_injOn_iff hE (D.eventually_contMDiffAt hk) (D.surjective_mfderiv hk),
    ← D.isEquationSystem.eq_zero_iff hk]

end ConeStructure

end FurtherProofs.Orbifold
