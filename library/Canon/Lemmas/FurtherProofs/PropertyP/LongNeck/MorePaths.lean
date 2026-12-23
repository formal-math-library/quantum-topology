/-
Insertions with further paths of weight zero.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.GluingFamily

/-!
# More paths

Insertions on finitely many halves are brought to one index set of paths: further paths have the
weight zero.

## Main definitions

* `FurtherProofs.PropertyP.Insertions.extend C f`: the insertions with further paths.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsRegularData.extend`: the insertions stay in general
  position.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

section Insertions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {ι κ κ' Φ : Type*}

variable (e G) in
/-- No paths. -/
def PathSystem.empty (x₀ : M) : PathSystem e G x₀ where
  source := ∅
  element := 1
  point _ := x₀
  velocity _ _ := 0
  isOpen_source := isOpen_empty
  contMDiffOn_point := fun _ h => h.2.elim
  contMDiffOn_velocity _ := fun _ h => h.2.elim
  hasVelocityAt h := h.elim
  point_zero h := h.elim
  point_one h := h.elim

namespace Insertions

/-- The insertions with further paths of weight zero. -/
def extend (C : Insertions e G ι κ Φ) (f : κ → κ') : Insertions e G ι κ' Φ where
  base := C.base
  path i := Function.extend f (C.path i) fun _ => .empty e G _
  region := C.region
  domain := C.domain
  weight i := Function.extend f (C.weight i) 0
  place := C.place

variable {C : Insertions e G ι κ Φ} {f : κ → κ'} (hf : Function.Injective f) {q : G → ℍ[ℝ]}

include hf

theorem runsIn_extend {i : ι} {O : Set M} (h : ∀ k, (C.path i k).RunsIn O) (k : κ') :
    ((C.extend f).path i k).RunsIn O := by
  by_cases hk : ∃ a, f a = k
  · obtain ⟨a, rfl⟩ := hk
    simpa [extend, hf.extend_apply] using h a
  · have h1 : (C.extend f).path i k = .empty e G _ :=
      Function.extend_apply' (C.path i) (fun _ => .empty e G _) k hk
    exact h1 ▸ fun _ h => h.elim

theorem IsAdmissible.extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    {e : Fin 4 → (x : M) → TangentSpace I x} [MulAction G M] [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] {C : Insertions e G ι κ Φ} {P : Perturbation (I := I) e q}
    (h : C.IsAdmissible P) : (C.extend f).IsAdmissible P where
  isOpen_region := h.isOpen_region
  isOpen_domain := h.isOpen_domain
  domain_subset := h.domain_subset
  disjoint_support := h.disjoint_support
  isTransportWeight i := by
    refine ⟨fun k => ?_, fun k => ?_⟩ <;> by_cases hk : ∃ a, f a = k
    · obtain ⟨a, rfl⟩ := hk
      simpa [Insertions.extend, hf.extend_apply] using (h.isTransportWeight i).contMDiff a
    · have h1 : (C.extend f).weight i k = 0 := Function.extend_apply' _ _ _ hk
      exact h1 ▸ contMDiff_const
    · obtain ⟨a, rfl⟩ := hk
      simpa [Insertions.extend, hf.extend_apply] using (h.isTransportWeight i).tsupport_subset a
    · have h1 : (C.extend f).weight i k = 0 := Function.extend_apply' _ _ _ hk
      simp [h1, tsupport]
  point_mem i k x hx hk := by
    by_cases hk' : ∃ a, f a = k
    · obtain ⟨a, rfl⟩ := hk'
      simp only [Insertions.extend, hf.extend_apply] at hk ⊢
      exact h.point_mem i a hx hk
    · have h1 : (C.extend f).weight i k = 0 := Function.extend_apply' _ _ _ hk'
      simp [h1, tsupport] at hk
  contMDiff_place := h.contMDiff_place

variable [Fintype κ] [Fintype κ']

theorem transportSum_extend (i : ι) (A : Fin 4 → M → ℍ[ℝ]) :
    transportSum q ((C.extend f).path i) ((C.extend f).weight i) A =
      transportSum q (C.path i) (C.weight i) A := funext fun x => by
  refine (Fintype.sum_of_injective f hf _ _ (fun k hk => ?_) fun k => ?_).symm
  · simp [extend, Function.extend_apply' _ _ _ hk]
  · simp [extend, hf.extend_apply]

theorem value_extend (A : Fin 4 → M → ℍ[ℝ]) (x : ι → M) :
    (C.extend f).value q A x = C.value q A x :=
  funext fun i => Prod.ext (congrFun (transportSum_extend hf i A) (x i)) rfl

variable [NormedAddCommGroup Φ]

theorem derivForm_extend (A a : Fin 4 → M → ℍ[ℝ]) (x : ι → M) :
    (C.extend f).derivForm q A a x = C.derivForm q A a x := funext fun i => by
  refine Prod.ext (Fintype.sum_of_injective f hf _ _ (fun k hk => ?_) fun k => ?_).symm rfl
  · simp [extend, Function.extend_apply' _ _ _ hk]
  · simp [extend, hf.extend_apply]

theorem derivPoints_extend [NormedSpace ℝ Φ] (A : Fin 4 → M → ℍ[ℝ]) (x : ι → M) :
    (C.extend f).derivPoints q A x = C.derivPoints q A x := by
  simp only [derivPoints, transportSum_extend hf]
  rfl

end Insertions

end Insertions

section Regular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {ι κ κ' Φ : Type*} [Fintype ι] [Fintype κ] [Fintype κ'] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {P : Perturbation (I := I) e q} {C : Insertions e G ι κ Φ} {A : Fin 4 → M → ℍ[ℝ]} {x : ι → M}
  {f : κ → κ'}

theorem IsRegularInsertion.extend (h : IsRegularInsertion he P C A x)
    (hf : Function.Injective f) : IsRegularInsertion he P (C.extend f) A x := by
  obtain ⟨p, hp, hp'⟩ := h
  refine ⟨p, ⟨hp.isLinearization, fun hJ hw => ?_⟩, ?_⟩
  · rw [Insertions.derivForm_extend hf]
    exact hp.eq_derivForm hJ hw
  · rwa [Insertions.derivPoints_extend hf]

end Regular

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ}
  {L : TwistedHalf f A c} [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] {κ : Type*}
  {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ} {V : Set N} {S : SliceTerm hf pairTwist} {ϑ : Type}
  [Fintype ϑ] {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist} {l : List (Place L.toPiece)}
  {a : ℝ} {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ}

/-- **More paths**: the same conditions with more paths are in general position. -/
theorem TwistedHalf.IsRegularData.extend (h : L.IsRegularData S V x m a l P C) {ϑ' : Type}
    [Fintype ϑ'] {g : ϑ → ϑ'} (hg : Function.Injective g) :
    L.IsRegularData S V x m a l P (C.extend g) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨{ h1 with
    isAdmissible := h1.isAdmissible.extend hg
    isAt := { h1.isAt with }
    runsIn := fun i => Insertions.runsIn_extend hg (h1.runsIn i) }, { h2 with
    isAdmissible := h2.isAdmissible.extend hg
    two_mul_card_le := fun hB hBK hBk hy => h2.two_mul_card_le hB hBK hBk fun i hi =>
      Insertions.value_extend (C := C) hg _ _ ▸ hy i hi }, fun hb hz => (h3 hb ?_).extend hg⟩
  simp only [insertionsToward, Insertions.value_extend hg] at hz
  exact hz

end FurtherProofs.PropertyP
