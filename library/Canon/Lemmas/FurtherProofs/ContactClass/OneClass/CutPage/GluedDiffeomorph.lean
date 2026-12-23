/-
A diffeomorphism near a compact set from finitely many parametrised pieces.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.BorderedMoves.GermGluing

/-!
# Gluing germs of diffeomorphisms

Let local diffeomorphisms `E i` carry compact sets `K i` into a manifold, and let `F i` be local
diffeomorphisms of the same parameters to another one.  If any two of the pairs have equal values
only where a change of parameter carries one to the other, then a diffeomorphism of a neighbourhood
of the union of the `E i '' K i` carries each `E i` to `F i`.

## Main definitions

* `FurtherProofs.Fits`: two pairs fit at two parameters.

## Main results

* `FurtherProofs.exists_gluedDiffeomorph`: the diffeomorphism.
-/

open Set Filter Topology
open scoped Manifold

namespace FurtherProofs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E₁ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace 𝕜 E₁] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] {E₃ : Type*}
  [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃] {H₁ : Type*} [TopologicalSpace H₁] {H₂ : Type*}
  [TopologicalSpace H₂] {H₃ : Type*} [TopologicalSpace H₃] {I₁ : ModelWithCorners 𝕜 E₁ H₁}
  {I₂ : ModelWithCorners 𝕜 E₂ H₂} {I₃ : ModelWithCorners 𝕜 E₃ H₃} {P X Y : Type*}
  [TopologicalSpace P] [ChartedSpace H₁ P] [TopologicalSpace X] [T2Space X] [ChartedSpace H₂ X]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace H₃ Y] {n : WithTop ℕ∞}

omit [T2Space X] in
/-- A map is a local diffeomorphism near each point at which it is one. -/
theorem _root_.IsLocalDiffeomorphAt.eventually {g : P → X} {z : P}
    (h : IsLocalDiffeomorphAt I₁ I₂ n g z) : ∀ᶠ y in 𝓝 z, IsLocalDiffeomorphAt I₁ I₂ n g y := by
  obtain ⟨Φ, hx, hΦ⟩ := h
  exact eventually_of_mem (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩

/-- Pairs `(E, F)` and `(E', F')` of maps *fit* at `a` and `b` if both `E a ≠ E' b` and
`F a ≠ F' b`, or if near `a` a change of parameter with `a ↦ b` carries one pair to the other. -/
def Fits (E : P → X) (F : P → Y) (E' : P → X) (F' : P → Y) (a b : P) : Prop :=
  E a ≠ E' b ∧ F a ≠ F' b ∨
    ∃ θ : P → P, ContinuousAt θ a ∧ θ a = b ∧ ∀ᶠ x in 𝓝 a, E x = E' (θ x) ∧ F x = F' (θ x)

omit [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y] in
/-- A pair of maps fits with itself at one point. -/
theorem Fits.refl (E : P → X) (F : P → Y) (a : P) : Fits E F E F a a :=
  Or.inr ⟨id, continuousAt_id, rfl, Eventually.of_forall fun _ => ⟨rfl, rfl⟩⟩

/-- Where two pairs of local diffeomorphisms fit they have equal values together. -/
theorem Fits.eventually_iff {E : P → X} {F : P → Y} {E' : P → X} {F' : P → Y} {a b : P}
    (h : Fits E F E' F' a b) (hE : ContinuousAt E a) (hF : ContinuousAt F a)
    (hE' : IsLocalDiffeomorphAt I₁ I₂ n E' b) (hF' : IsLocalDiffeomorphAt I₁ I₃ n F' b) :
    ∀ᶠ p in 𝓝 (a, b), (E p.1 = E' p.2 ↔ F p.1 = F' p.2) := by
  rcases h with ⟨h1, h2⟩ | ⟨θ, hθ, rfl, h⟩
  · have h3 : ∀ᶠ p in 𝓝 (a, b), (E p.1, E' p.2) ∈ (diagonal X)ᶜ :=
      ((hE.tendsto.comp (continuous_fst.tendsto (a, b))).prodMk_nhds
        (hE'.contMDiffAt.continuousAt.tendsto.comp (continuous_snd.tendsto (a, b)))).eventually
          (isClosed_diagonal.isOpen_compl.mem_nhds h1)
    have h4 : ∀ᶠ p in 𝓝 (a, b), (F p.1, F' p.2) ∈ (diagonal Y)ᶜ :=
      ((hF.tendsto.comp (continuous_fst.tendsto (a, b))).prodMk_nhds
        (hF'.contMDiffAt.continuousAt.tendsto.comp (continuous_snd.tendsto (a, b)))).eventually
          (isClosed_diagonal.isOpen_compl.mem_nhds h2)
    filter_upwards [h3, h4] with p h3 h4
    exact iff_of_false h3 h4
  · obtain ⟨U, hU, hUi⟩ := hE'.exists_injOn
    obtain ⟨V, hV, hVi⟩ := hF'.exists_injOn
    filter_upwards [(h.and (hθ (inter_mem hU hV))).prod_nhds (inter_mem hU hV)] with p hp
    rw [hp.1.1.1, hp.1.1.2]
    exact ⟨fun h => congrArg F' (hUi hp.1.2.1 hp.2.1 h), fun h => congrArg E'
      (hVi hp.1.2.2 hp.2.2 h)⟩

/-- **Gluing germs of diffeomorphisms along compact sets.** -/
theorem exists_gluedDiffeomorph {ι : Type*} [Finite ι] [Nonempty Y] {K : ι → Set P}
    (hK : ∀ i, IsCompact (K i)) {E : ι → P → X} {F : ι → P → Y}
    (hE : ∀ i, ∀ a ∈ K i, IsLocalDiffeomorphAt I₁ I₂ n (E i) a)
    (hF : ∀ i, ∀ a ∈ K i, IsLocalDiffeomorphAt I₁ I₃ n (F i) a)
    (h : ∀ i j, ∀ a ∈ K i, ∀ b ∈ K j,
      Fits (E i) (F i) (E j) (F j) a b ∨ Fits (E j) (F j) (E i) (F i) b a) :
    ∃ (O : Set X) (f : X → Y), IsOpen O ∧ (∀ i, E i '' K i ⊆ O) ∧
      (∀ x ∈ O, IsLocalDiffeomorphAt I₂ I₃ n f x) ∧ InjOn f O ∧
      ∀ i, ∀ᶠ a in 𝓝ˢ (K i), f (E i a) = F i a := by
  obtain ⟨O, f, hO, hKO, hf, hfi, hfE⟩ := exists_gluedGerm hK (E := E) (F := F)
    (fun i a ha => (hE i a ha).eventually.mono fun b hb => hb.map_nhds_eq')
    (fun i a ha => (hF i a ha).eventually.mono fun b hb => hb.contMDiffAt.continuousAt)
    fun i j a ha b hb => by
      rcases h i j a ha b hb with h | h
      · exact h.eventually_iff (hE i a ha).contMDiffAt.continuousAt
          (hF i a ha).contMDiffAt.continuousAt (hE j b hb) (hF j b hb)
      · filter_upwards [(continuous_swap.tendsto (a, b)).eventually
          (h.eventually_iff (hE j b hb).contMDiffAt.continuousAt
            (hF j b hb).contMDiffAt.continuousAt (hE i a ha) (hF i a ha))] with p hp
        exact eq_comm.trans (hp.trans eq_comm)
  refine ⟨O ∩ {x | IsLocalDiffeomorphAt I₂ I₃ n f x}, f, hO.inter
    (isOpen_iff_mem_nhds.2 fun x hx => hx.eventually), fun i => ?_, fun x hx => hx.2,
    hfi.mono inter_subset_left, hfE⟩
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨hKO i (mem_image_of_mem _ ha), Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
    (hE i a ha) (hF i a ha) ((hfE i).filter_mono (nhds_le_nhdsSet ha))⟩

end FurtherProofs
