import Canon.Lemmas.FurtherTheory.StolzTeichner.PartTwist

/-!
# Free families on a part of the parameter space

## Main results

* `FurtherTheory.ModuleSheaf.IsFreeOn.cut`: a free family stays free if it is cut to all parameters.
* `FurtherTheory.Bordism.Over.within_le_source`, `FurtherTheory.Bordism.Over.within_le_target`:
  where a bordism lies in a part of the target, so do its ends.
* `FurtherTheory.Bordism.Over.within_eq_top`, `FurtherTheory.Bordism.Over.within_eq_bot`: the same
  parameters for a bordism with a constant map.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

open ModuleSheaf Bordism.Over

variable {S : CSManifold.{u}}

theorem indicator_smul_of_le {V : ModuleSheaf S} {K L : Clopens S.space} (h : K ≤ L)
    {U : Opens S.space} (x : V.sections U) :
    indicator K U • indicator L U • x = indicator K U • x := by
  rw [smul_smul, indicator_mul, inf_eq_left.2 h]

theorem ModuleSheaf.IsFreeOn.cut {V : ModuleSheaf S} {v : V.sections ⊤} (hv : V.IsFreeOn v)
    {K : Clopens S.space} (hK : K = ⊤) {h : v ∈ (V.cutSections K).sections ⊤} :
    (V.cut K).IsFreeOn ⟨v, h⟩ := by
  intro U
  let := S.functionsTopology U
  have e : Function.Surjective (Subtype.val : (V.cutSections K).sections U → V.sections U) :=
    fun x => ⟨⟨x, by
      change indicator K U • x = x
      rw [hK, indicator_of_le le_top, one_smul]⟩, rfl⟩
  let φ := Topology.IsEmbedding.subtypeVal.toHomeomorphOfSurjective e
  have e' : (fun a : S.functions U => a • (V.cut K).restrict (le_top : U ≤ ⊤) ⟨v, h⟩) =
      φ.symm ∘ fun a : S.functions U => a • V.restrict (le_top : U ≤ ⊤) v :=
    funext fun a => (φ.symm_apply_apply _).symm
  rw [e']
  exact φ.symm.isHomeomorph.comp (hv U)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] {P : Clopens X} {A₀ A₁ : Collar.Over I X S}

theorem Bordism.Over.within_le_source (B : Bordism.Over A₀ A₁) :
    B.within P ≤ (refl A₀).within P :=
  (within_glue (.reflLeft B)).trans_le inf_le_right

theorem Bordism.Over.within_le_target (B : Bordism.Over A₀ A₁) :
    B.within P ≤ (refl A₁).within P :=
  (within_glue (.reflRight B)).trans_le inf_le_left

variable {B : Bordism.Over A₀ A₁} {x : X}

theorem Bordism.Over.within_eq_top (hB : B.toTarget = .const _ I x) (hx : x ∈ P) :
    B.within P = ⊤ :=
  top_unique fun _ _ => mem_within.2 fun _ _ => hB ▸ CSManifold.SmoothMap.mem_preimage_const.2 hx

theorem Bordism.Over.within_eq_bot (hB : B.toTarget = .const _ I x) (hx : x ∉ P)
    (h : ∀ s, ∃ x : B.toBordism.core, B.toBordism.surface.proj x = s) : B.within P = ⊥ :=
  eq_bot_iff.2 fun s hs =>
    let ⟨y, hy⟩ := h s
    hx (CSManifold.SmoothMap.mem_preimage_const.1 (hB ▸ mem_within.1 hs y hy))

end FurtherTheory

end
