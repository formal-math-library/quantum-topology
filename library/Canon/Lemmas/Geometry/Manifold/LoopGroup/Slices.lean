/-
Sobolev loops in a compact Lie group form a Banach manifold with smooth group operations.
-/
import Canon.Lemmas.Analysis.SobolevCircle.Smooth
import Canon.Lemmas.Analysis.SobolevCircle.SpaceSmooth
import Canon.Lemmas.Geometry.Manifold.LoopGroup.Coordinates
import Canon.Lemmas.Geometry.Manifold.Slice.Basic
import Canon.Lemmas.Analysis.SobolevCircle.Tuple
import Mathlib.Topology.CompactOpen

/-!
# Sobolev loops in a compact Lie group

For `s > 1/2` let `G` be embedded in `ℝⁿ` by ambient coordinates `c`.  The tuples of functions of
class `H^s` with values in the image form the set of loops `c.sobolevLoops`, a submanifold of the
Banach space of all tuples with model space the tuples indexed by a basis of the Lie algebra; they
are exactly the loops whose composites with smooth functions are of class `H^s`, and multiplication
and inversion are smooth.

## Main definitions

* `LieGroup.AmbientCoordinates.sobolevLoops`, `LieGroup.AmbientCoordinates.toLoop`.

## Main results

* `LieGroup.AmbientCoordinates.nonempty_sliceAt_sobolevLoops`: the charts.
* `LieGroup.AmbientCoordinates.energy_ne_top_iff_exists_toLoop_eq`: which loops they are.
* `LieGroup.AmbientCoordinates.contMDiff_mulLoop`, `LieGroup.AmbientCoordinates.contMDiff_invLoop`:
  the operations are smooth.
-/

open Set Filter Function Topology SobolevCircle
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace LieGroup.AmbientCoordinates

open SobolevCircle.Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (c : AmbientCoordinates I G) (T : ℝ) [hT : Fact (0 < T)] {s : ℝ} (hs : 1 / 2 < s)

/-- The tuples of functions of class `H^s` with values in the image of the group. -/
def sobolevLoops : Set (Fin c.n → Space s) :=
  {u | ∀ x : AddCircle T, tupleFun hs u x ∈ range c.e}

omit [FiniteDimensional ℝ E] in
/-- The loop of an element of `sobolevLoops`. -/
def toLoop (u : c.sobolevLoops T hs) : C(AddCircle T, G) :=
  ⟨fun x => (u.2 x).choose, c.isClosedEmbedding_e.isEmbedding.isInducing.continuous_iff.2 <| by
    rw [show c.e ∘ (fun x => (u.2 x).choose) = tupleFun (T := T) hs u.1 from
      funext fun x => (u.2 x).choose_spec]
    exact map_continuous _⟩

omit [FiniteDimensional ℝ E] in
/-- The loop has the given coordinates. -/
theorem e_toLoop (u : c.sobolevLoops T hs) (x : AddCircle T) :
    c.e (c.toLoop T hs u x) = tupleFun hs u.1 x :=
  (u.2 x).choose_spec

omit [FiniteDimensional ℝ E] in
/-- The loop determines the element. -/
theorem toLoop_injective : Injective (c.toLoop T hs) := fun u v h =>
  Subtype.ext (tupleFun_injective (T := T) hs (ContinuousMap.ext fun x => by
    rw [← c.e_toLoop T hs, ← c.e_toLoop T hs, h]))

omit [FiniteDimensional ℝ E] in
/-- **Slices.** The loops of class `H^s` have slices at each of their elements, with model space
the tuples indexed by a basis of the model space of the group. -/
theorem nonempty_sliceAt_sobolevLoops (u₀ : c.sobolevLoops T hs) :
    Nonempty (Manifold.SliceAt 𝓘(ℝ, Fin c.n → Space s) (Fin (Module.finrank ℝ E) → Space s)
      (c.sobolevLoops T hs) u₀.1) := by
  refine ⟨{ U := (fun u => Sum.elim u₀.1 u) ⁻¹' {a | ∀ x : AddCircle T, tupleFun hs a x ∈ c.O}
            V := {v | ∀ x : AddCircle T, tupleFun hs v x ∈ c.B}
            proj := fun u => compVec T hs c.contDiff_toChart (Sum.elim u₀.1 u)
            param := fun v => compVec T hs c.contDiff_ofChart (Sum.elim u₀.1 v)
            isOpen_U := (isOpen_setOf_forall_tupleFun_mem hs c.isOpen_O).preimage
              ((contDiff_sumElim.comp (contDiff_const.prodMk contDiff_id)).continuous)
            isOpen_V := isOpen_setOf_forall_tupleFun_mem hs c.isOpen_B
            mem_U := fun x => ?_
            contMDiffOn_proj := ?_
            contMDiffOn_param := ?_
            proj_param := fun v hv => ?_
            param_proj := fun u hu => ?_ }⟩
  · rw [tupleFun_sumElim, ← c.e_toLoop T hs]
    exact c.mem_O _
  · exact ((contDiff_compVec hs c.contDiff_toChart).comp
      (contDiff_sumElim.comp (contDiff_const.prodMk contDiff_id))).contMDiff.contMDiffOn
  · exact ((contDiff_compVec hs c.contDiff_ofChart).comp
      (contDiff_sumElim.comp (contDiff_const.prodMk contDiff_id))).contMDiff.contMDiffOn
  · have key : ∀ x, ∃ h, c.e h = tupleFun hs (compVec T hs c.contDiff_ofChart
        (Sum.elim u₀.1 v)) x ∧ Sum.elim (c.e (c.toLoop T hs u₀ x)) (c.e h) ∈ c.O ∧
        c.toChart (Sum.elim (c.e (c.toLoop T hs u₀ x)) (c.e h)) = tupleFun hs v x := fun x => by
      simp only [tupleFun_compVec, tupleFun_sumElim, ← c.e_toLoop T hs u₀ x]
      exact c.toChart_ofChart _ _ (hv x)
    refine ⟨⟨fun x => ?_, fun x => ?_⟩, tupleFun_injective (T := T) hs
      (ContinuousMap.ext fun x => ?_)⟩
    · obtain ⟨h, h₁, -⟩ := key x
      exact ⟨h, h₁⟩
    · obtain ⟨h, h₁, h₂, -⟩ := key x
      rw [tupleFun_sumElim, ← h₁, ← c.e_toLoop T hs]
      exact h₂
    · obtain ⟨h, h₁, -, h₃⟩ := key x
      rw [tupleFun_compVec, tupleFun_sumElim, ← h₁, ← c.e_toLoop T hs]
      exact h₃
  · obtain ⟨huS, huU⟩ := hu
    have key : ∀ x, c.toChart (Sum.elim (c.e (c.toLoop T hs u₀ x)) (tupleFun hs u x)) ∈ c.B ∧
        c.ofChart (Sum.elim (c.e (c.toLoop T hs u₀ x))
          (c.toChart (Sum.elim (c.e (c.toLoop T hs u₀ x)) (tupleFun hs u x)))) =
            tupleFun hs u x := fun x => by
      obtain ⟨h, hh⟩ := huS x
      rw [← hh]
      refine c.ofChart_toChart _ _ ?_
      have := huU x
      rwa [tupleFun_sumElim, ← hh, ← c.e_toLoop T hs] at this
    refine ⟨fun x => ?_, tupleFun_injective (T := T) hs (ContinuousMap.ext fun x => ?_)⟩
    · rw [tupleFun_compVec, tupleFun_sumElim, ← c.e_toLoop T hs]
      exact (key x).1
    · simp only [tupleFun_compVec, tupleFun_sumElim, ← c.e_toLoop T hs u₀ x]
      exact (key x).2

/-- The chosen slices. -/
def sliceData (u₀ : c.sobolevLoops T hs) :
    Manifold.SliceAt 𝓘(ℝ, Fin c.n → Space s) (Fin (Module.finrank ℝ E) → Space s)
      (c.sobolevLoops T hs) u₀.1 :=
  (c.nonempty_sliceAt_sobolevLoops T hs u₀).some

/-- The smooth structure of the Sobolev loops. -/
instance : ChartedSpace (Fin (Module.finrank ℝ E) → Space s) (c.sobolevLoops T hs) :=
  Manifold.sliceChartedSpace (c.sliceData T hs)

instance : IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) ∞ (c.sobolevLoops T hs) :=
  Manifold.isManifold_slice (c.sliceData T hs)

omit [FiniteDimensional ℝ E] in
/-- The product of two loops, as a tuple. -/
theorem compVec_mul_mem (u v : c.sobolevLoops T hs) :
    compVec T hs c.contDiff_mul (Sum.elim u.1 v.1) ∈ c.sobolevLoops T hs := fun x =>
  ⟨c.toLoop T hs u x * c.toLoop T hs v x, by
    rw [tupleFun_compVec, tupleFun_sumElim, ← c.e_toLoop T hs, ← c.e_toLoop T hs, c.mul_e]⟩

omit [FiniteDimensional ℝ E] in
/-- The inverse of a loop, as a tuple. -/
theorem compVec_inv_mem (u : c.sobolevLoops T hs) :
    compVec T hs c.contDiff_inv u.1 ∈ c.sobolevLoops T hs := fun x =>
  ⟨(c.toLoop T hs u x)⁻¹, by rw [tupleFun_compVec, ← c.e_toLoop T hs, c.inv_e]⟩

/-- The pointwise product of two Sobolev loops. -/
def mulLoop (u v : c.sobolevLoops T hs) : c.sobolevLoops T hs :=
  ⟨_, c.compVec_mul_mem T hs u v⟩

/-- The pointwise inverse of a Sobolev loop. -/
def invLoop (u : c.sobolevLoops T hs) : c.sobolevLoops T hs :=
  ⟨_, c.compVec_inv_mem T hs u⟩

omit [FiniteDimensional ℝ E] in
/-- The product is pointwise. -/
theorem toLoop_mulLoop (u v : c.sobolevLoops T hs) (x : AddCircle T) :
    c.toLoop T hs (c.mulLoop T hs u v) x = c.toLoop T hs u x * c.toLoop T hs v x :=
  c.isClosedEmbedding_e.injective <| by
    rw [c.e_toLoop, ← c.mul_e, c.e_toLoop, c.e_toLoop]
    exact (tupleFun_compVec hs c.contDiff_mul _ x).trans
      (congrArg c.mul (tupleFun_sumElim hs _ _ x))

omit [FiniteDimensional ℝ E] in
/-- The inverse is pointwise. -/
theorem toLoop_invLoop (u : c.sobolevLoops T hs) (x : AddCircle T) :
    c.toLoop T hs (c.invLoop T hs u) x = (c.toLoop T hs u x)⁻¹ :=
  c.isClosedEmbedding_e.injective <| by
    rw [c.e_toLoop, ← c.inv_e, c.e_toLoop]
    exact tupleFun_compVec hs c.contDiff_inv _ x

omit [FiniteDimensional ℝ E] in
/-- Multiplication of Sobolev loops is smooth. -/
theorem contMDiff_mulLoop :
    ContMDiff (𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s).prod
        𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s)) 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) ∞
      fun p : c.sobolevLoops T hs × c.sobolevLoops T hs => c.mulLoop T hs p.1 p.2 := by
  have hv : ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) 𝓘(ℝ, Fin c.n → Space s) ∞
      (Subtype.val : c.sobolevLoops T hs → Fin c.n → Space s) :=
    Manifold.contMDiff_slice_val (c.sliceData T hs)
  have h₁ := (hv.comp (contMDiff_fst (I := 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s))
    (J := 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s)) (M := c.sobolevLoops T hs)
    (N := c.sobolevLoops T hs))).prodMk_space (hv.comp contMDiff_snd)
  have h₂ : ContDiff ℝ ∞ fun a : (Fin c.n → Space s) × (Fin c.n → Space s) =>
      compVec T hs c.contDiff_mul (Sum.elim a.1 a.2) :=
    (contDiff_compVec hs c.contDiff_mul).comp contDiff_sumElim
  refine Manifold.contMDiff_slice_of_comp_val (c.sliceData T hs)
    (f := fun p : c.sobolevLoops T hs × c.sobolevLoops T hs => c.mulLoop T hs p.1 p.2) ?_
  exact (h₂.contMDiff.comp h₁).congr fun p => rfl

omit [FiniteDimensional ℝ E] in
/-- Inversion of Sobolev loops is smooth. -/
theorem contMDiff_invLoop :
    ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) ∞
      (c.invLoop T hs) :=
  Manifold.contMDiff_slice_of_comp_val (c.sliceData T hs) (f := c.invLoop T hs)
    (((contDiff_compVec hs c.contDiff_inv).contMDiff.comp
      (Manifold.contMDiff_slice_val (c.sliceData T hs))).congr fun _ => rfl)

variable [IsManifold I ∞ G] [I.Boundaryless]

/-- **Which loops are Sobolev**: a continuous loop comes from `sobolevLoops` if and only if all
its composites with smooth functions have finite energy of order `s`. -/
theorem energy_ne_top_iff_exists_toLoop_eq (γ : C(AddCircle T, G)) :
    (∀ f : G → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → energy s (fun x => ((f (γ x) : ℝ) : ℂ)) ≠ ⊤) ↔
      ∃ u : c.sobolevLoops T hs, c.toLoop T hs u = γ := by
  constructor
  · intro h
    let γi : Fin c.n → C(AddCircle T, ℝ) := fun i => ⟨fun x => c.e (γ x) i,
      (continuous_apply i).comp (c.isClosedEmbedding_e.continuous.comp (map_continuous γ))⟩
    have hsm : ∀ i, ContMDiff I 𝓘(ℝ) ∞ fun g : G => c.e g i :=
      contMDiff_pi_space.1 c.contMDiff_e
    have hi : ∀ i, energy (T := T) s (fun x => ((γi i x : ℝ) : ℂ)) ≠ ⊤ := fun i =>
      h (fun g : G => c.e g i) (hsm i)
    let u : Fin c.n → Space s := fun i => ofFun (γi i) (hi i)
    have hu : ∀ x, tupleFun hs u x = c.e (γ x) := fun x => funext fun i => by
      have h' : toFun hs (ofFun (γi i) (hi i)) = γi i := toFun_ofFun hs _ (hi i)
      exact DFunLike.congr_fun h' x
    exact ⟨⟨u, fun x => ⟨γ x, (hu x).symm⟩⟩, ContinuousMap.ext fun x =>
      c.isClosedEmbedding_e.injective ((c.e_toLoop T hs _ x).trans (hu x))⟩
  · rintro ⟨u, rfl⟩ f hf
    obtain ⟨g, hg, hgf⟩ := Manifold.exists_contDiff_factor c.contMDiff_e c.isClosedEmbedding_e
      c.injective_mfderiv_e hf
    have h : (fun x => ((f (c.toLoop T hs u x) : ℝ) : ℂ)) =
        fun x : AddCircle T => ((toFun hs (comp T hs hg u.1) x : ℝ) : ℂ) := funext fun x => by
      rw [toFun_comp, ← c.e_toLoop T hs, hgf]
    rw [h, energy_toFun]
    exact ENNReal.pow_ne_top enorm_ne_top

end LieGroup.AmbientCoordinates
