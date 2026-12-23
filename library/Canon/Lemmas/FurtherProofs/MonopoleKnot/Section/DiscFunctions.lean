/-
Equivariant functions near a given function with discs at its zeros.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Approximation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.AtlasFunctions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.EquivariantOperations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.OrbitFunctions

/-!
# Equivariant functions near a given one

Gauge transformations multiply a function of the pairs on a slice by the character of a phase
atlas.  On a compact space of pairs, which up to gauge is a disc near each zero of the function, on
which the zero is simple, it is near an equivariant function with the same zeros and the same
derivatives.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.IsSimpleDisc`: a disc with a simple zero.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_near_of_isSimpleDisc`: the function.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MonopoleFloer Filter

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- The family `Z` is a disc of pairs around the pair of the point `x` of the space `X`, where the
function `s` has a simple zero.  It contains the pairs of nearby points, up to gauge. -/
structure IsSimpleDisc (D : SliceDatum) {X : Type*} [TopologicalSpace X]
    (p : X → MonopoleFloer.Field D.Slice) (s : MonopoleFloer.Field D.Slice → ℂ) (x : X)
    (Z : (Fin 2 → ℝ) → MonopoleFloer.Field D.Slice) : Prop where
  isSmoothFamily : IsSmoothFamily Z
  spinor_ne_zero v : (Z v).2 ≠ 0
  apply_zero : Z 0 = p x
  differentiableAt : DifferentiableAt ℝ (fun v => s (Z v)) 0
  injective_fderiv : Function.Injective (fderiv ℝ (fun v => s (Z v)) 0)
  exists_fderiv_ne_zero v : v ≠ 0 → ∃ F, D.IsEquivariantFunction (fun _ => 1) F ∧
    fderiv ℝ (fun v => F (Z v)) 0 v ≠ 0
  eventually_eq {y : X} {g : D.Slice → ℂ} : g ∈ gaugeGroup D.Slice →
    p y = gaugeField D.isLocalFrameOn D.field g (p x) → ∀ U ∈ 𝓝 0, ∀ᶠ y' in 𝓝 y, ∃ v ∈ U,
      ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g (p y') = Z v

variable {D : SliceDatum}

variable (D) in
/-- The pairs whose spinor is not zero. -/
private abbrev Pair : Type := {c : MonopoleFloer.Field D.Slice // IsSmoothField c ∧ c.2 ≠ 0}

variable (D) in
/-- The algebra of the invariant functions with real values. -/
private def invariants : Subalgebra ℝ (Pair D → ℝ) where
  carrier := {a | ∃ F, D.IsEquivariantFunction (fun _ => 1) F ∧ ∀ c, (a c : ℂ) = F c.1}
  mul_mem' := fun ⟨_, hF, h⟩ ⟨_, hF', h'⟩ => ⟨_, (hF.mul hF').congr fun _ _ => (one_mul 1).symm,
    fun c => (Complex.ofReal_mul _ _).trans (congrArg₂ _ (h c) (h' c))⟩
  add_mem' := fun ⟨_, hF, h⟩ ⟨_, hF', h'⟩ => ⟨_, hF.add hF',
    fun c => (Complex.ofReal_add _ _).trans (congrArg₂ _ (h c) (h' c))⟩
  algebraMap_mem' r := ⟨_, .const r, fun _ => rfl⟩

variable (D) in
/-- The space of the functions which gauge transformations multiply by a character. -/
private def sections (χ : (D.Slice → ℂ) → ℂ) : Submodule ℂ (Pair D → ℂ) where
  carrier := {a | ∃ F, D.IsEquivariantFunction χ F ∧ ∀ c, a c = F c.1}
  add_mem' := fun ⟨_, hF, h⟩ ⟨_, hF', h'⟩ => ⟨_, hF.add hF',
    fun c => congrArg₂ (· + ·) (h c) (h' c)⟩
  zero_mem' := ⟨fun _ => 0, ⟨fun _ _ => (mul_zero _).symm,
    ⟨_, contDiff_const, fun _ _ _ _ => rfl⟩, fun _ => contDiff_const⟩, fun _ => rfl⟩
  smul_mem' := fun a _ ⟨_, hF, h⟩ => ⟨_, ((IsEquivariantFunction.const a).mul hF).congr
    fun _ _ => (one_mul _).symm, fun c => congrArg (a * ·) (h c)⟩

/-- The invariant functions separate the gauge classes. -/
private theorem forall_invariants_iff {a b : Pair D} : (∀ f ∈ invariants D, f a = f b) ↔
    ∃ g ∈ gaugeGroup D.Slice, a.1 = gaugeField D.isLocalFrameOn D.field g b.1 := by
  refine ⟨fun h => exists_eq_gaugeField_of_forall b.2.1 a.2.1 fun F hF =>
    h (fun c => F c.1) ⟨_, hF, fun _ => rfl⟩, ?_⟩
  · rintro ⟨g, hg, h⟩ f ⟨F, hF, hf⟩
    refine Complex.ofReal_injective ?_
    rw [hf, hf, h, hF.apply_gaugeField b.2.1 hg, one_mul]

/-- **An equivariant function `n` near a given one** on a compact space of pairs.  The function `H`
vanishes on the gauge orbits of finitely many zeros only. -/
theorem exists_near_of_isSimpleDisc (P : PhaseAtlas D.frame) {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {p : X → MonopoleFloer.Field D.Slice}
    (hp : ∀ x, IsSmoothField (p x) ∧ (p x).2 ≠ 0)
    (hA : ∀ {F}, D.IsEquivariantFunction (fun _ => 1) F → Continuous fun x => F (p x))
    (hN : ∀ {F}, D.IsEquivariantFunction P.character F → Continuous fun x => F (p x))
    {s : MonopoleFloer.Field D.Slice → ℂ} (hs : Continuous fun x => s (p x))
    (hsg : ∀ x, IsSmoothField x → x.2 ≠ 0 → ∀ g ∈ gaugeGroup D.Slice,
      s (gaugeField D.isLocalFrameOn D.field g x) = P.character g * s x)
    {Z : X → (Fin 2 → ℝ) → MonopoleFloer.Field D.Slice}
    (hZ : ∀ x, s (p x) = 0 → D.IsSimpleDisc p s x (Z x)) :
    ∃ H n : MonopoleFloer.Field D.Slice → ℂ,
      D.IsEquivariantFunction (fun _ => 1) H ∧ D.IsEquivariantFunction P.character n ∧
      (∀ c, IsSmoothField c → c.2 ≠ 0 → H c = ‖H c‖) ∧
      (∃ M > 0, ∀ x, ‖H (p x)‖ ≤ M * ‖s (p x)‖ ∧ ‖n (p x) - s (p x)‖ ≤ ‖s (p x)‖ / 2) ∧
      ∃ R : Set X, R.Finite ∧ (∀ r ∈ R, s (p r) = 0 ∧
        fderiv ℝ (fun v => n (Z r v)) 0 = fderiv ℝ (fun v => s (Z r v)) 0) ∧
          ∀ c, IsSmoothField c → c.2 ≠ 0 → H c = 0 → ∃ r ∈ R, ∃ g ∈ gaugeGroup D.Slice,
            c = gaugeField D.isLocalFrameOn D.field g (p r) := by
  classical
  let q (x : X) : Pair D := ⟨p x, hp x⟩
  let E (x : X) (v : Fin 2 → ℝ) : Pair D :=
    if h : s (p x) = 0 then ⟨Z x v, isSmoothField_slice (hZ x h).isSmoothFamily v,
      (hZ x h).spinor_ne_zero v⟩ else q x
  have hE {x : X} (h : s (p x) = 0) (v) : (E x v).1 = Z x v := by simp only [E, dif_pos h]
  have hre {f : Pair D → ℝ} {F : MonopoleFloer.Field D.Slice → ℂ} (h : ∀ c, (f c : ℂ) = F c.1) (c) :
      f c = (F c.1).re := by rw [← h, Complex.ofReal_re]
  have h2 := exists_section_near (p := q) (A := invariants D) (N := sections D P.character)
    (s := fun c => s c.1) (D := E)
    (fun f ⟨F, hF, h⟩ => (Complex.continuous_re.comp (hA hF)).congr fun c => (hre h (q c)).symm)
    (fun f ⟨F, hF, h⟩ => (hN hF).congr fun c => (h (q c)).symm) hs
    (fun c c' h => by
      obtain ⟨g, hg, h⟩ := forall_invariants_iff.1 fun f hf => (h f hf).symm
      refine ⟨P.character g, P.norm_character hg, ?_, ?_⟩
      · rw [h, hsg _ c.2.1 c.2.2 g hg]
      · rintro n ⟨F, hF, hn⟩
        rw [hn, hn, h, hF.apply_gaugeField c.2.1 hg])
    (fun n ⟨F, hF, hn⟩ f ⟨F', hF', hf⟩ => ⟨_, (hF'.mul hF).congr fun _ _ => (one_mul _).symm,
      fun c => congrArg₂ (· * ·) (hf c) (hn c)⟩)
    (fun c => by
      obtain ⟨U, hU⟩ := P.exists_spinors_eq (he := D.isLocalFrameOn)
        ⟨D.contMDiff_field, D.field_ne_zero⟩ c.2.1 c.2.2 1
      exact ⟨fun c => P.spinors D.isLocalFrameOn D.field U c.1,
        ⟨_, isEquivariantFunction_spinors P U, fun _ => rfl⟩, hU.trans_ne one_ne_zero⟩)
    (fun R => by
      obtain ⟨H, hH, hH0⟩ := exists_isEquivariantFunction_eq_zero_iff (R.image Subtype.val)
        (by simp only [Finset.mem_image]; rintro _ ⟨r, -, rfl⟩; exact r.2.1)
      refine ⟨fun c => H c.1, ⟨_, hH, fun _ => rfl⟩, fun c => ⟨(hH0 _ c.2.1).1, ?_⟩⟩
      simp only [(hH0 _ c.2.1).2, forall_invariants_iff, Finset.mem_image,
        exists_exists_and_eq_and])
    (fun x h => Subtype.ext ((hE h 0).trans (hZ x h).apply_zero))
    (fun x h y hy U hU => by
      obtain ⟨g, hg, hy⟩ := forall_invariants_iff.1 hy
      filter_upwards [(hZ x h).eventually_eq hg hy U hU] with y' ⟨v, hv, g, hg, hn⟩
      exact ⟨v, hv, fun f hf =>
        (forall_invariants_iff.2 ⟨g, hg, (hE h v).trans hn.symm⟩ f hf).symm⟩)
    (fun x h f ⟨F, hF, hf⟩ => by
      simp only [hre hf, hE h]
      exact (Complex.reCLM.contDiff.comp (hF.contDiff (hZ x h).isSmoothFamily)).of_le
        (by norm_cast))
    (fun x h n ⟨F, hF, hn⟩ => by
      simp only [hn, hE h]
      exact (hF.contDiff (hZ x h).isSmoothFamily).of_le (by norm_cast))
    (fun x h => by simpa only [hE h] using (hZ x h).differentiableAt)
    (fun x h => by simpa only [hE h] using (hZ x h).injective_fderiv) (fun x h v hv => by
      obtain ⟨F, hF, hFv⟩ := (hZ x h).exists_fderiv_ne_zero v hv
      have hd := ((hF.contDiff (hZ x h).isSmoothFamily).differentiable (by simp) 0).hasFDerivAt
      by_contra! h1
      have h2 (L : ℂ →L[ℝ] ℝ) : L (fderiv ℝ (fun v => F (Z x v)) 0 v) = 0 := by
        rw [← h1 _ ⟨_, hF.clm L, fun _ => rfl⟩]
        simp only [hE h]
        exact (congrArg (· v) (L.hasFDerivAt.comp 0 hd).fderiv).symm
      exact hFv (Complex.ext (h2 Complex.reCLM) (h2 Complex.imCLM)))
  obtain ⟨f, ⟨H, hH, hf⟩, n, ⟨F, hF, hn⟩, h0f, ⟨M, hM, hMs⟩, hns, R, hR, hRs, hR0⟩ := h2
  have hHf (c : Pair D) : ‖H c.1‖ = f c := by
    rw [← hf, Complex.norm_real, Real.norm_of_nonneg (h0f c)]
  refine ⟨H, F, hH, hF, fun c hc hc0 => ?_, ⟨M, hM, fun x => ⟨?_, ?_⟩⟩, R, hR,
    fun r hr => ⟨(hRs r hr).1, ?_⟩, fun c hc hc0 h => ?_⟩
  · rw [hHf ⟨c, hc, hc0⟩, hf]
  · exact (hHf (q x)).trans_le (hMs x)
  · exact hn (q x) ▸ hns x
  · simpa only [hn, hE (hRs r hr).1] using (hRs r hr).2
  · obtain ⟨r, hr, h2⟩ := hR0 ⟨c, hc, hc0⟩ (by rw [← hHf]; exact norm_eq_zero.2 h)
    exact ⟨r, hr, forall_invariants_iff.1 h2⟩

end FurtherProofs.MonopoleKnot.SliceDatum
