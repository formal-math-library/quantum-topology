/-
Taming is open, also for product paths.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Bounds.TamedSolution
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.CutPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.ProductPath

/-!
# Taming near a path

Let an exact form tame a path of almost complex structures at the points of a compact set.  Then it
tames all paths whose coefficients are near those of the given one.  So the product path built from
a smooth path near `i` is tamed by every exact form that tames `i`.

## Main definitions and results

* `SeidelSmith.smoothEndomorphismPaths`: the smooth paths, with the topology of all derivatives.
* `SeidelSmith.eventually_taming`: taming is open.
* `SeidelSmith.IsProductRegion.eventually_taming_productPath`: product paths.
-/

open Set Metric HeegaardFloer HeegaardFloer.PathCoefficients Filter FloerAnalysis
open FloerAnalysis.Scaling FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

section Open

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : X → W} {θ : W → W →L[ℝ] ℝ}

/-- **Taming is open.**  If the coefficients of paths depend continuously on a parameter, and the
path at one parameter is tamed on a compact set, so are those at nearby parameters. -/
theorem eventually_taming {Λ : Type*} [TopologicalSpace Λ] {l₀ : Λ}
    {J : Λ → EndomorphismPath 𝓘(ℝ, E) X} {K : Set X} (hK : IsCompact K)
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) (hθ : ContDiff ℝ 1 θ)
    (hJ : ∀ (s : Icc (0 : ℝ) 1), ∀ x ∈ K, ContinuousAt (fun b : Λ × (Icc (0 : ℝ) 1 × X) =>
      coefficients (J b.1) x (b.2.1, extChartAt 𝓘(ℝ, E) x b.2.2)) (l₀, (s, x)))
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ a : TangentSpace 𝓘(ℝ, E) x, a ≠ 0 →
      0 < taming e θ (J l₀ s x) a) :
    ∀ᶠ l in 𝓝 l₀, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ a : TangentSpace 𝓘(ℝ, E) x, a ≠ 0 →
      0 < taming e θ (J l s x) a := by
  suffices h : ∀ᶠ l in 𝓝 l₀, ∀ q ∈ (univ : Set (Icc (0 : ℝ) 1)) ×ˢ K,
      ∀ a : TangentSpace 𝓘(ℝ, E) q.2, a ≠ 0 → 0 < taming e θ (J l q.1 q.2) a by
    filter_upwards [h] with l hl s hs x hx
    exact hl (⟨s, hs⟩, x) ⟨mem_univ _, hx⟩
  refine (isCompact_univ.prod hK).eventually_forall_of_forall_eventually ?_
  rintro ⟨s₀, x₀⟩ ⟨-, hx₀ : x₀ ∈ K⟩
  set t := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ with ht
  have hx : x₀ ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hvec : ∀ a : E, ContinuousAt (fun b : X × E =>
      (⟨b.1, t.symmL ℝ b.1 b.2⟩ : TangentBundle 𝓘(ℝ, E) X)) (x₀, a) := by
    intro a
    have hmem : (x₀, a) ∈ t.target := t.mem_target.2 hx
    refine (t.toOpenPartialHomeomorph.continuousAt_symm hmem).congr ?_
    filter_upwards [t.open_target.mem_nhds hmem] with b hb
    refine (Bundle.Trivialization.mk_symm t (t.mem_target.1 hb) b.2).symm.trans ?_
    exact congrArg (Bundle.TotalSpace.mk' E b.1)
      (t.symmL_apply (R := ℝ) (t.mem_target.1 hb) b.2).symm
  have hder : ∀ a : E, ContinuousAt (fun b : X × E => derivAt e b.1 (t.symmL ℝ b.1 b.2)) (x₀, a) :=
    fun a => (continuous_derivAt he).continuousAt.comp (hvec a)
  set C : (Λ × (Icc (0 : ℝ) 1 × X)) → E →L[ℝ] E := fun b =>
    coefficients (J b.1) x₀ (b.2.1, extChartAt 𝓘(ℝ, E) x₀ b.2.2)
  have hC : ContinuousAt C (l₀, (s₀, x₀)) := hJ s₀ x₀ hx₀
  have hact : ∀ b : Λ × (Icc (0 : ℝ) 1 × X), b.2.2 ∈ t.baseSet → ∀ v : E,
      t.symmL ℝ b.2.2 (C b v) = J b.1 b.2.1 b.2.2 (t.symmL ℝ b.2.2 v) := by
    intro b hb v
    have hb' : b.2.2 ∈ (chartAt E x₀).source := hb
    have h1 := PathSpace.trivializationAt_action (J b.1) b.2.1 hb' (t.symmL ℝ b.2.2 v)
    rw [← ht, ← t.continuousLinearMapAt_apply_of_mem (R := ℝ) hb,
      ← t.continuousLinearMapAt_apply_of_mem (R := ℝ) hb, t.continuousLinearMapAt_symmL hb] at h1
    exact (congrArg (t.symmL ℝ b.2.2) h1).trans (t.symmL_continuousLinearMapAt hb _)
  set R : (Λ × (Icc (0 : ℝ) 1 × X)) × E → ℝ := fun b => curl θ (e b.1.2.2)
    (derivAt e b.1.2.2 (t.symmL ℝ b.1.2.2 b.2)) (derivAt e b.1.2.2 (t.symmL ℝ b.1.2.2 (C b.1 b.2)))
    with hR
  have hRc : ∀ v : E, ContinuousAt R ((l₀, (s₀, x₀)), v) := by
    intro v
    have h1 : ContinuousAt (fun b : (Λ × (Icc (0 : ℝ) 1 × X)) × E =>
        derivAt e b.1.2.2 (t.symmL ℝ b.1.2.2 b.2)) ((l₀, (s₀, x₀)), v) :=
      (hder v).comp_of_eq (f := fun b : (Λ × (Icc (0 : ℝ) 1 × X)) × E => (b.1.2.2, b.2))
        (continuous_fst.snd.snd.prodMk continuous_snd).continuousAt rfl
    have h2 : ContinuousAt (fun b : (Λ × (Icc (0 : ℝ) 1 × X)) × E =>
        derivAt e b.1.2.2 (t.symmL ℝ b.1.2.2 (C b.1 b.2))) ((l₀, (s₀, x₀)), v) :=
      (hder (C (l₀, (s₀, x₀)) v)).comp_of_eq
        (f := fun b : (Λ × (Icc (0 : ℝ) 1 × X)) × E => (b.1.2.2, C b.1 b.2))
        (continuous_fst.snd.snd.continuousAt.prodMk ((hC.comp_of_eq continuousAt_fst rfl).clm_apply
          continuousAt_snd)) rfl
    have h3 : ContinuousAt (fun b : (Λ × (Icc (0 : ℝ) 1 × X)) × E => fderiv ℝ θ (e b.1.2.2))
        ((l₀, (s₀, x₀)), v) :=
      ((hθ.continuous_fderiv one_ne_zero).comp (he.continuous.comp
        continuous_fst.snd.snd)).continuousAt
    exact ((h3.clm_apply h1).clm_apply h2).sub ((h3.clm_apply h2).clm_apply h1)
  have hev : ∀ᶠ b in 𝓝 (l₀, (s₀, x₀)), ∀ v ∈ sphere (0 : E) 1, 0 < R (b, v) := by
    have : ProperSpace E := FiniteDimensional.proper_real E
    refine (isCompact_sphere 0 1).eventually_forall_of_forall_eventually fun v hv => ?_
    refine (hRc v).eventually_const_lt ?_
    simp only [hR, hact (l₀, (s₀, x₀)) hx]
    refine hpos s₀ s₀.2 x₀ hx₀ _ fun h0 => ne_of_mem_sphere hv one_ne_zero ?_
    have h1 := t.continuousLinearMapAt_symmL (R := ℝ) hx v
    rw [h0, map_zero] at h1
    exact h1.symm
  filter_upwards [hev, continuous_snd.snd.continuousAt.preimage_mem_nhds
    (t.open_baseSet.mem_nhds hx)] with b hb hbx a ha
  have hbx' : b.2.2 ∈ t.baseSet := hbx
  set v := t.continuousLinearMapAt ℝ b.2.2 a with hv
  have hva : t.symmL ℝ b.2.2 v = a := t.symmL_continuousLinearMapAt hbx' a
  have hv0 : v ≠ 0 := fun h0 => ha (by rw [← hva, h0, map_zero])
  have h1 := hb (‖v‖⁻¹ • v) (by simp [norm_smul, hv0])
  have h2 : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv0)
  simp only [hR, hact b hbx', map_smul, hva, curl, smul_apply, smul_eq_mul, ← mul_sub] at h1
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h1 h2.le) h2.le

end Open

variable {m d : ℕ} {Z X : Type*} [TopologicalSpace Z] [ChartedSpace (Fin m → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℂ W] {π : X → Z} {z : X → W} {N : Set X} {χ : W → ℝ}

variable (m Z) in
/-- The smooth paths of endomorphisms of the tangent spaces. -/
def smoothEndomorphismPaths : Set (EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z) :=
  {J | ∀ ζ₀ : Z, ContDiffOn ℝ ∞ (coefficients J ζ₀) (PathSpace.chartDomain (Fin m → ℂ) ζ₀)}

omit [NormedSpace ℂ W] in
/-- Near `i` the coefficients of the cut path depend continuously on the path and the point. -/
theorem continuousAt_coefficients_cutPath (hχ : Continuous χ) {J₀ : smoothEndomorphismPaths m Z}
    (hJ₀ : J₀.1 = complexStructurePath Z) {Y : Type*} [TopologicalSpace Y] {y : Y}
    {l : Y → smoothEndomorphismPaths m Z} {w : Y → W} {q : Y → ℝ × (Fin m → ℂ)} {ζ₀ : Z}
    (hl : ContinuousAt l y) (hw : ContinuousAt w y) (hq : ContinuousAt q y) (hly : l y = J₀)
    (hmem : ∀ᶠ y' in 𝓝 y, q y' ∈ PathSpace.chartDomain (Fin m → ℂ) ζ₀) :
    ContinuousAt (fun y => coefficients (cutPath χ (l y).1 (w y)) ζ₀ (q y)) y := by
  have hC : ∀ l' : Y → smoothEndomorphismPaths m Z, ContinuousAt l' y →
      ContinuousAt (fun y => coefficients (l' y).1 ζ₀ (q y)) y := fun l' hl' =>
    PathSpace.continuousAt_comp_of_continuousOn
      (PathSpace.continuousOn_coefficients (Q := smoothEndomorphismPaths m Z) (fun J hJ => hJ) ζ₀)
      hl' hq hmem
  have hI := hC (fun _ => J₀) continuousAt_const
  have hB := hC l hl
  rw [hJ₀] at hI
  set I : Y → (Fin m → ℂ) →L[ℝ] Fin m → ℂ := fun y => coefficients (complexStructurePath Z) ζ₀ (q y)
  set B : Y → (Fin m → ℂ) →L[ℝ] Fin m → ℂ := fun y => coefficients (l y).1 ζ₀ (q y)
  have hD : ContinuousAt (fun y => blendDiff (χ (w y)) (I y) (I y) (B y) (I y)) y :=
    ((continuousAt_const.sub (hχ.continuousAt.comp hw)).smul (hI.sub hI)).add
      ((hχ.continuousAt.comp hw).smul (hB.sub hI))
  have h0 : blendDiff (χ (w y)) (I y) (I y) (B y) (I y) = 0 := by
    have : B y = I y := by
      show coefficients (l y).1 ζ₀ (q y) = _
      rw [hly, hJ₀]
    simp [blendDiff, this]
  have hu : IsUnit (blendDiff (χ (w y)) (I y) (I y) (B y) (I y) + (I y + I y)) := by
    obtain ⟨u, hu⟩ := exists_units_coefficients_eq (X := Z) ζ₀ (y := (q y).2) hmem.self_of_nhds.2
    have h1 : I y = ↑u * mulI (Fin m → ℂ) * ↑u⁻¹ := hu (complexStructurePath Z) (q y).1
    rw [h0, zero_add, h1, ← add_mul, ← mul_add]
    exact ((Units.isUnit _).mul isUnit_mulI_add_mulI).mul (Units.isUnit _)
  have hopen : IsOpen {p : ((Fin m → ℂ) →L[ℝ] Fin m → ℂ) × ((Fin m → ℂ) →L[ℝ] Fin m → ℂ) |
      IsUnit (p.1 + (p.2 + p.2))} := Units.isOpen.preimage (by fun_prop)
  have hd := (contDiffOn_deformStructure.continuousOn.continuousAt (hopen.mem_nhds hu)).comp
    (f := fun y => (blendDiff (χ (w y)) (I y) (I y) (B y) (I y), I y)) (hD.prodMk hI)
  refine hd.congr ?_
  filter_upwards [hmem] with y' hy'
  exact (coefficients_blendPath ζ₀ hy'.2).symm

/-- **The product path of a path near `i` is tamed** on compact sets by forms that tame `i`. -/
theorem IsProductRegion.eventually_taming_productPath (h : IsProductRegion m d π z N)
    (hχ : Continuous χ) {J₀ : smoothEndomorphismPaths m Z} (hJ₀ : J₀.1 = complexStructurePath Z)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {e : X → V} {θ : V → V →L[ℝ] ℝ}
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) ∞ e) (hθ : ContDiff ℝ 1 θ) {K : Set X}
    (hK : IsCompact K) (hKN : K ⊆ N)
    (hpos : ∀ x ∈ K, ∀ a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x, a ≠ 0 →
      0 < taming e θ (complexStructure X x) a) :
    ∀ᶠ J in 𝓝 J₀, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x, a ≠ 0 →
      0 < taming e θ
        (productPath π z N (cutPath χ J.1) s x : TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] _) a := by
  refine eventually_taming (J := fun J : smoothEndomorphismPaths m Z =>
    productPath π z N (cutPath χ J.1)) hK he hθ (fun s x hx => ?_) fun s _ x hx a ha => ?_
  · have hxN := hKN hx
    set φ := extChartAt 𝓘(ℝ, Fin d → ℂ) x
    set Ψ := pairInChart m d π z x (π x)
    have hφ : ContinuousAt φ x := continuousAt_extChartAt x
    have hπ : ContinuousAt π x :=
      (h.contMDiffOn_fst.contMDiffAt (h.isOpen.mem_nhds hxN)).continuousAt
    have hev : ∀ᶠ x' in 𝓝 x, φ x' ∈ φ.target ∧ φ.symm (φ x') ∈ N ∧
        π (φ.symm (φ x')) ∈ (chartAt (Fin m → ℂ) (π x)).source := by
      filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, Fin d → ℂ)) x, h.isOpen.mem_nhds hxN,
        hπ.preimage_mem_nhds ((chartAt (Fin m → ℂ) (π x)).open_source.mem_nhds
          (mem_chart_source _ _))] with x' h1 h2 h3
      rw [φ.left_inv h1]
      exact ⟨φ.map_source h1, h2, h3⟩
    have hx0 := hev.self_of_nhds
    have hΨ : ContDiffAt ℝ ∞ Ψ (φ x) := h.contDiffAt_pairInChart hx0.1 hx0.2.1 hx0.2.2
    have hsnd : ContinuousAt (fun b : smoothEndomorphismPaths m Z × (Icc (0 : ℝ) 1 × X) => b.2.2)
      (J₀, (s, x)) := continuous_snd.snd.continuousAt
    have hΨc : ContinuousAt (fun b : smoothEndomorphismPaths m Z × (Icc (0 : ℝ) 1 × X) =>
        Ψ (φ b.2.2)) (J₀, (s, x)) :=
      (hΨ.continuousAt.comp hφ).comp_of_eq hsnd rfl
    have hd : ContinuousAt (fun b : smoothEndomorphismPaths m Z × (Icc (0 : ℝ) 1 × X) =>
        fderiv ℝ Ψ (φ b.2.2)) (J₀, (s, x)) :=
      ((hΨ.fderiv_right (m := ∞) (by simp)).continuousAt.comp hφ).comp_of_eq hsnd rfl
    have hc := continuousAt_coefficients_cutPath (ζ₀ := π x) hχ hJ₀ continuousAt_fst hΨc.snd
      ((continuous_subtype_val.comp continuous_snd.fst).continuousAt.prodMk hΨc.fst) rfl (by
        filter_upwards [hsnd.eventually hev] with b hb
        exact ⟨b.2.1.2, (extChartAt 𝓘(ℝ, Fin m → ℂ) (π x)).map_source
          (by rw [extChartAt_source]; exact hb.2.2)⟩)
    refine (((contDiffAt_sumConj (h.isInvertible_fderiv_pairInChart hx0.1 hx0.2.1 hx0.2.2)
      ).continuousAt.comp_of_eq (hd.prodMk hc) rfl)).congr ?_
    filter_upwards [hsnd.eventually hev] with b hb
    exact (h.coefficients_productPath hb.1 hb.2.1 hb.2.2 _).symm
  · have h1 := h.endAt_productPath_of_eq (F := cutPath χ J₀.1) (x := x) (s := s)
      fun _ => endAt_cutPath_of_eq (by rw [hJ₀]; rfl)
    exact (hpos x hx a ha).trans_eq (congrArg (fun A : TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x => taming e θ A a) h1.symm)

end SeidelSmith
