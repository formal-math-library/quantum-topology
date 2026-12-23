import Canon.Lemmas.Links2.Proofs.Skein.RegularProjection
import Canon.Lemmas.Skein.Fibred.Cores
import Canon.Lemmas.Skein.Fibred.Crossings
import Canon.Lemmas.Skein.RelFibred.Curves
import Canon.Lemmas.Skein.RelFibred.Span.Defs

/-!
# Generic parametrisations and regular projections

The proofs on relative skein modules use parametrisations of a relative framed link over a surface
in which all the centre lines have regular shadows, closed curves and arcs.  The official regular
projections are about framed links, which have no arcs.

## Main results

* `Published2.Links.GenericParam.isGenericParam_iff`: without framed points on the boundary the
  generic parametrisations are the official regular projections.
* `Published2.Links.GenericParam.isRegularProjection`: in general the closed bands of a generic
  parametrisation form an official regular projection.
-/

open scoped Manifold ContDiff
open Set Skein Skein.Fibred Skein.RelFibred

namespace Published2.Links.GenericParam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {F : Type*} [TopologicalSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] {o : Manifold.Orientation I W}
  {p : W → F} {s : F → W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ : ℝ} {b : Fin n → ℝ × ℝ → W}
  {a : Fin m → ℝ × ℝ → W} {L : FramedLink I W}

omit [T2Space W] [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- Some of the curves of a system with regular shadows have regular shadows. -/
theorem isRegularOverOn_comp {N N' : ℕ} {c : Fin N → ℝ → W} {per : Fin N → Bool}
    {Q : Set F} (h : IsRegularOverOn o p c per Q) {f : Fin N' → Fin N} (hf : f.Injective) :
    IsRegularOverOn o p (c ∘ f) (per ∘ f) Q := by
  have hs : ∀ x y σ σ', SameParam per (f x) (f y) σ σ' ↔ SameParam (per ∘ f) x y σ σ' :=
    fun x y σ σ' => and_congr_left' hf.eq_iff
  refine ⟨fun e ψ he x => h.1 e ψ he (f x), fun e ψ he x y σ hσ σ' hσ' hQ hs' hp hne =>
    h.2.1 e ψ he (f x) (f y) σ hσ σ' hσ' hQ hs' hp (mt (hs x y σ σ').1 hne),
    fun x y z σ hσ σ' hσ' σ'' hσ'' hQ h1 h2 => ?_⟩
  simp only [← hs]
  exact h.2.2 (f x) (f y) (f z) σ hσ σ' hσ' σ'' hσ'' hQ h1 h2

/-- **The closed bands of a generic parametrisation** form an official regular projection. -/
theorem isRegularProjection (hp : Export.IsVerticallyFibred o p)
    (h : IsGenericParam o p s ξ χ δ b a) (hL : (L : Set W) = bandSet b) :
    Export.IsRegularProjection o p L b := by
  refine ⟨hp, h.isRelLinkParam.1, hL, (ShadowDiagram.hasRegularShadows_iff
    (U := fun _ : Unit => univ) (iUnion_const _)).2 fun _ => ?_⟩
  convert isRegularOverOn_comp h.isRegularOverOn (Fin.castAdd_injective n m) using 1
  · funext i σ
    simp
  · funext i
    simp

/-- **Generic parametrisations without boundary points.**  If there are no framed points, a
parametrisation is generic exactly when it has no arcs and is an official regular projection of the
framed link that it sweeps out. -/
theorem isGenericParam_iff [T2Space F] (hp : Export.IsVerticallyFibred o p) {ξ : Fin 0 → ℝ → W}
    {χ : Fin 0 → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} (hL : (L : Set W) = bandSet b) :
    IsGenericParam o p s ξ χ δ b a ↔ m = 0 ∧ δ ∈ Ioo 0 (1 / 2) ∧
      Export.IsRegularProjection o p L b := by
  constructor
  · intro h
    refine ⟨Nat.eq_zero_of_not_pos fun hm => ?_, ⟨h.isCollared.1, h.isCollared.2.1⟩,
      isRegularProjection hp h hL⟩
    obtain ⟨i, -⟩ := h.isCollared.2.2 ⟨0, hm⟩
    exact i.elim0
  · rintro ⟨rfl, hδ, -, hb, -, hreg⟩
    have hc : IsCoreSystem I fun i s => b i (s, 0) := isCoreSystem_of_isBandFamily hb
    refine ⟨⟨hb, by simp, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun i j => j.elim0,
      fun j => j.elim0, fun j => j.elim0, fun i => i.elim0⟩, ⟨hδ.1, hδ.2, fun j => j.elim0⟩,
      fun x σ hσ hx => ?_, ?_, (IsRegularOver.finite_crossingSet (o := o) (p := p)
        (fun x hx => ?_) hc ?_).subset ?_⟩
    · simp [zone] at hx
    · have hreg' := (ShadowDiagram.hasRegularShadows_iff (U := fun _ : Unit => univ)
        (iUnion_const _)).1 hreg ()
      convert isRegularOverOn_comp hreg' (f := Fin.cast (Nat.add_zero n)) (Fin.cast_injective _)
        using 1
      · funext x σ
        induction x using Fin.addCases with
        | left i => exact congrFun (relGerm_castAdd b a i) (σ, 0)
        | right j => exact j.elim0
      · funext x
        induction x using Fin.addCases with
        | left i => exact relPer_castAdd i
        | right j => exact j.elim0
    · obtain ⟨e, ψ, he, hx'⟩ := hp.1 x hx
      exact ⟨e, ψ, ShadowDiagram.isVerticalChart_iff.1 he, hx'⟩
    · simpa [IsRegularOver, Export.HasRegularShadows, ShadowDiagram.isVerticalChart_iff] using hreg
    · rintro y ⟨x, hx, x', hx', hne, h1, h2⟩
      obtain ⟨i, σ, rfl⟩ := hx.resolve_right fun ⟨j, _⟩ => j.elim0
      obtain ⟨i', σ', rfl⟩ := hx'.resolve_right fun ⟨j, _⟩ => j.elim0
      refine ⟨i, i', σ, σ', h1, h2, ?_⟩
      rintro ⟨rfl, z, rfl⟩
      exact hne (hc.apply_add_intCast i σ z).symm

end Published2.Links.GenericParam
