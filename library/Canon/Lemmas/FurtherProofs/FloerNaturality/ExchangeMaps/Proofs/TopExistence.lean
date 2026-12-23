/-
Lemmas only: the existence of top generators does not depend on the path and the complex structure.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.Transport
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.TopStrips
import Canon.Lemmas.FurtherProofs.FloerNaturality.NearbyMaps.Proofs.MarkedTop

/-!
# Existence of top generators

Whether the Floer complex of a pair of circle families has a top generator depends neither on the
path of almost complex structures nor on the complex structure of the surface: the continuation map
of a regular joining takes top cycles to top cycles, and close marked surfaces have close paths with
as many discs, so the answer is constant along the cone of a marked surface.

## Main definitions

* `FurtherProofs.FloerNaturality.HasTop`: a path with a top generator.

## Main results

* `FurtherProofs.FloerNaturality.HasTop.of_joining`: all paths of one complex structure.
* `FurtherProofs.FloerNaturality.HasTop.of_marked`: all marked surfaces.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.FlavourLevels
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Diagram

variable {D : PointedDiagram} (hk : D.k = 1) (m : Fin D.k)

/-- The torsion generators of a diagram. -/
abbrev diagramTorsion (D : PointedDiagram) (m : Fin D.k) : Set D.Generator :=
  {x | IsTorsionGenerator (range ∘ D.lower) (range ∘ D.upper) (D.w m) x}

/-- A path has a top generator. -/
def HasTop (D : PointedDiagram) (m : Fin D.k) (P : D.target.Path D.d) : Prop :=
  ∃ θ, IsTopGenerator (range ∘ D.lower) (range ∘ D.upper) (D.w m) P θ

variable {m} [Fact (1 ≤ (3 : ℝ≥0∞))] {A : AnalyticData D} {P P' : D.target.Path D.d}
  {K : ℝ → D.target.Path D.d} {T : ℝ}

include hk in
/-- **Top generators of one path** give such of every other one. -/
theorem HasTop.of_joining {S : Set D.Generator} (hST : S = diagramTorsion D m)
    (h : IsDiscSetting D .minus S) (H : IsLowRegularJoining A 3 S K P P' T) (hP : HasTop D m P) :
    HasTop D m P' := by
  subst hST
  have := D.finite_generator
  have hS := fun P => show RespectsBlock (fun x y : D.Generator =>
      levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) (D.w m) P x.1 y.1)
        (diagramTorsion D m) _ from fun x y _ hne =>
    FurtherTheory.TriangleEdges.isClassClosed_torsion D m x y (nonempty_cls_of_count_ne_zero hne)
  obtain ⟨θ, hθ⟩ := hP
  obtain ⟨hspin, M, e, u, hM, hu, -⟩ := (isTopGenerator_iff (hS P)).1 hθ
  obtain ⟨hbij, hcomm⟩ := bijective_levelMap_of_joining hk m (by norm_num) ENNReal.ofNat_ne_top h H
    (Iic (0 : ℤ))
  have hdeg : ∀ (x y : diagramTorsion D m) n,
      stripCount D m (fun s t => K t s) (diagramTorsion D m) x y n ≠ 0 →
        M y.1 = M x.1 + 2 * n := fun x y n hne => by
    obtain ⟨u, φ, hμ, hn, -⟩ := nonempty_of_ncard_ne_zero fun h0 => hne (by
      show ((ncard _ : ℕ) : ZMod 2) = 0
      rw [h0, Nat.cast_zero])
    have := hM x.1 y.1 x.2 y.2 φ 0 n ((hμ 0).2 rfl) ((hn n).2 rfl)
    omega
  exact ⟨_, (isTopGenerator_iff (hS P')).2 ⟨hspin, M, e, _, hM, IsTopCycle.map_of_bijective
    (isSummable_of_finite (fun x y => Set.Subsingleton.finite fun n hn n' hn' => by
      have := hdeg x y n hn
      have := hdeg x y n' hn'
      omega) _) hdeg hbij hcomm hu, rfl⟩⟩

end Diagram

section Marked

variable {D : PointedDiagram} {m : Fin D.k} {X : MarkedSurface D.Surface}

/-- The torsion generators over a marked surface. -/
theorem image_markedGenerator_torsion (X : MarkedSurface D.Surface) :
    markedGenerator D X '' diagramTorsion D m = diagramTorsion (markedDiagram D X) m :=
  ext fun y => by
    obtain ⟨x, rfl⟩ := (markedGenerator D X).surjective y
    rw [(markedGenerator D X).injective.mem_set_image]
    exact (isTorsionGenerator_marked_iff m X).symm

/-- Top generators for paths with as many discs. -/
theorem HasTop.of_markedCount {Y : MarkedSurface D.Surface}
    {P : (markedDiagram D X).target.Path D.d} {P' : (markedDiagram D Y).target.Path D.d}
    (hc : markedCount m (diagramTorsion D m) Y P' = markedCount m (diagramTorsion D m) X P)
    (h : HasTop (markedDiagram D X) m P) : HasTop (markedDiagram D Y) m P' := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨θ, rfl⟩ := (bijective_relabel (markedGenerator D X)).2 θ
  exact ⟨_, isTopGenerator_marked m (fun x y hx hy n => congrFun₃ hc ⟨x, hx⟩ ⟨y, hy⟩ n) hθ⟩

variable [Fact (1 ≤ (3 : ℝ≥0∞))] (hk : D.k = 1) (h : HasDomainOrder D (diagramTorsion D m))
include hk h

/-- Top generators over one marked surface. -/
theorem HasTop.of_pathDatum (r r' : PathDatum (diagramTorsion D m) X)
    (hr : HasTop (markedDiagram D X) m r.2.1) : HasTop (markedDiagram D X) m r'.2.1 := by
  have hS := isDiscSetting_marked X (h.isDiscSetting (f := .minus)
    (FurtherTheory.TriangleEdges.isClassClosed_torsion D m))
  obtain ⟨P, hlow, hP, hP', -⟩ := exists_common (diagramTorsion D m) X r.1 r'.1 r'.1
  obtain ⟨K, hK⟩ := r.2.exists_joining ⟨P, hP, hlow⟩
  obtain ⟨K', hK'⟩ := LowPath.exists_joining ⟨P, hP', hlow⟩ r'.2
  have e := image_markedGenerator_torsion (m := m) X
  exact HasTop.of_joining (D := markedDiagram D X) hk e hS hK'
    (HasTop.of_joining (D := markedDiagram D X) hk e hS hK hr)

/-- Top generators along a curve of marked surfaces. -/
theorem hasTop_of_isSurfaceFamily {c : ℝ → MarkedSurface D.Surface}
    (hc : IsSurfaceFamily univ fun t => (c t).map) {t t' : ℝ}
    (r : PathDatum (diagramTorsion D m) (c t)) (r' : PathDatum (diagramTorsion D m) (c t'))
    (hr : HasTop (markedDiagram D (c t)) m r.2.1) : HasTop (markedDiagram D (c t')) m r'.2.1 := by
  let P : ℝ → Prop := fun t => ∃ r : PathDatum (diagramTorsion D m) (c t),
    HasTop (markedDiagram D (c t)) m r.2.1
  have key : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq P).2 fun t₀ => ?_
    obtain ⟨A, -⟩ := exists_forall_nearDiagonal_subset (Empty.elim : Empty → AnalyticData D)
    obtain ⟨J, hJ⟩ := exists_lowPath_family (A := A) (p := 3) (S := diagramTorsion D m)
      (by norm_num) ENNReal.ofNat_ne_top hk (fun x hx y h =>
        (FurtherTheory.TriangleEdges.isClassClosed_torsion D m x y h).1 hx) h hc t₀
    have hcont := hJ.self_of_nhds (fun t => t₀ + t) (by fun_prop) (add_zero t₀)
    have hcount := eventually_markedCount_eq (r := fun t => J (t₀ + t)) hk m
      (FurtherTheory.TriangleEdges.isClassClosed_torsion D m) h hcont
    have hev : ∀ᶠ t in 𝓝 0, P (t₀ + t) = P (t₀ + 0) := hcount.mono fun t ht => propext
      ⟨fun ⟨r, hr⟩ => ⟨⟨A, J (t₀ + 0)⟩, HasTop.of_markedCount ht.symm
        (hr.of_pathDatum hk h r ⟨A, J (t₀ + t)⟩)⟩, fun ⟨r, hr⟩ => ⟨⟨A, J (t₀ + t)⟩,
          HasTop.of_markedCount ht (hr.of_pathDatum hk h r ⟨A, J (t₀ + 0)⟩)⟩⟩
    have hlim : Tendsto (fun y => y - t₀) (𝓝 t₀) (𝓝 0) :=
      (continuous_sub_right t₀).tendsto' _ _ (sub_self t₀)
    exact (hlim.eventually hev).mono fun y hy => by rwa [add_sub_cancel, add_zero] at hy
  obtain ⟨q, hq⟩ : P t' := (key.apply_eq_of_preconnectedSpace t t').mp ⟨r, hr⟩
  exact hq.of_pathDatum hk h q r'

/-- **Top generators over all marked surfaces.** -/
theorem HasTop.of_marked {Y : MarkedSurface D.Surface} (r : PathDatum (diagramTorsion D m) X)
    (r' : PathDatum (diagramTorsion D m) Y) (hr : HasTop (markedDiagram D X) m r.2.1) :
    HasTop (markedDiagram D Y) m r'.2.1 := by
  obtain ⟨A, -⟩ := exists_forall_nearDiagonal_subset (Empty.elim : Empty → AnalyticData D)
  let Q : MarkedSurface D.Surface → Prop := fun Z => ∃ r : PathDatum (diagramTorsion D m) Z,
    HasTop (markedDiagram D Z) m r.2.1
  have key : ∀ (Z : MarkedSurface D.Surface) (t t' : ℝ), Q (Z.cone t) → Q (Z.cone t') :=
    fun Z t t' ⟨r, hr⟩ => by
      obtain ⟨q⟩ := nonempty_lowPath (A := A) (p := 3) (S := diagramTorsion D m) (by norm_num)
        ENNReal.ofNat_ne_top (Z.cone t')
      exact ⟨⟨A, q⟩, hasTop_of_isSurfaceFamily hk h (c := fun t : ℝ => Z.cone t)
        ((MarkedSurface.isSurfaceFamily_cone (X := fun _ : ℝ => Z)
          (Z.isSurfaceFamily_const univ)).comp (c := fun t : ℝ => ((0 : ℝ), t))
            (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ => ⟨mem_univ _, mem_univ _⟩)
        r ⟨A, q⟩ hr⟩
  have h₁ := key X 1 0
  have h₂ := key Y 0 1
  rw [MarkedSurface.cone_one, MarkedSurface.cone_zero] at h₁ h₂
  obtain ⟨q, hq⟩ := h₂ (h₁ ⟨r, hr⟩)
  exact hq.of_pathDatum hk h q r'

end Marked

end FurtherProofs.FloerNaturality
