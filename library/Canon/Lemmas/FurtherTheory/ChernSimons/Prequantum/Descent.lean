/-
Parametrisations of a space of classes of flat connections by families of connections.
-/
import Canon.Lemmas.ChernSimons.VariationFamilies
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Parametrisations of the classes of flat connections

Let the classes of flat connections be a manifold, with smooth local sections into the flat
connections, and let `dπ` be the differential of the projection along smooth paths. Around every
class there is a smooth family of flat connections with parameters in a whole vector space whose
classes are a parametrisation of an open set.

## Main definitions and results

* `ChernSimons.StarModuli.Parametrisation`: such a family.
* `ChernSimons.StarModuli.exists_parametrisation`: every class is in one.
* `ChernSimons.StarModuli.mfderiv_mk`: the differential of the classes of a family.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ChernSimons.StarModuli

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G} {n : ℕ} [TopologicalSpace (StarModuli D P)]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) (StarModuli D P)]
  [IsManifold (𝓡 n) ∞ (StarModuli D P)]

variable (D P n) in
/-- A smooth family of flat connections whose classes parametrise an open set of classes, with a
smooth inverse. -/
structure Parametrisation where
  /-- The family. -/
  family : EuclideanSpace ℝ (Fin n) → flatStar D P
  /-- It is smooth. -/
  isSmooth : P.IsSmoothFamily fun v => (family v).1
  /-- The coordinates of the classes. -/
  coord : StarModuli D P → EuclideanSpace ℝ (Fin n)
  /-- The set of the classes is open. -/
  isOpen_range : IsOpen (range fun v => StarModuli.mk D P (family v))
  /-- The classes are smooth. -/
  contMDiff_mk : ContMDiff (𝓡 n) (𝓡 n) ∞ fun v => StarModuli.mk D P (family v)
  /-- The coordinates are smooth. -/
  contMDiffOn_coord : ContMDiffOn (𝓡 n) (𝓡 n) ∞ coord
    (range fun v => StarModuli.mk D P (family v))
  /-- The coordinates of the class of a parameter are the parameter. -/
  coord_mk : ∀ v, coord (StarModuli.mk D P (family v)) = v

/-- The class of a parameter of a parametrisation. -/
def Parametrisation.point (p : Parametrisation D P n) (v : EuclideanSpace ℝ (Fin n)) :
    StarModuli D P :=
  StarModuli.mk D P (p.family v)

/-- The open set of a parametrisation. -/
def Parametrisation.domain (p : Parametrisation D P n) : Set (StarModuli D P) :=
  range p.point

omit [IsManifold (𝓡 n) ∞ (StarModuli D P)] in
theorem Parametrisation.point_coord (p : Parametrisation D P n) {x : StarModuli D P}
    (hx : x ∈ p.domain) : p.point (p.coord x) = x := by
  obtain ⟨v, rfl⟩ := hx
  exact congrArg p.point (p.coord_mk v)

omit [IsManifold (𝓡 n) ∞ (StarModuli D P)] in
theorem Parametrisation.mem_nhds (p : Parametrisation D P n) {x : StarModuli D P}
    (hx : x ∈ p.domain) : p.domain ∈ 𝓝 x :=
  p.isOpen_range.mem_nhds hx

/-- The smooth local sections give a parametrisation around every class. -/
theorem exists_parametrisation
    (hsec : ∀ m, ∃ (U : Set (StarModuli D P)) (s : StarModuli D P → flatStar D P), IsOpen U ∧
      m ∈ U ∧ (∀ x ∈ U, StarModuli.mk D P (s x) = x) ∧
      ContMDiffOn ((𝓡 n).prod P.IQ.tangent) 𝓘(ℝ, E) ∞
        (fun z : StarModuli D P × TangentBundle P.IQ P.bundle.E =>
          @id E ((s z.1).1.1 z.2.1 z.2.2)) (U ×ˢ univ))
    (m : StarModuli D P) : ∃ p : Parametrisation D P n, m ∈ p.domain := by
  obtain ⟨U, s, hUo, hmU, hmk, hs⟩ := hsec m
  set c := chartAt (EuclideanSpace ℝ (Fin n)) m with hc
  have hV : IsOpen (c '' (c.source ∩ U)) :=
    c.isOpen_image_of_subset_source (c.open_source.inter hUo) inter_subset_left
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV (c m) ⟨m, ⟨mem_chart_source _ m, hmU⟩, rfl⟩
  set u : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    OpenPartialHomeomorph.univBall (c m) r with hu
  have hmem : ∀ v, u v ∈ Metric.ball (c m) r := fun v => by
    have := u.map_source (show v ∈ u.source by simp [hu])
    simpa [hu, OpenPartialHomeomorph.univBall_target _ hr] using this
  have hin : ∀ v, u v ∈ c.target ∧ c.symm (u v) ∈ c.source ∩ U := fun v => by
    obtain ⟨x, hx, hxe⟩ := hball (hmem v)
    exact ⟨hxe ▸ c.map_source hx.1, by rw [← hxe, c.left_inv hx.1]; exact hx⟩
  have hpt : ∀ v, StarModuli.mk D P (s (c.symm (u v))) = c.symm (u v) := fun v =>
    hmk _ (hin v).2.2
  have hus : ContMDiff (𝓡 n) (𝓡 n) ∞ fun v => c.symm (u v) :=
    (contMDiffOn_chart_symm (x := m)).comp_contMDiff
      OpenPartialHomeomorph.contDiff_univBall.contMDiff
      fun v => (hin v).1
  have hrange : (range fun v => StarModuli.mk D P (s (c.symm (u v)))) =
      c.source ∩ c ⁻¹' Metric.ball (c m) r := by
    ext x
    simp only [hpt, mem_range, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨(hin v).2.1, by rw [c.right_inv (hin v).1]; exact hmem v⟩
    · rintro ⟨hx, hxb⟩
      refine ⟨u.symm (c x), ?_⟩
      rw [u.right_inv (by rwa [hu, OpenPartialHomeomorph.univBall_target _ hr]), c.left_inv hx]
  refine ⟨⟨fun v => s (c.symm (u v)), ?_, fun x => u.symm (c x), ?_, ?_, ?_, fun v => ?_⟩, ?_⟩
  · exact hs.comp_contMDiff (f := fun z : EuclideanSpace ℝ (Fin n) ×
      TangentBundle P.IQ P.bundle.E => (c.symm (u z.1), z.2))
      ((hus.comp contMDiff_fst).prodMk contMDiff_snd) fun z => ⟨(hin z.1).2.2, mem_univ _⟩
  · rw [hrange]
    exact c.isOpen_inter_preimage Metric.isOpen_ball
  · exact hus.congr fun v => hpt v
  · rw [hrange]
    refine (OpenPartialHomeomorph.contDiffOn_univBall_symm (c := c m) (r := r)).contMDiffOn.comp
      ((contMDiffOn_chart (x := m)).mono inter_subset_left) fun x hx => hx.2
  · rw [hpt, c.right_inv (hin v).1, u.left_inv (by simp [hu])]
  · show m ∈ range fun v => StarModuli.mk D P (s (c.symm (u v)))
    rw [hrange]
    exact ⟨mem_chart_source _ m, Metric.mem_ball_self hr⟩

omit [IsManifold (𝓡 n) ∞ (StarModuli D P)] in
/-- The differential of the classes of a smooth family of flat connections at a direction is
`dπ` of its variation in that direction. -/
theorem mfderiv_mk
    {dπ : ∀ A : flatStar D P, P.Variation →ₗ[ℝ] TangentSpace (𝓡 n) (StarModuli.mk D P A)}
    (hdπ : ∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) → ∀ a,
      P.HasVariation (fun t => (γ t).1) 0 1 a →
        mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => StarModuli.mk D P (γ t)) 0 (1 : ℝ) = dπ (γ 0) a)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {γ : V → flatStar D P}
    (hγ : P.IsSmoothFamily fun v => (γ v).1)
    (hmk : ContMDiff 𝓘(ℝ, V) (𝓡 n) ∞ fun v => StarModuli.mk D P (γ v))
    {v u : V} {a : P.Variation} (ha : P.HasVariation (fun v => (γ v).1) v u a) :
    @id (EuclideanSpace ℝ (Fin n))
        (mfderiv 𝓘(ℝ, V) (𝓡 n) (fun v => StarModuli.mk D P (γ v)) v u) =
      @id (EuclideanSpace ℝ (Fin n)) (dπ (γ v) a) := by
  set c : ℝ → V := fun t => v + t • u with hc
  have hcs : ContDiff ℝ ∞ c := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hc0 : c 0 = v := by simp [hc]
  have hvar : P.HasVariation (fun t => (γ (c t)).1) 0 1 a := fun q w => by
    simpa [hc] using ha q w
  have h := hdπ (fun t => γ (c t)) (hγ.comp hcs) a hvar
  have hd : HasFDerivAt c ((1 : ℝ →L[ℝ] ℝ).smulRight u) 0 := by
    have h := ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const u).const_add v
    exact h
  have hm : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) c 0 ((1 : ℝ →L[ℝ] ℝ).smulRight u) := hd.hasMFDerivAt
  have h1 := ((hmk.contMDiffAt (x := c 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 hm
  have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => StarModuli.mk D P (γ (c t))) 0 =
      (mfderiv 𝓘(ℝ, V) (𝓡 n) (fun v => StarModuli.mk D P (γ v)) (c 0)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight u) := h1.mfderiv
  rw [h2] at h
  have h' : @id (EuclideanSpace ℝ (Fin n))
      (mfderiv 𝓘(ℝ, V) (𝓡 n) (fun v => StarModuli.mk D P (γ v)) (c 0)
        (((1 : ℝ →L[ℝ] ℝ).smulRight u : ℝ →L[ℝ] V) (1 : ℝ))) =
      @id (EuclideanSpace ℝ (Fin n)) (dπ (γ (c 0)) a) := h
  rw [show ((1 : ℝ →L[ℝ] ℝ).smulRight u : ℝ →L[ℝ] V) (1 : ℝ) = u by simp] at h'
  exact hc0 ▸ h'

end ChernSimons.StarModuli
