/-
Every class of Whitney triangles has a representative, whose index is that of the class.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.TriangleRepEnds
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Regularity.ThinData
import Canon.Lemmas.FloerAnalysis.TRI.TriangleZeroSection
import Canon.Lemmas.FurtherNotions.TriangleIndex.FredholmIndex
import Canon.Lemmas.FurtherNotions.TriangleIndex.SmoothTriangle

/-!
# The index of a class is the index of a Cauchy-Riemann operator

Along a smooth triangle of a class there are coordinates that are real on the three tori over the
three edges and do not depend on the time near the three corners.  They frame the triangle, so the
class has a representative for every family of nearly symmetric structures over the triangle.
Hence the Maslov index of a class is the index of one Cauchy-Riemann operator, and of every one.

## Main results

* `FurtherNotions.TriangleIndex.exists_isOverTriangle`: a representative in every class.
* `FurtherNotions.TriangleIndex.exists_isOverTriangle_triangleRep`: it is that of a zero section.
* `FurtherNotions.TriangleIndex.isTriangleIndex_iff_exists`: **the Maslov index is a Fredholm index**.
* `FurtherNotions.TriangleIndex.isTriangleIndex_iff_index`: the case of a Heegaard multi-diagram.
-/

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis.Orientation FarFloer.Signs
open FloerTheory.BorderedUniqueness
open FloerAnalysis hiding triangleStrip
open FarFloer.ContactIndependence (IsOverTriangle triangleStrip triangleOperator cornerPoint)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.TriangleIndex

variable {d : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d}

/-- **Coordinates along a smooth triangle** of the tori of crossing families of smooth circles. -/
theorem exists_triangleChart [CompactSpace S] (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) puncturedTriangle) :
    ∃ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
      (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (V : _) (W : _) (ρ R : ℝ),
      IsTriangleChart (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v
        Φ Ψ V W ρ R ∧ IsTriangleSection Φ ρ (fun q => Ψ (q, stripForm u q)) u := by
  obtain ⟨⟨mxa, mxb⟩, ⟨myb, myc⟩, mva, mvc⟩ := hu.vertices_mem_inter
  obtain ⟨ex, hex, hxe, hx0, hxf⟩ := exists_crossingChart ha has hb hbs hab mxa mxb
  obtain ⟨ey, hey, hye, hy0, hyf⟩ := exists_crossingChart hb hbs hc hcs hbc myb myc
  obtain ⟨ev, hev, hve, hv0, hvf⟩ := exists_crossingChart ha has hc hcs hac mva mvc
  set re := CR.realSubspace d
  set im := imaginarySubspace d
  have hfr : d ≤ Module.finrank ℝ re := finrank_realSubspace.ge
  have hfi : d ≤ Module.finrank ℝ im := le_finrank_imaginarySubspace d
  have hd : IsTriangleData ![torus (range ∘ a), torus (range ∘ b), torus (range ∘ c)] ![x, y, v]
      (stripForm u) ![ex, ey, ev] ![![re, im, re], ![re, re, im], ![re, re, im]] := by
    refine ⟨StripDisc.continuousOn_stripForm _, contMDiffOn_stripForm_triangle hsm, ?_,
      fun a p hp => stripForm_mem_openEdge hu a hp, fun V hV => ?_, fun V hV => ?_, fun k => ?_,
      fun k => ?_, fun k => ?_, fun a => ?_, fun k a hne z hz => ?_, fun k a _ => ?_, ?_⟩
    · rw [StripDisc.stripForm_eq, map_zero, stripMap_zero_eq,
        StripDisc.diskExtension_apply (by simp : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1)]
      exact hu.2.1 _ rfl
    · obtain ⟨M, hM⟩ := StripDisc.exists_mapsTo_halfStrip_bot hu.isWhitneyDisk_union hV
      exact ⟨M, fun q hq hqM => by simpa using hM (x := (q.1, -q.2)) ⟨hq.1, le_neg.1 hqM⟩⟩
    · obtain ⟨M, hM⟩ := StripDisc.exists_mapsTo_halfStrip_top hu.isWhitneyDisk_union hV
      exact ⟨M, fun q hq hqM => hM ⟨hq.1, hqM⟩⟩
    · fin_cases k
      exacts [⟨contMDiffOn_of_mem_maximalAtlas hex, contMDiffOn_symm_of_mem_maximalAtlas hex⟩,
        ⟨contMDiffOn_of_mem_maximalAtlas hey, contMDiffOn_symm_of_mem_maximalAtlas hey⟩,
        ⟨contMDiffOn_of_mem_maximalAtlas hev, contMDiffOn_symm_of_mem_maximalAtlas hev⟩]
    · fin_cases k
      exacts [hxe, hye, hve]
    · fin_cases k
      exacts [hx0, hy0, hv0]
    · fin_cases a
      exacts [isFlattened_torus ha has, isFlattened_torus hb hbs, isFlattened_torus hc hcs]
    · fin_cases k <;> fin_cases a <;> first
        | exact absurd rfl hne
        | exact (hxf z hz).1 | exact (hxf z hz).2 | exact (hyf z hz).1 | exact (hyf z hz).2
        | exact (hvf z hz).1 | exact (hvf z hz).2
    · fin_cases k <;> fin_cases a <;> first | exact hfr | exact hfi
    · exact disjoint_real_imaginarySubspace d
  obtain ⟨A, hA, hAinj, hA₀, hA₁⟩ := GLUA.exists_rotation d
  obtain ⟨Ω, κ, Γ, F, O, R, δ, ε, hF, -⟩ := hd.exists_coordinates_top hA (fun s _ => hAinj s)
    (fun w hw => by rw [hA₁]; exact hw) (fun w hw => hA₀ w hw)
  obtain ⟨ρ, hρ, h⟩ := hF.exists_chart hd
  obtain ⟨R₀, -, h⟩ := h ρ ⟨hρ, le_rfl⟩
  obtain ⟨Φ, Ψ, W, P, hΦ, -, -, -, hread⟩ :=
    h (R₀ + 1) (lt_add_one R₀) (δ / 2) ⟨half_pos hF.delta_pos, le_rfl⟩
  exact ⟨Φ, Ψ, _, W, ρ, _, hΦ, ⟨ρ / 4, by linarith, fun q hq => (hread q hq).2⟩,
    fun q hq => (hΦ.right_inv _ (hread q hq).1).2.symm⟩

section Family

variable {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {T : ℝ}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- A path of a family of nearly symmetric structures along a smooth path of the triangle is a
smooth path of almost complex structures. -/
theorem isAlmostComplexPath_of_family {a b c : Fin d → Set S}
    (hK : IsTriangleFamily a b c B V g Jab Jbc Jac T K)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {γ : ℝ → ℂ}
    (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1)) (hmaps : MapsTo γ (Icc 0 1) puncturedTriangle)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, K (γ s) = J s) : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J := by
  refine ⟨fun s hs p w => hJ s hs ▸ (hK.2.1 _ (hmaps hs)).1.2.1.1 0 (by simp) p w, ?_⟩
  refine (hK.1.comp (f := fun a : ℝ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
    (γ a.1, a.2)) ((hγ.contMDiffOn.comp contMDiff_fst.contMDiffOn fun a ha => ha.1).prodMk
      contMDiff_snd.contMDiffOn) fun a ha => ⟨hmaps ha.1, trivial⟩).congr fun a ha => ?_
  simp only [Function.comp_apply, hJ a.1 ha.1]

variable (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
  (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
  (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
  (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
  (hK : IsTriangleFamily (range ∘ a) (range ∘ b) (range ∘ c) B V g Jab Jbc Jac T K)
include ha hb hc has hbs hcs hK

/-- The coefficients of the family in coordinates along a triangle. -/
theorem exists_isPuncturedCoeff {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {W₀ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
    (h : IsTriangleChart (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v
      Φ Ψ W₀ W ρ R) :
    ∃ R', Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R'
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) := by
  obtain ⟨M, γ, Z, hE⟩ := h.exists_isEndReduction T
  refine ⟨M + 1, hE.isPuncturedCoeff h isOpen_univ
    (fun x₀ => (contDiffOn_coefficients_family hK.1 x₀).comp contDiff_snd.contDiffOn
      fun q hq => hq.2)
    (fun _ _ z hz q w => (hK.2.1 z hz).1.2.1.1 0 (by simp) q w) (fun _ _ => hK.2.2.1)
    (fun _ _ => hK.2.2.2.1) (fun _ _ => hK.2.2.2.2) ?_⟩
  intro Tk hTk _ _ z hz q hq
  obtain ⟨⟨⟨-, -, -, -, -, hVab, hg⟩, hJ⟩, ⟨⟨-, -, -, -, -, hVbc, -⟩, -⟩⟩ := hK.2.1 z hz
  rcases hTk with rfl | rfl | rfl
  exacts [TorusChart.exists_torusStraightening ha has hg hJ hq
      fun h => disjoint_left.1 hVab h (Or.inl hq),
    TorusChart.exists_torusStraightening hb hbs hg hJ hq
      fun h => disjoint_left.1 hVab h (Or.inr hq),
    TorusChart.exists_torusStraightening hc hcs hg hJ hq
      fun h => disjoint_left.1 hVbc h (Or.inr hq)]

variable [CompactSpace S] (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
  (hno : torus (range ∘ a) ∩ torus (range ∘ b) ∩ torus (range ∘ c) = ∅)
  (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
include hab hbc hac hno

/-- In every class there is a Whitney triangle with coordinates along it whose zero section has a
representative in the class. -/
theorem exists_isOverTriangle_triangleRep :
    ∃ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
      (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (V : _) (W : _) (ρ R R' : ℝ),
      IsTriangleChart (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v
        Φ Ψ V W ρ R ∧
      Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R'
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) ∧
      IsOverTriangle (triangleRep Φ K fun _ => 0) K ψ := by
  have hclosed : ∀ {e : Fin d → Circle → S}, IsCurveFamily e → IsClosed (torus (range ∘ e)) :=
    fun he => isClosed_torus_of_isCompact fun k => isCompact_range (he.continuous k)
  obtain ⟨u, hu, rfl, hsm⟩ := exists_smooth_triangle (hclosed ha) (hclosed hb) (hclosed hc) hno
    (hasFlatCharts_tori ha hb hab has hbs) (hasFlatCharts_tori hb hc hbc hbs hcs)
    (hasFlatCharts_tori ha hc hac has hcs) ψ
  obtain ⟨Φ, Ψ, W₀, W, ρ, R, hΦ, hξ⟩ :=
    exists_triangleChart ha hb hc hab hbc hac has hbs hcs hu (hsm.mono fun z hz => hz.1)
  obtain ⟨u₀, hu₀, hu₀f, hhu⟩ := hΦ.exists_zero_triangle hu hξ
  obtain ⟨R', hcoef⟩ := exists_isPuncturedCoeff ha hb hc has hbs hcs hK hΦ
  obtain ⟨T₀, hT₀, hends⟩ := exists_endPaths_of_isTriangleFamily hK
  have hpath : ∀ {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
      {q : ℝ → ℝ × ℝ}, ContDiffOn ℝ ∞ q (Icc 0 1) → MapsTo q (Icc 0 1) triangleStrip →
      (∀ s ∈ Icc (0 : ℝ) 1, K (stripPoint (q s)) = J s) → IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J :=
    fun {J q} hq hmaps h => isAlmostComplexPath_of_family hK (γ := fun s => stripPoint (q s))
      ((contDiffOn_trianglePoint.comp hq fun s hs => (hmaps hs).1).congr
        fun s _ => stripPoint_eq_stripMap (q s))
      (fun s hs => continuousOn_stripPoint_triangle.2 (hmaps hs)) h
  have hmem : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ≠ 0 → ((s, t) : ℝ × ℝ) ∈ triangleStrip :=
    fun hs ht => ⟨⟨hs, trivial⟩, fun h => ht (congrArg Prod.snd (mem_singleton_iff.1 h))⟩
  refine ⟨Φ, Ψ, W₀, W, ρ, R, R', hΦ, hcoef, ?_⟩
  rw [← Quot.sound (r := fun u u' : {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) //
    IsWhitneyTriangle _ _ _ x y v u} => ContinuousMap.HomotopicWith u.1 u'.1 _)
    (a := ⟨u₀, hu₀⟩) (b := ⟨u, hu⟩) hhu]
  refine isOverTriangle_triangleRep hΦ (fun q _ => by simpa using hΦ.radius_pos)
    (triangleSectionSubmodule d).zero_mem hcoef
    (hpath (q := fun s => (s, -T₀)) (by fun_prop) (fun s hs => hmem hs (by linarith))
      fun s hs => (hends s hs _ le_rfl).1)
    (hpath (q := fun s => cornerPoint (s, -T₀)) (contDiffOn_cornerPoint.comp
      (f := fun s : ℝ => (s, -T₀)) (by fun_prop) fun s _ => show -T₀ < 0 by linarith)
      (fun s hs => cornerPoint_mem_triangleStrip (by show -T₀ < 0; linarith) hs)
      fun s hs => (hends s hs _ le_rfl).2.2)
    (hpath (q := fun s => (s, - -T₀)) (by fun_prop) (fun s hs => hmem hs (by linarith))
      fun s hs => (hends s hs _ le_rfl).2.1) (T₀ := T₀)
    (fun q hq h => (hends q.1 hq.1 q.2 h).1)
    (fun q hq h => by simpa using (hends q.1 hq.1 (-q.2) (by linarith)).2.1)
    (fun q hq h => (hends q.1 hq.1 q.2 h).2.2) hu₀ fun q hq => ?_
  rw [stripPoint_eq_stripMap]
  exact (hu₀f q hq).symm

/-- **A representative in every class** of Whitney triangles. -/
theorem exists_isOverTriangle : ∃ r, IsOverTriangle r K ψ := by
  obtain ⟨_, _, _, _, _, _, _, -, -, hr⟩ :=
    exists_isOverTriangle_triangleRep ha hb hc has hbs hcs hK hab hbc hac hno ψ
  exact ⟨_, hr⟩

/-- **The Maslov index is a Fredholm index.** For a family of nearly symmetric structures over the
triangle the Maslov index of a class is `μ` exactly when a triangle of the class, with a frame
that is real on the three tori, has a Cauchy-Riemann operator of index `μ`. -/
theorem isTriangleIndex_iff_exists {μ : ℤ} :
    IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ ↔
      ∃ (r : StripRep d (SymmetricProductSpace S d))
        (D : triangleSectionSubmodule d →ₗ[ℝ] triangleTargetSubmodule d), IsOverTriangle r K ψ ∧
        (∀ ξ, (D ξ : ℝ × ℝ → Fin d → ℂ) = triangleOperator r K ξ) ∧ FiniteDimensional ℝ D.ker ∧
        FiniteDimensional ℝ (triangleTargetSubmodule d ⧸ D.range) ∧ D.index = μ := by
  have key := fun {r} => isTriangleIndex_iff_index_nearlySymmetric (r := r) (ψ := ψ) ha hb hc hab
    hbc hac has hbs hcs hno hK
  constructor
  · intro h
    obtain ⟨r, hr⟩ := exists_isOverTriangle ha hb hc has hbs hcs hK hab hbc hac hno ψ
    obtain ⟨D, hD, hker, hcoker, hindex⟩ := key hr
    exact ⟨r, D, hr, hD, hker, hcoker, (hindex μ).1 h⟩
  · rintro ⟨r, D, hr, hD, -, -, hμ⟩
    obtain ⟨D', hD', -, -, hindex⟩ := key hr
    obtain rfl : D = D' := LinearMap.ext fun ξ => Subtype.ext ((hD ξ).trans (hD' ξ).symm)
    exact (hindex μ).2 hμ

end Family

/-- **The index theorem on a Heegaard multi-diagram.** For a family of nearly symmetric structures
over the triangle the Maslov index of a class of triangles of three of the tori is `μ` exactly when
a triangle of the class, with a frame that is real on the tori, has a Cauchy-Riemann operator with
finite dimensional kernel and cokernel and of index `μ`. -/
theorem isTriangleIndex_iff_index {N : ℕ} (D : MultiDiagram N) {i j l : Fin N} (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) {B : Set D.Surface} {V : Set (SymmetricProductSpace D.Surface D.d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : D.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {T : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) B V g
      Jab Jbc Jac T K) {x y v : SymmetricProductSpace D.Surface D.d}
    (ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v) (μ : ℤ) :
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ ↔
      ∃ (r : StripRep D.d (SymmetricProductSpace D.Surface D.d))
        (A : triangleSectionSubmodule D.d →ₗ[ℝ] triangleTargetSubmodule D.d),
        IsOverTriangle r K ψ ∧ (∀ ξ, (A ξ : ℝ × ℝ → Fin D.d → ℂ) = triangleOperator r K ξ) ∧
        FiniteDimensional ℝ A.ker ∧ FiniteDimensional ℝ (triangleTargetSubmodule D.d ⧸ A.range) ∧
        A.index = μ :=
  have hexp i k : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => D.curve i k (Circle.exp θ) :=
    (D.curve_isSmoothEmbedding i k).contMDiff.comp contMDiff_circleExp
  isTriangleIndex_iff_exists (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve l) (hexp i) (hexp j) (hexp l) hK (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil)
    (torus_inter_inter_eq_empty D.d_pos (D.no_triple_point i j l hij hjl hil)) ψ

end FurtherNotions.TriangleIndex
