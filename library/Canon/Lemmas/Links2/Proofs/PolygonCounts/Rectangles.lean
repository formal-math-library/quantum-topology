import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedRectangles
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.WeightedCounts
import Canon.Lemmas.Links2.Proofs.WhitneyPolygon.Index
import Canon.Lemmas.Links2.Proofs.WhitneyPolygon.RectangleModuli
import Canon.Lemmas.Links2.WhitneyPolygon.Multiplicity
import Canon.Published2.PolygonCounts

/-!
# Weighted counts of holomorphic rectangles

The proofs count the holomorphic rectangles of index minus one in a symmetric product, each with a
product of powers of values `u i`, whose exponents are its multiplicities at given points off the
curves.  Officially these are the rigid holomorphic polygons with four sides.  The rectangles of the
proofs have a height `h > 0`; it is the position of the fourth vertex of the official polygon, while
the first three vertices are fixed.  The proofs count negative multiplicities as zero, and the
official weight of a class with a negative multiplicity is zero.  So the weights agree for classes
without negative multiplicities, such as those of holomorphic rectangles, and the sums agree when
finitely many weights are not zero.

## Main results

* `Published2.Links.PolygonCounts.classEquiv`: the homotopy classes.
* `Published2.Links.PolygonCounts.isExponent_iff`: the exponents of classes.
* `Published2.Links.PolygonCounts.exists_equiv_rigidPolygons`: the rigid rectangles.
* `Published2.Links.PolygonCounts.rectangleWeight_eq`, `rectangleSum_eq`: their weights and the
  sums.
-/

open scoped Manifold Real ContDiff
open Function Metric Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Published2
open FloerAnalysis.Degeneration FloerAnalysis.Polygon
open Published2.WhitneyPolygon Published2.Links.WhitneyPolygon Published2.Links.PolygonSplice

noncomputable section

namespace Published2.Links.PolygonCounts

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ} {α β γ δ : Fin d → Circle → S} {w : Fin l → S}
  {x y z v : SymmetricProductSpace S d} {h₀ : ℝ}

/-- A class of polygons has a multiplicity at every point whose divisor misses the sides. -/
theorem exists_isPolygonMultiplicity {m : ℕ} {P : PolygonVertices m}
    {T : Fin (m + 1) → Set (SymmetricProductSpace S d)} {x : Fin m → SymmetricProductSpace S d}
    {y : SymmetricProductSpace S d} {p : S}
    (hp : ∀ j, ∀ s ∈ T j, p ∉ SymmetricProductSpace.points s) (φ : PolygonClass P T x y) :
    ∃ n, IsPolygonMultiplicity p φ n := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  obtain ⟨u', ⟨H⟩, n, hn⟩ := CLS.exists_homotopicRel_hasMultiplicity (w := p) u fun ζ hζ => by
    obtain ⟨j, t, ht, h⟩ := exists_mem_side P hζ
    exact hp j _ (hu.2.2 j t ht ζ h)
  have hW {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
      (hf : ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 → f ζ = u ζ) :
      IsWhitneyPolygon P T x y f := by
    have h {t : ℝ} {ζ : closedBall (0 : ℂ) 1} (hζ : (ζ : ℂ) = Complex.exp (t * Complex.I)) :
        f ζ = u ζ := hf ζ (hζ ▸ Complex.norm_exp_ofReal_mul_I t)
    exact ⟨fun ζ hζ => (h hζ).trans (hu.1 ζ hζ), fun i ζ hζ => (h hζ).trans (hu.2.1 i ζ hζ),
      fun j t ht ζ hζ => (h hζ).symm ▸ hu.2.2 j t ht ζ hζ⟩
  exact ⟨n, u', hW fun ζ hζ => (H.fst_eq_snd hζ).symm, (Quot.sound
    ⟨{ toHomotopy := H.toHomotopy
       prop' := fun t => hW fun ζ hζ => H.eq_fst t hζ }⟩).symm, hn⟩

variable (α β γ δ x y z v) in
/-- The homotopy classes of rectangles of the proofs between the tori of four families of curves are
the official homotopy classes of polygons with the vertices of the rectangle of height `h₀`. -/
def classEquiv (hh₀ : 0 < h₀) :
    RectangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) (torus (range ∘ δ))
      x y z v ≃ PolygonClass (heightPolygon hh₀)
        (fun j => torus fun k => range ((![α, β, γ, δ] : Fin 4 → Fin d → Circle → S) j k))
        ![x, y, z] v :=
  (torusRectangleClassEquiv α β γ δ x y z v).trans
    ⟨pull _ _ _ _ _, pull _ _ _ _ _, pull_pull _ _ _ _ _, pull_pull _ _ _ _ _⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A polygon with the vertices of a rectangle represents the class of the rectangle. -/
theorem classEquiv_classAt (hh₀ : 0 < h₀)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) (torus (range ∘ α))
      (torus (range ∘ β)) (torus (range ∘ γ)) (torus (range ∘ δ)) x y z v) u) :
    classEquiv α β γ δ x y z v hh₀ (rectangleClassAt (tanh_heights hh₀) u hu) =
      Quot.mk _ ⟨u, (boundaryIn_torus_iff _ _ _ u).1 hu⟩ := by
  have h : torusRectangleClassEquiv α β γ δ x y z v (rectangleClassAt (tanh_heights hh₀) u hu) =
      pull _ (heightPolygon hh₀) _ _ _ (Quot.mk _ ⟨u, (boundaryIn_torus_iff _ _ _ u).1 hu⟩) :=
    congrArg _ (rectangleClassAt_eq (tanh_heights hh₀) hu
      (isRectangleMap_moveMap standardHeights (tanh_heights hh₀)))
  exact (congrArg _ h).trans (pull_pull _ _ _ _ _ _)

/-- The official multiplicity of a class at a point off the curves is its winding. -/
theorem isPolygonMultiplicity_classEquiv (hh₀ : 0 < h₀) {p : S}
    (hp : ∀ k, p ∉ range (α k) ∧ p ∉ range (β k) ∧ p ∉ range (γ k) ∧ p ∉ range (δ k))
    (R : RectangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
      (torus (range ∘ δ)) x y z v) (n : ℤ) :
    IsPolygonMultiplicity p (classEquiv α β γ δ x y z v hh₀ R) n ↔ HasRectangleWinding p R n := by
  have key {n : ℤ} (h : IsPolygonMultiplicity p (classEquiv α β γ δ x y z v hh₀ R) n) :
      HasRectangleWinding p R n := by
    obtain ⟨u, hu, he, hn⟩ := h
    have hu' := (boundaryIn_torus_iff _ _ _ u).2 hu
    obtain rfl : rectangleClassAt (tanh_heights hh₀) u hu' = R :=
      (classEquiv α β γ δ x y z v hh₀).injective ((classEquiv_classAt hh₀ hu').trans he)
    exact (hasRectangleWinding_rectangleClassAt_iff (fun k => (hp k).1) (fun k => (hp k).2.1)
      (fun k => (hp k).2.2.1) (fun k => (hp k).2.2.2) _ hu').2 (hasDiscWinding_of_hasMultiplicity
        SymmetricProductSpace.isQuotientMap_mk SymmetricProductSpace.mk_eq_mk_iff hn)
  refine ⟨key, fun h => ?_⟩
  obtain ⟨n', hn'⟩ := exists_isPolygonMultiplicity (p := p) (fun j s hs =>
    notMem_points_of_mem_torus (fun k => by
      fin_cases j
      exacts [(hp k).1, (hp k).2.1, (hp k).2.2.1, (hp k).2.2.2]) hs)
    (classEquiv α β γ δ x y z v hh₀ R)
  rwa [(existsUnique_hasRectangleWinding (fun k => (hp k).1) (fun k => (hp k).2.1)
      (fun k => (hp k).2.2.1) (fun k => (hp k).2.2.2) R).unique h (key hn')]

/-- The official index of a class is its index. -/
theorem isPolygonIndex_classEquiv (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hγ : IsCurveFamily γ) (hδ : IsCurveFamily δ) (hh₀ : 0 < h₀)
    (R : RectangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
      (torus (range ∘ δ)) x y z v) (μ : ℤ) :
    IsPolygonIndex (fun j k => range ((![α, β, γ, δ] : Fin 4 → Fin d → Circle → S) j k))
      (classEquiv α β γ δ x y z v hh₀ R) μ ↔ IsRectangleClassIndex α β γ δ R μ := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  constructor
  · rintro ⟨u, hu, he, hμ⟩
    have hu' := (boundaryIn_torus_iff _ _ _ u).2 hu
    obtain rfl : rectangleClassAt (tanh_heights hh₀) u hu' = R :=
      (classEquiv α β γ δ x y z v hh₀).injective ((classEquiv_classAt hh₀ hu').trans he)
    have hm := isRectangleMap_moveMap standardHeights (tanh_heights hh₀)
    exact ⟨_, _, (rectangleClassAt_eq _ hu' hm).symm,
      ((hasRectangleIndex_iff hα hβ hγ hδ _ _ _).2 hμ).comp hm standardHeights (tanh_heights hh₀)⟩
  · rintro ⟨u, hu, rfl, hμ⟩
    have hm := isRectangleMap_moveMap (tanh_heights hh₀) standardHeights
    exact ⟨_, _, rfl, (hasRectangleIndex_iff hα hβ hγ hδ _ _ _).1
      (hμ.comp hm (tanh_heights hh₀) standardHeights)⟩

section Moduli

variable {Jr : ℝ × ℂ → ∀ p : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p}
  {K : PolygonVertices 3 → ℂ → ∀ p : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p}
  (hJ : ∀ h > 0, ∀ ζ ∈ ball (0 : ℂ) 1, ∀ (p : SymmetricProductSpace S d)
    (s : TangentSpace 𝓘(ℝ, Fin d → ℂ) p), Jr (h, ζ) p (Jr (h, ζ) p s) = -s)
  (hK : ∀ (h : ℝ) (hh : 0 < h) (ζ : ℂ), K (heightPolygon hh) ζ = Jr (h, ζ))

/-- Almost complex structures for the rectangles of all heights are part of official ones, for all
positions of the vertices. -/
theorem exists_family (Jr : ℝ × ℂ → ∀ p : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p) :
    ∃ K : PolygonVertices 3 → ℂ → ∀ p : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p,
      ∀ (h : ℝ) (hh : 0 < h) (ζ : ℂ), K (heightPolygon hh) ζ = Jr (h, ζ) :=
  ⟨extend (fun h : Ioi (0 : ℝ) => heightPolygon h.2) (fun h ζ => Jr (h, ζ)) 0, fun h hh ζ =>
    congrFun (Injective.extend_apply (fun a b e => Subtype.ext ((heightPolygon_inj a.2 b.2).1 e)) _
      _ ⟨h, hh⟩) ζ⟩

include hJ hK in
/-- The official moduli space of a class consists of the rectangles of all heights. -/
theorem polygonModuli_classEquiv (hh₀ : 0 < h₀)
    (R : RectangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
      (torus (range ∘ δ)) x y z v) :
    polygonModuli 𝓘(ℝ, Fin d → ℂ) K (classEquiv α β γ δ x y z v hh₀ R) =
      {q | ∃ (h : ℝ) (hh : 0 < h), q.1 = heightPolygon hh ∧ (h, q.2) ∈ rectangleModuli Jr R} := by
  have key {T T' : Fin 4 → Set (SymmetricProductSpace S d)} (e : T = T') {P : PolygonVertices 3}
      {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
      (h : IsWhitneyPolygon P T ![x, y, z] v u) (h' : IsWhitneyPolygon P T' ![x, y, z] v u) :
      polygonModuli 𝓘(ℝ, Fin d → ℂ) K (Quot.mk _ ⟨u, h⟩ : PolygonClass P T _ _) =
        polygonModuli 𝓘(ℝ, Fin d → ℂ) K (Quot.mk _ ⟨u, h'⟩ : PolygonClass P T' _ _) := by
    subst e
    rfl
  refine Eq.trans ?_ (polygonModuli_eq hJ hK hh₀ R)
  obtain ⟨u, rfl⟩ := Quot.exists_rep R
  exact key (funext fun j => by fin_cases j <;> rfl) _ _

end Moduli

section Exponents

variable {x : Gen α β} {y : Gen β γ} {z : Gen γ δ} {v : Gen α δ}
  (hw : ∀ i k, w i ∉ range (α k) ∧ w i ∉ range (β k) ∧ w i ∉ range (γ k) ∧ w i ∉ range (δ k))

include hw in
/-- **The exponents of rectangles agree** for points off the curves: a class has an official
exponent exactly when it has no negative multiplicity at the points, and it is the exponent of the
proofs. -/
theorem isExponent_iff (hh₀ : 0 < h₀) (R : Weighted.RectClass α β γ δ x y z v) (n : Fin l →₀ ℕ) :
    Published2.PolygonCounts.IsExponent w (classEquiv α β γ δ x.1 y.1 z.1 v.1 hh₀ R) n ↔
      (∀ i m, HasRectangleWinding (w i) R m → 0 ≤ m) ∧
        Weighted.rectangleExponent α β γ δ w R = n :=
  (forall₂_congr fun i m => iff_congr (isPolygonMultiplicity_classEquiv hh₀ (hw i) R m)
    Iff.rfl).trans (WeightedCounts.forall_iff_eq_exponentOf (fun i =>
      existsUnique_hasRectangleWinding (fun k => (hw i k).1) (fun k => (hw i k).2.1)
        (fun k => (hw i k).2.2.1) (fun k => (hw i k).2.2.2) R) n)

variable {Jr : ℝ × ℂ → ∀ p : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p}
  {Λ : Type*} [CommRing Λ] (u : Fin l → Λ)

include hw in
/-- **The weights of rectangles agree** for points off the curves and rectangles without negative
multiplicities at them. -/
theorem rectangleWeight_eq (hh₀ : 0 < h₀) {t : Weighted.Rectangle α β γ δ Jr x y z v}
    (ht : ∀ i n, HasRectangleWinding (w i) t.1.1 n → 0 ≤ n) :
    Weighted.rectangleWeight u α β γ δ w Jr t =
      Published2.PolygonCounts.weight w u (classEquiv α β γ δ x.1 y.1 z.1 v.1 hh₀ t.1.1) := by
  have h : ∃ n, Published2.PolygonCounts.IsExponent w
      (classEquiv α β γ δ x.1 y.1 z.1 v.1 hh₀ t.1.1) n :=
    ⟨_, (isExponent_iff hw hh₀ t.1.1 _).2 ⟨ht, rfl⟩⟩
  rw [Published2.PolygonCounts.weight, dif_pos h,
    ← ((isExponent_iff hw hh₀ t.1.1 _).1 h.choose_spec).2]
  rfl

variable {K : PolygonVertices 3 → ℂ → ∀ p : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p}
  (hJ : ∀ h > 0, ∀ ζ ∈ ball (0 : ℂ) 1, ∀ (p : SymmetricProductSpace S d)
    (s : TangentSpace 𝓘(ℝ, Fin d → ℂ) p), Jr (h, ζ) p (Jr (h, ζ) p s) = -s)
  (hK : ∀ (h : ℝ) (hh : 0 < h) (ζ : ℂ), K (heightPolygon hh) ζ = Jr (h, ζ))
  (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ) (hδ : IsCurveFamily δ)
  (hαβ : Crosses α β) (hβγ : Crosses β γ) (hγδ : Crosses γ δ) (hαδ : Crosses α δ)

include hJ hK hα hβ hγ hδ hαβ hβγ hγδ hαδ in
/-- The official rigid polygons in the class of a rectangle. -/
theorem mem_rigidPolygons_iff (hh₀ : 0 < h₀) (R : Weighted.RectClass α β γ δ x y z v)
    (q : PolygonVertices 3 × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) :
    (classEquiv α β γ δ x.1 y.1 z.1 v.1 hh₀ R, q) ∈ Published2.PolygonCounts.rigidPolygons
        (heightPolygon hh₀) (fun j k => range ((![α, β, γ, δ] : Fin 4 → Fin d → Circle → S) j k)) K
        ![x.1, y.1, z.1] v.1 ↔
      IsRectangleClassIndex α β γ δ R (-1) ∧
        ∃ (h : ℝ) (hh : 0 < h), q.1 = heightPolygon hh ∧ (h, q.2) ∈ rectangleModuli Jr R := by
  refine and_congr ?_ (Set.ext_iff.1 (polygonModuli_classEquiv hJ hK hh₀ R) q)
  have e : (2 : ℤ) - (3 : ℕ) = -1 := by norm_num
  simp only [isPolygonIndex_classEquiv hα hβ hγ hδ hh₀ R, e]
  exact ⟨fun h => (h _).2 rfl, fun h μ => ⟨fun h' => (existsUnique_isRectangleClassIndex hα hβ hγ hδ
    hαβ hβγ hγδ hαδ R).unique h' h, fun h' => h' ▸ h⟩⟩

include hJ hK hα hβ hγ hδ hαβ hβγ hγδ hαδ in
/-- **The rigid rectangles agree** for four families of closed curves of which consecutive ones
cross.  The rectangles of index minus one of the proofs are the official rigid polygons with four
sides, for official almost complex structures `K` that are those of the proofs for the vertices of
the rectangles of all heights: the class and the map of the disk are the same, and the vertices are
those of the rectangle of the given height. -/
theorem exists_equiv_rigidPolygons (hh₀ : 0 < h₀) :
    ∃ e : Weighted.Rectangle α β γ δ Jr x y z v ≃ Published2.PolygonCounts.rigidPolygons
        (heightPolygon hh₀) (fun j k => range ((![α, β, γ, δ] : Fin 4 → Fin d → Circle → S) j k)) K
        ![x.1, y.1, z.1] v.1,
      ∀ t, ∃ hh : 0 < t.2.1.1, (e t).1 =
        (classEquiv α β γ δ x.1 y.1 z.1 v.1 hh₀ t.1.1, heightPolygon hh, t.2.1.2) := by
  have hm := mem_rigidPolygons_iff hJ hK hα hβ hγ hδ hαβ hβγ hγδ hαδ hh₀ (x := x) (y := y) (z := z)
    (v := v)
  let f (t : Weighted.Rectangle α β γ δ Jr x y z v) : Published2.PolygonCounts.rigidPolygons
      (heightPolygon hh₀) (fun j k => range ((![α, β, γ, δ] : Fin 4 → Fin d → Circle → S) j k)) K
      ![x.1, y.1, z.1] v.1 :=
    ⟨(classEquiv α β γ δ x.1 y.1 z.1 v.1 hh₀ t.1.1, heightPolygon t.2.2.choose, t.2.1.2),
      (hm _ _).2 ⟨t.1.2, _, t.2.2.choose, rfl, t.2.2⟩⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, fun t => ⟨t.2.2.choose, rfl⟩⟩
  · rintro ⟨⟨R, hR⟩, ⟨⟨h, u⟩, ht⟩⟩ ⟨⟨R', hR'⟩, ⟨⟨h', u'⟩, ht'⟩⟩ he
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val he)
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h2
    obtain rfl : R = R' := (classEquiv α β γ δ x.1 y.1 z.1 v.1 hh₀).injective h1
    obtain rfl : h = h' := (heightPolygon_inj ht.choose ht'.choose).1 h2
    obtain rfl : u = u' := h3
    rfl
  · rintro ⟨⟨φ, Q, u⟩, hq⟩
    obtain ⟨R, rfl⟩ := (classEquiv α β γ δ x.1 y.1 z.1 v.1 hh₀).surjective φ
    obtain ⟨hR, h, hh, rfl, hu⟩ := (hm R (Q, u)).1 hq
    exact ⟨⟨⟨R, hR⟩, ⟨(h, u), hu⟩⟩, rfl⟩

include hw hJ hK hα hβ hγ hδ hαβ hβγ hγδ hαδ in
/-- **The sums over rectangles agree** for four families of closed curves of which consecutive ones
cross, points off the curves, and rectangles without negative multiplicities of which finitely many
have a weight that is not zero. -/
theorem rectangleSum_eq [Algebra (ZMod 2) Λ] (hh₀ : 0 < h₀)
    (ht : ∀ (t : Weighted.Rectangle α β γ δ Jr x y z v) i n,
      HasRectangleWinding (w i) t.1.1 n → 0 ≤ n)
    (hfin : (support
      (Weighted.rectangleWeight u α β γ δ w Jr (x := x) (y := y) (z := z) (v := v))).Finite) :
    Weighted.rectangleSum u α β γ δ w Jr x y z v = Published2.PolygonCounts.count
      (heightPolygon hh₀) (fun j k => range ((![α, β, γ, δ] : Fin 4 → Fin d → Circle → S) j k)) w u
      K ![x.1, y.1, z.1] v.1 := by
  classical
  have h : Weighted.rectangleWeight u α β γ δ w Jr = _ :=
    funext fun t => rectangleWeight_eq hw u hh₀ (ht t)
  rw [Weighted.rectangleSum, h]
  rw [h] at hfin
  refine (WeightedCounts.finsum_sigma_eq (v := fun R => Published2.PolygonCounts.weight w u
    (classEquiv α β γ δ x.1 y.1 z.1 v.1 hh₀ R)) (rectangleModuli Jr) hfin).trans
    (finsum_eq_of_bijective _ (classEquiv α β γ δ x.1 y.1 z.1 v.1 hh₀).bijective fun R => ?_)
  have hm := mem_rigidPolygons_iff hJ hK hα hβ hγ hδ hαβ hβγ hγδ hαδ hh₀ R
  rw [finsum_eq_if]
  split_ifs with hR
  · refine congrArg (fun n : ℕ => (n : ZMod 2) • _) (ncard_congr
      (fun t ht => (heightPolygon ht.choose, t.2))
      (fun t ht => (hm _).2 ⟨hR, _, ht.choose, rfl, ht⟩) ?_ ?_)
    · rintro ⟨h, u⟩ ⟨h', u'⟩ ht ht' he
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
      exact Prod.ext ((heightPolygon_inj ht.choose ht'.choose).1 h1) h2
    · rintro ⟨Q, u⟩ hq
      obtain ⟨-, h, hh, rfl, hu⟩ := (hm _).1 hq
      exact ⟨(h, u), hu, rfl⟩
  · have h0 : {q | (classEquiv α β γ δ x.1 y.1 z.1 v.1 hh₀ R, q) ∈
        Published2.PolygonCounts.rigidPolygons (heightPolygon hh₀)
          (fun j k => range ((![α, β, γ, δ] : Fin 4 → Fin d → Circle → S) j k)) K
          ![x.1, y.1, z.1] v.1} = ∅ :=
      eq_empty_of_forall_notMem fun q hq => hR ((hm q).1 hq).1
    rw [h0, ncard_empty, Nat.cast_zero, zero_smul]

end Exponents

end Published2.Links.PolygonCounts
