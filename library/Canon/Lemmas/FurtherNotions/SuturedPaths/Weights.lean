/-
Weights of the signs of the discs of a balanced diagram in a capping.
-/
import Canon.Lemmas.FloerApplications.Signs.RatioSign
import Canon.Lemmas.FloerApplications.Sutured.PieceDomain
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Nonempty
import Canon.Lemmas.FurtherNotions.SuturedPaths.Capped
import Canon.Lemmas.FurtherNotions.SuturedPaths.Piece

/-!
# Weights in a capping

A system of a balanced diagram and one of a capping of it restrict to the part of the surface
inside the capping.  Their ratio there depends only on the domain and multiplies, so it is a weight
of the classes of the capped diagram that have a representative in the image: the signs of the
counted discs are these weights times the signs of their images.

## Main results

* `FurtherNotions.SuturedPaths.Piece.exists_weight`: a character of the part as a weight.
* `FurtherNotions.SuturedPaths.Piece.diskSign_eq_mul`: signs of discs inside.
* `FurtherNotions.SuturedPaths.exists_weightedSystem`: every system of the diagram is a weighted system
  of the capping.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric TopologicalSpace HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
  FloerAnalysis.Orientation Sutured SymmetricProductSpace
open FarFloer FarFloer.Based FarFloer.Sutured

noncomputable section

namespace FurtherNotions.SuturedPaths

/-- The sign of an orbit in a class depends on the endpoints and the disc as such only. -/
theorem diskSign_congr {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    {Tα Tβ : Set X} (o : CoherentOrientation 𝒥 Tα Tβ)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) {x y x' y' : ↥(Tα ∩ Tβ)} (hx : (x : X) = x')
    (hy : (y : X) = y') {u u' : C(closedBall (0 : ℂ) 1, X)} (huu : u = u')
    (hu : IsWhitneyDisk Tα Tβ (x : X) y u) (hu' : IsWhitneyDisk Tα Tβ (x' : X) y' u') :
    o.diskSign J (x := x) (y := y) (Quot.mk _ ⟨u, hu⟩) {v | IsTranslate u v} =
      o.diskSign J (x := x') (y := y') (Quot.mk _ ⟨u', hu'⟩) {v | IsTranslate u' v} := by
  obtain rfl := Subtype.ext hx
  obtain rfl := Subtype.ext hy
  subst huu
  rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface] {K : Set D.Surface}
  (C : D.Capping K)

namespace Piece

variable [Nonempty (part C)]

omit [Nonempty D.Surface] in
/-- A tuple in the domain of the capping is one of the part. -/
theorem mem_toDiagram_target {p : D.SymProduct}
    (hp : p ∈ (Stab.mapPoints D.size C.map).source) : p ∈ (toDiagram C).target := by
  rw [piecePoints_target]
  exact fun a ha => hp a ha

/-- A generator of the diagram, on the part. -/
def liftPoint (x : D.Generator) : ↥(lowerTorus C ∩ upperTorus C) :=
  have hx := mem_toDiagram_target C (C.torus_facts.1.2.2.1 x.2.1)
  ⟨(toDiagram C).symm x.1,
    (mem_torus_piecePoints_iff (lower_mem C) _).1 (((toDiagram C).right_inv hx).symm ▸ x.2.1),
    (mem_torus_piecePoints_iff (upper_mem C) _).1 (((toDiagram C).right_inv hx).symm ▸ x.2.2)⟩

omit [Nonempty D.Surface] in
/-- It lies over the generator. -/
theorem toDiagram_liftPoint (x : D.Generator) : toDiagram C (liftPoint C x) = x.1 :=
  (toDiagram C).right_inv (mem_toDiagram_target C (C.torus_facts.1.2.2.1 x.2.1))

omit [Nonempty D.Surface] in
/-- Its image in the capping is that of the generator. -/
theorem toCapped_liftPoint (x : D.Generator) :
    toCapped C (liftPoint C x) = (C.generatorEquiv x).1 :=
  congrArg (Stab.mapPoints D.size C.map) (toDiagram_liftPoint C x)

/-- A class of the part and one of the capped diagram have one domain on the part. -/
def Matches {x₀ y₀ : Space C} {x' y' : SymmetricProductSpace C.Closed D.size}
    (ψ : WhitneyClass (lowerTorus C) (upperTorus C) x₀ y₀)
    (φ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper)) x' y') : Prop :=
  ∃ (f : part C → ℤ) (g : C.Closed → ℤ),
    IsDomain (range ∘ pieceCurves (lower_mem C)) (range ∘ pieceCurves (upper_mem C)) ψ f ∧
      IsDomain (range ∘ C.lower) (range ∘ C.upper) φ g ∧
      ∀ q ∈ offCurves (range ∘ pieceCurves (lower_mem C)) (range ∘ pieceCurves (upper_mem C)),
        g (C.map q) = f q

omit [Nonempty D.Surface] [Nonempty (part C)] in
/-- Off the circles of the part is off those of the capped diagram. -/
theorem map_mem_offCurves {q : part C}
    (hq : q ∈ offCurves (range ∘ pieceCurves (lower_mem C)) (range ∘ pieceCurves (upper_mem C))) :
    C.map q ∈ offCurves (range ∘ C.lower) (range ∘ C.upper) :=
  (Sheet.mem_offCurves_iff C.carriesCurves q.2).1 (mem_offCurves_pieceCurves_iff.1 hq)

omit [Nonempty D.Surface] in
/-- Matching classes add. -/
theorem Matches.juxtapose {x₀ y₀ z₀ : ↥(lowerTorus C ∩ upperTorus C)}
    {x' y' z' : ↥(torus (range ∘ C.lower) ∩ torus (range ∘ C.upper))}
    {ψ : WhitneyClass (lowerTorus C) (upperTorus C) (x₀ : Space C) y₀}
    {ψ' : WhitneyClass (lowerTorus C) (upperTorus C) (y₀ : Space C) z₀}
    {φ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
      (x' : SymmetricProductSpace C.Closed D.size) y'}
    {φ' : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
      (y' : SymmetricProductSpace C.Closed D.size) z'}
    (h : Matches C ψ φ) (h' : Matches C ψ' φ') :
    Matches C (FloerAnalysis.juxtapose ψ ψ') (FloerAnalysis.juxtapose φ φ') := by
  obtain ⟨f, g, hf, hg, he⟩ := h
  obtain ⟨f', g', hf', hg', he'⟩ := h'
  exact ⟨f + f', g + g', isDomain_juxtapose x₀.2 y₀.2 z₀.2 hf hf',
    isDomain_juxtapose x'.2 y'.2 z'.2 hg hg', fun q hq => by simp [he q hq, he' q hq]⟩

/-- **A disc in the domain of the capping lifts to the part**, and there its class has the
domain of its image. -/
theorem exists_lift {x y : D.Generator} {u : C(closedBall (0 : ℂ) 1, D.SymProduct)}
    (hW : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u)
    (hus : ∀ z, u z ∈ (Stab.mapPoints D.size C.map).source) :
    ∃ (u₀ : C(closedBall (0 : ℂ) 1, Space C))
      (h₀ : IsWhitneyDisk (lowerTorus C) (upperTorus C) (liftPoint C x : Space C) (liftPoint C y)
        u₀),
      (∀ z, u z = toDiagram C (u₀ z)) ∧
      ∀ (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace C.Closed D.size))
        (hv : IsWhitneyDisk (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
          (C.generatorEquiv x).1 (C.generatorEquiv y).1 v),
        (∀ z, v z = Stab.mapPoints D.size C.map (u z)) →
          Matches C (Quot.mk _ ⟨u₀, h₀⟩) (Quot.mk _ ⟨v, hv⟩) := by
  have ht : ∀ z, u z ∈ (toDiagram C).target := fun z => mem_toDiagram_target C (hus z)
  let u₀ : C(closedBall (0 : ℂ) 1, Space C) := ⟨fun z => (toDiagram C).symm (u z),
    (toDiagram C).continuousOn_symm.comp_continuous u.continuous ht⟩
  have huu : ∀ z, u z = toDiagram C (u₀ z) := fun z => ((toDiagram C).right_inv (ht z)).symm
  have h₀ : IsWhitneyDisk (lowerTorus C) (upperTorus C) (liftPoint C x : Space C) (liftPoint C y)
      u₀ :=
    ⟨fun z hz => congrArg (toDiagram C).symm (hW.1 z hz),
      fun z hz => congrArg (toDiagram C).symm (hW.2.1 z hz),
      fun z hz hre => (mem_torus_piecePoints_iff (lower_mem C) _).1 (huu z ▸ hW.2.2.1 z hz hre),
      fun z hz hre => (mem_torus_piecePoints_iff (upper_mem C) _).1 (huu z ▸ hW.2.2.2 z hz hre)⟩
  refine ⟨u₀, h₀, huu, fun v hv hvu => ?_⟩
  obtain ⟨f, hf⟩ := exists_isDomain (Quot.mk _ ⟨u₀, h₀⟩ :
    WhitneyClass (lowerTorus C) (upperTorus C) (liftPoint C x : Space C) (liftPoint C y))
  obtain ⟨f₁, hf₁⟩ := exists_isDomain (Quot.mk _ ⟨u, hW⟩ :
    WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
  obtain ⟨g, hg⟩ := exists_isDomain (Quot.mk _ ⟨v, hv⟩ :
    WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
      (C.generatorEquiv x).1 (C.generatorEquiv y).1)
  refine ⟨f, g, hf, hg, fun q hq => ?_⟩
  rw [C.domain_image_eq hW hus hvu hv hf₁ hg (map_mem_offCurves C hq), C.extend_map f₁ q.2]
  exact domain_piecePoints h₀ hW huu hf₁ hf hq

variable {χ : ∀ ⦃x y : ↥(lowerTorus C ∩ upperTorus C)⦄,
  WhitneyClass (lowerTorus C) (upperTorus C) (x : Space C) y → ℤˣ}

/-- **A character of the part as a weight** of the classes with a representative in the image. -/
theorem exists_weight (h : 0 < D.size)
    (hmul : ∀ ⦃x y z : ↥(lowerTorus C ∩ upperTorus C)⦄
      (φ : WhitneyClass (lowerTorus C) (upperTorus C) (x : Space C) y)
      (φ' : WhitneyClass (lowerTorus C) (upperTorus C) (y : Space C) z),
      χ (x := x) (y := z) (juxtapose φ φ') = χ φ * χ φ')
    (hdom : ∀ ⦃x y : ↥(lowerTorus C ∩ upperTorus C)⦄
      (φ φ' : WhitneyClass (lowerTorus C) (upperTorus C) (x : Space C) y) (f f' : part C → ℤ),
      IsDomain (range ∘ pieceCurves (lower_mem C)) (range ∘ pieceCurves (upper_mem C)) φ f →
      IsDomain (range ∘ pieceCurves (lower_mem C)) (range ∘ pieceCurves (upper_mem C)) φ' f' →
      EqOn f f' (offCurves (range ∘ pieceCurves (lower_mem C))
        (range ∘ pieceCurves (upper_mem C))) → χ φ = χ φ') :
    ∃ r : ∀ x y : (cappedDiagram C h).Generator,
        WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
          (x : SymmetricProductSpace C.Closed D.size) (y : SymmetricProductSpace C.Closed D.size) →
            ℤˣ,
      (∀ (x y z : (cappedDiagram C h).Generator) (φ ψ),
        HasRepInImage C h (x := x) (y := y) φ → HasRepInImage C h (x := y) (y := z) ψ →
          r x z (juxtapose φ ψ) = r x y φ * r y z ψ) ∧
      ∀ (x y : D.Generator)
        (ψ : WhitneyClass (lowerTorus C) (upperTorus C) (liftPoint C x : Space C) (liftPoint C y))
        (φ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
          (C.generatorEquiv x).1 (C.generatorEquiv y).1),
        Matches C ψ φ → r (C.generatorEquiv x) (C.generatorEquiv y) φ = χ ψ := by
  classical
  let r : ∀ x y : (cappedDiagram C h).Generator,
      WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
        (x : SymmetricProductSpace C.Closed D.size) (y : SymmetricProductSpace C.Closed D.size) →
          ℤˣ := fun x y φ =>
    if hm : ∃ ψ : WhitneyClass (lowerTorus C) (upperTorus C)
        (liftPoint C (C.generatorEquiv.symm x) : Space C)
        (liftPoint C (C.generatorEquiv.symm y)), Matches C ψ φ
    then χ hm.choose else 1
  have hr : ∀ (x y : D.Generator)
      (ψ : WhitneyClass (lowerTorus C) (upperTorus C) (liftPoint C x : Space C) (liftPoint C y))
      (φ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
        (C.generatorEquiv x).1 (C.generatorEquiv y).1),
      Matches C ψ φ → r (C.generatorEquiv x) (C.generatorEquiv y) φ = χ ψ := by
    intro x y ψ φ hψ
    have key : ∀ x₁ y₁ : D.Generator, x₁ = x → y₁ = y →
        (∃ ψ' : WhitneyClass (lowerTorus C) (upperTorus C) (liftPoint C x₁ : Space C)
          (liftPoint C y₁), Matches C ψ' φ) ∧
        ∀ ψ' : WhitneyClass (lowerTorus C) (upperTorus C) (liftPoint C x₁ : Space C)
          (liftPoint C y₁), Matches C ψ' φ → χ ψ' = χ ψ := by
      rintro _ _ rfl rfl
      refine ⟨⟨ψ, hψ⟩, fun ψ' ⟨f', g', hf', hg', he'⟩ => ?_⟩
      obtain ⟨f, g, hf, hg, he⟩ := hψ
      exact hdom ψ' ψ f' f hf' hf fun q hq =>
        (he' q hq).symm.trans ((hg'.eqOn hg (map_mem_offCurves C hq)).trans (he q hq))
    obtain ⟨hex, hall⟩ := key _ _ (C.generatorEquiv.symm_apply_apply x)
      (C.generatorEquiv.symm_apply_apply y)
    exact (dif_pos hex).trans (hall _ hex.choose_spec)
  refine ⟨r, fun x y z φ ψ hφ hψ => ?_, hr⟩
  obtain ⟨x, rfl⟩ := C.generatorEquiv.surjective x
  obtain ⟨y, rfl⟩ := C.generatorEquiv.surjective y
  obtain ⟨z, rfl⟩ := C.generatorEquiv.surjective z
  have lifts : ∀ {x y : D.Generator}
      {φ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
        (C.generatorEquiv x).1 (C.generatorEquiv y).1},
      HasRepInImage C h (x := C.generatorEquiv x) (y := C.generatorEquiv y) φ →
      ∃ ψ : WhitneyClass (lowerTorus C) (upperTorus C) (liftPoint C x : Space C) (liftPoint C y),
        Matches C ψ φ := by
    intro x y φ hrep
    obtain ⟨⟨v, hv⟩, rfl, hvt⟩ := hrep
    set e := Stab.mapPoints D.size C.map
    let u : C(closedBall (0 : ℂ) 1, D.SymProduct) :=
      ⟨fun z => e.symm (v z), e.continuousOn_symm.comp_continuous v.continuous hvt⟩
    have hW : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u :=
      ⟨fun z hz => (congrArg e.symm (hv.1 z hz)).trans (e.left_inv (C.torus_facts.1.2.2.1 x.2.1)),
        fun z hz =>
          (congrArg e.symm (hv.2.1 z hz)).trans (e.left_inv (C.torus_facts.1.2.2.1 y.2.1)),
        fun z hz hre => C.torus_facts.1.2.1 (hv.2.2.1 z hz hre),
        fun z hz hre => C.torus_facts.2.2.1 (hv.2.2.2 z hz hre)⟩
    obtain ⟨u₀, h₀, -, hm⟩ := exists_lift C hW fun z => e.map_target (hvt z)
    exact ⟨_, hm v hv fun z => (e.right_inv (hvt z)).symm⟩
  obtain ⟨a, ha⟩ := lifts hφ
  obtain ⟨b, hb⟩ := lifts hψ
  rw [hr x y a φ ha, hr y z b ψ hb, hr x z (juxtapose a b) _ (Matches.juxtapose C ha hb)]
  exact hmul a b

variable {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
  (hV : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ T.nearDiagonal)
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size))}
  (hK : IsCompact K) (hcap : MapsTo C.pushPath T.paths 𝒥') (h : 0 < D.size)

/-- **The signs of a disc inside** in two systems differ by their ratio on the part. -/
theorem diskSign_eq_mul (or : T.Orientations)
    (o' : CoherentOrientation 𝒥' (torus (range ∘ C.lower)) (torus (range ∘ C.upper)))
    {J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct} (hJ : J ∈ T.paths)
    {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {u : C(closedBall (0 : ℂ) 1, D.SymProduct)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.size → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ)
    (hus : ∀ z, u z ∈ (Stab.mapPoints D.size C.map).source)
    {φ' : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
      (C.generatorEquiv x).1 (C.generatorEquiv y).1}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace C.Closed D.size)}
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin D.size → ℂ) (C.pushPath J) (torus (range ∘ C.lower))
      (torus (range ∘ C.upper)) (C.generatorEquiv x).1 (C.generatorEquiv y).1 φ')
    (hvu : ∀ z, v z = Stab.mapPoints D.size C.map (u z))
    (hχ : ∀ ⦃x y : ↥(lowerTorus C ∩ upperTorus C)⦄
      (φ : WhitneyClass (lowerTorus C) (upperTorus C) (x : Space C) y),
      HasSignRatio (ofCapped C hV hK hcap h o') (ofDiagram C hV hK or) φ (χ φ)) :
    ∃ (u₀ : C(closedBall (0 : ℂ) 1, Space C))
      (h₀ : IsWhitneyDisk (lowerTorus C) (upperTorus C) (liftPoint C x : Space C) (liftPoint C y)
        u₀),
      (∀ z, u z = toDiagram C (u₀ z)) ∧ Matches C (Quot.mk _ ⟨u₀, h₀⟩) φ' ∧
        or.diskSign J φ {w | IsTranslate u w} =
          (χ (Quot.mk _ ⟨u₀, h₀⟩ : WhitneyClass (lowerTorus C) (upperTorus C)
            (liftPoint C x : Space C) (liftPoint C y)) : ℤ) *
            o'.diskSign (x := C.generatorEquiv x) (y := C.generatorEquiv y)
              (C.pushPath J) φ' {w | IsTranslate v w} := by
  obtain ⟨hac, hW, rfl, hol⟩ := hu
  obtain ⟨-, hvW, rfl, -⟩ := hv
  obtain ⟨u₀, h₀, huu, hm⟩ := exists_lift C hW hus
  refine ⟨u₀, h₀, huu, hm v hvW hvu, ?_⟩
  have hJ₀ : restrict C J ∈ paths C T := mem_image_of_mem _ hJ
  obtain ⟨hd, hd', -, -⟩ := piecePoints_smooth (part C) (d := D.size)
  have hu₀ : u₀ ∈ moduliSpace 𝓘(ℝ, Fin D.size → ℂ) (restrict C J) (lowerTorus C) (upperTorus C)
      (liftPoint C x : Space C) (liftPoint C y) (Quot.mk _ ⟨u₀, h₀⟩) :=
    ⟨isAlmostComplexPath_restrict C hJ.1.1.1, h₀, rfl,
      Stab.isHolomorphicDisk_of_intertwinesOn (Φ := (toDiagram C).symm) hd'
        ((intertwinesOn_restrict C J).symm (toDiagram_mdifferentiable C))
        (fun z => mem_toDiagram_target C (hus z))
        (fun z => by rw [huu z, (toDiagram C).left_inv (piecePoints_source (part C) ▸ mem_univ _)])
        hol⟩
  have h₁ := diskSign_embedding (image_lowerTorus_diagram C) (image_upperTorus_diagram C)
    (mapsTo_extend C hV) (continuousOn_extend C hV hK)
    (fun _ hJ₀ => (mapsTo_extend C hV hJ₀).1.1.1)
    (intertwines_diagram C hV) or hJ₀ hu₀
  have h₂ := diskSign_embedding (image_lowerTorus_capped C) (image_upperTorus_capped C)
    (hcap.comp (mapsTo_extend C hV)) (continuousOn_extendCapped C hV hK)
    (isAlmostComplexPath_extendCapped C hV hK h) (intertwines_capped C hV) o' hJ₀ hu₀
  have hratio := Signs.diskSign_eq_mul_of_hasSignRatio (hχ (Quot.mk _ ⟨u₀, h₀⟩)) (restrict C J)
    {w | IsTranslate u₀ w}
  rw [ofDiagram, ofCapped, h₁, h₂] at hratio
  simp only [Function.comp_apply, extend_restrict C hV hJ] at hratio
  refine Eq.trans ?_ (hratio.trans (congrArg _ ?_))
  · exact (diskSign_congr or J (toDiagram_liftPoint C x) (toDiagram_liftPoint C y)
      (ContinuousMap.ext fun z => (huu z).symm) _ hW).symm
  · exact diskSign_congr o' (C.pushPath J) (toCapped_liftPoint C x) (toCapped_liftPoint C y)
      (ContinuousMap.ext fun z => by rw [hvu z, huu z]; rfl) _ hvW

end Piece

/-- **Every system of the diagram is a weighted system of the capping.** -/
theorem exists_weightedSystem (h : 0 < D.size) (hK : IsCompact K)
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
    (hV : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ T.nearDiagonal)
    (hout : ∀ p ∉ K, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
      p ∈ D.outerRegions) (or : T.Orientations) :
    ∃ (o' : CoherentOrientation {J | Orientation.IsTamedPath (Based.TR.lowerTorus
          (cappedDiagram C h)) (Based.TR.upperTorus (cappedDiagram C h)) J}
        (Based.TR.lowerTorus (cappedDiagram C h)) (Based.TR.upperTorus (cappedDiagram C h)))
      (r : ∀ x y : (cappedDiagram C h).Generator,
        WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
          (x : SymmetricProductSpace C.Closed D.size) (y : SymmetricProductSpace C.Closed D.size) →
            ℤˣ),
      (∀ (x y z : (cappedDiagram C h).Generator) (φ ψ),
        HasRepInImage C h (x := x) (y := y) φ → HasRepInImage C h (x := y) (y := z) ψ →
          r x z (juxtapose φ ψ) = r x y φ * r y z ψ) ∧
        HasWeightedSigns C h or o' r := by
  let B := cappedDiagram C h
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori B.isCurveFamily_lower B.isCurveFamily_upper
    B.transverse (fun k => (B.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    fun k => (B.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp
  obtain ⟨o'⟩ := Orientation.nonempty_coherentOrientation hF (P := {J |
    Orientation.IsTamedPath (Based.TR.lowerTorus B) (Based.TR.upperTorus B) J}) fun _ hJ => hJ
  have : Nonempty (Piece.part C) := Piece.nonempty_part C h
  obtain ⟨A, hA, -⟩ := exists_cappedData C hK hV h
  have hcap : MapsTo C.pushPath T.paths
      {J | Orientation.IsTamedPath (Based.TR.lowerTorus B) (Based.TR.upperTorus B) J} :=
    fun J hJ => isTamedPath A.toNearlySymmetricData (hA ⟨J, hJ⟩)
  obtain ⟨χ, hχ, hmul, hdom⟩ := Piece.exists_character C hV hK hcap h or o'
  obtain ⟨r, hrmul, hr⟩ := Piece.exists_weight C h hmul hdom
  refine ⟨o', r, hrmul, fun J x y φ hφ u hu φ' hv => ?_⟩
  obtain ⟨-, hW, hcls, hol⟩ := id hu
  have hus := C.forall_mem_source hV hout J hW hol (hcls.symm ▸ hφ)
  obtain ⟨u₀, h₀, -, hm, he⟩ := Piece.diskSign_eq_mul C hV hK hcap h or o' J.2 hu hus hv
    (Stab.pushDisk_apply hus) hχ
  rw [hr x y _ φ' hm]
  exact he

end FurtherNotions.SuturedPaths
