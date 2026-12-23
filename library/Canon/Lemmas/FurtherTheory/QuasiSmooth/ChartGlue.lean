import Canon.DerivedGeometry.QuasiSmooth.Sing
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.BasicOpen

/-!
# Points of two charts near a common point

When a field-valued point lies in two charts, near its prime points of the two charts can be moved
to points of one chart, the basic opens of the charts through the point being the same.

## Main results

* `FurtherTheory.QuasiSmooth.exists_point_basicOpen`: a point inverting a cycle lies in its basic
  open.
* `FurtherTheory.QuasiSmooth.exists_common_chart_near`: two points of charts move to one chart.
-/

universe u

open CategoryTheory Simplicial Opposite CommDGAlgCat InfinityCat

namespace FurtherTheory.QuasiSmooth

open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Z : Prestack k}

/-- `H₀` of the algebra of a chart is the ring of its point. -/
def chartRingIso (y : AffineChart Z) :
    pointRing (animatedAlgebras.piZero k) Z.proj y.1.1.1 ≅ y.classicalAlgebra :=
  CommAlgCat.isoMk y.piZeroEquiv.symm

/-- The localisation of a chart at a cycle is universal for inverting its class on `H₀`. -/
theorem exists_comp_zeroMap {A : CommDGAlgCat.{u} k} (a : A.zeroCycles) (G : FreeGenerators A)
    {T : CommAlgCat.{u} k} (g : CommAlgCat.of k A.zeroHomology ⟶ T)
    (hu : IsUnit (g.hom (CommDGAlgCat.toZeroHomology A a))) :
    ∃ g' : CommAlgCat.of k (Localisation.algebra a).zeroHomology ⟶ T,
      CommAlgCat.ofHom (Localisation.zeroMap a) ≫ g' = g :=
  ((existsUnique_of_isLocalization_away (Localisation.zeroMap a)
    (Localisation.isLocalization_zeroMap a G) (𝟙 _) (𝟙 _)
    (CommAlgCat.ofHom (Localisation.zeroMap a)) (by simp)).2 T g hu).exists

/-- A point of a chart inverting the class of a cycle is one of the chart cut out by it. -/
theorem exists_point_basicOpen (y z : AffineChart Z) (a : y.algebra.1.zeroCycles)
    (hz : z.algebra.1 = Localisation.algebra a) {T : CommAlgCat.{u} k}
    (g : y.classicalAlgebra ⟶ T) (hu : IsUnit (g.hom (CommDGAlgCat.toZeroHomology _ a))) :
    ∃ g' : z.classicalAlgebra ⟶ T,
      (CommAlgCat.ofHom (zeroHomologyMap (Localisation.incl a ≫ eqToHom hz.symm)) :
        y.classicalAlgebra ⟶ z.classicalAlgebra) ≫ g' = g := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree y.algebra.2
  obtain ⟨h, hh⟩ := exists_comp_zeroMap a G g hu
  have hclass : ∀ {B : CommDGAlgCat.{u} k} (e : B = Localisation.algebra a),
      ∃ g' : CommAlgCat.of k B.zeroHomology ⟶ T,
        CommAlgCat.ofHom (zeroHomologyMap (Localisation.incl a ≫ eqToHom e.symm)) ≫ g' =
          CommAlgCat.ofHom (Localisation.zeroMap a) ≫ h := by
    rintro _ rfl
    refine ⟨h, congrArg (fun m : AlgHom k _ _ => CommAlgCat.ofHom m ≫ h) ?_⟩
    rw [eqToHom_refl, Category.comp_id]
    exact AlgHom.ext fun c => by rw [Localisation.zeroMap, mapZeroHomology_eq_zeroHomologyMap]
  obtain ⟨g', hg'⟩ := hclass hz
  exact ⟨g', hg'.trans hh⟩

/-- **Points of two charts move to one chart near a common point.**  If the points `p` and `q`
of charts over `S` have a common point with values in a field, given by `ρ` on rings, then some
element outside `Q` moves them to one chart wherever it is invertible, provided that elements
with invertible image under `ρ` lie outside `Q`. -/
theorem exists_common_chart_near (hT : InfinityCat.IsEquivalence (toAnimated k))
    {S : CommAlgCat.{u} k} (p q : Σ y : AffineChart Z, (y.classicalAlgebra ⟶ S))
    {x : Z.points _⦋0⦌} (hx : IsField (pointRing (animatedAlgebras.piZero k) Z.proj x))
    (ρ : S ⟶ pointRing (animatedAlgebras.piZero k) Z.proj x)
    (e : SSet.Edge p.1.1.1.1 x) (e' : SSet.Edge q.1.1.1.1 x)
    (he : pointMap (animatedAlgebras.piZero k) Z.proj e = (chartRingIso p.1).hom ≫ p.2 ≫ ρ)
    (he' : pointMap (animatedAlgebras.piZero k) Z.proj e' = (chartRingIso q.1).hom ≫ q.2 ≫ ρ)
    (Q : Ideal S) [Q.IsPrime] (hQ : ∀ z : S, IsUnit (ρ.hom z) → z ∉ Q) :
    ∃ r ∉ Q, ∀ (T : CommAlgCat.{u} k) (g : S ⟶ T), IsUnit (g.hom r) →
      ∃ (w : AffineChart Z) (a b : w.classicalAlgebra ⟶ T),
        (Quot.mk _ ⟨p.1, p.2 ≫ g⟩ : (chartPoints Z).obj T) = Quot.mk _ ⟨w, a⟩ ∧
          (Quot.mk _ ⟨q.1, q.2 ≫ g⟩ : (chartPoints Z).obj T) = Quot.mk _ ⟨w, b⟩ := by
  obtain ⟨a, b, z, w, hz, hw, φ, hua, hub, hfz, hfw, hφ, hbij, -⟩ :=
    exists_common_basicOpen hT (exists_basicOpen hT) p.1 q.1 hx e e'
  have hnot : ∀ (y : AffineChart Z) (c : y.classicalAlgebra ⟶ S) (d : SSet.Edge y.1.1.1 x)
      (_ : pointMap (animatedAlgebras.piZero k) Z.proj d = (chartRingIso y).hom ≫ c ≫ ρ)
      (h : y.algebra.1.zeroHomology),
      IsUnit ((pointMap (animatedAlgebras.piZero k) Z.proj d).hom (y.piZeroEquiv h)) →
        c.hom h ∉ Q := by
    intro y c d hd h hh
    rw [hd] at hh
    have h₀ : IsUnit (ρ.hom (c.hom (y.piZeroEquiv.symm (y.piZeroEquiv h)))) := hh
    rw [AlgEquiv.symm_apply_apply] at h₀
    exact hQ _ h₀
  refine ⟨p.2.hom (CommDGAlgCat.toZeroHomology _ a) * q.2.hom (CommDGAlgCat.toZeroHomology _ b),
    fun hm => (Ideal.IsPrime.mem_or_mem ‹Q.IsPrime› hm).elim (hnot _ _ e he _ hua)
      (hnot _ _ e' he' _ hub), fun T g hu => ?_⟩
  rw [map_mul, IsUnit.mul_iff] at hu
  obtain ⟨a₁, ha₁⟩ := exists_point_basicOpen p.1 z a hz (p.2 ≫ g) hu.1
  obtain ⟨b₁, hb₁⟩ := exists_point_basicOpen q.1 w b hw (q.2 ≫ g) hu.2
  let φ₀ : z.classicalAlgebra ⟶ w.classicalAlgebra := CommAlgCat.ofHom (zeroHomologyMap φ)
  have : IsIso φ₀ := (ConcreteCategory.isIso_iff_bijective φ₀).2
    (bijective_zeroHomologyMap_of_isHomologyBijective hbij)
  refine ⟨w, inv φ₀ ≫ a₁, b₁, ?_, Quot.sound ⟨_, hfw, hb₁⟩⟩
  exact (Quot.sound (r := fun p q : Σ y : AffineChart Z, (y.classicalAlgebra ⟶ T) =>
      ChartStep p.2 q.2) (a := ⟨p.1, p.2 ≫ g⟩) (b := ⟨z, a₁⟩) ⟨_, hfz, ha₁⟩).trans
    (Quot.sound ⟨φ, hφ, IsIso.hom_inv_id_assoc φ₀ a₁⟩)

end

end FurtherTheory.QuasiSmooth
