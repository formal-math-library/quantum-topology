import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.LanglandsTheory.ChartDetect.IsomLocus
import Canon.Lemmas.LanglandsTheory.ChartDetect.PointEqualizer
import Canon.Lemmas.LanglandsTheory.ChartDetect.Proofs.Detection
import Canon.Lemmas.LanglandsTheory.ChartDetect.SectionCover
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.LanglandsTheory.Spherical.RootMaps

/-!
# Algebras of isomorphisms for the Beilinson–Drinfeld Grassmannian

After an algebraic cover of the parameters the end bundle of a point has a section, so the
pullbacks of the point along two maps to a field are isomorphic exactly when finitely many
equations hold on the pair of maps: the two tuples of points agree, and a section off the points
extends.  Over an algebraically closed field the roots follow such a map of chains.  So the
Grassmannian has algebras of isomorphisms, and smooth quasi-finite charts detect its crystals.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 1.2.6 and Theorem 3.1.3.

## Main results

* `LanglandsTheory.hasIsomorphismAlgebras_grassmannianRoots`
* `LanglandsTheory.hasIsomorphismAlgebras_grassmannianFibre`: the same at a rational point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat DerivedGeometry
  LanglandsStatement FactorisationOperation

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} {n : ℕ}

/-- A morphism of points of the Grassmannian respects the trivialisations. -/
theorem FrameMaps.respectsFrames_hom [IsProper X.hom] {a b : RootedGrassmannianPoint k H X n}
    (φ : a ⟶ b) : FrameMaps.RespectsFrames φ.hom.chain φ.operation_eq :=
  φ.frame_eq

/-- Lifts of a map of algebras and of its composite with another. -/
theorem exists_lifts_comp {Y : ClassicalPrestack k} {a Q : Y.obj} (g : Y.p.obj a ⟶ Y.p.obj Q)
    {S : CommAlgCat.{u} k} (ρ : Y.p.obj Q ⟶ S) :
    ∃ (c c₁ : Y.obj) (χ : Q ⟶ c) (ν : a ⟶ c₁) (h : Y.p.obj c = S) (h₁ : Y.p.obj c₁ = S),
      Y.p.map χ ≫ eqToHom h = ρ ∧ Y.p.map ν ≫ eqToHom h₁ = g ≫ ρ ∧
        g ≫ Y.p.map χ = Y.p.map ν ≫ eqToHom (h₁.trans h.symm) := by
  obtain ⟨c, χ, hχ⟩ := Y.exists_lift Q ρ
  obtain ⟨c₁, ν, hν⟩ := Y.exists_lift a (g ≫ ρ)
  refine ⟨c, c₁, χ, ν, IsHomLift.codomain_eq Y.p ρ χ, IsHomLift.codomain_eq Y.p (g ≫ ρ) ν, ?_⟩
  simp [IsHomLift.fac' Y.p ρ χ, IsHomLift.fac' Y.p (g ≫ ρ) ν]

/-- A point over an algebra that is a field is over a local algebra with square units when the
field is algebraically closed. -/
theorem isLocalRing_and_isSquare_of_eq {A : CommAlgCat.{u} k} (L : Type u) [Field L] [Algebra k L]
    [IsAlgClosed L] (h : A = CommAlgCat.of k L) :
    IsLocalRing A ∧ ∀ c : A, IsUnit c → IsSquare c := by
  subst h
  exact ⟨inferInstanceAs (IsLocalRing L), fun c _ => (IsAlgClosed.exists_eq_mul_self (c : L))⟩

variable [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom]

/-- A point over a domain of finite type has a pullback along an algebraic injective map of such
domains whose end bundle has a section. -/
theorem exists_cover_with_section (a₀ : (grassmannianGerbe k H X n).obj)
    (hd : IsDomain ((grassmannianGerbe k H X n).p.obj a₀))
    (hf : Algebra.FiniteType k ((grassmannianGerbe k H X n).p.obj a₀)) :
    ∃ (a : (grassmannianGerbe k H X n).obj) (m : a₀ ⟶ a),
      IsDomain ((grassmannianGerbe k H X n).p.obj a) ∧
      Algebra.FiniteType k ((grassmannianGerbe k H X n).p.obj a) ∧
      Function.Injective ((grassmannianGerbe k H X n).p.map m).hom ∧
      (∀ x : (grassmannianGerbe k H X n).p.obj a, x ≠ 0 →
        ∃ y, y ≠ 0 ∧ x ∣ ((grassmannianGerbe k H X n).p.map m).hom y) ∧
      ∃ s : ChainMoves.Disc a.obj.point.chain (FrameMaps.endAround a.obj) ⟶
          (a.obj.point.chain.torsor (FrameMaps.endAround a.obj)).tot,
        s ≫ (a.obj.point.chain.torsor (FrameMaps.endAround a.obj)).proj = 𝟙 _ := by
  let Y := grassmannianGerbe k H X n
  let D := (FrameMaps.endAround a₀.obj).disc a₀.obj.point.chain.points
  have : IsDomain D.algebra := hd
  have : Algebra.FiniteType k D.algebra := hf
  obtain ⟨A₁, _, _, _, _, ι, hι, halg, hsec⟩ := exists_section_after_cover D
    (UnitLocus.punctured_disc_eq_empty rfl) (a₀.obj.point.chain.torsor _)
  obtain ⟨a, m, e, hm⟩ := exists_pushforward (X := Y) a₀ (A := CommAlgCat.of k A₁)
    (CommAlgCat.ofHom ι)
  have hm' : ∀ y, e.hom.hom ((Y.p.map m).hom y) = ι y :=
    AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hm)
  let ε := CommAlgCat.algEquivOfIso e
  refine ⟨a, m, ε.toMulEquiv.isDomain _, Algebra.FiniteType.equiv ‹_› ε.symm,
    fun y y' h => hι (((hm' y).symm.trans (congrArg e.hom.hom h)).trans (hm' y')),
    fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, hxy⟩ := halg (ε x) ((map_ne_zero_iff ε ε.injective).2 hx)
    exact ⟨y, hy, (map_dvd_iff ε).1 (hxy.trans (hm' y).symm.dvd)⟩
  obtain ⟨-, hl, -⟩ := FrameMaps.le_lift m.hom.hom.chain m.hom.operation_eq
  let φ := UnitLocus.nodeDiscHom m.hom.hom.chain hl
  obtain ⟨s₀, hs₀⟩ := hsec _ φ (UnitLocus.punctured_disc_eq_empty rfl) e.inv.hom
    (congrArg CommAlgCat.Hom.hom ((Iso.comp_inv_eq e).2 hm.symm))
  exact ⟨(UnitLocus.nodePush m.hom.hom.chain hl).isPullback.lift s₀ (𝟙 _)
    (hs₀.trans (Category.id_comp _).symm), IsPullback.lift_snd _ _ _ _⟩

variable [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)

variable (X n) in
include hH in
/-- **The Beilinson–Drinfeld Grassmannian has algebras of isomorphisms.** -/
theorem hasIsomorphismAlgebras_grassmannianRoots :
    HasIsomorphismAlgebras (grassmannianGerbe k H X n) := by
  intro a₀ hd hf
  let Y := grassmannianGerbe k H X n
  obtain ⟨a, m, hdom, hft, hinj, halg, s, hs⟩ := exists_cover_with_section a₀ hd hf
  refine ⟨a, m, hdom, hft, hinj, halg, ?_⟩
  -- the two pullbacks over the pairs of parameters with equal points
  have : Algebra.FiniteType k a.obj.point.chain.algebra := hft
  obtain ⟨R, l₁, l₂, hR, hl, hu⟩ := exists_pairAlgebra a.obj.point.chain.algebra
    a.obj.point.chain.points
  obtain ⟨Q, μ, eQ, hμ⟩ := exists_pushforward (X := Y) a l₂
  have hμ' : Y.p.map μ = l₂ ≫ eQ.inv := ((Iso.comp_inv_eq eQ).2 hμ.symm).symm
  let g : a.obj.point.chain.algebra ⟶ Q.obj.point.chain.algebra := l₁ ≫ eQ.inv
  have hp : ∀ i, Q.obj.point.chain.points i = testHom g ≫ a.obj.point.chain.points
      (labelMap (eqToHom (a.obj.operation_eq.trans Q.obj.operation_eq.symm)) i) := fun i =>
    (μ.hom.hom.chain.points_eq i).trans ((congrArg₂
      (fun f o => testHom f ≫ a.obj.point.chain.points (labelMap o i)) hμ'
      μ.hom.operation_eq).trans (hl _ eQ.inv _).symm)
  obtain ⟨T, hT⟩ := FrameMaps.exists_finset_exists_chainHom a.obj Q.obj g hp s hs
  let I : Ideal Q.obj.point.chain.algebra := Ideal.span (T : Set Q.obj.point.chain.algebra)
  let π' : Q.obj.point.chain.algebra →ₐ[k] Q.obj.point.chain.algebra ⧸ I :=
    Ideal.Quotient.mkₐ k I
  refine ⟨Q.obj.point.chain.algebra ⧸ I, inferInstance, inferInstance, π'.comp g.hom,
    π'.comp (Y.p.map μ).hom, ?_, fun b φ ψ e => ?_, fun L _ _ r => ?_⟩
  · exact hR.of_surjective (π'.comp eQ.inv.hom)
      (Ideal.Quotient.mk_surjective.comp (CommAlgCat.algEquivOfIso eQ).symm.surjective)
  · -- a rational pair of isomorphic pullbacks kills the equations
    obtain ⟨v, hv₁, hv₂⟩ := hu b.obj.point.chain.algebra φ.hom.hom.chain.map
      ψ.hom.hom.chain.map fun j => by
        obtain ⟨i, -, rfl⟩ := (UnitLocus.le_lift_eqToHom _ φ.hom.operation_eq a.obj.isHecke
          b.obj.isHecke).2.2.2 (Set.mem_univ j)
        refine ((φ.hom.hom.chain.points_eq i).symm.trans (ψ.hom.hom.chain.points_eq i)).trans ?_
        rw [ψ.hom.operation_eq, φ.hom.operation_eq]
    let w : Y.p.obj Q ⟶ Y.p.obj b := eQ.hom ≫ v
    have hgw : g ≫ w = φ.hom.hom.chain.map :=
      (Category.assoc _ _ _).trans ((congrArg (l₁ ≫ ·) (eQ.inv_hom_id_assoc v)).trans hv₁)
    have hμw : Y.p.map μ ≫ w = Y.p.map ψ := (congrArg (· ≫ w) hμ').trans
      ((Category.assoc _ _ _).trans ((congrArg (l₂ ≫ ·) (eQ.inv_hom_id_assoc v)).trans hv₂))
    obtain ⟨χ, ⟨hχ, -⟩, -⟩ := Y.existsUnique_factor μ ψ w hμw
    have hker : I ≤ RingHom.ker w.hom := Ideal.span_le.2 fun t ht => RingHom.mem_ker.2 <| by
      have := (hT a.obj b.obj (𝟙 a.obj : a.obj ⟶ a.obj).hom.chain
        (𝟙 a.obj : a.obj ⟶ a.obj).operation_eq (FrameMaps.respectsFrames_hom (𝟙 a.obj))
        χ.hom.hom.chain χ.hom.operation_eq (FrameMaps.respectsFrames_hom χ.hom)
        φ.hom.hom.chain.map ((congrArg (g ≫ ·) hχ).trans (hgw.trans (Category.id_comp _).symm))).1
        ⟨φ.hom.hom.chain, rfl, φ.hom.operation_eq, FrameMaps.respectsFrames_hom φ.hom⟩ t ht
      exact (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hχ.symm) t).trans this
    refine ⟨k, inferInstance, inferInstance,
      e.hom.hom.comp (Ideal.Quotient.liftₐ I w.hom hker), ?_, ?_⟩
    · exact AlgHom.ext fun x =>
        congrArg e.hom.hom (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hgw) x)
    · exact AlgHom.ext fun x =>
        congrArg e.hom.hom (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hμw) x)
  -- a field point of the algebra gives isomorphic pullbacks
  let gL : L →ₐ[k] AlgebraicClosure L := IsScalarTower.toAlgHom k L (AlgebraicClosure L)
  let ρ : Y.p.obj Q ⟶ CommAlgCat.of k (AlgebraicClosure L) :=
    CommAlgCat.ofHom ((gL.comp r).comp π')
  obtain ⟨c, c₁, χ, ν, hc, hc₁, hχ, hν, hgχ⟩ := exists_lifts_comp (Y := Y) g ρ
  obtain ⟨f, hfg, ho, hfr⟩ := (hT c₁.obj c.obj ν.hom.hom.chain ν.hom.operation_eq
    (FrameMaps.respectsFrames_hom ν.hom) χ.hom.hom.chain χ.hom.operation_eq
    (FrameMaps.respectsFrames_hom χ.hom) (eqToHom (hc₁.trans hc.symm)) hgχ).2 fun t ht => by
      refine (CommAlgCat.algEquivOfIso (eqToIso hc)).injective (Eq.trans ?_ (map_zero _).symm)
      refine (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hχ) t).trans ?_
      exact (congrArg (fun z => gL (r z)) (Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.subset_span ht))).trans (by simp)
  have : IsLocalRing c₁.obj.point.chain.algebra := (isLocalRing_and_isSquare_of_eq _ hc₁).1
  have : IsLocalRing c.obj.point.chain.algebra := (isLocalRing_and_isSquare_of_eq _ hc).1
  obtain ⟨F, rfl⟩ := exists_rootedHom_of_chainHom f
    (isLocalRing_and_isSquare_of_eq _ hc).2 fun h => exists_runPushMap hH f h
  let φ₀ : c₁ ⟶ c := ObjectProperty.homMk
    ({ hom := F, operation_eq := ho, frame_eq := hfr } : RootedGrassmannianPoint.Hom c₁.obj c.obj)
  refine ⟨AlgebraicClosure L, inferInstance, inferInstance, gL, c, ν ≫ φ₀, μ ≫ χ, hc, ?_, ?_⟩
  · refine ((congrArg (· ≫ eqToHom hc) ((Y.p.map_comp ν φ₀).trans
      (congrArg (Y.p.map ν ≫ ·) (hfg : Y.p.map φ₀ = _)))).trans
      ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (Y.p.map ν ≫ ·) (eqToHom_trans _ _)).trans hν
  · exact (congrArg (· ≫ eqToHom hc) (Y.p.map_comp μ χ)).trans
      ((Category.assoc _ _ _).trans (congrArg (Y.p.map μ ≫ ·) hχ))

include hH in
/-- **The affine Grassmannian at a rational point has algebras of isomorphisms.** -/
theorem hasIsomorphismAlgebras_grassmannianFibre (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    HasIsomorphismAlgebras (grassmannianGerbeAt (H := H) x) := by
  intro a₀ hd hf
  obtain ⟨a, m, hdom, hft, hinj, halg, B, _, _, q₁, q₂, hB, hq, hq'⟩ :=
    hasIsomorphismAlgebras_grassmannianRoots X 0 hH a₀.obj hd hf
  have ha := RootedGrassmannianPoint.IsAt.of_hom m a₀.property
  refine ⟨⟨a, ha⟩, ObjectProperty.homMk m, hdom, hft, hinj, halg, B,
    inferInstance, inferInstance, q₁, q₂, hB, fun b φ ψ e => hq b.obj φ.hom ψ.hom e,
    fun L _ _ r => ?_⟩
  obtain ⟨L', _, _, g, c, φ, ψ, h, h₁, h₂⟩ := hq' L r
  exact ⟨L', inferInstance, inferInstance, g,
    ⟨c, RootedGrassmannianPoint.IsAt.of_hom φ ha⟩,
    ObjectProperty.homMk φ, ObjectProperty.homMk ψ, h, h₁, h₂⟩

end LanglandsTheory
