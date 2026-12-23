import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.LanglandsTheory.GrassmannianModels.ChainModel
import Canon.Lemmas.LanglandsTheory.GrassmannianModels.Localisation
import Canon.Lemmas.LanglandsTheory.Grassmannian.BaseChange
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.LanglandsTheory.Tori.PositionBaseChange
import Canon.Lemmas.LanglandsTheory.Spherical.RootMaps
import Canon.Lemmas.LanglandsTheory.UnitSection.TrivialRuns
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine

/-!
# Models of finite type of field points of the Grassmannian

For a connected reductive group on a smooth projective curve, a point of the Beilinson–Drinfeld
Grassmannian over a field in which every element is a square comes from one over a finitely
generated subalgebra.  The chain descends with its trivialisation, and after inverting one element
its relative determinants are free, so that it has free roots.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Theorem 3.1.3.

## Main results

* `LanglandsTheory.GrassmannianModels.exists_point_model`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation LanglandsTheory.PointsDescend

namespace LanglandsTheory.GrassmannianModels

/-- A semilinear map with spanning values from a module that a unit moves into the multiples of
one element gives a generator. -/
theorem surjective_toSpanSingleton {R R' M M' : Type*} [CommRing R] [CommRing R'] [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R' M'] {σ : R →+* R'} (p : M →ₛₗ[σ] M')
    (hp : Submodule.span R' (Set.range p) = ⊤) {f : R} (hf : IsUnit (σ f)) {m : M}
    (hm : ∀ x : M, f • x ∈ Submodule.span R {m}) :
    Function.Surjective (LinearMap.toSpanSingleton R' M' (p m)) := by
  refine LinearMap.range_eq_top.1 (top_unique (hp ▸ Submodule.span_le.2 ?_))
  rintro _ ⟨x, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hm x)
  refine ⟨↑hf.unit⁻¹ * σ c, ?_⟩
  rw [LinearMap.toSpanSingleton_apply, mul_smul, ← map_smulₛₗ, hc, map_smulₛₗ, ← mul_smul,
    hf.val_inv_mul, one_smul]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

omit [Algebra.FiniteType k H] in
/-- The map of bundles of a morphism between nodes around given labels. -/
theorem pushTorsor_hom [IsProper X.hom] {A B : ChainPoint.{u, w} X (hopfGroup k H)}
    (f : ChainPoint.Hom A B) {L : Set (Label A.operation)} {L' : Set (Label B.operation)}
    {N : ChainNode A.operation} {N' : ChainNode B.operation}
    (h : N.around L ≤ (N'.around L').lift f.operation) :
    (ChainPoint.pushTorsor f h).hom = (f.torsor (N'.around L')).hom ≫ (A.restrict h).hom :=
  rfl

omit [Algebra.FiniteType k H] in
/-- **A section that comes from the source gives one that the morphism keeps.** -/
theorem exists_frame_of_frameDescends [IsSmoothProjectiveCurve X.hom]
    {A B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {L : Set (Label A.operation)} {L' : Set (Label B.operation)}
    (N : ChainNode A.operation) (N' : ChainNode B.operation)
    {t : testScheme (PuncturedDiscData.functionsFunctor.obj ((N'.around L').disc B.points)) ⟶
      (B.torsor (N'.around L')).tot}
    (h : FrameDescends f (N'.around L') t) (hN : N.around L = (N'.around L').lift f.operation) :
    ∃ s : testScheme (PuncturedDiscData.functionsFunctor.obj (A.discOn L)) ⟶
        (A.torsor (N.around L)).tot,
      s ≫ (A.torsor (N.around L)).proj = 𝟙 _ ∧
        ∀ hle : N.around L ≤ (N'.around L').lift f.operation,
          t ≫ (ChainPoint.pushTorsor f hle).hom =
            functionsTestHom X (ChainPoint.pushDiscHom f hle.1) ≫ s := by
  obtain ⟨s, hs, hs'⟩ := exists_section_of_frameDescends f h hN
  exact ⟨s, hs, fun hle => (congrArg (t ≫ ·) (pushTorsor_hom f hle)).trans
    (hs' hle (ChainPoint.pushDiscHom f hle.1) rfl)⟩

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  [IsSmoothProjectiveCurve X.hom] {n : ℕ}

/-- **A map of chains that keeps the trivialisations is a morphism** from a point with free
roots to one over a local algebra in which every unit is a square. -/
theorem exists_hom_of_free (hH : HopfAlgebra.IsReductive k H)
    {a A : RootedGrassmannianPoint k H X n}
    [IsLocalRing A.point.chain.algebra]
    (hsq : ∀ c : A.point.chain.algebra, IsUnit c → IsSquare c)
    (F : ChainPoint.Hom a.point.chain A.point.chain)
    (hfree : ∀ D, Nonempty (a.point.root D ≃ₗ[a.point.chain.algebra] a.point.chain.algebra))
    (ho : F.operation = eqToHom (a.operation_eq.trans A.operation_eq.symm))
    (hf : A.frame ≫ (ChainPoint.pushTorsor F (L := Set.univ) (L' := Set.univ)
        (n := ChainPoint.startNode a.isHecke) (n' := ChainPoint.startNode A.isHecke)
        (start_le_lift a.isHecke A.isHecke a.not_precedes F.operation)).hom =
      functionsTestHom X (ChainPoint.pushDiscHom F (L := Set.univ) (L' := Set.univ)
        (Set.subset_univ _)) ≫ a.frame) :
    ∃ φ : a ⟶ A, φ.hom.chain = F := by
  obtain ⟨φ, rfl⟩ := exists_rootedHom_of_free F hfree hsq fun h => exists_runPushMap hH F h
  exact ⟨⟨φ, ho, hf⟩, rfl⟩

/-- **A chain with free relative determinants that maps to the chain of a point with the
trivialisation gives a point that maps to it.** -/
theorem exists_point_of_free (hH : HopfAlgebra.IsReductive k H)
    (A : RootedGrassmannianPoint k H X n)
    [IsLocalRing A.point.chain.algebra]
    (hsq : ∀ c : A.point.chain.algebra, IsUnit c → IsSquare c)
    (C : ChainPoint.{u, u + 1} X (hopfGroup k H)) (hop : C.operation = A.point.chain.operation)
    (F : ChainPoint.Hom C A.point.chain) (ho : F.operation = eqToHom hop)
    (hF : FrameDescends F ((ChainPoint.startNode A.isHecke).around Set.univ) A.frame)
    (hgen : ∀ E : RootSet C.operation, Nonempty (C.RunDet E ≃ₗ[C.algebra] C.algebra))
    (hft : Algebra.FiniteType k C.algebra) (hinj : Function.Injective F.map.hom) :
    ∃ (a : RootedGrassmannianPoint k H X n) (φ : a ⟶ A),
      Algebra.FiniteType k a.point.chain.algebra ∧ Function.Injective φ.hom.chain.map.hom := by
  have hH' : (colour C.operation).isHecke = true := hop ▸ A.isHecke
  obtain ⟨sec, hsec, hsec'⟩ := exists_frame_of_frameDescends F (L := Set.univ) (L' := Set.univ)
    (ChainPoint.startNode hH') (ChainPoint.startNode A.isHecke) (t := A.frame) hF
    (lift_nodes_of_eqToHom hop ho hH' A.isHecke).1.symm
  let e := fun E => (hgen E).some
  let a : RootedGrassmannianPoint k H X n :=
    { point := UnitSection.freeRooted C (fun E => (e E).toLinearMap) (fun E => (e E).bijective)
        fun _ _ _ => Grassmannian.not_isSplit_identity (hop.trans A.operation_eq)
      operation_eq := hop.trans A.operation_eq
      frame := sec
      frame_proj := hsec }
  obtain ⟨φ, hφ⟩ := exists_hom_of_free hH (a := a) (A := A) hsq F
    (fun _ => ⟨LinearEquiv.refl _ _⟩) ho
    (hsec' (start_le_lift a.isHecke A.isHecke a.not_precedes F.operation))
  refine ⟨a, φ, hft, ?_⟩
  rw [hφ]
  exact hinj

/-- **A point of the Grassmannian over a field with square roots comes from one over a finitely
generated subalgebra.** -/
theorem exists_point_model (hH : HopfAlgebra.IsReductive k H) (A : RootedGrassmannianPoint k H X n)
    (hA : IsField A.point.chain.algebra)
    (hsq : ∀ c : A.point.chain.algebra, IsUnit c → IsSquare c) :
    ∃ (a : RootedGrassmannianPoint k H X n) (φ : a ⟶ A),
      Algebra.FiniteType k a.point.chain.algebra ∧ Function.Injective φ.hom.chain.map.hom := by
  classical
  have : IsDomain A.point.chain.algebra := hA.isDomain
  let _ := hA.toField
  have : IsLocalRing A.point.chain.algebra := inferInstance
  have : Algebra.Smooth k H := hH.1
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨S, C, F, hop, hal, hS, -, hF₂, hFD⟩ := exists_chain_model hμ A
  have hdom : IsDomain C.algebra := by rw [hal]; exact inferInstanceAs (IsDomain S)
  have hinj : Function.Injective F.map.hom := by
    rw [hF₂]
    exact Subtype.val_injective.comp (CommAlgCat.algEquivOfIso (eqToIso hal)).injective
  -- one element frees all relative determinants
  choose f hf₀ m hm using fun D : RootSet C.operation =>
    have := LanglandsSpectral.invertible_runDet_chainPoint hH C D
    exists_smul_mem_span C.algebra (C.RunDet D)
  have : Finite (RootSet C.operation) :=
    Finite.of_injective RootSet.carrier fun D D' h => RootSet.ext h
  have := Fintype.ofFinite (RootSet C.operation)
  obtain ⟨b, hb⟩ := hA.mul_inv_cancel (a := F.map.hom (∏ D, f D)) fun h =>
    Finset.prod_ne_zero_iff.2 (fun D _ => hf₀ D) (hinj (h.trans (map_zero _).symm))
  let S' : Subalgebra k A.point.chain.algebra := S ⊔ Algebra.adjoin k ({b} : Set _)
  have hSS : S ≤ S' := le_sup_left
  let ι : C.algebra ⟶ subAlg S' := eqToHom hal ≫ subIncl hSS
  have hψ : ι ≫ subVal S' = F.map :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (CommAlgCat.hom_ext rfl)).trans hF₂.symm)
  have hunit : IsUnit (ι.hom (∏ D, f D)) :=
    IsUnit.of_mul_eq_one ⟨b, le_sup_right (a := S) (Algebra.subset_adjoin rfl)⟩
      (Subtype.ext ((congrArg (fun t => t.hom (∏ D, f D) * b) hψ).trans hb))
  let m₀ := LanglandsSpectral.ChainPoint.toPush C F.operation ι
  obtain ⟨F', hg, hm', hFD'⟩ := exists_push_section F ι (subVal S') hψ
    (N := (ChainPoint.startNode A.isHecke).around Set.univ) (t := A.frame) A.frame_proj hFD
  -- free roots
  have hgen : ∀ E : RootSet (LanglandsSpectral.ChainPoint.push C F.operation ι).operation,
      Nonempty ((LanglandsSpectral.ChainPoint.push C F.operation ι).RunDet E
        ≃ₗ[(LanglandsSpectral.ChainPoint.push C F.operation ι).algebra]
          (LanglandsSpectral.ChainPoint.push C F.operation ι).algebra) := fun E => by
    obtain ⟨p, hspan, -⟩ := exists_runPushMap hH m₀ (RootSet.isComap_comap m₀.operation E)
    have hu : IsUnit (m₀.map.hom.toRingHom (f (RootSet.comap m₀.operation E))) := by
      refine isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem f (Finset.mem_univ _))) hunit
    have := LanglandsSpectral.invertible_runDet_chainPoint hH
      (LanglandsSpectral.ChainPoint.push C F.operation ι) E
    exact ⟨(LinearEquiv.ofBijective _ (Module.Invertible.bijective_of_surjective
      (surjective_toSpanSingleton p hspan hu (hm _)))).symm⟩
  refine exists_point_of_free hH A hsq (LanglandsSpectral.ChainPoint.push C F.operation ι) rfl F'
    (hg.trans (eqToHom_refl _ _).symm) hFD' hgen
    ((Subalgebra.fg_iff_finiteType S').1 (hS.sup ⟨{b}, by rw [Finset.coe_singleton]⟩)) ?_
  rw [hm']
  exact Subtype.val_injective

end LanglandsTheory.GrassmannianModels
