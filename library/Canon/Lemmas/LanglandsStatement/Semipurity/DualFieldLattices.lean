import Canon.Lemmas.ClassicalLanglands.LocalFrame.ModuleLocalization
import Canon.Lemmas.LanglandsStatement.Semipurity.DualChartBound
import Canon.Lemmas.LanglandsStatement.Semipurity.LocalizedTopHomology
import Canon.Lemmas.LanglandsStatement.Semipurity.OrbitBound

/-!
# Support and fields of the dual of a module on a chart

On a chart isomorphic to affine space let `N` be the chart module dual to `M`, given by dual
resolutions. On a basic open, `N` is zero if `M` is, and vector fields with stable lattices for `M`
have stable lattices for `N`. So what equivariance gives for a module near an orbit holds for its
dual on the chart.

## Main results

* `Semipurity.subsingleton_dual_basicOpen`: the support.
* `Semipurity.hasFieldLattices_dual`: the fields.
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement Monodromic DifferentialFrame

noncomputable section

namespace Semipurity

/-- In a lattice containing `m b`, the image of it by a function times an operator is one of the
lattice if that by a function minus this product is. -/
theorem smul_smul_mem_of_sub_mul_smul_mem {A D : Type*} [CommRing A] [Ring D] {ψ : A →+* D}
    {M : Type*} [AddCommGroup M] [Module D M] {r : ℕ} {m : Fin r → M} {b : Fin r} {a c : A} {v : D}
    (h : (ψ a - ψ c * v) • m b ∈ (combination ψ m).range) :
    ψ c • v • m b ∈ (combination ψ m).range := by
  have h' := sub_mem (smul_mem_range_combination ψ a (self_mem_range_combination ψ m b)) h
  rwa [sub_smul, mul_smul, sub_sub_cancel] at h'

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))
  (hpoly : Function.Bijective
    (MvPolynomial.aeval c.coord : MvPolynomial (Fin n) k →ₐ[k] Γ(X.left, U)))

include hpoly in
/-- The Weyl algebra has a frame over the functions of the chart, localised by the restriction of
operators to a basic open, along which sections of a quasi-coherent module localise. -/
theorem exists_weylFrame_localization (g : Γ(X.left, U)) :
    letI := restrictionAlgebra X (X.left.basicOpen_le g)
    ∃ (Φ : DifferentialFrame Γ(X.left, U) (WeylAlgebra k (Fin n)) n)
      (ψ : WeylAlgebra k (Fin n) →+* differentialOperatorsOn X (X.left.basicOpen g)),
      (∀ f, chartWeylHom X hU c (Φ.coeff f) = functionOperators X U f) ∧
      (∀ i, Φ.op i = WeylAlgebra.D i) ∧ (∀ f, ∃ p, Φ.coeff f = Weyl.xPoly p) ∧
      (∀ P, ψ P = restrictOperators X (X.left.basicOpen_le g) (chartWeylHom X hU c P)) ∧
      ∀ M : SheafOfModules.{u} (differentialOperatorSheaf X), isQuasicoherentDModule X M →
        IsModuleLocalization (Submonoid.powers g) Φ (differentialFrameBasicOpen X hU g c) ψ
          (M := (weylRestrict hU c).obj ((sectionsAt U).obj M))
          (M' := sectionsModule X M (X.left.basicOpen g))
          (restrictModule X M (X.left.basicOpen_le g)) := by
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  let e := RingEquiv.ofBijective (chartWeylHom X hU c).toRingHom
    (chartWeylHom_bijective X hU c hpoly)
  have hc : ∀ f, chartWeylHom X hU c (((differentialFrameOn X hU c).mapEquiv e.symm).coeff f) =
      functionOperators X U f := fun f =>
    (e.apply_symm_apply _).trans (coe_differentialFrameOn_coeff X hU c f)
  have ho : ∀ i, chartWeylHom X hU c (((differentialFrameOn X hU c).mapEquiv e.symm).op i) =
      (differentialFrameOn X hU c).op i := fun i => e.apply_symm_apply _
  refine ⟨(differentialFrameOn X hU c).mapEquiv e.symm,
    (restrictOperators X (X.left.basicOpen_le g)).toRingHom.comp (chartWeylHom X hU c).toRingHom,
    hc, fun i => e.injective ((ho i).trans (chartWeylHom_D X hU c i).symm), fun f => ?_,
    fun P => rfl, fun M hM => ?_⟩
  · obtain ⟨p, rfl⟩ := hpoly.2 f
    exact ⟨p, e.injective ((hc _).trans ((differentialFrameOn X hU c).weylHom_xPoly
      (fun a => (coe_differentialFrameOn_coeff X hU c _).trans (functionOperators_algebraMap a))
      c.coord (differentialFrameOn_der_coord X hU c) p |>.trans
        (coe_differentialFrameOn_coeff X hU c _)).symm)⟩
  have h := isModuleLocalization_restriction X hU c g M hM
  refine ⟨⟨h.isLocalization, fun f => ?_, fun i => ?_⟩, fun P m => ?_, h.surj, fun m hm => ?_⟩
  · change restrictOperators X (X.left.basicOpen_le g) (chartWeylHom X hU c _) = _
    rw [hc]
    exact (congrArg _ (coe_differentialFrameOn_coeff X hU c f).symm).trans (h.map_coeff f)
  · change restrictOperators X (X.left.basicOpen_le g) (chartWeylHom X hU c _) = _
    rw [ho]
    exact h.map_op i
  · exact h.map_smul _ m
  · obtain ⟨s, hs, e'⟩ := h.exists_of_eq_zero m hm
    refine ⟨s, hs, ?_⟩
    change chartWeylHom X hU c _ • (show sectionsModule X M U from m) = 0
    rw [hc]
    exact (coe_differentialFrameOn_coeff X hU c s) ▸ e'

variable [Smooth X.hom] {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
  (hM : isQuasicoherentDModule X M) (hN : IsChartModule U N)
  (R : ProjectiveResolution ((weylRestrict hU c).obj ((sectionsAt U).obj M)))
  [∀ p, Module.Finite (WeylAlgebra k (Fin n)) (R.complex.X p)]
  (R' : ProjectiveResolution
    (Weyl.leftToRight.obj ((weylRestrict hU c).obj ((sectionsAt U).obj N))))
  {l : ℕ} (θ : ∀ p q : ℕ, p + q = l → (R'.complex.X q ≃ₗ[(WeylAlgebra k (Fin n))ᵐᵒᵖ]
    (R.complex.X p →ₗ[WeylAlgebra k (Fin n)] WeylAlgebra k (Fin n))))
  (hθ : ∀ (p q : ℕ) (h : p + (q + 1) = l) (h' : p + 1 + q = l) (x : R'.complex.X (q + 1)),
    θ (p + 1) q h' ((R'.complex.d (q + 1) q).hom x) =
      dualPrecomp (R.complex.d (p + 1) p).hom (θ p (q + 1) h x))
  (hR : IsZero (R.complex.X (l + 1))) (hl : 0 < l) (g : Γ(X.left, U))

omit [CharZero k] [Smooth X.hom] in
include hU in
/-- The restriction of a power of the function to its basic open is invertible. -/
theorem exists_mul_restrictSections_eq_one {s : Γ(X.left, U)} (hs : s ∈ Submonoid.powers g) :
    ∃ a, a * restrictSections X (X.left.basicOpen_le g) s = 1 := by
  obtain ⟨j, rfl⟩ := hs
  obtain ⟨a, ha⟩ := exists_mul_pow_restrictSections_eq_one hU g j
  exact ⟨a, (congrArg _ (map_pow _ g j)).trans ha⟩

/-- The restriction from the chart of the right module of the sections, as left sections. -/
def rightRestrict : Weyl.leftToRight.obj ((weylRestrict hU c).obj ((sectionsAt U).obj N)) →+
    sectionsModule X N (X.left.basicOpen g) :=
  restrictModule X N (X.left.basicOpen_le g)

omit [Smooth X.hom] in
/-- The right action restricts to the action of the transpose. -/
theorem rightRestrict_smul (P : WeylAlgebra k (Fin n))
    (x : Weyl.leftToRight.obj ((weylRestrict hU c).obj ((sectionsAt U).obj N))) :
    rightRestrict hU c g (MulOpposite.op P • x) =
      restrictOperators X (X.left.basicOpen_le g) (chartWeylHom X hU c
        (WeylAlgebra.principalAntiautomorphism k (Fin n) (MulOpposite.op P))) •
          rightRestrict hU c g x :=
  restrictModule_smul X N _ _ _

omit [Smooth X.hom] in
/-- The right action of a function restricts to multiplication by it. -/
theorem rightRestrict_coeff_smul {Φ : DifferentialFrame Γ(X.left, U) (WeylAlgebra k (Fin n)) n}
    (hc : ∀ f, chartWeylHom X hU c (Φ.coeff f) = functionOperators X U f)
    (hx : ∀ f, ∃ p, Φ.coeff f = Weyl.xPoly p) (f : Γ(X.left, U))
    (x : Weyl.leftToRight.obj ((weylRestrict hU c).obj ((sectionsAt U).obj N))) :
    rightRestrict hU c g (MulOpposite.op (Φ.coeff f) • x) =
      mulOn X _ (restrictSections X (X.left.basicOpen_le g) f) • rightRestrict hU c g x := by
  obtain ⟨p, hp⟩ := hx f
  rw [rightRestrict_smul, hp, principalAntiautomorphism_xPoly, ← hp, hc]
  exact congrArg (· • _) (restrictOperators_mulOn _ f)

omit [Smooth X.hom] in
include hM hN hpoly hθ hR hl in
/-- The dual is zero on a basic open on which the module is. -/
theorem subsingleton_dual_basicOpen
    (h0 : Subsingleton (sectionsModule X M (X.left.basicOpen g))) :
    Subsingleton (sectionsModule X N (X.left.basicOpen g)) := by
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  have : HasExt.{u} (ModuleCat.{u} (differentialOperatorsOn X (X.left.basicOpen g))) :=
    CategoryTheory.hasExt_of_enoughProjectives _
  obtain ⟨Φ, ψ, hc, -, hx, -, hloc⟩ := exists_weylFrame_localization hU c hpoly g
  let MB := ModuleCat.of (differentialOperatorsOn X (X.left.basicOpen g))
    (sectionsModule X M (X.left.basicOpen g))
  have : Subsingleton MB := h0
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨a, t, rfl⟩ := hN.exists_eq_smul_restrictModule hU g y
  obtain ⟨s, hs, e⟩ := exists_coeff_smul_eq_zero (MB := MB) (hloc M hM) R R' θ hθ hR hl
    (ModuleCat.isZero_of_subsingleton MB) t
  have e'' := (rightRestrict_coeff_smul hU c g hc hx s _).symm.trans
    ((congrArg (rightRestrict hU c g) e).trans (map_zero _))
  obtain ⟨b, hb⟩ := exists_mul_restrictSections_eq_one hU g hs
  have e3 := congrArg (mulOn X _ b • ·) e''
  simp only [mulOn_smul_smul, hb, map_one, one_smul, smul_zero] at e3
  exact (congrArg (mulOn X _ a • ·) e3).trans (smul_zero _)

include hM hN hpoly hθ hR hl in
/-- Fields with stable lattices for the module on a basic open have stable lattices for its
dual. -/
theorem hasFieldLattices_dual {d : ℕ} (h : HasFieldLattices M d (X.left.basicOpen g)) :
    HasFieldLattices N d (X.left.basicOpen g) := by
  classical
  obtain ⟨v, f, hbr, hdet, hlat⟩ := h
  refine ⟨v, f, hbr, hdet, ?_⟩
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  let W := X.left.basicOpen g
  have : HasExt.{u} (ModuleCat.{u} (differentialOperatorsOn X W)) :=
    CategoryTheory.hasExt_of_enoughProjectives _
  have hW : IsAffineOpen W := hU.basicOpen g
  have : Algebra.Smooth k Γ(X.left, W) := smooth_sections (k := k) hW
  have : IsNoetherianRing Γ(X.left, W) := Algebra.FiniteType.isNoetherianRing k _
  have := isNoetherianRing_differentialOperatorsOn W hW (basicOpenCoordinates X hU g c)
  obtain ⟨Φ, ψ, hc, ho, hx, hψ, hloc⟩ := exists_weylFrame_localization hU c hpoly g
  let Ψ := differentialFrameBasicOpen X hU g c
  have hΨ : ∀ a, Ψ.coeff a = mulOn X W a := coe_differentialFrameOn_coeff X hW _
  let MB := ModuleCat.of (differentialOperatorsOn X W) (sectionsModule X M W)
  have hlat' : IsLatticeModule Ψ.coeff (fun a => (v a).1) MB := by
    rw [show Ψ.coeff = functionOperators X W from RingHom.ext hΨ]
    exact hlat
  let τ := (WeylAlgebra.principalAntiautomorphism k (Fin n)).toRingEquiv.toRingHom
  have hτc : ∀ a, τ (MulOpposite.op (Φ.coeff a)) = Φ.coeff a := fun a => by
    obtain ⟨p, hp⟩ := hx a
    rw [hp]
    exact principalAntiautomorphism_xPoly p
  have hτo : ∀ i, τ (MulOpposite.op (Φ.op i)) = -Φ.op i := fun i => by
    rw [ho]
    change (WeylAlgebra.transposeHom k (Fin n) (WeylAlgebra.D i)).unop = _
    simp [WeylAlgebra.transposeHom, WeylAlgebra.D]
  let res := rightRestrict (N := N) hU c g
  refine ⟨(hN.basicOpen hU g).2, fun s => ?_⟩
  have hvW : ∀ j x, ((v j).1 : differentialOperatorsOn X W) * Ψ.coeff x =
      Ψ.coeff x * (v j).1 + Ψ.coeff (vectorFieldDerivation (v j) x) := fun j x =>
    (congrArg ((v j).1 * ·) (hΨ x)).trans
      (((vectorField_mul_mulOn (v j) x).trans (add_comm _ _)).trans
      (congrArg₂ (· + ·) (congrArg (· * (v j).1) (hΨ x).symm) (hΨ _).symm))
  choose a t ht using hN.exists_eq_smul_restrictModule hU g
  obtain ⟨r, m, hs, hm⟩ := exists_localizedLattice (MB := MB) (hloc M hM) R R' θ hθ hR hl
    (v := fun j => (v j).1) (δ := fun j x => vectorFieldDerivation (v j) x)
    hvW
    (fun j => vectorField_mem_orderLT hW _ (v j)) hlat'
    (s.image fun y : sectionsModule X N W =>
      (show Weyl.leftToRight.obj ((weylRestrict hU c).obj ((sectionsAt U).obj N)) from t y))
  let m' : Fin r → sectionsModule X N W := fun b => res (m b)
  have hunit : ∀ {w : Γ(X.left, U)}, w ∈ Submonoid.powers g → ∀ {y : sectionsModule X N W},
      mulOn X W (restrictSections X (X.left.basicOpen_le g) w) • y ∈
        (combination (functionOperators X W) m').range →
      y ∈ (combination (functionOperators X W) m').range := fun {w} hw {y} hy => by
    obtain ⟨b, hb⟩ := exists_mul_restrictSections_eq_one hU g hw
    have h1 := smul_mem_range_combination (functionOperators X W) b hy
    change mulOn X W b • mulOn X W _ • y ∈ _ at h1
    rwa [mulOn_smul_smul, hb, map_one, one_smul] at h1
  have hsum : ∀ (w : Γ(X.left, U)) (x) (cc : Fin r → Γ(X.left, U)),
      MulOpposite.op (Φ.coeff w) • x = ∑ b, MulOpposite.op (Φ.coeff (cc b)) • m b →
      mulOn X W (restrictSections X (X.left.basicOpen_le g) w) • res x ∈
        (combination (functionOperators X W) m').range := fun w x cc e => by
    refine ⟨fun b => restrictSections X (X.left.basicOpen_le g) (cc b), ?_⟩
    rw [← rightRestrict_coeff_smul hU c g hc hx w x, e, map_sum, combination_apply]
    exact Finset.sum_congr rfl fun b _ => (rightRestrict_coeff_smul hU c g hc hx _ _).symm
  refine ⟨r, m', fun y hy => ?_, fun j b => ?_⟩
  · obtain ⟨w, hw, cc, e⟩ := hs (t y) (Finset.mem_image_of_mem _ hy)
    rw [ht y]
    refine smul_mem_range_combination (functionOperators X W) (a y) (hunit hw ?_)
    exact hsum w _ cc e
  · obtain ⟨q, hq, hqv⟩ := vectorField_mem_orderLT hW (basicOpenCoordinates X hU g c) (v j)
    have hfl := (hloc M hM).toIsFrameLocalization
    have := hfl.isLocalization
    obtain ⟨w, hw, p, hp, hpq⟩ := exists_map_eq_C_mul (Submonoid.powers g) hq
    have hP : ψ (Φ.nf p) = Ψ.coeff (restrictSections X (X.left.basicOpen_le g) w) * (v j).1 := by
      rw [hfl.map_nf, hpq, Ψ.nf_C_mul]
      exact congrArg (_ * ·) hqv
    obtain ⟨h', hh'⟩ : τ (MulOpposite.op (Φ.nf p)) + Φ.nf p ∈ Φ.coeff.range :=
      transpose_op_add_mem_range Φ τ hτc hτo (Φ.nf_mem_orderLT hp)
    obtain ⟨w', hw', cc, e⟩ := hm j b (Φ.nf p) _ hP
    have h2 := hunit hw' (hsum w' _ cc e)
    rw [rightRestrict_smul] at h2
    change restrictOperators X _ (chartWeylHom X hU c (τ (MulOpposite.op (Φ.nf p)))) • m' b ∈ _
      at h2
    rw [← hψ] at h2
    let rX := restrictSections X (X.left.basicOpen_le g)
    have hval : ψ (τ (MulOpposite.op (Φ.nf p))) = mulOn X W (rX h') - mulOn X W (rX w) * (v j).1 :=
      (congrArg ψ (eq_sub_of_add_eq hh'.symm)).trans ((map_sub ψ _ _).trans (congrArg₂ (· - ·)
        ((hfl.map_coeff h').trans (hΨ _)) (hP.trans (congrArg (· * (v j).1) (hΨ _)))))
    rw [hval] at h2
    refine hunit hw ?_
    exact smul_smul_mem_of_sub_mul_smul_mem (A := Γ(X.left, W))
      (D := (differentialOperatorSheaf X).obj.obj (op W)) (ψ := functionOperators X W)
      (M := (sectionsAt W).obj N) (a := rX h') (c := rX w) (v := (v j).1) (b := b) (m := m') h2

end Semipurity
