import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.ChartLocality
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.CurveTrivial
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Varieties

/-!
# Values at field points of crystals that are strictly coconnective at charts

A crystal on a smooth curve without homology in degrees at least zero at the smooth charts has, at
points with field algebras, none in positive degrees, and none in degree zero where the point is
not constant: a field point comes from a chart, flatly unless it is over a closed point, where the
fibre shifts degrees by at most one.

## Main results

* `LanglandsTheory.ExactAbove.quotient_maximal`: the fibre at a closed point of a Dedekind scheme;
* `LanglandsTheory.CrystalPoint.homologyVanishes_of_coconnective_charts`;
* `LanglandsTheory.CrystalPoint.homologyVanishes_of_coconnective_charts_of_not_constant`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack CommDGAlgCat

noncomputable section

namespace LanglandsTheory

namespace ExactAbove

variable {A : Type u} [CommRing A] {ι : Type*} {c : ι → ι →₀ A} {deg : ι → ℤ} {m : ℤ}
  {N N₁ N₂ N₃ : Type u} [AddCommGroup N] [Module A N] [AddCommGroup N₁] [Module A N₁]
  [AddCommGroup N₂] [Module A N₂] [AddCommGroup N₃] [Module A N₃]

/-- Exactness above a degree passes to quotients, one degree higher. -/
theorem of_exact_right (hd : ∀ i, coeffDiff c A (c i) = 0)
    (hdeg : ∀ i j, c i j ≠ 0 → deg j = deg i - 1) {f : N₁ →ₗ[A] N₂} {g : N₂ →ₗ[A] N₃}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (h₁ : ExactAbove c deg m N₁) (h₂ : ExactAbove c deg m N₂) :
    ExactAbove c deg (m + 1) N₃ := by
  intro n hn z hz hdz
  obtain ⟨y, hy, rfl⟩ := exists_mapRange_eq g hz fun i => hg _
  rw [coeffDiff_mapRange] at hdz
  obtain ⟨v, hv, hfv⟩ := exists_mapRange_eq f (coeffDiff_mem hdeg hy) fun i => (hfg _).1 (by
    simpa using DFunLike.congr_fun hdz i)
  obtain ⟨v', hv', hdv'⟩ := h₁ (n - 1) (by omega) v hv
    (Finsupp.mapRange_injective f (map_zero f) hf (by
      show Finsupp.mapRange.linearMap f (coeffDiff c N₁ v) = Finsupp.mapRange.linearMap f 0
      rw [← coeffDiff_mapRange, hfv, coeffDiff_coeffDiff hd, map_zero]))
  rw [sub_add_cancel] at hv'
  obtain ⟨w, hw, hdw⟩ := h₂ n (by omega) (y - Finsupp.mapRange.linearMap f v')
    (sub_mem hy (mapRange_mem hv')) (by rw [map_sub, coeffDiff_mapRange, hdv', hfv, sub_self])
  refine ⟨Finsupp.mapRange.linearMap g w, mapRange_mem hw, ?_⟩
  rw [coeffDiff_mapRange, hdw, map_sub, sub_eq_self]
  ext i
  simp [hfg.apply_apply_eq_zero]

/-- Exactness above a degree passes to retracts. -/
theorem of_retract (s : N →ₗ[A] N₁) (r : N₁ →ₗ[A] N) (hrs : ∀ x, r (s x) = x)
    (h : ExactAbove c deg m N₁) : ExactAbove c deg m N := by
  intro n hn z hz hdz
  obtain ⟨w, hw, hdw⟩ := h n hn (Finsupp.mapRange.linearMap s z) (mapRange_mem hz)
    (by rw [coeffDiff_mapRange, hdz, map_zero])
  refine ⟨Finsupp.mapRange.linearMap r w, mapRange_mem hw, ?_⟩
  rw [coeffDiff_mapRange, hdw]
  ext i
  simp [hrs]

/-- **The fibre at a closed point of a Dedekind scheme shifts degrees by at most one.** -/
theorem quotient_maximal [IsDedekindDomain A] (hd : ∀ i, coeffDiff c A (c i) = 0)
    (hdeg : ∀ i j, c i j ≠ 0 → deg j = deg i - 1) (h : ExactAbove c deg m A) {p : Ideal A}
    [p.IsMaximal] (hp : p ≠ ⊥) : ExactAbove c deg (m + 1) (A ⧸ p) := by
  obtain ⟨t, ht, ht2⟩ := SetLike.exists_of_lt (Ideal.pow_succ_lt_pow hp (i := 1))
  rw [pow_one] at ht
  have ht0 : t ≠ 0 := fun h0 => ht2 (h0 ▸ zero_mem _)
  obtain ⟨q, hq⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem (I := p)).2 ht)
  obtain ⟨g, hgq, hgp⟩ : ∃ g ∈ q, g ∉ p := by
    by_contra hne
    push Not at hne
    refine ht2 ((Ideal.span_singleton_le_iff_mem (I := p ^ (1 + 1))).1 ?_)
    rw [hq, pow_succ, pow_one]
    exact Ideal.mul_mono_right hne
  let T := Ideal.span {t}
  have hT : ExactAbove c deg (m + 1) (A ⧸ T) := by
    refine of_exact_right hd hdeg (f := LinearMap.lsmul A A t) (g := T.mkQ)
      (fun a b hab => mul_left_cancel₀ ht0 hab) (Submodule.mkQ_surjective _) (fun a => ?_) h h
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton']
    exact exists_congr fun b => by simp [mul_comm]
  let s : (A ⧸ p) →ₗ[A] A ⧸ T := Submodule.liftQ p (T.mkQ ∘ₗ LinearMap.lsmul A A g) fun a ha => by
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    show g * a ∈ Ideal.span {t}
    rw [hq, mul_comm p q]
    exact Ideal.mul_mem_mul hgq ha
  let := Ideal.Quotient.field p
  have hg : Ideal.Quotient.mk p g ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.1 hgp
  obtain ⟨g', hg'⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk p g)⁻¹
  let r : (A ⧸ T) →ₗ[A] A ⧸ p := Submodule.liftQ T (p.mkQ ∘ₗ LinearMap.lsmul A A g') fun a ha =>
    (Submodule.Quotient.mk_eq_zero _).2 (p.mul_mem_left g'
      ((Ideal.span_singleton_le_iff_mem (I := p)).2 ht ha))
  refine of_retract s r (fun x => ?_) hT
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  show Ideal.Quotient.mk p (g' * (g * x)) = Ideal.Quotient.mk p x
  rw [map_mul, map_mul, hg', inv_mul_cancel_left₀ hg]

end ExactAbove

namespace CrystalPoint

variable {k : Type u} [Field k] [CharZero k]

/-- The base change along a map of algebras is bounded where the coefficients are exact. -/
theorem homologyVanishes_baseChange_of_exactAbove {A : CommAlgCat.{u} k} (B : Type u) [CommRing B]
    [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (M : SemifreeModule (resolvedObj k A).1.obj) {m : ℤ}
    (h : ExactAbove (A := A) (reduced M).differential (reduced M).degree m B) {n : ℤ} (hn : m < n) :
    (M.baseChange (B := (resolvedObj k (CommAlgCat.of k B)).1.obj)
      (resolutionMap ((degreeZeroAlgebras k).map (CommAlgCat.ofHom
        (IsScalarTower.toAlgHom k A B)))).hom).toDGModule.HomologyVanishes n := by
  let f : A ⟶ CommAlgCat.of k B := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B)
  let φ := (resolutionMap ((degreeZeroAlgebras k).map f)).hom
  let ψ := (resolutionProj ((degreeZeroAlgebras k).obj A) ≫ (degreeZeroAlgebras k).map f).hom
  let χ := (resolutionProj ((degreeZeroAlgebras k).obj (CommAlgCat.of k B))).hom
  have hχ : φ ≫ χ = ψ :=
    congrArg InducedCategory.Hom.hom (resolutionMap_proj ((degreeZeroAlgebras k).map f))
  have hψ : (M.baseChange ψ).toDGModule.HomologyVanishes n :=
    (exactAbove_iff (L := M.baseChange ψ) (A := A) fun _ _ => rfl).1 h n hn
  obtain ⟨hlift, hker⟩ := DGModule.isAcyclicSurjection_toBaseChangeHom_of_kernel χ
    (CellExtension.Factorization.exists_proj_eq
      (fromGround ((degreeZeroAlgebras k).obj (CommAlgCat.of k B)))
      fun _ hm _ hb => eq_zero_of_mem_degreeZeroDeg hm.ne hb)
    (exists_primitive_reduction (CommAlgCat.of k B)) (M.baseChange φ)
  intro x hx
  obtain ⟨hxn, hdx⟩ := AddSubgroup.mem_inf.1 hx
  change (M.baseChange φ).toDGModule.d x = 0 at hdx
  let T : (M.baseChange φ).toDGModule.carrier →+ (M.baseChange ψ).toDGModule.carrier :=
    M.baseChangeMap φ ψ χ
  have hTd : ∀ y, T ((M.baseChange φ).toDGModule.d y) = (M.baseChange ψ).toDGModule.d (T y) :=
    fun y => M.baseChangeMap_d χ hχ y
  obtain ⟨v, hv, hdv⟩ := DGModule.mem_boundaries.1 (hψ (AddSubgroup.mem_inf.2
    ⟨M.baseChangeMap_mem χ hxn, by
      change (M.baseChange ψ).toDGModule.d (T x) = 0
      rw [← hTd, hdx, map_zero]⟩))
  obtain ⟨w, hw, hwv⟩ := hlift (n + 1) v hv
  have hdw : (M.baseChange φ).toDGModule.d w ∈ (M.baseChange φ).toDGModule.deg n := by
    simpa using (M.baseChange φ).toDGModule.d_mem hw
  obtain ⟨y, hy, -, hdy⟩ := hker n (x - (M.baseChange φ).toDGModule.d w)
    (by simpa using sub_mem (H := (M.baseChange φ).toDGModule.deg n) hxn hdw)
    (by
      show T (x - (M.baseChange φ).toDGModule.d w) = 0
      rw [map_sub, hTd, show T w = v from hwv, hdv, sub_self])
    (by rw [map_sub, hdx, (M.baseChange φ).toDGModule.d_d, sub_zero])
  refine DGModule.mem_boundaries.2 ⟨y + w, add_mem hy hw, ?_⟩
  rw [map_add, hdy, sub_add_cancel]

section Arrow

variable {X : ClassicalPrestack k} {F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}

/-- **Along an arrow to a field point from a Dedekind one where there is no homology in degrees at
least zero**, there is none in positive degrees, and none in degree zero if the arrow is
injective. -/
theorem homologyVanishes_of_dedekind_arrow [IsAlgClosed k] {z w : CrystalPoint X} (f : z ⟶ w)
    [IsDedekindDomain z.alg] [Algebra.FiniteType k z.alg] (hw : IsField w.alg)
    (h : ∀ a, ∀ n : ℤ, 0 ≤ n →
      ((valueTuple X.deRham F (dgPoint z)).obj a).toDGModule.HomologyVanishes n) {n : ℤ}
    (hn : 0 < n ∨ 0 ≤ n ∧ Function.Injective f.alg.hom) :
    ∀ a, ((valueTuple X.deRham F (dgPoint w)).obj a).toDGModule.HomologyVanishes n := by
  let _ : Field w.alg := hw.toField
  have hflat : ∀ {z₁ : CrystalPoint X} (g : z₁ ⟶ w), g.alg.hom.toRingHom.Flat →
      (∀ a, ((valueTuple X.deRham F (dgPoint z₁)).obj a).toDGModule.HomologyVanishes n) →
      ∀ a, ((valueTuple X.deRham F (dgPoint w)).obj a).toDGModule.HomologyVanishes n :=
    fun {z₁} g hg h₁ => by
      let e := (nerve.edgeMk g).map (toDgPoints X)
      exact homologyVanishes_of_flatEdge F e (R := resolvedObj k z₁.alg)
        (S := resolvedObj k w.alg)
        (φ := resolutionMap ((degreeZeroAlgebras k).map g.alg)) (isFlatMap_resolvedObj g.alg hg)
        (algebra_edgeMk g) h₁
  by_cases hinj : Function.Injective f.alg.hom
  · refine hflat f ?_ fun a => h a n (hn.elim le_of_lt And.left)
    let := f.alg.hom.toRingHom.toAlgebra
    have : FaithfulSMul z.alg w.alg := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
    exact (inferInstance : Module.Flat z.alg w.alg)
  have hn' : 0 < n := hn.elim id fun h' => absurd h'.2 hinj
  let p := RingHom.ker f.alg.hom.toRingHom
  have hp : p ≠ ⊥ := fun h0 => hinj ((RingHom.injective_iff_ker_eq_bot _).2 h0)
  have : p.IsPrime := RingHom.ker_isPrime _
  have hmax : p.IsMaximal := Ideal.IsPrime.isMaximal ‹_› hp
  let _ : Field (z.alg ⧸ p) := Ideal.Quotient.field p
  let π : z.alg ⟶ CommAlgCat.of k (z.alg ⧸ p) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k p)
  let j : CommAlgCat.of k (z.alg ⧸ p) ⟶ w.alg :=
    CommAlgCat.ofHom (Ideal.Quotient.liftₐ p f.alg.hom fun _ ha => ha)
  obtain ⟨χ, hχ, -⟩ := exists_factor (z.toPushforward π) f j
    (CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl))
  refine hflat χ ?_ ?_
  · rw [hχ]
    let := j.hom.toRingHom.toAlgebra
    exact (inferInstance : Module.Flat (z.alg ⧸ p) w.alg)
  obtain ⟨M, hM⟩ := exists_valueTuple_eq F (R := resolvedObj k z.alg)
    ((congrArg algebraVertex (algebraOf_dgPoint z).symm).trans (algebraVertex_algebraOf _)).symm
  have hA : ExactAbove (A := z.alg) (reduced M).differential (reduced M).degree (-1) z.alg := by
    refine exactAbove_of_baseChange z.alg M fun q hq => ?_
    have := homologyVanishes_baseChange_arrow (F := F) (𝟙 z) hM fun a => h a q (by omega)
    exact this
  have hB := ExactAbove.quotient_maximal (matrix_laws_reduced M).1 (matrix_laws_reduced M).2 hA hp
  let e := (nerve.edgeMk (z.toPushforward π)).map (toDgPoints X)
  intro a
  have := (forall_homologyVanishes_valueTuple_iff F _ (algebra_edgeMk (z.toPushforward π))
    (e.src_eq.symm ▸ hM) n).2
    (homologyVanishes_baseChange_of_exactAbove (z.alg ⧸ p) M hB (by omega))
  revert a
  rwa [show (dgPoints X.deRham : SSet.{u + 1}).δ 0 e.edge = dgPoint (z.pushforward π) from
    e.tgt_eq] at this

end Arrow

section Curve

variable {X : Over (Spec (CommRingCat.of k))}

/-- **A point with field algebra comes from a smooth chart.** -/
theorem exists_chart_arrow [Smooth X.hom] (w : CrystalPoint (schemePrestack X))
    (hw : IsField w.alg) :
    ∃ c : ReductionPoint X, Algebra.Smooth k c.1.obj ∧ IsOpenImmersion c.2.left ∧
      Nonempty ((ofReductionPoint X).obj c ⟶ w) := by
  obtain ⟨L, ⟨P, q⟩, hp⟩ := w
  change P = _ at hp
  subst hp
  let _ : Field L := hw.toField
  let S := (Scheme.schemePoints (CommRingCat.of k)).obj X
  let x := S.map ((resolvedReductionIso k).hom.app L) q
  have hπ : Function.Bijective (Ideal.Quotient.mkₐ k (nilradical L)) :=
    ⟨(RingHom.injective_iff_ker_eq_bot (Ideal.Quotient.mk (nilradical L))).2
      (Ideal.mk_ker.trans (nilradical_eq_zero L)), Ideal.Quotient.mk_surjective⟩
  let e := (AlgEquiv.ofBijective _ hπ).symm
  have : IsField (L ⧸ nilradical L) := e.toMulEquiv.isField hw
  let _ : Field (L ⧸ nilradical L) := this.toField
  let η : PrimeSpectrum (L ⧸ nilradical L) := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨c, hs, hc, hmem⟩ := exists_smooth_chart (x.left η)
  refine ⟨c, hs, hc, ?_⟩
  have hrange : Set.range x.left ⊆ Set.range c.2.left := by
    rintro _ ⟨y, rfl⟩
    rw [show y = η from Subsingleton.elim (α := PrimeSpectrum (L ⧸ nilradical L)) _ _]
    exact hmem
  obtain ⟨h, hh, -⟩ := Scheme.existsUnique_algSpec_lift c.2 x hrange
  let l : c.1.obj →ₐ[k] L :=
    e.toAlgHom.comp (h.hom.comp (Ideal.Quotient.mkₐ k (nilradical c.1.obj)))
  have hl : (CommAlgCat.nilradicalReduction k).map (CommAlgCat.ofHom l) = h := by
    ext a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact (AlgEquiv.ofBijective _ hπ).apply_symm_apply (h.hom (Ideal.Quotient.mk _ a))
  have key : ∀ (A : CommAlgCat.{u} k) (g : A ⟶ L)
      (b : S.obj ((CommAlgCat.nilradicalReduction k).obj A)),
      S.map ((resolvedReduction k).map g) (S.map ((resolvedReductionIso k).inv.app A) b) =
        S.map ((resolvedReductionIso k).inv.app L)
          (S.map ((CommAlgCat.nilradicalReduction k).map g) b) := fun A g b => by
    rw [← Functor.map_comp_apply, ← (resolvedReductionIso k).inv.naturality,
      Functor.map_comp_apply]
  have hq : S.map ((resolvedReductionIso k).inv.app L) x = q := by
    rw [← Functor.map_comp_apply, Iso.hom_inv_id_app, Functor.map_id_apply]
  refine ⟨⟨CommAlgCat.ofHom l, CategoryOfElements.homMk _ _
    ((resolvedReduction k).map (CommAlgCat.ofHom l)) ?_, ?_⟩⟩
  · exact (key c.1.obj (CommAlgCat.ofHom l) c.2).trans
      ((congrArg (S.map ((resolvedReductionIso k).inv.app L))
        ((congrArg (fun m => S.map m c.2) hl).trans hh)).trans hq)
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom] [QuasiCompact X.hom]
  [IsIntegral X.left] {F : (Prestack.QCoh (schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌}
  (hF : ∀ c : ReductionPoint X, Algebra.Smooth k c.1.obj → IsOpenImmersion c.2.left →
    ∀ a, ∀ n : ℤ, 0 ≤ n → ((valueTuple (schemePrestack X).deRham F
      (dgPoint ((ofReductionPoint X).obj c))).obj a).toDGModule.HomologyVanishes n)
  (w : CrystalPoint (schemePrestack X)) (hw : IsField w.alg)

include hw in
/-- The algebra of a chart under a field point is a Dedekind domain. -/
theorem isDedekindDomain_of_chart_arrow {c : ReductionPoint X} (hs : Algebra.Smooth k c.1.obj)
    (ho : IsOpenImmersion c.2.left) (f : c.1.obj ⟶ w.alg) : IsDedekindDomain c.1.obj := by
  have := hw.nontrivial
  have hnt : Nontrivial c.1.obj := f.hom.toRingHom.domain_nontrivial
  have hred : IsReduced c.1.obj := Algebra.Smooth.isReduced_of_field k
  let e : (c.1.obj ⧸ nilradical c.1.obj) ≃+* c.1.obj :=
    (Ideal.quotEquivOfEq (nilradical_eq_zero c.1.obj)).trans (RingEquiv.quotientBot _)
  have : Nontrivial (c.1.obj ⧸ nilradical c.1.obj) := e.toEquiv.nontrivial
  have hne : Nonempty (Spec (CommRingCat.of (c.1.obj ⧸ nilradical c.1.obj))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (c.1.obj ⧸ nilradical c.1.obj)))
  let j : Spec (CommRingCat.of (c.1.obj ⧸ nilradical c.1.obj)) ⟶ X.left := c.2.left
  have : IsOpenImmersion j := ho
  have := isDedekindDomain_of_chart j
  have : IsDomain c.1.obj := e.symm.toMulEquiv.isDomain _
  have : IsDedekindRing c.1.obj :=
    { isNoetherianRing_of_ringEquiv _ e, Ring.DimensionLEOne.of_ringEquiv e.symm,
      IsIntegrallyClosed.of_equiv e with }
  exact {}

include hF hw in
/-- **A crystal strictly coconnective at the charts of a curve has no homology in positive degrees
at field points.** -/
theorem homologyVanishes_of_coconnective_charts {n : ℤ} (hn : 0 < n) :
    ∀ a, ((valueTuple (schemePrestack X).deRham F (dgPoint w)).obj
      a).toDGModule.HomologyVanishes n := by
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  obtain ⟨c, hs, ho, ⟨f⟩⟩ := exists_chart_arrow w hw
  have : IsDedekindDomain ((ofReductionPoint X).obj c).alg :=
    isDedekindDomain_of_chart_arrow w hw hs ho f.alg
  have : Algebra.FiniteType k ((ofReductionPoint X).obj c).alg := c.1.property
  exact homologyVanishes_of_dedekind_arrow f hw (hF c hs ho) (.inl hn)

include hF hw in
/-- **It has none in degrees at least zero at field points that are not constant.** -/
theorem homologyVanishes_of_coconnective_charts_of_not_constant
    (hgen : ∀ x : ((Scheme.schemePoints (CommRingCat.of k)).obj X).obj (CommAlgCat.of k k),
      w.pt.2 ≠ ((Scheme.schemePoints (CommRingCat.of k)).obj X).map
        (CommAlgCat.ofHom (Algebra.ofId k w.pt.1)) x) {n : ℤ} (hn : 0 ≤ n) :
    ∀ a, ((valueTuple (schemePrestack X).deRham F (dgPoint w)).obj
      a).toDGModule.HomologyVanishes n := by
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  obtain ⟨L, ⟨P, q⟩, hp'⟩ := w
  change P = _ at hp'
  subst hp'
  obtain ⟨c, hs, ho, ⟨f⟩⟩ := exists_chart_arrow _ hw
  have : IsDedekindDomain ((ofReductionPoint X).obj c).alg :=
    isDedekindDomain_of_chart_arrow _ hw hs ho f.alg
  have : Algebra.FiniteType k ((ofReductionPoint X).obj c).alg := c.1.property
  refine homologyVanishes_of_dedekind_arrow f hw (hF c hs ho) (.inr ⟨hn, ?_⟩)
  by_contra hinj
  let _ : Field L := hw.toField
  let p := RingHom.ker f.alg.hom.toRingHom
  have hp : p.IsMaximal := Ideal.IsPrime.isMaximal (RingHom.ker_isPrime _)
    fun h0 => hinj ((RingHom.injective_iff_ker_eq_bot _).2 h0)
  obtain ⟨s, hs'⟩ := exists_algHom_ker_eq (k := k) p
  have hfs : f.alg = CommAlgCat.ofHom s ≫ CommAlgCat.ofHom (Algebra.ofId k L) :=
    CommAlgCat.hom_ext (AlgHom.ext fun t => sub_eq_zero.1 (by
      have ht : t - algebraMap k _ (s t) ∈ p := hs' ▸ RingHom.mem_ker.2 (by simp)
      simpa using (RingHom.mem_ker (f := f.alg.hom.toRingHom)).1 ht))
  let S := (Scheme.schemePoints (CommRingCat.of k)).obj X
  let ρ : CommAlgCat.of k k ≅ (resolvedReduction k).obj (CommAlgCat.of k k) :=
    (CommAlgCat.isoMk (((Ideal.quotientEquivAlgOfEq k (nilradical_eq_zero k)).trans
      (AlgEquiv.quotientBot k k)).symm) :
        _ ≅ (CommAlgCat.nilradicalReduction k).obj (CommAlgCat.of k k)) ≪≫
      ((resolvedReductionIso k).app (CommAlgCat.of k k)).symm
  refine hgen (S.map ((resolvedReduction k).map (CommAlgCat.ofHom s) ≫ ρ.inv)
    ((ofReductionPoint X).obj c).pt.2) ?_
  refine f.pt.2.symm.trans ((congrArg (fun m => S.map m _) ?_).trans
    (Functor.map_comp_apply S _ _ _))
  refine (f.p_pt.trans ((Category.id_comp _).trans (Category.comp_id _))).trans ?_
  rw [hfs, Functor.map_comp]
  refine (congrArg (_ ≫ ·) ((cancel_epi ρ.hom).1 ?_)).trans (Category.assoc _ _ _).symm
  exact CommAlgCat.hom_ext (Subsingleton.elim _ _)

end Curve

end CrystalPoint

end LanglandsTheory

end
