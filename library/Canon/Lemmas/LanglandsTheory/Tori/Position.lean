import Canon.Lemmas.LanglandsTheory.Tori.OnePointDisc
import Canon.Lemmas.LanglandsTheory.Tori.PositionFrames
import Canon.Lemmas.LanglandsTheory.Tori.TorusValue
import Canon.Lemmas.LanglandsTheory.Tori.UnitOrder
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Positions are locally constant for a torus

Over a reduced algebra and near each of its primes a unit on the disc without its point is a unit
on the disc times one power of a coordinate.  For a torus the move of a section of the second
bundle of a point of the Grassmannian is given by units, one for each character, so near the prime
it is of the shape of one position, and so it is after every change of algebras there: the rational
points there have that position.

## Main results

* `LanglandsTheory.exists_local_factorisation`: homomorphisms into the units off the point.
* `LanglandsTheory.exists_positionShape_of_isMove`: points with a section of the second bundle.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  ClassicalLanglands InfinityCat LanglandsStatement LanglandsSpectral
open scoped MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- The map on units of the functions of a map of discs. -/
abbrev unitsMap {D D' : PuncturedDiscData X} (f : D ⟶ D') :
    (PuncturedDiscData.functionsFunctor.obj D : Type u)ˣ →*
      (PuncturedDiscData.functionsFunctor.obj D' : Type u)ˣ :=
  Units.map (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom.toMonoidHom

omit [IsAlgClosed k] in
theorem unitsMap_comp {D D' D'' : PuncturedDiscData X} {f : D ⟶ D'} {g : D' ⟶ D''} {h : D ⟶ D''}
    (e : f.map ≫ g.map = h.map) (u) : unitsMap g (unitsMap f u) = unitsMap h u := by
  obtain rfl : f ≫ g = h := PuncturedDiscData.Hom.ext e
  refine Units.ext ?_
  simp [unitsMap, Functor.map_comp]

/-- Where a coordinate is given, a homomorphism into the units off the point is, on an open and
closed part around a prime, one into the units on the disc times powers of the coordinate. -/
theorem exists_factorisation_of_span {D : PuncturedDiscData X} (hD : D.punctured = ∅)
    (hone : D.points.card = 1) [_root_.IsReduced D.algebra]
    {ϖ : (PuncturedDiscData.functionsFunctor.obj D : Type u)}
    (hϖ : graphsFunctionsIdeal D = Ideal.span {ϖ})
    (χ : Multiplicative Λ →*
      (PuncturedDiscData.functionsFunctor.obj (punctureAll D) : Type u)ˣ)
    (p : Ideal D.algebra) [p.IsPrime] :
    ∃ e : D.algebra, IsIdempotentElem e ∧ e ∉ p ∧ ∃ l : Λ →+ ℤ,
      ∀ (D' : PuncturedDiscData X) (f : D ⟶ D'), D'.punctured = ∅ → D'.points.card = 1 →
      f.map.hom e = 1 →
      ∀ (f' : punctureAll D ⟶ punctureAll D') (i' : D' ⟶ punctureAll D'), f'.map = f.map →
        i'.map = 𝟙 D'.algebra →
        ∃ (ϖ' : (PuncturedDiscData.functionsFunctor.obj D' : Type u))
          (v : (PuncturedDiscData.functionsFunctor.obj (punctureAll D') : Type u)ˣ)
          (W : Multiplicative Λ →* (PuncturedDiscData.functionsFunctor.obj D' : Type u)ˣ),
          graphsFunctionsIdeal D' = Ideal.span {ϖ'} ∧
            v.val = (PuncturedDiscData.functionsFunctor.map i').hom ϖ' ∧
            (unitsMap f').comp χ =
              (unitsMap i').comp W * (zpowersHom _ v).comp l.toMultiplicative := by
  let i : D ⟶ punctureAll D :=
    ⟨𝟙 _, fun q hq => ⟨q, hq, by simp [testHom]⟩, fun q hq => by rw [hD] at hq; cases hq⟩
  obtain ⟨π, hπ, hunit⟩ := exists_retraction_disc (D := D) hD hone
  let := (PuncturedDiscData.functionsFunctor.map i).hom.toRingHom.toAlgebra
  obtain ⟨hreg, hinj, hvu, hden⟩ := coordinate_properties (f := i) hD rfl hϖ
  obtain ⟨e, he, hep, l, W, hW⟩ := exists_idempotent_hom_eq π (ϖ := ϖ)
    (fun s hs => Ideal.mem_span_singleton.1 (hϖ ▸ (hπ s).1 hs))
    ((hπ _).2 (hϖ ▸ Ideal.mem_span_singleton_self _)) hreg hunit hinj (v := hvu.unit) hvu.unit_spec
    hden (MonoidHom.toAdditiveRight χ) p
  refine ⟨e, he, hep, l, fun D' f hD' hone' hfe f' i' hf' hi' => ?_⟩
  refine ⟨(PuncturedDiscData.functionsFunctor.map f).hom ϖ, unitsMap f' hvu.unit,
    (unitsMap f).comp (AddMonoidHom.toMultiplicativeLeft W), ?_, ?_,
      MonoidHom.ext fun m => Units.ext ?_⟩
  · rw [← map_graphsFunctionsIdeal f hone hone', hϖ, Ideal.map_span, Set.image_singleton]
    rfl
  · change (PuncturedDiscData.functionsFunctor.map f').hom
      ((PuncturedDiscData.functionsFunctor.map i).hom ϖ) =
      (PuncturedDiscData.functionsFunctor.map i').hom
        ((PuncturedDiscData.functionsFunctor.map f).hom ϖ)
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← CommAlgCat.hom_comp, ← CommAlgCat.hom_comp,
      ← Functor.map_comp, ← Functor.map_comp,
      show i ≫ f' = f ≫ i' from PuncturedDiscData.Hom.ext
        (((Category.id_comp _).trans hf').trans
          ((congrArg (f.map ≫ ·) hi').trans (Category.comp_id _)).symm)]
  · have h := congrArg (PuncturedDiscData.functionsFunctor.map f').hom (hW m.toAdd)
    have hbase : (PuncturedDiscData.functionsFunctor.map f').hom
        ((PuncturedDiscData.functionsFunctor.map i).hom (D.baseHom e)) = 1 := by
      rw [PuncturedDiscData.functionsFunctor_baseHom, PuncturedDiscData.functionsFunctor_baseHom]
      change (punctureAll D').baseHom (f'.map.hom e) = 1
      rw [hf', hfe, map_one]
    rw [map_mul, map_mul] at h
    replace h := (congrArg (· * _) hbase.symm).trans (h.trans (congrArg (· * _) hbase))
    simp only [one_mul, map_mul] at h
    have hc : i.map ≫ f'.map = f.map ≫ i'.map :=
      ((Category.id_comp _).trans hf').trans
        ((congrArg (f.map ≫ ·) hi').trans (Category.comp_id _)).symm
    have c : ∀ w, unitsMap f' (unitsMap i w) = unitsMap i' (unitsMap f w) := fun w =>
      (unitsMap_comp (f := i) (g := f') (h := f ≫ i') hc w).trans
        (unitsMap_comp (f := f) (g := i') (h := f ≫ i') rfl w).symm
    refine h.trans ?_
    simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, Units.val_mul, zpowersHom_apply]
    rw [← c, ← map_zpow]
    rfl

/-- **Near a prime of reduced parameters a homomorphism into the units off the point is one into
the units on the disc times powers of a coordinate**, after every change of parameters there. -/
theorem exists_local_factorisation {D : PuncturedDiscData X} (hD : D.punctured = ∅)
    (hone : D.points.card = 1) [_root_.IsReduced D.algebra]
    (χ : Multiplicative Λ →*
      (PuncturedDiscData.functionsFunctor.obj (punctureAll D) : Type u)ˣ)
    (p : Ideal D.algebra) [p.IsPrime] :
    ∃ g ∉ p, ∃ l : Λ →+ ℤ, ∀ (D' : PuncturedDiscData X) (f : D ⟶ D'), D'.punctured = ∅ →
      D'.points.card = 1 → IsUnit (f.map.hom g) →
      ∀ (f' : punctureAll D ⟶ punctureAll D') (i' : D' ⟶ punctureAll D'), f'.map = f.map →
        i'.map = 𝟙 D'.algebra →
        ∃ (ϖ : (PuncturedDiscData.functionsFunctor.obj D' : Type u))
          (v : (PuncturedDiscData.functionsFunctor.obj (punctureAll D') : Type u)ˣ)
          (W : Multiplicative Λ →* (PuncturedDiscData.functionsFunctor.obj D' : Type u)ˣ),
          graphsFunctionsIdeal D' = Ideal.span {ϖ} ∧
            v.val = (PuncturedDiscData.functionsFunctor.map i').hom ϖ ∧
            (unitsMap f').comp χ =
              (unitsMap i').comp W * (zpowersHom _ v).comp l.toMultiplicative := by
  obtain ⟨g₁, hg₁, a, ha⟩ := exists_coordinate hD hone p
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hone
  let R₁ : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away g₁)
  let φ : D.algebra ⟶ R₁ :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k D.algebra (Localization.Away g₁))
  let D₁ : PuncturedDiscData X := ⟨R₁, {testHom φ ≫ x}, ∅, Finset.empty_subset _⟩
  have hone₁ : D₁.points.card = 1 := Finset.card_singleton _
  let f₁ : D ⟶ D₁ := ⟨φ, fun q hq => ⟨x, by rw [hx]; exact Finset.mem_singleton_self _,
    (Finset.mem_singleton.1 hq).symm⟩, fun q hq => by rw [hD] at hq; cases hq⟩
  let f₁' : punctureAll D ⟶ punctureAll D₁ := ⟨φ, f₁.exists_eq, fun q hq => Or.inl (by
    have hq' : q ∈ D.points := hq
    rw [hx, Finset.mem_singleton] at hq'
    rw [hq']
    exact Finset.mem_singleton_self _)⟩
  have hu₁ : IsUnit (φ.hom g₁) := IsLocalization.Away.algebraMap_isUnit g₁
  have hϖ₁ := ha D₁ f₁ rfl hone₁ hu₁
  have hdis : Disjoint (Submonoid.powers g₁ : Set D.algebra) p :=
    (Ideal.disjoint_powers_iff_notMem g₁ (Ideal.IsPrime.isRadical ‹_›)).2 hg₁
  let p₁ : Ideal D₁.algebra := p.map (algebraMap D.algebra (Localization.Away g₁))
  have : p₁.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ p ‹_› hdis
  have hp₁ : ∀ r, φ.hom r ∈ p₁ ↔ r ∈ p := fun r =>
    SetLike.ext_iff.1
      (IsLocalization.under_map_of_isPrime_disjoint _ (Localization.Away g₁) ‹_› hdis) r
  have : _root_.IsReduced D₁.algebra :=
    inferInstanceAs (_root_.IsReduced (Localization.Away g₁))
  obtain ⟨e, he, hep, l, hl⟩ :=
    exists_factorisation_of_span (D := D₁) rfl hone₁ hϖ₁ ((unitsMap f₁').comp χ) p₁
  obtain ⟨⟨e₀, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers g₁) (S := Localization.Away g₁) e
  have he₀ : e₀ ∉ p := fun h => hep
    ((Ideal.mul_unit_mem_iff_mem p₁ (IsLocalization.map_units (Localization.Away g₁) s)).1
      (hs ▸ (hp₁ e₀).2 h))
  refine ⟨g₁ * e₀, fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hg₁ he₀, l,
    fun D' f hD' hone' hu f' i' hf' hi' => ?_⟩
  rw [map_mul, IsUnit.mul_iff] at hu
  let ψ : R₁ ⟶ D'.algebra := CommAlgCat.ofHom (IsLocalization.liftAlgHom
    (M := Submonoid.powers g₁) (f := f.map.hom) fun y => by
      obtain ⟨n, hn⟩ := y.2
      rw [← hn, map_pow]
      exact hu.1.pow n)
  have hψ : φ ≫ ψ = f.map := CommAlgCat.hom_ext (AlgHom.ext fun r =>
    IsLocalization.lift_eq (M := Submonoid.powers g₁) (S := Localization.Away g₁) _ r)
  have hψx : ∀ q ∈ D'.points, testHom ψ ≫ testHom φ ≫ x = q := fun q hq => by
    obtain ⟨y, hy, hyq⟩ := f.exists_eq q hq
    rw [hx, Finset.mem_singleton] at hy
    rw [← hyq, hy, ← hψ, PuncturedDiscData.testHom_comp, Category.assoc]
  let g₂ : D₁ ⟶ D' := ⟨ψ, fun q hq => ⟨_, Finset.mem_singleton_self _, hψx q hq⟩,
    fun q hq => by cases hq⟩
  let g₂' : punctureAll D₁ ⟶ punctureAll D' := ⟨ψ, g₂.exists_eq, fun q hq => Or.inl (by
    obtain ⟨q', hq'⟩ := Finset.card_pos.1 (hone'.symm ▸ Nat.one_pos : 0 < D'.points.card)
    rw [Finset.mem_singleton.1 hq, hψx q' hq']
    exact hq')⟩
  have hψe : ψ.hom e = 1 := by
    have hid : IsIdempotentElem (ψ.hom e) := he.map ψ.hom
    refine (IsUnit.mul_eq_left ?_).1 hid.eq
    have h := congrArg ψ.hom hs
    rw [map_mul] at h
    have h' : ψ.hom (φ.hom e₀) = f.map.hom e₀ := by rw [← hψ]; rfl
    exact (IsUnit.mul_iff.1 (h.trans h' ▸ hu.2)).1
  obtain ⟨ϖ, v, W, hI, hv, hW⟩ := hl D' g₂ hD' hone' hψe g₂' i' rfl hi'
  refine ⟨ϖ, v, W, hI, hv, Eq.trans ?_ hW⟩
  exact MonoidHom.ext fun m => (unitsMap_comp (f := f₁') (g := g₂') (h := f')
    (hψ.trans hf'.symm) _).symm

section Point

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {P : HopfAlgebra.BorelTorus k H Λ} {A : RootedGrassmannianPoint k H X 0}

/-- **Near a prime of a reduced algebra a point of the Grassmannian of a torus with a section of
its second bundle has the shape of one position**, and so has every point under it there. -/
theorem exists_positionShape_of_isMove (hT : Function.Injective P.torus)
    [_root_.IsReduced A.point.chain.algebra]
    {s : testScheme (PuncturedDiscData.functionsFunctor.obj (A.point.chain.discOn Set.univ)) ⟶
      (A.point.chain.torsor ((ChainPoint.endNode A.isHecke).around Set.univ)).tot}
    (hs : s ≫ (A.point.chain.torsor ((ChainPoint.endNode A.isHecke).around Set.univ)).proj = 𝟙 _)
    {b : testScheme (PuncturedDiscData.functionsFunctor.obj A.offDisc) ⟶ hopfGroup k H}
    (hb : ChainMoves.IsMove A.startNode_le_offNode
      ((ChainPoint.endNode A.isHecke).around_le_offPoints _) A.frame_proj hs b)
        (p : Ideal A.point.chain.algebra) [p.IsPrime] :
    ∃ g ∉ p, ∃ l : Λ →+ ℤ, ∀ (B : RootedGrassmannianPoint k H X 0) (f : A ⟶ B),
      IsUnit (f.hom.chain.map.hom g) → HasPositionShape B P l := by
  obtain ⟨χ, rfl⟩ := (torusValue_bijective P hT).2 b
  obtain ⟨g, hg, l, hl⟩ := exists_local_factorisation (punctured_discOn A) (card_points_eq_one A)
    χ p
  refine ⟨g, hg, l, fun B f hu => ?_⟩
  obtain ⟨s', hs', hb'⟩ := exists_isMove_push hb f
  obtain ⟨ϖ', v, W, hI, hv, hW⟩ := hl (B.point.chain.discOn Set.univ)
    (ChainPoint.pushDiscHom f.hom.chain (L := Set.univ) (L' := Set.univ) (Set.subset_univ _))
    (punctured_discOn B) (card_points_eq_one B) hu (offPush f) B.offHom (Category.id_comp _) rfl
  obtain ⟨ϖ, rfl⟩ := (bijective_toPuncturedAt (punctured_discOn B)).2 ϖ'
  refine ⟨s', hs', torusValue P _ W, ϖ, v, fun i => ?_, ?_, ?_⟩
  · rw [pointDiscIdeal_eq_discKer_of_card (D := B.offDisc) (card_points_eq_one B) i]
    have h := congrArg (Ideal.comap (toPuncturedAt (B.point.chain.discOn Set.univ).tuple
      (B.point.chain.discOn Set.univ).puncturedLabels).hom)
      (hI.trans ((Ideal.map_span _ {ϖ}).trans (congrArg Ideal.span Set.image_singleton)).symm)
    rw [Ideal.comap_map_of_bijective _ (bijective_toPuncturedAt (punctured_discOn B)),
      Ideal.comap_map_of_bijective _ (bijective_toPuncturedAt (punctured_discOn B))] at h
    exact h
  · rw [hv, functionsMap_toPuncturedAt, (PuncturedDiscData.isSubtuple B.offHom).discMap_id
      (PuncturedDiscData.testHom_id _)]
    rfl
  · refine Eq.subst (motive := fun b => ChainMoves.IsMove B.startNode_le_offNode
      ((ChainPoint.endNode B.isHecke).around_le_offPoints _) B.frame_proj hs' b) ?_ hb'
    refine (testHom_torusValue P _ χ).trans
      ((congrArg (torusValue P _) hW).trans ((map_mul (torusValue P _) _ _).trans ?_))
    rw [cocharacterPoint_eq_torusValue]
    exact congrArg (· * _) (testHom_torusValue P _ W).symm

end Point

end LanglandsTheory

end
