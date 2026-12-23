import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamEquivalence
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints
import Canon.Lemmas.LanglandsStatement.SquareRootGerbe.Trivial
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCharts

/-!
# Roots of a trivialisation as frames of the gerbe of square roots

Let `e` be a trivialisation of a line on a prestack in groupoids.  The vectors of the roots that
square to its unit section form a bundle over the points of the gerbe of square roots that have
one, a torsor under the elements that square to one.  Every point of the gerbe has one étale
locally, and the bundle is equivalent to the prestack.

## Main definitions and results

* `LanglandsSpectral.trivialisingRoots`, `LanglandsSpectral.rootBundle`, with
  `LanglandsSpectral.rootToGerbe` and `LanglandsSpectral.rootSection`.
* `LanglandsSpectral.isEquivalence_inducedFunctor_rootSection`: the bundle is the prestack.
* `LanglandsSpectral.rootsEquiv`, `LanglandsSpectral.rootPairs`: the torsor.
* `LanglandsSpectral.exists_smooth_reach_hasTrivialisingRoot`: roots exist étale locally.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct DerivedGeometry DerivedGeometry.ClassicalPrestack
  LanglandsStatement

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}
  (e : StackLine.Iso (StackLine.trivial X) L)

/-- The unit sections of a trivialisation are preserved by the comparison maps. -/
theorem map_trivialisingVector {a b : X.obj} (φ : a ⟶ b) :
    L.map φ (trivialisingVector e a) = trivialisingVector e b :=
  (e.naturality φ (1 : X.p.obj a)).symm.trans
    (congrArg (trivialisationAt e b) (map_one (X.p.map φ).hom))

/-- The vectors of the root at a point of the gerbe that square to the trivialisation. -/
abbrev TrivialisingRoot (P : SquareRootPoint L) : Type u :=
  {v : P.root // P.square v v = trivialisingVector e P.point}

/-- These vectors, transported along the morphisms of the gerbe. -/
def trivialisingRoots : (squareRootGerbe L).obj ⥤ Type u where
  obj P := TrivialisingRoot e P
  map {_ Q} m := TypeCat.ofHom fun v => (⟨m.root v.1, by
    rw [← m.map_square, v.2, map_trivialisingVector]⟩ : TrivialisingRoot e Q)
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The points of the gerbe with such a vector. -/
def hasTrivialisingRoot : ObjectProperty (squareRootGerbe L).obj :=
  fun P => Nonempty (TrivialisingRoot e P)

/-- Morphisms of the gerbe carry such vectors along. -/
theorem hasTrivialisingRoot_of_hom {P Q : (squareRootGerbe L).obj} (m : P ⟶ Q) :
    hasTrivialisingRoot e P → hasTrivialisingRoot e Q :=
  fun ⟨v⟩ => ⟨(trivialisingRoots e).map m v⟩

/-- The sub-prestack of the gerbe on these points. -/
abbrev rootedGerbe : ClassicalPrestack k :=
  restrictPoints (squareRootGerbe L) (hasTrivialisingRoot e) (hasTrivialisingRoot_of_hom e)

/-- The points of the gerbe with such a vector chosen. -/
abbrev rootBundle : ClassicalPrestack k :=
  elementsPrestack (rootedGerbe e) ((hasTrivialisingRoot e).ι ⋙ trivialisingRoots e)

/-- Forgetting the vector. -/
abbrev rootProj : (rootBundle e).toBasedCategory ⥤ᵇ (rootedGerbe e).toBasedCategory :=
  elementsProj (rootedGerbe e) ((hasTrivialisingRoot e).ι ⋙ trivialisingRoots e)

/-- Forgetting the vector, into the gerbe. -/
abbrev rootToGerbe : (rootBundle e).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory :=
  (rootProj e).comp (restrictPointsι _ _ (hasTrivialisingRoot_of_hom e))

/-- One, as a vector of the trivial root. -/
def oneRoot (a : X.obj) : TrivialisingRoot e ((sqrtSection e).obj a) :=
  ⟨(1 : X.p.obj a), congrArg (trivialisationAt e a) (mul_one (1 : X.p.obj a))⟩

/-- The trivial roots with their unit vectors. -/
def rootSection : X.toBasedCategory ⥤ᵇ (rootBundle e).toBasedCategory where
  toFunctor :=
    { obj a := ⟨⟨(sqrtSection e).obj a, ⟨oneRoot e a⟩⟩, oneRoot e a⟩
      map {_ _} φ := CategoryOfElements.homMk _ _
        ((hasTrivialisingRoot e).homMk ((sqrtSection e).map φ))
        (Subtype.ext (map_one (X.p.map φ).hom))
      map_id a := CategoryOfElements.ext _ _ _
        ((hasTrivialisingRoot e).hom_ext ((sqrtSection e).map_id a))
      map_comp φ ψ := CategoryOfElements.ext _ _ _
        ((hasTrivialisingRoot e).hom_ext ((sqrtSection e).map_comp φ ψ)) }
  w := (sqrtSection e).w

/-- Forgotten into the gerbe, they are the section of the trivialisation. -/
theorem rootSection_comp_rootToGerbe :
    (rootSection e).comp (rootToGerbe e) = sqrtSection e :=
  rfl

/-- Such a vector generates the root. -/
theorem exists_smul_eq_of_trivialisingRoot {P : SquareRootPoint L} (v : TrivialisingRoot e P)
    (x : P.root) : ∃ r : X.p.obj P.point, r • v.1 = x := by
  obtain ⟨f, -, hf⟩ := exists_hom_sqrtSection e P v.1 v.2
  refine Submodule.mem_span_singleton.1 ?_
  have h : x ∈ Submodule.span (X.p.obj P.point) (Set.range f.root) :=
    f.span_range_root ▸ Submodule.mem_top
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨r, rfl⟩
  rw [SetLike.mem_coe, hf r]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- Morphisms of the gerbe out of a point with such a vector are determined by it. -/
theorem hom_ext_of_trivialisingRoot {P Q : SquareRootPoint L} (v : TrivialisingRoot e P)
    {f g : P ⟶ Q} (hp : f.point = g.point) (hv : f.root v.1 = g.root v.1) : f = g := by
  refine SquareRootPoint.Hom.ext hp (AddMonoidHom.ext fun x => ?_)
  obtain ⟨r, rfl⟩ := exists_smul_eq_of_trivialisingRoot e v x
  rw [f.root_smul, g.root_smul, hp, hv]

/-- Over one algebra the prestack is the bundle of roots of the trivialisation. -/
theorem isEquivalence_inducedFunctor_rootSection (R : CommAlgCat.{u} k) :
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (rootSection e) R)).IsEquivalence where
  faithful := ⟨fun {a b} f g h => Functor.Fiber.hom_ext
    (congrArg (fun t => t.1.1.hom.point) h)⟩
  full := ⟨fun {a b} m => by
    let n : a.1 ⟶ b.1 := m.1.1.hom.point
    have hn : (rootSection e).map n = m.1 := by
      refine CategoryOfElements.ext _ _ _ ((hasTrivialisingRoot e).hom_ext
        (hom_ext_of_trivialisingRoot e (oneRoot e a.1) rfl ?_))
      exact (map_one (X.p.map n).hom).trans (congrArg Subtype.val m.1.2).symm
    have : X.p.IsHomLift (𝟙 R) n := by
      rw [← (rootSection e).isHomLift_iff, hn]
      exact m.2
    exact ⟨⟨n, this⟩, Functor.Fiber.hom_ext hn⟩⟩
  essSurj := ⟨fun ⟨⟨⟨P, hP⟩, v⟩, hR⟩ => by
    obtain ⟨f, hf, hf'⟩ := exists_hom_sqrtSection e P v.1 v.2
    let a : X.p.Fiber R := ⟨P.point, hR⟩
    let χ : (rootSection e).obj P.point ⟶ (⟨⟨P, hP⟩, v⟩ : (rootBundle e).obj) :=
      CategoryOfElements.homMk _ _ ((hasTrivialisingRoot e).homMk f)
        (Subtype.ext ((hf' (1 : X.p.obj P.point)).trans (one_smul _ _)))
    have hχ : (rootBundle e).p.map χ = 𝟙 _ := by
      change X.p.map f.point = _
      rw [hf]
      exact X.p.map_id _
    have : (rootBundle e).p.IsHomLift (𝟙 R) χ :=
      IsHomLift.of_fac' _ _ _ hR hR (hχ.trans
        (by subst hR; exact ((Category.id_comp _).trans (Category.id_comp _)).symm))
    have hiso : IsIso χ := by
      have := (rootBundle e).isStronglyCocartesian χ
      have : IsIso ((rootBundle e).p.map χ) := by
        rw [hχ]
        exact IsIso.id _
      exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (rootBundle e).p
        ((rootBundle e).p.map χ) χ
    let m : (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (rootSection e) R)).obj a ⟶
        (⟨⟨⟨P, hP⟩, v⟩, hR⟩ : (rootBundle e).p.Fiber R) := ⟨χ, this⟩
    have : IsIso m := by
      let χ' := @asIso _ _ _ _ χ hiso
      have h₁ : (rootBundle e).p.IsHomLift (𝟙 R) χ'.hom := this
      exact ⟨⟨χ'.inv, IsHomLift.lift_id_inv (rootBundle e).p R χ'⟩,
        Functor.Fiber.hom_ext χ'.hom_inv_id, Functor.Fiber.hom_ext χ'.inv_hom_id⟩
    exact ⟨a, ⟨asIso m⟩⟩⟩

variable (k) in
/-- The elements of an algebra that square to one. -/
def unitRoots : CommAlgCat.{u} k ⥤ Type u where
  obj S := {r : S // r * r = 1}
  map {_ T} f := TypeCat.ofHom fun r => (⟨f.hom r.1, by
    rw [← map_mul, r.2, map_one]⟩ : {r : T // r * r = 1})
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Scaling a root of the trivialisation by an element that squares to one gives one. -/
theorem square_smul_trivialisingRoot {P : SquareRootPoint L} (v : TrivialisingRoot e P)
    (r : X.p.obj P.point) :
    P.square (r • v.1) (r • v.1) = (r * r) • trivialisingVector e P.point := by
  simp [v.2, smul_smul]

/-- Two elements with the same multiple of the unit section are equal. -/
theorem smul_trivialisingVector_injective {a : X.obj} :
    Function.Injective fun r : X.p.obj a => r • trivialisingVector e a := fun r s h =>
  (trivialisationAt e a).injective
    ((app_eq_smul_trivialisingVector e a r).trans
      (h.trans (app_eq_smul_trivialisingVector e a s).symm))

/-- The roots of the trivialisation at a point with one chosen are the elements squaring to
one. -/
def rootsEquiv (x : (rootBundle e).obj) :
    (unitRoots k).obj ((rootBundle e).p.obj x) ≃ TrivialisingRoot e x.1.obj :=
  let v : TrivialisingRoot e x.1.obj := x.2
  Equiv.ofBijective
    (fun r : {r : X.p.obj x.1.obj.point // r * r = 1} => (⟨r.1 • v.1, by
      rw [square_smul_trivialisingRoot e v, r.2, one_smul]⟩ : TrivialisingRoot e x.1.obj))
    ⟨fun r s h => Subtype.ext (smul_trivialisingVector_injective e (by
        have h' := congrArg (fun z => SquareRootPoint.square x.1.obj z v.1) (congrArg Subtype.val h)
        simp [v.2] at h'
        exact h')),
      fun w => by
        obtain ⟨r, hr⟩ := exists_smul_eq_of_trivialisingRoot e v w.1
        refine ⟨⟨r, smul_trivialisingVector_injective e ?_⟩, Subtype.ext hr⟩
        change (r * r) • trivialisingVector e x.1.obj.point =
          (1 : X.p.obj x.1.obj.point) • trivialisingVector e x.1.obj.point
        rw [← square_smul_trivialisingRoot e v, hr, w.2, one_smul]⟩

/-- The roots of the trivialisation are a torsor, naturally in the point. -/
def rootsIso : (rootBundle e).p ⋙ unitRoots k ≅
    (rootProj e).toFunctor ⋙ (hasTrivialisingRoot e).ι ⋙ trivialisingRoots e :=
  NatIso.ofComponents (fun x => Equiv.toIso (rootsEquiv e x)) fun {x y} m =>
    ConcreteCategory.hom_ext _ _ fun r => Subtype.ext <| by
      let g := m.1.hom
      let v : TrivialisingRoot e x.1.obj := x.2
      let w : TrivialisingRoot e y.1.obj := y.2
      let r' : X.p.obj x.1.obj.point := r.1
      change (X.p.map g.point).hom r' • w.1 = g.root (r' • v.1)
      rw [g.root_smul]
      exact congrArg (_ • ·) (congrArg Subtype.val m.2).symm

/-- The pairs of roots of the trivialisation at a point, as a root and an element squaring to
one. -/
abbrev rootPairs : ClassicalPrestack k :=
  elementsPrestack (rootBundle e) ((rootBundle e).p ⋙ unitRoots k)

/-- The first root. -/
abbrev rootPairsFst : (rootPairs e).toBasedCategory ⥤ᵇ (rootBundle e).toBasedCategory :=
  elementsProj _ _

/-- The second root: the first scaled by the element. -/
def rootPairsSnd : (rootPairs e).toBasedCategory ⥤ᵇ (rootBundle e).toBasedCategory where
  toFunctor := CategoryOfElements.map (rootsIso e).hom ⋙ InfinityCat.elementsBaseMap _ _
  w := rfl

/-- The pairs with second root a given sign times the first. -/
def signSection (σ : ℤˣ) : (rootBundle e).toBasedCategory ⥤ᵇ (rootPairs e).toBasedCategory where
  toFunctor :=
    { obj x := ⟨x, ⟨((σ : ℤ) : (rootBundle e).p.obj x), by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]⟩⟩
      map {x y} m := CategoryOfElements.homMk _ _ m (Subtype.ext (map_intCast _ _))
      map_id _ := rfl
      map_comp _ _ := rfl }
  w := rfl

/-- Followed by the first root it is the identity. -/
theorem signSection_comp_fst (σ : ℤˣ) :
    (signSection e σ).comp (rootPairsFst e) = BasedFunctor.id _ :=
  rfl

/-- The second root of the pair with sign one is the first. -/
theorem signSection_one_comp_snd :
    ((signSection e 1).comp (rootPairsSnd e)).toFunctor = 𝟭 (rootBundle e).obj := by
  have hobj : ∀ x, ((signSection e 1).comp (rootPairsSnd e)).obj x = x := fun x =>
    Sigma.ext rfl (heq_of_eq (Subtype.ext (by
      change ((1 : ℤ) : X.p.obj x.1.obj.point) • (Subtype.val (x.2 : TrivialisingRoot e x.1.obj)) =
        _
      rw [Int.cast_one, one_smul])))
  refine CategoryTheory.Functor.ext hobj fun x y m =>
    (CategoryOfElements.π ((hasTrivialisingRoot e).ι ⋙ trivialisingRoots e)).map_injective ?_
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The automorphisms `-1` of the roots, from each root to its negative. -/
def negTransformation : 𝟭 (rootBundle e).obj ⟶
    ((signSection e (-1)).comp (rootPairsSnd e)).toFunctor where
  app x := CategoryOfElements.homMk _ _
    ((hasTrivialisingRoot e).homMk ((gerbeNeg L).hom.app x.1.obj)) (Subtype.ext (by
      change -(Subtype.val (x.2 : TrivialisingRoot e x.1.obj)) =
        (((-1 : ℤˣ) : ℤ) : X.p.obj x.1.obj.point) • _
      rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      exact (neg_one_smul _ _).symm))
  naturality {x y} m := CategoryOfElements.ext _ _ _ ((hasTrivialisingRoot e).hom_ext
    ((gerbeNeg L).hom.naturality m.1.hom))

/-- They are constant on algebras. -/
def negRootTransformation :
    BasedFunctor.id (rootBundle e).toBasedCategory ⟶
      (signSection e (-1)).comp (rootPairsSnd e) where
  toNatTrans := negTransformation e
  isHomLift' x := by
    refine IsHomLift.of_fac' _ _ _ rfl rfl ?_
    change X.p.map (𝟙 x.1.obj.point) = _
    rw [X.p.map_id]
    simp
    rfl

/-- **Roots of the trivialisation exist étale locally.** -/
theorem exists_smooth_reach_hasTrivialisingRoot (h2 : IsUnit (2 : k)) (Q : SquareRootPoint L)
    (q : PrimeSpectrum (X.p.obj Q.point)) :
    ∃ (a : X.obj) (b : (squareRootGerbe L).obj) (m : Q ⟶ b),
      Nonempty ((sqrtSection e).obj a ⟶ b) ∧
      ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
      q ∈ Set.range (PrimeSpectrum.comap ((squareRootGerbe L).p.map m).hom.toRingHom) := by
  obtain ⟨y, ψ, hψ⟩ := exists_dual_apply_notMem (M := Q.root) q
  obtain ⟨Q₁, μ₁, e₁, hμ₁⟩ := Q.exists_lift_iso (CommAlgCat.ofHom (IsScalarTower.toAlgHom k
    (X.p.obj Q.point) (Localization.Away (ψ y))))
  have hh : IsUnit ((X.p.map μ₁.point).hom (ψ y)) := by
    rw [hμ₁]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (ψ y)) (ψ y)).map
      e₁.hom.hom.toRingHom
  obtain ⟨q₁', hq₁'⟩ : q ∈ Set.range
      (PrimeSpectrum.comap (algebraMap (X.p.obj Q.point) (Localization.Away (ψ y)))) := by
    rw [PrimeSpectrum.localization_away_comap_range _ (ψ y)]
    exact hψ
  let δ : Q₁.root := μ₁.root y
  have hδ : Submodule.span (X.p.obj Q₁.point) {δ} = ⊤ :=
    span_singleton_eq_top (σ := (X.p.map μ₁.point).hom.toRingHom) _ μ₁.root_smul
      μ₁.span_range_root y ψ hh
  let v : X.p.obj Q₁.point := (trivialisationAt e Q₁.point).symm (Q₁.square δ δ)
  have hv : Q₁.square δ δ = v • trivialisingVector e Q₁.point :=
    ((trivialisationAt e Q₁.point).apply_symm_apply _).symm.trans
      (app_eq_smul_trivialisingVector e _ _)
  have hvu : IsUnit v := by
    obtain ⟨t, ht⟩ := Q₁.square_surjective (trivialisingVector e Q₁.point)
    obtain ⟨r, hr⟩ : ∃ r : X.p.obj Q₁.point,
        r • Q₁.square δ δ = TensorProduct.lift Q₁.square t := by
      refine TensorProduct.induction_on t ⟨0, by simp⟩ (fun z w => ?_) fun z w hz hw => ?_
      · obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.1 (hδ ▸ Submodule.mem_top (x := z))
        obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 (hδ ▸ Submodule.mem_top (x := w))
        exact ⟨c₁ * c₂, by simp [smul_smul, mul_comm]⟩
      · obtain ⟨c₁, hc₁⟩ := hz
        obtain ⟨c₂, hc₂⟩ := hw
        exact ⟨c₁ + c₂, by rw [map_add, add_smul, hc₁, hc₂]⟩
    refine IsUnit.of_mul_eq_one_right r (smul_trivialisingVector_injective e ?_)
    change (r * v) • trivialisingVector e Q₁.point = (1 : X.p.obj Q₁.point) • _
    rw [mul_smul, ← hv, hr, ht, one_smul]
  obtain ⟨T, f, hf, hfs, t, ht⟩ := exists_etale_sqrt h2 (X.p.obj Q₁.point) hvu
  obtain ⟨Q₂, μ₂, e₂, hμ₂⟩ := Q₁.exists_lift_iso f
  have hiso : ∀ {R S : CommAlgCat.{u} k} (i : R ≅ S), i.hom.hom.toRingHom.Etale ∧
      Function.Surjective (PrimeSpectrum.comap i.hom.hom.toRingHom) := fun i =>
    let r := (CommAlgCat.algEquivOfIso i).toRingEquiv
    ⟨RingHom.Etale.respectsIso.1 _ r (RingHom.etale_algebraMap.2 inferInstance),
      fun p => ⟨PrimeSpectrum.comap r.symm.toRingHom p, by
        rw [← PrimeSpectrum.comap_comp_apply]
        exact congrFun (congrArg PrimeSpectrum.comap (RingHom.ext (g := RingHom.id _) fun x =>
          r.symm_apply_apply x)) p⟩⟩
  obtain ⟨q₁, hq₁⟩ := (hiso e₁).2 q₁'
  obtain ⟨q₂', hq₂'⟩ := hfs q₁
  obtain ⟨q₂, hq₂⟩ := (hiso e₂).2 q₂'
  let T' := X.p.obj Q₂.point
  let t' : T' := e₂.hom.hom t
  have htt : t' * t' = (X.p.map μ₂.point).hom v := by
    rw [hμ₂]
    exact (map_mul _ _ _).symm.trans (congrArg e₂.hom.hom ht)
  obtain ⟨s, hs⟩ : ∃ s : T', s * t' = 1 :=
    (isUnit_of_mul_isUnit_left (htt ▸ hvu.map (X.p.map μ₂.point).hom.toRingHom)).exists_left_inv
  have hu : Q₂.square (s • μ₂.root δ) (s • μ₂.root δ) = trivialisingVector e Q₂.point := by
    rw [LinearMap.map_smul₂, map_smul, smul_smul, ← μ₂.map_square, hv, L.map_smul,
      map_trivialisingVector, ← htt, smul_smul,
      show s * s * (t' * t') = s * t' * (s * t') by ring, hs, one_mul, one_smul]
  obtain ⟨g, -, -⟩ := exists_hom_sqrtSection e Q₂ _ hu
  refine ⟨Q₂.point, Q₂, μ₁ ≫ μ₂, ⟨g⟩, ?_, q₂, ?_⟩
  · change (X.p.map (μ₁.point ≫ μ₂.point)).hom.toRingHom.Smooth
    rw [X.p.map_comp]
    refine ((RingHom.etale_iff_formallyUnramified_and_smooth _).1
      (RingHom.Etale.stableUnderComposition _ _ ?_ ?_)).2
    · rw [hμ₁]
      exact RingHom.Etale.stableUnderComposition _ _
        (RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (ψ y))) (hiso e₁).1
    · rw [hμ₂]
      exact RingHom.Etale.stableUnderComposition _ _ hf (hiso e₂).1
  · change PrimeSpectrum.comap (X.p.map (μ₁.point ≫ μ₂.point)).hom.toRingHom q₂ = q
    rw [X.p.map_comp, hμ₁, hμ₂, ← hq₁', ← hq₁, ← hq₂', ← hq₂]
    rfl

end LanglandsSpectral

end
