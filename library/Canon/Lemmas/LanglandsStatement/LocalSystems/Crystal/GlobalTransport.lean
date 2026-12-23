import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.Charts

/-!
# First order data on a smooth curve are transports along all close points

In characteristic zero, first order data on an affine morphism to a smooth curve, such as a
connection on a torsor, extend to exactly one transport along nilpotently close points, and maps
that commute with two transports to first order commute with them.

## Main results

* `DeRhamCrystal.Transport.map_comp_of_firstOrder_curve`: rigidity.
* `DeRhamCrystal.FirstTransport.existsUnique_transport`: existence and uniqueness.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)

namespace DeRhamCrystal

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X Z Z' : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] {π : Z ⟶ X} {π' : Z' ⟶ X}

omit [Algebra ℚ k] [IsSeparated X.hom] in
/-- Every point of the values has a localisation on which a point lies in a coordinate chart. -/
theorem exists_away_coordinateChart {T : Type u} [CommRing T] [Algebra k T]
    (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X) (x : PrimeSpectrum T) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S)
      (j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X) (_ : IsCoordinateChart j) (r : T),
      r ∉ x.asIdeal ∧ ∃ f : S →ₐ[k] Localization.Away r, algHomEquivSpec f ≫ j =
        algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away r)) ≫ a := by
  obtain ⟨S, _, _, j, hj, hx⟩ := exists_coordinateChart (X := X) (a.left x)
  have := hj.1
  exact ⟨S, inferInstance, inferInstance, j, hj, exists_away j a x hx⟩

omit [Algebra ℚ k] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- Restriction of closeness to a localisation landing in a chart. -/
theorem isCloseIn_away {S : Type u} [CommRing S] [Algebra k S]
    {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X} {T T' : Type u} [CommRing T] [Algebra k T]
    [CommRing T'] [Algebra k T'] {p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z}
    {b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X} (h : IsClose (p ≫ π) b) {φ : T →ₐ[k] T'}
    (hf : ∃ f : S →ₐ[k] T', algHomEquivSpec f ≫ j = algHomEquivSpec φ ≫ p ≫ π) :
    IsCloseIn j T' ((algHomEquivSpec φ ≫ p) ≫ π) (algHomEquivSpec φ ≫ b) := by
  refine ⟨by rw [Category.assoc]; exact h.comp φ, ?_⟩
  rwa [Category.assoc]

/-- **A map commuting with two transports to first order commutes with them.** -/
theorem Transport.map_comp_of_firstOrder_curve [IsAffineHom π.left] [IsAffineHom π'.left]
    (τ : Transport π fun _ _ _ a b => IsClose a b) (τ' : Transport π' fun _ _ _ a b => IsClose a b)
    (f : Z ⟶ Z') (hf : f ≫ π' = π)
    (h₁ : ∀ {T : Type u} [CommRing T] [Algebra k T]
      (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ firstOver X) (p),
      p ≫ π = c ≫ firstSnd X → ∀ h h', τ'.map (p ≫ f) (c ≫ firstFst X) h' =
        τ.map p (c ≫ firstFst X) h ≫ f)
    {T : Type u} [CommRing T] [Algebra k T] (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z) (b)
    (h : IsClose (p ≫ π) b) (h') :
    τ'.map (p ≫ f) b h' = τ.map p b h ≫ f := by
  refine hom_ext_away fun x => ?_
  obtain ⟨S, _, _, j, hj, r, hr, hg⟩ := exists_away_coordinateChart (p ≫ π) x
  have := hj.1
  refine ⟨r, hr, ?_⟩
  have hin := isCloseIn_away (φ := IsScalarTower.toAlgHom k T (Localization.Away r)) h hg
  refine (τ'.comp_map _ _ _ _ (by rw [Category.assoc]; exact h'.comp _)).trans (Eq.trans ?_
    ((congrArg (· ≫ f) (τ.comp_map _ _ _ _ hin.1)).symm.trans (Category.assoc _ _ _)))
  refine (τ'.map_congr (Category.assoc _ _ _).symm rfl
    (h' := by rw [Category.assoc _ f, hf]; exact hin.1)).trans ?_
  exact (τ.restrict fun _ _ _ _ _ h => h.1).map_comp_of_firstOrder_chart hj
    (τ'.restrict fun _ _ _ _ _ h => h.1) f hf (fun c q hq k₁ k₂ => h₁ c q hq _ _) _ _ hin
    (by rwa [Category.assoc _ f, hf])

/-- **First order data on a smooth curve extend to exactly one transport along close points.** -/
theorem FirstTransport.existsUnique_transport [IsAffineHom π.left] (τ₁ : FirstTransport π) :
    ∃! τ : Transport π (fun _ _ _ a b => IsClose a b), τ.Extends τ₁ := by
  let IsValue {T : Type u} [CommRing T] [Algebra k T]
      (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z)
      (b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X)
      (q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z) : Prop :=
    ∀ (S : Type u) (_ : CommRing S) (_ : Algebra k S)
      (j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X) (_ : IsCoordinateChart j)
      (σ : Transport π (IsCloseIn j)), σ.Extends τ₁ →
      ∀ (T' : Type u) (_ : CommRing T') (_ : Algebra k T') (φ : T →ₐ[k] T')
        (h : IsCloseIn j T' ((algHomEquivSpec φ ≫ p) ≫ π) (algHomEquivSpec φ ≫ b)),
        σ.map (algHomEquivSpec φ ≫ p) (algHomEquivSpec φ ≫ b) h = algHomEquivSpec φ ≫ q
  have existence : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z) b, IsClose (p ≫ π) b →
        ∃ q, IsValue p b q := fun T _ _ p b h => by
    choose S _ _ j hj r hr hg using exists_away_coordinateChart (X := X) (p ≫ π)
    have hopen := fun x => (hj x).1
    have hσ := fun x => τ₁.exists_transport_chart (hj x)
    choose σ hσ using hσ
    let ι x := IsScalarTower.toAlgHom k T (Localization.Away (r x))
    have hin := fun x => isCloseIn_away (φ := ι x) h (hg x)
    have hcomp : ∀ x {T' : Type u} [CommRing T'] [Algebra k T']
        (φ : Localization.Away (r x) →ₐ[k] T'),
        IsCloseIn (j x) T' ((algHomEquivSpec (φ.comp (ι x)) ≫ p) ≫ π)
          (algHomEquivSpec (φ.comp (ι x)) ≫ b) := fun x {T'} _ _ φ => by
      obtain ⟨f, hf⟩ := hg x
      exact isCloseIn_away h ⟨φ.comp f, by
        rw [algHomEquivSpec_comp_assoc, hf, algHomEquivSpec_comp_assoc]⟩
    have hcompat : ∀ x y {T' : Type u} [CommRing T'] [Algebra k T']
        (φ : Localization.Away (r x) →ₐ[k] T') (φ' : Localization.Away (r y) →ₐ[k] T'),
        φ.comp (ι x) = φ'.comp (ι y) →
          algHomEquivSpec φ ≫ (σ x).map _ _ (hin x) =
            algHomEquivSpec φ' ≫ (σ y).map _ _ (hin y) := fun x y {T'} _ _ φ φ' heq => by
      have hx := hcomp x φ
      have hy := hcomp y φ'
      rw [← heq] at hy
      rw [(σ x).comp_map φ _ _ _ (by simpa [algHomEquivSpec_comp] using hx),
        (σ y).comp_map φ' _ _ _ (by rw [heq] at hy; simpa [algHomEquivSpec_comp] using hy)]
      refine ((σ x).map_congr (algHomEquivSpec_comp_assoc _ _ _).symm
        (algHomEquivSpec_comp_assoc _ _ _).symm (h' := hx)).trans ?_
      refine (Transport.map_eq_of_extends (hj x) (hj y) _ (hσ x) _ (hσ y) _ _ hx hy).trans ?_
      exact (σ y).map_congr (by rw [heq, algHomEquivSpec_comp_assoc])
        (by rw [heq, algHomEquivSpec_comp_assoc])
    obtain ⟨q, hq, -⟩ := existsUnique_glue_away r (by
      rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top, PrimeSpectrum.zeroLocus_span,
        Set.eq_empty_iff_forall_notMem]
      exact fun x hx => hr x (hx ⟨x, rfl⟩)) _ hcompat
    refine ⟨q, fun S' _ _ j' hj' σ' hσ' T' _ _ φ hφ => hom_ext_away fun y => ?_⟩
    let x : PrimeSpectrum T := (algHomEquivSpec φ).left y
    refine ⟨φ (r x), hr x, ?_⟩
    let ι' := IsScalarTower.toAlgHom k T' (Localization.Away (φ (r x)))
    let φr : Localization.Away (r x) →ₐ[k] Localization.Away (φ (r x)) :=
      IsLocalization.liftAlgHom (M := Submonoid.powers (r x)) (f := ι'.comp φ) (by
        rintro ⟨_, n, rfl⟩
        rw [map_pow]
        exact (IsLocalization.Away.algebraMap_isUnit (φ (r x))).pow n)
    have hφr : φr.comp (ι x) = ι'.comp φ := AlgHom.ext fun z => IsLocalization.lift_eq _ z
    have hx := hcomp x φr
    have hin' : IsCloseIn j' _ ((algHomEquivSpec ι' ≫ algHomEquivSpec φ ≫ p) ≫ π)
        (algHomEquivSpec ι' ≫ algHomEquivSpec φ ≫ b) := by
      obtain ⟨hc, f, hf⟩ := hφ
      exact isCloseIn_away hc ⟨ι'.comp f, by rw [algHomEquivSpec_comp_assoc, hf]⟩
    rw [hφr, algHomEquivSpec_comp_assoc, algHomEquivSpec_comp_assoc] at hx
    refine (σ'.comp_map ι' _ _ hφ hin').trans ?_
    refine Eq.trans ?_ (show algHomEquivSpec φr ≫ (σ x).map _ _ (hin x) = _ by
      rw [← algHomEquivSpec_comp_assoc, ← hφr, algHomEquivSpec_comp_assoc, hq x])
    refine Eq.trans ?_ ((σ x).comp_map φr _ _ _ (by
      simpa only [← algHomEquivSpec_comp_assoc, hφr] using hx)).symm
    refine (Transport.map_eq_of_extends hj' (hj x) _ hσ' _ (hσ x) _ _ hin' hx).trans ?_
    exact (σ x).map_congr (by rw [← algHomEquivSpec_comp_assoc, ← hφr, algHomEquivSpec_comp_assoc])
      (by rw [← algHomEquivSpec_comp_assoc, ← hφr, algHomEquivSpec_comp_assoc])
  choose val hval using existence
  -- two values agree
  have ext_value : ∀ {T : Type u} [CommRing T] [Algebra k T]
      {p q q' : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z} {b}, IsClose (p ≫ π) b →
      IsValue p b q → IsValue p b q' → q = q' := fun {T} _ _ p q q' b h hq hq' => by
    refine hom_ext_away fun x => ?_
    obtain ⟨S, _, _, j, hj, r, hr, hg⟩ := exists_away_coordinateChart (p ≫ π) x
    obtain ⟨σ, hσ⟩ := τ₁.exists_transport_chart hj
    have hin := isCloseIn_away (φ := IsScalarTower.toAlgHom k T (Localization.Away r)) h hg
    exact ⟨r, hr, (hq S _ _ j hj σ hσ _ _ _ _ hin).symm.trans (hq' S _ _ j hj σ hσ _ _ _ _ hin)⟩
  let τ : Transport π (fun _ _ _ a b => IsClose a b) :=
  { map := fun {T} _ _ p b h => val T p b h
    map_proj := fun {T} _ _ p b h => hom_ext_away fun x => by
      obtain ⟨S, _, _, j, hj, r, hr, hg⟩ := exists_away_coordinateChart (p ≫ π) x
      obtain ⟨σ, hσ⟩ := τ₁.exists_transport_chart hj
      have hin := isCloseIn_away (φ := IsScalarTower.toAlgHom k T (Localization.Away r)) h hg
      refine ⟨r, hr, ?_⟩
      rw [← Category.assoc, ← hval T p b h S _ _ j hj σ hσ _ _ _ _ hin, σ.map_proj]
    comp_map := fun {T T'} _ _ _ _ φ p b h h' => ext_value h'
      (fun S _ _ j hj σ hσ T'' _ _ ψ hψ => by
        have hψ' : IsCloseIn j T'' ((algHomEquivSpec (ψ.comp φ) ≫ p) ≫ π)
            (algHomEquivSpec (ψ.comp φ) ≫ b) := by
          simpa [algHomEquivSpec_comp] using hψ
        refine Eq.trans ?_ ((hval T p b h S _ _ j hj σ hσ _ _ _ _ hψ').trans
          (algHomEquivSpec_comp_assoc _ _ _))
        exact σ.map_congr (algHomEquivSpec_comp_assoc _ _ _).symm
          (algHomEquivSpec_comp_assoc _ _ _).symm)
      (hval T' _ _ h')
    map_self := fun {T} _ _ p h => ext_value h (hval T p _ h)
      fun S _ _ j hj σ hσ T' _ _ φ hφ => by
        refine (σ.map_congr rfl (Category.assoc _ _ _).symm (h' := ?_)).trans (σ.map_self _ _)
        exact ⟨.refl _, hφ.2⟩
    map_map := fun {T} _ _ p b b' h h' h'' => hom_ext_away fun x => by
      obtain ⟨S, _, _, j, hj, r, hr, hg⟩ := exists_away_coordinateChart (p ≫ π) x
      have := hj.1
      obtain ⟨σ, hσ⟩ := τ₁.exists_transport_chart hj
      let ι := IsScalarTower.toAlgHom k T (Localization.Away r)
      have hin := isCloseIn_away (φ := ι) h hg
      have hin'' := isCloseIn_away (φ := ι) h'' hg
      have h₁ := hval T p b h S _ _ j hj σ hσ _ _ _ ι hin
      have hin' : IsCloseIn j _ ((algHomEquivSpec ι ≫ val T p b h) ≫ π)
          (algHomEquivSpec ι ≫ b') :=
        isCloseIn_away h' (by
          rw [← Category.assoc, ← h₁, σ.map_proj]
          exact hin.1.exists_comp_eq j hin.2)
      refine ⟨r, hr, ?_⟩
      rw [← hval T _ b' h' S _ _ j hj σ hσ _ _ _ ι hin',
        ← hval T p b' h'' S _ _ j hj σ hσ _ _ _ ι hin'']
      exact (σ.map_congr h₁.symm rfl).trans (σ.map_map _ _ _ hin (h₁ ▸ hin') hin'') }
  refine ⟨τ, fun {T} _ _ c p hp h => ext_value h (hval T p _ h) ?_, fun τ' hτ' => ?_⟩
  · intro S _ _ j hj σ hσ T' _ _ φ hφ
    have hp' : (algHomEquivSpec φ ≫ p) ≫ π = (algHomEquivSpec φ ≫ c) ≫ firstSnd X := by
      rw [Category.assoc, hp, Category.assoc]
    refine (σ.map_congr rfl (Category.assoc _ _ _).symm (h' := ?_)).trans
      ((hσ _ _ hp' ?_).trans (τ₁.comp_map φ c p hp hp').symm)
    all_goals simpa using hφ
  · have key := fun {T : Type u} [CommRing T] [Algebra k T]
        (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z) b (h : IsClose (p ≫ π) b) =>
      τ.map_comp_of_firstOrder_curve τ' (𝟙 Z) (Category.id_comp π) (fun c q hq k₁ k₂ => by
        refine Eq.trans ?_ (Category.comp_id _).symm
        refine (τ'.map_congr (Category.comp_id q) rfl (h' := by simpa using k₂)).trans ?_
        rw [hτ' c q hq _]
        exact (ext_value k₁ (hval _ q _ k₁) (fun S _ _ j hj σ hσ T' _ _ φ hφ => by
          have hq' : (algHomEquivSpec φ ≫ q) ≫ π = (algHomEquivSpec φ ≫ c) ≫ firstSnd X := by
            rw [Category.assoc, hq, Category.assoc]
          refine (σ.map_congr rfl (Category.assoc _ _ _).symm (h' := ?_)).trans
            ((hσ _ _ hq' ?_).trans (τ₁.comp_map φ c q hq hq').symm)
          all_goals simpa using hφ)).symm) p b h (by rwa [Category.comp_id])
    refine Transport.ext ?_
    funext T _ _ p b h
    exact (τ'.map_congr (Category.comp_id p).symm rfl).trans
      ((key p b h).trans (Category.comp_id _))

end DeRhamCrystal
