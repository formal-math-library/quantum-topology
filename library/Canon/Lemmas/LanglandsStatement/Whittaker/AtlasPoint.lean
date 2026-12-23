import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartDegree
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.CurveTwoCharts
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.FixedTorusGeometry
import Canon.Lemmas.ClassicalLanglands.CurveBridge.CanonicalDuality
import Canon.Lemmas.LanglandsStatement.Whittaker.AffinePoints

/-!
# The atlas of bundles with fixed torus bundle

When the torus bundle has sections on two charts and the cospan of the radical has an atlas
`𝔸^r`, there is a point of `Bun_{N,F}` over the polynomial algebra in `r` variables which has a
coproduct with every point `a`, over a free extension of the algebra of `a`.

## Main results

* `LanglandsStatement.BunUnipotentPoint.exists_hom_of_bundleMap`: morphisms of points from
  morphisms over affine schemes;
* `LanglandsStatement.BunUnipotentPoint.exists_atlas`: the atlas and its pairs;
* `LanglandsStatement.BunUnipotentPoint.exists_atlasPoint_curve`: the atlas on a smooth projective
  curve.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open BeilinsonDrinfeldGrassmannian ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus
open BunUnipotent BunUnipotent.Cospan PositiveGradedBialgebra
open scoped MonObj

namespace LanglandsStatement.BunUnipotentPoint

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} [CharZero k]
  [Algebra.FiniteType k H] [DecidableEq X] {deg : X →+ ℤ}
  (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
  {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel} (hinj : Function.Injective P.productHom)
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}
  {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R}
  (c : TwoCharts X C F R₀ R₁ R a₀ a₁)

/-- The bundle with fixed torus bundle of a point. -/
abbrev fixedBundle (A : BunUnipotentPoint P C F) : BunFixedTorus P C F :=
  ⟨⟨affineBase A.borel.algebra, A.borel.torsor⟩, A.toFixed, A.fixed⟩

include hA hinj hr c in
/-- A morphism of bundles with fixed torus bundle over the map of spectra of a map of algebras
gives a morphism of points over that map. -/
theorem exists_hom_of_bundleMap {A A' : BunUnipotentPoint P C F}
    (f : A.borel.algebra ⟶ A'.borel.algebra) (φ : fixedBundle A' ⟶ fixedBundle A)
    (hφ : φ.bundle.base = affineMap f) : ∃ m : A ⟶ A', m.borel.map = f := by
  obtain ⟨⟨base, mo⟩, h⟩ := φ
  change base = affineMap f at hφ
  subst hφ
  obtain ⟨m, hm, -⟩ := existsUnique_hom hA hinj hr c (A := A) (A' := A') ⟨f, mo⟩ h
  exact ⟨m, by rw [hm]⟩

/-- The map of bundles of a morphism of points. -/
abbrev bundleMap {A A' : BunUnipotentPoint P C F} (m : A ⟶ A') :
    fixedBundle A' ⟶ fixedBundle A :=
  ⟨⟨affineMap m.borel.map, m.borel.torsor⟩, m.hom_toFixed⟩

omit [CharZero k] [Algebra.FiniteType k H] [DecidableEq X] in
/-- The map of bundles of a composite. -/
theorem bundleMap_comp {A A' A'' : BunUnipotentPoint P C F} (m : A ⟶ A') (n : A' ⟶ A'') :
    bundleMap (m ≫ n) = bundleMap n ≫ bundleMap m := by
  refine BunFixedTorus.Hom.ext (Bun.Hom.ext' ?_ ?_)
  · exact Cospan.affineMap_comp m.borel.map n.borel.map
  · change (m.borel ≫ n.borel).torsor.hom = n.borel.torsor.hom ≫ m.borel.torsor.hom
    rfl

include hA hinj hr c in
/-- A morphism of points is determined by its map of bundles. -/
theorem bundleMap_injective {A A' : BunUnipotentPoint P C F} {m n : A ⟶ A'}
    (h : bundleMap m = bundleMap n) : m = n := by
  have hb : m.borel = n.borel := BunPoint.Hom.ext
    (affineMap_injective (congrArg (fun φ : fixedBundle A' ⟶ fixedBundle A => φ.bundle.base) h))
    (congrArg (fun φ : fixedBundle A' ⟶ fixedBundle A => φ.bundle.map.hom) h)
  obtain ⟨_, -, huniq⟩ := existsUnique_hom hA hinj hr c m.borel m.hom_toFixed
  exact (huniq m rfl).trans (huniq n hb.symm).symm

variable {d : Cospan k} (π : Presentation (BunFixedTorus.toBase (P := P) (C := C) (F := F)) d)

include hA hinj hr c in
/-- A point of a presentation is the bundle of a point of the stack. -/
theorem exists_presented (A : CommAlgCat.{u} k) (g : d.M.obj A) :
    ∃ (T : SchemeTorsor P.borelGroup (C ⊗ affineBase A)) (v : T.tot ⟶ F.tot)
      (hv : InducesTorusTorsor (fst C _) T F v)
      (E : SchemeTorsor P.ambientGroup (C ⊗ affineBase A)) (w : T.tot ⟶ E.tot)
      (hw : InducesGroupTorsor (𝟙 _) T E w)
      (φ : π.obj A g ≅ fixedBundle ⟨⟨A, T⟩, v, hv, E, w, hw⟩),
      φ.hom.bundle.base = eqToHom (π.obj_base A g) := by
  obtain ⟨b, hb, hobj⟩ : ∃ b : BunFixedTorus P C F, BunFixedTorus.toBase.obj b = affineBase A ∧
      π.obj A g = b := ⟨_, π.obj_base A g, rfl⟩
  obtain ⟨⟨S, T⟩, v, hv⟩ := b
  change S = affineBase A at hb
  subst hb
  obtain ⟨E, w, hw⟩ := exists_inducedGroupTorsor hA hinj hr c ⟨A, T⟩ hv
  exact ⟨T, v, hv, E, w, hw, eqToIso hobj, by
    change BunFixedTorus.toBase.map (eqToHom hobj) = _
    rw [eqToHom_map]
    rfl⟩

variable {y y' : BunUnipotentPoint P C F} {g : d.M.obj y.borel.algebra}
  {g' : d.M.obj y'.borel.algebra} (φ : π.obj y.borel.algebra g ≅ fixedBundle y)
  (φ' : π.obj y'.borel.algebra g' ≅ fixedBundle y')
  (hφ : φ.hom.bundle.base = eqToHom (π.obj_base y.borel.algebra g))
  (hφ' : φ'.hom.bundle.base = eqToHom (π.obj_base y'.borel.algebra g'))

include hφ in
omit [CharZero k] [Algebra.FiniteType k H] [DecidableEq X] in
/-- The inverse of a presentation lies over the inverse of its base. -/
theorem toBase_map_inv :
    BunFixedTorus.toBase.map φ.inv = eqToHom (π.obj_base y.borel.algebra g).symm := by
  have e : BunFixedTorus.toBase.map φ.hom = eqToHom (π.obj_base y.borel.algebra g) := hφ
  refine (cancel_epi (BunFixedTorus.toBase.map φ.hom)).1 ((Iso.map_hom_inv_id φ _).trans ?_)
  rw [e]
  exact (eqToHom_trans (π.obj_base _ _) (π.obj_base _ _).symm).symm

include hA hinj hr c hφ hφ' in
/-- An arrow of the presentation is a morphism of presented points. -/
theorem exists_hom_of_arrow (f : y.borel.algebra ⟶ y'.borel.algebra)
    (q : d.L.obj y'.borel.algebra × d.R.obj y'.borel.algebra)
    (hq : d.Carries g' (d.M.map f g) q) :
    ∃ m : y ⟶ y', m.borel.map = f ∧ bundleMap m = φ'.inv ≫ π.arrow f q hq ≫ φ.hom := by
  obtain ⟨⟨⟨base, mo⟩, hfix⟩, hψ⟩ : ∃ ψ, ψ = φ'.inv ≫ π.arrow f q hq ≫ φ.hom := ⟨_, rfl⟩
  have hbase : base = affineMap f := by
    have e := congrArg (fun z => BunFixedTorus.toBase.map z) hψ
    simp only [Functor.map_comp] at e
    rw [toBase_map_inv π φ' hφ', π.map_arrow,
      show BunFixedTorus.toBase.map φ.hom = φ.hom.bundle.base from rfl, hφ] at e
    refine e.trans ?_
    have key : ∀ {a a' b b' : Over (Spec (CommRingCat.of k))} (h₁ : a = a') (h₂ : a' = a)
        (x : a ⟶ b) (h₃ : b = b') (h₄ : b' = b),
        eqToHom h₁ ≫ (eqToHom h₂ ≫ x ≫ eqToHom h₃) ≫ eqToHom h₄ = x := by
      intros; subst_vars; simp
    exact key _ _ _ _ _
  subst hbase
  obtain ⟨m, hm, -⟩ := existsUnique_hom hA hinj hr c (A := y) (A' := y') ⟨f, mo⟩ hfix
  refine ⟨m, congrArg BunPoint.Hom.map hm, Eq.trans ?_ hψ⟩
  obtain ⟨mb, _, _, _, _⟩ := m
  subst hm
  rfl

include hφ hφ' in
omit [CharZero k] [Algebra.FiniteType k H] [DecidableEq X] in
/-- A morphism of presented points is an arrow of the presentation. -/
theorem exists_arrow_of_hom (m : y ⟶ y') :
    ∃ (q : d.L.obj y'.borel.algebra × d.R.obj y'.borel.algebra)
      (hq : d.Carries g' (d.M.map m.borel.map g) q),
      bundleMap m = φ'.inv ≫ π.arrow m.borel.map q hq ≫ φ.hom := by
  obtain ⟨q, hq, e⟩ := π.exists_arrow m.borel.map (g := g) (g' := g')
    (φ'.hom ≫ bundleMap m ≫ φ.inv) (by
      rw [Functor.map_comp, Functor.map_comp, toBase_map_inv π φ hφ,
        show BunFixedTorus.toBase.map φ'.hom = φ'.hom.bundle.base from rfl, hφ']
      rfl)
  exact ⟨q, hq, by rw [e]; simp⟩

include hA hinj hr c in
/-- Every point is isomorphic to a presented one. -/
theorem exists_iso_presented (y : BunUnipotentPoint P C F) :
    ∃ (y' : BunUnipotentPoint P C F) (g' : d.M.obj y'.borel.algebra)
      (φ : π.obj y'.borel.algebra g' ≅ fixedBundle y'),
      φ.hom.bundle.base = eqToHom (π.obj_base y'.borel.algebra g') ∧ Nonempty (y' ≅ y) := by
  obtain ⟨g, ψ, hψ⟩ := π.exists_obj y.borel.algebra (fixedBundle y) rfl
  obtain ⟨T, v, hv, E, w, hw, φ, hφ⟩ := exists_presented hA hinj hr c π y.borel.algebra g
  let y' : BunUnipotentPoint P C F := ⟨⟨y.borel.algebra, T⟩, v, hv, E, w, hw⟩
  obtain ⟨m, hm⟩ := exists_hom_of_bundleMap hA hinj hr c (A := y') (A' := y)
    (𝟙 y.borel.algebra) (ψ ≫ φ.hom) (by
      change BunFixedTorus.toBase.map (ψ ≫ φ.hom) = _
      rw [Functor.map_comp, hψ, show BunFixedTorus.toBase.map φ.hom = φ.hom.bundle.base from rfl,
        hφ]
      exact (eqToHom_trans (π.obj_base _ _).symm (π.obj_base _ _)).trans
        ((algSpec (CommRingCat.of k)).map_id _).symm)
  have : IsIso ((toAlgebra P C F).map m) := by
    change IsIso m.borel.map
    rw [hm]
    infer_instance
  have : IsIso m :=
    have := isStronglyCocartesian m
    Functor.IsStronglyCocartesian.isIso_of_base_isIso (toAlgebra P C F) ((toAlgebra P C F).map m) m
  exact ⟨y', g, φ, hφ, ⟨asIso m⟩⟩

include hA hinj hr c in
/-- **The pairs of an atlas.** When the value at the variables of a natural map `s : 𝔸^n → M`
presents a point over the polynomial algebra, and the pairs of a value of `s` and an arrow to an
object form an affine space of dimension `N`, every point has a coproduct with this one, over the
free extension by `N` variables. -/
theorem exists_coproduct {n N : ℕ} {s : ∀ A : CommAlgCat.{u} k, (Fin n → A) → d.M.obj A}
    (hs : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (v : Fin n → A),
      d.M.map f (s A v) = s B fun t => f (v t))
    (hfib : ∀ (A : CommAlgCat.{u} k) (g : d.M.obj A), ∃ (B : CommAlgCat.{u} k) (j : A ⟶ B)
      (x : Fin N → B) (v : Fin n → B) (p : d.L.obj B × d.R.obj B),
      IsFreeExtension j x ∧ d.Carries (s B v) (d.M.map j g) p ∧
        ∀ (C : CommAlgCat.{u} k) (i : A ⟶ C) (w : Fin n → C) (q : d.L.obj C × d.R.obj C),
          d.Carries (s C w) (d.M.map i g) q →
            ∃! h : B ⟶ C, j ≫ h = i ∧ (∀ t, h (v t) = w t) ∧ d.mapArrow h p = q)
    {T : SchemeTorsor P.borelGroup (C ⊗ affineBase (.of k (MvPolynomial (Fin n) k)))}
    {u : T.tot ⟶ F.tot} (hu : InducesTorusTorsor (fst C _) T F u)
    {E : SchemeTorsor P.ambientGroup (C ⊗ affineBase (.of k (MvPolynomial (Fin n) k)))}
    {w : T.tot ⟶ E.tot} (hw : InducesGroupTorsor (𝟙 _) T E w)
    (φ₀ : π.obj _ (s _ MvPolynomial.X) ≅ (⟨⟨_, T⟩, u, hu⟩ : BunFixedTorus P C F))
    (hφ₀ : BunFixedTorus.toBase.map φ₀.hom = eqToHom (π.obj_base _ _))
    (a' : BunUnipotentPoint P C F) :
    let a₀ : BunUnipotentPoint P C F := ⟨⟨.of k (MvPolynomial (Fin n) k), T⟩, u, hu, E, w, hw⟩
    ∃ (b : BunUnipotentPoint P C F) (m₁ : a' ⟶ b) (m₀ : a₀ ⟶ b) (x : Fin N → b.borel.algebra),
      IsFreeExtension m₁.borel.map x ∧
        ∀ {y : BunUnipotentPoint P C F} (f₁ : a' ⟶ y) (f₀ : a₀ ⟶ y),
          ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀ := by
  let A₀ : CommAlgCat.{u} k := CommAlgCat.of k (MvPolynomial (Fin n) k)
  obtain ⟨a, g, φ, hφ, ⟨ζ⟩⟩ := exists_iso_presented hA hinj hr c π a'
  obtain ⟨B, j, x, v, p, hfree, hp, huniv⟩ := hfib a.borel.algebra g
  obtain ⟨Tb, ub, hub, Eb, wb, hwb, φb, hφb⟩ := exists_presented hA hinj hr c π B (d.M.map j g)
  let b : BunUnipotentPoint P C F := ⟨⟨B, Tb⟩, ub, hub, Eb, wb, hwb⟩
  have hpt : ∀ {D : CommAlgCat.{u} k} (e : A₀ ⟶ D),
      d.M.map e (s A₀ MvPolynomial.X) = s D fun t => e (MvPolynomial.X t) := fun e => hs e _
  have hc₁ : d.Carries (d.M.map j g) (d.M.map j g) 1 := carries_one _
  let e : A₀ ⟶ B := CommAlgCat.ofHom (MvPolynomial.aeval v)
  have hc₀ : d.Carries (d.M.map j g) (d.M.map e (s A₀ MvPolynomial.X)) p⁻¹ := by
    rw [hpt, show (fun t => e (MvPolynomial.X t)) = v from funext (MvPolynomial.aeval_X v)]
    simpa using hp.mul_inv (carries_one _)
  obtain ⟨m₁, hm₁, hm₁'⟩ := exists_hom_of_arrow hA hinj hr c π (y := a) (y' := b) φ φb hφ
    hφb j 1 hc₁
  obtain ⟨m₀, hm₀, hm₀'⟩ := exists_hom_of_arrow hA hinj hr c π
    (y := ⟨⟨A₀, T⟩, u, hu, E, w, hw⟩) (y' := b) φ₀ φb hφ₀ hφb e p⁻¹ hc₀
  refine ⟨b, ζ.inv ≫ m₁, m₀, x, ?_, fun {y} f₁ f₀ => ?_⟩
  · intro D i z
    let ρ : a'.borel.algebra ≅ a.borel.algebra := ((toAlgebra P C F).mapIso ζ).symm
    obtain ⟨h, ⟨h₁, h₂⟩, h₃⟩ := hfree D (ρ.inv ≫ i) z
    refine ⟨h, ⟨?_, h₂⟩, fun h' hh' => h₃ h' ⟨?_, hh'.2⟩⟩
    · change (ρ.hom ≫ m₁.borel.map) ≫ h = i
      rw [hm₁, Category.assoc, h₁, Iso.hom_inv_id_assoc]
    · have e : (ρ.hom ≫ m₁.borel.map) ≫ h' = i := hh'.1
      rw [hm₁] at e
      rw [← e, Category.assoc, Iso.inv_hom_id_assoc]
  obtain ⟨y', gy, φy, hφy, ⟨κ⟩⟩ := exists_iso_presented hA hinj hr c π y
  obtain ⟨q₁, hq₁, hf₁⟩ := exists_arrow_of_hom π φ φy hφ hφy (ζ.hom ≫ f₁ ≫ κ.inv)
  obtain ⟨q₀, hq₀, hf₀⟩ := exists_arrow_of_hom π (y := ⟨⟨A₀, T⟩, u, hu, E, w, hw⟩) φ₀ φy hφ₀ hφy
    (f₀ ≫ κ.inv)
  let i : a.borel.algebra ⟶ y'.borel.algebra := (ζ.hom ≫ f₁ ≫ κ.inv).borel.map
  let u₀ : A₀ ⟶ y'.borel.algebra := (f₀ ≫ κ.inv).borel.map
  let w₀ : Fin n → y'.borel.algebra := fun t => u₀ (MvPolynomial.X t)
  have hQ : d.Carries (s _ w₀) (d.M.map i g) (q₁ * q₀⁻¹) := by
    have h₀ : d.Carries gy (s _ w₀) q₀ := by rw [← hpt u₀]; exact hq₀
    exact h₀.mul_inv hq₁
  obtain ⟨h, ⟨hj, hv, hh⟩, hhuniq⟩ := huniv y'.borel.algebra i w₀ (q₁ * q₀⁻¹) hQ
  have hct : d.Carries gy (d.M.map h (d.M.map j g)) q₁ := by rw [map_map, hj]; exact hq₁
  obtain ⟨t, ht, ht'⟩ := exists_hom_of_arrow hA hinj hr c π (y := b) φb φy hφb hφy h q₁ hct
  have hu₀ : e ≫ h = u₀ :=
    CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun t => by
      change h (MvPolynomial.aeval v (MvPolynomial.X t)) = _
      rw [MvPolynomial.aeval_X, hv])
  have h₁ : m₁ ≫ t = ζ.hom ≫ f₁ ≫ κ.inv := by
    apply bundleMap_injective hA hinj hr c
    rw [bundleMap_comp, hm₁', ht', hf₁]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (π.arrow h q₁ _), π.arrow_comp _ _ _ _ _ _
      (hc₁.mul_mapArrow hct)]
    exact congrArg (φy.inv ≫ · ≫ φ.hom) (π.arrow_congr _ _ hj (by simp [Cospan.mapArrow]))
  have h₀ : m₀ ≫ t = f₀ ≫ κ.inv := by
    apply bundleMap_injective hA hinj hr c
    rw [bundleMap_comp, hm₀', ht', hf₀]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (π.arrow h q₁ _), π.arrow_comp _ _ _ _ _ _ (hc₀.mul_mapArrow hct)]
    exact congrArg (φy.inv ≫ · ≫ φ₀.hom) (π.arrow_congr _ _ hu₀ (by
      rw [show d.mapArrow h p⁻¹ = (d.mapArrow h p)⁻¹ from
        Prod.ext (map_inv (d.L.map h).hom p.1) (map_inv (d.R.map h).hom p.2), hh]
      group))
  refine ⟨t ≫ κ.hom, ⟨?_, ?_⟩, fun t' ht'' => ?_⟩
  · rw [Category.assoc, reassoc_of% h₁]
    simp
  · rw [reassoc_of% h₀]
    simp
  · obtain ⟨q, hq, hb⟩ := exists_arrow_of_hom π (y := b) φb φy hφb hφy (t' ≫ κ.inv)
    let t₁ := t' ≫ κ.inv
    have e₁ : m₁ ≫ t₁ = ζ.hom ≫ f₁ ≫ κ.inv := by
      rw [← ht''.1]
      simp [t₁]
    have e₀ : m₀ ≫ t₁ = f₀ ≫ κ.inv := by
      rw [← ht''.2]
      simp [t₁]
    have b₁ := congrArg bundleMap e₁
    rw [bundleMap_comp, hm₁', hb, hf₁] at b₁
    simp only [Category.assoc, Iso.hom_inv_id_assoc] at b₁
    rw [← Category.assoc (π.arrow _ q hq), π.arrow_comp _ _ _ _ _ _
      (hc₁.mul_mapArrow hq), Iso.cancel_iso_inv_left, cancel_mono] at b₁
    obtain ⟨hj', hq'⟩ := π.arrow_inj b₁
    have b₀ := congrArg bundleMap e₀
    rw [bundleMap_comp, hm₀', hb, hf₀] at b₀
    simp only [Category.assoc, Iso.hom_inv_id_assoc] at b₀
    rw [← Category.assoc (π.arrow _ q hq), π.arrow_comp _ _ _ _ _ _
      (hc₀.mul_mapArrow hq), Iso.cancel_iso_inv_left, cancel_mono] at b₀
    obtain ⟨hu', hq''⟩ := π.arrow_inj b₀
    obtain rfl : q = q₁ := by simpa [Cospan.mapArrow, Prod.mk_one_one] using hq'
    have hht : t₁.borel.map = h := hhuniq _ ⟨hj', fun t => ?_, ?_⟩
    · have : t₁ = t := by
        apply bundleMap_injective hA hinj hr c
        rw [hb, ht']
        exact congrArg (φy.inv ≫ · ≫ φb.hom) (π.arrow_congr _ _ hht rfl)
      rw [← this]
      simp [t₁]
    · refine Eq.trans ?_ (congrArg (fun e : A₀ ⟶ _ => e (MvPolynomial.X t)) hu')
      exact congrArg t₁.borel.map (MvPolynomial.aeval_X v t).symm
    · rw [show d.mapArrow t₁.borel.map p⁻¹ = (d.mapArrow t₁.borel.map p)⁻¹ from
        Prod.ext (map_inv (d.L.map _).hom p.1) (map_inv (d.R.map _).hom p.2)] at hq''
      rw [← hq'']
      group

include hA hinj hr c π in
/-- **The atlas and its pairs.**  A point `a₀` over the polynomial algebra such that every point
`a` has a coproduct with it, over the free extension by `N` variables. -/
theorem exists_atlas {n N : ℕ} (H : d.HasAtlas n N) :
    ∃ a₀ : BunUnipotentPoint P C F,
      a₀.borel.algebra = CommAlgCat.of k (MvPolynomial (Fin n) k) ∧
        ∀ a : BunUnipotentPoint P C F, ∃ (b : BunUnipotentPoint P C F) (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b)
          (x : Fin N → b.borel.algebra), IsFreeExtension m₁.borel.map x ∧
          ∀ {y : BunUnipotentPoint P C F} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y),
            ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀ := by
  obtain ⟨s, hs, hfib⟩ := H
  obtain ⟨T, u, hu, E, w, hw, φ₀, hφ₀⟩ := exists_presented hA hinj hr c π
    (.of k (MvPolynomial (Fin n) k)) (s _ MvPolynomial.X)
  exact ⟨_, rfl, exists_coproduct hA hinj hr c π hs hfib hu hw φ₀ hφ₀⟩

omit [DecidableEq X] in
/-- **The atlas on a curve**, for a connected reductive group. -/
theorem exists_atlasPoint_curve [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k (A := H))
    (P : BorelTorus k H X) (C : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve C.hom]
    (F : SchemeTorsor P.torusGroup C) :
    ∃ (n N : ℕ) (a₀ : BunUnipotentPoint P C F),
      a₀.borel.algebra = CommAlgCat.of k (MvPolynomial (Fin n) k) ∧
        ∀ a : BunUnipotentPoint P C F, ∃ (b : BunUnipotentPoint P C F) (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b)
          (x : Fin N → b.borel.algebra), IsFreeExtension m₁.borel.map x ∧
          ∀ {y : BunUnipotentPoint P C F} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y),
            ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀ := by
  classical
  have : IsIntegral C.left := CurveBridge.isIntegral C.hom
  have : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian C.hom
  let _ := HasDerivedCategory.standard C.left.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of k))
  obtain ⟨U₀, U₁, h₀, h₁, hcov, h₀₁, _, c, hc₀, hc₁⟩ :=
    BunUnipotent.exists_curveTwoCharts (k := k) (C := C) F
  obtain ⟨d, hd⟩ := BunUnipotent.TwoCharts.exists_characterDegree h₀ h₁ h₀₁ hcov c hc₀ hc₁
  obtain ⟨-, ⟨n, N, -, hN⟩, -⟩ := P.presented_radicalCospan hG _ _ c.point
    (fun α _ ↦ (hd α).2.2.1) (fun α _ ↦ (hd α).2.2.2.1) _ (fun α _ ↦ (hd α).2.2.2.2.symm)
  obtain ⟨π⟩ := P.nonempty_presentation_of_twoCharts hG c
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hA
  obtain ⟨a, ha, hpairs⟩ := exists_atlas hA hinj hr c π hN
  exact ⟨n, N, a, ha, hpairs⟩

end LanglandsStatement.BunUnipotentPoint

end
