import Canon.Lemmas.ClassicalLanglands.BunG.Descent.Torsor
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Points
import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.TransportTorsor

/-!
# The torsor at a point of the de Rham space

A point of a smooth curve `X` over the reduced quotient of an algebra `T` lifts to `T` Zariski
locally, and two lifts are close. So an equivariant transport on a torsor on `X`, that is a
connection, gives a torsor on `Spec T`: the one glued from the inverse images along local lifts.
This is the local system as a map from the de Rham space of `X` to the classifying stack.

## Main results

* `DeRhamCrystal.exists_mapOver_close`: inverse images along close maps are identified, coherently.
* `DeRhamCrystal.exists_lift_point`: local lifts.
* `DeRhamCrystal.exists_torsor_reducedPoint`: the torsor at a point of the de Rham space.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open AlgebraicGeometry.SieveDescent

namespace DeRhamCrystal

variable {k : Type u} [CommRing k] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {X : Over (Spec (CommRingCat.of k))} {P : SchemeTorsor G X}
  {τ : Transport P.proj fun _ _ _ a b => IsClose a b}

/-- A map of the inverse images along `a` and `a'` over `g` that is the transport on points. -/
def IsTransportMap (τ : Transport P.proj fun _ _ _ a b => IsClose a b)
    {N N' : Over (Spec (CommRingCat.of k))} {g : N ⟶ N'} {a : N ⟶ X} {a' : N' ⟶ X}
    (m : SchemeTorsor.MapOver g (P.pullback a) (P.pullback a')) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra k T]
    (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ (P.pullback a).tot) hw,
    w ≫ m.hom ≫ P.pullbackFst a' =
      τ.map (w ≫ P.pullbackFst a) (w ≫ (P.pullback a).proj ≫ g ≫ a') hw

/-- **Inverse images along maps that are close over a map of their sources are identified by the
transport.** -/
theorem exists_mapOver_close (hτ : τ.IsEquivariant) {N N' : Over (Spec (CommRingCat.of k))}
    (g : N ⟶ N') (a : N ⟶ X) (a' : N' ⟶ X)
    (h : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ N), IsClose (w ≫ a) (w ≫ g ≫ a')) :
    ∃ m : SchemeTorsor.MapOver g (P.pullback a) (P.pullback a'), IsTransportMap τ m := by
  obtain ⟨φ, hφ, -⟩ := Transport.existsUnique_pullbackHom hτ a (g ≫ a') h
  let l : SchemeTorsor.MapOver g (P.pullback (g ≫ a')) (P.pullback a') :=
    (SchemeTorsor.MapOver.ofPullback P a').lift (SchemeTorsor.MapOver.ofPullback P (g ≫ a')) g rfl
  refine ⟨(SchemeTorsor.MapOver.ofIso (asIso φ)).compOver l (Category.id_comp g),
    fun T _ _ w hw => ?_⟩
  have hl : l.hom ≫ P.pullbackFst a' = P.pullbackFst (g ≫ a') :=
    SchemeTorsor.MapOver.lift_hom_fst _ _ _ _
  change w ≫ (φ.hom ≫ l.hom) ≫ P.pullbackFst a' = _
  rw [Category.assoc, hl]
  exact hφ T w hw

/-- The transport maps over identities are identities. -/
theorem IsTransportMap.hom_eq_id {N : Over (Spec (CommRingCat.of k))} {g : N ⟶ N} {a : N ⟶ X}
    {m : SchemeTorsor.MapOver g (P.pullback a) (P.pullback a)} (hm : IsTransportMap τ m)
    (hg : g = 𝟙 N) : m.hom = 𝟙 (P.pullback a).tot := by
  refine (P.isPullback_pullbackFst a).hom_ext ?_ ?_
  · refine hom_ext_affinePoints fun T _ _ w => ?_
    have hb : w ≫ (P.pullback a).proj ≫ g ≫ a = (w ≫ P.pullbackFst a) ≫ P.proj := by
      rw [hg, Category.id_comp, Category.assoc, SchemeTorsor.pullbackFst_proj]
    rw [Category.id_comp, hm T w (by rw [hb]; exact .refl _)]
    exact (τ.map_congr rfl hb (h' := .refl _)).trans (τ.map_self _ _)
  · rw [m.isPullback.w, Category.id_comp, hg, Category.comp_id]

/-- The transport maps compose. -/
theorem IsTransportMap.hom_comp {N N' N'' : Over (Spec (CommRingCat.of k))} {g : N ⟶ N'}
    {g' : N' ⟶ N''} {g'' : N ⟶ N''} (hg : g ≫ g' = g'') {a : N ⟶ X} {a' : N' ⟶ X}
    {a'' : N'' ⟶ X} (h : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ N), IsClose (w ≫ a) (w ≫ g ≫ a'))
    (h' : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ N'), IsClose (w ≫ a') (w ≫ g' ≫ a''))
    {m : SchemeTorsor.MapOver g (P.pullback a) (P.pullback a')} (hm : IsTransportMap τ m)
    {m' : SchemeTorsor.MapOver g' (P.pullback a') (P.pullback a'')} (hm' : IsTransportMap τ m')
    {m'' : SchemeTorsor.MapOver g'' (P.pullback a) (P.pullback a'')}
    (hm'' : IsTransportMap τ m'') : m.hom ≫ m'.hom = m''.hom := by
  have pair : ∀ {M M' : Over (Spec (CommRingCat.of k))} (u : M ⟶ M') (c : M ⟶ X) (c' : M' ⟶ X),
      (∀ (T : Type u) [CommRing T] [Algebra k T]
        (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ M), IsClose (w ≫ c) (w ≫ u ≫ c')) →
      ∀ (T : Type u) [CommRing T] [Algebra k T]
        (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ (P.pullback c).tot),
        IsClose ((w ≫ P.pullbackFst c) ≫ P.proj) (w ≫ (P.pullback c).proj ≫ u ≫ c') := by
    intro M M' u c c' hu T _ _ w
    rw [Category.assoc, SchemeTorsor.pullbackFst_proj, ← Category.assoc, ← Category.assoc w]
    exact hu T _
  refine (P.isPullback_pullbackFst a'').hom_ext ?_ ?_
  · refine hom_ext_affinePoints fun T _ _ w => ?_
    have h'' : IsClose ((w ≫ P.pullbackFst a) ≫ P.proj)
        (w ≫ (P.pullback a).proj ≫ g'' ≫ a'') := by
      refine (pair g a a' h T w).trans ?_
      rw [← hg]
      simpa using h' T (w ≫ (P.pullback a).proj ≫ g)
    refine Eq.trans (by simp only [Category.assoc]) ((hm' T (w ≫ m.hom)
      (pair g' a' a'' h' T _)).trans (Eq.trans ?_ (hm'' T w h'').symm))
    have e₁ : (w ≫ m.hom) ≫ P.pullbackFst a' = τ.map _ _ (pair g a a' h T w) := by
      rw [Category.assoc, hm T w]
    have e₂ : (w ≫ m.hom) ≫ (P.pullback a').proj ≫ g' ≫ a'' =
        w ≫ (P.pullback a).proj ≫ g'' ≫ a'' := by
      rw [Category.assoc, reassoc_of% m.isPullback.w, ← hg, Category.assoc]
    refine (τ.map_congr e₁ e₂ (h' := ?_)).trans (τ.map_map _ _ _ _ _ _)
    rw [τ.map_proj]
    exact (pair g a a' h T w).symm.trans h''
  · rw [Category.assoc, m'.isPullback.w, reassoc_of% m.isPullback.w, m''.isPullback.w, hg]

/-- The map of reduced quotients of a map of algebras. -/
def reducedMap {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
    (φ : T →ₐ[k] T') : (T ⧸ nilradical T) →ₐ[k] T' ⧸ nilradical T' :=
  Ideal.Quotient.liftₐ (nilradical T) ((Ideal.Quotient.mkₐ k _).comp φ) fun _ hx =>
    Ideal.Quotient.eq_zero_iff_mem.2 (mem_nilradical.2 ((mem_nilradical.1 hx).map φ))

/-- The map of reduced quotients is functorial. -/
theorem reducedMap_comp {T T' T'' : Type u} [CommRing T] [Algebra k T] [CommRing T']
    [Algebra k T'] [CommRing T''] [Algebra k T''] (ψ : T' →ₐ[k] T'') (φ : T →ₐ[k] T') :
    reducedMap (ψ.comp φ) = (reducedMap ψ).comp (reducedMap φ) :=
  Ideal.Quotient.algHom_ext _ (AlgHom.ext fun _ => rfl)

variable {T : Type u} [CommRing T] [Algebra k T]
  (z : (Spec (.of (T ⧸ nilradical T))).asOver (Spec (.of k)) ⟶ X)

/-- A map `a` out of a scheme over `Spec T` lifts the point `z` over the reduced quotient. -/
def IsLift {N : Over (Spec (CommRingCat.of k))}
    (f : N ⟶ (Spec (.of T)).asOver (Spec (.of k))) (a : N ⟶ X) : Prop :=
  ∀ (T' : Type u) [CommRing T'] [Algebra k T'] (w : (Spec (.of T')).asOver (Spec (.of k)) ⟶ N)
    (φ : T →ₐ[k] T'), w ≫ f = algHomEquivSpec φ →
      algHomEquivSpec (Ideal.Quotient.mkₐ k (nilradical T')) ≫ w ≫ a =
        algHomEquivSpec (reducedMap φ) ≫ z

variable {z}

/-- Two lifts are close. -/
theorem IsLift.isClose {N N' : Over (Spec (CommRingCat.of k))}
    {f : N ⟶ (Spec (.of T)).asOver (Spec (.of k))} {a : N ⟶ X} (ha : IsLift z f a)
    {f' : N' ⟶ (Spec (.of T)).asOver (Spec (.of k))} {a' : N' ⟶ X} (ha' : IsLift z f' a')
    {g : N ⟶ N'} (hg : g ≫ f' = f) {T' : Type u} [CommRing T'] [Algebra k T']
    (w : (Spec (.of T')).asOver (Spec (.of k)) ⟶ N) : IsClose (w ≫ a) (w ≫ g ≫ a') := by
  obtain ⟨φ, hφ⟩ := algHomEquivSpec.surjective (w ≫ f)
  refine (ha T' w φ hφ.symm).trans ?_
  rw [← ha' T' (w ≫ g) φ (by rw [Category.assoc, hg, hφ]), Category.assoc]

variable (z)

/-- **A point over the reduced quotient lifts Zariski locally on a smooth curve.** -/
theorem exists_lift_point [SmoothOfRelativeDimension 1 X.hom] (x : PrimeSpectrum T) :
    ∃ r : T, r ∉ x.asIdeal ∧
      ∃ a : (Spec (.of (Localization.Away r))).asOver (Spec (.of k)) ⟶ X,
        IsLift z (algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away r))) a := by
  let x₀ : PrimeSpectrum (T ⧸ nilradical T) :=
    ⟨x.asIdeal.map (Ideal.Quotient.mk _), Ideal.map_isPrime_of_surjective
      Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact nilradical_le_prime x.asIdeal)⟩
  obtain ⟨S, _, _, j, ⟨hj, χ, hχ⟩, hx⟩ := exists_coordinateChart (X := X) (z.left x₀)
  let := χ.toRingHom.toAlgebra
  have : IsScalarTower k (Polynomial k) S := .of_algebraMap_eq fun r => (χ.commutes r).symm
  have : Algebra.Etale (Polynomial k) S := hχ
  have : Algebra.Smooth k (Polynomial k) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k S := Algebra.Smooth.comp k (Polynomial k) S
  obtain ⟨r₀, hr₀, f₀, hf₀⟩ := exists_away j z x₀ hx
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r₀
  have hr : r ∉ x.asIdeal := fun h => hr₀ (Ideal.mem_map_of_mem _ h)
  let ι := IsScalarTower.toAlgHom k T (Localization.Away r)
  let θ : Localization.Away (Ideal.Quotient.mk (nilradical T) r) →ₐ[k]
      Localization.Away r ⧸ nilradical (Localization.Away r) :=
    IsLocalization.liftAlgHom (M := Submonoid.powers (Ideal.Quotient.mk (nilradical T) r))
      (f := reducedMap ι) (by
        rintro ⟨_, n, rfl⟩
        rw [map_pow]
        exact ((IsLocalization.Away.algebraMap_isUnit r).map
          (Ideal.Quotient.mk (nilradical (Localization.Away r)))).pow n)
  obtain ⟨f, hf⟩ := DerivedGeometry.SmoothCrystals.exists_lift_reduced_point (θ.comp f₀)
  refine ⟨r, hr, algHomEquivSpec f ≫ j, fun T' _ _ w φ hw => ?_⟩
  obtain ⟨ω, rfl⟩ := algHomEquivSpec.surjective w
  have hφ : φ = ω.comp ι := algHomEquivSpec.injective (by rw [← hw, algHomEquivSpec_comp])
  have hθ : θ.comp (IsScalarTower.toAlgHom k (T ⧸ nilradical T)
      (Localization.Away (Ideal.Quotient.mk (nilradical T) r))) = reducedMap ι :=
    AlgHom.ext fun c => by simp [θ]
  have hω : (Ideal.Quotient.mkₐ k (nilradical T')).comp (ω.comp f) =
      (reducedMap ω).comp (θ.comp f₀) := by
    rw [← hf, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc]
    rfl
  rw [hφ, reducedMap_comp, ← hθ, algHomEquivSpec_comp_assoc, algHomEquivSpec_comp_assoc, ← hf₀]
  simp only [← algHomEquivSpec_comp_assoc]
  exact congrArg (algHomEquivSpec · ≫ j) hω

/-- The sieve of the maps to `Spec T` along which the point lifts. -/
def liftSieve : Sieve (Spec (CommRingCat.of T)) where
  arrows _ f := ∃ a : Over.mk (f ≫ ((Spec (.of T)).asOver (Spec (.of k))).hom) ⟶ X,
    IsLift z (Over.homMk (U := Over.mk (f ≫ ((Spec (.of T)).asOver (Spec (.of k))).hom)) f rfl) a
  downward_closed := by
    rintro N N' f ⟨a, ha⟩ g
    let g' : Over.mk ((g ≫ f) ≫ ((Spec (.of T)).asOver (Spec (.of k))).hom) ⟶
        Over.mk (f ≫ ((Spec (.of T)).asOver (Spec (.of k))).hom) :=
      Over.homMk g (Category.assoc _ _ _).symm
    refine ⟨g' ≫ a, fun T' _ _ w φ hw => ?_⟩
    rw [← Category.assoc w g' a]
    exact ha T' (w ≫ g') φ (by rw [← hw, Category.assoc]; rfl)

variable {z}

/-- A lift gives a member of the sieve. -/
theorem IsLift.mem_liftSieve {N : Over (Spec (CommRingCat.of k))}
    {f : N ⟶ (Spec (.of T)).asOver (Spec (.of k))} {a : N ⟶ X} (ha : IsLift z f a) :
    liftSieve z f.left := by
  let g : Over.mk (f.left ≫ ((Spec (.of T)).asOver (Spec (.of k))).hom) ⟶ N :=
    Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w f).symm)
  refine ⟨g ≫ a, fun T' _ _ w φ hw => ?_⟩
  rw [← Category.assoc w g a]
  exact ha T' (w ≫ g) φ (((Category.assoc _ _ _).trans
    (congrArg (w ≫ ·) (Over.OverMorphism.ext (Category.id_comp _)))).trans hw)

variable (z)

/-- The sieve of lifts covers. -/
theorem liftSieve_mem [SmoothOfRelativeDimension 1 X.hom] :
    liftSieve z ∈ Scheme.fppfTopology (Spec (CommRingCat.of T)) := by
  choose r hr a ha using exists_lift_point z
  let 𝒰 := (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of T) r (by
    rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top, PrimeSpectrum.zeroLocus_span,
      Set.eq_empty_iff_forall_notMem]
    exact fun x hx => hr x (hx ⟨x, rfl⟩))).openCover
  refine Scheme.fppfTopology.superset_covering ?_
    (Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage _
      (Scheme.Cover.mem_grothendieckTopology 𝒰))
  rw [Sieve.ofArrows]
  refine (Sieve.generate_le_iff _ _).2 ?_
  rintro _ _ ⟨(x : PrimeSpectrum T)⟩
  have h := (ha x).mem_liftSieve
  have hι : 𝒰.f x = (algHomEquivSpec (k := k)
      (IsScalarTower.toAlgHom k T (Localization.Away (r x)))).left := rfl
  rw [hι]
  exact h

/-- **A transport gives a torsor at every point of the de Rham space**: one on `Spec T` whose
inverse image along every lift of the point is that of the torsor, compatibly with the transport
between lifts. -/
theorem exists_torsor_reducedPoint [SmoothOfRelativeDimension 1 X.hom] [IsAffineHom G.hom]
    (hτ : τ.IsEquivariant) :
    ∃ (Q : SchemeTorsor G ((Spec (.of T)).asOver (Spec (.of k))))
      (e : ∀ {N : Over (Spec (CommRingCat.of k))}
        {f : N ⟶ (Spec (.of T)).asOver (Spec (.of k))} {a : N ⟶ X},
          IsLift z f a → SchemeTorsor.MapOver f (P.pullback a) Q),
      ∀ {N N' : Over (Spec (CommRingCat.of k))} {g : N ⟶ N'}
        {f : N ⟶ (Spec (.of T)).asOver (Spec (.of k))}
        {f' : N' ⟶ (Spec (.of T)).asOver (Spec (.of k))} {a : N ⟶ X} {a' : N' ⟶ X}
        (ha : IsLift z f a) (ha' : IsLift z f' a')
        (m : SchemeTorsor.MapOver g (P.pullback a) (P.pullback a')),
        g ≫ f' = f → IsTransportMap τ m → m.hom ≫ (e ha').hom = (e ha).hom := by
  let Y : Over (Spec (CommRingCat.of k)) := (Spec (.of T)).asOver (Spec (.of k))
  let R : Sieve Y.left := liftSieve z
  choose lift hlift using fun i : R.arrows.category =>
    (show ∃ a : member i ⟶ X, IsLift z (memberι i) a from i.property)
  have hclose : ∀ {i j : R.arrows.category} (g : i ⟶ j) (T' : Type u) [CommRing T']
      [Algebra k T'] (w : (Spec (.of T')).asOver (Spec (.of k)) ⟶ member i),
      IsClose (w ≫ lift i) (w ≫ memberMap g ≫ lift j) := fun {i j} g _ _ _ w =>
    (hlift i).isClose (hlift j) (memberMap_memberι g) w
  choose ν hν using fun (i j : R.arrows.category) (g : i ⟶ j) =>
    exists_mapOver_close hτ _ _ _ (hclose g)
  obtain ⟨Q, e, he⟩ := SchemeTorsor.exists_descended (liftSieve_mem z)
    (fun i : R.arrows.category => P.pullback (lift i)) (fun {i j} g => ν i j g)
    (fun i => (hν i i (𝟙 i)).hom_eq_id (Over.OverMorphism.ext rfl))
    (fun {i j l} g g' => ((hν i j g).hom_comp
      (show memberMap g ≫ memberMap g' = memberMap (g ≫ g') from Over.OverMorphism.ext rfl)
      (hclose g) (hclose g') (hν j l g') (hν i l (g ≫ g'))).symm)
  -- the member of a lift and the map to it
  let idx : ∀ {N : Over (Spec (CommRingCat.of k))} {f : N ⟶ Y} {a : N ⟶ X},
      IsLift z f a → R.arrows.category := fun {N f a} ha => ⟨Over.mk f.left, ha.mem_liftSieve⟩
  let gmap : ∀ {N : Over (Spec (CommRingCat.of k))} {f : N ⟶ Y} {a : N ⟶ X}
      (ha : IsLift z f a), N ⟶ member (idx ha) := fun {N f a} ha =>
    Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w f))
  have hgmap : ∀ {N : Over (Spec (CommRingCat.of k))} {f : N ⟶ Y} {a : N ⟶ X}
      (ha : IsLift z f a), gmap ha ≫ memberι (idx ha) = f := fun ha =>
    Over.OverMorphism.ext (Category.id_comp _)
  have hto : ∀ {N : Over (Spec (CommRingCat.of k))} {f : N ⟶ Y} {a : N ⟶ X}
      (ha : IsLift z f a) (T' : Type u) [CommRing T'] [Algebra k T']
      (w : (Spec (.of T')).asOver (Spec (.of k)) ⟶ N),
      IsClose (w ≫ a) (w ≫ gmap ha ≫ lift (idx ha)) := fun ha _ _ _ w =>
    ha.isClose (hlift _) (hgmap ha) w
  choose μ hμ using fun (N : Over (Spec (CommRingCat.of k))) (f : N ⟶ Y) (a : N ⟶ X)
    (ha : IsLift z f a) => exists_mapOver_close hτ (gmap ha) a _ (hto ha)
  refine ⟨Q, fun {N f a} ha => (μ N f a ha).compOver (e _) (hgmap ha),
    fun {N N' g f f' a a'} ha ha' m hg hm => ?_⟩
  let v : idx ha ⟶ idx ha' :=
    ObjectProperty.homMk (Over.homMk g.left (congrArg Over.Hom.left hg))
  have hv : gmap ha ≫ memberMap v = g ≫ gmap ha' :=
    Over.OverMorphism.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
  have hclose' : ∀ (T' : Type u) [CommRing T'] [Algebra k T']
      (w : (Spec (.of T')).asOver (Spec (.of k)) ⟶ N),
      IsClose (w ≫ a) (w ≫ (g ≫ gmap ha') ≫ lift (idx ha')) := fun T' _ _ w =>
    ha.isClose (hlift (idx ha')) (g := g ≫ gmap ha') (by rw [Category.assoc, hgmap ha', hg]) w
  obtain ⟨m₂, hm₂⟩ := exists_mapOver_close hτ (g ≫ gmap ha') a _ hclose'
  change m.hom ≫ (μ N' f' a' ha').hom ≫ (e (idx ha')).hom = (μ N f a ha).hom ≫ (e (idx ha)).hom
  rw [← he v, ← Category.assoc, ← Category.assoc,
    hm.hom_comp rfl (fun T' _ _ w => ha.isClose ha' hg w) (hto ha') (hμ N' f' a' ha') hm₂,
    (hμ N f a ha).hom_comp hv (hto ha) (hclose v) (hν _ _ v) hm₂]

end DeRhamCrystal
