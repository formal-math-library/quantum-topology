import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.InfinityCat.PathFibreProduct.MapOver
import Canon.Lemmas.LanglandsSpectral.LS.SplitTransport
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartGluing

/-!
# Connected deformations of local systems glued from two charts

A homotopy fibre product has one component over each component of the base of deformations as soon
as the transports of the two factors are full and that of the third is faithful.  So when a point
of each of two charts and of their intersection has one component of deformations over `T ⊕ N[n]`
for all positive `n`, a point of the local systems on their union has one for `n ≥ 2`.

## Main results

* `LanglandsSpectral.injective_mapπ₀_hoPullback_map`
* `LanglandsSpectral.InjectiveOnShift.pathFibreProduct`
* `LanglandsSpectral.injectiveOnShift_localSystems_of_charts`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite DerivedGeometry InfinityCat AlgebraicGeometry
open DerivedGeometry.DGQuotient (commQuotient commQuotientMap)
open HigherCat (hoMap hoVertex edgeHom pathClass pathEdge hoPullback)
open SSet (leftFibrations hoObj edgeClass overFibreMap)

namespace LanglandsSpectral

section Kan

variable {A B C A' B' C' : SSet.{u}} {a : A ⟶ C} {b : B ⟶ C} {a' : A' ⟶ C'} {b' : B' ⟶ C'}
  {rA : A ⟶ A'} {rB : B ⟶ B'} {rC : C ⟶ C'} (ha : a ≫ rC = rA ≫ a') (hb : b ≫ rC = rB ≫ b')

/-- A square in a category commutes when a conjugate of its image under a faithful functor does. -/
theorem eq_of_conjugate {C D : Type*} [Category C] [Category D] {G : C ⥤ D} [G.Faithful]
    {X Y X' Y' : C} {m : X ⟶ Y} {n : Y ⟶ Y'} {k : X ⟶ X'} {m' : X' ⟶ Y'} {P Q P' Q' : D}
    {p : P = G.obj X} {q : G.obj Y = Q} {p' : P' = G.obj X'} {q' : G.obj Y' = Q'} {M : P ⟶ Q}
    {N : Q ⟶ Q'} {K : P ⟶ P'} {M' : P' ⟶ Q'} (hM : M = eqToHom p ≫ G.map m ≫ eqToHom q)
    (hN : N = eqToHom q.symm ≫ G.map n ≫ eqToHom q') (hK : K = eqToHom p ≫ G.map k ≫
        eqToHom p'.symm)
    (hM' : M' = eqToHom p' ≫ G.map m' ≫ eqToHom q') (h : M ≫ N = K ≫ M') :
    m ≫ n = k ≫ m' := by
  subst p q p' q'
  exact G.map_injective (by simpa [hM, hN, hK, hM'] using h)

/-- The class of an edge between equal points. -/
theorem edgeHom_ofEq {X : SSet.{u}} {x y x' y' : X _⦋0⦌} (e : SSet.Edge x y) (p : x = x')
    (q : y = y') :
    edgeHom (e.ofEq p q) =
      eqToHom (congrArg hoVertex p.symm) ≫ edgeHom e ≫ eqToHom (congrArg hoVertex q) := by
  subst p q
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The class of the image of a point of a homotopy fibre product. -/
theorem exists_pathClass_map (v : (hoPullback a b) _⦋0⦌) {x : A _⦋0⦌} {y : B _⦋0⦌}
    (hx : (HigherCat.hoPullback.fst a b).app _ v = x)
    (hy : (HigherCat.hoPullback.snd a b).app _ v = y) :
    ∃ hx' hy' p q,
      pathClass ((HigherCat.hoPullback.map rA rB rC ha hb).app _ v) (x := rA.app _ x)
          (y := rB.app _ y) hx' hy' =
        eqToHom p ≫ (hoMap rC).map (pathClass v hx hy) ≫ eqToHom q := by
  subst hx hy
  let M := HigherCat.hoPullback.map rA rB rC ha hb
  have h₁ : M ≫ HigherCat.hoPullback.fst a' b' = HigherCat.hoPullback.fst a b ≫ rA := by simp [M]
  have h₂ : M ≫ HigherCat.hoPullback.snd a' b' = HigherCat.hoPullback.snd a b ≫ rB := by simp [M]
  have ea := fun z ↦ ConcreteCategory.congr_hom (NatTrans.congr_app ha (op ⦋0⦌)) z
  have eb := fun z ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hb (op ⦋0⦌)) z
  have hx' := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) v
  have hy' := ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) v
  refine ⟨hx', hy', (congrArg hoVertex (ea _)).symm, congrArg hoVertex (eb _), ?_⟩
  refine Eq.trans (congrArg edgeHom (SSet.Edge.ext ?_))
    (edgeHom_ofEq ((pathEdge a b v).map rC) (ea _) (eb _))
  change SSet.yonedaEquiv (HigherCat.pathSpace.toHom (SSet.yonedaEquiv.symm (M.app _ v) ≫
      HigherCat.hoPullback.path a' b')) =
    rC.app _ (SSet.yonedaEquiv (HigherCat.pathSpace.toHom (SSet.yonedaEquiv.symm v ≫
      HigherCat.hoPullback.path a b)))
  rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, HigherCat.hoPullback.map_path,
    ← Category.assoc, HigherCat.pathSpace.toHom_comp_map, SSet.yonedaEquiv_comp]

/-- **Components of homotopy fibre products.** A map of homotopy fibre products of Kan complexes is
injective on components when it is full on the two factors and faithful on the base. -/
theorem injective_mapπ₀_hoPullback_map [SSet.KanComplex A] [SSet.KanComplex B] [SSet.KanComplex C]
    [SSet.KanComplex A'] [SSet.KanComplex B'] [SSet.KanComplex C'] [(hoMap rA).Full]
    [(hoMap rB).Full] [(hoMap rC).Faithful] :
    Function.Injective (SSet.mapπ₀ (HigherCat.hoPullback.map rA rB rC ha hb)) := by
  intro s t hst
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective s
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective t
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hst
  obtain ⟨hx, hy, p, q, hv⟩ := exists_pathClass_map (rA := rA) (rB := rB) (rC := rC) ha hb v
    (x := (HigherCat.hoPullback.fst a b).app _ v) (y := (HigherCat.hoPullback.snd a b).app _ v)
    rfl rfl
  obtain ⟨hx', hy', p', q', hw⟩ := exists_pathClass_map (rA := rA) (rB := rB) (rC := rC) ha hb w
    (x := (HigherCat.hoPullback.fst a b).app _ w) (y := (HigherCat.hoPullback.snd a b).app _ w)
    rfl rfl
  obtain ⟨α', β', h⟩ := (HigherCat.π₀_mk_eq_iff_pathClass hx hy hx' hy').1 hst
  obtain ⟨α, rfl⟩ := (hoMap rA).map_surjective
    (X := hoVertex ((HigherCat.hoPullback.fst a b).app _ v))
    (Y := hoVertex ((HigherCat.hoPullback.fst a b).app _ w)) α'
  obtain ⟨β, rfl⟩ := (hoMap rB).map_surjective
    (X := hoVertex ((HigherCat.hoPullback.snd a b).app _ v))
    (Y := hoVertex ((HigherCat.hoPullback.snd a b).app _ w)) β'
  have ea := Functor.congr_hom ((hoMap_comp rA a').symm.trans
    ((congrArg hoMap ha.symm).trans (hoMap_comp a rC))) α
  have eb := Functor.congr_hom ((hoMap_comp rB b').symm.trans
    ((congrArg hoMap hb.symm).trans (hoMap_comp b rC))) β
  exact (HigherCat.π₀_mk_eq_iff_pathClass rfl rfl rfl rfl).2
    ⟨α, β, eq_of_conjugate (G := hoMap rC) hv eb ea hw h⟩

end Kan

section Transports

variable {B : SSet.{u}} [SSet.Quasicategory B] {W : Over B} {u v : B _⦋0⦌} {e : SSet.Edge u v}

/-- The value at the end of the maps over an edge is full when the transport is. -/
theorem full_hoMap_evalTo (hW : leftFibrations W.hom) {Φ : FibreHo W u ⥤ FibreHo W v}
    (hΦ : IsTransport (edgeClass e) Φ) [Φ.Full] :
    (hoMap (mapOver.evalTo W.hom (edge_app_one e))).Full :=
  have := isEquivalence_hoMap_evalTo_zero hW e
  Functor.Full.of_iso (hΦ.isEdgeTransport hW rfl).some

/-- The value at the end of the maps over an edge is faithful when the transport is. -/
theorem faithful_hoMap_evalTo (hW : leftFibrations W.hom) {Φ : FibreHo W u ⥤ FibreHo W v}
    (hΦ : IsTransport (edgeClass e) Φ) [Φ.Faithful] :
    (hoMap (mapOver.evalTo W.hom (edge_app_one e))).Faithful :=
  have := isEquivalence_hoMap_evalTo_zero hW e
  Functor.Faithful.of_iso (hΦ.isEdgeTransport hW rfl).some

end Transports

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {X U V Y : Over (animatedAlgebras k : SSet.{u + 1})}

/-- Connectedness of deformations passes back along an equivalence over animated algebras. -/
theorem InjectiveOnShift.of_isEquivalenceOver {n : ℤ} (h : InjectiveOnShift Y n)
    (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom) (φ : X ⟶ Y)
    (hφ : IsEquivalenceOver X.hom Y.hom φ.left) : InjectiveOnShift X n :=
  fun T _ _ N _ _ _ _ _ _ x x' y hx hx' ↦ by
    have := hX.innerFibration
    have := hY.innerFibration
    let s := resolvedPoint (squareZeroShift k T N n)
    have := InfinityCat.kanComplex_fibre_of_leftFibration hX s
    have := InfinityCat.kanComplex_fibre_of_leftFibration hY s
    have := HigherCat.kanComplex_stdSimplex_zero.{u + 1}
    have hw : HigherCat.IsWeakEquivalence (overFibreMap φ s) :=
      (SSet.isEquivalence_iff_isWeakEquivalence _).1 (hφ.isEquivalence_baseChange
        (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _) (pullback.lift_fst _ _ _)
        ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))
    exact hw.bijective_mapπ₀.1
      ((SSet.mapπ₀_mk _ x).trans ((h T N _ _ _ (hx.map φ) (hx'.map φ)).trans
        (SSet.mapπ₀_mk _ x').symm))

/-- **Connected deformations of a fibre product**: one degree above those of the third factor. -/
theorem InjectiveOnShift.pathFibreProduct (f : X ⟶ V) (g : U ⟶ V) (hX : leftFibrations X.hom)
    (hU : leftFibrations U.hom) (hV : leftFibrations V.hom) (m : ℕ)
    (hiX : InjectiveOnShift X ((m : ℤ) + 1)) (hiU : InjectiveOnShift U ((m : ℤ) + 1))
    (hiV : InjectiveOnShift V ((m : ℤ) + 1)) (hiV' : InjectiveOnShift V m)
    (hloc : IsPostnikovLocal V) :
    InjectiveOnShift (InfinityCat.pathFibreProduct f g) ((m : ℤ) + 1) := by
  intro T _ _ N _ _ _ _ _ _ x x' y hx hx'
  have := animatedAlgebras.quasicategory k
  have hP := InfinityCat.pathFibreProduct.leftFibrations_hom f g hX hU hV
  obtain ⟨e, he⟩ := InfinityCat.TwoCells.exists_homMk_eq
    (resolvedClass (commQuotientMap (splitSquareZero k T N ((m : ℤ) + 1)).isDGIdeal_ann))
  change edgeClass e = _ at he
  rw [← he] at hx hx'
  obtain ⟨ΦX, hΦX⟩ := exists_isTransport hX (edgeClass e)
  obtain ⟨ΦU, hΦU⟩ := exists_isTransport hU (edgeClass e)
  obtain ⟨ΦV, hΦV⟩ := exists_isTransport hV (edgeClass e)
  have := hiX.full_isTransport hX (he ▸ hΦX)
  have := hiU.full_isTransport hU (he ▸ hΦU)
  have := hiV'.faithful_isTransport m hiV hV (hloc.split T N m) (he ▸ hΦV)
  have := full_hoMap_evalTo hX hΦX
  have := full_hoMap_evalTo hU hΦU
  have := faithful_hoMap_evalTo hV hΦV
  let p := SSet.yonedaEquiv.symm e.edge
  have := hX.kanComplex_mapOver p
  have := hU.kanComplex_mapOver p
  have := hV.kanComplex_mapOver p
  have := fun b ↦ InfinityCat.kanComplex_fibre_of_leftFibration hX b
  have := fun b ↦ InfinityCat.kanComplex_fibre_of_leftFibration hU b
  have := fun b ↦ InfinityCat.kanComplex_fibre_of_leftFibration hV b
  have inj : Function.Injective
      (SSet.mapπ₀ (mapOver.evalTo (InfinityCat.pathFibreProduct f g).hom (edge_app_one e))) := by
    intro s t hst
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective s
    obtain ⟨z', rfl⟩ := SSet.π₀.mk_surjective t
    refine (HigherCat.isWeakEquivalence_of_isIso
      (pathFibreProduct.toMapOverHoPullback f g p)).bijective_mapπ₀.1
      (injective_mapπ₀_hoPullback_map
        (mapOver.postcomp_evalTo _ f.left (Over.w f) (edge_app_one e))
        (mapOver.postcomp_evalTo _ g.left (Over.w g) (edge_app_one e)) ?_)
    have hc := pathFibreProduct.evalTo_toFibreHoPullback f g p (edge_app_one e)
    have key : ∀ z, SSet.mapπ₀ (HigherCat.hoPullback.map _ _ _
        (mapOver.postcomp_evalTo _ f.left (Over.w f) (edge_app_one e))
        (mapOver.postcomp_evalTo _ g.left (Over.w g) (edge_app_one e)))
        (SSet.mapπ₀ (pathFibreProduct.toMapOverHoPullback f g p) (SSet.π₀.mk z)) =
      SSet.mapπ₀ (pathFibreProduct.toFibreHoPullback f g _)
        (SSet.mapπ₀ (mapOver.evalTo _ (edge_app_one e)) (SSet.π₀.mk z)) := fun z ↦
      congrArg (fun φ ↦ SSet.mapπ₀ φ (SSet.π₀.mk z)) hc
    rw [key, key, hst]
  obtain ⟨z, hz, ht⟩ := exists_mapOver_point hP e x
  obtain ⟨z', hz', ht'⟩ := exists_mapOver_point hP e x'
  rw [← hz, ← hz']
  exact congrArg (SSet.mapπ₀ (mapOver.evalTo _ (edge_app_zero e))) (inj
    ((SSet.mapπ₀_mk _ z).trans (((ht.π₀_mk_eq hP hx).trans
      (ht'.π₀_mk_eq hP hx').symm).trans (SSet.mapπ₀_mk _ z').symm)))

open LanglandsStatement in
/-- **Connected deformations on a curve.** When the deformations of local systems on two charts
and on their intersection over `T ⊕ N[n]` are connected for positive `n`, those of local systems
on the union are connected for `n ≥ 2`. -/
theorem injectiveOnShift_localSystems_of_charts {S U₀₁ U₀ U₁ : Over (Spec (CommRingCat.of k))}
    {a : U₀₁ ⟶ U₀} {b : U₀₁ ⟶ U₁} {c : U₀ ⟶ S} {d : U₁ ⟶ S} [IsOpenImmersion c.left]
    [IsOpenImmersion d.left] (hab : IsPullback a b c d)
    (hcov : Set.range c.left ∪ Set.range d.left = Set.univ) (Z : Prestack k)
    (hbasic : ∀ (s : (animatedAlgebras k) _⦋0⦌) (n : ℕ)
      (f : Fin n → pointRing (animatedAlgebras.piZero k) (𝟙 (animatedAlgebras k)) s),
      Ideal.span (Set.range f) = ⊤ →
        LeftLocalization.Restricts (LeftLocalization.subι (LeftLocalization.sliceEnd s)
          (fullSubcomplex _ (unitArrows (animatedAlgebras.piZero k) f))) Z.obj)
    (h₀ : ∀ n : ℤ, 1 ≤ n → InjectiveOnShift (localSystems U₀ Z).obj n)
    (h₁ : ∀ n : ℤ, 1 ≤ n → InjectiveOnShift (localSystems U₁ Z).obj n)
    (h₀₁ : ∀ n : ℤ, 1 ≤ n → InjectiveOnShift (localSystems U₀₁ Z).obj n)
    (hloc : IsPostnikovLocal (localSystems U₀₁ Z).obj) {n : ℤ} (hn : 2 ≤ n) :
    InjectiveOnShift (localSystems S Z).obj n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
  exact (InjectiveOnShift.pathFibreProduct (mappingFibration.precomp (chartDeRhamMap a) Z.obj)
    (mappingFibration.precomp (chartDeRhamMap b) Z.obj)
    (localSystems U₀ Z).property (localSystems U₁ Z).property (localSystems U₀₁ Z).property m
    (h₀ _ (by omega)) (h₁ _ (by omega)) (h₀₁ _ (by omega)) (h₀₁ _ (by omega)) hloc
    ).of_isEquivalenceOver (localSystems S Z).property
      (InfinityCat.pathFibreProduct.leftFibrations_hom _ _ (localSystems U₀ Z).property
        (localSystems U₁ Z).property (localSystems U₀₁ Z).property) _
      (isEquivalenceOver_chartGluing hab hcov Z.property hbasic)

end LanglandsSpectral

end
