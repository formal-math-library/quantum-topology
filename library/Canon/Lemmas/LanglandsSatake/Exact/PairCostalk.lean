import Canon.Lemmas.LanglandsSatake.Exact.DualityInvariance
import Canon.Lemmas.LanglandsSatake.Exact.PairOrbitCostalk
import Canon.Lemmas.LanglandsSatake.Exact.PairProfile

/-!
# The costalks of an invariant holonomic complex on pairs and of its dual

A holonomic complex on pairs of lattices that is a module invariant under the jets of the two
factors has, as its dual has, its costalks at the pairs of loops over `Gr^l` and `Gr^m` in degrees
at least `⟨2ρ, l⟩ + ⟨2ρ, m⟩`: the dual is again such a module, vanishing where the module does.

## Main results

* `LanglandsSatake.smoothOfRelativeDimension_prod_map`
* `LanglandsSatake.isGE_holPull_pair`: the costalks.
* `LanglandsSatake.exists_holDual_pair`: the dual.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison Topology TopologicalSpace Opposite
open LanglandsStatement (MatrixRealisation)

namespace LanglandsSatake

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  sectionsAlgebra

/-- A product of maps smooth of relative dimensions is smooth of the sum of the dimensions. -/
theorem smoothOfRelativeDimension_prod_map {S : Scheme.{u}} {A A' B B' : Over S} (f : A' ⟶ A)
    (g : B' ⟶ B) (m n : ℕ) [SmoothOfRelativeDimension m f.left]
    [SmoothOfRelativeDimension n g.left] :
    SmoothOfRelativeDimension (m + n) (prod.map f g).left := by
  have h₁ : SmoothOfRelativeDimension m (prod.map f (𝟙 B')).left :=
    (smoothOfRelativeDimension_isStableUnderBaseChange m).of_isPullback
      ((isPullback_prod_map_id_right f B').map (Over.forget S)).flip
      ‹SmoothOfRelativeDimension m f.left›
  have h₂ : SmoothOfRelativeDimension n (prod.map (𝟙 A) g).left :=
    (smoothOfRelativeDimension_isStableUnderBaseChange n).of_isPullback
      ((isPullback_prod_map_id A g).map (Over.forget S)).flip
      ‹SmoothOfRelativeDimension n g.left›
  rw [show prod.map f g = prod.map f (𝟙 B') ≫ prod.map (𝟙 A) g by
    rw [prod.map_map, Category.comp_id, Category.id_comp], Over.comp_left]
  infer_instance

section SmoothVariety

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) {V : SmoothVariety k} {K : Hol.{w} V}

/-- A costalk of a module in degree zero, the variety being written in two ways. -/
private theorem isGE_holPull_of_single {E₀ : SheafOfModules.{u} (differentialOperatorSheaf V.obj)}
    (e : K.obj ≅ (DerivedCategory.singleFunctor _ 0).obj E₀) (x : point ⟶ V)
    {T Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] [Smooth T.hom] [QuasiCompact T.hom]
    {E : SheafOfModules.{u} (differentialOperatorSheaf Z)} {x' : T ⟶ Z} {n : ℤ}
    (h : ((shriekPullback x').obj ((DerivedCategory.singleFunctor _ 0).obj E)).IsGE n)
    (hT : T = (point (k := k)).obj) (hZ : Z = V.obj) (hE : HEq E E₀) (hx : HEq x' x.hom) :
    ((P.holPull x).obj K).obj.IsGE n := by
  subst hT hZ
  obtain rfl := eq_of_heq hE
  obtain rfl := eq_of_heq hx
  exact DerivedCategory.TStructure.t.isGE_of_iso ((shriekPullback x.hom).mapIso e.symm) _

/-- The dual of a holonomic module is a holonomic module in degree zero, which vanishes where the
module does and is invariant along the maps along which the module is. -/
private theorem exists_holDual_of_single [IsAlgClosed k]
    {E : SheafOfModules.{u} (differentialOperatorSheaf V.obj)}
    (e : K.obj ≅ (DerivedCategory.singleFunctor _ 0).obj E) (hE : IsHolonomicDModule E) :
    ∃ E', IsHolonomicDModule E' ∧
      (∀ {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] (a p : Z ⟶ V.obj) (m : ℕ)
        [SmoothOfRelativeDimension m a.left] [SmoothOfRelativeDimension m p.left],
          IsInvariantAlong a p E → IsInvariantAlong a p E') ∧
      (∀ W, IsZeroOn E W → IsZeroOn E' W) ∧
      Nonempty (((P.holDual V).obj (op K)).obj ≅ (DerivedCategory.singleFunctor _ 0).obj E') := by
  have : Smooth V.obj.hom := V.property.1
  obtain ⟨E', hE', ⟨d⟩⟩ := exists_isHolonomicDModule_iso_duality hE
  exact ⟨E', hE', fun a p m _ _ h => isInvariantAlong_of_iso_duality a p m m hE hE'.1.1 h d,
    fun W hW => isZeroOn_of_iso_duality hE d hW, ⟨(duality _).mapIso e.symm.op ≪≫ d⟩⟩

end SmoothVariety

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (B : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {M N : ℕ}
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k)
  (hY : smoothSeparated k (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k))
  {K : Hol.{w} (⟨ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k, hY⟩ : SmoothVariety k)}
  {E : SheafOfModules.{u} (differentialOperatorSheaf
    (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k))}
  (e : K.obj ≅ (DerivedCategory.singleFunctor _ 0).obj E)
  (hinv : IsInvariantAlong (prod.map (ρ.ambientAction M) (ρ.ambientAction N))
    (prod.map (ρ.ambientProjection M (JetAlgebra k H (2 * M)))
      (ρ.ambientProjection N (JetAlgebra k H (2 * N)))) E)

include hG e hinv in
/-- **The costalks at pairs of loops** of a module on pairs invariant under jets are in degrees at
least `⟨2ρ, l⟩ + ⟨2ρ, m⟩`. -/
theorem isGE_holPull_pair
    (x : point ⟶ (⟨ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k, hY⟩ : SmoothVariety k))
    {l m : X →+ ℤ} {g h : LoopGroup k H k} (hl : B.IsDominant l) (hm : B.IsDominant m)
    (hg : ρ.IsBounded M g) (hh : ρ.IsBounded N h)
    (hgl : loopQuotientPoint k H (CommAlgCat.of k k) g ∈ B.arcOrbit l)
    (hhm : loopQuotientPoint k H (CommAlgCat.of k k) h ∈ B.arcOrbit m)
    (hx : pointImage x = (prod.lift (ρ.loopPoint M g) (ρ.loopPoint N h)).left.base
      (IsLocalRing.closedPoint k)) :
    ((P.holPull x).obj K).obj.IsGE (l B.twoRho + m B.twoRho) := by
  have : Smooth (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k).hom := hY.1
  have : Smooth (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom := (point (k := k)).property.1
  have : QuasiCompact (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom := (point (k := k)).property.2.2
  let x' : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶
      ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k := x.hom
  have hx' : x'.left (IsLocalRing.closedPoint k) =
      (prod.lift (ρ.loopPoint M g) (ρ.loopPoint N h)).left (IsLocalRing.closedPoint k) :=
    (congrArg x'.left (Subsingleton.elim (α := PrimeSpectrum k) _ _)).trans hx
  have h₁ : (x' ≫ prod.fst).left (IsLocalRing.closedPoint k) ∈ ρ.schubertCell B M l := by
    change (prod.fst : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left (x'.left _) ∈ _
    rw [hx']
    change (prod.lift (ρ.loopPoint M g) (ρ.loopPoint N h) ≫ prod.fst).left _ ∈ _
    rw [prod.lift_fst]
    exact ((ρ.schubertCell_inter_closedPoints hG B hl).superset ⟨g, ⟨hg, hgl⟩, rfl⟩).1
  have h₂ : (x' ≫ prod.snd).left (IsLocalRing.closedPoint k) ∈ ρ.schubertCell B N m := by
    change (prod.snd : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left (x'.left _) ∈ _
    rw [hx']
    change (prod.lift (ρ.loopPoint M g) (ρ.loopPoint N h) ≫ prod.snd).left _ ∈ _
    rw [prod.lift_snd]
    exact ((ρ.schubertCell_inter_closedPoints hG B hm).superset ⟨h, ⟨hh, hhm⟩, rfl⟩).1
  obtain ⟨δ, ε, hδ, hε, hge⟩ := exists_isGE_costalk_pair ρ hG B hinv hl hm x' h₁ h₂
  rw [hδ, hε] at hge
  exact isGE_holPull_of_single P e x hge rfl rfl HEq.rfl HEq.rfl

include hG e hinv in
/-- **The dual of a holonomic module on pairs invariant under jets** is one, in degree zero, and
vanishes where the module does. -/
theorem exists_holDual_pair (hE : IsHolonomicDModule E) :
    ∃ E', IsHolonomicDModule E' ∧
      IsInvariantAlong (prod.map (ρ.ambientAction M) (ρ.ambientAction N))
        (prod.map (ρ.ambientProjection M (JetAlgebra k H (2 * M)))
          (ρ.ambientProjection N (JetAlgebra k H (2 * N)))) E' ∧
      (∀ W, IsZeroOn E W → IsZeroOn E' W) ∧
      Nonempty (((P.holDual _).obj (op K)).obj ≅ (DerivedCategory.singleFunctor _ 0).obj E') := by
  have : Smooth (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k).hom := hY.1
  have := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨m, ham, hpm⟩ := exists_smoothOfRelativeDimension_ambientAction ρ M
  obtain ⟨n, han, hpn⟩ := exists_smoothOfRelativeDimension_ambientAction ρ N
  have := smoothOfRelativeDimension_prod_map (ρ.ambientAction M) (ρ.ambientAction N) m n
  have := smoothOfRelativeDimension_prod_map (ρ.ambientProjection M (JetAlgebra k H (2 * M)))
    (ρ.ambientProjection N (JetAlgebra k H (2 * N))) m n
  have : Smooth (familySource ρ (JetAlgebra k H (2 * M)) M ⨯
      familySource ρ (JetAlgebra k H (2 * N)) N).hom := by
    rw [← Over.w (prod.map (ρ.ambientAction M) (ρ.ambientAction N))]
    have := SmoothOfRelativeDimension.smooth (m + n)
      (prod.map (ρ.ambientAction M) (ρ.ambientAction N)).left
    infer_instance
  obtain ⟨E', hE', hi, hz, hd⟩ := exists_holDual_of_single P e hE
  exact ⟨E', hE', hi _ _ (m + n) hinv, hz, hd⟩

end LanglandsSatake

end
