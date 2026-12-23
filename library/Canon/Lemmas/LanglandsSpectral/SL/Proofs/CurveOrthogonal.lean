import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.OpenGlue
import Canon.Lemmas.DerivedGeometry.BaseChange.Proofs.LocallyProduct
import Canon.Lemmas.DerivedGeometry.IndProper.BaseChange
import Canon.Lemmas.DerivedGeometry.IndProper.ProductRestrictedPoints
import Canon.Lemmas.DerivedGeometry.IndProper.ProperScheme
import Canon.Lemmas.DerivedGeometry.SchemeChartPoints
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductBaseChange
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ConnectiveOrthogonal
import Canon.Lemmas.LanglandsSpectral.SL.UnionVanishing

/-!
# Orthogonality to connective sheaves glues over a curve

Let `U` be a prestack and `M` a sheaf on it.  If the pullbacks of `M` to the products with the de
Rham prestacks of all intersections of a finite open cover of a scheme receive only zero maps from
connective sheaves, so does the pullback to the product with the de Rham prestack of the scheme.
Hence, for `U` with a strongly initial dg point, the target of a universal arrow from a connective
sheaf to a pullback from `U` is connective as soon as pullback to the charts keeps this
orthogonality.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.3, 1.5.

## Main results

* `LanglandsSpectral.isOrthogonalToConnective_sheafPullback_fst_of_cover`;
* `LanglandsSpectral.connectiveHo_of_isUniversalArrowTo_pullback`.
-/

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- The points in an open. -/
abbrev pointsIn (V : X.left.Opens) :
    Subfunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X) :=
  Subfunctor.range ((Scheme.schemePoints (CommRingCat.of k)).map (openι V))

/-- The points in an open are those with image in it. -/
theorem mem_pointsIn_iff {V : X.left.Opens} {R : CommAlgCat.{u} k}
    {p : ((Scheme.schemePoints (CommRingCat.of k)).obj X).obj R} :
    p ∈ (pointsIn V).obj R ↔ Set.range p.left ⊆ (V : Set X.left) := by
  constructor
  · rintro ⟨q, rfl⟩ _ ⟨x, rfl⟩
    exact (q.left x).2
  · exact fun h => (openOver_lift V p h).exists

/-- The points in a finite intersection of opens are the points in each. -/
theorem inf_pointsIn {ι : Type v} (U : ι → X.left.Opens) (t : Finset ι) :
    (t.inf fun a => pointsIn (U a)) = pointsIn (t.inf U) := by
  induction t using Finset.cons_induction with
  | empty =>
    refine Subfunctor.ext (funext fun R => Set.ext fun p => ?_)
    rw [mem_pointsIn_iff, Finset.inf_empty, Finset.inf_empty]
    simp
  | cons a t ha ih =>
    rw [Finset.inf_cons, Finset.inf_cons, ih]
    refine Subfunctor.ext (funext fun R => Set.ext fun p => ?_)
    change p ∈ (pointsIn (U a)).obj R ∧ p ∈ (pointsIn (t.inf U)).obj R ↔ _
    rw [mem_pointsIn_iff, mem_pointsIn_iff, mem_pointsIn_iff, TopologicalSpace.Opens.coe_inf,
      Set.subset_inter_iff]

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- A product is the fibre product by paths over the point, with the projections. -/
theorem exists_iso_prod_fibreProduct_snd (U : Prestack k) {D D' : Prestack k} (e : D' ≅ D)
    (f : D ⟶ Prestack.point k) :
    ∃ c : Prestack.prod U D' ⟶ fibreProduct f (Prestack.toPoint U), IsIso c ∧
      c ≫ fibreProduct.snd f (Prestack.toPoint U) = prod.fst U D' := by
  let c := fibreProduct.lift (f := f) (g := Prestack.toPoint U) (prod.snd U D' ≫ e.hom)
    (prod.fst U D') (Prestack.toPoint_ext _ _)
  let c' := prod.lift (fibreProduct.snd f (Prestack.toPoint U))
    (fibreProduct.fst f (Prestack.toPoint U) ≫ e.inv)
  have h₁ : c' ≫ prod.fst U D' = fibreProduct.snd f (Prestack.toPoint U) :=
    Prestack.prod.lift_fst _ _
  have h₂ : c' ≫ prod.snd U D' = fibreProduct.fst f (Prestack.toPoint U) ≫ e.inv :=
    Prestack.prod.lift_snd _ _
  refine ⟨c, ⟨c', ?_, ?_⟩, fibreProduct.lift_snd _ _ _⟩
  · refine Prestack.prod.hom_ext ?_ ?_
    · rw [Category.assoc, h₁, fibreProduct.lift_snd, Category.id_comp]
    · rw [Category.assoc, h₂, fibreProduct.lift_fst_assoc, Category.assoc, e.hom_inv_id,
        Category.comp_id, Category.id_comp]
  · refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      ((isPullback_fibreProduct_point f (Prestack.toPoint U)).hom_ext ?_ ?_))
    · refine congrArg (fun m : fibreProduct f (Prestack.toPoint U) ⟶ D => Hom.points m)
        (?_ : (c' ≫ c) ≫ fibreProduct.fst f _ = 𝟙 _ ≫ fibreProduct.fst f _)
      rw [Category.assoc, fibreProduct.lift_fst, reassoc_of% h₂, e.inv_hom_id, Category.comp_id,
        Category.id_comp]
    · refine congrArg (fun m : fibreProduct f (Prestack.toPoint U) ⟶ U => Hom.points m)
        (?_ : (c' ≫ c) ≫ fibreProduct.snd f _ = 𝟙 _ ≫ fibreProduct.snd f _)
      rw [Category.assoc, fibreProduct.lift_snd, h₁, Category.id_comp]

/-- Pullback along a composite, on a sheaf. -/
private theorem sheafPullback_obj_obj {S T R : Prestack k} {f : R ⟶ T} {g : T ⟶ S} {h : R ⟶ S}
    (e : f ≫ g = h) (M : qcohHo.obj (op S)) :
    (sheafPullback f).obj ((sheafPullback g).obj M) = (sheafPullback h).obj M := by
  subst e
  exact (Functor.congr_obj (sheafPullback_comp f g) M).symm

/-- **Orthogonality to connective sheaves on the product with the de Rham prestack of a scheme is
tested on the intersections of a finite open cover.** -/
theorem isOrthogonalToConnective_sheafPullback_fst_of_cover
    {X : Over (Spec (CommRingCat.of k))} {S : Prestack k} {ι : Type v} [Fintype ι] [Nonempty ι]
    (V : ι → X.left.Opens) (hV : ∀ x, ∃ a, x ∈ V a) {M : qcohHo.obj (op S)}
    (h : ∀ t : Finset ι, t.Nonempty → IsOrthogonalToConnective
      ((sheafPullback (prod.fst S ((schemeDeRham k).obj (openOver (t.inf V))))).obj M)) :
    IsOrthogonalToConnective ((sheafPullback (prod.fst S ((schemeDeRham k).obj X))).obj M) := by
  intro N hN
  obtain ⟨hshift, _, _, _, _, _, _, htri, -, -, hψ⟩ := exists_triangulated_qcohHo (k := k)
  let F : CommAlgCat.{u} k ⥤ Type u := (Scheme.schemePoints (CommRingCat.of k)).obj X
  let g := Prestack.toPoint (deRhamOfFunctor.obj F)
  let t₀ := Prestack.toPoint S
  obtain ⟨c, hc, hcs⟩ :=
    exists_iso_prod_fibreProduct_snd S (Iso.refl (deRhamOfFunctor.obj F)) g
  let M' := (sheafPullback (fibreProduct.snd g t₀)).obj M
  let N' := (sheafPullback (inv c)).obj N
  have : Subsingleton (N' ⟶ M') := by
    refine subsingleton_hom_of_cover (g := g) (t := t₀) (isEquivalence_toAnimated k)
      (P := fun a => pointsIn (V a)) (fun R _ x => ?_) fun t ht n => ?_
    · have : ∀ a, IsOpenImmersion (openι (V a)).left := fun a =>
        inferInstanceAs (IsOpenImmersion (V a).ι)
      obtain ⟨W, hW, hW'⟩ := Scheme.exists_opens_range_schemePoints (fun a => openι (V a))
        (fun x => (hV x).imp fun a ha => ⟨⟨x, ha⟩, rfl⟩) R x
      exact ⟨W, hW, fun a _ f _ => hW' a f⟩
    rw [inf_pointsIn]
    let j := (Scheme.schemePoints (CommRingCat.of k)).map (openι (t.inf V))
    have : ∀ R, Mono (j.app R) := fun R => (mono_iff_injective _).2 fun _ _ => openι_cancel
    have : Mono j := NatTrans.mono_of_mono_app j
    obtain ⟨c', hc', hcs'⟩ := exists_iso_prod_fibreProduct_snd S
      (deRhamOfFunctor.mapIso (asIso (Subfunctor.toRange j)))
      (deRhamOfFunctor.map (pointsIn (t.inf V)).ι ≫ g)
    let r := fibreProduct.mapLeft (g := t₀) (f := deRhamOfFunctor.map (pointsIn (t.inf V)).ι ≫ g)
      (deRhamOfFunctor.map (pointsIn (t.inf V)).ι) rfl
    have hM : (sheafPullback c').obj ((sheafPullback r).obj M') =
        (sheafPullback (prod.fst S ((schemeDeRham k).obj (openOver (t.inf V))))).obj M :=
      (congrArg _ (sheafPullback_obj_obj (fibreProduct.mapLeft_snd _ _) M)).trans
        (sheafPullback_obj_obj hcs' M)
    have hN' : connectiveHo _ ((sheafPullback c').obj ((sheafPullback r).obj (N'⟦(n : ℤ)⟧))) := by
      refine connectiveHo_pullback _ (connectiveHo_pullback _ fun y a m hm => ?_)
      let : HasShift (hoFunctor.obj (QCoh (fibreProduct g t₀) : SSet.{u + 1})) ℤ := hshift _
      obtain ⟨ψ, -⟩ := hψ (fibreProduct g t₀)
      exact (homologyVanishes_valueTuple_shift_iff ψ N' y n m).2
        (fun a' => connectiveHo_pullback _ hN y a' (m - n) (by omega)) a
    have : Subsingleton ((sheafPullback c').obj ((sheafPullback r).obj (N'⟦(n : ℤ)⟧)) ⟶
        (sheafPullback c').obj ((sheafPullback r).obj M')) :=
      @Equiv.subsingleton _ _ ((Iso.refl _).homCongr (eqToIso hM)) (h t ht _ hN')
    have : (sheafPullback c').IsEquivalence := isEquivalence_sheafPullback_of_isIso c'
    exact (sheafPullback c').map_injective.subsingleton
  have : (sheafPullback c).IsEquivalence := isEquivalence_sheafPullback_of_isIso c
  have e₁ : (sheafPullback c).obj N' = N := by
    exact Functor.congr_obj ((sheafPullback_comp c (inv c)).symm.trans
      ((congrArg sheafPullback (IsIso.hom_inv_id c)).trans (sheafPullback_id _))) N
  have e₂ : (sheafPullback c).obj M' =
      (sheafPullback (prod.fst S ((schemeDeRham k).obj X))).obj M :=
    sheafPullback_obj_obj hcs M
  have : Subsingleton ((sheafPullback c).obj N' ⟶ (sheafPullback c).obj M') :=
    (sheafPullback c).map_surjective.subsingleton
  exact ((eqToIso e₁).homCongr (eqToIso e₂)).symm.subsingleton

/-- **The target of a universal arrow from a connective sheaf to a pullback is connective** when
pullback keeps orthogonality to connective sheaves. -/
theorem connectiveHo_of_isUniversalArrowTo_pullback {S T : Prestack k} (p : T ⟶ S)
    {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)
    (hp : ∀ M, IsOrthogonalToConnective M → IsOrthogonalToConnective ((sheafPullback p).obj M))
    {N : qcohHo.obj (op T)} (hN : connectiveHo T N) {A : qcohHo.obj (op S)}
    {a : N ⟶ (sheafPullback p).obj A} (ha : (sheafPullback p).IsUniversalArrowTo a) :
    connectiveHo S A :=
  connectiveHo_of_forall_orthogonal hw fun M hM =>
    have := hp M hM N hN
    (ha M).1.subsingleton

end LanglandsSpectral

end
