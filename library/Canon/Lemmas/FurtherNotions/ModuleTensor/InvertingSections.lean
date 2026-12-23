import Canon.Lemmas.InfinityCat.CatTransfer.Localization
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.CoCartesianSectionsComparison
import Canon.Lemmas.InfinityCat.RelativeNerveConeAdjoint
import Canon.Lemmas.FurtherNotions.ModuleTensor.SectionsAlong
import Canon.Lemmas.SatakeTheory.PowerFamily.Basic

/-!
# Functors that invert Cartesian edges are coCartesian sections

Let `t : T ⟶ S` be a Cartesian fibration and `E` a quasicategory.  The functors from the fibres of
`t` to `E` form a coCartesian fibration over `S`.  Its coCartesian sections over a map to `S` are
the functors to `E` from the pullback of `t` that invert Cartesian edges.

See more: Lurie, *Higher topos theory*, Corollary 3.2.2.13.

## Main results

* `FurtherNotions.InvertingSections.isTransport_of_isCoCartesianEdge`: coCartesian edges of sections.
* `FurtherNotions.InvertingSections.exists_iso`: coCartesian sections as inverting functors.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open MonoidalClosed (pre curry uncurry)

namespace FurtherNotions.InvertingSections

open SatakeTheory SatakeTheory.SectionFamily SectionsAlong

section Transport

variable {S T E : SSet.{u}} {t : T ⟶ S} {p : E ⟶ T}

/-- A coCartesian edge of the family of sections along a Cartesian fibration sends Cartesian edges
to coCartesian ones. -/
theorem isTransport_of_isCoCartesianEdge [Quasicategory S] [Quasicategory T]
    (ht : InfinityCat.IsCartesianFibration t) (hp : IsCoCartesianFibration p)
    {e : (sectionFamily t p) _⦋1⦌} (he : IsCoCartesianEdge (proj t p) e) : IsTransport e := by
  intro y h hy
  have := ht.1
  obtain ⟨w, hw₁, hw₂, hw⟩ := exists_isTransport
    (isCoCartesianFibration_op_of_isCartesianFibration ht) hp ((sectionFamily t p).δ 1 e)
    ((proj t p).app _ e) (δ_naturality_apply _ 1 _).symm
  let c : Δ[1] ⟶ S := SSet.yonedaEquiv.symm ((proj t p).app _ e)
  let a : Δ[1] ⟶ T := SSet.yonedaEquiv.symm y
  have hac : a ≫ t = c := SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, h, Equiv.apply_symm_apply])
  have sq := IsPullback.of_hasPullback (proj t p) c
  have hF : pullback.fst (proj t p) c ≫ proj t p = (pullback.snd (proj t p) c ≫ a) ≫ t := by
    rw [Category.assoc, hac, sq.w]
  let o : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  have ho : c.app _ o = (proj t p).app _ e := SSet.yonedaEquiv.apply_symm_apply _
  have hoa : a.app _ o = y := SSet.yonedaEquiv.apply_symm_apply _
  obtain ⟨e', he₁, he₂⟩ := exists_app_of_isPullback sq e o ho.symm
  obtain ⟨w', hw₁', hw₂'⟩ := exists_app_of_isPullback sq w o (hw₂.trans ho.symm)
  have hval : ∀ {z : (pullback (proj t p) c) _⦋1⦌} {x : (sectionFamily t p) _⦋1⦌}
      (_ : (pullback.fst (proj t p) c).app _ z = x) (_ : (pullback.snd (proj t p) c).app _ z = o)
      (hh : t.app _ y = (proj t p).app _ x),
      (valueMap (pullback.fst (proj t p) c) (pullback.snd (proj t p) c ≫ a) hF).app _ z =
        eval x y hh := fun {z} _ hx hz hh =>
    eval_congr hx ((congrArg (a.app _) hz).trans hoa) (app_eq_of_comp_eq hF z) hh
  rw [← hval he₁ he₂ h]
  refine isCoCartesianEdge_app_of_same_source (b := a) (valueMap_comp _ _ hF)
    ((isCoCartesianFibration_proj ht hp).of_isPullback sq) hp (w := w')
    (.of_isPullback sq (he₁.symm ▸ he)) (.of_isPullback sq (hw₁'.symm ▸
      hw.isCoCartesianEdge (isCoCartesianFibration_op_of_isCartesianFibration ht) hp.1)) ?_
    (hw₂'.trans he₂.symm) ?_
  · refine app_ext_of_isPullback sq ?_ ?_
    · rw [δ_naturality_apply, δ_naturality_apply, he₁, hw₁', hw₁]
    · rw [δ_naturality_apply, δ_naturality_apply, he₂, hw₂']
  · rw [hval hw₁' hw₂' (h.trans hw₂.symm)]
    exact hw y _ hy

end Transport

/-- Maps to the family of sections over the same map with the same values are equal. -/
theorem hom_ext_eval {S T E M : SSet.{u}} {t : T ⟶ S} {p : E ⟶ T} {f f' : M ⟶ sectionFamily t p}
    (h : f ≫ proj t p = f' ≫ proj t p)
    (h' : ∀ {n} (z : M.obj n) (y : T.obj n) (hy) (hy'),
      eval (f.app n z) y hy = eval (f'.app n z) y hy') : f = f' := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine ext_eval (ConcreteCategory.congr_hom (NatTrans.congr_app h n) z) fun {k} γ y hy hy' => ?_
  have e := NatTrans.naturality_apply f γ z
  have e' := NatTrans.naturality_apply f' γ z
  exact (eval_congr e.symm rfl hy (e ▸ hy)).trans ((h' (M.map γ z) y (e ▸ hy) (e' ▸ hy')).trans
    (eval_congr e' rfl _ _))

section Values

variable {S T T' K L E : SSet.{u}} {t : T ⟶ S} {j : K ⟶ S} {u : T' ⟶ T} {v : T' ⟶ K}

/-- The family of a map to coCartesian sections lies over the base. -/
theorem family_comp (w : u ≫ t = v ≫ j)
    (h : L ⟶ (coCartesianSections (proj t (snd E T)) (fst K Δ[0] ≫ j) : SSet.{u})) :
    (v ▷ L ≫ uncurry (h ≫ (coCartesianSections _ _).ι ≫ fst _ _)) ≫ proj t (snd E T) =
      (fst T' L ≫ u) ≫ t := by
  rw [Category.assoc, uncurry_coCartesianSections_comp, whiskerLeft_fst_assoc,
    whiskerRight_fst_assoc, Category.assoc, w]

/-- The functor of two variables given by a map to coCartesian sections. -/
noncomputable def functorOf (w : u ≫ t = v ≫ j)
    (h : L ⟶ (coCartesianSections (proj t (snd E T)) (fst K Δ[0] ≫ j) : SSet.{u})) :
    T' ⊗ L ⟶ E :=
  valueMap _ _ (family_comp w h) ≫ fst E T

/-- The functor of a restricted map. -/
theorem functorOf_comp (w : u ≫ t = v ≫ j) {L' : SSet.{u}} (a : L' ⟶ L)
    (h : L ⟶ (coCartesianSections (proj t (snd E T)) (fst K Δ[0] ≫ j) : SSet.{u})) :
    functorOf w (a ≫ h) = T' ◁ a ≫ functorOf w h := by
  have e : v ▷ L' ≫ uncurry ((a ≫ h) ≫ (coCartesianSections _ _).ι ≫ fst _ _) =
      T' ◁ a ≫ v ▷ L ≫ uncurry (h ≫ (coCartesianSections _ _).ι ≫ fst _ _) := by
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, whisker_exchange_assoc]
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => congrArg Prod.fst ?_
  exact eval_congr (congrArg (fun f => f.app n z) e) rfl (app_eq_of_comp_eq (family_comp w _) z)
    (app_eq_of_comp_eq (family_comp w h) ((T' ◁ a).app n z))

/-- Maps to coCartesian sections with the same functor are equal. -/
theorem eq_of_functorOf_eq (sq : IsPullback u v t j)
    {h h' : L ⟶ (coCartesianSections (proj t (snd E T)) (fst K Δ[0] ≫ j) : SSet.{u})}
    (e : functorOf sq.w h = functorOf sq.w h') : h = h' := by
  refine coCartesianSections_hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine hom_ext_eval ?_ fun {n} z y hy hy' => ?_
  · rw [uncurry_coCartesianSections_comp, uncurry_coCartesianSections_comp,
      whiskerLeft_fst_assoc, whiskerLeft_fst_assoc]
  have hb : (proj t (snd E T)).app n ((uncurry (h ≫ (coCartesianSections _ _).ι ≫
      fst _ _)).app n z) = j.app n z.1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (uncurry_coCartesianSections_comp h) n) z
  obtain ⟨x, hx, hx'⟩ := exists_app_of_isPullback sq y z.1 (hy.trans hb)
  have h₀ := ConcreteCategory.congr_hom (NatTrans.congr_app e n)
    ((x, z.2) : (T' ⊗ L : SSet.{u}).obj n)
  have hz : ∀ f : K ⊗ L ⟶ sectionFamily t (snd E T), (v ▷ L ≫ f).app n (x, z.2) = f.app n z :=
    fun f => congrArg (f.app n) (Prod.ext hx' rfl)
  have hv : ∀ h, t.app n (u.app n x) = _ := fun h =>
    app_eq_of_comp_eq (family_comp (E := E) (L := L) sq.w h) (x, z.2)
  refine Prod.ext ?_ ((app_eval _ _ hy).trans (app_eval _ _ hy').symm)
  exact (congrArg Prod.fst (eval_congr (hz _).symm hx.symm hy (hv h))).trans
    (h₀.trans (congrArg Prod.fst (eval_congr (hz _) hx (hv h') hy')))

variable [Quasicategory S] [Quasicategory T] [Quasicategory E]

/-- The functors of a map to coCartesian sections invert Cartesian edges. -/
theorem isInvertibleEdge_functorOf (ht : InfinityCat.IsCartesianFibration t) (w : u ≫ t = v ≫ j)
    (h : L ⟶ (coCartesianSections (proj t (snd E T)) (fst K Δ[0] ≫ j) : SSet.{u}))
    {x : T' _⦋1⦌} (hx : IsCoCartesianEdge (opFunctor.map t) (opObjEquiv.symm (u.app _ x)))
    (l : L _⦋0⦌) : E.IsInvertibleEdge ((functorOf w h).app _ (x, L.σ 0 l)) :=
  isInvertibleEdge_fst_of_isCoCartesianEdge (isTransport_of_isCoCartesianEdge ht
    (isCoCartesianFibration_snd E T)
    (isCoCartesianEdge_uncurry_coCartesianSections h (v.app _ x) l) (u.app _ x)
    (app_eq_of_comp_eq (family_comp w h) (x, L.σ 0 l)) hx)

/-- A family of functors that invert Cartesian edges is that of a map to coCartesian sections. -/
theorem exists_functorOf_eq (ht : InfinityCat.IsCartesianFibration t) (sq : IsPullback u v t j)
    (m : T' ⊗ L ⟶ E)
    (hm : ∀ (x : T' _⦋1⦌) (l : L _⦋0⦌),
      IsCoCartesianEdge (opFunctor.map t) (opObjEquiv.symm (u.app _ x)) →
        E.IsInvertibleEdge (m.app _ (x, L.σ 0 l))) :
    ∃ h : L ⟶ (coCartesianSections (proj t (snd E T)) (fst K Δ[0] ≫ j) : SSet.{u}),
      functorOf sq.w h = m := by
  let P := matchedPairs (fst K L ≫ j) t
  have hP : (P.ι ≫ snd _ _) ≫ t = (P.ι ≫ fst _ _ ≫ fst _ _) ≫ j :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.symm
  let g : (P : SSet.{u}) ⟶ E ⊗ T := CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (sq.lift _ _ hP) (P.ι ≫ fst _ _ ≫ snd _ _) ≫ m) (P.ι ≫ snd _ _)
  have hg : g ≫ snd E T = P.ι ≫ snd _ _ := lift_snd _ _
  have hlift : ∀ {n} (x : T'.obj n) (l : L.obj n) (hxl),
      (sq.lift _ _ hP).app n ⟨((v.app n x, l), u.app n x), hxl⟩ = x := fun {n} x l hxl =>
    app_ext_of_isPullback sq
      (ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_fst _ _ hP) n) _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_snd _ _ hP) n) _)
  obtain ⟨h, hh, -⟩ := exists_hom_coCartesianSections (q := proj t (snd E T))
    (g := fst K Δ[0] ≫ j) (SectionFamily.lift g hg) (stdSimplex.isTerminalObj₀.from L)
    (by rw [lift_proj, whiskerLeft_fst_assoc]) fun e y =>
      IsTransport.isCoCartesianEdge (isCoCartesianFibration_op_of_isCartesianFibration ht)
        (isCoCartesianFibration_snd E T).1 fun z hz hcz => by
          rw [eval_lift (g := g) (hg := hg) (e, L.σ 0 y) z hz hz.symm]
          refine isCoCartesianEdge_snd_of_invertible (hm _ y ?_)
          have := ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_fst _ _ hP) _)
            (⟨((e, L.σ 0 y), z), hz.symm⟩ : (P : SSet.{u}) _⦋1⦌)
          exact (congrArg (fun a => IsCoCartesianEdge (opFunctor.map t)
            (opObjEquiv.symm a)) this).mpr hcz
  refine ⟨h, SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_⟩
  have hz : t.app n (u.app n z.1) = j.app n (v.app n z.1) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w n) z.1
  refine (congrArg Prod.fst ((eval_congr (congrArg (fun f => (v ▷ L ≫ f).app n z) hh) rfl _
    hz).trans (eval_lift (g := g) (hg := hg) (v.app n z.1, z.2) (u.app n z.1) hz hz.symm))).trans ?_
  exact congrArg (m.app n) (Prod.ext (hlift z.1 z.2 hz.symm) rfl)

/-- **Functors that invert Cartesian edges are coCartesian sections.** -/
theorem exists_iso (ht : InfinityCat.IsCartesianFibration t) (sq : IsPullback u v t j) :
    ∃ Θ : (coCartesianSections (proj t (snd E T)) (fst K Δ[0] ≫ j) : SSet.{u}) ≅
        (InfinityCat.fullSubcomplex ((ihom T').obj E) (invertingFunctors
          {x | IsCoCartesianEdge (opFunctor.map t) (opObjEquiv.symm (u.app _ x))} E) : SSet.{u}),
      Θ.hom ≫ (InfinityCat.fullSubcomplex _ _).ι = curry (functorOf sq.w (𝟙 _)) := by
  let F := InfinityCat.fullSubcomplex ((ihom T').obj E) (invertingFunctors
    {x | IsCoCartesianEdge (opFunctor.map t) (opObjEquiv.symm (u.app _ x))} E)
  let Z := coCartesianSections (proj t (snd E T)) (fst K Δ[0] ≫ j)
  have hle : Subcomplex.range (curry (functorOf sq.w (𝟙 (Z : SSet.{u})))) ≤ F :=
    range_le_fullSubcomplex _ fun l => by
      rw [CatTransfer.mem_invertingFunctors_iff]
      intro x hx
      rw [InvertsEdge, isInvertibleEdge_iff_edge, homVertexEquiv_symm_app_eq_lift_comp_uncurry,
        MonoidalClosed.uncurry_curry]
      change E.IsInvertibleEdge ((functorOf sq.w _).app _ ((lift (𝟙 T') (SSet.const l)).app _ x))
      rw [lift_id_const_app_one]
      exact isInvertibleEdge_functorOf ht sq.w _ hx l
  obtain ⟨b, hb⟩ := exists_functorOf_eq ht sq (uncurry F.ι) fun x l hx => by
    have h := (CatTransfer.mem_invertingFunctors_iff _ _).1
      ((vertex_mem_fullSubcomplex_iff _).1 l.2) x hx
    have e := homVertexEquiv_symm_app_eq_lift_comp_uncurry F.ι l
    rw [InvertsEdge, isInvertibleEdge_iff_edge] at h
    rw [← lift_id_const_app_one]
    exact (congrArg (fun f => E.IsInvertibleEdge (f.app _ x)) e).mp h
  have key : b ≫ Subcomplex.lift _ hle = 𝟙 _ := by
    rw [← cancel_mono F.ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, ← functorOf_comp,
      Category.comp_id, hb]
  refine ⟨⟨Subcomplex.lift _ hle, b, eq_of_functorOf_eq sq ?_, key⟩, Subcomplex.lift_ι _ hle⟩
  rw [functorOf_comp, hb, ← MonoidalClosed.uncurry_natural_left, Subcomplex.lift_ι,
    MonoidalClosed.uncurry_curry]

end Values

end FurtherNotions.InvertingSections
