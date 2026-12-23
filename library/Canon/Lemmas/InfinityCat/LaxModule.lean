import Canon.Lemmas.InfinityCat.OrderedElementsModule

/-!
# A module over a symmetric monoidal infinity-category that is only lax

The identity of the natural numbers is a lax monoidal functor from addition to maximum, since a
maximum is at most the sum.  With addition for the families of the module and maximum for those of
the algebra it gives a map that has all the properties of a module with one object but preservation
of coCartesian edges.

## Main results

* `InfinityCat.LaxModule.toMaxima`: the lax functor.
* `InfinityCat.LaxModule.isIsofibration_lift`, `InfinityCat.LaxModule.segal`: the properties of a
  module.
* `InfinityCat.LaxModule.not_isCoCartesianEdge_map`: it moves a coCartesian edge.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace LaxModule

variable {l m n : FinPtd.{0}}

/-- The sums of a family over the points of a pointed map. -/
def sumMap (f : m ⟶ n) (x : Fin m.card → ℕ) (j : Fin n.card) : ℕ :=
  ∑ i with f i = some j, x i

/-- The maxima of a family over the points of a pointed map. -/
def maxMap (f : m ⟶ n) (x : Fin m.card → ℕ) (j : Fin n.card) : ℕ :=
  ({i | f i = some j} : Finset (Fin m.card)).sup x

/-- The points over `k` of a composite lie over the points over `k` of the second map. -/
theorem filter_comp (f : l ⟶ m) (g : m ⟶ n) (k : Fin n.card) :
    ({i | (f ≫ g) i = some k} : Finset (Fin l.card)) =
      ({j | g j = some k} : Finset (Fin m.card)).biUnion fun j => {i | f i = some j} := by
  ext i
  change i ∈ ({i | (f i).bind g = some k} : Finset (Fin l.card)) ↔ _
  simp only [Finset.mem_filter_univ, Finset.mem_biUnion, Option.bind_eq_some_iff]
  exact ⟨fun ⟨j, hj, hk⟩ => ⟨j, hk, hj⟩, fun ⟨j, hk, hj⟩ => ⟨j, hj, hk⟩⟩

theorem sumMap_id (x : Fin m.card → ℕ) : sumMap (𝟙 m) x = x := funext fun j => by
  change ∑ i with some i = some j, x i = x j
  simp [Finset.filter_eq']

theorem maxMap_id (x : Fin m.card → ℕ) : maxMap (𝟙 m) x = x := funext fun j => by
  change ({i | some i = some j} : Finset _).sup x = x j
  simp [Finset.filter_eq']

theorem sumMap_comp (f : l ⟶ m) (g : m ⟶ n) (x : Fin l.card → ℕ) :
    sumMap (f ≫ g) x = sumMap g (sumMap f x) := funext fun k => by
  rw [sumMap, filter_comp, Finset.sum_biUnion]
  · rfl
  · intro j _ j' _ hne
    exact Finset.disjoint_left.2 fun i hi hi' => hne (Option.some.inj
      (((Finset.mem_filter_univ i).1 hi).symm.trans ((Finset.mem_filter_univ i).1 hi')))

theorem maxMap_comp (f : l ⟶ m) (g : m ⟶ n) (x : Fin l.card → ℕ) :
    maxMap (f ≫ g) x = maxMap g (maxMap f x) := funext fun k => by
  rw [maxMap, filter_comp, Finset.sup_biUnion]
  rfl

theorem monotone_maxMap (f : m ⟶ n) : Monotone (maxMap f) := fun _ _ h _ =>
  Finset.sup_mono_fun fun i _ => h i

/-- A maximum is at most the sum. -/
theorem maxMap_le (f : m ⟶ n) (x : Fin m.card → ℕ) : maxMap f x ≤ sumMap f x := fun _ =>
  Finset.sup_le fun _ hi => Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi

/-- Over an isomorphism of pointed sets maxima and sums agree. -/
theorem maxMap_of_isIso (f : m ⟶ n) [IsIso f] (x : Fin m.card → ℕ) :
    maxMap f x = sumMap f x := by
  refine le_antisymm (maxMap_le f x) ?_
  have h := monotone_maxMap f (maxMap_le (inv f) (sumMap f x))
  rwa [← maxMap_comp, ← sumMap_comp, IsIso.inv_hom_id, IsIso.hom_inv_id, maxMap_id,
    sumMap_id] at h

/-- The families of natural numbers: a pointed map adds the numbers over each point. -/
def sums : FinPtd.{0} ⥤ PartOrd.{0} where
  obj n := PartOrd.of (Fin n.card → ℕ)
  map f := PartOrd.ofHom ⟨sumMap f, fun _ _ h _ => Finset.sum_le_sum fun i _ => h i⟩
  map_id _ := PartOrd.Hom.ext (OrderHom.ext _ _ (funext sumMap_id))
  map_comp f g := PartOrd.Hom.ext (OrderHom.ext _ _ (funext (sumMap_comp f g)))

/-- The families of natural numbers: a pointed map takes the maximum over each point. -/
def maxima : FinPtd.{0} ⥤ PartOrd.{0} where
  obj n := PartOrd.of (Fin n.card → ℕ)
  map f := PartOrd.ofHom ⟨maxMap f, monotone_maxMap f⟩
  map_id _ := PartOrd.Hom.ext (OrderHom.ext _ _ (funext maxMap_id))
  map_comp f g := PartOrd.Hom.ext (OrderHom.ext _ _ (funext (maxMap_comp f g)))

/-- The families over the sets with a marked point, which has one value. -/
abbrev families : MarkedFin.{0} Unit ⥤ PartOrd.{0} :=
  MarkedFin.collapse ⋙ sums

/-- The identity of the natural numbers, as a lax functor of ordered elements. -/
def toMaxima : OrderedElements families ⥤ OrderedElements maxima where
  obj x := ⟨MarkedFin.collapse.obj x.base, x.val⟩
  map f := ⟨MarkedFin.collapse.map f.1, (maxMap_le _ _).trans f.2⟩
  map_id x := Subtype.ext (MarkedFin.collapse.map_id x.base)
  map_comp f g := Subtype.ext (MarkedFin.collapse.map_comp f.1 g.1)

/-- The value of `ρ^i`. -/
theorem maxMap_rho (n : ℕ) (i : Fin n) (x : Fin n → ℕ) :
    maxMap (FinPtd.rho.{0} n i) x (0 : Fin 1) = x i := by
  have : ({k | FinPtd.rho.{0} n i k = some (0 : Fin 1)} : Finset (Fin n)) = {i} := by
    ext k
    change k ∈ ({k | (if k = i then some (0 : Fin 1) else none) = some 0} : Finset (Fin n)) ↔ _
    by_cases h : k = i <;> simp [h]
  exact (congrArg (Finset.sup · x) this).trans Finset.sup_singleton

/-- The natural numbers with maximum are a symmetric monoidal infinity-category. -/
theorem isSymmetricMonoidal_maxima : IsSymmetricMonoidal (nerveMap (OrderedElements.π maxima)) :=
  OrderedElementsModule.isSymmetricMonoidal _
    (fun n a a' h i => (maxMap_rho n i a).symm.le.trans
      ((h i (0 : Fin 1)).trans (maxMap_rho n i a').le))
    fun n y => ⟨fun i => y i (0 : Fin 1), fun i => funext fun j => by
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact maxMap_rho n i _⟩

/-- The lax functor lies over forgetting the marked point. -/
theorem nerveMap_toMaxima_comp : nerveMap toMaxima ≫ nerveMap (OrderedElements.π maxima) =
    nerveMap (OrderedElements.π families) ≫ NMarked.collapse :=
  rfl

/-- The map to the fibre product of the bases is an isofibration. -/
theorem isIsofibration_lift :
    IsIsofibration (pullback.lift (nerveMap toMaxima) (nerveMap (OrderedElements.π families))
        nerveMap_toMaxima_comp :
      _ ⟶ pullback (nerveMap (OrderedElements.π maxima)) NMarked.collapse) := by
  let P := pullback (nerveMap (OrderedElements.π maxima)) (NMarked.collapse.{0} (ι := Unit))
  let pf : P ⟶ nerve (OrderedElements maxima) := pullback.fst _ _
  let ps : P ⟶ NMarked.{0} Unit := pullback.snd _ _
  have : (NMarked.{0} Unit).IsStrictSegal :=
    inferInstanceAs (nerve (MarkedFin.{0} Unit)).IsStrictSegal
  have : Quasicategory (NMarked.{0} Unit) :=
    inferInstanceAs (Quasicategory (nerve (MarkedFin.{0} Unit)))
  have hps : InnerFibration ps :=
    Straightening.innerFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (OrderedElements.isCoCartesianFibration_nerveMap_π maxima).1
  have hQ : Quasicategory P := SSet.quasicategory_of_innerFibration ps
  have hlf : ∀ {Δ} (w), pf.app Δ ((pullback.lift (nerveMap toMaxima)
      (nerveMap (OrderedElements.π families)) nerveMap_toMaxima_comp).app Δ w) =
        (nerveMap toMaxima).app Δ w := fun w =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst (nerveMap toMaxima)
      (nerveMap (OrderedElements.π families)) nerveMap_toMaxima_comp) _) w
  have hls : ∀ {Δ} (w), ps.app Δ ((pullback.lift (nerveMap toMaxima)
      (nerveMap (OrderedElements.π families)) nerveMap_toMaxima_comp).app Δ w) =
        (nerveMap (OrderedElements.π families)).app Δ w := fun w =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd (nerveMap toMaxima)
      (nerveMap (OrderedElements.π families)) nerveMap_toMaxima_comp) _) w
  refine ⟨inferInstance, hQ, ?_, fun x y f hf => ?_⟩
  · rw [innerFibration_iff]
    intro A' B' ι hι
    obtain ⟨i, h0, hn⟩ := hι
    constructor
    intro σ₀ τ sq
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' σ₀ h0 hn
    refine ⟨⟨⟨σ, hσ.symm, ?_⟩⟩⟩
    have hw₁ := congrArg (· ≫ pullback.fst _ _) sq.w
    have hw₂ := congrArg (· ≫ pullback.snd _ _) sq.w
    simp only [Category.assoc] at hw₁
    simp only [Category.assoc] at hw₂
    refine pullback.hom_ext ?_ ?_ <;>
      refine hom_ext_of_subcomplex _ (horn.spineId i h0 hn) rfl ?_
    · simp only [Category.assoc]
      rw [← Category.assoc, ← hσ, hw₁]
    · simp only [Category.assoc]
      rw [← Category.assoc, ← hσ, hw₂]
  · obtain ⟨I⟩ := hf
    obtain ⟨⟨b, a⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
    obtain ⟨b', hY⟩ := nerveEquiv.symm.surjective (ps.app _ y)
    obtain ⟨Z, hZ⟩ := nerveEquiv.symm.surjective (pf.app _ y)
    obtain ⟨φ, hφ⟩ := exists_eq_mk₁ (a := b) (b := b') (f.map ps).edge
      ((f.map ps).src_eq.trans ((hls _).trans (ComposableArrows.ext₀ rfl)))
      ((f.map ps).tgt_eq.trans hY.symm)
    obtain ⟨w, hw⟩ := exists_eq_mk₁ (a := toMaxima.obj ⟨b, a⟩) (b := Z) (f.map pf).edge
      ((f.map pf).src_eq.trans ((hlf _).trans (ComposableArrows.ext₀ rfl)))
      ((f.map pf).tgt_eq.trans hZ.symm)
    have hφi : IsIso φ := SSet.isIso_of_isInvertibleEdge_nerve_mk₁ φ ⟨(I.map ps).ofEq hφ⟩
    have hwi : IsIso w := SSet.isIso_of_isInvertibleEdge_nerve_mk₁ w ⟨(I.map pf).ofEq hw⟩
    let ψ : (⟨b, a⟩ : OrderedElements families) ⟶ ⟨b', families.map φ a⟩ := ⟨φ, le_rfl⟩
    have : IsIso ψ := ⟨⟨⟨inv φ, by
      change families.map (inv φ) (families.map φ a) ≤ a
      rw [OrderedElements.map_map_apply, IsIso.hom_inv_id, families.map_id]
      rfl⟩, Subtype.ext (IsIso.hom_inv_id φ), Subtype.ext (IsIso.inv_hom_id φ)⟩⟩
    obtain ⟨J⟩ := SSet.isInvertibleEdge_nerve_mk₁ ψ
    refine ⟨_, nerve.edgeMk ψ, ⟨J.ofEq rfl⟩, ?_⟩
    have hπ : (nerveMap (OrderedElements.π families)).app (op ⦋1⦌) (ComposableArrows.mk₁ ψ) =
        ps.app _ f.edge :=
      (nerveMap_app_mk₁ _ ψ).trans hφ.symm
    refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_
      ((hls (Δ := op ⦋1⦌) (ComposableArrows.mk₁ ψ)).trans hπ)
    refine (hlf (Δ := op ⦋1⦌) (ComposableArrows.mk₁ ψ)).trans ?_
    refine Eq.trans ?_ hw.symm
    refine (nerveMap_app_mk₁ _ ψ).trans ?_
    have hbase : ComposableArrows.mk₁ ((OrderedElements.π maxima).map w) =
        ComposableArrows.mk₁ (MarkedFin.collapse.map φ) := by
      refine ((nerveMap_app_mk₁ _ w).symm.trans ?_).trans (nerveMap_app_mk₁ _ φ)
      refine Eq.trans ?_ (congrArg (fun a => NMarked.collapse.app (op ⦋1⦌) a) hφ)
      refine (congrArg _ hw.symm).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := nerveMap (OrderedElements.π maxima))
          (g := NMarked.collapse.{0} (ι := Unit))) (op ⦋1⦌)) f.edge
    obtain ⟨zb, zv⟩ := Z
    obtain rfl : MarkedFin.collapse.obj b' = zb :=
      (congrArg (fun s : ComposableArrows FinPtd.{0} 1 => s.obj 1) hbase).symm
    obtain ⟨u, hu⟩ := w
    obtain rfl : u = MarkedFin.collapse.map φ :=
      eq_of_heq (congr_arg_heq (fun s : ComposableArrows FinPtd.{0} 1 => s.hom) hbase)
    obtain rfl : families.map φ a = zv :=
      (maxMap_of_isIso (MarkedFin.collapse.map φ) a).symm.trans
        (OrderedAction.map_eq_of_isIso (⟨_, hu⟩ :
          toMaxima.obj ⟨b, a⟩ ⟶ ⟨MarkedFin.collapse.obj b', zv⟩))
    rfl

/-- A family for the sum, as a family for the maximum and the one value over the empty set. -/
def splitFunctor (n : ℕ) : OrderedElements.Fibre families (MarkedFin.of n) ⥤
    OrderedElements.Fibre maxima (FinPtd.of n) ×
      OrderedElements.Fibre families (MarkedFin.of.{0} 0) :=
  Functor.prod' { obj := fun x => ⟨x.val⟩, map := fun h => ⟨h.down⟩ }
    (OrderedElements.pushFunctor families (OrderedElementsModule.forgetAll.{0} n))

/-- A family for the maximum, as a family for the sum. -/
def backFunctor (n : ℕ) : OrderedElements.Fibre maxima (FinPtd.of n) ×
    OrderedElements.Fibre families (MarkedFin.of.{0} 0) ⥤
      OrderedElements.Fibre families (MarkedFin.of n) where
  obj x := ⟨x.1.val⟩
  map h := ⟨h.1.down⟩

/-- The fibre over `{1, …, n}` is the product of that of the algebra and of the one value. -/
theorem isIso_lift_fibres (n : ℕ)
    (f : (fibre (nerveMap (OrderedElements.π families)) (NMarked.pt n) : SSet.{0}) ⟶
      fibre (nerveMap (OrderedElements.π maxima)) (NFin.pt n))
    (hf : f ≫ (fibre (nerveMap (OrderedElements.π maxima)) (NFin.pt n)).ι =
      (fibre (nerveMap (OrderedElements.π families)) (NMarked.pt n)).ι ≫ nerveMap toMaxima) :
    IsIso (lift f (OrderedElements.pushMap families (OrderedElementsModule.forgetAll.{0} n))) := by
  have : Quiver.IsThin (OrderedElements.Fibre maxima (FinPtd.of n) ×
      OrderedElements.Fibre families (MarkedFin.of.{0} 0)) := fun _ _ =>
    ⟨fun a b => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  have h1 : IsIso (nerveMap (splitFunctor n)) :=
    ⟨nerveMap (backFunctor n),
      nerve_hom_ext_of_isThin fun _ => ComposableArrows.ext₀ (OrderedElements.Fibre.ext rfl),
      nerve_hom_ext_of_isThin fun _ => ComposableArrows.ext₀
        (Prod.ext rfl (OrderedElements.Fibre.ext (funext fun i : Fin 0 => i.elim0)))⟩
  have key : (OrderedElements.fibreIso families (MarkedFin.of n)).hom ≫
      lift f (OrderedElements.pushMap families (OrderedElementsModule.forgetAll.{0} n)) =
      nerveMap (splitFunctor n) ≫ (nerveProdIso _ _).hom ≫
        ((OrderedElements.fibreIso maxima (FinPtd.of n)).hom ⊗ₘ
          (OrderedElements.fibreIso families (MarkedFin.of.{0} 0)).hom) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (cancel_mono (Subcomplex.ι _)).1 ?_
      simp only [Category.assoc]
      refine (congrArg (_ ≫ ·) hf).trans ?_
      rfl
    · simp only [Category.assoc, OrderedElements.pushMap]
      erw [lift_snd, Iso.hom_inv_id_assoc]
      rfl
  have h3 : IsIso ((OrderedElements.fibreIso families (MarkedFin.of n)).hom ≫
      lift f (OrderedElements.pushMap families (OrderedElementsModule.forgetAll.{0} n))) :=
    key ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
      ((tensorIso (OrderedElements.fibreIso maxima (FinPtd.of n))
        (OrderedElements.fibreIso families (MarkedFin.of.{0} 0))).isIso_hom))
  exact @IsIso.of_isIso_comp_left _ _ _ _ _
    (OrderedElements.fibreIso families (MarkedFin.of n)).hom _ inferInstance h3

/-- The sum of two ones is coCartesian, and their maximum is not `2`. -/
theorem not_isCoCartesianEdge_map :
    ∃ e, IsCoCartesianEdge (nerveMap (OrderedElements.π families)) e ∧
      ¬ IsCoCartesianEdge (nerveMap (OrderedElements.π maxima))
        ((nerveMap toMaxima).app _ e) := by
  let g : MarkedFin.of.{0} (ι := Unit) 2 ⟶ MarkedFin.of 1 := fun _ => MarkedPos.elem (0 : Fin 1)
  let a : families.obj (MarkedFin.of 2) := fun _ => (1 : ℕ)
  let k : (⟨MarkedFin.of 2, a⟩ : OrderedElements families) ⟶
      ⟨MarkedFin.of 1, families.map g a⟩ := ⟨g, le_rfl⟩
  refine ⟨ComposableArrows.mk₁ k, (OrderedElements.isCoCartesianEdge_iff _ k).2 rfl, fun h => ?_⟩
  rw [nerveMap_app_mk₁] at h
  have h' := congrFun ((OrderedElements.isCoCartesianEdge_iff _ _).1 h) (0 : Fin 1)
  exact absurd h' (by decide)

end LaxModule

end InfinityCat
