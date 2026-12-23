import Canon.InfinityCat.RelativeTensor
import Canon.Lemmas.InfinityCat.BarPushforward
import Canon.Lemmas.InfinityCat.OrderedMonoidAlgebra
import Mathlib.Computability.Language

/-!
# Colimits of bar constructions that are no relative tensor products

A relative tensor product needs a monoidal infinity-category and a pair of modules, not only a
colimit of an active pushforward of a bar construction. Two witnesses, both in ordered elements:

* in a product of `N(Δᵒᵖ)` with `{false < true}`, which is not monoidal, an algebra has such a
  colimit;
* in the languages with concatenation, a map over the base that is no algebra has such a colimit.

## Main results

* `FoundationalLemmas.RelativeTensor.exists_colimit_bar_not_isDeltaMonoidal`
* `FoundationalLemmas.RelativeTensor.exists_colimit_bar_not_isDeltaAlg`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  Computability

noncomputable section

namespace FoundationalLemmas.RelativeTensor

open InfinityCat InfinityCat.MonoidBar

/-- The point is the colimit of an active pushforward of the bar construction of every map over
the base into ordered elements. -/
theorem exists_isColimitCocone_bar_orderedElements
    (F : (DeltaN.{u} 1)ᵒᵖ ⥤ PartOrd.{u})
    (B : NDelta.cellOver.{u} DeltaN.two ⟶ nerve (OrderedElements F))
    (hB : B ≫ nerveMap (OrderedElements.π F) = NDelta.cellOverProj DeltaN.two) :
    ∃ (x : (deltaUnderlying 1 (nerveMap (OrderedElements.π F)) : SSet.{u}) _⦋0⦌)
      (d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 (nerveMap (OrderedElements.π F)) : SSet.{u}))
      (G : NDelta.{u} 1 ⊗ Δ[1] ⟶ nerve (OrderedElements F))
      (h : NDelta.{u} 1 ⊗ Δ[1] ⟶ (deltaUnderlying 1 (nerveMap (OrderedElements.π F)) : SSet.{u})),
      IsActivePushforward (nerveMap (OrderedElements.π F)) G ∧ ι₀ ≫ G = NDelta.bar ≫ B ∧
        ι₁ ≫ G = d ≫ (deltaUnderlying 1 (nerveMap (OrderedElements.π F))).ι ∧ ι₀ ≫ h = d ∧
          IsColimitCocone h x := by
  obtain ⟨d, G, hG, hG₀, hG₁⟩ :=
    (OrderedElements.isCoCartesianFibration_nerveMap_π F).exists_isActivePushforward_bar B hB
  let e := (OrderedElements.fibreIso F (op (DeltaN.corolla.{u} 1))).symm
  have hiso : ∀ a b : OrderedElements.Fibre F (op (DeltaN.corolla.{u} 1)), (a ≅ b) → a = b :=
    fun a b i => OrderedElements.Fibre.ext (le_antisymm i.hom.down i.inv.down)
  have : Quiver.IsThin (OrderedElements.Fibre F (op (DeltaN.corolla.{u} 1))) :=
    fun _ _ => inferInstance
  let x := d.app (op ⦋0⦌) vertexZero
  have hd : (const x : NDelta.{u} 1 ⟶ _) = d :=
    nerve_hom_ext_of_iso_thin e fun v =>
      (InfinityCat.const_app_vertex _ _).trans (app_eq_of_thin hiso e d vertexZero v)
  refine ⟨x, d, G, fst _ _ ≫ const x, hG, hG₀, hG₁, by rw [ι₀_fst_assoc, hd],
    isColimitCocone_of_thin hiso e _ _ (ι₁_fst_assoc _ _) fun v => ?_⟩
  exact (congrArg (fun φ : NDelta.{u} 1 ⟶ _ => φ.app (op ⦋0⦌) v) (ι₀_fst_assoc _ _)).trans
    (InfinityCat.const_app_vertex _ _)

/-- The constant diagram at the order of two elements. -/
def twoElements : (DeltaN.{u} 1)ᵒᵖ ⥤ PartOrd.{u} :=
  (Functor.const _).obj (PartOrd.of (ULift.{u} Bool))

/-- The product of the base with two ordered elements is not monoidal: over `[0]` its fibre is
not a point. -/
theorem not_isDeltaMonoidal_twoElements :
    ¬ IsDeltaMonoidal 1 (nerveMap (OrderedElements.π twoElements.{u})) := fun h => by
  obtain ⟨Φ, -, -, -, G, ⟨η, η₀, η₁, hη⟩, -⟩ := h.segal (fun _ => ⦋0⦌)
  let b : (DeltaN.{u} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋0⦌)
  let U : SSet.{u} := fibre (nerveMap (OrderedElements.π twoElements.{u})) (nerveEquiv.symm b)
  let v : ULift.{u} Bool → U _⦋0⦌ := fun t =>
    (OrderedElements.fibreIso twoElements b).hom.app (op ⦋0⦌) (nerveEquiv.symm ⟨t⟩)
  have hv : ∀ t, OrderedElements.fibreVal twoElements (v t) = t := fun t =>
    congrArg (fun w => (nerveEquiv w).val)
      (congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm ⟨t⟩))
        (OrderedElements.fibreIso twoElements b).hom_inv_id)
  have key : ∀ w : U _⦋0⦌,
      OrderedElements.fibreVal twoElements ((Pi.lift Φ ≫ G).app (op ⦋0⦌) w) =
        OrderedElements.fibreVal twoElements w := by
    intro w
    obtain ⟨g, -, -, -⟩ := hη w
    have hle : ∀ s : U _⦋1⦌, OrderedElements.fibreVal twoElements (U.δ 1 s) ≤
        OrderedElements.fibreVal twoElements (U.δ 0 s) := fun s => by
      have hs := (ComposableArrows.hom ((OrderedElements.fibreIso twoElements b).inv.app _ s)).down
      rw [OrderedElements.fibreVal, OrderedElements.fibreVal]
      rwa [δ_naturality_apply, δ_naturality_apply]
    have h1 := hle (yonedaEquiv (lift (const w) (𝟙 Δ[1]) ≫ η))
    have h2 := ((congrArg (OrderedElements.fibreVal twoElements) g.src_eq).symm.trans_le
      (hle g.edge)).trans_eq (congrArg (OrderedElements.fibreVal twoElements) g.tgt_eq)
    have e0 := congrArg (OrderedElements.fibreVal twoElements)
      ((δ_one_component η w).trans (congrArg (fun φ => φ.app (op ⦋0⦌) w) η₀))
    have e1 := congrArg (OrderedElements.fibreVal twoElements)
      ((δ_zero_component η w).trans (congrArg (fun φ => φ.app (op ⦋0⦌) w) η₁))
    exact le_antisymm ((e1.symm.trans_le h2).trans_eq e0) ((e0.symm.trans_le h1).trans_eq e1)
  have : IsEmpty (DeltaN.Cell fun _ : Fin 1 => ⦋0⦌) := ⟨fun c => (c 0).elim0⟩
  have same : (Pi.lift Φ).app (op ⦋0⦌) (v ⟨false⟩) = (Pi.lift Φ).app (op ⦋0⦌) (v ⟨true⟩) :=
    yonedaEquiv.symm.injective (Pi.hom_ext _ _ fun c => isEmptyElim c)
  have hbad := (key (v ⟨false⟩)).symm.trans
    ((congrArg (fun z => OrderedElements.fibreVal twoElements (G.app (op ⦋0⦌) z)) same).trans
      (key (v ⟨true⟩)))
  rw [hv, hv] at hbad
  exact Bool.false_ne_true (congrArg ULift.down hbad)

/-- **Monoidality is needed.** A map over the base that is no monoidal infinity-category can
still have an algebra whose bar construction has an active pushforward with a colimit. -/
theorem exists_colimit_bar_not_isDeltaMonoidal :
    ∃ (C : SSet.{u}) (p : C ⟶ NDelta.{u} 1) (B : NDelta.cellOver.{u} DeltaN.two ⟶ C)
      (x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌)
      (d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 p : SSet.{u})) (G : NDelta.{u} 1 ⊗ Δ[1] ⟶ C)
      (h : NDelta.{u} 1 ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{u})),
      ¬ IsDeltaMonoidal 1 p ∧ IsDeltaAlg (NDelta.cellOverProj DeltaN.two) p B ∧
        IsActivePushforward p G ∧ ι₀ ≫ G = NDelta.bar ≫ B ∧
          ι₁ ≫ G = d ≫ (deltaUnderlying 1 p).ι ∧ ι₀ ≫ h = d ∧ IsColimitCocone h x := by
  let P : (DeltaN.CellOver.{u} DeltaN.two)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ :=
    ((DeltaN.cellular.{u} DeltaN.two).ι ⋙ Over.forget (DeltaN.of.{u} DeltaN.two)).op
  let B : NDelta.cellOver.{u} DeltaN.two ⟶ nerve (OrderedElements twoElements.{u}) :=
    nerveMap (OrderedElements.lift twoElements P (fun _ => (⟨false⟩ : ULift.{u} Bool))
      fun _ => le_rfl)
  obtain ⟨x, d, G, h, hG⟩ := exists_isColimitCocone_bar_orderedElements twoElements B rfl
  refine ⟨_, _, B, x, d, G, h, not_isDeltaMonoidal_twoElements, ⟨rfl, fun e _ _ => ?_⟩, hG⟩
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  rw [show B.app (op ⦋1⦌) (ComposableArrows.mk₁ f) = ComposableArrows.mk₁ _ from
    nerveMap_app_mk₁ _ f]
  exact (OrderedElements.isCoCartesianEdge_iff _ _).2 rfl

/-- The places `{0, 1, 2}` are all in the image of a morphism to `[2]`. -/
def AllPlaces (X : DeltaN.CellOver.{u} DeltaN.two) : Prop :=
  Function.Surjective (X.obj.hom 0).toOrderHom

/-- All places are in the image of the source of a morphism over `[2]` when they are in that of
its target. -/
theorem allPlaces_of_hom {X Y : DeltaN.CellOver.{u} DeltaN.two} (f : X ⟶ Y) (h : AllPlaces X) :
    AllPlaces Y := fun i => by
  obtain ⟨j, rfl⟩ := h i
  exact ⟨(f.hom.left 0).toOrderHom j,
    congrArg (fun g : X.obj.left ⟶ DeltaN.of DeltaN.two => (g 0).toOrderHom j) (Over.w f.hom)⟩

variable {M : Type u} [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M] {a : M}

open Classical in
/-- The value `1` on the objects with all places and `a` on the others. -/
def gappedValue (a : M) (X : DeltaN.CellOver.{u} DeltaN.two) : M :=
  if AllPlaces X then 1 else a

omit [MulLeftMono M] [MulRightMono M] in
/-- The gapped value lies between `1` and `a`. -/
theorem one_le_gappedValue (ha : 1 ≤ a) (X : DeltaN.CellOver.{u} DeltaN.two) :
    1 ≤ gappedValue a X := by
  rw [gappedValue]
  split_ifs
  exacts [le_rfl, ha]

/-- A segment product of a constant family is below the constant. -/
theorem segProd_const_le {c : M} (hc : 1 ≤ c) (hcc : c * c ≤ c) {m a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ m) : segProd (fun _ : Fin m => c) a b ≤ c := by
  induction b, hab using Nat.le_induction with
  | base => rwa [segProd_self]
  | succ b hab ih =>
    rw [← segProd_mul _ hab (Nat.le_succ b), segProd_succ _ b (by omega)]
    exact (mul_le_mul' (ih (by omega)) le_rfl).trans hcc

variable (ha : 1 ≤ a) (haa : a * a ≤ a)

/-- The map over the base with the gapped values on all cells. -/
def gappedPair : NDelta.cellOver.{u} DeltaN.two ⟶ nerve (OrderedElements (orderedBarFunctor M)) :=
  nerveMap (OrderedElements.lift (orderedBarFunctor M)
    ((DeltaN.cellular.{u} DeltaN.two).ι ⋙ Over.forget (DeltaN.of.{u} DeltaN.two)).op
    (fun X => fun _ => gappedValue a X.unop) fun {X Y} f j => by
      have key : segProd (fun _ : Fin (X.unop.obj.left.shape 0).len => gappedValue a X.unop)
          ((f.unop.hom.left 0).toOrderHom j.castSucc) ((f.unop.hom.left 0).toOrderHom j.succ) ≤
          gappedValue a X.unop :=
        segProd_const_le (one_le_gappedValue ha _) (by
          rw [gappedValue]
          split_ifs
          exacts [(one_mul _).le, haa])
          (Fin.le_def.1 ((f.unop.hom.left 0).toOrderHom.monotone Fin.castSucc_lt_succ.le))
          (Nat.lt_succ_iff.1 (Fin.is_lt _))
      refine key.trans ?_
      by_cases hX : AllPlaces X.unop
      · exact (if_pos hX).trans_le (one_le_gappedValue ha _)
      · exact ((if_neg hX).trans (if_neg fun hY => hX (allPlaces_of_hom f.unop hY)).symm).le)

/-- The gapped values are no algebra when `a` is not the unit: the cell `{0, 1}` has value `a`,
but it is cut out of `[2]`, whose cells have value `1`. -/
theorem not_isDeltaAlg_gappedPair (ha₁ : a ≠ 1) :
    ¬ IsDeltaAlg (NDelta.cellOverProj DeltaN.two) (orderedBarProj M) (gappedPair ha haa) := by
  rintro ⟨-, halg⟩
  let X : DeltaN.CellOver.{u} DeltaN.two :=
    ⟨Over.mk (𝟙 (DeltaN.of.{u} DeltaN.two)), fun k i => le_rfl⟩
  let Y : DeltaN.CellOver.{u} DeltaN.two :=
    ⟨Over.mk (DeltaN.cellHom.{u} DeltaN.two fun _ => 0), fun k i => by
      fin_cases k; fin_cases i; exact le_rfl⟩
  let f : Y ⟶ X := ObjectProperty.homMk
    (Over.homMk (DeltaN.cellHom.{u} DeltaN.two fun _ => 0) (Category.comp_id _))
  have hco : IsCoCartesianEdge (NDelta.cellOverProj DeltaN.two) (ComposableArrows.mk₁ f.op) := by
    refine (isCoCartesianEdge_nerveMap_mk₁_iff _ _).2 fun z g w hw => ?_
    have hw' : w.unop ≫ f.hom.left = g.unop.hom.left := congrArg Quiver.Hom.unop hw
    have hz : w.unop ≫ Y.obj.hom = z.unop.obj.hom := by
      exact (congrArg (w.unop ≫ ·) (Over.w f.hom).symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ X.obj.hom) hw').trans (Over.w g.unop.hom)))
    refine ⟨(ObjectProperty.homMk (Over.homMk w.unop hz)).op, ⟨rfl, ?_⟩, fun h hh => ?_⟩
    · apply Quiver.Hom.unop_inj
      ext
      exact hw'
    · apply Quiver.Hom.unop_inj
      ext
      exact congrArg Quiver.Hom.unop hh.1
  have hin : NDelta.IsInertEdge
      ((NDelta.cellOverProj DeltaN.two).app _ (ComposableArrows.mk₁ f.op)) := by
    intro k i
    fin_cases k
    fin_cases i <;> rfl
  have h := halg _ hco hin
  rw [show (gappedPair ha haa).app (op ⦋1⦌) (ComposableArrows.mk₁ f.op) = ComposableArrows.mk₁ _
    from nerveMap_app_mk₁ _ f.op] at h
  have h' := congrFun ((OrderedElements.isCoCartesianEdge_iff _ _).1 h) (0 : Fin 1)
  have hX : AllPlaces X := fun i => ⟨i, rfl⟩
  have hY : ¬ AllPlaces Y := fun hY => by
    obtain ⟨j, hj⟩ := hY 2
    fin_cases j <;> exact absurd (congrArg Fin.val hj) (by decide)
  refine ha₁ (((if_neg hY).symm.trans h'.symm).trans ?_)
  exact (segProd_succ _ 0 (Nat.zero_lt_succ 1)).trans (if_pos hX)

/-- **The pair of modules is needed.** A map over the base that is no algebra can still have a
bar construction with an active pushforward with a colimit, here in the languages. -/
theorem exists_colimit_bar_not_isDeltaAlg :
    ∃ (C : SSet.{0}) (p : C ⟶ NDelta.{0} 1) (B : NDelta.cellOver.{0} DeltaN.two ⟶ C)
      (x : (deltaUnderlying 1 p : SSet.{0}) _⦋0⦌)
      (d : NDelta.{0} 1 ⟶ (deltaUnderlying 1 p : SSet.{0})) (G : NDelta.{0} 1 ⊗ Δ[1] ⟶ C)
      (h : NDelta.{0} 1 ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{0})),
      IsDeltaMonoidal 1 p ∧ ¬ IsDeltaAlg (NDelta.cellOverProj DeltaN.two) p B ∧
        IsActivePushforward p G ∧ ι₀ ≫ G = NDelta.bar ≫ B ∧
          ι₁ ≫ G = d ≫ (deltaUnderlying 1 p).ι ∧ ι₀ ≫ h = d ∧ IsColimitCocone h x := by
  let l : Language Unit := ({[()]} : Set (List Unit))
  have ha : (1 : Language Unit) ≤ l∗ := one_le_kstar
  have haa : l∗ * l∗ ≤ l∗ := (kstar_mul_kstar _).le
  have hne : l∗ ≠ 1 := fun h => by
    have h0 : [()] ∈ l∗ := (le_kstar : l ≤ l∗) rfl
    rw [h] at h0
    exact List.cons_ne_nil _ _ ((Language.mem_one _).1 h0)
  obtain ⟨x, d, G, h, hG⟩ :=
    exists_isColimitCocone_bar_orderedElements _ (gappedPair ha haa) rfl
  exact ⟨_, _, _, x, d, G, h, isDeltaMonoidal_orderedBarProj _,
    not_isDeltaAlg_gappedPair ha haa hne, hG⟩

end FoundationalLemmas.RelativeTensor
