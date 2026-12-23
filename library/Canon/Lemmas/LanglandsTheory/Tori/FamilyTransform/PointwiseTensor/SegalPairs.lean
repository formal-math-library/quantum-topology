import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FibrewiseEquivalence
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.PointwiseTensor.Pairs
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.PointwiseTensor.Partition
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# The Segal equivalence of a family, at every tuple

In a coCartesian family `q : X ⟶ S × N(Fin_*)` of symmetric monoidal infinity-categories the
objects over two copies of a tuple are the pairs of objects over the tuple: the transports that
keep either copy give an equivalence over `S × N(Fin_*)`, as the two maps partition the points.

## Main results

* `InfinityCat.PointwiseTensor.isEquivalence_toPairs`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.PointwiseTensor

variable {X S : SSet.{u}} [Quasicategory S] {q : X ⟶ S ⊗ NFin.{u}}

/-- The pairs of objects over one tuple lie over it. -/
abbrev pairsProj (q : X ⟶ S ⊗ NFin.{u}) : Limits.pullback q q ⟶ S ⊗ NFin.{u} :=
  pullback.fst q q ≫ q

/-- The objects over two copies of the tuples. -/
abbrev doubled (q : X ⟶ S ⊗ NFin.{u}) : SSet.{u} :=
  Limits.pullback q (doubleMap S)

/-- The tuple of which an object lies over two copies. -/
abbrev doubledProj (q : X ⟶ S ⊗ NFin.{u}) : doubled q ⟶ S ⊗ NFin.{u} :=
  pullback.snd q (doubleMap S)

variable (hq : IsCoCartesianFamily q) {R : Fin 2 → (doubled q ⟶ X)}
  {Θ : Fin 2 → (doubled q ⊗ Δ[1] ⟶ X)}
  (hR : ∀ j, IsOperation q (doubledProj q) (copy j) (pullback.fst q (doubleMap S)) (R j) (Θ j))

omit [Quasicategory S] in
include hR in
/-- The transports that keep a copy lie over the tuple. -/
theorem operation_comp (j : Fin 2) : R j ≫ q = doubledProj q :=
  (hR j).finish_comp

include hq hR in
/-- The transports that keep a copy carry coCartesian edges to coCartesian edges. -/
theorem isCoCartesianEdge_operation (j : Fin 2) (e : (doubled q) _⦋1⦌)
    (he : IsCoCartesianEdge (doubledProj q) e) : IsCoCartesianEdge q ((R j).app _ e) := by
  have := quasicategory_tensor_NFin S
  exact (hR j).isCoCartesianEdge_app hq.1 e
    (hq.1.isCoCartesianEdge_app_of_isPullback (IsPullback.of_hasPullback _ _) he)

omit [Quasicategory S] in
include hR in
/-- On the fibre over a tuple of `n` objects with parameter `s` a transport that keeps a copy is a
functor associated to the map of tuples. -/
theorem exists_isAssociatedFunctor_operation (s : S _⦋0⦌) (n : ℕ) :
    let g := CartesianMonoidalCategory.lift (SSet.const s) (𝟙 NFin.{u})
    let b := g.app _ (NFin.pt n)
    let b₂ := g.app _ (NFin.pt (2 * n))
    ∃ e : (fibre (doubledProj q) b : SSet.{u}) ≅ fibre q b₂, ∀ j,
      IsAssociatedFunctor q ((tupleEdge (copy.{u} j) n).map g : Edge b₂ b)
        (e.inv ≫ fibreMap (R j) (operation_comp hR j) b) := by
  intro g b b₂
  obtain ⟨e, he⟩ : ∃ e : (fibre (doubledProj q) b : SSet.{u}) ≅ fibre q b₂,
      e.hom ≫ (fibre q b₂).ι = (fibre (doubledProj q) b).ι ≫ pullback.fst q (doubleMap S) := by
    have h := doubleMap_app_pt s n
    revert b₂
    rw [← h]
    intro b₂
    refine ⟨fibreIsoOfIsPullback (IsPullback.of_hasPullback q (doubleMap S)) b, ?_⟩
    dsimp only [fibreIsoOfIsPullback]
    exact Subcomplex.lift_ι _ _
  refine ⟨e, fun j => ⟨(e.inv ≫ (fibre (doubledProj q) b).ι) ▷ Δ[1] ≫ Θ j, ⟨?_, fun k => ?_⟩,
    ?_, ?_⟩⟩
  · have hc : (e.inv ≫ (fibre (doubledProj q) b).ι) ≫ doubledProj q = SSet.const b := by
      rw [Category.assoc, fibre_ι_comp, comp_const]
    rw [Category.assoc, (hR j).comp_family, whiskerRight_operationMap, hc, Edge.map_edge]
    refine Eq.trans ?_ (congrArg (fun x => snd _ _ ≫ SSet.yonedaEquiv.symm x)
      (operationMap_app_pt s (copy j) n))
    dsimp only
    rw [Equiv.symm_apply_apply, ← Category.assoc,
      show snd _ _ ≫ CartesianMonoidalCategory.lift (SSet.const b) (𝟙 (Δ[1] : SSet.{u})) =
        (SSet.const b : (fibre q b₂ : SSet.{u}) ⟶ S ⊗ NFin.{u}) ▷ Δ[1] from
        CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) (by simp),
      whiskerRight_operationMap, Category.comp_id]
  · rw [← Category.assoc, lift_whiskerRight, const_comp]
    exact (hR j).component _
  · rw [ι₀_comp_assoc, (hR j).start, Category.assoc, ← he, e.inv_hom_id_assoc]
  · rw [ι₁_comp_assoc, (hR j).finish, Category.assoc, Category.assoc, fibreMap,
      Subcomplex.lift_ι]

variable {F : doubled q ⟶ Limits.pullback q q} (hF₀ : F ≫ pullback.fst q q = R 0)
  (hF₁ : F ≫ pullback.snd q q = R 1)

omit [Quasicategory S] in
include hR hF₀ in
/-- The pair of transports lies over the tuple. -/
theorem toPairs_proj : F ≫ pairsProj q = doubledProj q := by
  rw [reassoc_of% hF₀, operation_comp hR]

include hq hR hF₀ hF₁ in
/-- The pair of transports carries coCartesian edges to coCartesian edges. -/
theorem isCoCartesianEdge_toPairs (e : (doubled q) _⦋1⦌)
    (he : IsCoCartesianEdge (doubledProj q) e) :
    IsCoCartesianEdge (pairsProj q) (F.app _ e) := by
  refine isCoCartesianEdge_comp_of_isPullback (IsPullback.of_hasPullback q q) ?_ ?_
  · rw [← NatTrans.comp_app_apply, hF₀]
    exact isCoCartesianEdge_operation hq hR 0 e he
  · rw [← NatTrans.comp_app_apply, hF₁]
    exact isCoCartesianEdge_operation hq hR 1 e he

include hq hR hF₀ hF₁ in
/-- On each fibre the pair of transports is an equivalence. -/
theorem isEquivalence_fibreMap_toPairs (b : (S ⊗ NFin.{u}) _⦋0⦌) :
    IsEquivalence (fibreMap F (toPairs_proj hR hF₀) b) := by
  obtain ⟨s, v⟩ := b
  obtain ⟨n, rfl⟩ : ∃ n, v = NFin.pt n :=
    ⟨(nerveEquiv v).card, (nerveEquiv.symm_apply_apply v).symm⟩
  let g : NFin.{u} ⟶ S ⊗ NFin.{u} := CartesianMonoidalCategory.lift (SSet.const s) (𝟙 _)
  have hb : g.app _ (NFin.pt n) = ((s, NFin.pt n) : (S ⊗ NFin.{u}) _⦋0⦌) :=
    Prod.ext (const_app_zero s (NFin.pt n)) rfl
  rw [← hb]
  let b := g.app _ (NFin.pt n)
  let b₂ := g.app _ (NFin.pt (2 * n))
  obtain ⟨e, he⟩ := exists_isAssociatedFunctor_operation hR s n
  have := quasicategory_tensor_NFin S
  -- in the fibre of the parameters the two copies partition the tuple
  have := hq.2 s
  have hs := (hq.2 s).isCoCartesianFibration
  let α (c : ULift.{u} (Fin 2)) : FinPtd.of.{u} (2 * n) ⟶ FinPtd.of n :=
    (copy.{u} c.down).app (FinPtd.of n)
  choose G hG using fun c : ULift.{u} (Fin 2) =>
    hs.exists_isAssociatedFunctor (tupleEdge (copy.{u} c.down) n)
  have hGe := isEquivalence_pi_lift_of_partition (p := familyFibreProj q s) (k := fun _ => n)
    (α := α) (fun c => isInert_copy c.down n) (existsUnique_copy_ne_none n) hG
  let sq := isPullback_familyFibre q s
  let i₂ := fibreIsoOfIsPullback sq (NFin.pt (2 * n))
  let i₁ := fibreIsoOfIsPullback sq (NFin.pt n)
  let φ (c : ULift.{u} (Fin 2)) : (fibre q b₂ : SSet.{u}) ⟶ fibre q b :=
    e.inv ≫ fibreMap (R c.down) (operation_comp hR c.down) b
  have hφ : IsEquivalence (Limits.Pi.lift φ) := by
    have key : (Limits.Pi.lift fun c => i₂.inv ≫ G c ≫ i₁.hom) =
        i₂.inv ≫ Limits.Pi.lift G ≫ (Limits.Pi.mapIso fun _ => i₁).hom :=
      Pi.hom_ext _ _ fun c => by simp
    refine IsEquivalence.of_areNaturallyEquivalent (hGe.iso_comp_iso i₂.symm
      (Limits.Pi.mapIso fun _ => i₁)) ?_
    change AreNaturallyEquivalent (i₂.inv ≫ _ ≫ _) _
    rw [← key]
    exact AreNaturallyEquivalent.pi_lift fun c =>
      (IsAssociatedFunctor.of_isPullback_of_forall sq
        (fun _ h => hq.1.isCoCartesianEdge_app_of_isPullback sq h) _ (hG c)).areNaturallyEquivalent
        hq.1 rfl (he c.down)
  -- pairs in the fibre are pairs of objects
  let B₁ : SSet.{u} := (fibre q b : SSet.{u})
  let split : (∏ᶜ fun _ : ULift.{u} (Fin 2) => B₁) ⟶ B₁ ⊗ B₁ :=
    CartesianMonoidalCategory.lift (Pi.π _ ⟨0⟩) (Pi.π _ ⟨1⟩)
  let merge : B₁ ⊗ B₁ ⟶ ∏ᶜ fun _ : ULift.{u} (Fin 2) => B₁ :=
    Limits.Pi.lift fun c => if c.down = 0 then fst _ _ else snd _ _
  have : IsIso split := by
    refine ⟨merge, Pi.hom_ext _ _ fun c => ?_, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · obtain ⟨c⟩ := c
      fin_cases c <;> simp [split, merge]
    · simp [split, merge]
    · simp [split, merge]
  have hsnd : pullback.snd q q ≫ q = pairsProj q := pullback.condition.symm
  let members : (fibre (pairsProj q) b : SSet.{u}) ⟶ B₁ ⊗ B₁ :=
    CartesianMonoidalCategory.lift (fibreMap (pullback.fst q q) rfl b)
      (fibreMap (pullback.snd q q) hsnd b)
  let pairUp : B₁ ⊗ B₁ ⟶ Limits.pullback q q := pullback.lift
    (fst B₁ B₁ ≫ (fibre q b).ι) (snd B₁ B₁ ≫ (fibre q b).ι)
    (by rw [Category.assoc, Category.assoc, fibre_ι_comp, comp_const, comp_const])
  have hpairUp : pairUp ≫ pairsProj q = SSet.const b := by
    rw [pullback.lift_fst_assoc, Category.assoc, fibre_ι_comp, comp_const]
  have : IsIso members := by
    refine ⟨Subcomplex.lift pairUp (range_le_fibre _ _ _ hpairUp), ?_, ?_⟩
    · rw [← cancel_mono (fibre (pairsProj q) b).ι, Category.assoc, Subcomplex.lift_ι,
        Category.id_comp]
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, lift_fst_assoc, fibreMap, Subcomplex.lift_ι]
      · rw [Category.assoc, pullback.lift_snd, lift_snd_assoc, fibreMap, Subcomplex.lift_ι]
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, Category.id_comp, ← cancel_mono (fibre q b).ι,
          Category.assoc, fibreMap, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc,
          pullback.lift_fst]
      · rw [Category.assoc, lift_snd, Category.id_comp, ← cancel_mono (fibre q b).ι,
          Category.assoc, fibreMap, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc,
          pullback.lift_snd]
  have key : fibreMap F (toPairs_proj hR hF₀) b =
      e.hom ≫ Limits.Pi.lift φ ≫ split ≫ inv members := by
    rw [← cancel_mono members]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, Category.assoc, lift_fst, lift_fst, Pi.lift_π,
        e.hom_inv_id_assoc, ← cancel_mono (fibre q b).ι]
      simp [fibreMap, hF₀]
    · rw [Category.assoc, Category.assoc, Category.assoc, lift_snd, lift_snd, Pi.lift_π,
        e.hom_inv_id_assoc, ← cancel_mono (fibre q b).ι]
      simp [fibreMap, hF₁]
  have := hφ.1
  have := hφ.2.1
  have : Quasicategory (B₁ ⊗ B₁ : SSet.{u}) := quasicategory_of_iso (asIso split)
  have := quasicategory_of_iso e.symm
  exact key ▸ (isEquivalence_of_isIso e.hom).comp
    (hφ.comp ((isEquivalence_of_isIso split).comp (isEquivalence_of_isIso (inv members))))

include hq hR hF₀ hF₁ in
/-- **The Segal equivalence at every tuple**: objects over two copies of a tuple are pairs of
objects over it. -/
theorem isEquivalence_toPairs : IsEquivalence F := by
  have := quasicategory_tensor_NFin S
  suffices h : ∀ (r : doubled q ⟶ S ⊗ NFin.{u}) (hr : F ≫ pairsProj q = r),
      IsCoCartesianFibration r → (∀ e, IsCoCartesianEdge r e →
        IsCoCartesianEdge (pairsProj q) (F.app _ e)) →
      (∀ b, IsEquivalence (fibreMap F hr b)) → IsEquivalence F from
    h _ (toPairs_proj hR hF₀) (hq.1.of_isPullback (IsPullback.of_hasPullback _ _))
      (isCoCartesianEdge_toPairs hq hR hF₀ hF₁) (isEquivalence_fibreMap_toPairs hq hR hF₀ hF₁)
  rintro r rfl hr hc hfib
  exact isEquivalence_of_fibrewise
    (hq.1.comp_of_isPullback hq.1 (IsPullback.of_hasPullback q q)) hr hc hfib

end InfinityCat.PointwiseTensor
