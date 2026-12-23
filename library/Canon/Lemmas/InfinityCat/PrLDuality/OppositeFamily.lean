import Canon.Lemmas.InfinityCat.AdjunctionOp
import Canon.Lemmas.InfinityCat.PrLDuality.CounitAdjunction
import Canon.Lemmas.InfinityCat.PrLDuality.Mate
import Canon.Lemmas.InfinityCat.PrLDuality.OppositeArrows
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Opposite families of functors

The opposite of a family over `K` is a family over `Kᵒᵖ`.  When `G` is a family of right
adjoints of `F` and the opposites of its members have terminal arrows, the opposite of `F` is a
family of right adjoints of the opposite of `G`, with the opposite of the unit as counit.

## Main definitions and results

* `InfinityCat.opFamily`.
* `InfinityCat.IsCounitFamily.exists_opFamily`: the opposite counit family.
* `InfinityCat.exists_isCounitFamily_of_opFamily`: and back.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D K K' : SSet.{u}}

/-- The counit of an adjunction is universal in the homotopy categories. -/
theorem Adjunction.isHomUniversal_counit {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : InfinityCat.Adjunction F G) (d : D.obj _⦋0⦌) :
    IsHomUniversal F.hom
      (TwoCells.componentEdge (f := G ≫ F) (g := 𝟙 D) adj.counit adj.ι₀_counit adj.ι₁_counit d) :=
  fun x => by
    refine Eq.mpr (congrArg Function.Bijective (funext fun g => ?_))
      (adj.homotopyCategoryAdjunction.homEquiv (SSet.Truncated.HomotopyCategory.mk x)
        (SSet.Truncated.HomotopyCategory.mk d)).symm.bijective
    exact (adj.homotopyCategoryAdjunction.homEquiv_counit
      (X := SSet.Truncated.HomotopyCategory.mk x) (Y := SSet.Truncated.HomotopyCategory.mk d)
      (g := g)).symm

/-- The edge of a component is the edge of the homotopy over the vertex. -/
theorem componentEdge_edge_eq_homotopyTrace {C D : SSet.QCat.{u}} {f g : C ⟶ D}
    (H : C.obj ⊗ Δ[1] ⟶ D.obj) (h₀ : ι₀ ≫ H = f.hom) (h₁ : ι₁ ≫ H = g.hom) (x : C.obj _⦋0⦌) :
    (TwoCells.componentEdge H h₀ h₁ x).edge = homotopyTrace H x :=
  rfl

/-- The opposite of a family, as a family over the opposite parameters. -/
noncomputable def opFamily (F : C ⊗ K ⟶ D) : C.op ⊗ K.op ⟶ D.op :=
  opTensor C K ≫ opFunctor.map F

/-- The comparison of products commutes with the first projection. -/
theorem opTensor_fst (C K : SSet.{u}) :
    opTensor C K ≫ opFunctor.map (fst C K) = fst C.op K.op :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => opObjEquiv.injective rfl

/-- The comparison of products commutes with the second projection. -/
theorem opTensor_snd (C K : SSet.{u}) :
    opTensor C K ≫ opFunctor.map (snd C K) = snd C.op K.op :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => opObjEquiv.injective rfl

/-- The comparison of products commutes with pairings. -/
theorem lift_opTensor {A : SSet.{u}} (a : A ⟶ C) (b : A ⟶ K) :
    lift (opFunctor.map a) (opFunctor.map b) ≫ opTensor C K = opFunctor.map (lift a b) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => opObjEquiv.injective rfl

/-- The composite of opposite families. -/
theorem lift_opFamily {E : SSet.{u}} (F : C ⊗ K ⟶ D) (G : D ⊗ K ⟶ E) :
    lift (opFamily F) (snd C.op K.op) ≫ opFamily G =
      opTensor C K ≫ opFunctor.map (lift F (snd C K) ≫ G) := by
  rw [opFamily, opFamily, ← opTensor_snd, Functor.map_comp, ← lift_opTensor, Category.assoc,
    ← Category.assoc (opTensor C K), comp_lift]

/-- The members of an opposite family are the opposites of the members. -/
theorem memberAt_opFamily (F : C ⊗ K ⟶ D) (k : K _⦋0⦌) :
    memberAt (opFamily F) (opObjEquiv.symm k) = opFunctor.map (memberAt F k) := by
  rw [memberAt, opFamily, Functor.map_comp, ← lift_opTensor, opFunctor.map_id, opFunctor_map_const,
    Category.assoc]

/-- Every family between opposites is the opposite of a family. -/
theorem exists_opFamily_eq (H : C.op ⊗ K.op ⟶ D.op) : ∃ F : C ⊗ K ⟶ D, opFamily F = H := by
  let e : (C ⊗ K).op ⟶ D.op := inv (opTensor C K) ≫ H
  refine ⟨opEquivalence.fullyFaithfulFunctor.preimage e, ?_⟩
  exact (congrArg (opTensor C K ≫ ·) (opEquivalence.fullyFaithfulFunctor.map_preimage e)).trans
    (IsIso.hom_inv_id_assoc _ _)

/-- Families with equal opposites are equal. -/
theorem opFamily_injective : Function.Injective (opFamily : (C ⊗ K ⟶ D) → _) := fun _ _ h =>
  opEquivalence.fullyFaithfulFunctor.map_injective ((cancel_epi (opTensor C K)).1 h)

/-- The opposite of a restricted family is the restricted opposite. -/
theorem opFamily_restrict (F : C ⊗ K ⟶ D) (φ : K' ⟶ K) :
    opFamily ((C ◁ φ) ≫ F) = (C.op ◁ opFunctor.map φ) ≫ opFamily F :=
  rfl

/-- The opposite of a family inverting the edges of the parameters inverts them. -/
theorem isInvertibleFamily_opFamily [Quasicategory D] {F : C ⊗ K ⟶ D} (hF : IsInvertibleFamily F) :
    IsInvertibleFamily (opFamily F) := by
  intro c e
  have := SSet.JoyalHorn.quasicategory_op (S := D)
  have h := (isInvertibleEdge_iff_edge (opEdge (Edge.mk'
    (F.app _ (C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (opObjEquiv c), opObjEquiv e))))).1
      ((isInvertibleEdge_iff_edge (Edge.mk' _)).2 (hF (opObjEquiv c) (opObjEquiv e))).opEdge
  refine cast (congrArg D.op.IsInvertibleEdge ?_) h
  exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ =>
    opObjEquiv.symm (F.app _ (C.map φ.op (opObjEquiv c), opObjEquiv e))) (Subsingleton.elim _ _)

/-- A family of right adjoints of `F` has the opposite of `F` as a family of right adjoints of
its opposite. -/
theorem IsCounitFamily.exists_opFamily [Quasicategory C] [Quasicategory D] {F : C ⊗ K ⟶ D}
    {G : D ⊗ K ⟶ C} {ε : (D ⊗ K) ⊗ Δ[1] ⟶ D} (h : IsCounitFamily F G ε)
    (hF : IsInvertibleFamily F)
    (hex : ∀ k, HasTerminalArrows (opFunctor.map (memberAt G k))) :
    ∃ ε', IsCounitFamily (opFamily G) (opFamily F) ε' := by
  have := SSet.JoyalHorn.quasicategory_op (S := C)
  have := SSet.JoyalHorn.quasicategory_op (S := D)
  obtain ⟨η, hη₀, hη₁, hη⟩ := h.exists_unit hF
  refine ⟨(opTensor C K ▷ Δ[1]) ≫ opCylinder (C ⊗ K) ≫ opFunctor.map η, ?_, ?_, ?_⟩
  · rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_opCylinder, ← Functor.map_comp, hη₁,
      lift_opFamily]
  · rw [ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_opCylinder, ← Functor.map_comp, hη₀, opTensor_fst]
  · intro x
    obtain ⟨adj, hadj⟩ := hη (opObjEquiv x.2)
    let i : C ⟶ C ⊗ K := lift (𝟙 C) (SSet.const (opObjEquiv x.2))
    have hu := (adj.op.isHomUniversal_counit x.1).isTerminalArrow_of_hasTerminalArrows
      (hex (opObjEquiv x.2))
    have hx : (opFunctor.map i).app (op ⦋0⦌) x.1 = (opTensor C K).app (op ⦋0⦌) x :=
      congrArg (fun y => (opObjEquiv.symm y : (C ⊗ K).op _⦋0⦌))
        (show i.app (op ⦋0⦌) (opObjEquiv x.1) = (opObjEquiv x.1, opObjEquiv x.2) from
          Prod.ext rfl (const_app_zero _ _))
    rw [show memberAt (opFamily G) x.2 = opFunctor.map (memberAt G (opObjEquiv x.2)) from
      (congrArg (memberAt (opFamily G)) (Equiv.symm_apply_apply _ _).symm).trans
        (memberAt_opFamily G _), homotopyTrace_whiskerRight, ← hx, ← homotopyTrace_whiskerRight]
    refine cast ?_ hu
    refine congrArg₂ (IsTerminalArrow _) ?_ ?_
    · exact congrArg opObjEquiv.symm (congrArg (fun q => F.app _ (opObjEquiv x.1, q))
        (const_app_zero _ _))
    · change homotopyTrace (opCylinder C ≫ opFunctor.map adj.unit) x.1 = _
      rw [hadj, Functor.map_comp, ← Category.assoc, ← whiskerRight_opCylinder, Category.assoc]

/-- A family whose opposite is a family of right adjoints of the opposite of `G` is a family of
left adjoints of `G`. -/
theorem exists_isCounitFamily_of_opFamily [Quasicategory C] [Quasicategory D]
    {F : C ⊗ K ⟶ D} {G : D ⊗ K ⟶ C} {ε' : (C.op ⊗ K.op) ⊗ Δ[1] ⟶ C.op}
    (h : IsCounitFamily (opFamily G) (opFamily F) ε') (hG : IsInvertibleFamily G)
    (hex : ∀ k, HasTerminalArrows (memberAt F k)) :
    ∃ ε, IsCounitFamily F G ε := by
  have := SSet.JoyalHorn.quasicategory_op (S := C)
  have := SSet.JoyalHorn.quasicategory_op (S := D)
  have : opFunctor.{u}.Faithful := opEquivalence.fullyFaithfulFunctor.faithful
  obtain ⟨η, hη₀, hη₁, hη⟩ := h.exists_unit (isInvertibleFamily_opFamily hG)
  obtain ⟨ε, hε⟩ := exists_opStdFamily_comp_eq (n := 1) (A := D ⊗ K) (B := D)
    ((inv (opTensor D K) ▷ Δ[1]) ≫ η)
  replace hε : opCylinder (D ⊗ K) ≫ opFunctor.map ε = (inv (opTensor D K) ▷ Δ[1]) ≫ η := hε
  refine ⟨ε, ?_, ?_, fun x => ?_⟩
  · refine opFunctor.map_injective ((cancel_epi (opTensor D K)).1 ?_)
    rw [Functor.map_comp, ← ι₁_opCylinder, Category.assoc, hε, ι₁_comp_assoc,
      IsIso.hom_inv_id_assoc, hη₁, lift_opFamily]
  · refine opFunctor.map_injective ((cancel_epi (opTensor D K)).1 ?_)
    rw [Functor.map_comp, ← ι₀_opCylinder, Category.assoc, hε, ι₀_comp_assoc,
      IsIso.hom_inv_id_assoc, hη₀, opTensor_fst]
  · obtain ⟨adj', hadj'⟩ := hη (opObjEquiv.symm x.2)
    let C' : SSet.QCat.{u} := ⟨C, inferInstance⟩
    let D' : SSet.QCat.{u} := ⟨D, inferInstance⟩
    let f : C' ⟶ D' := ObjectProperty.homMk (memberAt F x.2)
    let g : D' ⟶ C' := ObjectProperty.homMk (memberAt G x.2)
    have key : ∀ (a : qcatOp D' ⟶ qcatOp C') (b : qcatOp C' ⟶ qcatOp D')
        (a' : InfinityCat.Adjunction a b), a = qcatOpMap g → b = qcatOpMap f →
        ∃ adj : InfinityCat.Adjunction f g,
          opStdFamily D ⦋1⦌ ≫ opFunctor.map adj.counit = a'.unit := by
      intro a b a' ha hb
      subst ha hb
      obtain ⟨adj, -, hadj⟩ := a'.exists_of_qcatOpMap
      exact ⟨adj, hadj⟩
    obtain ⟨adj, hadj⟩ := key _ _ adj' (congrArg _ (memberAt_opFamily G x.2))
      (congrArg _ (memberAt_opFamily F x.2))
    let i : D ⟶ D ⊗ K := lift (𝟙 D) (SSet.const x.2)
    have hc : adj.counit = (i ▷ Δ[1]) ≫ ε := by
      refine opStdFamily_comp_injective (n := 1) (hadj.trans (hadj'.trans ?_))
      change _ = opCylinder D ≫ opFunctor.map _
      rw [Functor.map_comp, ← Category.assoc, ← whiskerRight_opCylinder, Category.assoc, hε,
        ← comp_whiskerRight_assoc]
      refine congrArg (fun q => (q ▷ Δ[1]) ≫ η) ?_
      rw [IsIso.eq_comp_inv, ← lift_opTensor, opFunctor.map_id, opFunctor_map_const]
    have hu : IsTerminalArrow (memberAt F x.2) ((memberAt G x.2).app _ x.1)
        (homotopyTrace adj.counit x.1) := by
      rw [← componentEdge_edge_eq_homotopyTrace (f := g ≫ f) (g := 𝟙 D') adj.counit adj.ι₀_counit
        adj.ι₁_counit]
      exact (adj.isHomUniversal_counit x.1).isTerminalArrow_of_hasTerminalArrows (hex x.2)
    have hx : i.app _ x.1 = x := Prod.ext rfl (const_app_zero _ _)
    rw [hc, homotopyTrace_whiskerRight] at hu
    simp only [memberAt, NatTrans.comp_app, ConcreteCategory.comp_apply] at hu ⊢
    rw [hx] at hu
    exact hu

end InfinityCat
