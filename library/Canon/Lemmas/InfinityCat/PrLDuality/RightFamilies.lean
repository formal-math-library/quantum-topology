import Canon.Lemmas.InfinityCat.PrLDuality.AdjointFamily
import Canon.Lemmas.InfinityCat.PrLDuality.MateExtension
import Canon.Lemmas.InfinityCat.PrLDuality.OppositeFamily
import Canon.Lemmas.InfinityCat.PrLDuality.RightMapTerminalArrows
import Canon.Lemmas.InfinityCat.RightAdjointLimits

/-!
# Adjoint families with given right adjoints

A family of accessible functors preserving small limits between presentable infinity-categories
has opposites with terminal arrows, so it is the family of right adjoints of an adjoint family,
and the left adjoints of two such adjoint families are joined by a family over the cylinder.

## Main results

* `InfinityCat.exists_adjointFamily_right_eq`: the adjoint family.
* `InfinityCat.exists_family_left_of_right_eq`: the left adjoints are homotopic.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D K : SSet.{u}}

/-- The vertices of an opposite simplicial set are those of the simplicial set. -/
theorem forall_op_vertex {P : K.op _⦋0⦌ → Prop} (h : ∀ k, P (opObjEquiv.symm k)) (k : K.op _⦋0⦌) :
    P k := by
  rw [← Equiv.symm_apply_apply opObjEquiv k]
  exact h _

/-- A family inverts the edges of the parameters when its opposite does. -/
theorem isInvertibleFamily_of_opFamily [Quasicategory D] {F : C ⊗ K ⟶ D}
    (hF : IsInvertibleFamily (opFamily F)) : IsInvertibleFamily F := by
  intro c e
  have := SSet.JoyalHorn.quasicategory_op (S := D)
  have h := hF (opObjEquiv.symm c) (opObjEquiv.symm e)
  refine (isInvertibleEdge_iff_edge (Edge.mk' _)).1 ((isInvertibleEdge_opEdge_iff _).1
    ((isInvertibleEdge_iff_edge _).2 (cast (congrArg D.op.IsInvertibleEdge ?_) h)))
  exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => opObjEquiv.symm (F.app _ (C.map φ.op c, e)))
    (Subsingleton.elim _ _)

/-- A left adjoint preserves small colimits. -/
theorem preservesSmallColimits_of_adjunction [Quasicategory C] [Quasicategory D]
    {f : (⟨C, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨D, inferInstance⟩} {g}
    (adj : InfinityCat.Adjunction f g) : PreservesSmallColimits.{w} f.hom :=
  fun _ _ _ _ hc => adj.mapsToColimit hc

/-- A family whose opposite is a family of right adjoints of the opposite of `G` is adjoint to
`G` at every vertex. -/
theorem IsCounitFamily.nonempty_adjunction_of_opFamily [Quasicategory C] [Quasicategory D]
    {F : C ⊗ K ⟶ D} {G : D ⊗ K ⟶ C} {ε' : (C.op ⊗ K.op) ⊗ Δ[1] ⟶ C.op}
    (h : IsCounitFamily (opFamily G) (opFamily F) ε') (hG : IsInvertibleFamily G) (k : K _⦋0⦌) :
    Nonempty (InfinityCat.Adjunction
      (ObjectProperty.homMk (memberAt F k) : (⟨C, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨D, inferInstance⟩)
      (ObjectProperty.homMk (memberAt G k))) := by
  have := SSet.JoyalHorn.quasicategory_op (S := C)
  have := SSet.JoyalHorn.quasicategory_op (S := D)
  obtain ⟨η, -, -, hη⟩ := h.exists_unit (isInvertibleFamily_opFamily hG)
  obtain ⟨adj', -⟩ := hη (opObjEquiv.symm k)
  have key : ∀ (a : qcatOp ⟨D, inferInstance⟩ ⟶ qcatOp ⟨C, inferInstance⟩)
      (b : qcatOp ⟨C, inferInstance⟩ ⟶ qcatOp ⟨D, inferInstance⟩),
      InfinityCat.Adjunction a b → a = qcatOpMap (ObjectProperty.homMk (memberAt G k)) →
        b = qcatOpMap (ObjectProperty.homMk (memberAt F k)) →
          Nonempty (InfinityCat.Adjunction
            (ObjectProperty.homMk (memberAt F k) : (⟨C, inferInstance⟩ : SSet.QCat.{u}) ⟶
              ⟨D, inferInstance⟩)
            (ObjectProperty.homMk (memberAt G k))) := by
    intro a b a' ha hb
    subst ha hb
    exact nonempty_adjunction_qcatOpMap_iff.1 ⟨a'⟩
  exact key _ _ adj' (congrArg _ (memberAt_opFamily G k)) (congrArg _ (memberAt_opFamily F k))

/-- Two families of right adjoints of one family are joined by a family of right adjoints over
the cylinder of the parameters. -/
theorem exists_isCounitFamily_cylinder [Quasicategory D] {F : C ⊗ K ⟶ D} (hF : IsInvertibleFamily F)
    (G : Fin 2 → (D ⊗ K ⟶ C)) (E : Fin 2 → ((D ⊗ K) ⊗ Δ[1] ⟶ D))
    (hGE : ∀ i, IsCounitFamily F (G i) (E i)) :
    ∃ H ε, IsCounitFamily ((C ◁ snd Δ[1] K) ≫ F) H ε ∧
      ∀ i, (D ◁ HomInitial.endMap i K) ≫ H = G i := by
  let T : SSet.{u} := D ⊗ K
  let σ : D ⊗ (Δ[1] ⊗ K) ⟶ Δ[1] ⊗ T := lift (snd _ _ ≫ fst _ _) (D ◁ snd _ _)
  let A : (D ⊗ (Δ[1] ⊗ K) : SSet.{u}).Subcomplex := (endsSub T).preimage σ
  have hA : ∀ x, x ∈ A.obj (op ⦋0⦌) := fun x => vertex_mem_endsSub (σ.app _ x)
  obtain ⟨kG, hG₀, hG₁⟩ := exists_cylinder_ends (snd Δ[1] T ≫ G 0) (snd Δ[1] T ≫ G 1)
  obtain ⟨kε, hε₀, hε₁⟩ := exists_cylinder_ends (lift (snd _ _) (fst _ _) ≫ E 0)
    (lift (snd _ _) (fst _ _) ≫ E 1)
  let p : (A : SSet.{u}) ⟶ (endsSub T : SSet.{u}) := (endsSub T).fromPreimage σ
  let G₀ : (A : SSet.{u}) ⟶ C :=
    p ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ kG
  let ε₀ : (A : SSet.{u}) ⊗ Δ[1] ⟶ D := (p ▷ Δ[1]) ≫ lift (snd _ _) (fst _ _) ≫ kε
  have hends : ∀ {d} (x : (A : SSet.{u}).obj d) (i : Fin 2),
      (σ.app d x.1).1 = endSimplex d i →
        G₀.app d x = (G i).app d (σ.app d x.1).2 ∧
          ∀ t, ε₀.app d (x, t) = (E i).app d ((σ.app d x.1).2, t) := fun {d} x i hi => by
    have hp : p.app d x = ⟨(endSimplex d i, (σ.app d x.1).2), by rw [← hi]; exact x.2⟩ :=
      Subtype.ext (Prod.ext hi rfl)
    fin_cases i
    · refine ⟨?_, fun t => ?_⟩
      · exact (congrArg (fun q => kG.app d (_, q)) hp).trans (hG₀ d _ _ _)
      · exact (congrArg (fun q => kε.app d (t, q)) hp).trans (hε₀ d _ _ _)
    · refine ⟨?_, fun t => ?_⟩
      · exact (congrArg (fun q => kG.app d (_, q)) hp).trans (hG₁ d _ _ _)
      · exact (congrArg (fun q => kε.app d (t, q)) hp).trans (hε₁ d _ _ _)
  obtain ⟨H, ε, hH, hHA, -⟩ := exists_isCounitFamily_extension
    (isInvertibleFamily_restrict hF (snd Δ[1] K)) A hA G₀ ε₀
    (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => by
      obtain ⟨i, hi⟩ := exists_eq_of_mem_endsSub (T := T) x.2
      obtain ⟨e₁, e₂⟩ := hends x i hi
      refine (e₂ _).trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app (hGE i).start d) _).trans ?_)
      exact congrArg (fun q => F.app d (q, (σ.app d x.1).2.2)) e₁.symm)
    (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => by
      obtain ⟨i, hi⟩ := exists_eq_of_mem_endsSub (T := T) x.2
      exact ((hends x i hi).2 _).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (hGE i).finish d) _))
    fun x => by
      obtain ⟨i, hi⟩ := exists_eq_of_mem_endsSub (T := T) x.2
      let φ : op ⦋0⦌ ⟶ op ⦋1⦌ := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
      have hn : σ.app _ ((D ⊗ (Δ[1] ⊗ K) : SSet.{u}).map φ x.1) =
          (Δ[1] ⊗ T : SSet.{u}).map φ (σ.app _ x.1) := NatTrans.naturality_apply σ φ x.1
      have hi' : (σ.app _ ((A : SSet.{u}).map φ x).1).1 = endSimplex (op ⦋1⦌) i := by
        refine (congrArg Prod.fst hn).trans ?_
        exact (congrArg ((Δ[1] : SSet.{u}).map φ) hi).trans (map_endSimplex φ i)
      have hm : memberAt ((C ◁ snd Δ[1] K) ≫ F) x.1.2 = memberAt F (σ.app _ x.1).2.2 :=
        memberAt_restrict _ _ _
      rw [hm, (hends x i hi).1, homotopyTrace, TwoCells.component_eq_app]
      refine cast ?_ ((hGE i).terminal (σ.app _ x.1).2)
      refine congrArg (IsTerminalArrow _ _) ?_
      refine (TwoCells.component_eq_app _ _).trans
        (Eq.trans ?_ ((hends _ i hi').2 _).symm)
      exact congrArg (fun q => (E i).app _ (q, _)) (congrArg Prod.snd hn).symm
  have hσ : ∀ i, (D ◁ HomInitial.endMap i K) ≫ σ = HomInitial.endMap i T := fun i => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [σ, Category.assoc, lift_fst, whiskerLeft_snd_assoc, comp_const]
    · simp only [σ, Category.assoc, lift_snd, ← whiskerLeft_comp, lift_snd, whiskerLeft_id]
      rfl
  have hend : ∀ i d (y : T.obj d), (HomInitial.endMap i T).app d y = (endSimplex d i, y) :=
    fun _ _ _ => rfl
  refine ⟨H, ε, hH, fun i => SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_⟩
  have hz : σ.app d ((D ◁ HomInitial.endMap i K).app d y) = (endSimplex d i, y) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (hσ i) d) y).trans (hend i d y)
  have hy : ((D ◁ HomInitial.endMap i K).app d y) ∈ A.obj d := by
    change σ.app d _ ∈ (endsSub T).obj d
    rw [hz]
    exact endSimplex_mem_endsSub (T := T) i y
  let z : (A : SSet.{u}).obj d := ⟨(D ◁ HomInitial.endMap i K).app d y, hy⟩
  have h₁ : H.app d ((D ◁ HomInitial.endMap i K).app d y) = G₀.app d z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hHA d) z
  have h₂ := (hends z i (congrArg Prod.fst hz)).1
  have h₃ : (G i).app d (σ.app d z.1).2 = (G i).app d y :=
    congrArg (fun q => (G i).app d q) (congrArg Prod.snd hz)
  exact (ConcreteCategory.comp_apply _ _ _).trans (h₁.trans (h₂.trans h₃))

variable {X Y : PresentableObj.{w, u}}

/-- The opposites of the members of a family of accessible functors preserving small limits have
terminal arrows. -/
theorem hasTerminalArrows_memberAt_opFamily {G : Y.carrier ⊗ K ⟶ X.carrier}
    (hGr : ∀ k, IsRightMap.{w} (memberAt G k)) (k : K.op _⦋0⦌) :
    HasTerminalArrows (memberAt (opFamily G) k) :=
  forall_op_vertex (P := fun k => HasTerminalArrows (memberAt (opFamily G) k)) (fun k => by
    rw [memberAt_opFamily]
    exact hasTerminalArrows_op_of_isRightMap X.isPresentable Y.isPresentable (hGr k)) k

/-- A family of accessible functors preserving small limits is the family of right adjoints of
an adjoint family. -/
theorem exists_adjointFamily_right_eq (G : Y.carrier ⊗ K ⟶ X.carrier) (hG : IsInvertibleFamily G)
    (hGr : ∀ k, IsRightMap.{w} (memberAt G k)) : ∃ a : AdjointFamily X Y K, a.right = G := by
  have := SSet.JoyalHorn.quasicategory_op (S := X.carrier)
  have := SSet.JoyalHorn.quasicategory_op (S := Y.carrier)
  have hG' := isInvertibleFamily_opFamily hG
  obtain ⟨H, ε', h⟩ := exists_isCounitFamily hG' (hasTerminalArrows_memberAt_opFamily hGr)
  obtain ⟨F, rfl⟩ := exists_opFamily_eq H
  have hF : IsInvertibleFamily F := isInvertibleFamily_of_opFamily
    (h.isInvertibleFamily hG' (hasTerminalArrows_memberAt_opFamily hGr))
  have hFc : ∀ k, PreservesSmallColimits.{w} (memberAt F k) := fun k =>
    preservesSmallColimits_of_adjunction (h.nonempty_adjunction_of_opFamily hG k).some
  obtain ⟨ε, hε⟩ := exists_isCounitFamily_of_opFamily h hG fun k =>
    hasTerminalArrows_of_preservesSmallColimits X.isPresentable Y.isPresentable (hFc k)
  obtain ⟨ψ, hψ, -⟩ := exists_isMate hε
  exact ⟨{ left := F, right := G, mate := ψ, left_invertible := hF, left_cocontinuous := hFc
           right_invertible := hG, right_isRightMap := hGr, isMate := hψ }, rfl⟩

/-- The left adjoints of adjoint families with the same right adjoints are the ends of a family
of cocontinuous functors over the cylinder. -/
theorem exists_family_left_of_right_eq (a b : AdjointFamily X Y K) (hab : a.right = b.right) :
    ∃ F : X.carrier ⊗ (K ⊗ Δ[1]) ⟶ Y.carrier, IsInvertibleFamily F ∧
      (∀ k, PreservesSmallColimits.{w} (memberAt F k)) ∧
      (X.carrier ◁ ι₀) ≫ F = a.left ∧ (X.carrier ◁ ι₁) ≫ F = b.left := by
  have := SSet.JoyalHorn.quasicategory_op (S := X.carrier)
  have := SSet.JoyalHorn.quasicategory_op (S := Y.carrier)
  have hex : ∀ k, HasTerminalArrows (opFunctor.map (memberAt a.right k)) := fun k =>
    hasTerminalArrows_op_of_isRightMap X.isPresentable Y.isPresentable (a.right_isRightMap k)
  obtain ⟨εa, ha⟩ := a.isMate.isCounitFamily.exists_opFamily a.left_invertible hex
  obtain ⟨εb, hb⟩ := b.isMate.isCounitFamily.exists_opFamily b.left_invertible (hab ▸ hex)
  rw [← hab] at hb
  obtain ⟨H, ε, hH, hHe⟩ := exists_isCounitFamily_cylinder
    (isInvertibleFamily_opFamily a.right_invertible) ![opFamily b.left, opFamily a.left] ![εb, εa]
    (fun i => by fin_cases i; exacts [hb, ha])
  have hHi := hH.isInvertibleFamily
    (isInvertibleFamily_restrict (isInvertibleFamily_opFamily a.right_invertible) _) fun k => by
      rw [memberAt_restrict]
      exact hasTerminalArrows_memberAt_opFamily a.right_isRightMap _
  let ψ : (K ⊗ Δ[1]).op ⟶ Δ[1] ⊗ K.op := opCylinderInv K ≫ lift (snd _ _) (fst _ _)
  obtain ⟨F, hF⟩ := exists_opFamily_eq ((X.carrier.op ◁ ψ) ≫ H)
  have hψ₀ : opFunctor.map (ι₀ : K ⟶ _) ≫ ψ = HomInitial.endMap 1 K.op := by
    rw [← ι₁_opCylinder, Category.assoc, reassoc_of% opCylinder_opCylinderInv K, comp_lift]
    rfl
  have hψ₁ : opFunctor.map (ι₁ : K ⟶ _) ≫ ψ = HomInitial.endMap 0 K.op := by
    rw [← ι₀_opCylinder, Category.assoc, reassoc_of% opCylinder_opCylinderInv K, comp_lift]
    rfl
  have hFa : (X.carrier ◁ ι₀) ≫ F = a.left := by
    refine opFamily_injective ?_
    rw [opFamily_restrict, hF, ← whiskerLeft_comp_assoc, hψ₀]
    exact hHe 1
  have hFb : (X.carrier ◁ ι₁) ≫ F = b.left := by
    refine opFamily_injective ?_
    rw [opFamily_restrict, hF, ← whiskerLeft_comp_assoc, hψ₁]
    exact hHe 0
  refine ⟨F, isInvertibleFamily_of_opFamily (hF ▸ isInvertibleFamily_restrict hHi ψ),
    fun ⟨k, t⟩ => ?_, hFa, hFb⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases i
  · have h := a.left_cocontinuous k
    rw [← hFa, memberAt_restrict] at h
    exact h
  · have h := b.left_cocontinuous k
    rw [← hFb, memberAt_restrict] at h
    exact h

end InfinityCat
