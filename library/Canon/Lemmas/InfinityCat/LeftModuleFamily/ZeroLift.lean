import Canon.Lemmas.InfinityCat.LeftModuleFamily.Conservative
import Canon.Lemmas.InfinityCat.LeftModuleFamily.ExtensionOverZero
import Canon.Lemmas.InfinityCat.LeftModuleFamily.ModuleEnrichment
import Canon.Lemmas.InfinityCat.LeftModuleFamilyZeroSteps
import Canon.Lemmas.InfinityCat.SliceLifting

/-!
# Maps into the left modules over the set without points

A map into the fibre over the set without points is given by a family over the cut with a natural
family of coCartesian arrows from it to the algebra.  The object of the algebra and the arrows to
it come for free, since the objects over `{*}` form a contractible space, and so they also extend
from a simplicial subset.

See more: Lurie, *Higher algebra*, Section 4.2.2.

## Main results

* `InfinityCat.IsSymmetricMonoidal.isCoCartesianEdge_of_tgt_zero`
* `InfinityCat.leftModuleFamily.exists_extension_zero`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)

namespace InfinityCat

/-- An edge into an object over `{*}` is coCartesian. -/
theorem IsSymmetricMonoidal.isCoCartesianEdge_of_tgt_zero {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : IsSymmetricMonoidal q) (e : V _⦋1⦌) (h : q.app _ (V.δ 0 e) = NFin.pt 0) :
    IsCoCartesianEdge q e := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory V := quasicategory_of_innerFibration q
  obtain ⟨c, hc₁, hc₂, hc₃⟩ := hc.2 (V.δ 1 e) (q.app _ e) (δ_naturality_apply q 1 e).symm
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := hc₃.exists_two_simplex e hc₁.symm (NFin.{u}.σ 1 (q.app _ e))
    ((δ_comp_σ_succ_apply 1 _).trans hc₂.symm) (δ_comp_σ_self_apply 1 _)
  have hmem : V.δ 0 τ ∈ (fibre q (NFin.pt 0)).obj (op ⦋1⦌) := by
    refine mem_fibre_of_app_eq (SimplexCategory.σ 0) ?_
    rw [δ_naturality_apply, hτ]
    refine (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans ?_
    rw [← δ_naturality_apply, h]
    rfl
  rw [← hτ₁]
  refine IsCoCartesianEdge.long_of_triangle inferInstance τ (hτ₂ ▸ hc₃) ?_
  exact isCoCartesianEdge_of_isInvertibleEdge inferInstance (Edge.mk' _)
    ((isInvertibleEdge_iff_edge _).1 ((hq.isInvertibleEdge_fibre_zero
      (Edge.mk' (X := (fibre q (NFin.pt 0) : SSet.{u})) ⟨_, hmem⟩)).map (fibre q (NFin.pt 0)).ι))

/-- The cylinder of a family of arrows. -/
noncomputable abbrev arrowCylinder {T X : SSet.{u}} (a : T ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    T ⊗ Δ[1] ⟶ X :=
  (β_ T Δ[1]).hom ≫ uncurry a

/-- The ends of the cylinder of a family of arrows. -/
theorem ι₀_arrowCylinder {T X : SSet.{u}} (a : T ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    ι₀ ≫ arrowCylinder a = a ≫ arrowEnd X 0 := by
  conv_rhs => rw [← MonoidalClosed.curry_uncurry a, curry_arrowEnd]
  rw [← Category.assoc]
  rfl

/-- The other end of the cylinder of a family of arrows. -/
theorem ι₁_arrowCylinder {T X : SSet.{u}} (a : T ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    ι₁ ≫ arrowCylinder a = a ≫ arrowEnd X 1 := by
  conv_rhs => rw [← MonoidalClosed.curry_uncurry a, curry_arrowEnd]
  rw [← Category.assoc]
  rfl

/-- Cylinders commute with maps of the parameters. -/
theorem whiskerRight_arrowCylinder {T T' X : SSet.{u}} (f : T' ⟶ T)
    (a : T ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    (f ▷ Δ[1]) ≫ arrowCylinder a = arrowCylinder (f ≫ a) := by
  rw [arrowCylinder, arrowCylinder, MonoidalClosed.uncurry_natural_left,
    BraidedCategory.braiding_naturality_left_assoc]

namespace leftModuleFamily

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌)

/-- The two families of arrows of the left modules. -/
noncomputable abbrev algebraArrows (q : V ⟶ NFin.{u}) (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V)
    (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌) :
    NDelta.{u} 1 ⊗ leftModuleFamily q s r A ⟶ (ihom (Δ[1] : SSet.{u})).obj V :=
  evaluation q s r A ≫ snd _ _ ≫ fst _ _

/-- The families of arrows from the left modules to their objects of `q`. -/
noncomputable abbrev objectArrows (q : V ⟶ NFin.{u}) (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V)
    (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌) :
    NDelta.{u} 1 ⊗ leftModuleFamily q s r A ⟶ (ihom (Δ[1] : SSet.{u})).obj V :=
  evaluation q s r A ≫ snd _ _ ≫ snd _ _

/-- Over the set without points the map to forgetting the steps ends at the empty set. -/
theorem const_forgetSteps_end {B : SSet.{u}} :
    ((NDelta.{u} 1 ◁ (SSet.const (NMarked.pt 0) : B ⟶ NMarked.{u} Unit)) ≫
        nervePairArrow (MarkedFin.forgetSteps.{u} ())) ≫ arrowEnd NFin.{u} 1 =
      SSet.const (NFin.pt 0) := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (nervePairArrow_arrowEnd_one (MarkedFin.forgetSteps.{u} ()))).trans ?_
  ext d x
  exact Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (funext fun i => i.elim0)

/-- **Maps into the left modules over the set without points**, relative to a simplicial
subset. -/
theorem exists_extension_zero (h : IsCommutativeModule q s r) {B : SSet.{u}} (S : B.Subcomplex)
    (u₀ : (S : SSet.{u}) ⟶ fibre (toBase q s r A) (NMarked.pt 0))
    (G : NDelta.{u} 1 ⊗ B ⟶ M) (hG : G ≫ s = fst _ _ ≫ NMarked.cut)
    (P : NDelta.{u} 1 ⊗ B ⟶ (coCartesianArrows q : SSet.{u}))
    (hP₀ : P ≫ (coCartesianArrows q).ι ≫ arrowEnd V 0 = G ≫ r)
    (hP₁ : P ≫ (coCartesianArrows q).ι ≫ arrowEnd V 1 = fst _ _ ≫ algebraFamily q A)
    (hPq : P ≫ (coCartesianArrows q).ι ≫ (ihom (Δ[1] : SSet.{u})).map q =
      fst _ _ ≫ curry (snd _ _ ≫ NDelta.cut 1))
    (hG₀ : (NDelta.{u} 1 ◁ (u₀ ≫ (fibre (toBase q s r A) (NMarked.pt 0)).ι)) ≫
      value q s r A = (NDelta.{u} 1 ◁ S.ι) ≫ G)
    (hP : (NDelta.{u} 1 ◁ (u₀ ≫ (fibre (toBase q s r A) (NMarked.pt 0)).ι)) ≫
      algebraArrows q s r A = (NDelta.{u} 1 ◁ S.ι) ≫ P ≫ (coCartesianArrows q).ι)
    (hcart : ∀ (b : B _⦋0⦌) e, NDelta.IsLastVertexEdge e →
      IsCoCartesianEdge s (G.app _ (e, B.σ 0 b))) :
    ∃ u : B ⟶ fibre (toBase q s r A) (NMarked.pt 0), S.ι ≫ u = u₀ ∧
      (NDelta.{u} 1 ◁ (u ≫ (fibre (toBase q s r A) (NMarked.pt 0)).ι)) ≫ value q s r A = G ∧
      (NDelta.{u} 1 ◁ (u ≫ (fibre (toBase q s r A) (NMarked.pt 0)).ι)) ≫
        algebraArrows q s r A = P ≫ (coCartesianArrows q).ι := by
  have hq := h.isSymmetricMonoidal
  let g : B ⟶ NMarked.{u} Unit := SSet.const (NMarked.pt 0)
  let w : (S : SSet.{u}) ⟶ leftModuleFamily q s r A :=
    u₀ ≫ (fibre (toBase q s r A) (NMarked.pt 0)).ι
  have hw : w ≫ toBase q s r A = S.ι ≫ g := by
    rw [Category.assoc, fibre_ι_comp, comp_const, comp_const]
  have hpt : NMarked.collapse.{u}.app (op ⦋0⦌) (NMarked.pt (ι := Unit) 0) = NFin.pt 0 :=
    ComposableArrows.ext₀ rfl
  have hgc : g ≫ NMarked.collapse = SSet.const (NFin.pt 0) := by rw [const_comp, hpt]
  -- the objects of the algebra
  obtain ⟨c, hc₀, hcq⟩ := hq.exists_extension_over_zero S (w ≫ toAlgebra q s r A)
    (SSet.const (NFin.pt 0)) (by
      rw [Category.assoc, toAlgebra_comp, reassoc_of% hw, hgc])
    (fun n b _ => SSet.const_app_vertex _ _)
  -- the arrows to them
  let T := NDelta.{u} 1 ⊗ B
  let F : T ⟶ (ihom (Δ[1] : SSet.{u})).obj NFin.{u} :=
    (NDelta.{u} 1 ◁ g) ≫ nervePairArrow (MarkedFin.forgetSteps.{u} ())
  have hgs : (NDelta.{u} 1 ◁ g) ≫ uncurry (NMarked.addSteps ()) = fst _ _ ≫ NMarked.cut.{u} := by
    rw [← NMarked.const_addSteps, comp_lift_assoc, Category.comp_id, comp_const]
    refine congrArg (· ≫ uncurry (NMarked.addSteps ())) ?_
    ext d x <;> rfl
  have hF₀ : F ≫ arrowEnd NFin.{u} 0 = G ≫ r ≫ q := by
    rw [h.comp_eq, reassoc_of% hG, ← reassoc_of% hgs, uncurry_addSteps]
    refine (Category.assoc _ _ _).trans ?_
    exact congrArg (_ ≫ ·) (nervePairArrow_arrowEnd_zero (MarkedFin.forgetSteps.{u} ()))
  let T' : T.Subcomplex := S.preimage (snd _ _)
  let j : (T' : SSet.{u}) ⟶ NDelta.{u} 1 ⊗ (S : SSet.{u}) :=
    lift (T'.ι ≫ fst _ _) (Subcomplex.lift (T'.ι ≫ snd _ _) (by
      rintro d _ ⟨x, rfl⟩
      exact x.2))
  have hj : j ≫ (NDelta.{u} 1 ◁ S.ι) = T'.ι := by
    ext d x <;> rfl
  let a := j ≫ (NDelta.{u} 1 ◁ w) ≫ objectArrows q s r A
  have hev : (NDelta.{u} 1 ◁ w) ≫ objectArrows q s r A ≫ arrowEnd V 0 =
      (NDelta.{u} 1 ◁ w) ≫ value q s r A ≫ r ∧
    (NDelta.{u} 1 ◁ w) ≫ objectArrows q s r A ≫ arrowEnd V 1 =
      snd _ _ ≫ w ≫ toAlgebra q s r A ∧
    (NDelta.{u} 1 ◁ w) ≫ objectArrows q s r A ≫ (ihom (Δ[1] : SSet.{u})).map q =
      (NDelta.{u} 1 ◁ S.ι) ≫ F := by
    have e := fun {d : SimplexCategoryᵒᵖ} (y : (NDelta.{u} 1 ⊗ (S : SSet.{u})).obj d) =>
      congrArg (fun φ : NDelta.{u} 1 ⊗ leftModuleFamily q s r A ⟶ _ =>
        φ.app d ((NDelta.{u} 1 ◁ w).app d y))
        (evaluation_edges (q := q) (s := s) (r := r) (A := A))
    refine ⟨SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_,
      SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_,
      SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_⟩
    · exact (congrArg (fun z => z.2.1) (e y) :)
    · exact (congrArg (fun z => z.2.2.2) (e y) :)
    · refine (congrArg (fun z => z.2.2.1) (e y) :).trans ?_
      exact congrArg ((nervePairArrow (MarkedFin.forgetSteps.{u} ())).app d) (Prod.ext rfl
        ((congrArg (fun φ : (S : SSet.{u}) ⟶ NMarked.{u} Unit => φ.app d y.2) hw) :))
  obtain ⟨f, hf₀, hf₁, hf⟩ := exists_glueEnds T' (G := arrowCylinder a) (g₀ := G ≫ r)
    (g₁ := snd _ _ ≫ c)
    (by
      rw [ι₀_arrowCylinder]
      refine (Category.assoc j _ _).trans ((congrArg (j ≫ ·)
        ((Category.assoc _ _ _).trans hev.1)).trans ?_)
      exact (congrArg (j ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ r) hG₀).trans (Category.assoc _ _ _)))).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ G ≫ r) hj)))
    (by
      rw [ι₁_arrowCylinder]
      refine (Category.assoc j _ _).trans ((congrArg (j ≫ ·)
        ((Category.assoc _ _ _).trans hev.2.1)).trans ?_)
      rw [← hc₀, ← whiskerLeft_snd_assoc, reassoc_of% hj])
  let Z : (T ⊗ Δ[1]).Subcomplex := T'.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hends : ∀ d (t : T.obj d) (i : Fin 2), (t, endSimplex d i) ∈ Z.obj d := fun d t i =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  have hv : f ≫ q = Z.ι ≫ arrowCylinder F := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_
    obtain ⟨⟨t, u⟩, hy⟩ := y
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hy with ht | hk
    · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
      fin_cases i
      · refine (congrArg (q.app d) (hf₀ d _ rfl)).trans ?_
        exact (congrArg (fun φ : T ⟶ NFin.{u} => φ.app d t)
          ((Category.assoc G r q).trans (hF₀.symm.trans (ι₀_arrowCylinder F).symm)) :)
      · refine (congrArg (q.app d) (hf₁ d _ rfl)).trans ?_
        refine (congrArg (fun φ : T ⟶ NFin.{u} => φ.app d t)
          (?_ : (snd _ _ ≫ c) ≫ q = ι₁ ≫ arrowCylinder F) :)
        rw [ι₁_arrowCylinder, Category.assoc, hcq, comp_const]
        exact const_forgetSteps_end.symm
    · refine (congrArg (q.app d) (hf d _ hk)).trans ?_
      refine (congrArg (fun φ : (T' : SSet.{u}) ⊗ Δ[1] ⟶ NFin.{u} => φ.app d (⟨t, hk⟩, u))
        (?_ : arrowCylinder a ≫ q = (T'.ι ▷ Δ[1]) ≫ arrowCylinder F) :)
      rw [whiskerRight_arrowCylinder, Category.assoc, ← MonoidalClosed.uncurry_natural_right]
      refine congrArg arrowCylinder ((Category.assoc j _ _).trans ((congrArg (j ≫ ·)
        ((Category.assoc _ _ _).trans hev.2.2)).trans ?_))
      rw [reassoc_of% hj]
  obtain ⟨E, hE, hEq⟩ := hq.exists_extension_over_zero Z f (arrowCylinder F) hv
    (fun n b hb => by
      obtain ⟨t, u⟩ := b
      obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective
        ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op u)
      have hlast : i = 1 := by
        refine Fin.eq_one_of_ne_zero i fun h0 => hb ((Subcomplex.mem_unionProd_iff _ _ _).2
          (Or.inl ?_))
        have hu : u = endSimplex (op ⦋n⦌) 0 := SSet.stdSimplex.ext _ _ fun k => by
          have hk : stdSimplex.asOrderHom u (Fin.last n) = i :=
            (congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ => stdSimplex.asOrderHom z 0) hi).symm
          exact Fin.ext (Nat.le_zero.1 ((Fin.le_def.1 ((stdSimplex.asOrderHom u).monotone
            (Fin.le_last k))).trans_eq (congrArg Fin.val (hk.trans h0))))
        rw [hu]
        exact (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])
      subst hlast
      refine Eq.trans ?_ (congrArg (fun φ : T ⟶ NFin.{u} => φ.app _
        (T.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op t))
          ((ι₁_arrowCylinder F).trans const_forgetSteps_end) |>.trans (SSet.const_app_vertex _ _))
      exact congrArg (fun z => (arrowCylinder F).app _ (_, z)) hi.symm)
  have hι : ∀ i : Fin 2, (lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm i))) ≫ E =
      (![G ≫ r, snd _ _ ≫ c] : Fin 2 → (T ⟶ V)) i := fun i => by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_
    refine (congrArg (fun φ : (Z : SSet.{u}) ⟶ V => φ.app d ⟨(t, endSimplex d i), hends d t i⟩)
      hE :).trans ?_
    fin_cases i
    exacts [hf₀ d _ rfl, hf₁ d _ rfl]
  let E' : T ⟶ (ihom (Δ[1] : SSet.{u})).obj V := curry ((β_ _ _).hom ≫ E)
  have hE' : arrowCylinder E' = E := by
    simp only [arrowCylinder, E', MonoidalClosed.uncurry_curry, SymmetricCategory.symmetry_assoc]
  have hE₀ : E' ≫ arrowEnd V 0 = G ≫ r := by rw [← ι₀_arrowCylinder, hE']; exact hι 0
  have hE₁ : E' ≫ arrowEnd V 1 = snd _ _ ≫ c := by rw [← ι₁_arrowCylinder, hE']; exact hι 1
  have hEF : E' ≫ (ihom (Δ[1] : SSet.{u})).map q = F := by
    rw [← MonoidalClosed.curry_natural_right, Category.assoc, hEq, arrowCylinder,
      SymmetricCategory.symmetry_assoc, MonoidalClosed.curry_uncurry]
  have hmem : Subcomplex.range E' ≤ coCartesianArrows q := range_le_fullSubcomplex _ fun t => by
    change IsCoCartesianEdge q (ihomEdge _)
    refine hq.isCoCartesianEdge_of_tgt_zero _ ?_
    rw [← arrowOf_edge, (arrowOf _).tgt_eq]
    exact (congrArg (fun φ : T ⟶ NFin.{u} => φ.app (op ⦋0⦌) t)
      ((congrArg (· ≫ q) hE₁).trans ((Category.assoc _ _ _).trans
        ((congrArg (snd _ _ ≫ ·) hcq).trans (comp_const _ _)))) :).trans
      (SSet.const_app_vertex _ _)
  let E₂ : T ⟶ (coCartesianArrows q : SSet.{u}) := Subcomplex.lift E' hmem
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_lift (A := A) h.isWeakEnrichment g c G P E₂
    (hcq.trans hgc.symm)
    (hG.trans hgs.symm)
    (by
      have hk : fst _ _ ≫ curry (snd _ _ ≫ NDelta.cut.{u} 1) =
          (NDelta.{u} 1 ◁ g) ≫ nervePairArrow (MarkedFin.keepSteps.{u} ()) := by
        refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
        exact (congrArg (fun φ : NDelta.{u} 1 ⟶ _ => φ.app d x.1)
          const_nervePairArrow_keepSteps.{u}).symm
      rw [edgeSides, comp_lift, comp_lift, comp_lift, comp_lift, hP₀, hP₁, hPq, hk]
      rfl)
    (by
      have hι₂ : E₂ ≫ (coCartesianArrows q).ι = E' := Subcomplex.lift_ι _ _
      rw [edgeSides, reassoc_of% hι₂, comp_lift, comp_lift, hE₀, hE₁, hEF]
      rfl)
    hcart
  let u : B ⟶ fibre (toBase q s r A) (NMarked.pt 0) :=
    Subcomplex.lift l (range_le_fibre _ _ _ hl₁)
  have hlv : (NDelta.{u} 1 ◁ l) ≫ value q s r A = G := by
    rw [← Category.assoc, hl₃, lift_fst]
  have hlP : (NDelta.{u} 1 ◁ l) ≫ algebraArrows q s r A = P ≫ (coCartesianArrows q).ι := by
    rw [reassoc_of% hl₃, lift_snd_assoc, Category.assoc, tensorHom_fst, lift_fst_assoc]
  refine ⟨u, ?_, ?_, ?_⟩
  · refine (cancel_mono (fibre (toBase q s r A) (NMarked.pt 0)).ι).1 ?_
    rw [Category.assoc, Subcomplex.lift_ι]
    refine (hom_ext ?_ ?_ ?_).symm
    · rw [Category.assoc S.ι, hl₁]
      exact hw
    · rw [Category.assoc S.ι, hl₂]
      exact hc₀.symm
    · have hlE : (NDelta.{u} 1 ◁ l) ≫ objectArrows q s r A = E' := by
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _ ≫ snd _ _) hl₃).trans ?_)
        simp only [lift_snd_assoc, Category.assoc, tensorHom_snd]
        exact Subcomplex.lift_ι _ _
      have key : (T'.ι ▷ Δ[1]) ≫ E = arrowCylinder a := by
        refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_
        exact (congrArg (fun φ : (Z : SSet.{u}) ⟶ V => φ.app d
          ⟨(y.1.1, y.2), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr y.1.2)⟩) hE :).trans
            (hf d _ y.1.2)
      have key' : T'.ι ≫ E' = a := by
        refine (MonoidalClosed.curry_natural_left _ _).symm.trans ?_
        rw [BraidedCategory.braiding_naturality_right_assoc, key, arrowCylinder,
          SymmetricCategory.symmetry_assoc, MonoidalClosed.curry_uncurry]
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨k, b⟩ =>
        Prod.ext ?_ (Prod.ext ?_ ?_)
      · exact (congrArg (fun φ : NDelta.{u} 1 ⊗ (S : SSet.{u}) ⟶ M => φ.app d (k, b))
          ((congrArg (_ ≫ ·) hlv).trans hG₀.symm) :).symm
      · exact (congrArg (fun φ : NDelta.{u} 1 ⊗ (S : SSet.{u}) ⟶ _ => φ.app d (k, b))
          ((congrArg (_ ≫ ·) hlP).trans hP.symm) :).symm
      · exact (congrArg (fun φ : (T' : SSet.{u}) ⟶ _ => φ.app d ⟨(k, b.1), b.2⟩) key' :).symm.trans
          (congrArg (fun φ : T ⟶ (ihom (Δ[1] : SSet.{u})).obj V => φ.app d (k, b.1)) hlE :).symm
  · rw [Subcomplex.lift_ι, hlv]
  · rw [Subcomplex.lift_ι, hlP]

end leftModuleFamily

end InfinityCat
