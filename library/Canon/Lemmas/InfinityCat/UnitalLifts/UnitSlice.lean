import Canon.InfinityCat.AlgebraUnit
import Canon.Lemmas.InfinityCat.CoCartesianColimit
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowEnds
import Canon.Lemmas.InfinityCat.UniversalArrowInitial
import Canon.Lemmas.LanglandsTheory.Tori.IsofibrationBaseChange
import Canon.Lemmas.FurtherNotions.SelfModule.Restriction

/-!
# Operations without inputs are maps out of the unit object

In a symmetric monoidal infinity-category there is a universal operation without inputs, whose
target is the unit object.  Following it by a map out of the unit object gives every operation
without inputs, in an essentially unique way: the operations without inputs form, over their
targets, the slice under the unit object.

See more: Lurie, *Higher algebra*, Section 4.8.2.

## Main results

* `InfinityCat.isPullback_nullaryOperations`: operations without inputs are the arrows out of
  objects over the set without points.
* `InfinityCat.SymmetricMonoidalInfinityCategory.exists_isEquivalence_nullaryOperations`: the
  equivalence with the slice under the unit object.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)

namespace InfinityCat

/-- An edge of pointed finite sets out of the set without points is given by its target. -/
theorem NFin.edge_ext_of_src_zero {e e' : NFin.{u} _⦋1⦌} (h : NFin.{u}.δ 0 e = NFin.{u}.δ 0 e')
    (h₁ : NFin.{u}.δ 1 e = NFin.pt 0) (h₁' : NFin.{u}.δ 1 e' = NFin.pt 0) : e = e' := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨x', y', f', rfl⟩ := ComposableArrows.mk₁_surjective e'
  obtain rfl : y = y' := congrArg (fun s : ComposableArrows FinPtd.{u} 0 => s.obj 0) h
  obtain rfl : x = FinPtd.of 0 := congrArg (fun s : ComposableArrows FinPtd.{u} 0 => s.obj 0) h₁
  obtain rfl : x' = FinPtd.of 0 := congrArg (fun s : ComposableArrows FinPtd.{u} 0 => s.obj 0) h₁'
  exact congrArg ComposableArrows.mk₁ (funext fun i => i.elim0)

/-- A family of edges of pointed finite sets out of the set without points is given by its
targets. -/
theorem NFin.cylinder_ext_of_start_zero {K : SSet.{u}} {f g : K ⊗ Δ[1] ⟶ NFin.{u}}
    (hf : ι₀ ≫ f = SSet.const (NFin.pt 0)) (hg : ι₀ ≫ g = SSet.const (NFin.pt 0))
    (h : ι₁ ≫ f = ι₁ ≫ g) : f = g := by
  have : NFin.{u}.IsStrictSegal := inferInstanceAs (nerve FinPtd.{u}).IsStrictSegal
  refine cylinder_hom_ext (hf.trans hg.symm) h fun k => NFin.edge_ext_of_src_zero ?_ ?_ ?_
  · exact (homotopyEdge f k).tgt_eq.trans ((congrArg (fun φ : K ⟶ NFin.{u} => φ.app _ k) h).trans
      (homotopyEdge g k).tgt_eq.symm)
  · exact (homotopyEdge f k).src_eq.trans (congrArg (fun φ : K ⟶ NFin.{u} => φ.app _ k) hf)
  · exact (homotopyEdge g k).src_eq.trans (congrArg (fun φ : K ⟶ NFin.{u} => φ.app _ k) hg)

/-- The ends of the arrow from `{*}` to `{*, 1}`. -/
theorem unitArrow_end (i : Fin 2) :
    (arrowEnd NFin.{u} i).app _ (homVertexEquiv Δ[1] NFin.{u} unitArrow) = NFin.pt i := by
  have h : (arrowEnd NFin.{u} i).app _ (homVertexEquiv Δ[1] NFin.{u} unitArrow) =
      unitArrow.app _ (stdSimplex.obj₀Equiv.symm i) :=
    congrArg (unitArrow.{u}.app _) (stdSimplex.obj₀Equiv.injective rfl)
  rw [h]
  fin_cases i
  · exact (yonedaEquiv_symm_app_zero _).trans (NFin.fold.{u} 0).src_eq
  · exact (yonedaEquiv_symm_app_one _).trans (NFin.fold.{u} 0).tgt_eq

/-- A family of arrows of pointed finite sets out of the set without points is given by its
targets. -/
theorem NFin.arrow_ext_of_start_zero {K : SSet.{u}} {f g : K ⟶ (ihom Δ[1]).obj NFin.{u}}
    (hf : f ≫ arrowEnd _ 0 = SSet.const (NFin.pt 0))
    (hg : g ≫ arrowEnd _ 0 = SSet.const (NFin.pt 0))
    (h : f ≫ arrowEnd _ 1 = g ≫ arrowEnd _ 1) : f = g := by
  have e (k : K ⟶ (ihom Δ[1]).obj NFin.{u}) :
      curry (lift (snd Δ[1] K) (fst Δ[1] K) ≫ lift (snd K Δ[1]) (fst K Δ[1]) ≫ uncurry k) = k := by
    rw [← Category.assoc, comp_lift, lift_fst, lift_snd, lift_fst_snd, Category.id_comp,
      MonoidalClosed.curry_uncurry]
  have e' (k : K ⟶ (ihom Δ[1]).obj NFin.{u}) (i : Fin 2) :
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
        lift (snd K Δ[1]) (fst K Δ[1]) ≫ uncurry k = k ≫ arrowEnd _ i := by
    rw [← arrowsFrom.comp_arrowEnd, e]
  rw [← e f, ← e g]
  refine congrArg (fun H => curry (lift (snd Δ[1] K) (fst Δ[1] K) ≫ H)) ?_
  exact NFin.cylinder_ext_of_start_zero ((e' f 0).trans hf) ((e' g 0).trans hg)
    ((e' f 1).trans (h.trans (e' g 1).symm))

/-- Operations without inputs are the arrows from the fibre over `{*}` to the fibre over
`{*, 1}`. -/
theorem isPullback_nullaryOperations {P : SSet.{u}} (q : P ⟶ NFin.{u}) :
    ∃ e : (nullaryOperations q : SSet.{u}) ⟶
        (fibre q (NFin.pt 0) : SSet.{u}) ⊗ (fibre q (NFin.pt 1) : SSet.{u}),
      IsPullback (nullaryOperations q).ι e (lift (arrowEnd P 0) (arrowEnd P 1))
        ((fibre q (NFin.pt 0)).ι ⊗ₘ (fibre q (NFin.pt 1)).ι) := by
  have h (i : Fin 2) : ((nullaryOperations q).ι ≫ arrowEnd P i) ≫ q =
      SSet.const (NFin.pt i) := by
    rw [Category.assoc, ← map_arrowEnd, ← Category.assoc, nullaryOperations, fibre_ι_comp,
      const_comp, unitArrow_end]
  refine ⟨lift (Subcomplex.lift _ (range_le_fibre q _ _ (h 0)))
    (Subcomplex.lift _ (range_le_fibre q _ _ (h 1))), ⟨by simp⟩, ⟨?_⟩⟩
  have h₀ (s : PullbackCone (lift (arrowEnd P 0) (arrowEnd P 1))
      ((fibre q (NFin.pt 0)).ι ⊗ₘ (fibre q (NFin.pt 1)).ι)) :
      s.fst ≫ arrowEnd P 0 = (s.snd ≫ fst _ _) ≫ (fibre q (NFin.pt 0)).ι := by
    simpa using congrArg (· ≫ fst _ _) s.condition
  have h₁ (s : PullbackCone (lift (arrowEnd P 0) (arrowEnd P 1))
      ((fibre q (NFin.pt 0)).ι ⊗ₘ (fibre q (NFin.pt 1)).ι)) :
      s.fst ≫ arrowEnd P 1 = (s.snd ≫ snd _ _) ≫ (fibre q (NFin.pt 1)).ι := by
    simpa using congrArg (· ≫ snd _ _) s.condition
  refine PullbackCone.IsLimit.mk _ (fun s => Subcomplex.lift s.fst (range_le_fibre _ _ _
    (NFin.arrow_ext_of_start_zero ?_ ?_ ?_))) (fun s => Subcomplex.lift_ι _ _) (fun s => ?_)
    fun s m hm _ => ?_
  · rw [Category.assoc, map_arrowEnd, ← Category.assoc, h₀, Category.assoc, fibre_ι_comp,
      comp_const]
  · rw [const_comp, unitArrow_end]
    rfl
  · rw [Category.assoc, map_arrowEnd, ← Category.assoc, h₁, Category.assoc, fibre_ι_comp,
      comp_const, const_comp, unitArrow_end]
    rfl
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (cancel_mono (fibre q (NFin.pt 0)).ι).1 (Eq.trans ?_ (h₀ s))
      rw [Category.assoc, Category.assoc, lift_fst_assoc, Subcomplex.lift_ι, ← Category.assoc]
      exact congrArg (· ≫ arrowEnd P 0) (Subcomplex.lift_ι _ _)
    · refine (cancel_mono (fibre q (NFin.pt 1)).ι).1 (Eq.trans ?_ (h₁ s))
      rw [Category.assoc, Category.assoc, lift_snd_assoc, Subcomplex.lift_ι, ← Category.assoc]
      exact congrArg (· ≫ arrowEnd P 1) (Subcomplex.lift_ι _ _)
  · rw [← cancel_mono (nullaryOperations q).ι]
    exact hm.trans (Subcomplex.lift_ι _ _).symm

/-- In a symmetric monoidal infinity-category the operations without inputs are the arrows out of
any one object over the set without points. -/
theorem exists_isEquivalence_underObjects {P : SSet.{u}} {q : P ⟶ NFin.{u}}
    (hq : IsSymmetricMonoidal q) (z : (fibre q (NFin.pt 0) : SSet.{u}) _⦋0⦌) :
    ∃ u : underObjects (fibre q (NFin.pt 1)).ι z.1 ⟶ (nullaryOperations q : SSet.{u}),
      IsEquivalence u ∧ u ≫ (nullaryOperations q).ι = pullback.fst _ _ := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have := hq.isCoCartesianFibration.1
  have : Quasicategory P := quasicategory_of_innerFibration q
  have h₀ := FurtherNotions.isEquivalence_fibre_zero hq
  have := h₀.1
  have := h₀.2.1
  have : Quasicategory (fibre q (NFin.pt 1) : SSet.{u}) := quasicategory_fibre _ _
  have := quasicategory_tensorObj (𝟙_ SSet.{u}) (fibre q (NFin.pt 1) : SSet.{u})
  have hs : IsEquivalence (snd (fibre q (NFin.pt 0) : SSet.{u}) (fibre q (NFin.pt 1) : SSet.{u})) :=
    (congrArg IsEquivalence (whiskerRight_snd _ _)).mp
      ((h₀.whiskerRight (fibre q (NFin.pt 1) : SSet.{u})).comp (isEquivalence_of_isIso (λ_ _).hom))
  have hz : IsEquivalence (lift (SSet.const z) (𝟙 (fibre q (NFin.pt 1) : SSet.{u}))) :=
    hs.of_comp_right (by rw [lift_snd]; exact isEquivalence_of_isIso _)
  obtain ⟨e, sq⟩ := isPullback_nullaryOperations q
  have w : lift (SSet.const z) (𝟙 (fibre q (NFin.pt 1) : SSet.{u})) ≫
      ((fibre q (NFin.pt 0)).ι ⊗ₘ (fibre q (NFin.pt 1)).ι) =
        lift (SSet.const z.1) (fibre q (NFin.pt 1)).ι := by
    rw [lift_map, Category.id_comp, const_comp]
    rfl
  let sq' := IsPullback.of_hasPullback (lift (arrowEnd P 0) (arrowEnd P 1))
    (lift (SSet.const z.1) (fibre q (NFin.pt 1)).ι)
  refine ⟨sq.lift (pullback.fst _ _) (pullback.snd _ _ ≫ lift (SSet.const z) (𝟙 _))
    (by rw [Category.assoc, w, pullback.condition]), ?_, sq.lift_fst _ _ _⟩
  exact LanglandsTheory.isEquivalence_of_isPullback_precomp
    (LanglandsTheory.isEquivalence_pullbackPrecomp (isIsofibration_arrowEnds P) hz _) sq' sq w.symm _
    (sq.lift_fst _ _ _) (sq.lift_snd _ _ _)

/-- A coCartesian edge from an object over the set without points is initial among the arrows from
that object to the fibre over `{*, 1}`. -/
theorem isStronglyInitial_ofEdge_of_isCoCartesianEdge {P : SSet.{u}} {q : P ⟶ NFin.{u}}
    [Quasicategory P] [InnerFibration q] {z : (fibre q (NFin.pt 0) : SSet.{u}) _⦋0⦌}
    {x : (fibre q (NFin.pt 1) : SSet.{u}) _⦋0⦌} (e : Edge z.1 ((fibre q (NFin.pt 1)).ι.app _ x))
    (he : IsCoCartesianEdge q e.edge) : IsStronglyInitial (underObjects.ofEdge e) := by
  intro n σ hσ
  have hz : q.app _ z.1 = NFin.pt 0 := (vertex_mem_fibre_iff _ _ _).1 z.2
  let b := underObjects.toArrowsUnder (fibre q (NFin.pt 1)).ι z.1
  have hb {Z : SSet.{u}} (f : Z ⟶ underObjects (fibre q (NFin.pt 1)).ι z.1) :
      underObjects.homotopy (f ≫ b) = underObjects.homotopy f := by
    rw [underObjects.homotopy_comp, show underObjects.homotopy b = _ from
      underObjects.homotopy_mk _ _ _ _, ← underObjects.homotopy_comp, Category.comp_id]
  have hbb : b ≫ underObjects.base (𝟙 P) z.1 =
      underObjects.base _ _ ≫ (fibre q (NFin.pt 1)).ι := underObjects.mk_base _ _ _ _
  have hw : IsCoCartesianEdge q (homotopyEdge (underObjects.homotopy
      (𝟙 (underObjects (𝟙 P) z.1))) (b.app _ (underObjects.ofEdge e))).edge := by
    refine (congrArg (IsCoCartesianEdge q) ?_).mp he
    refine Eq.trans ?_ (component_eq_app_σ _ _)
    have h : SSet.const (b.app _ (underObjects.ofEdge e)) ▷ Δ[1] ≫
        underObjects.homotopy (𝟙 (underObjects (𝟙 P) z.1)) =
          snd (Δ[1] : SSet.{u}) Δ[1] ≫ SSet.yonedaEquiv.symm e.edge := by
      rw [← underObjects.homotopy_comp, Category.comp_id, ← const_comp, hb,
        underObjects.homotopy_const_ofEdge]
    refine (SSet.yonedaEquiv.apply_symm_apply e.edge).symm.trans (congrArg SSet.yonedaEquiv ?_)
    have h' := congrArg (lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ ·) h
    simpa only [lift_whiskerRight_assoc, lift_snd_assoc, Category.id_comp] using h'.symm
  let f : Edge (NFin.pt.{u} 0) ((𝟙 NFin.{u} : _ ⟶ _).app _ (NFin.pt 1)) := NFin.fold 0
  have hf (K : SSet.{u}) : (SSet.const (underObjects.ofEdge f) : K ⟶ _) ≫
      underObjects.base _ _ = SSet.const (NFin.pt 1) := by
    rw [const_comp]
    exact congrArg SSet.const (underObjects.base_ofEdge f)
  have hq : (fibre q (NFin.pt 1)).ι ≫ q = SSet.const (NFin.pt 1) := fibre_ι_comp _ _
  have hσq : (σ ≫ b) ≫ underObjects.postcompTo q hz =
      ∂Δ[n + 1].ι ≫ SSet.const (underObjects.ofEdge f) := by
    have h₁ : ((σ ≫ b) ≫ underObjects.postcompTo q hz) ≫ underObjects.base _ _ =
        (∂Δ[n + 1].ι ≫ SSet.const (underObjects.ofEdge f)) ≫ underObjects.base _ _ := by
      rw [underObjects.comp_postcompTo_base, Category.assoc σ, hbb, comp_const, hf, Category.assoc,
        Category.assoc, hq, comp_const, comp_const]
    refine underObjects.hom_ext h₁ (NFin.cylinder_ext_of_start_zero (underObjects.homotopy_ends _).1
      (underObjects.homotopy_ends _).1 ?_)
    rw [(underObjects.homotopy_ends _).2, (underObjects.homotopy_ends _).2, h₁]
  obtain ⟨l, hl, hlq⟩ := underObjects.isInitialOver_postcompTo_of_isCoCartesianEdge hz hw n (σ ≫ b)
    _ hσq (congrArg (b.app _) hσ)
  have h₁ : (l ≫ underObjects.base (𝟙 P) z.1) ≫ q = SSet.const (NFin.pt 1) := by
    rw [← underObjects.comp_postcompTo_base hz, hlq, hf]
  let sq := underObjects.isPullback_toArrowsUnder (fibre q (NFin.pt 1)).ι z.1
  refine ⟨sq.lift l (Subcomplex.lift _ (range_le_fibre _ _ _ h₁)) (Subcomplex.lift_ι _ _).symm,
    sq.hom_ext ?_ ?_⟩
  · rw [Category.assoc, sq.lift_fst, hl]
  · refine (cancel_mono (fibre q (NFin.pt 1)).ι).1 ?_
    rw [Category.assoc ∂Δ[n + 1].ι, sq.lift_snd, Category.assoc, Subcomplex.lift_ι,
      ← Category.assoc, hl, Category.assoc, hbb, Category.assoc]

/-- The arrow of the object under a vertex given by an edge is the edge. -/
theorem ihomEdge_fst_ofEdge {C D : SSet.{u}} {G : D ⟶ C} {c : C _⦋0⦌} {d : D _⦋0⦌}
    (e : Edge c (G.app _ d)) :
    ihomEdge ((pullback.fst _ _ : underObjects G c ⟶ _).app _ (underObjects.ofEdge e)) =
      e.edge := by
  rw [ihomEdge_app, ← SSet.yonedaEquiv.apply_symm_apply e.edge]
  refine congrArg SSet.yonedaEquiv ?_
  have h := congrArg (lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1]) ≫ ·)
    (underObjects.homotopy_const_ofEdge e Δ[0])
  simp only [underObjects.homotopy, lift_snd_assoc, Category.id_comp] at h
  rw [← h, MonoidalClosed.uncurry_natural_left, ← Category.assoc, ← Category.assoc, comp_lift,
    lift_fst, lift_snd, lift_whiskerLeft, comp_const]

namespace SymmetricMonoidalInfinityCategory

/-- **Operations without inputs are maps out of the unit object.**  Over their targets they form
the slice under that object, whose identity is a coCartesian operation. -/
theorem exists_isEquivalence_nullaryOperations (C : SymmetricMonoidalInfinityCategory.{u})
    {x : (underlying C.proj : SSet.{u}) _⦋0⦌} (hx : C.IsUnitObject x) :
    ∃ F : altSlice (SSet.const x : Δ[0] ⟶ (underlying C.proj : SSet.{u})) ⟶
        (nullaryOperations C.proj : SSet.{u}),
      IsEquivalence F ∧
        F ≫ (nullaryOperations C.proj).ι ≫ arrowEnd _ 1 =
          altSlice.forget _ ≫ (underlying C.proj).ι ∧
        IsCoCartesianEdge C.proj (ihomEdge (F.app _ (altSlice.coconeVertexOf (SSet.const x) x
          (comp_const _ _) (comp_const _ _))).1) := by
  obtain ⟨F, z, ⟨h, hh, h₀, h₁⟩, rfl⟩ := hx
  let x := F.app _ z
  let U := underlying C.proj
  let e : Edge z.1 (U.ι.app _ x) := (homotopyEdge h z).ofEq (by rw [h₀]; rfl) (by rw [h₁]; rfl)
  have he : IsCoCartesianEdge C.proj e.edge :=
    (congrArg (IsCoCartesianEdge C.proj) (component_eq_app_σ h z)).mp (hh.2 z)
  have hC := C.isSymmetricMonoidal
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have := hC.isCoCartesianFibration.1
  have : Quasicategory C.total := quasicategory_of_innerFibration C.proj
  have : Quasicategory (U : SSet.{u}) := quasicategory_fibre _ _
  have hv := isStronglyInitial_ofEdge_of_isCoCartesianEdge e he
  have hi := HomInitial.isStronglyInitial_identity x
  obtain ⟨G, hG, hGx⟩ := (underObjects.leftFibrations_base U.ι z.1).exists_map_of_isStronglyInitial
    (altSlice.forget (SSet.const x : Δ[0] ⟶ (U : SSet.{u}))) hi (underObjects.ofEdge e)
    ((underObjects.base_ofEdge e).trans (SSet.yonedaEquiv_const x).symm)
  have hGe : IsEquivalence G :=
    (altSlice.leftFibrations_forget _).isEquivalence_of_isStronglyInitial
      (underObjects.leftFibrations_base U.ι z.1) G hG hi (hGx ▸ hv)
  obtain ⟨u, hu, huι⟩ := exists_isEquivalence_underObjects hC z
  refine ⟨G ≫ u, hGe.comp hu, ?_, ?_⟩
  · have h' : pullback.fst _ _ ≫ arrowEnd C.total 1 = underObjects.base U.ι z.1 ≫ U.ι := by
      simpa [underObjects.base] using congrArg (· ≫ snd _ _) (pullback.condition
        (f := lift (arrowEnd C.total 0) (arrowEnd C.total 1)) (g := lift (SSet.const z.1) U.ι))
    rw [Category.assoc, reassoc_of% huι, h', reassoc_of% hG]
  · have h' : ((G ≫ u).app _ (altSlice.coconeVertexOf (SSet.const x) x (comp_const _ _)
        (comp_const _ _))).1 = (pullback.fst _ _ : underObjects U.ι z.1 ⟶ _).app _
          (underObjects.ofEdge e) := by
      rw [← huι, ← hGx]
      rfl
    rwa [h', ihomEdge_fst_ofEdge]

end SymmetricMonoidalInfinityCategory

end InfinityCat
