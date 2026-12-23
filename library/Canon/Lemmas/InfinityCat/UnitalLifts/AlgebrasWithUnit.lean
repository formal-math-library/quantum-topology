import Canon.InfinityCat.AlgebraUnit
import Canon.Lemmas.InfinityCat.AlgebraConservative
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.CoreEdges
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.RelativelyInitial
import Canon.Lemmas.InfinityCat.UnitalLifts.Families
import Canon.Lemmas.InfinityCat.UnitalLifts.UnitSquare
import Canon.Lemmas.InfinityCat.UnitalLifts.UnitValues
import Canon.Lemmas.Quasicategory.CurryEvaluation
import Canon.Lemmas.SSet.ContractibleCompact

/-!
# Algebras with a given idempotent unit form a contractible space

Let `P` be a set of objects with unital lifts and `η` an operation without inputs between objects
of `P` that is coCartesian relative to `P`.  The commutative algebras whose unit is identified
with `η` form a contractible space: such an algebra takes values in `P`, and there it is the left
Kan extension of its value at `{*}` (Lurie, *Higher algebra*, Proposition 4.8.2.9).

## Main results

* `InfinityCat.HasUnitalLifts.exists_extension_algebrasWithUnit`: families of such algebras
  extend from every part of the parameters.
* `InfinityCat.HasUnitalLifts.isContractible_algebrasWithUnit`: the space is contractible.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)
open InfinityCat.LocalizationExistence (pairEdge)

namespace InfinityCat

variable {K L X S : SSet.{u}}

/-- The map of two variables of a constant map to the maps out of `K`. -/
theorem uncurry_const_homVertexEquiv (e : K ⟶ X) :
    uncurry (SSet.const (homVertexEquiv K X e) : L ⟶ (ihom K).obj X) = fst K L ≫ e := by
  apply MonoidalClosed.curry_injective
  rw [MonoidalClosed.curry_uncurry]
  ext m t
  apply Functor.functorHom_ext
  intro Y f
  rfl

/-- The map of a vertex of a family of maps. -/
theorem homVertexEquiv_symm_app_curry (F : K ⊗ L ⟶ X) (l : L _⦋0⦌) :
    (homVertexEquiv K X).symm ((curry F).app _ l) =
      CartesianMonoidalCategory.lift (𝟙 K) (SSet.const l) ≫ F := by
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]

namespace HasUnitalLifts

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {P : Set (C _⦋0⦌)}

/-- The values of a family of algebras with paths from `η` to their units lie in `P`, and their
units are coCartesian relative to `P`. -/
theorem values_of_family [Quasicategory C] (h : HasUnitalLifts q P)
    (ηP : (fullSubcomplex C P : SSet.{u}) _⦋1⦌) (hη : IsCoCartesianEdge (restrictTo q P) ηP)
    {A : SSet.{u}} (s₀ : NFin.{u} ⊗ A ⟶ C)
    (halg : ∀ t : A _⦋0⦌, IsOperadMap (𝟙 NFin.{u}) q
      (CartesianMonoidalCategory.lift (𝟙 NFin.{u}) (SSet.const t) ≫ s₀))
    (g₀ : (A ⊗ Δ[1]) ⊗ Δ[1] ⟶ C)
    (hg₀0 : ι₀ ▷ Δ[1] ≫ g₀ = snd _ _ ≫ SSet.yonedaEquiv.symm ηP.1)
    (hg₀1 : ι₁ ▷ Δ[1] ≫ g₀ =
      CartesianMonoidalCategory.lift (snd _ _ ≫ unitArrow) (fst _ _) ≫ s₀)
    (hinv : ∀ (t : A _⦋0⦌) (x : (Δ[1] : SSet.{u}) _⦋0⦌), C.IsInvertibleEdge (SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (SSet.const t) (𝟙 Δ[1]))
        (SSet.const x) ≫ g₀)))
    (t : A _⦋0⦌) :
    (∀ z, (CartesianMonoidalCategory.lift (𝟙 NFin.{u}) (SSet.const t) ≫ s₀).app _ z ∈ P) ∧
      ∀ hmem, IsCoCartesianEdge (restrictTo q P) (⟨(CartesianMonoidalCategory.lift (𝟙 NFin.{u})
        (SSet.const t) ≫ s₀).app _ (NFin.fold.{u} 0).edge, hmem⟩ :
          (fullSubcomplex C P : SSet.{u}) _⦋1⦌) := by
  let w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (A ⊗ Δ[1]) ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (SSet.const t) (snd _ _))
      (fst _ _)
  refine h.values_of_unit_equiv ηP hη _ ?_ (w ≫ g₀) ?_ ?_ fun x => ?_
  · exact halg t
  · have e₀ : ι₀ ≫ w = CartesianMonoidalCategory.lift (SSet.const t) (𝟙 Δ[1]) ≫ ι₀ ▷ Δ[1] := by
      refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
        ?_ <;> (ext Δ z; rfl)
    rw [reassoc_of% e₀, hg₀0, lift_snd_assoc, Category.id_comp]
  · have e₁ : ι₁ ≫ w = CartesianMonoidalCategory.lift (SSet.const t) (𝟙 Δ[1]) ≫ ι₁ ▷ Δ[1] := by
      refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
        ?_ <;> (ext Δ z; rfl)
    rw [reassoc_of% e₁, hg₀1, ← Category.assoc, ← Category.assoc unitArrow]
    congr 1
  · refine (congrArg (fun φ => C.IsInvertibleEdge (SSet.yonedaEquiv φ)) ?_).mp (hinv t x)
    rw [← Category.assoc]
    congr 1

/-- A family of algebras with paths from `η` to their units, on a part of the parameters, extends
to sections with values in `P` and squares between them. -/
theorem exists_family_with_paths [Quasicategory C] (h : HasUnitalLifts q P)
    (ηP : (fullSubcomplex C P : SSet.{u}) _⦋1⦌) (hη : IsCoCartesianEdge (restrictTo q P) ηP)
    (hηu : SSet.yonedaEquiv.symm ηP.1 ≫ q = unitArrow) {T : SSet.{u}} (A : T.Subcomplex)
    (s₀ : NFin.{u} ⊗ (A : SSet.{u}) ⟶ C) (hs₀q : s₀ ≫ q = fst _ _)
    (halg : ∀ t : (A : SSet.{u}) _⦋0⦌, IsOperadMap (𝟙 NFin.{u}) q
      (CartesianMonoidalCategory.lift (𝟙 NFin.{u}) (SSet.const t) ≫ s₀))
    (g₀ : ((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (hg₀q : g₀ ≫ q = snd _ _ ≫ unitArrow)
    (hg₀0 : ι₀ ▷ Δ[1] ≫ g₀ = snd _ _ ≫ SSet.yonedaEquiv.symm ηP.1)
    (hg₀1 : ι₁ ▷ Δ[1] ≫ g₀ =
      CartesianMonoidalCategory.lift (snd _ _ ≫ unitArrow) (fst _ _) ≫ s₀)
    (hinv : ∀ (t : (A : SSet.{u}) _⦋0⦌) (x : (Δ[1] : SSet.{u}) _⦋0⦌),
      C.IsInvertibleEdge (SSet.yonedaEquiv (CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift (SSet.const t) (𝟙 Δ[1])) (SSet.const x) ≫ g₀))) :
    ∃ (w : nerve FinPtd.{u} ⊗ T ⟶ (fullSubcomplex C P : SSet.{u}))
      (H : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ (fullSubcomplex C P : SSet.{u})),
      w ≫ restrictTo q P = fst _ _ ∧ nerve FinPtd.{u} ◁ A.ι ≫ w ≫ (fullSubcomplex C P).ι = s₀ ∧
      (∀ (n : FinPtd.{u}) (t : T _⦋0⦌), IsCoCartesianEdge (restrictTo q P)
        (w.app _ (((nerve.edgeMk (FinPtd.isInitialZero.to n)).edge, T.σ 0 t) :
          (nerve FinPtd.{u} ⊗ T) _⦋1⦌))) ∧
      H ≫ restrictTo q P = snd _ _ ≫ unitArrow ∧
      A.ι ▷ Δ[1] ▷ Δ[1] ≫ H ≫ (fullSubcomplex C P).ι = g₀ ∧
      ι₀ ▷ Δ[1] ≫ H = snd _ _ ≫ SSet.yonedaEquiv.symm ηP ∧
      ι₁ ▷ Δ[1] ≫ H = CartesianMonoidalCategory.lift (snd _ _ ≫ unitArrow) (fst _ _) ≫ w ∧
      ∀ z : (T ⊗ Δ[1] : SSet.{u}) _⦋0⦌, IsCoCartesianEdge (restrictTo q P)
        (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const z) (𝟙 Δ[1]) ≫ H)) := by
  let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hP : InnerFibration (restrictTo q P) := innerFibration_of_quasicategory_nerve _
  have hval := h.values_of_family ηP hη s₀ halg g₀ hg₀0 hg₀1 hinv
  have hs₀P : ∀ z : (NFin.{u} ⊗ (A : SSet.{u})) _⦋0⦌, s₀.app _ z ∈ P := fun z =>
    (congrArg (fun w => s₀.app _ w) (Prod.ext rfl (const_app_vertex z.2 z.1) :
      ((z.1, (SSet.const z.2 : NFin.{u} ⟶ _).app _ z.1) : (NFin.{u} ⊗ (A : SSet.{u})) _⦋0⦌) = z)) ▸
        (hval z.2).1 z.1
  let s : nerve FinPtd.{u} ⊗ (A : SSet.{u}) ⟶ (fullSubcomplex C P : SSet.{u}) :=
    Subcomplex.lift s₀ (range_le_fullSubcomplex s₀ hs₀P)
  have hs : s ≫ restrictTo q P = fst _ _ := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ q) (Subcomplex.lift_ι _ _)).trans hs₀q)
  have hsι : s ≫ (fullSubcomplex C P).ι = s₀ := Subcomplex.lift_ι _ _
  -- the objects over `{*}`
  have hzero : ∀ x : (fibre q (NFin.pt 0) : SSet.{u}) _⦋0⦌, x.1 ∈ P := fun x =>
    h.mem_of_projections 0 x.1 ((vertex_mem_fibre_iff _ _ _).1 x.2) fun i => i.elim0
  have harrow₀ : unitArrow.{u}.app _ v₀ = NFin.pt 0 := rfl
  have hgp : (ι₀ ≫ g₀) ≫ q = SSet.const (NFin.pt 0) := by
    rw [Category.assoc, hg₀q, ← Category.assoc, ι₀_snd, const_comp, harrow₀]
  have hη₀ : q.app _ (C.δ 1 ηP.1) = NFin.pt 0 := by
    refine Eq.trans ?_ harrow₀
    rw [← hηu]
    exact congrArg (q.app _) (yonedaEquiv_symm_app_zero ηP.1).symm
  have hgc : ι₀ ≫ Subcomplex.lift (ι₀ ≫ g₀) (range_le_fibre _ _ _ hgp) =
      SSet.const (⟨C.δ 1 ηP.1, (vertex_mem_fibre_iff _ _ _).2 hη₀⟩ :
        (fibre q (NFin.pt 0) : SSet.{u}) _⦋0⦌) := by
    refine (cancel_mono (fibre q (NFin.pt 0)).ι).1 ?_
    rw [Category.assoc, Subcomplex.lift_ι]
    have := congrArg (ι₀ ≫ ·) hg₀0
    rw [ι₀_comp_assoc] at this
    refine (this.trans ?_).trans (const_comp _ _).symm
    rw [← Category.assoc, ι₀_snd, const_comp, yonedaEquiv_symm_app_zero]
    rfl
  obtain ⟨G₀, hG₀A, hG₀c⟩ := h.exists_path A _ _ hgc
  let start : T ⊗ Δ[1] ⟶ (fullSubcomplex C P : SSet.{u}) :=
    G₀ ≫ Subcomplex.lift (fibre q (NFin.pt 0)).ι (range_le_fullSubcomplex _ hzero)
  have hstart : start ≫ restrictTo q P = SSet.const (NFin.pt 0) := by
    change (G₀ ≫ _) ≫ _ ≫ q = _
    rw [Category.assoc, Subcomplex.lift_ι_assoc, fibre_ι_comp, comp_const]
  have hstartA : A.ι ▷ Δ[1] ≫ start ≫ (fullSubcomplex C P).ι = ι₀ ≫ g₀ := by
    change _ ≫ (G₀ ≫ _) ≫ _ = _
    rw [Category.assoc, Subcomplex.lift_ι, reassoc_of% hG₀A, Subcomplex.lift_ι]
  -- the sections
  have hsx : atInitial (FinPtd.of.{u} 0) _ ≫ s = A.ι ≫ ι₁ ≫ start := by
    refine (cancel_mono (fullSubcomplex C P).ι).1 ?_
    rw [Category.assoc, Category.assoc, Category.assoc, hsι, ← ι₁_comp_assoc,
      hstartA, ← ι₀_comp_assoc (X := (A : SSet.{u})), hg₀1, ← Category.assoc ι₀]
    congr 1
  have hs₀' : ∀ (n : FinPtd.{u}) (t : (A : SSet.{u}) _⦋0⦌),
      IsCoCartesianEdge (restrictTo q P)
        (s.app _ (((nerve.edgeMk (FinPtd.isInitialZero.to n)).edge, (A : SSet.{u}).σ 0 t) :
          (nerve FinPtd.{u} ⊗ (A : SSet.{u})) _⦋1⦌)) := fun n t => by
    let F : NFin.{u} ⟶ (fullSubcomplex C P : SSet.{u}) :=
      CartesianMonoidalCategory.lift (𝟙 NFin.{u}) (SSet.const t) ≫ s
    have hF : F ≫ restrictTo q P = 𝟙 _ := (Category.assoc _ _ _).trans
      ((congrArg (CartesianMonoidalCategory.lift (𝟙 NFin.{u}) (SSet.const t) ≫ ·) hs).trans
        (lift_fst _ _))
    have key := h.isCoCartesianEdge_app_fromZero hF ((hval t).2 _) (fun n i =>
      ((halg t).2 _ ⟨NFin.isInertEdge_rho n i, isCoCartesianEdge_id _⟩).2) n
    exact (congrArg (IsCoCartesianEdge _) (congrArg (s.app _)
      (Prod.ext rfl (const_app_edge (Y := NFin.{u}) t _) :
        (CartesianMonoidalCategory.lift (𝟙 NFin.{u}) (SSet.const t)).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (FinPtd.fromZero n)) =
            (((nerve.edgeMk (FinPtd.isInitialZero.to n)).edge, (A : SSet.{u}).σ 0 t) :
              (nerve FinPtd.{u} ⊗ (A : SSet.{u})) _⦋1⦌)))).mp key
  obtain ⟨w, hwq, hwA, hw₀, hwedge⟩ := h.exists_family A (ι₁ ≫ start)
    ((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hstart).trans (comp_const _ _))) s hs hsx
      hs₀'
  -- the squares
  let a₀ : T ⊗ Δ[1] ⟶ (fullSubcomplex C P : SSet.{u}) := snd _ _ ≫ SSet.yonedaEquiv.symm ηP
  let a₁ : T ⊗ Δ[1] ⟶ (fullSubcomplex C P : SSet.{u}) :=
    CartesianMonoidalCategory.lift (snd _ _ ≫ unitArrow) (fst _ _) ≫ w
  let ℓ : (A : SSet.{u}) ⊗ Δ[1] ⟶ NFin.{u} ⊗ (A : SSet.{u}) :=
    CartesianMonoidalCategory.lift (snd _ _ ≫ unitArrow) (fst _ _)
  have hg₀P : ∀ z : (((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) _⦋0⦌, g₀.app _ z ∈ P := by
    rintro ⟨⟨t, c⟩, x⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective c
    fin_cases i
    · have hz : g₀.app _ ((t, stdSimplex.obj₀Equiv.symm 0), x) =
          (SSet.yonedaEquiv.symm ηP.1).app _ x := by
        refine Eq.trans (congrArg (g₀.app _) ?_)
          (ConcreteCategory.congr_hom (NatTrans.congr_app hg₀0 (op ⦋0⦌))
            ((t, x) : ((A : SSet.{u}) ⊗ Δ[1]) _⦋0⦌))
        exact Prod.ext (Prod.ext rfl (stdSimplex.obj₀Equiv.injective rfl)) rfl
      refine (congrArg (· ∈ P) hz).mpr ?_
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      fin_cases j
      · exact (yonedaEquiv_symm_app_zero ηP.1).symm ▸
          (vertex_mem_fullSubcomplex_iff _).1 ((fullSubcomplex C P : SSet.{u}).δ 1 ηP).2
      · exact (yonedaEquiv_symm_app_one ηP.1).symm ▸
          (vertex_mem_fullSubcomplex_iff _).1 ((fullSubcomplex C P : SSet.{u}).δ 0 ηP).2
    · have hz : g₀.app _ ((t, stdSimplex.obj₀Equiv.symm 1), x) =
          s₀.app _ (ℓ.app _ ((t, x) : ((A : SSet.{u}) ⊗ Δ[1]) _⦋0⦌)) := by
        have e := ConcreteCategory.congr_hom (NatTrans.congr_app hg₀1 (op ⦋0⦌))
          ((t, x) : ((A : SSet.{u}) ⊗ Δ[1]) _⦋0⦌)
        have happ : ∀ {X Y Z : SSet.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) (z : X _⦋0⦌),
            (a ≫ b).app _ z = b.app _ (a.app _ z) := fun _ _ _ => rfl
        have e' := ((happ _ _ _).symm.trans e).trans (happ _ _ _)
        refine Eq.trans (congrArg (g₀.app (op ⦋0⦌)) ?_) e'
        exact Prod.ext (Prod.ext rfl (const_app_vertex
          (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) t).symm) rfl
      exact (congrArg (· ∈ P) hz).mpr (hs₀P (ℓ.app _ ((t, x) : ((A : SSet.{u}) ⊗ Δ[1]) _⦋0⦌)))
  have harrow₁ : ι₀ ≫ CartesianMonoidalCategory.lift (snd T Δ[1] ≫ unitArrow) (fst _ _) =
      atInitial (FinPtd.of.{u} 0) T := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> (ext Δ t; rfl)
  have hswι : nerve FinPtd.{u} ◁ A.ι ≫ w ≫ (fullSubcomplex C P).ι = s₀ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hwA).trans hsι)
  have hℓ : ℓ ≫ NFin.{u} ◁ A.ι = A.ι ▷ Δ[1] ≫
      CartesianMonoidalCategory.lift (snd T Δ[1] ≫ unitArrow) (fst _ _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> (ext Δ t; rfl)
  obtain ⟨H, hHA, hH₀, hH₁, -, hHq, hHedge⟩ := exists_square_extension (p := restrictTo q P) A
    (Subcomplex.lift g₀ (range_le_fullSubcomplex g₀ hg₀P)) a₀ a₁ start (snd _ _ ≫ unitArrow)
    (by
      refine (cancel_mono (fullSubcomplex C P).ι).1 ?_
      rw [Category.assoc, Subcomplex.lift_ι, hg₀0, Category.assoc, Category.assoc,
        SSet.yonedaEquiv_symm_comp, whiskerRight_snd_assoc]
      rfl)
    (by
      refine (cancel_mono (fullSubcomplex C P).ι).1 ?_
      refine ((Category.assoc _ _ _).trans ((congrArg (ι₁ ▷ _ ≫ ·) (Subcomplex.lift_ι _ _)).trans
        hg₀1)).trans ?_
      refine (congrArg (ℓ ≫ ·) (hswι.symm)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w ≫ _) hℓ).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (A.ι ▷ _ ≫ ·)
        (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm))
    (by
      refine (cancel_mono (fullSubcomplex C P).ι).1 ?_
      rw [Category.assoc, Subcomplex.lift_ι, Category.assoc, hstartA])
    (by
      refine (cancel_mono (fullSubcomplex C P).ι).1 ?_
      have e₀ : ι₀ ≫ start ≫ (fullSubcomplex C P).ι = SSet.const (C.δ 1 ηP.1) := by
        change ι₀ ≫ (G₀ ≫ _) ≫ _ = _
        rw [Category.assoc, Subcomplex.lift_ι, reassoc_of% hG₀c]
        exact (const_comp _ _).trans rfl
      refine Eq.trans ?_ (e₀.symm.trans (Category.assoc _ _ _).symm)
      refine Eq.trans (?_ : _ = SSet.const v₀ ≫ SSet.yonedaEquiv.symm ηP.1) ?_
      · exact (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv_symm_comp _ _)))).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (ι₀_snd T))))
      · exact (const_comp _ _).trans (congrArg SSet.const (yonedaEquiv_symm_app_zero ηP.1)))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w) harrow₁).trans hw₀))
    (by
      change Subcomplex.lift g₀ _ ≫ _ ≫ q = _
      exact (Subcomplex.lift_ι_assoc _ _ _).trans (hg₀q.trans ((congrArg (· ≫ unitArrow)
        (whiskerRight_snd _ _)).symm.trans (Category.assoc _ _ _))))
    (by
      refine Eq.trans ?_ ((congrArg (· ≫ unitArrow) (whiskerRight_snd _ _)).symm.trans
        (Category.assoc _ _ _))
      refine (Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·) ?_)
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ q) (SSet.yonedaEquiv_symm_comp _ _)).trans hηu))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hwq).trans ((lift_fst _ _).trans
      ((congrArg (· ≫ unitArrow) (whiskerRight_snd _ _)).symm.trans (Category.assoc _ _ _)))))
    (hstart.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ unitArrow) (ι₀_snd _)).trans
      ((const_comp _ _).trans (congrArg SSet.const harrow₀)))).symm)
    (fun t => by
      rw [component_snd_yonedaEquiv_symm]
      exact hη)
    (fun t => by
      refine (congrArg (IsCoCartesianEdge _) ?_).mp (hwedge (FinPtd.of.{u} 1) t)
      rw [component_eq_app_σ, show FinPtd.isInitialZero.to (FinPtd.of.{u} 1) = FinPtd.fold 0 from
        funext fun i => i.elim0]
      exact congrArg (w.app _) (Prod.ext (yonedaEquiv_symm_app_id (NFin.fold.{u} 0).edge).symm rfl))
  refine ⟨w, H, hwq, ?_, hwedge, hHq, ?_, hH₀, hH₁, hHedge⟩
  · exact hswι
  · rw [reassoc_of% hHA, Subcomplex.lift_ι]

/-- A family of sections whose edges out of `{*}` are coCartesian relative to `P` is a family of
algebras all whose morphisms are invertible. -/
theorem exists_core_algebras [Quasicategory C] (h : HasUnitalLifts q P) {T : SSet.{u}}
    (w : nerve FinPtd.{u} ⊗ T ⟶ (fullSubcomplex C P : SSet.{u}))
    (hwq : w ≫ restrictTo q P = fst _ _)
    (hwedge : ∀ (n : FinPtd.{u}) (t : T _⦋0⦌), IsCoCartesianEdge (restrictTo q P)
      (w.app _ (((nerve.edgeMk (FinPtd.isInitialZero.to n)).edge, T.σ 0 t) :
        (nerve FinPtd.{u} ⊗ T) _⦋1⦌))) :
    ∃ φ' : T ⟶ (core (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) : SSet.{u}),
      φ' ≫ (core (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})).ι ≫
        (operadAlgebras (𝟙 NFin.{u}) q).ι = curry (w ≫ (fullSubcomplex C P).ι) := by
  let q' : C ⟶ nerve FinPtd.{u} := q
  have hq' : InnerFibration q' := innerFibration_of_quasicategory_nerve (D := FinPtd) q'
  have hedge_zero : ∀ {a b : C _⦋0⦌} (ε : Edge a b),
      q.app _ ε.edge = NFin.{u}.σ 0 (NFin.pt 0) → C.IsInvertibleEdge ε.edge :=
    fun ε hε => h.isInvertibleEdge_zero ε hε
  let K₁ : NFin.{u} ⊗ T ⟶ C := w ≫ (fullSubcomplex C P).ι
  have hK₁ : K₁ ≫ q = fst NFin.{u} T ≫ 𝟙 _ :=
    (Category.assoc _ _ _).trans (hwq.trans (Category.comp_id _).symm)
  have hwtA : ∀ t : T _⦋0⦌, IsOperadMap (𝟙 NFin.{u}) q
      ((CartesianMonoidalCategory.lift (𝟙 NFin.{u}) (SSet.const t) ≫ w) ≫
        (fullSubcomplex C P).ι) := fun t => by
    refine h.isOperadMap ?_ fun n => ?_
    · exact (Category.assoc _ _ _).trans
        ((congrArg (CartesianMonoidalCategory.lift (𝟙 NFin.{u}) (SSet.const t) ≫ ·) hwq).trans
          (lift_fst _ _))
    · exact (congrArg (IsCoCartesianEdge _) (congrArg (w.app _)
        (Prod.ext rfl (const_app_edge (Y := NFin.{u}) t _) :
          (CartesianMonoidalCategory.lift (𝟙 NFin.{u}) (SSet.const t)).app (op ⦋1⦌)
            (ComposableArrows.mk₁ (FinPtd.fromZero n)) =
              (((nerve.edgeMk (FinPtd.isInitialZero.to n)).edge, T.σ 0 t) :
                (nerve FinPtd.{u} ⊗ T) _⦋1⦌)))).mpr (hwedge n t)
  have hmem₁ : Subcomplex.range (curry K₁) ≤ operadAlgebras (𝟙 NFin.{u}) q := by
    refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun t => ?_)
    · rw [← MonoidalClosed.curry_natural_right, hK₁,
        show fst NFin.{u} T ≫ 𝟙 _ = uncurry (SSet.const (homVertexEquiv _ _ (𝟙 NFin.{u}))) from
          (uncurry_const_homVertexEquiv _).symm, MonoidalClosed.curry_uncurry]
    · change IsOperadMap _ _ _
      rw [homVertexEquiv_symm_app_curry]
      exact (congrArg (IsOperadMap _ _) (Category.assoc _ _ _)).mp (hwtA t)
  let φ₁ : T ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) := Subcomplex.lift (curry K₁) hmem₁
  have hcore₁ : Subcomplex.range φ₁ ≤ core (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) := by
    refine range_le_core_of_edges φ₁ fun ε => ?_
    refine isInvertibleEdge_sections (p := q') (u := 𝟙 _) _ _
      (eq_σ_of_mem_fibre (φ₁.app _ ε).2.1) (fun a ha hv => ⟨?_, fun r => ?_⟩) fun b => ?_
    · exact (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, ha.symm⟩
    · rcases hv r with e' | e'
      · exact Eq.mpr (congrArg (· ∈ _) e') ((vertex_mem_fullSubcomplex_iff _).1
          ((operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).δ 1 (φ₁.app _ ε)).2.2)
      · exact Eq.mpr (congrArg (· ∈ _) e') ((vertex_mem_fullSubcomplex_iff _).1
          ((operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).δ 0 (φ₁.app _ ε)).2.2)
    · obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective b
      refine (congrArg C.IsInvertibleEdge (?_ : (w.app _ ((((nerve FinPtd.{u}).σ 0
        (nerveEquiv.symm n)), ε) : (nerve FinPtd.{u} ⊗ T) _⦋1⦌)).1 = _)).mp
          (isInvertibleEdge_app_of_family (f := 𝟙 _) w (hwq.trans (Category.comp_id _).symm)
            (nerve.edgeMk (FinPtd.isInitialZero.to n)) (Edge.mk' ε) (hwedge n _) (hwedge n _) ?_)
      · have := ConcreteCategory.congr_hom (NatTrans.congr_app
          (curry_comp_evalAt K₁ (nerveEquiv.symm n)) (op ⦋1⦌)) ε
        refine Eq.trans ?_ this.symm
        exact congrArg (fun z => K₁.app _ z) (Prod.ext (const_app_edge _ _).symm rfl :
          (((nerve FinPtd.{u}).σ 0 (nerveEquiv.symm n), ε) : (NFin.{u} ⊗ T) _⦋1⦌) =
            ((SSet.const (nerveEquiv.symm n) : T ⟶ NFin.{u}).app _ ε, ε))
      · exact hedge_zero ((pairEdge (Edge.id (nerveEquiv.symm (FinPtd.of.{u} 0))) (Edge.mk' ε)).map
          K₁) ((ConcreteCategory.congr_hom (NatTrans.congr_app hwq _) _).trans rfl)
  refine ⟨Subcomplex.lift φ₁ hcore₁, ?_⟩
  exact (Subcomplex.lift_ι_assoc _ _ _).trans (Subcomplex.lift_ι _ _)

/-- A family of squares with coCartesian sides over the unit arrow is a family of paths of
nullary operations, all invertible. -/
theorem exists_core_nullary [Quasicategory C] (h : HasUnitalLifts q P) {T : SSet.{u}}
    (H : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ (fullSubcomplex C P : SSet.{u}))
    (hHq : H ≫ restrictTo q P = snd _ _ ≫ unitArrow)
    (hHedge : ∀ z : (T ⊗ Δ[1] : SSet.{u}) _⦋0⦌, IsCoCartesianEdge (restrictTo q P)
      (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const z) (𝟙 Δ[1]) ≫ H))) :
    ∃ ψ' : T ⊗ Δ[1] ⟶ (core (nullaryOperations q : SSet.{u}) : SSet.{u}),
      ψ' ≫ (core (nullaryOperations q : SSet.{u})).ι ≫ (nullaryOperations q).ι =
        curry (((β_ _ _).hom ≫ H) ≫ (fullSubcomplex C P).ι) := by
  let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let v₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let q' : C ⟶ nerve FinPtd.{u} := q
  have hq' : InnerFibration q' := innerFibration_of_quasicategory_nerve (D := FinPtd) q'
  have harrow₀ : unitArrow.{u}.app _ v₀ = NFin.pt 0 := rfl
  have hedge_zero : ∀ {a b : C _⦋0⦌} (ε : Edge a b),
      q.app _ ε.edge = NFin.{u}.σ 0 (NFin.pt 0) → C.IsInvertibleEdge ε.edge :=
    fun ε hε => h.isInvertibleEdge_zero ε hε
  let K₂ : (Δ[1] : SSet.{u}) ⊗ (T ⊗ Δ[1]) ⟶ (fullSubcomplex C P : SSet.{u}) := (β_ _ _).hom ≫ H
  have hK₂ : K₂ ≫ restrictTo q P = fst _ _ ≫ unitArrow := by
    exact (Category.assoc _ _ _).trans ((congrArg ((β_ _ _).hom ≫ ·) hHq).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ unitArrow) (braiding_hom_snd _ _))))
  have hmem₂ : Subcomplex.range (curry (K₂ ≫ (fullSubcomplex C P).ι)) ≤ nullaryOperations q := by
    refine range_le_fibre _ _ _ ?_
    rw [← MonoidalClosed.curry_natural_right]
    exact (congrArg curry ((Category.assoc _ _ _).trans
      (hK₂.trans (uncurry_const_homVertexEquiv _).symm))).trans (MonoidalClosed.curry_uncurry _)
  let ψ₁ : T ⊗ Δ[1] ⟶ (nullaryOperations q : SSet.{u}) := Subcomplex.lift _ hmem₂
  have hcore₂ : Subcomplex.range ψ₁ ≤ core (nullaryOperations q : SSet.{u}) := by
    refine range_le_core_of_edges ψ₁ fun ε => ?_
    refine isInvertibleEdge_sections (p := q') (u := unitArrow) _ _
      (eq_σ_of_mem_fibre (ψ₁.app _ ε).2) (fun a ha _ => ?_) fun b => ?_
    · exact (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, ha.symm⟩
    · have hev : ∀ b : (Δ[1] : SSet.{u}) _⦋0⦌,
          (K₂ ≫ (fullSubcomplex C P).ι).app _ ((((Δ[1] : SSet.{u}).σ 0 b), ε) :
            ((Δ[1] : SSet.{u}) ⊗ (T ⊗ Δ[1])) _⦋1⦌) =
          (curry (K₂ ≫ (fullSubcomplex C P).ι) ≫ evalAt C b).app _ ε := fun b => by
        rw [curry_comp_evalAt]
        exact congrArg ((K₂ ≫ (fullSubcomplex C P).ι).app (op ⦋1⦌))
          (Prod.ext (const_app_edge _ _).symm rfl :
            ((((Δ[1] : SSet.{u}).σ 0 b), ε) : ((Δ[1] : SSet.{u}) ⊗ (T ⊗ Δ[1])) _⦋1⦌) =
              ((SSet.const b : T ⊗ Δ[1] ⟶ _).app _ ε, ε))
      refine (congrArg C.IsInvertibleEdge (hev b)).mp ?_
      have hz : C.IsInvertibleEdge (K₂.app _ (((Δ[1] : SSet.{u}).σ 0 v₀, ε) :
          ((Δ[1] : SSet.{u}) ⊗ (T ⊗ Δ[1])) _⦋1⦌)).1 :=
        hedge_zero ((pairEdge (Edge.id v₀) (Edge.mk' ε)).map (K₂ ≫ (fullSubcomplex C P).ι))
          ((ConcreteCategory.congr_hom (NatTrans.congr_app hK₂ _) _).trans
            ((σ_naturality_apply unitArrow.{u} 0 v₀).trans (congrArg _ harrow₀)))
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
      fin_cases i
      · exact hz
      · have hcomp : ∀ z : (T ⊗ Δ[1] : SSet.{u}) _⦋0⦌, IsCoCartesianEdge (restrictTo q P)
            (K₂.app _ (((SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))), (T ⊗ Δ[1] : SSet.{u}).σ 0 z) :
              ((Δ[1] : SSet.{u}) ⊗ (T ⊗ Δ[1])) _⦋1⦌)) := fun z => by
          refine (congrArg (IsCoCartesianEdge _) ?_).mp (hHedge z)
          rw [component_eq_app_σ]
          rfl
        exact isInvertibleEdge_app_of_family K₂ hK₂ (Edge.mk (SSet.yonedaEquiv (𝟙 _))
          (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl) : Edge v₀ v₁) (Edge.mk' ε)
          (hcomp _) (hcomp _) hz
  refine ⟨Subcomplex.lift ψ₁ hcore₂, ?_⟩
  rw [Subcomplex.lift_ι_assoc, Subcomplex.lift_ι]

/-- Families of algebras with unit `η` extend from every part of the parameters. -/
theorem exists_extension_algebrasWithUnit [Quasicategory C] (h : HasUnitalLifts q P)
    (η : (nullaryOperations q : SSet.{u}) _⦋0⦌)
    (ηP : (fullSubcomplex C P : SSet.{u}) _⦋1⦌)
    (hηP : η.1 = homVertexEquiv (Δ[1] : SSet.{u}) C (SSet.yonedaEquiv.symm ηP.1))
    (hη : IsCoCartesianEdge (restrictTo q P) ηP) {T : SSet.{u}} (A : T.Subcomplex)
    (f : (A : SSet.{u}) ⟶ algebrasWithUnit q η) :
    ∃ g : T ⟶ algebrasWithUnit q η, A.ι ≫ g = f := by
  -- the algebras
  let φ := f ≫ (pullback.fst _ _ : algebrasWithUnit q η ⟶ _)
  let Φ : (A : SSet.{u}) ⟶ (ihom NFin.{u}).obj C :=
    φ ≫ (core (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})).ι ≫ (operadAlgebras (𝟙 NFin.{u}) q).ι
  let s₀ : NFin.{u} ⊗ (A : SSet.{u}) ⟶ C := uncurry Φ
  have hs₀q : s₀ ≫ q = fst _ _ := by
    refine (uncurry_sections_comp (π := q) (u := 𝟙 NFin.{u}) (φ ≫
      (core (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})).ι ≫
        Subcomplex.homOfLE (inf_le_left : operadAlgebras (𝟙 NFin.{u}) q ≤ _))).trans
          (Category.comp_id _)
  -- the paths
  obtain ⟨Gc, v, hG₀, hG₁, hψ⟩ := altSlice.exists_lift_eq
    (f ≫ (pullback.snd _ _ : algebrasWithUnit q η ⟶ _))
  have hv : v = φ ≫ coreMap (algebraUnit q) := by
    rw [← altSlice.lift_forget' Gc v hG₀ hG₁, hψ]
    exact (Category.assoc _ _ _).trans
      ((congrArg (f ≫ ·) pullback.condition.symm).trans (Category.assoc _ _ _).symm)
  let e : (A : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ (A : SSet.{u}) :=
    CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  let cyl : (A : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    e ▷ Δ[1] ≫ Gc ≫ (core (nullaryOperations q : SSet.{u})).ι ≫ (nullaryOperations q).ι
  have hcyl₀ : ι₀ ≫ cyl = SSet.const η.1 := by
    change ι₀ ≫ e ▷ Δ[1] ≫ _ = _
    rw [ι₀_comp_assoc, reassoc_of% hG₀, ← Category.assoc, ← Category.assoc]
    rfl
  have hcyl₁ : ι₁ ≫ cyl = Φ ≫ (MonoidalClosed.pre unitArrow).app C := by
    change ι₁ ≫ e ▷ Δ[1] ≫ _ = _
    rw [ι₁_comp_assoc, reassoc_of% hG₁, lift_snd_assoc, Category.id_comp, hv, Category.assoc,
      coreMap_ι_assoc, algebraUnit]
    exact congrArg (φ ≫ (core _).ι ≫ ·) (Subcomplex.lift_ι _ _)
  let g₀ : ((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C := (β_ _ _).hom ≫ uncurry cyl
  have hg₀q : g₀ ≫ q = snd _ _ ≫ unitArrow := by
    rw [Category.assoc, show uncurry cyl ≫ q = fst _ _ ≫ unitArrow from
      uncurry_sections_comp (π := q) (u := unitArrow)
        (e ▷ Δ[1] ≫ Gc ≫ (core (nullaryOperations q : SSet.{u})).ι)]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ unitArrow) (braiding_hom_fst _ _))
  have hg₀0 : ι₀ ▷ Δ[1] ≫ g₀ = snd _ _ ≫ SSet.yonedaEquiv.symm ηP.1 := by
    change ι₀ ▷ Δ[1] ≫ (β_ _ _).hom ≫ _ = _
    rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left,
      hcyl₀, hηP, uncurry_const_homVertexEquiv, ← Category.assoc, braiding_hom_fst]
  have hg₀1 : ι₁ ▷ Δ[1] ≫ g₀ =
      CartesianMonoidalCategory.lift (snd _ _ ≫ unitArrow) (fst _ _) ≫ s₀ := by
    change ι₁ ▷ Δ[1] ≫ (β_ _ _).hom ≫ _ = _
    rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left,
      hcyl₁, MonoidalClosed.uncurry_pre_app, ← Category.assoc]
    congr 1
  -- invertibility of the given paths
  have hcylinv : ∀ (ε : ((A : SSet.{u}) ⊗ Δ[1]) _⦋1⦌) (x : (Δ[1] : SSet.{u}) _⦋0⦌),
      C.IsInvertibleEdge ((cyl ≫ evalAt C x).app _ ε) := fun ε x => by
    exact isInvertibleEdge_app_core ((nullaryOperations q).ι ≫ evalAt C x)
      ((e ▷ Δ[1] ≫ Gc).app _ ε)
  have hηu : SSet.yonedaEquiv.symm ηP.1 ≫ q = unitArrow := by
    have := (vertex_mem_fibre_iff _ _ _).1 η.2
    rw [hηP] at this
    exact (homVertexEquiv _ _).injective this
  have halg : ∀ t : (A : SSet.{u}) _⦋0⦌, IsOperadMap (𝟙 NFin.{u}) q
      (CartesianMonoidalCategory.lift (𝟙 NFin.{u}) (SSet.const t) ≫ s₀) := fun t => by
    rw [← homVertexEquiv_symm_app_curry, MonoidalClosed.curry_uncurry]
    exact (vertex_mem_fullSubcomplex_iff _).1 (φ.app _ t).1.2.2
  have hinv : ∀ (t : (A : SSet.{u}) _⦋0⦌) (x : (Δ[1] : SSet.{u}) _⦋0⦌),
      C.IsInvertibleEdge (SSet.yonedaEquiv (CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift (SSet.const t) (𝟙 Δ[1])) (SSet.const x) ≫ g₀)) :=
    fun t x => by
    have ex : CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift (SSet.const t) (𝟙 Δ[1])) (SSet.const x) ≫ g₀ =
          CartesianMonoidalCategory.lift (SSet.const t) (𝟙 Δ[1]) ≫ cyl ≫ evalAt C x := by
      rw [show cyl = curry (uncurry cyl) from (MonoidalClosed.curry_uncurry _).symm,
        curry_comp_evalAt, ← Category.assoc]
      simp only [← Category.assoc]
      congr 1
    rw [ex, SSet.yonedaEquiv_comp]
    exact hcylinv _ x
  obtain ⟨w, H, hwq, hwA, hwedge, hHq, hHA, hH₀, hH₁, hHedge⟩ :=
    h.exists_family_with_paths ηP hη hηu A s₀ hs₀q halg g₀ hg₀q hg₀0 hg₀1 hinv
  obtain ⟨φ', hφ'⟩ := h.exists_core_algebras w hwq hwedge
  obtain ⟨ψ', hψ'⟩ := h.exists_core_nullary H hHq hHedge
  have hend₀ : ι₀ ≫ ψ' ≫ (core (nullaryOperations q : SSet.{u})).ι ≫ (nullaryOperations q).ι =
      SSet.const η.1 := by
    rw [hψ', ← MonoidalClosed.curry_natural_left,
      Category.assoc, BraidedCategory.braiding_naturality_right_assoc, reassoc_of% hH₀, hηP]
    refine (congrArg curry ?_).trans (MonoidalClosed.curry_uncurry _)
    exact ((Category.assoc _ _ _).symm.trans (congrArg₂ (· ≫ ·) (braiding_hom_snd _ _)
      (SSet.yonedaEquiv_symm_comp _ _))).trans (uncurry_const_homVertexEquiv _).symm
  have hend₁ : ι₁ ≫ ψ' = φ' ≫ coreMap (algebraUnit q) := by
    refine (cancel_mono (core (nullaryOperations q : SSet.{u})).ι).1 ?_
    refine (cancel_mono (nullaryOperations q).ι).1 ?_
    simp only [Category.assoc, coreMap_ι_assoc]
    have hu : algebraUnit q ≫ (nullaryOperations q).ι =
        (operadAlgebras (𝟙 NFin.{u}) q).ι ≫ (MonoidalClosed.pre unitArrow).app C :=
      Subcomplex.lift_ι _ _
    rw [hψ', hu, reassoc_of% hφ', ← MonoidalClosed.curry_natural_left,
      Category.assoc, BraidedCategory.braiding_naturality_right_assoc, reassoc_of% hH₁]
    refine Eq.trans (congrArg curry ?_) (MonoidalClosed.curry_pre_app _ _).symm
    refine ((congrArg ((β_ _ _).hom ≫ ·) (Category.assoc _ _ _)).trans
      (Category.assoc _ _ _).symm).trans (congrArg (· ≫ w ≫ _) ?_)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> (ext Δ t; rfl)
  have hl₀ : ι₀ ≫ (snd (Δ[0] : SSet.{u}) T) ▷ Δ[1] ≫ ψ' = fst _ _ ≫
      SSet.const (X := (Δ[0] : SSet.{u})) (Y := (core (nullaryOperations q : SSet.{u}) : SSet.{u}))
        ⟨η, fun e' => isInvertibleEdge_of_edge_eq
          (by rw [Subsingleton.elim e' (SimplexCategory.σ 0)]; rfl) (isInvertibleEdge_id η)⟩ := by
    refine (cancel_mono (core (nullaryOperations q : SSet.{u})).ι).1 ?_
    refine (cancel_mono (nullaryOperations q).ι).1 ?_
    simp only [Category.assoc, ι₀_comp_assoc]
    rw [hend₀]
    exact (comp_const _ _).trans rfl
  refine ⟨pullback.lift φ' (altSlice.lift (snd (Δ[0] : SSet.{u}) T ▷ Δ[1] ≫ ψ')
    (φ' ≫ coreMap (algebraUnit q)) hl₀ (by rw [ι₁_comp_assoc, hend₁]))
      (altSlice.lift_forget' _ _ _ _).symm, ?_⟩
  have hAφ : A.ι ≫ φ' = φ := by
    refine (cancel_mono (core (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})).ι).1 ?_
    refine (cancel_mono (operadAlgebras (𝟙 NFin.{u}) q).ι).1 ?_
    rw [Category.assoc, Category.assoc, hφ']
    exact (MonoidalClosed.curry_natural_left _ _).symm.trans ((congrArg curry hwA).trans
      ((MonoidalClosed.curry_uncurry _).trans (Category.assoc _ _ _).symm))
  have hAψ : A.ι ▷ Δ[1] ≫ ψ' = e ▷ Δ[1] ≫ Gc := by
    refine (cancel_mono (core (nullaryOperations q : SSet.{u})).ι).1 ?_
    refine (cancel_mono (nullaryOperations q).ι).1 ?_
    rw [Category.assoc, Category.assoc, hψ', ← MonoidalClosed.curry_natural_left, Category.assoc,
      BraidedCategory.braiding_naturality_right_assoc, hHA, SymmetricCategory.symmetry_assoc,
      MonoidalClosed.curry_uncurry]
    simp only [cyl, Category.assoc]
  refine pullback.hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans
      ((congrArg (A.ι ≫ ·) (pullback.lift_fst _ _ _)).trans hAφ)
  · refine (Category.assoc _ _ _).trans ((congrArg (A.ι ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((altSlice.comp_lift _ _ _ _ _).trans (Eq.trans ?_ hψ)))
    congr 1
    · rw [← comp_whiskerRight_assoc, whiskerLeft_snd, comp_whiskerRight_assoc, hAψ,
        ← comp_whiskerRight_assoc]
      convert Category.id_comp Gc using 2
      rw [show snd (Δ[0] : SSet.{u}) (A : SSet.{u}) ≫ e = 𝟙 _ from
        CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [e])]
      exact MonoidalCategory.id_whiskerRight _ _
    · rw [← Category.assoc, hAφ, hv]

/-- The space of algebras with unit a coCartesian operation between objects of `P` is
contractible. -/
theorem isContractible_algebrasWithUnit [Quasicategory C] (h : HasUnitalLifts q P)
    (η : (nullaryOperations q : SSet.{u}) _⦋0⦌)
    (ηP : (fullSubcomplex C P : SSet.{u}) _⦋1⦌)
    (hηP : η.1 = homVertexEquiv (Δ[1] : SSet.{u}) C (SSet.yonedaEquiv.symm ηP.1))
    (hη : IsCoCartesianEdge (restrictTo q P) ηP) : (algebrasWithUnit q η).IsContractible :=
  isWeakEquivalence_of_trivialFibrations fun {B T} i hi => by
    have : Mono i := hi
    refine ⟨fun {u v} sq => ?_⟩
    obtain ⟨g, hg⟩ := h.exists_extension_algebrasWithUnit η ηP hηP hη (Subcomplex.range i)
      (inv (Subcomplex.toRange i) ≫ u)
    refine ⟨⟨⟨g, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩
    conv_lhs => rw [show i = Subcomplex.toRange i ≫ (Subcomplex.range i).ι from rfl]
    rw [Category.assoc, hg, IsIso.hom_inv_id_assoc]

end HasUnitalLifts

end InfinityCat
