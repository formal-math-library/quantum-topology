import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.UnitalLifts.Families
import Canon.Lemmas.InfinityCat.UnitalLifts.Invertible

/-!
# Homotopies between families of sections

The objects over `{*}` in a set with unital lifts form a contractible space, and a family of
sections with coCartesian edges out of `{*}` is determined by its values there. So two such
families that agree on a part of the parameters are joined by an invertible homotopy that is
stationary on that part.

## Main results

* `InfinityCat.HasUnitalLifts.exists_homotopy`: the homotopy.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.LocalizationExistence (pairEdge)

namespace InfinityCat

namespace HasUnitalLifts

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {P : Set (C _⦋0⦌)}

/-- Two families of sections that agree on a part of the parameters and send the arrows out of
`{*}` to edges coCartesian relative to `P` are joined by a homotopy with invertible components
that is stationary on that part. -/
theorem exists_homotopy [Quasicategory C] (h : HasUnitalLifts q P) {T : SSet.{u}}
    (A : T.Subcomplex) (w₀ w₁ : nerve FinPtd.{u} ⊗ T ⟶ (fullSubcomplex C P : SSet.{u}))
    (hw₀ : w₀ ≫ restrictTo q P = fst _ _) (hw₁ : w₁ ≫ restrictTo q P = fst _ _)
    (hc₀ : ∀ (n : FinPtd.{u}) (t : T _⦋0⦌), IsCoCartesianEdge (restrictTo q P)
      (w₀.app _ (((nerve.edgeMk (FinPtd.isInitialZero.to n)).edge, T.σ 0 t) :
        (nerve FinPtd.{u} ⊗ T) _⦋1⦌)))
    (hc₁ : ∀ (n : FinPtd.{u}) (t : T _⦋0⦌), IsCoCartesianEdge (restrictTo q P)
      (w₁.app _ (((nerve.edgeMk (FinPtd.isInitialZero.to n)).edge, T.σ 0 t) :
        (nerve FinPtd.{u} ⊗ T) _⦋1⦌)))
    (hA : nerve FinPtd.{u} ◁ A.ι ≫ w₀ = nerve FinPtd.{u} ◁ A.ι ≫ w₁) :
    ∃ K : (nerve FinPtd.{u} ⊗ T) ⊗ Δ[1] ⟶ (fullSubcomplex C P : SSet.{u}),
      ι₀ ≫ K = w₀ ∧ ι₁ ≫ K = w₁ ∧ K ≫ restrictTo q P = fst _ _ ≫ fst _ _ ∧
      (nerve FinPtd.{u} ◁ A.ι) ▷ Δ[1] ≫ K = fst _ _ ≫ nerve FinPtd.{u} ◁ A.ι ≫ w₀ ∧
      ∀ z : (nerve FinPtd.{u} ⊗ T) _⦋0⦌, C.IsInvertibleEdge (SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift (SSet.const z) (𝟙 Δ[1]) ≫ K)).1 := by
  let N := nerve FinPtd.{u}
  let S : (N ⊗ T).Subcomplex := Subcomplex.range (N ◁ A.ι)
  have hS : S.ι ≫ w₀ = S.ι ≫ w₁ := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨_, a, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hA d) a
  obtain ⟨f, hf₀, hf₁, hfS⟩ := exists_glueEnds S (fst _ _ ≫ S.ι ≫ w₀) w₀ w₁
    (ι₀_fst_assoc _ _) ((ι₁_fst_assoc _ _).trans hS)
  let U : (T ⊗ Δ[1] : SSet.{u}).Subcomplex := A.unionProd ∂Δ[1]
  let r : N ⊗ (U : SSet.{u}) ⟶ (N ⊗ T) ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift (N ◁ (U.ι ≫ fst _ _)) (snd _ _ ≫ U.ι ≫ snd _ _)
  have hr : Subcomplex.range r ≤ S.unionProd ∂Δ[1] := by
    rintro d _ ⟨⟨n, y, hy⟩, rfl⟩
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
    exact ((Subcomplex.mem_unionProd_iff _ _ _).1 hy).imp id fun ha => ⟨(n, ⟨y.1, ha⟩), rfl⟩
  let s : N ⊗ (U : SSet.{u}) ⟶ (fullSubcomplex C P : SSet.{u}) := Subcomplex.lift r hr ≫ f
  have hcases : ∀ {d} (y : (U : SSet.{u}).obj d),
      y.1.2 = endSimplex d 0 ∨ y.1.2 = endSimplex d 1 ∨ y.1.1 ∈ A.obj d := fun {d} y =>
    ((Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2).elim
      (fun hb => by
        obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary hb
        fin_cases i
        exacts [Or.inl hi, Or.inr (Or.inl hi)])
      fun ha => Or.inr (Or.inr ha)
  have hs₀ : ∀ {d} (n : N.obj d) (y : (U : SSet.{u}).obj d),
      y.1.2 = endSimplex d 0 → s.app d (n, y) = w₀.app d (n, y.1.1) := fun {d} n y hy =>
    hf₀ d _ hy
  have hs₁ : ∀ {d} (n : N.obj d) (y : (U : SSet.{u}).obj d),
      y.1.2 = endSimplex d 1 → s.app d (n, y) = w₁.app d (n, y.1.1) := fun {d} n y hy =>
    hf₁ d _ hy
  have hsA : ∀ {d} (n : N.obj d) (y : (U : SSet.{u}).obj d),
      y.1.1 ∈ A.obj d → s.app d (n, y) = w₀.app d (n, y.1.1) := fun {d} n y hy =>
    hfS d _ ⟨(n, ⟨y.1.1, hy⟩), rfl⟩
  have hsp : s ≫ restrictTo q P = fst _ _ := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨n, y⟩ => ?_)
    change (restrictTo q P).app d (s.app d (n, y)) = n
    rcases hcases y with hy | hy | hy
    · rw [hs₀ n y hy]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hw₀ d) ((n, y.1.1) : (N ⊗ T).obj d)
    · rw [hs₁ n y hy]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hw₁ d) ((n, y.1.1) : (N ⊗ T).obj d)
    · rw [hsA n y hy]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hw₀ d) ((n, y.1.1) : (N ⊗ T).obj d)
  let c : (U : SSet.{u}) ⟶ (fullSubcomplex C P : SSet.{u}) := atInitial (FinPtd.of.{u} 0) _ ≫ s
  have hc : (c ≫ (fullSubcomplex C P).ι) ≫ q = SSet.const (NFin.pt 0) := by
    refine (Category.assoc _ _ _).trans ?_
    rw [Category.assoc]
    exact (congrArg (atInitial _ _ ≫ ·) hsp).trans (lift_fst _ _)
  obtain ⟨P₀, hP₀⟩ := h.zero_extension U.ι inferInstance
    (Subcomplex.lift _ (range_le_fibre q _ _ hc))
  have hU : ∀ z : (T ⊗ Δ[1] : SSet.{u}) _⦋0⦌, z ∈ U.obj (op ⦋0⦌) := fun z => by
    refine (Subcomplex.mem_unionProd_iff _ _ z).2 (Or.inl ?_)
    rw [boundary_obj_eq_univ 0 1]
    trivial
  have hP₀' : U.ι ≫ P₀ ≫ (fibre q (NFin.pt 0)).ι = c ≫ (fullSubcomplex C P).ι := by
    rw [← Category.assoc, hP₀, Subcomplex.lift_ι]
  let x : T ⊗ Δ[1] ⟶ (fullSubcomplex C P : SSet.{u}) :=
    Subcomplex.lift (P₀ ≫ (fibre q (NFin.pt 0)).ι) (range_le_fullSubcomplex _ fun z =>
      Eq.subst (motive := fun a => a ∈ P)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hP₀' _) ⟨z, hU z⟩).symm
        ((vertex_mem_fullSubcomplex_iff _).1 (c.app _ ⟨z, hU z⟩).2))
  have hx : x ≫ restrictTo q P = SSet.const (NFin.pt 0) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) (Subcomplex.lift_ι _ _)).trans ?_)
    exact (Category.assoc _ _ _).trans
      ((congrArg (P₀ ≫ ·) (fibre_ι_comp q _)).trans (SSet.comp_const _ _))
  have hsc : ∀ (n : FinPtd.{u}) (y : (U : SSet.{u}) _⦋0⦌), IsCoCartesianEdge (restrictTo q P)
      (s.app _ (((nerve.edgeMk (FinPtd.isInitialZero.to n)).edge, (U : SSet.{u}).σ 0 y) :
        (N ⊗ (U : SSet.{u})) _⦋1⦌)) := fun n ⟨⟨t, e⟩, hy⟩ => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective e
    fin_cases i
    · refine (congrArg (IsCoCartesianEdge _) (hs₀ _ _ ?_)).mpr (hc₀ n t)
      exact SSet.stdSimplex.ext _ _ fun _ => rfl
    · refine (congrArg (IsCoCartesianEdge _) (hs₁ _ _ ?_)).mpr (hc₁ n t)
      exact SSet.stdSimplex.ext _ _ fun _ => rfl
  obtain ⟨W, hW, hWs, -, hWc⟩ := h.exists_family U x hx s hsp
    ((cancel_mono (fullSubcomplex C P).ι).1 hP₀'.symm) hsc
  let K : (N ⊗ T) ⊗ Δ[1] ⟶ (fullSubcomplex C P : SSet.{u}) :=
    CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _)
      (CartesianMonoidalCategory.lift (fst _ _ ≫ snd _ _) (snd _ _)) ≫ W
  have hK : ∀ {d} (n : N.obj d) (t : T.obj d) (e : (Δ[1] : SSet.{u}).obj d)
      (hy : ((t, e) : (T ⊗ Δ[1]).obj d) ∈ U.obj d),
      K.app d (((n, t), e) : ((N ⊗ T) ⊗ Δ[1]).obj d) = s.app d (n, ⟨(t, e), hy⟩) :=
    fun {d} n t e hy => ConcreteCategory.congr_hom (NatTrans.congr_app hWs d)
      ((n, ⟨(t, e), hy⟩) : (N ⊗ (U : SSet.{u})).obj d)
  have hend : ∀ {d} (t : T.obj d) (i : Fin 2),
      ((t, endSimplex d i) : (T ⊗ Δ[1]).obj d) ∈ U.obj d := fun {d} t i => by
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ((∂Δ[1] : Δ[1].Subcomplex).map _ ?_))
    rw [boundary_obj_eq_univ 0 1]
    trivial
  refine ⟨K, ?_, ?_, ?_, ?_, ?_⟩
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨n, t⟩ => ?_)
    exact (hK n t _ (hend t 0)).trans (hs₀ _ _ rfl)
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨n, t⟩ => ?_)
    exact (hK n t _ (hend t 1)).trans (hs₁ _ _ rfl)
  · rw [Category.assoc, hW, lift_fst]
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨n, t⟩, e⟩ => ?_)
    exact (hK n t.1 e ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr t.2))).trans (hsA _ _ t.2)
  · rintro ⟨a, t⟩
    obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective a
    let v : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
        (stdSimplex.obj₀Equiv.symm 1) :=
      Edge.mk (SSet.yonedaEquiv (𝟙 _)) (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl)
    let ε := pairEdge (Edge.id t) v
    have hl : C.IsInvertibleEdge
        (W.app _ ((Edge.id (nerveEquiv.symm (FinPtd.of.{u} 0))).edge, ε.edge)).1 := by
      refine h.isInvertibleEdge_zero (((pairEdge (Edge.id (nerveEquiv.symm (FinPtd.of.{u} 0))) ε).map
        W).map (fullSubcomplex C P).ι) ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hW _) _).trans rfl
    have := isInvertibleEdge_app_of_family W (f := 𝟙 _) (hW.trans (Category.comp_id _).symm)
      (nerve.edgeMk (FinPtd.isInitialZero.to n)) ε (hWc n _) (hWc n _) hl
    exact (congrArg (fun w => C.IsInvertibleEdge (Subtype.val w))
      (component_eq_app_σ K _)).mpr this

end HasUnitalLifts

end InfinityCat
