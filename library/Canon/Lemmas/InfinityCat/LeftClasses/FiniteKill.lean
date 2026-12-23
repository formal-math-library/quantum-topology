import Canon.Lemmas.InfinityCat.CompactObjects.SliceLifts
import Canon.Lemmas.InfinityCat.EdgeColimit
import Canon.Lemmas.InfinityCat.LeftClasses.FiniteLegs
import Canon.Lemmas.InfinityCat.LeftClasses.WeakKernels

/-!
# A class that dies in a filtered colimit dies at a later value

A class over a finite shape that dies in the colimit of a small diagram dies over a larger finite
shape: the diagram is the union of its skeleta, and of the cells of one dimension finitely many
matter.  For a filtered diagram the finite shape has a cone to one value, so the class dies there.

## Main results

* `InfinityCat.LeftClass.exists_finite_kill`: death over a finite shape.
* `InfinityCat.LeftClass.exists_kill_leg`: death at a later value.
-/

universe w u

open CategoryTheory Simplicial Opposite SSet Limits MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.LeftClass

open altSlice

variable {C : SSet.{u}} [Quasicategory C]
  [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory]
  (hwk : HasWeakKernels ((truncation 2).obj C).HomotopyCategory)
  (hcoprod : ∀ (J : Type u) [Small.{w} J],
    Limits.HasColimitsOfShape (Discrete J) ((truncation 2).obj C).HomotopyCategory)
  (hcolim : ∀ (K : SSet.{u}) [∀ n, Small.{w} (K.obj n)] (p : K ⟶ C),
    ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c)
  {X : ((truncation 2).obj C).HomotopyCategory} (hX : MeetsFinitely.{w} X) (hX' : LiftsAlong X)

include hwk hcoprod hcolim hX hX' in
/-- A diagram whose shape has dimension `< n` outside a finite subcomplex: what dies in the
colimit dies over a finite shape. -/
theorem exists_finite_kill_of_excess (n : ℕ) : ∀ (L : SSet.{u}) [∀ m, Small.{w} (L.obj m)]
    (E : L.Subcomplex) [SSet.Finite (E : SSet.{u})], L.skeleton n ⊔ E = ⊤ →
    ∀ (p : L ⟶ C) {c : (altSlice p) _⦋0⦌} (_ : IsStronglyInitial c) {A₀ : SSet.{u}}
      (e₀ : A₀ ⟶ L), Subcomplex.range e₀ ≤ E → ∀ {p₀ : A₀ ⟶ C} (h₀ : e₀ ≫ p = p₀)
      {c₀ : (altSlice p₀) _⦋0⦌} (hc₀ : IsStronglyInitial c₀)
      (α : X ⟶ hoObj ((altSlice.forget p₀).app _ c₀)),
      α ≫ cls hc₀ (app_map (restrictTo e₀ h₀) (restrictTo_forget e₀ h₀) c) = 0 →
    ∃ (A : SSet.{u}) (_ : A.Finite) (k : A ⟶ L) (pA : A ⟶ C) (cA : (altSlice pA) _⦋0⦌)
      (j : A₀ ⟶ A) (hj : j ≫ pA = p₀), k ≫ p = pA ∧ j ≫ k = e₀ ∧ IsStronglyInitial cA ∧
        α ≫ cls hc₀ (app_map (restrictTo j hj) (restrictTo_forget j hj) cA) = 0 := by
  induction n with
  | zero =>
    intro L _ E _ hE p c hc A₀ e₀ he₀ p₀ h₀ c₀ hc₀ α hα
    rw [skeleton_zero, bot_sup_eq] at hE
    subst hE
    exact ⟨L, (finite_subcomplex_top_iff L).1 inferInstance, 𝟙 L, p, c, e₀, h₀,
      Category.id_comp p, Category.comp_id e₀, hc, hα⟩
  | succ n ih =>
    intro L _ E _ hE p c hc A₀ e₀ he₀ p₀ h₀ c₀ hc₀ α hα
    let i : ((L.skeleton n ⊔ E : L.Subcomplex) : SSet.{u}) ⟶ L := Subcomplex.ι _
    have hS : skeletonOfMono i n = L.skeleton n ⊔ E :=
      (congrArg (· ⊔ L.skeleton n) (Subfunctor.range_ι _)).trans (sup_eq_left.2 le_sup_left)
    have htop : skeletonOfMono i (n + 1) = ⊤ := by
      refine top_le_iff.1 (hE.ge.trans (sup_le le_sup_right ?_))
      exact le_sup_left.trans' ((le_sup_right : E ≤ L.skeleton n ⊔ E).trans
        (Subfunctor.range_ι _).ge)
    let top := (skeletonOfMono i (n + 1)).ι
    have : IsIso top := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro m
      rw [isIso_iff_bijective]
      refine ⟨Subtype.val_injective, fun x => ⟨⟨x, ?_⟩, rfl⟩⟩
      rw [htop]
      trivial
    have sq : IsPushout (relativeCellComplexOfMono.t i n) (relativeCellComplexOfMono.l i n)
        (skeletonOfMono i n).ι (relativeCellComplexOfMono.b i n ≫ top) :=
      (relativeCellComplexOfMono.isPushout i n).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (asIso top) (by simp) (by simp) (by simp; rfl) (by simp)
    let J := relativeCellComplexOfMono.Cell i n
    have : Small.{w} J := small_of_injective (f := fun c : J => c.simplex)
      fun c c' h => relativeCellComplexOfMono.Cell.ext h
    have := hcoprod J
    obtain ⟨a, ha⟩ := hcolim _ ((skeletonOfMono i n).ι ≫ p)
    let eS : A₀ ⟶ skeletonOfMono i n := Subcomplex.lift e₀
      (he₀.trans ((le_sup_right : E ≤ L.skeleton n ⊔ E).trans hS.ge))
    have heS : eS ≫ (skeletonOfMono i n).ι = e₀ := Subcomplex.lift_ι _ _
    have hpS : eS ≫ (skeletonOfMono i n).ι ≫ p = p₀ := by rw [reassoc_of% heS, h₀]
    let αS := α ≫ cls hc₀ (app_map (restrictTo eS hpS) (restrictTo_forget eS hpS) a)
    have hαS : αS ≫ cls ha (app_map (restrictTo (skeletonOfMono i n).ι rfl)
        (restrictTo_forget _ rfl) c) = 0 := by
      rw [Category.assoc]
      exact (congrArg (α ≫ ·) (cls_trans eS (skeletonOfMono i n).ι heS rfl hpS h₀ ha hc₀ c
        rfl)).trans hα
    obtain ⟨s, hs⟩ := exists_finset_kill_of_pieces hwk hX hX'
      (fun _ : J => (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) (fun _ q => hcolim _ q)
      (fun _ q => hcolim _ q) sq p hc ha αS hαS
    -- the part with the chosen cells
    let R : L.Subcomplex := ⨆ j : Option s,
      Option.elim j E fun j => Subcomplex.range j.1.map
    have : SSet.Finite (R : SSet.{u}) := (finite_iSup_iff _).2 fun j => by
      cases j <;> dsimp [Option.elim] <;> infer_instance
    have hER : E ≤ R :=
      le_iSup (fun j : Option s => Option.elim j E fun j => Subcomplex.range j.1.map) none
    let L₁ : L.Subcomplex := skeletonOfMono i n ⊔ R
    obtain ⟨c₁, hc₁⟩ := hcolim _ (L₁.ι ≫ p)
    let i₁ : (skeletonOfMono i n : SSet.{u}) ⟶ L₁ := Subcomplex.homOfLE le_sup_left
    have hi₁ : i₁ ≫ L₁.ι = (skeletonOfMono i n).ι := Subcomplex.homOfLE_ι _
    have hi₁p : i₁ ≫ L₁.ι ≫ p = (skeletonOfMono i n).ι ≫ p := by rw [reassoc_of% hi₁]
    have hkill := hs _ i₁ L₁.ι hi₁p hi₁ (fun j hj => ⟨Subcomplex.lift j.map
      ((le_iSup (fun j : Option s => Option.elim j E fun j => Subcomplex.range j.1.map)
        (some ⟨j, hj⟩)).trans le_sup_right),
      (Subcomplex.lift_ι _ _).trans (relativeCellComplexOfMono.Cell.ι_b_ι j).symm⟩)
      inferInstance c₁ hc₁
    let e₁ : A₀ ⟶ L₁ := eS ≫ i₁
    have he₁ : e₁ ≫ L₁.ι = e₀ := by rw [Category.assoc, hi₁, heS]
    have hpe₁ : e₁ ≫ L₁.ι ≫ p = p₀ := by rw [reassoc_of% he₁, h₀]
    have hα₁ : α ≫ cls hc₀ (app_map (restrictTo e₁ hpe₁) (restrictTo_forget e₁ hpe₁) c₁) = 0 := by
      rw [← cls_trans eS i₁ rfl hi₁p hpS hpe₁ ha hc₀ c₁ rfl, ← Category.assoc]
      exact hkill
    let E₁ : (L₁ : SSet.{u}).Subcomplex := R.preimage L₁.ι
    let g : (E₁ : SSet.{u}) ⟶ R := Subcomplex.lift (E₁.ι ≫ L₁.ι)
      ((Subcomplex.range_comp _ _).le.trans
        ((Subcomplex.image_le_iff _ _ _).2 (Subfunctor.range_ι _).le))
    have : Mono g := mono_of_mono_fac (Subcomplex.lift_ι (E₁.ι ≫ L₁.ι) _)
    have : SSet.Finite (E₁ : SSet.{u}) := finite_of_mono g
    have hE₁ : (L₁ : SSet.{u}).skeleton n ⊔ E₁ = ⊤ := by
      rw [← top_le_iff, Subcomplex.le_iff_contains_nonDegenerate]
      intro d x _
      have hx : x.1.1 ∈ (L.skeleton n).obj _ ∨ x.1.1 ∈ R.obj _ := by
        rcases x.1.2 with h | h
        · rw [hS] at h
          rcases h with h | h
          · exact .inl h
          · exact .inr (hER _ h)
        · exact .inr h
      rcases hx with h | h
      · exact Or.inl (mem_skeleton _ _ ((L.mem_skeleton_obj_iff_of_nonDegenerate
          ⟨x.1.1, (L₁.mem_nonDegenerate_iff x.1).1 x.2⟩ n).1 h))
      · exact Or.inr h
    have hre₁ : Subcomplex.range e₁ ≤ E₁ := by
      rintro d _ ⟨x, rfl⟩
      exact hER _ (he₀ _ ⟨x, (congrArg (fun φ : A₀ ⟶ L => φ.app d x) he₁).symm⟩)
    obtain ⟨A, hA, k, pA, cA, j, hj, hk, hjk, hcA, h⟩ :=
      ih _ E₁ hE₁ (L₁.ι ≫ p) hc₁ e₁ hre₁ hpe₁ hc₀ α hα₁
    exact ⟨A, hA, k ≫ L₁.ι, pA, cA, j, hj, (Category.assoc _ _ _).trans hk,
      by rw [reassoc_of% hjk, he₁], hcA, h⟩

include hwk hcoprod hcolim hX hX' in
/-- **Death over a finite shape.**  A class over a finite shape that is killed in the colimit of a
small diagram is killed over a larger finite shape. -/
theorem exists_finite_kill [Small.{w} (ULift.{u} ℕ)]
    [HasBinaryCoproducts ((truncation 2).obj C).HomotopyCategory] (L : SSet.{u})
    [∀ m, Small.{w} (L.obj m)] (p : L ⟶ C) {c : (altSlice p) _⦋0⦌} (hc : IsStronglyInitial c)
    {A₀ : SSet.{u}} [A₀.Finite] (e₀ : A₀ ⟶ L) {p₀ : A₀ ⟶ C} (h₀ : e₀ ≫ p = p₀)
    {c₀ : (altSlice p₀) _⦋0⦌} (hc₀ : IsStronglyInitial c₀)
    (α : X ⟶ hoObj ((altSlice.forget p₀).app _ c₀))
    (hα : α ≫ cls hc₀ (app_map (restrictTo e₀ h₀) (restrictTo_forget e₀ h₀) c) = 0) :
    ∃ (A : SSet.{u}) (_ : A.Finite) (k : A ⟶ L) (pA : A ⟶ C) (cA : (altSlice pA) _⦋0⦌)
      (j : A₀ ⟶ A) (hj : j ≫ pA = p₀), k ≫ p = pA ∧ j ≫ k = e₀ ∧ IsStronglyInitial cA ∧
        α ≫ cls hc₀ (app_map (restrictTo j hj) (restrictTo_forget j hj) cA) = 0 := by
  let Y := relativeCellComplex L
  let cF : Cocone Y.F := ⟨L, Y.incl⟩
  have := hcoprod (ULift.{u} ℕ)
  have hsmall : ∀ n m, Small.{w} ((Y.F.obj n).obj m) := fun n m =>
    inferInstanceAs (Small.{w}
      ((skeletonOfMono (Subcomplex.ι (⊥ : L.Subcomplex)) n : SSet.{u}).obj m))
  have hι : ∀ n, Mono (cF.ι.app n) := fun n =>
    inferInstanceAs (Mono (skeletonOfMono (Subcomplex.ι (⊥ : L.Subcomplex)) n).ι)
  have hmono : ∀ n : ℕ, Mono (Y.F.map (homOfLE n.le_succ)) := fun n =>
    have : Mono (Y.F.map (homOfLE n.le_succ) ≫ cF.ι.app (n + 1)) := by
      rw [cF.w]
      exact hι n
    mono_of_mono _ (cF.ι.app (n + 1))
  choose cn hcn using fun n => @hcolim _ (hsmall n) (cF.ι.app n ≫ p)
  obtain ⟨d, _⟩ := SSet.hasDimensionLT_of_finite A₀
  have hle : Subcomplex.range e₀ ≤ skeletonOfMono (Subcomplex.ι (⊥ : L.Subcomplex)) d := by
    rw [Subcomplex.le_iff_contains_nonDegenerate]
    intro m x hx
    refine (mem_skeletonOfMono_obj_iff_of_nonDegenerate _ x d).2 (Or.inr ?_)
    have := SSet.hasDimensionLT_of_epi (Subcomplex.toRange e₀) d
    exact (Subcomplex.range e₀ : SSet.{u}).dim_lt_of_nonDegenerate
      ⟨⟨x.1, hx⟩, ((Subcomplex.range e₀).mem_nonDegenerate_iff ⟨x.1, hx⟩).2 x.2⟩ d
  let ed : A₀ ⟶ Y.F.obj d := Subcomplex.lift e₀ hle
  have hed : ed ≫ cF.ι.app d = e₀ := Subcomplex.lift_ι _ _
  have hpd : ed ≫ cF.ι.app d ≫ p = p₀ := by rw [reassoc_of% hed, h₀]
  let αd := α ≫ cls hc₀ (app_map (restrictTo ed hpd) (restrictTo_forget ed hpd) (cn d))
  obtain ⟨m, hm, hkill⟩ := exists_stage_kill hwk hX hX' (cF := cF) Y.isColimit hmono p hc hcn d αd
    (by
      rw [Category.assoc]
      exact (congrArg (α ≫ ·) (cls_trans ed (cF.ι.app d) hed rfl hpd h₀ (hcn d) hc₀ c rfl)).trans hα)
  let e : A₀ ⟶ Y.F.obj m := ed ≫ Y.F.map (homOfLE hm)
  have he : e ≫ cF.ι.app m = e₀ := by rw [Category.assoc, cF.w, hed]
  have hpe : e ≫ cF.ι.app m ≫ p = p₀ := by rw [reassoc_of% he, h₀]
  have hαe : α ≫ cls hc₀ (app_map (restrictTo e hpe) (restrictTo_forget e hpe) (cn m)) = 0 := by
    rw [← cls_trans ed (Y.F.map (homOfLE hm)) rfl (cF.w_assoc _ p) hpd hpe (hcn d) hc₀ (cn m) rfl,
      ← Category.assoc]
    exact hkill
  have := hasDimensionLT_skeletonOfMono_bot L m
  have : SSet.Finite (Subcomplex.range e : SSet.{u}) := SSet.finite_of_epi (Subcomplex.toRange e)
  have hE : (Y.F.obj m).skeleton m ⊔ Subcomplex.range e = ⊤ := by
    rw [← top_le_iff, Subcomplex.le_iff_contains_nonDegenerate]
    intro k x _
    exact Or.inl (mem_skeleton _ _ (dim_lt_of_nonDegenerate
      (skeletonOfMono (Subcomplex.ι (⊥ : L.Subcomplex)) m : SSet.{u}) x m))
  obtain ⟨A, hA, k, pA, cA, j, hj, hk, hjk, hcA, h⟩ := exists_finite_kill_of_excess hwk hcoprod
    hcolim hX hX' m _ (Subcomplex.range e) hE (cF.ι.app m ≫ p) (hcn m) e le_rfl hpe hc₀ α hαe
  exact ⟨A, hA, k ≫ cF.ι.app m, pA, cA, j, hj, (Category.assoc _ _ _).trans hk,
    by rw [reassoc_of% hjk, he], hcA, h⟩

omit [Quasicategory C] [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] in
/-- The edge of a cylinder at a vertex. -/
theorem exists_edge_along {A K : SSet.{u}} (H : A ⊗ Δ[1] ⟶ K) (x : A _⦋0⦌) :
    ∃ l : Edge ((ι₀ ≫ H).app _ x) ((ι₁ ≫ H).app _ x),
      l.toMap = CartesianMonoidalCategory.lift (SSet.const x) (𝟙 Δ[1]) ≫ H := by
  have hv : ∀ i : Fin 2, (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u}))).app _
      (stdSimplex.obj₀Equiv.symm i) =
        ((x, stdSimplex.obj₀Equiv.symm i) : (A ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :=
    fun i => Prod.ext (const_app_zero x (stdSimplex.obj₀Equiv.symm i)) rfl
  refine ⟨(unitEdge.map (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 Δ[1]) ≫ H)).ofEq
    (congrArg (H.app _) ((hv 0).trans
      (Prod.ext rfl (const_app_zero (stdSimplex.obj₀Equiv.symm 0) x).symm)))
    (congrArg (H.app _) ((hv 1).trans
      (Prod.ext rfl (const_app_zero (stdSimplex.obj₀Equiv.symm 1) x).symm))), ?_⟩
  refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
  let φ : (Δ[1] : SSet.{u}) ⟶ K := CartesianMonoidalCategory.lift (SSet.const x) (𝟙 Δ[1]) ≫ H
  exact (congrArg (φ.app _) (show unitEdge.edge = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) from rfl)
    ).trans ((SSet.yonedaEquiv_comp (𝟙 (Δ[1] : SSet.{u})) φ).symm.trans
      (congrArg SSet.yonedaEquiv (Category.id_comp φ)))

omit [Quasicategory C] [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] in
/-- A left inverse of the class of the strongly initial vertex is a right inverse. -/
theorem eq_id_of_comp_cls_self {T : SSet.{u}} {π : T ⟶ C} {c : T _⦋0⦌} (hc : IsStronglyInitial c)
    {z : C _⦋0⦌} (hz : π.app _ c = z) (b : hoObj z ⟶ hoObj (π.app _ c))
    (hb : b ≫ cls hc hz = 𝟙 _) : cls hc hz ≫ b = 𝟙 _ := by
  subst hz
  rw [cls_self, Category.comp_id] at hb
  rw [cls_self, Category.id_comp, hb]

omit [Quasicategory C] [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] in
/-- Every morphism to the image of a strongly initial vertex lifts along its class. -/
theorem exists_comp_cls_self {T : SSet.{u}} {π : T ⟶ C} {c : T _⦋0⦌} (hc : IsStronglyInitial c)
    {Y : ((truncation 2).obj C).HomotopyCategory} {z : C _⦋0⦌} (hz : π.app _ c = z)
    (a : Y ⟶ hoObj z) : ∃ α : Y ⟶ hoObj (π.app _ c), α ≫ cls hc hz = a := by
  subst hz
  exact ⟨a, by rw [cls_self, Category.comp_id]⟩

omit [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] in
/-- The class of a cocone on a point is its edge. -/
theorem cls_point {x y : C _⦋0⦌} (f : Edge x y) {c₀ : (altSlice (SSet.const x : Δ[0] ⟶ C)) _⦋0⦌}
    (hc₀ : IsStronglyInitial c₀) (d' : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hd' : d' = snd _ _ ≫ f.toMap) (h₀ : ι₀ ≫ d' = SSet.const x) (h₁ : ι₁ ≫ d' = SSet.const y) :
    cls hc₀ (forget_coconeVertexOf d' y h₀ h₁) =
      cls hc₀ (forget_coconeVertexOf (SSet.const x : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ C) x
        (comp_const _ _) (comp_const _ _)) ≫ edgeClass f := by
  have hf₀ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ f.toMap =
      SSet.const x := (congrArg (· ≫ f.toMap) stdSimplex.δ_one_eq_const.symm).trans (δ_one_toMap f)
  have hxy : ∀ {Z : SSet.{u}}, (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Z ⟶ Δ[1]) ≫ f.toMap =
      SSet.const x := fun {Z} => by
    have := (stdSimplex.isTerminalObj₀.from Z : Z ⟶ Δ[0]) ≫= hf₀
    rwa [← Category.assoc, comp_const, comp_const] at this
  refine cls_comp_of_square hc₀ f (comp_const _ _) (comp_const _ _) h₀ h₁
    (sideMin (Δ[0] : SSet.{u}) ≫ f.toMap) ?_ ?_ ?_ ?_
  · rw [← Category.assoc, ι₀_sideMin, comp_const, hxy]
  · rw [← Category.assoc, ι₁_sideMin]
  · rw [← Category.assoc, side_zero_sideMin, hxy]
  · rw [← Category.assoc, side_one_sideMin, hd']

include hwk hcoprod hcolim hX hX' in
/-- **Death at a later value.**  In a filtered diagram a morphism to a value that is killed by the
leg there is killed by the edge to some later value. -/
theorem exists_kill_leg [Small.{w} (ULift.{u} ℕ)]
    [HasBinaryCoproducts ((truncation 2).obj C).HomotopyCategory] {K : SSet.{u}}
    [∀ n, Small.{w} (K.obj n)] (hK : SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K)
    (h : K ⊗ Δ[1] ⟶ C) {y : C _⦋0⦌} (hh : IsColimitCocone h y) (k : K _⦋0⦌)
    (a : X ⟶ hoObj ((ι₀ ≫ h).app _ k)) (ℓ : Edge ((ι₀ ≫ h).app _ k) y)
    (hℓ : ℓ.toMap = CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ h)
    (ha : a ≫ edgeClass ℓ = 0) :
    ∃ (k' : K _⦋0⦌) (l : Edge k k'), a ≫ edgeClass (l.map (ι₀ ≫ h)) = 0 := by
  obtain ⟨hy, -⟩ := id hh
  have hc := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h y rfl hy).1 hh
  let e₀ : (Δ[0] : SSet.{u}) ⟶ K := SSet.const k
  have h₀ : e₀ ≫ ι₀ ≫ h = SSet.const ((ι₀ ≫ h).app _ k) := const_comp _ _
  let d₀ : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ C := SSet.const ((ι₀ ≫ h).app _ k)
  have hc₀ : IsStronglyInitial (coconeVertexOf d₀ _
      (comp_const _ _ : ι₀ ≫ d₀ = SSet.const ((ι₀ ≫ h).app _ k)) (comp_const _ _)) :=
    (isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ _ _).1
      (isColimitCocone_const_stdSimplex_zero _)
  obtain ⟨α, hα⟩ := exists_comp_cls_self hc₀
    (forget_coconeVertexOf d₀ _ (comp_const _ _) (comp_const _ _)) a
  have hsnd : ∀ {Z : SSet.{u}} (v : Z _⦋0⦌), (SSet.const v : (Δ[0] : SSet.{u}) ⟶ Z) ▷ Δ[1] =
      snd _ _ ≫ CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) := fun v =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have hα' : α ≫ cls hc₀ ((app_map (restrictTo e₀ h₀) (restrictTo_forget e₀ h₀) _).trans
      (forget_coconeVertexOf h y rfl hy)) = 0 := by
    rw [cls_congr hc₀ (restrictTo_coconeVertexOf e₀ h₀ h y rfl hy) _
      (forget_coconeVertexOf _ _ _ _),
      cls_point ℓ hc₀ (e₀ ▷ Δ[1] ≫ h) (by rw [hℓ, hsnd, Category.assoc]),
      ← Category.assoc, hα, ha]
  have hα₀ : α ≫ cls hc₀ (app_map (restrictTo e₀ h₀) (restrictTo_forget e₀ h₀)
      (coconeVertexOf h y rfl hy)) = 0 := by
    obtain ⟨b, hb⟩ := exists_comp_cls_self hc (forget_coconeVertexOf h y rfl hy) (𝟙 (hoObj y))
    have e := cls_map (leftFibrations_forget _) hc hc₀ (restrictTo e₀ h₀)
      (restrictTo_forget e₀ h₀) (forget_coconeVertexOf h y rfl hy)
      (app_map _ (restrictTo_forget e₀ h₀) _)
      ((app_map (restrictTo e₀ h₀) (restrictTo_forget e₀ h₀) _).trans
        (forget_coconeVertexOf h y rfl hy))
    rw [e, ← Category.assoc] at hα'
    have := congrArg (· ≫ b) hα'
    simp only [Category.assoc, zero_comp] at this
    rwa [(eq_id_of_comp_cls_self hc _ b hb), Category.comp_id] at this
  obtain ⟨A, hA, kA, pA, cA, j, hj, hkA, hjk, hcA, hkill⟩ :=
    exists_finite_kill hwk hcoprod hcolim hX hX' K (ι₀ ≫ h) hc e₀ h₀ hc₀ α hα₀
  obtain ⟨v, H, hH₀, hH₁⟩ := hK.exists_homotopy_const le_rfl A kA
  let D : Δ[1] ⟶ K :=
    CartesianMonoidalCategory.lift (SSet.const (j.app _ (stdSimplex.obj₀Equiv.symm 0))) (𝟙 _) ≫ H
  have hj₀ : kA.app _ (j.app _ (stdSimplex.obj₀Equiv.symm 0)) = k :=
    (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ K => φ.app _ (stdSimplex.obj₀Equiv.symm 0)) hjk).trans
      (const_app_vertex _ _)
  obtain ⟨l₀, hl₀⟩ := exists_edge_along H (j.app _ (stdSimplex.obj₀Equiv.symm 0))
  let l : Edge k v := l₀.ofEq
    ((congrArg (fun φ : A ⟶ K => φ.app _ (j.app _ (stdSimplex.obj₀Equiv.symm 0))) hH₀).trans hj₀)
    ((congrArg (fun φ : A ⟶ K => φ.app _ (j.app _ (stdSimplex.obj₀Equiv.symm 0))) hH₁).trans
      (const_app_vertex _ _))
  have hlm : (l.map (ι₀ ≫ h)).toMap = D ≫ ι₀ ≫ h := by
    rw [toMap_map]
    exact congrArg (· ≫ _) hl₀
  have hje : j = SSet.const (j.app _ (stdSimplex.obj₀Equiv.symm 0)) :=
    SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_const _).trans
      (congrArg (j.app _) (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))).symm
  -- the cone to the later value, restricted to the point
  have hd₀ : ι₀ ≫ H ≫ ι₀ ≫ h = pA := by rw [← Category.assoc, hH₀, hkA]
  have hd₁ : ι₁ ≫ H ≫ ι₀ ≫ h = SSet.const ((ι₀ ≫ h).app _ v) := by
    rw [← Category.assoc, hH₁, const_comp]
  refine ⟨v, l, ?_⟩
  have e₁ := cls_point (l.map (ι₀ ≫ h)) hc₀ (j ▷ Δ[1] ≫ H ≫ ι₀ ≫ h)
    (by
      rw [hlm, hje, hsnd]
      simp only [D, Category.assoc])
    (by rw [ι₀_comp_assoc, hd₀, hj]) (by rw [ι₁_comp_assoc, hd₁, comp_const])
  rw [← hα, Category.assoc, ← e₁,
    cls_congr hc₀ (restrictTo_coconeVertexOf j hj (H ≫ ι₀ ≫ h) _ hd₀ hd₁).symm _
      ((app_map (restrictTo j hj) (restrictTo_forget j hj) _).trans
        (forget_coconeVertexOf (H ≫ ι₀ ≫ h) _ hd₀ hd₁)),
    cls_map (leftFibrations_forget _) hcA hc₀ (restrictTo j hj) (restrictTo_forget j hj)
      (forget_coconeVertexOf (H ≫ ι₀ ≫ h) _ hd₀ hd₁) (app_map _ (restrictTo_forget j hj) cA),
    ← Category.assoc, hkill, zero_comp]

end InfinityCat.LeftClass
