import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum
import Canon.AlgebraicTopology.Quasicategory.KanExtension
import Canon.Lemmas.FoundationalLemmas.SpectrificationBelow.TerminalCommaVertex
import Canon.Lemmas.InfinityCat.Filtered.CommaQuasicategory
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner
import Canon.Lemmas.InfinityCat.Stable.ZeroSuspension
import Canon.Lemmas.Quasicategory.EvalAtRestriction
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Left Kan extensions from `Q_n` are zero below `n`

A left Kan extension along `N(Q_n) ⟶ N(ℤ × ℤ)` of a diagram with zero values off the diagonal has
zero values on the diagonal below `n`: the map that moves the points not above `(n, n)` down off the
diagonal gives a diagram under it with zero values there, and with an equivalent restriction.

## Main results

* `FoundationalLemmas.SpectrificationBelow.isZeroVertex_of_isLeftKanExtension`
-/

universe u

open CategoryTheory hiding yonedaEquiv yonedaEquiv_comp
open SimplicialCategory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet
open MonoidalClosed (curry uncurry pre)

noncomputable section

namespace FoundationalLemmas.SpectrificationBelow

/-- The points above `(n, n)` stay, the others move down off the diagonal, unless `a = 1`. -/
def lowerPoint (n : ℤ) (a : Fin 2) (p : ℤ × ℤ) : ℤ × ℤ :=
  if a = 1 ∨ (n, n) ≤ p then p else (min p.1 p.2 - 1, min p.1 p.2)

/-- Moving down is monotone. -/
theorem lowerPoint_mono (n : ℤ) {a b : Fin 2} (hab : a ≤ b) {p q : ℤ × ℤ} (h : p ≤ q) :
    lowerPoint n a p ≤ lowerPoint n b q := by
  obtain ⟨i, j⟩ := p
  obtain ⟨k, l⟩ := q
  simp only [Prod.mk_le_mk] at h
  unfold lowerPoint
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> (try split_ifs) <;>
    (try simp only [Prod.mk_le_mk] at *) <;> omega

/-- The family of diagrams of the grid from the lowered one to the identity. -/
def lowering (n : ℤ) : nerve (ULift.{u} (ℤ × ℤ)) ⊗ Δ[1] ⟶ nerve (ULift.{u} (ℤ × ℤ)) where
  app _ := ↾fun p => Monotone.functor
    (f := fun i => ULift.up (lowerPoint n (stdSimplex.asOrderHom p.2 i) (p.1.obj i).down))
    fun _ _ h => ULift.up_le.2 (lowerPoint_mono n ((stdSimplex.asOrderHom p.2).monotone h)
      (p.1.map (homOfLE h)).le)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

/-- Collapsing the side `(0, ·)` of the square, whose first coordinate is the direction of the
arrows. -/
def arrowTriangle : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] where
  app m := ↾fun (x : (Δ[1] : SSet.{u}).obj m × (Δ[1] : SSet.{u}).obj m) =>
    stdSimplex.objMk ⟨fun l =>
      if stdSimplex.asOrderHom x.1 l = 0 then 0
      else if stdSimplex.asOrderHom x.2 l = 1 then 2 else 1, fun l l' h => by
        have key : ∀ a a' b b' : Fin 2, a ≤ a' → b ≤ b' →
            (if a = 0 then (0 : Fin 3) else if b = 1 then 2 else 1) ≤
              (if a' = 0 then 0 else if b' = 1 then 2 else 1) := by decide
        exact key _ _ _ _ ((stdSimplex.asOrderHom x.1).monotone h)
          ((stdSimplex.asOrderHom x.2).monotone h)⟩

/-- Simplices of the nerve of the grid are determined by their vertices. -/
theorem gridChain_ext {d : SimplexCategoryᵒᵖ} {x y : (nerve (ULift.{u} (ℤ × ℤ))).obj d}
    (h : ∀ l, (x.obj l).down = (y.obj l).down) : x = y :=
  CategoryTheory.Functor.ext (fun l => ULift.ext _ _ (h l)) fun _ _ _ => Subsingleton.elim _ _

/-- An edge between two zero vertices is invertible. -/
theorem isInvertibleEdge_of_isZeroVertex_ends {C : SSet.{u}} [Quasicategory C] {x y : C _⦋0⦌}
    (e : Edge x y) (hx : IsZeroVertex C x) (hy : IsZeroVertex C y) :
    C.IsInvertibleEdge e.edge := by
  rw [SSet.isInvertibleEdge_iff_isIso_homMk]
  exact ⟨(InfinityCat.isZero_hoObj hy).to_ _, (InfinityCat.isZero_hoObj hx).eq_of_src _ _,
    (InfinityCat.isZero_hoObj hy).eq_of_src _ _⟩

/-- If an edge runs into an initial vertex `v` from a vertex with zero image, then the image of `v`
is zero: the identity of `v` factors through that vertex in the homotopy category. -/
theorem isZeroVertex_of_isHomInitial {X C : SSet.{u}} [Quasicategory X] [Quasicategory C]
    (π : X ⟶ C) {v w : X _⦋0⦌} (hv : IsHomInitial X v) (k : Edge w v)
    (hw : IsZeroVertex C (π.app _ w)) : IsZeroVertex C (π.app _ v) := by
  obtain ⟨l⟩ := nonempty_hom_of_trivialFibrations_toUnit (hv w)
  obtain ⟨e⟩ := nonempty_edge_of_homSpace _ _ _ l
  have h := congrArg (hoMap π).map
    ((InfinityCat.subsingleton_hom_of_isHomInitial hv v).elim (hoEdge e ≫ hoEdge k) (𝟙 _))
  have h' : (hoMap π).map (hoEdge e) ≫ (hoMap π).map (hoEdge k) = 𝟙 ((hoMap π).obj (hoVertex v)) :=
    (CategoryTheory.Functor.map_comp _ _ _).symm.trans (h.trans (CategoryTheory.Functor.map_id _ _))
  exact InfinityCat.isZeroVertex_of_iso
    (⟨(hoMap π).map (hoEdge k), (hoMap π).map (hoEdge e),
      (InfinityCat.isZero_hoObj hw).eq_of_src _ _, h'⟩) hw

variable {C : SSet.{u}}

/-- **A left Kan extension from `Q_n`, with the identity as unit, of a diagram that is zero off the
diagonal is zero on the diagonal below `n`.** -/
theorem isZeroVertex_of_isLeftKanExtension {n : ℤ} (Ψ : nerve (ULift.{u} (ℤ × ℤ)) ⟶ C)
    (hΨ : ∀ p : ℤ × ℤ, p.1 ≠ p.2 → IsZeroVertex C (Ψ.app _ (gridVertex p)))
    (h : IsLeftKanExtension (belowInclusion n) (belowInclusion n ≫ Ψ) Ψ
      (snd _ _ ≫ belowInclusion n ≫ Ψ))
    {i : ℤ} (hi : i < n) : IsZeroVertex C (Ψ.app _ (gridVertex (i, i))) := by
  obtain ⟨-, -, hC, hu⟩ := h
  let F := belowInclusion.{u} n
  have hpre : eHomWhiskerRight SSet F C = (pre F).app C := by
    have h₁ := curry_comp_eHomWhiskerRight F ((ihom.ev (nerve (ULift.{u} (ℤ × ℤ)))).app C)
    have h₂ := MonoidalClosed.curry_pre_app F ((ihom.ev (nerve (ULift.{u} (ℤ × ℤ)))).app C)
    rw [← MonoidalClosed.uncurry_id_eq_ev, MonoidalClosed.curry_uncurry] at h₁ h₂
    exact (Category.id_comp _).symm.trans (h₁.trans (h₂.symm.trans (Category.id_comp _)))
  rw [IsUniversalUnit, hpre] at hu
  let D := nerve (ULift.{u} {p : ℤ × ℤ // p.1 ≠ p.2 ∨ n ≤ p.1})
  let Φv : ((ihom D).obj C) _⦋0⦌ := diagramVertex (F ≫ Ψ)
  have hq : curry (fst D Δ[0] ≫ F ≫ Ψ) = const (X := (Δ[0] : SSet.{u})) Φv := by
    rw [← yonedaEquiv_symm_zero]
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
  have gen : ∀ q : (Δ[0] : SSet.{u}) ⟶ (ihom D).obj C, q = const Φv →
      ∀ v : (comma q ((pre F).app C)) _⦋0⦌,
        uncurry (SSet.yonedaEquiv.symm v ≫ comma.toArrow _ _) = snd Δ[1] Δ[0] ≫ q →
        SSet.yonedaEquiv.symm v ≫ comma.toProd _ _ ≫ snd _ _ =
          SSet.yonedaEquiv.symm (diagramVertex Ψ) →
        IsHomInitial _ v → IsZeroVertex C (Ψ.app _ (gridVertex (i, i))) := by
    rintro _ rfl v hA hP hv
    let G := (ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj C
    let Y := (ihom D).obj C
    let p : G ⟶ Y := (pre F).app C
    let q : (Δ[0] : SSet.{u}) ⟶ Y := const Φv
    have := innerFibration_comma_toProd q p
    have : IsIso (snd (Δ[0] : SSet.{u}) G) :=
      ⟨lift (stdSimplex.isTerminalObj₀.from G) (𝟙 G),
        CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp),
        lift_snd _ _⟩
    have : InnerFibration (comma.toProd q p ≫ snd _ _) :=
      ⟨innerFibrations.comp_mem _ _ (mem_innerFibrations _) (MorphismProperty.of_isIso _ _)⟩
    have : Quasicategory (comma q p) := quasicategory_of_innerFibration (comma.toProd q p ≫ snd _ _)
    let t : (Δ[1] : SSet.{u}) ⟶ G := curry (lowering n ≫ Ψ)
    let E : Edge (G.δ 1 (SSet.yonedaEquiv t)) (G.δ 0 (SSet.yonedaEquiv t)) := Edge.mk _ rfl rfl
    -- the ends of the family of diagrams
    have hend : ∀ (j : Fin 2) (r : ℤ × ℤ), (evalAt C (gridVertex r)).app _
        (SSet.yonedaEquiv (const (stdSimplex.obj₀Equiv.symm j) ≫ t : (Δ[0] : SSet.{u}) ⟶ G)) =
          Ψ.app _ (gridVertex (lowerPoint n j r)) := by
      intro j r
      rw [show const (stdSimplex.obj₀Equiv.symm j) ≫ t = curry (fst _ Δ[0] ≫
          lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm j)) ≫ lowering n ≫ Ψ) by
        rw [← MonoidalClosed.curry_natural_left]
        exact congrArg curry (by ext d x; rfl)]
      refine (evalAt_app_diagramVertex _ _).trans (congrArg (Ψ.app _) ?_)
      exact gridChain_ext fun _ => rfl
    have htgt : G.δ 0 (SSet.yonedaEquiv t) = diagramVertex Ψ := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, diagramVertex,
        ← MonoidalClosed.curry_natural_left]
      refine congrArg (fun f => SSet.yonedaEquiv (curry f)) ?_
      ext d x
      exact congrArg (Ψ.app d) (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
        Subsingleton.elim _ _)
    -- its restriction to `Q_n` is invertible, so has an inverse
    have hΦ : p.app _ (G.δ 0 (SSet.yonedaEquiv t)) = Φv := by
      rw [htgt]
      exact pre_app_diagramVertex _ _
    obtain ⟨I⟩ : Nonempty ((E.map p).ofEq rfl hΦ).InvStruct := by
      have hI : Y.IsInvertibleEdge ((E.map p).ofEq rfl hΦ).edge := by
        refine InfinityCat.isInvertibleEdge_of_components _ fun x => ?_
        obtain ⟨⟨r, hr⟩, rfl⟩ : ∃ r, gridVertex r = x :=
          ⟨(nerveEquiv x).down, nerveEquiv.injective rfl⟩
        have hev : p ≫ evalAt C (gridVertex ⟨r, hr⟩) = evalAt C (gridVertex r) :=
          pre_app_comp_evalAt F C _
        let e : Edge _ _ := E.map (evalAt C (gridVertex r))
        change C.IsInvertibleEdge ((p ≫ evalAt C (gridVertex ⟨r, hr⟩)).app _ E.edge)
        rw [hev]
        have es := hend 0 r
        have et := hend 1 r
        rw [← stdSimplex.δ_one_eq_const, stdSimplex.yonedaEquiv_δ_comp] at es
        rw [← stdSimplex.δ_zero_eq_const, stdSimplex.yonedaEquiv_δ_comp] at et
        by_cases hn : (n, n) ≤ r
        · -- the component is degenerate
          have hconst : lift (const (gridVertex r)) (𝟙 (Δ[1] : SSet.{u})) ≫ lowering n =
              const (gridVertex r) := by
            exact NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x =>
              gridChain_ext fun l => if_pos (Or.inr hn))
          have he : (evalAt C (gridVertex r)).app _ E.edge =
              C.σ 0 (Ψ.app _ (gridVertex r)) := by
            have e' : t ≫ evalAt C (gridVertex r) = const (Ψ.app _ (gridVertex r)) := by
              rw [evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
                show lift (const (gridVertex r)) t =
                  lift (const (gridVertex r)) (𝟙 _) ≫ _ ◁ t by
                      rw [lift_whiskerLeft, Category.id_comp],
                Category.assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
                ← Category.assoc, hconst, const_comp]
            exact ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv e')).trans
              (yonedaEquiv_const_one _)
          rw [he]
          exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
        · refine isInvertibleEdge_of_isZeroVertex_ends e ?_ ?_
          · rw [es]
            refine hΨ _ ?_
            simp [lowerPoint, hn]
          · rw [et]
            refine hΨ _ ?_
            obtain ⟨r₁, r₂⟩ := r
            simp only [Prod.mk_le_mk] at hn
            simp only [lowerPoint, true_or, if_true]
            dsimp only at hr
            omega
      rw [SSet.isInvertibleEdge_iff_isIso_homMk] at hI
      exact SSet.nonempty_invStruct_of_isIso_homMk _ hI
    obtain ⟨θ, ⟨σ⟩⟩ : ∃ θ : Edge Φv (p.app _ (G.δ 1 (SSet.yonedaEquiv t))),
        Nonempty (Edge.CompStruct θ ((E.map p).ofEq rfl hΦ) (Edge.id Φv)) :=
      ⟨I.inv, ⟨I.invHomId⟩⟩
    -- the edge of the comma back to `v`
    have face : ∀ (φ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) (x : (Δ[2] : SSet.{u}) _⦋1⦌),
        SSet.yonedaEquiv (φ ≫ arrowTriangle) = x →
        φ ≫ arrowTriangle ≫ SSet.yonedaEquiv.symm σ.simplex =
          SSet.yonedaEquiv.symm ((SSet.yonedaEquiv.symm σ.simplex).app _ x) := by
      intro φ x hx
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← hx, ← SSet.yonedaEquiv_comp, Category.assoc]
    have hface : ∀ j, (SSet.yonedaEquiv.symm σ.simplex).app (op ⦋1⦌)
        (SSet.yonedaEquiv (stdSimplex.δ (n := 1) j)) = Y.δ j σ.simplex := fun j => by
      rw [← SSet.yonedaEquiv_comp, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
    let a : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Y := arrowTriangle ≫ SSet.yonedaEquiv.symm σ.simplex
    have hone : SSet.yonedaEquiv.symm ((Edge.id Φv).edge) = (const Φv : Δ[1] ⟶ Y) :=
      (yonedaEquiv_symm_edge_id _).trans rfl
    have h₀ : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ a =
        stdSimplex.isTerminalObj₀.from Δ[1] ≫ q := by
      rw [face _ ((Δ[2] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          (stdSimplex.obj₀Equiv.symm 0))
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl), NatTrans.naturality_apply]
      have h2 : (SSet.yonedaEquiv.symm σ.simplex).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) = Φv := by
        refine Eq.trans ?_ θ.src_eq
        refine Eq.trans ?_ (congrArg (Y.δ 1) ((hface 2).trans σ.d₂))
        rw [show (stdSimplex.obj₀Equiv.symm 0 : (Δ[2] : SSet.{u}) _⦋0⦌) =
            (Δ[2] : SSet.{u}).δ 1 (SSet.yonedaEquiv (stdSimplex.δ (n := 1) 2)) from
            SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl]
        exact NatTrans.naturality_apply (SSet.yonedaEquiv.symm σ.simplex) _ _
      rw [h2, comp_const]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      rfl
    have h₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ a = t ≫ p := by
      rw [face _ (SSet.yonedaEquiv (stdSimplex.δ (n := 1) 0))
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl), hface, σ.d₀]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      rfl
    obtain ⟨k, hk, hk'⟩ : ∃ k : (Δ[1] : SSet.{u}) ⟶ comma q p,
        k ≫ comma.toArrow q p = curry a ∧ k ≫ comma.toProd q p ≫ snd _ _ = t := by
      refine ⟨pullback.lift (curry a) (lift (stdSimplex.isTerminalObj₀.from Δ[1]) t) ?_,
        pullback.lift_fst _ _ _, (pullback.lift_snd_assoc _ _ _ _).trans (lift_snd _ _)⟩
      apply CartesianMonoidalCategory.hom_ext
      · refine ((Category.assoc _ _ _).trans (congrArg (curry a ≫ ·) (lift_fst _ _))).trans
          (((curry_comp_evVertex 0 a).trans ?_).trans
            ((Category.assoc _ _ _).trans ((congrArg (lift _ t ≫ ·) (tensorHom_fst _ _)).trans
              ((lift_fst_assoc _ _ _).trans ((Category.assoc _ _ _).symm.trans
                (comp_toEHomStdSimplexZero_eq _))))).symm)
        rw [h₀]
      · refine ((Category.assoc _ _ _).trans (congrArg (curry a ≫ ·) (lift_snd _ _))).trans
          (((curry_comp_evVertex 1 a).trans ?_).trans
            ((Category.assoc _ _ _).trans ((congrArg (lift _ t ≫ ·) (tensorHom_snd _ _)).trans
              ((lift_snd_assoc _ _ _).trans ((Category.assoc _ _ _).symm.trans
                (comp_toEHomStdSimplexZero_eq _))))).symm)
        rw [h₁]
    have hk₁ : const (stdSimplex.obj₀Equiv.symm 1) ≫ k = SSet.yonedaEquiv.symm v := by
      apply pullback.hom_ext
      · refine MonoidalClosed.uncurry_injective ?_
        change uncurry ((const _ ≫ k) ≫ comma.toArrow q p) =
          uncurry (SSet.yonedaEquiv.symm v ≫ comma.toArrow q p)
        refine (congrArg uncurry ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hk))).trans ?_
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, hA]
        have hc : (Δ[1] : SSet.{u}) ◁
            (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
              fst _ _ ≫ lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [hc, Category.assoc, face _ (SSet.yonedaEquiv (stdSimplex.δ (n := 1) 1))
          (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl), hface, σ.d₁, hone, comp_const,
          comp_const]
      · change (const _ ≫ k) ≫ comma.toProd q p = SSet.yonedaEquiv.symm v ≫ comma.toProd q p
        refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
        rw [Category.assoc, Category.assoc, Category.assoc, hk', hP, ← htgt,
          ← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, Equiv.symm_apply_apply]
    have e₁ : (comma q p).δ 0 (SSet.yonedaEquiv k) = v := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, hk₁,
        Equiv.apply_symm_apply]
    let K : Edge _ v := Edge.mk (SSet.yonedaEquiv k) rfl e₁
    let π : comma q p ⟶ C := comma.toProd q p ≫ snd _ _ ≫ evalAt C (gridVertex (i, i))
    have hπ : ∀ w : (comma q p) _⦋0⦌, π.app _ w = (evalAt C (gridVertex (i, i))).app _
        ((comma.toProd q p ≫ snd _ _).app _ w) := fun w => rfl
    have hπv : π.app _ v = Ψ.app _ (gridVertex (i, i)) := by
      rw [hπ, ← Equiv.apply_symm_apply SSet.yonedaEquiv v, ← SSet.yonedaEquiv_comp, hP,
        Equiv.apply_symm_apply, evalAt_app_diagramVertex]
    rw [← hπv]
    refine isZeroVertex_of_isHomInitial π hv K ?_
    rw [hπ, ← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, hk',
      stdSimplex.δ_one_eq_const, hend]
    refine hΨ _ ?_
    simp [lowerPoint, not_le.2 hi]
  obtain ⟨v, hA, hP, hv⟩ := hu
  refine gen _ hq v ?_ ?_ hv
  · refine ((congrArg uncurry hA).trans (MonoidalClosed.uncurry_curry _)).trans ?_
    rw [← MonoidalClosed.curry_natural_left, whiskerLeft_fst_assoc]
    refine congrArg curry ?_
    rw [lift_snd_assoc]
  · exact hP.trans (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm

end FoundationalLemmas.SpectrificationBelow

end
