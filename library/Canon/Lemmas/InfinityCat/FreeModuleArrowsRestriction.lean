import Canon.Lemmas.InfinityCat.CoCartesianComposition
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.FreeModuleArrows
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex

/-!
# Free arrows in the restriction of a module along the cut functor

For a module `(s, r)` over a symmetric monoidal infinity-category, restricted along the cut
functor to a left action, an arrow is free exactly if there are edges of the module itself over
the cuts of the edges of `N(Δᵒᵖ)` with the same properties: coCartesian edges and homotopies over
a given edge of the base do not change under base change.

## Main results

* `InfinityCat.IsFreeArrow.exists_edges`
* `InfinityCat.isFreeArrow_of_edges`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

open HomotopyAction
open InfinityCat.LocalizationExistence (pairEdge)

/-- The composite of coCartesian edges over the nerve of a category is coCartesian. -/
theorem IsCoCartesianEdge.comp_of_homMk_eq {D : Type u} [Category.{0} D] {X : SSet.{u}}
    [Quasicategory X] {p : X ⟶ nerve D} (hp : InnerFibration p) {x y z : X _⦋0⦌} {f : Edge x y}
    {g : Edge y z} {k : Edge x z} (h : HomotopyCategory.homMk f.toTruncated ≫
      HomotopyCategory.homMk g.toTruncated = HomotopyCategory.homMk k.toTruncated)
    (hf : IsCoCartesianEdge p f.edge) (hg : IsCoCartesianEdge p g.edge) :
    IsCoCartesianEdge p k.edge := by
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff f g k).2 h
  have := IsCoCartesianEdge.comp_triangle hp t.simplex (t.d₂.symm ▸ hf) (t.d₀.symm ▸ hg)
  rwa [t.d₁] at this

/-- An edge homotopic to a coCartesian edge over the nerve of a category is coCartesian. -/
theorem IsCoCartesianEdge.of_homMk_eq {D : Type u} [Category.{0} D] {X : SSet.{u}}
    [Quasicategory X] {p : X ⟶ nerve D} (hp : InnerFibration p) {x y : X _⦋0⦌} {e e' : Edge x y}
    (h : HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk e'.toTruncated)
    (he : IsCoCartesianEdge p e.edge) : IsCoCartesianEdge p e'.edge := by
  exact comp_of_homMk_eq hp
    ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans ((Category.comp_id _).trans h)) he
    (isCoCartesianEdge_of_isInvertibleEdge hp (Edge.id y)
      ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩)

variable {V M T : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {v : NDelta.{u} 1 ⊗ T ⟶ commutativeModuleRestriction s}

variable (s) in
/-- The module under its restriction. -/
noncomputable abbrev restrictionFst : commutativeModuleRestriction s ⟶ M :=
  pullback.fst _ _

/-- A simplex of the restriction lies over the cut of its index. -/
theorem restriction_condition {n : ℕ} (z : (commutativeModuleRestriction s) _⦋n⦌) :
    s.app _ ((restrictionFst s).app _ z) =
      NMarked.cut.{u}.app _ ((pullback.snd s NMarked.cut.{u}).app _ z) :=
  congrArg (fun k : commutativeModuleRestriction s ⟶ NMarked.{u} Unit => k.app _ z)
    pullback.condition

/-- The edges of the module under a free arrow in its restriction. -/
theorem IsFreeArrow.exists_edges (h : IsCommutativeModule q s r)
    (hv : v ≫ pullback.snd s NMarked.cut.{u} = fst _ _) {x : (commutativeModuleRestriction s) _⦋0⦌}
    {y : T _⦋0⦌} {e : Edge x (v.app _ (atOrdinal T 0 y))}
    (he : IsFreeArrow (associativeMonoidal q)
      (commutativeModuleRestrictionToMonoidal q s r h.comp_eq) v y e) :
    ∃ (W : M _⦋0⦌) (ε : Edge W ((restrictionFst s).app _ (v.app _ (atOrdinal T 1 y))))
      (π : Edge W ((restrictionFst s).app _ x))
      (α : Edge W ((restrictionFst s).app _ (v.app _ (atOrdinal T 0 y)))),
      s.app _ ε.edge = (NMarked Unit).σ 0 (NMarked.cut.{u}.app _ (NDelta.pt fun _ => ⦋1⦌)) ∧
      IsInvertibleEdge (ε.map r) ∧ IsCoCartesianEdge s π.edge ∧
      s.app _ π.edge = NMarked.cut.{u}.app _ (NDelta.lastVertexEdge 1).edge ∧
      IsCoCartesianEdge s α.edge ∧
      HomotopyCategory.homMk ε.toTruncated ≫
          HomotopyCategory.homMk ((lastValue v y).map (restrictionFst s)).toTruncated =
        HomotopyCategory.homMk π.toTruncated ≫
          HomotopyCategory.homMk (e.map (restrictionFst s)).toTruncated ∧
      HomotopyCategory.homMk ε.toTruncated ≫
          HomotopyCategory.homMk ((firstValue v y).map (restrictionFst s)).toTruncated =
        HomotopyCategory.homMk α.toTruncated := by
  have hL := h.isLeftTensored
  have := hL.isCoCartesianFibration.quasicategory_nDelta
  have := hL.isDeltaMonoidal.isCoCartesianFibration.quasicategory_nDelta
  have hsq := h.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory M := quasicategory_of_innerFibration s
  have hrp : commutativeModuleRestrictionToMonoidal q s r h.comp_eq ≫ associativeMonoidal q =
      pullback.snd s NMarked.cut.{u} := pullback.lift_snd _ _ _
  obtain ⟨W, ε, π, α, hε, hπ, hπb, hα, hl, hf⟩ := he
  rw [hrp] at hπ hπb hα
  let F := toBaseHo (restrictionFst s)
  have hcc : ∀ {a b : (commutativeModuleRestriction s) _⦋0⦌} (f : Edge a b),
      IsCoCartesianEdge (pullback.snd s NMarked.cut.{u}) f.edge →
        IsCoCartesianEdge s (f.map (restrictionFst s)).edge := fun f hf =>
    (Straightening.isCoCartesianEdge_app_iff_of_isPullback h.isCoCartesianFibration
      (IsPullback.of_hasPullback s NMarked.cut.{u}) f.edge).2 hf
  -- the index of `ε` is an invertible endomorphism of `[1]`
  have hε₀ : (pullback.snd s NMarked.cut.{u}).app _ ε.edge =
      (NDelta.{u} 1).σ 0 (NDelta.pt fun _ => ⦋1⦌) := by
    have hi := ((isInvertibleEdge_iff_isIso_class _).1 hε)
    let P := indexFunctor (D := (DeltaN.{u} 1)ᵒᵖ) (pullback.snd s NMarked.cut.{u})
    have hs : nerveEquiv ((pullback.snd s NMarked.cut.{u}).app _ W) = ordinal.{u} 1 :=
      congrArg nerveEquiv (((congrArg _ π.src_eq.symm).trans
        (δ_naturality_apply _ _ _)).trans ((congrArg _ hπb).trans
          (NDelta.lastVertexEdge 1).src_eq))
    have ht : nerveEquiv ((pullback.snd s NMarked.cut.{u}).app _ (v.app _ (atOrdinal T 1 y))) =
        ordinal.{u} 1 :=
      congrArg nerveEquiv (congrArg (fun ψ : NDelta.{u} 1 ⊗ T ⟶ NDelta.{u} 1 =>
        ψ.app _ (atOrdinal T 1 y)) hv)
    let f := arrowBelow (D := (DeltaN.{u} 1)ᵒᵖ) (pullback.snd s NMarked.cut.{u}) ε
    have hf : IsIso f := by
      have : IsIso ((toBaseHo (commutativeModuleRestrictionToMonoidal q s r h.comp_eq)).map
        (HomotopyCategory.homMk ε.toTruncated)) := hi
      have : IsIso (P.map (HomotopyCategory.homMk ε.toTruncated)) := by
        have := Functor.map_isIso (baseFunctor (associativeMonoidal q))
          ((toBaseHo (commutativeModuleRestrictionToMonoidal q s r h.comp_eq)).map
            (HomotopyCategory.homMk ε.toTruncated))
        have e₁ : toBaseHo (commutativeModuleRestrictionToMonoidal q s r h.comp_eq) ⋙
            baseFunctor (associativeMonoidal q) = P :=
          (toBaseHo_comp_baseFunctor _ _).trans (by rw [hrp])
        rw [← e₁]
        exact this
      exact (congrArg (fun g => IsIso g) (indexFunctor_map (D := (DeltaN.{u} 1)ᵒᵖ) _ ε)).mp this
    have key : ∀ {a b : (DeltaN.{u} 1)ᵒᵖ} (g : a ⟶ b), a = ordinal 1 → b = ordinal 1 → IsIso g →
        ComposableArrows.mk₁ g = (nerve (DeltaN.{u} 1)ᵒᵖ).σ 0 (nerveEquiv.symm (ordinal 1)) := by
      rintro _ _ g rfl rfl hg
      rw [ordinal_eq_id g (.inr hg)]
      exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)
    exact ((mk₁_arrowBelow _ ε).symm.trans (key f hs ht hf))
  refine ⟨(restrictionFst s).app _ W, ε.map _, π.map _, α.map _, ?_, ?_, hcc π hπ, ?_, hcc α hα,
    ?_, ?_⟩
  · refine (restriction_condition ε.edge).trans ((congrArg (NMarked.cut.{u}.app _) hε₀).trans ?_)
    exact σ_naturality_apply NMarked.cut.{u} 0 _
  · exact isInvertibleEdge_of_edge_eq (f := (ε.map
      (commutativeModuleRestrictionToMonoidal q s r h.comp_eq)).map (pullback.fst _ _))
      (congrArg (fun k : commutativeModuleRestriction s ⟶ V => k.app _ ε.edge)
        (pullback.lift_fst _ _ _ : commutativeModuleRestrictionToMonoidal q s r h.comp_eq ≫
          pullback.fst _ _ = pullback.fst _ _ ≫ r)) (hε.map _)
  · exact (restriction_condition π.edge).trans (congrArg _ hπb)
  · exact ((F.map_comp _ _).symm.trans (congrArg F.map hl)).trans (F.map_comp _ _)
  · exact (F.map_comp _ _).symm.trans (congrArg F.map hf)

/-- Edges of the module over the cuts give a free arrow in the restriction. -/
theorem isFreeArrow_of_edges (h : IsCommutativeModule q s r) [Quasicategory M]
    (hv : v ≫ pullback.snd s NMarked.cut.{u} = fst _ _) {x : (commutativeModuleRestriction s) _⦋0⦌}
    {y : T _⦋0⦌} {e : Edge x (v.app _ (atOrdinal T 0 y))}
    (hx : (pullback.snd s NMarked.cut.{u}).app _ e.edge =
      (NDelta.{u} 1).σ 0 (NDelta.pt fun _ => ⦋0⦌))
    {W : M _⦋0⦌} (ε : Edge W ((restrictionFst s).app _ (v.app _ (atOrdinal T 1 y))))
    (π : Edge W ((restrictionFst s).app _ x))
    (α : Edge W ((restrictionFst s).app _ (v.app _ (atOrdinal T 0 y))))
    (hεs : s.app _ ε.edge = (NMarked Unit).σ 0 (NMarked.cut.{u}.app _ (NDelta.pt fun _ => ⦋1⦌)))
    (hε : IsInvertibleEdge (ε.map r)) (hπ : IsCoCartesianEdge s π.edge)
    (hπb : s.app _ π.edge = NMarked.cut.{u}.app _ (NDelta.lastVertexEdge 1).edge)
    (hα : IsCoCartesianEdge s α.edge)
    (hl : HomotopyCategory.homMk ε.toTruncated ≫
          HomotopyCategory.homMk ((lastValue v y).map (restrictionFst s)).toTruncated =
        HomotopyCategory.homMk π.toTruncated ≫
          HomotopyCategory.homMk (e.map (restrictionFst s)).toTruncated)
    (hf : HomotopyCategory.homMk ε.toTruncated ≫
          HomotopyCategory.homMk ((firstValue v y).map (restrictionFst s)).toTruncated =
        HomotopyCategory.homMk α.toTruncated) :
    IsFreeArrow (associativeMonoidal q)
      (commutativeModuleRestrictionToMonoidal q s r h.comp_eq) v y e := by
  have hL := h.isLeftTensored
  have := hL.isCoCartesianFibration.quasicategory_nDelta
  have := hL.isDeltaMonoidal.isCoCartesianFibration.quasicategory_nDelta
  have hq := h.isSymmetricMonoidal.isCoCartesianFibration
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : InnerFibration q := hq.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hrp : commutativeModuleRestrictionToMonoidal q s r h.comp_eq ≫ associativeMonoidal q =
      pullback.snd s NMarked.cut.{u} := pullback.lift_snd _ _ _
  let sn := pullback.snd s NMarked.cut.{u}
  let F := toBaseHo (restrictionFst s)
  have hsn : ∀ {n : ℕ} (z : (NDelta.{u} 1 ⊗ T) _⦋n⦌), sn.app _ (v.app _ z) = z.1 := fun z =>
    congrArg (fun ψ : NDelta.{u} 1 ⊗ T ⟶ NDelta.{u} 1 => ψ.app _ z) hv
  -- edges of the restriction from edges of the module
  have mk : ∀ {n : ℕ} (a : M _⦋n⦌) (b : (NDelta.{u} 1) _⦋n⦌),
      s.app _ a = NMarked.cut.{u}.app _ b → ∃ z : (commutativeModuleRestriction s) _⦋n⦌,
        (restrictionFst s).app _ z = a ∧ sn.app _ z = b := fun a b hab =>
    ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm a) (yonedaEquiv.symm b)
      (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hab])),
      by rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply],
      by rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]⟩
  obtain ⟨εz, hεz, hεz'⟩ := mk ε.edge ((NDelta.{u} 1).σ 0 (NDelta.pt fun _ => ⦋1⦌))
    (hεs.trans (σ_naturality_apply NMarked.cut.{u} 0 _).symm)
  obtain ⟨πz, hπz, hπz'⟩ := mk π.edge (NDelta.lastVertexEdge 1).edge hπb
  have hε1 : (commutativeModuleRestriction s).δ 0 εz = v.app _ (atOrdinal T 1 y) :=
    pullback_simplex_ext (by rw [δ_naturality_apply, hεz, ε.tgt_eq])
      (by rw [δ_naturality_apply, hεz', hsn]; exact δ_comp_σ_self_apply (0 : Fin 1) _)
  have hsrc : (commutativeModuleRestriction s).δ 1 πz = (commutativeModuleRestriction s).δ 1 εz :=
    pullback_simplex_ext (by rw [δ_naturality_apply, δ_naturality_apply, hπz, hεz, π.src_eq,
        ε.src_eq])
      (by rw [δ_naturality_apply, δ_naturality_apply, hπz', hεz']
          exact (NDelta.lastVertexEdge 1).src_eq.trans (δ_comp_σ_succ_apply (0 : Fin 1) _).symm)
  have hπ1 : (commutativeModuleRestriction s).δ 0 πz = x :=
    pullback_simplex_ext (by rw [δ_naturality_apply, hπz, π.tgt_eq])
      (by rw [δ_naturality_apply, hπz', ← e.src_eq, δ_naturality_apply sn, hx]
          exact (NDelta.lastVertexEdge 1).tgt_eq.trans (δ_comp_σ_succ_apply (0 : Fin 1) _).symm)
  let ε' := Edge.mk (X := commutativeModuleRestriction s) εz rfl hε1
  let π' := Edge.mk (X := commutativeModuleRestriction s) πz hsrc hπ1
  obtain ⟨α', hα'⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk ε'.toTruncated ≫
    HomotopyCategory.homMk (firstValue v y).toTruncated)
  have hW : (restrictionFst s).app _ ((commutativeModuleRestriction s).δ 1 εz) = W := by
    rw [δ_naturality_apply, hεz, ε.src_eq]
  subst hW
  have hε' : ε'.map (restrictionFst s) = ε := Edge.ext hεz
  have hπ' : π'.map (restrictionFst s) = π := Edge.ext hπz
  refine ⟨_, ε', π', α', ?_, ?_, ?_, ?_, ?_, hα'.symm⟩
  · -- invertible over the monoidal infinity-category
    let eA := ε'.map (commutativeModuleRestrictionToMonoidal q s r h.comp_eq)
    have h₁ : (pullback.fst q (NDelta.cut.{u} 1)).app _ eA.edge = (ε.map r).edge :=
      (congrArg (fun k : commutativeModuleRestriction s ⟶ V => k.app _ εz)
        (pullback.lift_fst _ _ _ : commutativeModuleRestrictionToMonoidal q s r h.comp_eq ≫
          pullback.fst _ _ = pullback.fst _ _ ≫ r)).trans (congrArg (r.app _) hεz)
    have hc : IsCoCartesianEdge (associativeMonoidal q) eA.edge := by
      refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback q (NDelta.cut.{u} 1)) ?_
      rw [h₁]
      exact isCoCartesianEdge_of_isInvertibleEdge hq.1 (ε.map r)
        ⟨(IsInvertibleEdge.nonempty_invStruct hε).some.ofEq rfl⟩
    have := hL.isDeltaMonoidal.isCoCartesianFibration.1
    obtain ⟨I⟩ := hc.invStruct_of_degenerate (s := NDelta.pt fun _ => ⦋1⦌)
      ((congrArg (fun k : commutativeModuleRestriction s ⟶ NDelta.{u} 1 => k.app _ εz) hrp).trans
        hεz')
    exact isInvertibleEdge_of_edge_eq (f := Edge.mk' eA.edge) rfl
      ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  · rw [hrp]
    exact IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) (hπz.symm ▸ hπ)
  · rw [hrp]
    exact hπz'
  · rw [hrp]
    refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
    refine IsCoCartesianEdge.of_homMk_eq (e := α) (e' := α'.map (restrictionFst s))
      h.isCoCartesianFibration.1 ?_ hα
    rw [← hf, ← hε']
    exact (F.map_comp _ _).symm.trans (congrArg F.map hα'.symm)
  · obtain ⟨c₁, hc₁⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk ε'.toTruncated ≫
      HomotopyCategory.homMk (lastValue v y).toTruncated)
    obtain ⟨c₂, hc₂⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk π'.toTruncated ≫
      HomotopyCategory.homMk e.toTruncated)
    rw [← hc₁, ← hc₂]
    refine @homMk_eq_of_map_fst_eq (DeltaN.{u} 1)ᵒᵖ (MarkedFin.{u} Unit) _ _ M s MarkedFin.cut _
      (hL.isCoCartesianFibration.quasicategory_nDelta) _ _ c₁ c₂ ?_ ?_
    · -- over `N(Δᵒᵖ)` both composites are the last vertex
      let G := toBaseHo sn
      have : Quasicategory (NDelta.{u} 1) :=
        inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
      have hG : G.map (HomotopyCategory.homMk c₁.toTruncated) =
          G.map (HomotopyCategory.homMk c₂.toTruncated) := by
        rw [hc₁, hc₂, G.map_comp, G.map_comp]
        exact homMk_comp_eq_of_edge_eq (a₁ := ε'.map sn) (b₁ := (lastValue v y).map sn)
          (c₁ := π'.map sn) (d₁ := e.map sn)
          (a := Edge.id _) (b := NDelta.lastVertexEdge 1) (c := NDelta.lastVertexEdge 1)
          (d := Edge.id _)
          (((congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans (Category.id_comp _)).trans
            ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).symm)
          (hεz'.trans (Edge.id_edge _).symm) (hsn _) hπz' (hx.trans (Edge.id_edge _).symm)
      have key : ∀ {a b : (NDelta.{u} 1) _⦋0⦌} (f g : Edge a b),
          HomotopyCategory.homMk f.toTruncated = HomotopyCategory.homMk g.toTruncated →
            f.edge = g.edge := fun f g hfg =>
        (mk₁_arrowBelow (D := (DeltaN.{u} 1)ᵒᵖ) (𝟙 (NDelta.{u} 1)) f).symm.trans
          ((congrArg ComposableArrows.mk₁
            ((indexFunctor_map (D := (DeltaN.{u} 1)ᵒᵖ) (𝟙 (NDelta.{u} 1)) f).symm.trans
              ((congrArg (indexFunctor (D := (DeltaN.{u} 1)ᵒᵖ) (𝟙 (NDelta.{u} 1))).map hfg).trans
                (indexFunctor_map (D := (DeltaN.{u} 1)ᵒᵖ) (𝟙 (NDelta.{u} 1)) g)))).trans
            (mk₁_arrowBelow (D := (DeltaN.{u} 1)ᵒᵖ) (𝟙 (NDelta.{u} 1)) g))
      exact key (c₁.map sn) (c₂.map sn) hG
    · refine (congrArg F.map (hc₁.trans rfl)).trans ?_
      rw [F.map_comp]
      exact ((congrArg₂ (· ≫ ·) (congrArg (fun t => HomotopyCategory.homMk t.toTruncated) hε')
        rfl).trans hl).trans ((congrArg₂ (· ≫ ·) (congrArg (fun t => HomotopyCategory.homMk
          t.toTruncated) hπ'.symm) rfl).trans ((F.map_comp _ _).symm.trans
            (congrArg F.map hc₂.symm)))

end InfinityCat
