import Canon.Lemmas.InfinityCat.ColimitSkeleta.Cocomplete
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Finite

/-!
# Preservation of colimits from coproducts and pushouts

A map between quasicategories that preserves the colimits of small discrete diagrams and pushouts,
these existing in the source, preserves all small colimits (Lurie, *Higher topos theory*,
Proposition 4.4.2.7): the constructions that build the colimit of a diagram from its skeleta are
natural in maps of quasicategories.

## Main results

* `InfinityCat.preservesColimitsOfShape_of_small`: the theorem.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open altSlice

variable {C D : SSet.{u}}

/-- A diagram has a colimit that a map preserves. -/
def HasPreservedColimit (F : C ⟶ D) {K : SSet.{u}} (p : K ⟶ C) : Prop :=
  ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c ∧
    IsStronglyInitial ((postcomp F (rfl : p ≫ F = _)).app _ c)

/-- Restriction along a map of diagrams is a trivial fibration if plain restriction is one. -/
theorem altSlice.trivialFibrations_restrictTo {K L : SSet.{u}} {i : L ⟶ K} {p : K ⟶ C}
    {p' : L ⟶ C} (h : i ≫ p = p') (hT : trivialFibrations (restrict i p)) :
    trivialFibrations (restrictTo i h) := by
  subst h
  simpa [restrictTo] using hT

variable [Quasicategory C] [Quasicategory D] {F : C ⟶ D}

omit [Quasicategory C] in
/-- Preserved colimits move along restrictions that are trivial fibrations. -/
theorem HasPreservedColimit.of_restrictTo {K L : SSet.{u}} {i : L ⟶ K} {p : K ⟶ C}
    (hC : trivialFibrations (restrictTo i (rfl : i ≫ p = _)))
    (hD : trivialFibrations (restrictTo i (rfl : i ≫ p ≫ F = _)))
    (h : HasPreservedColimit F (i ≫ p)) : HasPreservedColimit F p := by
  obtain ⟨c₀, h₀, h₀'⟩ := h
  obtain ⟨c, hc⟩ := (exists_isStronglyInitial_iff_of_trivialFibration hC).2 ⟨c₀, h₀⟩
  refine ⟨c, hc, (isStronglyInitial_app_iff_of_trivialFibration hD _).1 ?_⟩
  have hq : (i ≫ p) ≫ F = i ≫ p ≫ F := Category.assoc _ _ _
  have e := congrArg (fun φ => φ.app (op ⦋0⦌) c) (restrictTo_postcomp F i rfl rfl hq)
  simp only [NatTrans.comp_app_apply] at e
  rw [← e]
  have := altSlice.quasicategory (i ≫ p ≫ F)
  exact h₀.app_of_app ((isStronglyInitial_postcomp_congr hq c₀).1 h₀')
    ((isStronglyInitial_app_iff_of_trivialFibration hC c).2 hc)

namespace SmallColimit

/-- A family of simplices has a preserved colimit when the family of last vertices does. -/
theorem hasPreservedColimit_sigma_stdSimplex {J : Type u}
    (hJ : ∀ p : (∐ fun _ : J => (Δ[0] : SSet.{u})) ⟶ C, HasPreservedColimit F p)
    (d : ℕ) (p : (∐ fun _ : J => (Δ[d] : SSet.{u})) ⟶ C) : HasPreservedColimit F p := by
  let pt : Δ[d] ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[d] :=
    CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  have : IsIso pt := ⟨snd _ _, lift_snd _ _,
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [pt])⟩
  let e : (∐ fun _ : J => (Δ[d] : SSet.{u})) ≅ (∐ fun _ : J => (Δ[0] : SSet.{u})) ⊗ Δ[d] :=
    Sigma.mapIso (fun _ : J => asIso pt) ≪≫
      (PreservesCoproduct.iso (tensorRight (Δ[d] : SSet.{u})) fun _ : J => (Δ[0] : SSet.{u})).symm
  let lv : (∐ fun _ : J => (Δ[0] : SSet.{u})) ⟶ (∐ fun _ : J => (Δ[0] : SSet.{u})) ⊗ Δ[d] :=
    CartesianMonoidalCategory.lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm (Fin.last d)))
  have key : ∀ {E : SSet.{u}} [Quasicategory E] (q : (∐ fun _ : J => (Δ[d] : SSet.{u})) ⟶ E),
      trivialFibrations (restrictTo (lv ≫ e.inv) (rfl : (lv ≫ e.inv) ≫ q = _)) := by
    intro E _ q
    have h := restrictTo_comp e.inv lv (rfl : e.inv ≫ q = _)
      ((Category.assoc _ _ _).symm : lv ≫ e.inv ≫ q = (lv ≫ e.inv) ≫ q)
    rw [← h]
    have := isIso_restrictTo (p := q) e.inv (rfl : e.inv ≫ q = _)
    exact MorphismProperty.comp_mem (W := (MorphismProperty.monomorphisms SSet.{u}).rlp) _ _
      (fun _ _ _ _ => inferInstance)
      (altSlice.trivialFibrations_restrictTo _ (trivialFibrations_restrict_lastVertices _ d _))
  exact .of_restrictTo (key p) (key (p ≫ F)) (hJ _)

/-- Diagrams of bounded dimension have preserved colimits. -/
theorem hasPreservedColimit_of_hasDimensionLT
    (hcoprod : ∀ (J : Type u) [Small.{w} J] (p : (∐ fun _ : J => (Δ[0] : SSet.{u})) ⟶ C),
      HasPreservedColimit F p)
    (hC : HasColimitsOfShape (pushout intervalZero.{u} intervalZero.{u}) C)
    (hF : PreservesColimitsOfShape (pushout intervalZero.{u} intervalZero.{u}) F)
    (n : ℕ) : ∀ (K : SSet.{u}) [∀ m, Small.{w} (K.obj m)] [K.HasDimensionLT n] (p : K ⟶ C),
      HasPreservedColimit F p := by
  induction n with
  | zero =>
    intro K _ _ p
    have : IsEmpty (K _⦋0⦌) :=
      ⟨fun x => (Nat.not_lt_zero _) (K.dim_lt_of_nonDegenerate ⟨x, by simp⟩ 0)⟩
    have hK : ∀ m, IsEmpty (K.obj m) := fun m =>
      ⟨fun x => isEmptyElim (K.map (SimplexCategory.const ⦋0⦌ m.unop 0).op x)⟩
    let e : (∐ fun _ : PEmpty.{u + 1} => (Δ[0] : SSet.{u})) ⟶ K := Sigma.desc fun j => j.elim
    have : IsIso e := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro m
      rw [isIso_iff_bijective]
      exact ⟨fun a => (hK m).elim (e.app m a), fun y => (hK m).elim y⟩
    have := isIso_restrictTo (p := p) e (rfl : e ≫ p = _)
    have := isIso_restrictTo (p := p ≫ F) e (rfl : e ≫ p ≫ F = _)
    exact .of_restrictTo (i := e) (fun _ _ _ _ => inferInstance) (fun _ _ _ _ => inferInstance)
      (hcoprod _ _)
  | succ n ih =>
    intro K _ _ p
    let i : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ K := Subcomplex.ι _
    let sk : ℕ →o K.Subcomplex := skeletonOfMono i
    have htop : sk (n + 1) = ⊤ :=
      (Subcomplex.eq_top_iff_of_hasDimensionLT _ (n + 1)).2 fun m hm x _ =>
        (congrArg (x ∈ ·) (skeletonOfMono_obj_eq_top i hm)).mpr trivial
    have := hasDimensionLT_skeletonOfMono_bot K n
    let J := relativeCellComplexOfMono.Cell i n
    have : Small.{w} J := small_of_injective (f := fun c : J => c.simplex)
      fun c c' h => relativeCellComplexOfMono.Cell.ext h
    have : ∀ m, Small.{w} ((relativeCellComplexOfMono.sigmaBoundary i n).obj m) := small_sigma _
    have : (relativeCellComplexOfMono.sigmaBoundary i n).HasDimensionLT n :=
      hasDimensionLT_of_isColimit (coproductIsCoproduct _) fun _ => by dsimp; infer_instance
    let top := (sk (n + 1)).ι
    have : IsIso top := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro m
      rw [isIso_iff_bijective]
      refine ⟨Subtype.val_injective, fun x => ⟨⟨x, ?_⟩, rfl⟩⟩
      rw [htop]
      trivial
    have := isIso_restrictTo (p := p) top (rfl : top ≫ p = _)
    have := isIso_restrictTo (p := p ≫ F) top (rfl : top ≫ p ≫ F = _)
    refine .of_restrictTo (i := top) (fun _ _ _ _ => inferInstance) (fun _ _ _ _ => inferInstance) ?_
    have sq := relativeCellComplexOfMono.isPushout i n
    have : Mono (relativeCellComplexOfMono.l i n) :=
      MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms SSet.{u})
        (relativeCellComplexOfMono.isPullback i n) (.infer_property _)
    exact FiniteColimit.exists_of_isPushout hC hF sq (ih _) (ih _)
      (hasPreservedColimit_sigma_stdSimplex (hcoprod J) n) _

/-- The union of an increasing sequence of shapes has a preserved colimit if each of them does and
small graphs do. -/
theorem hasPreservedColimit_of_sequence
    (hgraph : ∀ (P : SSet.{u}) [∀ m, Small.{w} (P.obj m)] [P.HasDimensionLT 2] (p : P ⟶ C),
      HasPreservedColimit F p)
    {G : ℕ ⥤ SSet.{u}} {c : Cocone G} (hc : IsColimit c) (q : c.pt ⟶ C)
    (hmono : ∀ n : ℕ, Mono (G.map (homOfLE n.le_succ)))
    (hG : ∀ n, HasPreservedColimit F (c.ι.app n ≫ q)) : HasPreservedColimit F q := by
  choose cv hcv hcv' using hG
  let φ : ∀ n, chain.stage c q n ⟶ chain.stage c (q ≫ F) n := fun n =>
    postcomp F (Category.assoc (c.ι.app n) q F)
  have hφr : ∀ n, chain.back c q n ≫ φ n = φ (n + 1) ≫ chain.back c (q ≫ F) n := fun n =>
    restrictTo_postcomp F _ _ _ _
  have hφπ : ∀ n, φ n ≫ forget _ = forget _ ≫ F := fun n => postcomp_forget F _
  have hφv : ∀ n, IsStronglyInitial ((φ n).app _ (cv n)) := fun n =>
    (isStronglyInitial_postcomp_congr (Category.assoc _ _ _) _).1 (hcv' n)
  have : ∀ n, Quasicategory (chain.stage c q n) := fun n => altSlice.quasicategory _
  have : ∀ n, Quasicategory (chain.stage c (q ≫ F) n) := fun n => altSlice.quasicategory _
  choose e he₀ he₁ using fun n =>
    exists_edge_of_isStronglyInitial (hcv n) (const (cv (n + 1)) ≫ chain.back c q n)
  let cv' : ∀ n, (chain.stage c (q ≫ F) n) _⦋0⦌ := fun n => (φ n).app _ (cv n)
  have hconst : ∀ n, (const (cv n) : Δ[0] ⟶ _) ≫ φ n = const (cv' n) := fun n => const_comp _ _
  have he₀' : ∀ n, intervalZero ≫ e n ≫ φ n = const (cv' n) := fun n => by
    rw [reassoc_of% (he₀ n), hconst]
  have he₁' : ∀ n, intervalOne ≫ e n ≫ φ n =
      const (cv' (n + 1)) ≫ chain.back c (q ≫ F) n := fun n => by
    rw [reassoc_of% (he₁ n), hφr, ← Category.assoc, hconst]
  obtain ⟨U, π, hU, glue, ext⟩ := exists_chainLimit (chain.legStart he₀ he₁) (chain.legEnd he₁)
  obtain ⟨U', π', hU', glue', ext'⟩ :=
    exists_chainLimit (chain.legStart he₀' he₁') (chain.legEnd he₁')
  obtain ⟨ρ, hι, hιc, glueP, extP⟩ := exists_spine _ _ (chain.intervalOne_forget he₁)
    (chain.intervalZero_forget he₀)
  obtain ⟨ρ', hι', hιc', glueP', extP'⟩ := exists_spine _ _ (chain.intervalOne_forget he₁')
    (chain.intervalZero_forget he₀')
  have hρ : ρ ≫ F = ρ' := spine_hom_ext fun n => by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (fun φ => φ ≫ F) (hι n)).trans
      (Eq.trans ?_ (hι' n).symm))
    exact (Category.assoc _ _ _).trans ((congrArg (e n ≫ ·) (hφπ n).symm).trans
      (Category.assoc _ _ _).symm)
  let ξ : ∀ n, chain.leg he₁ n ⟶ chain.leg he₁' n := fun n =>
    pullback.map _ _ _ _ (postcomp (φ (n + 1)) (hconst (n + 1)))
      (postcomp (φ n) (rfl : e n ≫ φ n = _))
      (postcomp (φ n) (show ((const (cv (n + 1)) : Δ[0] ⟶ _) ≫ chain.back c q n) ≫ φ n =
        const (cv' (n + 1)) ≫ chain.back c (q ≫ F) n by
          rw [Category.assoc, hφr, ← Category.assoc, hconst]))
      (postcomp_comm (hφr n) _ _ _ _) (restrictTo_postcomp (φ n) intervalOne (he₁ n) rfl _)
  have hξt : ∀ n, ξ n ≫ chain.legEnd he₁' n =
      chain.legEnd he₁ n ≫ postcomp (φ (n + 1)) (hconst (n + 1)) := fun n => by
    simp only [ξ, chain.legEnd, pullback.lift_fst]
  have hξs : ∀ n, ξ n ≫ chain.legStart he₀' he₁' n =
      chain.legStart he₀ he₁ n ≫ postcomp (φ n) (hconst n) := fun n => by
    simp only [ξ, chain.legStart, pullback.lift_snd_assoc, Category.assoc]
    rw [restrictTo_postcomp (φ n) intervalZero (he₀ n) (rfl : e n ≫ φ n = _) (hconst n)]
  obtain ⟨Ξ, hΞ⟩ := glue' (fun n => π n ≫ ξ n) fun n => by
    simp only [Category.assoc]
    rw [hξs, hξt, ← Category.assoc, hU, Category.assoc]
  obtain ⟨Φ, hΦ, hΦe⟩ := chain.exists_trivialFibration_union he₀ he₁ hc hmono hcv hU glue ext
  obtain ⟨Φ', hΦ', hΦe'⟩ :=
    chain.exists_trivialFibration_union he₀' he₁' hc hmono hφv hU' glue' ext'
  obtain ⟨Ψ, hΨ, hΨe⟩ :=
    chain.exists_trivialFibration_spine he₀ he₁ hmono hU glue ext hι hιc glueP extP
  obtain ⟨Ψ', hΨ', hΨe'⟩ :=
    chain.exists_trivialFibration_spine he₀' he₁' hmono hU' glue' ext' hι' hιc' glueP' extP'
  have hΦΞ : Ξ ≫ Φ' = Φ ≫ postcomp F (rfl : q ≫ F = _) := by
    refine chain.ext_succ hc _ _ fun n => ?_
    refine (Category.assoc _ _ _).trans ((congrArg (Ξ ≫ ·) (hΦe' n)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (fun φ => φ ≫ _) (hΞ n)).trans ?_)))
    refine Eq.trans ?_ ((congrArg (fun ψ => ψ ≫ φ (n + 1)) (hΦe n)).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (Φ ≫ ·) (restrictTo_postcomp F (c.ι.app (n + 1))
        rfl rfl (Category.assoc _ _ _))).trans (Category.assoc _ _ _).symm)))
    refine (Category.assoc _ _ _).trans ((congrArg (π n ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (fun φ => φ ≫ _) (hξt n)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (chain.legEnd he₁ n ≫ ·)
      (postcomp_forget (φ (n + 1)) (hconst (n + 1)))).trans (Category.assoc _ _ _).symm)
  have hΨΞ : Ξ ≫ Ψ' = Ψ ≫ postcomp F hρ := by
    refine extP' _ _ fun n => ?_
    have hq : (e n ≫ forget _) ≫ F = (e n ≫ φ n) ≫ forget _ := by
      simp only [Category.assoc, hφπ]
    refine (Category.assoc _ _ _).trans ((congrArg (Ξ ≫ ·) (hΨe' n)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (fun φ => φ ≫ _) (hΞ n)).trans ?_)))
    refine Eq.trans ?_ ((congrArg (fun ψ => ψ ≫ postcomp F hq) (hΨe n)).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (Ψ ≫ ·) (restrictTo_postcomp F (spineIncl n)
        (hι n) hρ hq)).trans (Category.assoc _ _ _).symm)))
    refine (Category.assoc _ _ _).trans ((congrArg (π n ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
    simp only [ξ, chain.legEdge, pullback.lift_snd_assoc, Category.assoc]
    rw [postcomp_comm (hφπ n) (rfl : e n ≫ φ n = _) rfl (rfl : e n ≫ forget _ = _) hq]
  obtain ⟨x, hx, hx'⟩ := hgraph spine ρ
  obtain ⟨u, hu⟩ := (exists_isStronglyInitial_iff_of_trivialFibration hΨ).2 ⟨x, hx⟩
  refine ⟨_, (isStronglyInitial_app_iff_of_trivialFibration hΦ u).2 hu, ?_⟩
  have hu' : IsStronglyInitial (Ξ.app _ u) := by
    refine (isStronglyInitial_app_iff_of_trivialFibration hΨ' _).1 ?_
    rw [← NatTrans.comp_app_apply, hΨΞ, NatTrans.comp_app_apply]
    have := altSlice.quasicategory ρ'
    exact hx.app_of_app ((isStronglyInitial_postcomp_congr hρ x).1 hx')
      ((isStronglyInitial_app_iff_of_trivialFibration hΨ u).2 hu)
  rw [← NatTrans.comp_app_apply, ← hΦΞ, NatTrans.comp_app_apply]
  exact (isStronglyInitial_app_iff_of_trivialFibration hΦ' _).2 hu'

end SmallColimit

open SmallColimit in
/-- **Preservation of colimits from coproducts and pushouts.**  A map that preserves the colimits
of small discrete diagrams and pushouts, these existing in the source, preserves colimits of all
small shapes. -/
theorem preservesColimitsOfShape_of_small
    (hcoprod : ∀ (J : Type u) [Small.{w} J] (p : (∐ fun _ : J => (Δ[0] : SSet.{u})) ⟶ C),
      HasPreservedColimit F p)
    (hpush : ∀ σ : pushout intervalZero.{u} intervalZero.{u} ⟶ C, HasPreservedColimit F σ)
    (K : SSet.{u}) (hK : ∀ n, Small.{w} (K.obj n)) : PreservesColimitsOfShape K F := by
  have hC : HasColimitsOfShape (pushout intervalZero.{u} intervalZero.{u}) C :=
    hasColimitsOfShape_iff_altSlice.2 fun σ => (hpush σ).imp fun _ => And.left
  have hF : PreservesColimitsOfShape (pushout intervalZero.{u} intervalZero.{u}) F :=
    (preservesColimitsOfShape_iff_postcomp F).2 fun σ c hc => by
      obtain ⟨c₀, h₀, h₀'⟩ := hpush σ
      have := altSlice.quasicategory (σ ≫ F)
      exact h₀.app_of_app h₀' hc
  refine (preservesColimitsOfShape_iff_postcomp F).2 fun p c hc => ?_
  let X := relativeCellComplex K
  obtain ⟨c₀, h₀, h₀'⟩ := hasPreservedColimit_of_sequence
    (fun P _ _ => hasPreservedColimit_of_hasDimensionLT hcoprod hC hF 2 P)
    (c := ⟨K, X.incl⟩) X.isColimit p
    (fun n => inferInstanceAs (Mono (Subcomplex.homOfLE
      ((skeletonOfMono (Subcomplex.ι (⊥ : K.Subcomplex))).monotone n.le_succ))))
    fun n =>
      have := hasDimensionLT_skeletonOfMono_bot K n
      hasPreservedColimit_of_hasDimensionLT hcoprod hC hF n
        (skeletonOfMono (Subcomplex.ι (⊥ : K.Subcomplex)) n : SSet.{u}) _
  have := altSlice.quasicategory (p ≫ F)
  exact h₀.app_of_app h₀' hc

end InfinityCat
