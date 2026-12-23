import Canon.DerivedGeometry.ClassicalPoints
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.TorsorEquivalence
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.Admissible
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ProductPoints
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.LeftClasses.Cells
import Canon.Lemmas.InfinityCat.LeftFibrationWeakPushout
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.SpacesHomotopyProduct
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ChartEquivalence

/-!
# The relation of a chart of classical points

Let the points of a prestack in groupoids map fully faithfully, on homotopy categories, to a
prestack over animated algebras, and let `a` be one of them with a universal pair of maps
`u₀, u₁ : a ⟶ c`.  If the relation of the chart of `a` is affine with a discrete algebra, then the
pair is its initial point.  So a map of derived stacks is an equivalence when it is fully faithful
on such points, both relations are affine and both charts are reached étale locally.

## Main results

* `LanglandsSpectral.isStronglyInitial_relationPoint`: the initial point.
* `LanglandsSpectral.isEquivalenceOver_of_chartPoints`: the criterion.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {P : ClassicalPrestack k}
  {S : Over (animatedAlgebras k : SSet.{u + 1})}

/-- The image of a point of a prestack in groupoids. -/
abbrev imagePoint (η : P.animatedPoints ⟶ S) (a : P.obj) : S.left _⦋0⦌ :=
  η.left.app (op ⦋0⦌) (nerveEquiv.symm a)

/-- The image of a map of points of a prestack in groupoids. -/
abbrev imageEdge (η : P.animatedPoints ⟶ S) {a b : P.obj} (m : a ⟶ b) :
    SSet.Edge (imagePoint η a) (imagePoint η b) :=
  (nerve.edgeMk m).map η.left

/-- The image of a point lies over its algebra. -/
theorem hom_app_imagePoint (η : P.animatedPoints ⟶ S) (a : P.obj) :
    S.hom.app _ (imagePoint η a) = discreteVertex (P.p.obj a) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) (nerveEquiv.symm a)).trans
    (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
      (show P.pointsProjection.app (op ⦋0⦌) (nerveEquiv.symm a) = nerveEquiv.symm (P.p.obj a) from
        ComposableArrows.ext₀ rfl))

/-- The image of a map lies over its map of algebras. -/
theorem hom_app_imageEdge (η : P.animatedPoints ⟶ S) {a b : P.obj} (m : a ⟶ b) :
    S.hom.app _ (imageEdge η m).edge = (discreteEdge (P.p.map m)).edge :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋1⦌)) (nerve.edgeMk m).edge).trans
    (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
      (show P.pointsProjection.app (op ⦋1⦌) (nerve.edgeMk m).edge = (nerve.edgeMk (P.p.map m)).edge
        from ComposableArrows.ext₁ rfl rfl (by simp; rfl)))

variable [Quasicategory S.left] (η : P.animatedPoints ⟶ S)

/-- Images of maps compose. -/
theorem homotopyHom_imageEdge_comp {a b c : P.obj} (m : a ⟶ b) (n : b ⟶ c) :
    homotopyHom (imageEdge η (m ≫ n)) =
      homotopyHom (imageEdge η m) ≫ homotopyHom (imageEdge η n) :=
  ((TwoCells.nonempty_compStruct_iff _ _ _).1
    ⟨((nerve.nonempty_compStruct_iff m n (m ≫ n)).2 rfl).some.map η.left⟩).symm

omit [Quasicategory S.left] in
/-- The image of an identity is one. -/
theorem homotopyHom_imageEdge_id (a : P.obj) : homotopyHom (imageEdge η (𝟙 a)) = 𝟙 _ := by
  refine (congrArg homotopyHom (SSet.Edge.ext ?_ : imageEdge η (𝟙 a) = SSet.Edge.id _)).trans
    (SSet.Truncated.HomotopyCategory.homMk_id _)
  refine (congrArg (fun t : SSet.Edge _ _ => η.left.app _ t.edge) (nerve.edgeMk_id a)).trans ?_
  exact σ_naturality_apply η.left 0 _

/-- **The pair of a universal pair is the initial point of the relation.** -/
theorem isStronglyInitial_relationPoint (hS : leftFibrations S.hom) {a c : P.obj} (u₀ u₁ : a ⟶ c)
    (hu : ∀ (b : P.obj) (φ₀ φ₁ : a ⟶ b), ∃! m : c ⟶ b, u₀ ≫ m = φ₀ ∧ u₁ ≫ m = φ₁)
    (hfull : ∀ (b b' : P.obj) (e : SSet.Edge (imagePoint η b) (imagePoint η b')),
      ∃ m : b ⟶ b', homotopyHom (imageEdge η m) = homotopyHom e)
    (hfaith : ∀ (b b' : P.obj) (m m' : b ⟶ b'),
      homotopyHom (imageEdge η m) = homotopyHom (imageEdge η m') → m = m')
    (q : DiscretePoint (pullback.fst
        (altSlice.forget (SSet.const (imagePoint η a) : Δ[0] ⟶ S.left))
        (altSlice.forget (SSet.const (imagePoint η a) : Δ[0] ⟶ S.left)) ≫
      altSlice.forget _ ≫ S.hom)) (hq : IsStronglyInitial q.pt)
    (z : (pullback (altSlice.forget (SSet.const (imagePoint η a) : Δ[0] ⟶ S.left))
      (altSlice.forget (SSet.const (imagePoint η a) : Δ[0] ⟶ S.left)) : SSet.{u + 1}) _⦋0⦌)
    (l₀ : SSet.Edge (identityPoint (imagePoint η a))
      ((pullback.fst (altSlice.forget (SSet.const (imagePoint η a) : Δ[0] ⟶ S.left))
        (altSlice.forget (SSet.const (imagePoint η a) : Δ[0] ⟶ S.left))).app _ z))
    (l₁ : SSet.Edge (identityPoint (imagePoint η a))
      ((pullback.snd (altSlice.forget (SSet.const (imagePoint η a) : Δ[0] ⟶ S.left))
        (altSlice.forget (SSet.const (imagePoint η a) : Δ[0] ⟶ S.left))).app _ z))
    (h₀ : (altSlice.forget _).app _ l₀.edge = (imageEdge η u₀).edge)
    (h₁ : (altSlice.forget _).app _ l₁.edge = (imageEdge η u₁).edge) :
    IsStronglyInitial z := by
  have := animatedAlgebras.quasicategory k
  let x := imagePoint η a
  let σ := altSlice.forget (SSet.const x : Δ[0] ⟶ S.left)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have hσS : leftFibrations (σ ≫ S.hom) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hσ hS
  have hpr : leftFibrations (pullback.fst σ σ ≫ σ) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) σ σ hσ) hσ
  have : Quasicategory (altSlice (SSet.const x : Δ[0] ⟶ S.left)) :=
    quasicategory_of_leftFibrations hσ
  have : Quasicategory (pullback σ σ : SSet.{u + 1}) := quasicategory_of_leftFibrations hpr
  have hs : IsStronglyInitial (identityPoint x) := HomInitial.isStronglyInitial_identity x
  have hsx : σ.app _ (identityPoint x) = x := SSet.yonedaEquiv_const x
  -- the two arrows of the initial point and of the pair, at their common end
  let w := σ.app _ ((pullback.fst σ σ).app _ q.pt)
  have hw : σ.app _ ((pullback.snd σ σ).app _ q.pt) = w :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := σ) (g := σ)) (op ⦋0⦌)) q.pt).symm
  obtain ⟨a₀⟩ := hs.nonempty_edge ((pullback.fst σ σ).app _ q.pt)
  obtain ⟨a₁⟩ := hs.nonempty_edge ((pullback.snd σ σ).app _ q.pt)
  let e₀ : SSet.Edge x w := (a₀.map σ).ofEq hsx rfl
  let e₁ : SSet.Edge x w := (a₁.map σ).ofEq hsx hw
  have hzc : σ.app _ ((pullback.fst σ σ).app _ z) = imagePoint η c := by
    rw [← l₀.tgt_eq]
    refine (δ_naturality_apply σ _ _).trans ((congrArg (S.left.δ 0) h₀).trans ?_)
    exact (imageEdge η u₀).tgt_eq
  have hzc' : σ.app _ ((pullback.snd σ σ).app _ z) = imagePoint η c := by
    rw [← l₁.tgt_eq]
    refine (δ_naturality_apply σ _ _).trans ((congrArg (S.left.δ 0) h₁).trans ?_)
    exact (imageEdge η u₁).tgt_eq
  -- a point of the prestack over the algebra of the initial point
  let X : DiscretePoint S.hom := ⟨x, P.p.obj a, hom_app_imagePoint η a⟩
  let Wd : DiscretePoint S.hom := ⟨w, q.R, q.over⟩
  obtain ⟨b, n, hn⟩ := P.exists_lift a (DiscretePoint.hom (x := X) (y := Wd) e₀)
  let B : DiscretePoint S.hom := ⟨imagePoint η b, P.p.obj b, hom_app_imagePoint η b⟩
  have hb : P.p.obj b = q.R := IsHomLift.codomain_eq P.p (DiscretePoint.hom (x := X) (y := Wd) e₀) n
  have hfac : DiscretePoint.hom (x := X) (y := B) (imageEdge η n) ≫ eqToHom hb =
      DiscretePoint.hom (x := X) (y := Wd) e₀ := by
    rw [DiscretePoint.hom_eq_of_edge (x := X) (y := B) (φ := P.p.map n) (hom_app_imageEdge η n),
      IsHomLift.fac P.p (DiscretePoint.hom (x := X) (y := Wd) e₀) n]
    exact (Category.id_comp _).symm.trans (by simp)
  obtain ⟨d, hd, ⟨td⟩⟩ := DiscretePoint.exists_factor (x := X) (y := B) (z := Wd) hS
    (imageEdge η n) e₀ hfac
  have : IsIso (DiscretePoint.hom (x := B) (y := Wd) d) := by
    rw [DiscretePoint.hom_eq_of_edge (x := B) (y := Wd) hd]
    infer_instance
  have hdi : IsIso (homotopyHom d) :=
    (isInvertibleEdge_iff_isIso_class d).1 (DiscretePoint.isInvertibleEdge (x := B) (y := Wd) hS d)
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq (homotopyHom e₁ ≫ inv (homotopyHom d))
  obtain ⟨m, hm⟩ := hfull a b f
  obtain ⟨μ, ⟨hμ₀, hμ₁⟩, -⟩ := hu b n m
  obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq (homotopyHom (imageEdge η μ) ≫ homotopyHom d)
  replace hε : homotopyHom ε = homotopyHom (imageEdge η μ) ≫ homotopyHom d := hε
  have t₀ : homotopyHom (imageEdge η u₀) ≫ homotopyHom ε = homotopyHom e₀ := by
    rw [hε, ← Category.assoc, ← homotopyHom_imageEdge_comp, hμ₀]
    exact (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨td⟩
  have t₁ : homotopyHom (imageEdge η u₁) ≫ homotopyHom ε = homotopyHom e₁ := by
    rw [hε, ← Category.assoc, ← homotopyHom_imageEdge_comp, hμ₁, hm,
      show homotopyHom f = _ from hf, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  obtain ⟨T₀⟩ := (TwoCells.nonempty_compStruct_iff (imageEdge η u₀) ε e₀).2 t₀
  obtain ⟨T₁⟩ := (TwoCells.nonempty_compStruct_iff (imageEdge η u₁) ε e₁).2 t₁
  -- the edge from the pair to the initial point
  obtain ⟨b₀, hb₀⟩ := hσ.exists_edge_over_compStruct l₀ a₀
    (g := (imageEdge η u₀).ofEq hsx.symm hzc.symm) (π := ε.ofEq hzc.symm rfl)
    (h := e₀.ofEq hsx.symm rfl)
    (SSet.Edge.CompStruct.mk T₀.simplex T₀.d₂ T₀.d₀ T₀.d₁) h₀ rfl
  obtain ⟨b₁, hb₁⟩ := hσ.exists_edge_over_compStruct l₁ a₁
    (g := (imageEdge η u₁).ofEq hsx.symm hzc'.symm) (π := ε.ofEq hzc'.symm hw.symm)
    (h := e₁.ofEq hsx.symm hw.symm)
    (SSet.Edge.CompStruct.mk T₁.simplex T₁.d₂ T₁.d₀ T₁.d₁) h₁ rfl
  obtain ⟨θ⟩ := SSet.exists_pullback_edge b₀ b₁ (hb₀.trans hb₁.symm)
  obtain ⟨ω⟩ := hq.nonempty_edge z
  -- its two composites with the edge back are invertible
  obtain ⟨ρ, ⟨tρ⟩⟩ := InfinityCat.exists_compStruct θ ω
  let π := pullback.fst σ σ ≫ σ
  let ρ' : SSet.Edge (imagePoint η c) (imagePoint η c) := (ρ.map π).ofEq hzc hzc
  obtain ⟨ν, hν⟩ := hfull c c ρ'
  have hcomp : ∀ {y : (altSlice (SSet.const x : Δ[0] ⟶ S.left)) _⦋0⦌}
      (l : SSet.Edge (identityPoint x) y) (r : SSet.Edge y y) (hy : σ.app _ y = imagePoint η c)
      {v : a ⟶ c}, σ.app _ l.edge = (imageEdge η v).edge →
      homotopyHom ((r.map σ).ofEq hy hy) = homotopyHom (imageEdge η ν) → v ≫ ν = v := by
    intro y l r hy v hl hr
    obtain ⟨t⟩ := hs.nonempty_compStruct l r l
    refine hfaith _ _ _ _ ?_
    rw [homotopyHom_imageEdge_comp, ← hr]
    refine (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨SSet.Edge.CompStruct.mk (σ.app _ t.simplex)
      ?_ ?_ ?_⟩
    · exact ((t.map σ).d₂).trans hl
    · exact (t.map σ).d₀
    · exact ((t.map σ).d₁).trans hl
  have hνid : ν = 𝟙 c := by
    refine (hu c u₀ u₁).unique ⟨hcomp l₀ (ρ.map (pullback.fst σ σ)) hzc h₀ ?_,
      hcomp l₁ (ρ.map (pullback.snd σ σ)) hzc' h₁ ?_⟩ ⟨Category.comp_id _, Category.comp_id _⟩
    · rw [hν]
      rfl
    · rw [hν]
      refine congrArg homotopyHom (SSet.Edge.ext ?_)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := σ) (g := σ)) (op ⦋1⦌)) ρ.edge).symm
  have hρ : InfinityCat.IsInvertibleEdge ρ := by
    refine (isInvertibleEdge_iff_edge ρ).2 (hpr.isInvertibleEdge_of_map ?_)
    have hρ' : InfinityCat.IsInvertibleEdge ρ' := by
      refine (isInvertibleEdge_iff_isIso_class ρ').2 ?_
      change IsIso (homotopyHom ρ')
      rw [← hν, hνid, homotopyHom_imageEdge_id]
      infer_instance
    exact (isInvertibleEdge_iff_edge ρ').1 hρ'
  have hωθ : homotopyHom ω ≫ homotopyHom θ = 𝟙 _ := hq.hom_eq _ _
  have hθω : IsIso (homotopyHom θ ≫ homotopyHom ω) := by
    rw [show homotopyHom θ ≫ homotopyHom ω = homotopyHom ρ from
      (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨tρ⟩]
    exact (isInvertibleEdge_iff_isIso_class ρ).1 hρ
  have : Mono (homotopyHom θ) := mono_of_mono (homotopyHom θ) (homotopyHom ω)
  have : IsSplitEpi (homotopyHom θ) := ⟨⟨homotopyHom ω, hωθ⟩⟩
  have : IsIso (homotopyHom θ) := isIso_of_mono_of_isSplitEpi _
  have : IsIso (homotopyHom ω) := IsIso.of_isIso_comp_left (homotopyHom θ) (homotopyHom ω)
  obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct ((isInvertibleEdge_iff_isIso_class ω).2 this)
  exact hq.of_invStruct I

/-- The identity point goes to the identity point. -/
theorem postcomp_identityPoint {T C : SSet.{u + 1}} (F : T ⟶ C) (x : T _⦋0⦌) :
    (altSlice.postcomp F (SSet.const_comp x F)).app _ (identityPoint x) =
      identityPoint (F.app _ x) :=
  altSlice.obj_ext ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (SSet.const_comp x F)))
    (SSet.const_comp x F)

variable [Algebra ℚ k] {W : Over (animatedAlgebras k : SSet.{u + 1})}

/-- **Equivalences from charts of classical points.** -/
theorem isEquivalenceOver_of_chartPoints (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hS : IsDerivedStack S) (hW : IsDerivedStack W) (g : S ⟶ W) {a c : P.obj} (u₀ u₁ : a ⟶ c)
    (hu : ∀ (b : P.obj) (φ₀ φ₁ : a ⟶ b), ∃! m : c ⟶ b, u₀ ≫ m = φ₀ ∧ u₁ ≫ m = φ₁)
    (hfullS : ∀ (b b' : P.obj) (e : SSet.Edge (imagePoint η b) (imagePoint η b')),
      ∃ m : b ⟶ b', homotopyHom (imageEdge η m) = homotopyHom e)
    (hfaithS : ∀ (b b' : P.obj) (m m' : b ⟶ b'),
      homotopyHom (imageEdge η m) = homotopyHom (imageEdge η m') → m = m')
    (hfullW : ∀ (b b' : P.obj) (e : SSet.Edge (imagePoint (η ≫ g) b) (imagePoint (η ≫ g) b')),
      ∃ m : b ⟶ b', homotopyHom (imageEdge (η ≫ g) m) = homotopyHom e)
    (hfaithW : ∀ (b b' : P.obj) (m m' : b ⟶ b'),
      homotopyHom (imageEdge (η ≫ g) m) = homotopyHom (imageEdge (η ≫ g) m') → m = m')
    (hqS : ∃ q : DiscretePoint (pullback.fst
        (altSlice.forget (SSet.const (imagePoint η a) : Δ[0] ⟶ S.left))
        (altSlice.forget (SSet.const (imagePoint η a) : Δ[0] ⟶ S.left)) ≫
      altSlice.forget _ ≫ S.hom), IsStronglyInitial q.pt)
    (hqW : ∃ q : DiscretePoint (pullback.fst
        (altSlice.forget (SSet.const (imagePoint (η ≫ g) a) : Δ[0] ⟶ W.left))
        (altSlice.forget (SSet.const (imagePoint (η ≫ g) a) : Δ[0] ⟶ W.left)) ≫
      altSlice.forget _ ≫ W.hom), IsStronglyInitial q.pt)
    (hcovS : ∀ s, ∃ (y : S.left _⦋0⦌) (e : SSet.Edge s y),
      S.hom.app _ e.edge ∈ etaleCoverings k ∧ Nonempty (SSet.Edge (imagePoint η a) y))
    (hcovW : ∀ w, ∃ (y : W.left _⦋0⦌) (e : SSet.Edge w y),
      W.hom.app _ e.edge ∈ etaleCoverings k ∧ Nonempty (SSet.Edge (imagePoint (η ≫ g) a) y)) :
    IsEquivalenceOver S.hom W.hom g.left := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory W.left := quasicategory_of_leftFibrations hW.1
  obtain ⟨qS, hqS⟩ := hqS
  obtain ⟨qW, hqW⟩ := hqW
  let x := imagePoint η a
  refine isEquivalenceOver_of_chartRelation hT hS hW g x (SSet.const_comp x g.left) hcovS hcovW ?_
  let σ := altSlice.forget (SSet.const x : Δ[0] ⟶ S.left)
  let σ' := altSlice.forget (SSet.const (g.left.app _ x) : Δ[0] ⟶ W.left)
  let Φ := AltSlices.pullbackMap g.left (SSet.const_comp x g.left)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have hσ' : leftFibrations σ' := altSlice.leftFibrations_forget _
  have hr : leftFibrations (pullback.fst σ σ ≫ σ ≫ S.hom) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) σ σ hσ)
      (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hσ hS.1)
  have hr' : leftFibrations (pullback.fst σ' σ' ≫ σ' ≫ W.hom) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) σ' σ' hσ')
      (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hσ' hW.1)
  have hΦ : Φ ≫ pullback.fst σ' σ' ≫ σ' ≫ W.hom = pullback.fst σ σ ≫ σ ≫ S.hom := by
    rw [pullback.lift_fst_assoc, Category.assoc, reassoc_of% (altSlice.postcomp_forget g.left _),
      Over.w g]
  -- the pair of the universal pair
  have hsx : σ.app _ (identityPoint x) = x := SSet.yonedaEquiv_const x
  obtain ⟨v₀, l₀, hv₀, h₀⟩ :=
    hσ.exists_edge_lift (identityPoint x) ((imageEdge η u₀).ofEq hsx.symm rfl)
  obtain ⟨v₁, l₁, hv₁, h₁⟩ :=
    hσ.exists_edge_lift (identityPoint x) ((imageEdge η u₁).ofEq hsx.symm rfl)
  obtain ⟨z, hz₀, hz₁⟩ :=
    LeftClass.exists_pullback_vertex (f := σ) (g := σ) v₀ v₁ (hv₀.trans hv₁.symm)
  have hz := isStronglyInitial_relationPoint η hS.1 u₀ u₁ hu hfullS hfaithS qS hqS z
    (l₀.ofEq rfl hz₀.symm) (l₁.ofEq rfl hz₁.symm) h₀ h₁
  have hfst : (pullback.fst σ' σ').app _ (Φ.app _ z) =
      (altSlice.postcomp g.left (SSet.const_comp x g.left)).app _ v₀ := by
    rw [← NatTrans.comp_app_apply, pullback.lift_fst, NatTrans.comp_app_apply, hz₀]
  have hsnd : (pullback.snd σ' σ').app _ (Φ.app _ z) =
      (altSlice.postcomp g.left (SSet.const_comp x g.left)).app _ v₁ := by
    rw [← NatTrans.comp_app_apply, pullback.lift_snd, NatTrans.comp_app_apply, hz₁]
  have hpost := fun e : (altSlice (SSet.const x : Δ[0] ⟶ S.left)) _⦋1⦌ =>
    ((NatTrans.comp_app_apply _ _ _ _).symm.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
      (altSlice.postcomp_forget g.left (SSet.const_comp x g.left)) (op ⦋1⦌)) e) :)
  have hΦz : IsStronglyInitial (Φ.app _ z) :=
    isStronglyInitial_relationPoint (η ≫ g) hW.1 u₀ u₁ hu hfullW hfaithW qW hqW (Φ.app _ z)
      ((l₀.map _).ofEq (postcomp_identityPoint g.left x) hfst.symm)
      ((l₁.map _).ofEq (postcomp_identityPoint g.left x) hsnd.symm)
      ((hpost l₀.edge).trans (congrArg (g.left.app _) h₀))
      ((hpost l₁.edge).trans (congrArg (g.left.app _) h₁))
  exact (leftFibrations.isEquivalence_of_isStronglyInitial hr hr' Φ hΦ hz hΦz).isEquivalenceOver
    hr.isCoCartesianFibration hr'.isCoCartesianFibration hΦ

end LanglandsSpectral

end
