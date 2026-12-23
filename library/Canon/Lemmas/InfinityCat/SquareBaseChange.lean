import Canon.Lemmas.InfinityCat.PointwiseAdjoint.AffineBase
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PushoutArrows
import Canon.Lemmas.InfinityCat.PresentableTensor.InitialPullback
import Canon.Lemmas.InfinityCat.SquarePointEdges
import Canon.Lemmas.InfinityCat.UniversalArrowIso

/-!
# Universal arrows along strict pushout squares

Let `f : X ⟶ V` be a map of left fibrations over a quasicategory and let an edge `v ⟶ f x`,
over the first side of a pushout square, be a universal arrow.  For every edge `v ⟶ y` over the
second side there is a universal arrow `y ⟶ f x'`, with `x ⟶ x'` over the third side, and the two
composites out of `v` agree over the triangles of the square.

## Main results

* `InfinityCat.IsUniversalArrow.of_isOverArrow`: arrows over one with a section.
* `InfinityCat.exists_universalArrow_of_pushoutSquare`: the base change.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

variable {D : Type u} [SmallCategory D] {B : SSet.{u}} {X V : Over B} (f : X ⟶ V)
  (Θ : nerve D ⟶ B)

/-- The identity of a vertex is strongly initial among the objects under it. -/
theorem isStronglyInitial_ofEdge_id {W : SSet.{u}} [Quasicategory W] (x : W _⦋0⦌) :
    IsStronglyInitial (underObjects.ofEdge (G := 𝟙 W) (Edge.id x)) := by
  convert underObjects.isStronglyInitial_mk_const x using 1
  refine congrArg SSet.yonedaEquiv (underObjects.hom_ext ?_ ?_)
  · rw [underObjects.mk_base, underObjects.mk_base]
  · rw [underObjects.homotopy_mk, underObjects.homotopy_mk]
    refine (congrArg (snd _ _ ≫ ·) ?_).trans (comp_const _ _)
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const_one]
    rfl

/-- A universal arrow stays one when its ends are rewritten. -/
theorem IsUniversalArrow.ofEq {W Z : SSet.{u}} {G : W ⟶ Z} {c c' : Z _⦋0⦌} {d d' : W _⦋0⦌}
    {e : Edge c (G.app _ d)} (he : IsUniversalArrow G e) (hc : c = c') (hd : d = d') :
    IsUniversalArrow G (e.ofEq hc (congrArg (G.app _) hd)) := by
  subst hc hd
  exact he

/-- **An arrow over the arrow of a universal one is universal**, if that arrow has a section. -/
theorem IsUniversalArrow.of_isOverArrow [Quasicategory B] (hX : leftFibrations X.hom)
    (hV : leftFibrations V.hom) {P A : D} {p : P ⟶ A} {s : A ⟶ P} (hs : s ≫ p = 𝟙 A)
    {v : V.left _⦋0⦌} {x x' : X.left _⦋0⦌} {e₀ : Edge v (f.left.app _ x)}
    {e : Edge v (f.left.app _ x')} (h₀ : IsOverArrow Θ V.hom p e₀) (he : IsOverArrow Θ V.hom p e)
    (huniv : IsUniversalArrow f.left e₀) : IsUniversalArrow f.left e := by
  have := DerivedGeometry.quasicategory_of_leftFibrations hV
  have := DerivedGeometry.quasicategory_of_leftFibrations hX
  obtain ⟨g, ⟨t⟩⟩ := huniv.exists_compStruct e
  have hf : ∀ z, X.hom.app _ z = V.hom.app _ (f.left.app (op ⦋0⦌) z) := fun z =>
    (congrArg (fun φ : X.left ⟶ B => φ.app _ z) (Over.w f)).symm
  let g' := (g.map X.hom).ofEq ((hf x).trans h₀.tgt) ((hf x').trans he.tgt)
  let ep := ((nerve.edgeMk p).map Θ).ofEq
    (show Θ.app (op ⦋0⦌) (nerveEquiv.symm P) = Θ.app (op ⦋0⦌) (ComposableArrows.mk₀ P) from rfl)
    (show Θ.app (op ⦋0⦌) (nerveEquiv.symm A) = Θ.app (op ⦋0⦌) (ComposableArrows.mk₀ A) from rfl)
  have tp : Edge.CompStruct ep g' ep := Edge.CompStruct.mk (V.hom.app _ t.simplex)
    (((δ_naturality_apply V.hom 2 t.simplex).symm.trans (congrArg _ t.d₂)).trans h₀)
    (((δ_naturality_apply V.hom 0 t.simplex).symm.trans (congrArg _ t.d₀)).trans
      (congrArg (fun φ : X.left ⟶ B => φ.app _ g.edge) (Over.w f)))
    (((δ_naturality_apply V.hom 1 t.simplex).symm.trans (congrArg _ t.d₁)).trans he)
  let es := ((nerve.edgeMk s).map Θ).ofEq
    (show Θ.app (op ⦋0⦌) (nerveEquiv.symm A) = Θ.app (op ⦋0⦌) (ComposableArrows.mk₀ A) from rfl)
    (show Θ.app (op ⦋0⦌) (nerveEquiv.symm P) = Θ.app (op ⦋0⦌) (ComposableArrows.mk₀ P) from rfl)
  have ts : Edge.CompStruct es ep (Edge.id _) := Edge.CompStruct.mk
    (Θ.app _ (ComposableArrows.mk₂ s p)) (δ_app_nerve (nerve.δ₂_mk₂_eq _ _))
    (δ_app_nerve (nerve.δ₀_mk₂_eq _ _)) (by
      rw [δ_app_nerve (nerve.δ₁_mk₂_eq s p), hs, Edge.id_edge]
      exact (σ_app_nerve (nerve.σ₀_mk₀_eq A)).symm)
  have hp := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨tp⟩
  have hsp := ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨ts⟩).trans
    (Truncated.HomotopyCategory.homMk_id _)
  have hg : Truncated.HomotopyCategory.homMk g'.toTruncated = 𝟙 _ :=
    calc _ = (Truncated.HomotopyCategory.homMk es.toTruncated ≫
          Truncated.HomotopyCategory.homMk ep.toTruncated) ≫ _ := by rw [hsp, Category.id_comp]
      _ = Truncated.HomotopyCategory.homMk es.toTruncated ≫ _ := by rw [Category.assoc, hp]
      _ = _ := hsp
  have hinv : B.IsInvertibleEdge g'.edge :=
    (isInvertibleEdge_iff_isIso_homMk g').2 (hg ▸ inferInstance)
  have := (isInvertibleEdge_iff_isIso_homMk g).1 (hX.isInvertibleEdge_of_map hinv)
  exact huniv.of_homMk_eq g ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩)

open MarkedPair in
/-- The start of the top is the end of the first side. -/
theorem edgeStart_ι₁ : edgeStart ≫ (ι₁ : (Δ[1] : SSet.{u}) ⟶ _) = edgeEnd ≫ endIncl 0 Δ[1] := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    simp [edgeStart, edgeEnd, endIncl, ι₁, comp_const]

open MarkedPair in
/-- **Universal arrows change base along pushout squares.** -/
theorem exists_universalArrow_of_pushoutSquare [Quasicategory B] (hX : leftFibrations X.hom)
    (hV : leftFibrations V.hom) {P S C R : D} {ι : P ⟶ S} {γ : P ⟶ C} {σ : S ⟶ R} {j : C ⟶ R}
    (u : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ B)
    (hι : u.app _ (unitSquareTriangle 1 0).simplex =
      Θ.app (op ⦋2⦌) (ComposableArrows.mk₂ ι σ))
    (hγ : u.app _ (unitSquareTriangle 0 1).simplex =
      Θ.app (op ⦋2⦌) (ComposableArrows.mk₂ γ j))
    (hu : IsPushoutSquare ((unitSquareTriangle 0 1).map u) ((unitSquareTriangle 1 0).map u))
    {v : V.left _⦋0⦌} {xS : X.left _⦋0⦌} {ES : Edge v (f.left.app _ xS)}
    (hES : IsOverArrow Θ V.hom ι ES) (huniv : IsUniversalArrow f.left ES)
    {y : V.left _⦋0⦌} {c : Edge v y} (hc : IsOverArrow Θ V.hom γ c) :
    ∃ (xR : X.left _⦋0⦌) (aR : Edge xS xR) (d : Edge y (f.left.app _ xR))
      (M : Edge v (f.left.app _ xR)),
      IsOverArrow Θ X.hom σ aR ∧ IsOverComposite Θ V.hom ι σ ES (mapEdge f aR) M ∧
        IsOverComposite Θ V.hom γ j c d M ∧ IsUniversalArrow f.left d := by
  have := DerivedGeometry.quasicategory_of_leftFibrations hV
  have := DerivedGeometry.quasicategory_of_leftFibrations hX
  let π := underObjects.base (𝟙 V.left) v
  have hπ : leftFibrations π := underObjects.leftFibrations_base _ _
  have := underObjects.quasicategory (𝟙 V.left) v
  let xK := underObjects.ofEdge (G := 𝟙 V.left) (Edge.id v)
  have hxK : IsStronglyInitial xK := isStronglyInitial_ofEdge_id v
  obtain ⟨βe, hβe⟩ := underObjects.exists_edge_ofEdge (G := 𝟙 V.left) (e := Edge.id v)
    (γ := ES) (e' := ES) (Edge.CompStruct.idComp ES)
  obtain ⟨γe, hγe⟩ := underObjects.exists_edge_ofEdge (G := 𝟙 V.left) (e := Edge.id v)
    (γ := c) (e' := c) (Edge.CompStruct.idComp c)
  -- the fibration with the universal arrow as initial vertex
  let T : SSet.{u} := pullback π f.left
  let z : T ⟶ underObjects (𝟙 V.left) v := pullback.fst _ _
  have hbS : π.app _ (underObjects.ofEdge (G := 𝟙 V.left) ES) = f.left.app _ xS :=
    underObjects.base_ofEdge _
  let t₀ : (Δ[0] : SSet.{u}) ⟶ T :=
    pullback.lift (SSet.const (underObjects.ofEdge (G := 𝟙 V.left) ES)) (SSet.const xS)
      (by rw [const_comp, const_comp, hbS])
  let t : T _⦋0⦌ := SSet.yonedaEquiv t₀
  have htz : z.app _ t = underObjects.ofEdge (G := 𝟙 V.left) ES := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  have htx : (pullback.snd π f.left).app _ t = xS := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, SSet.yonedaEquiv_const]
  have ht : IsStronglyInitial t := isStronglyInitial_pullback_of_edge hπ hxK t
    (βe.ofEq rfl htz.symm)
    (ES.ofEq (underObjects.base_ofEdge _).symm (congrArg (f.left.app _) htx.symm))
    hβe.symm (IsUniversalArrow.ofEq huniv (underObjects.base_ofEdge _).symm htx.symm)
  have hz : leftFibrations (z ≫ π ≫ V.hom) := by
    have e : z ≫ π ≫ V.hom = pullback.snd π f.left ≫ X.hom := by
      rw [pullback.condition_assoc, Over.w f]
    rw [e]
    exact MorphismProperty.comp_mem (W := leftHornInclusions.{u}.rlp) _ _
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
        (IsPullback.of_hasPullback π f.left) hπ) hX
  -- the sides of the square
  have hside : ∀ {P' C' R' : D} {p : P' ⟶ C'} {q : C' ⟶ R'} (i k : Fin 2),
      u.app _ (unitSquareTriangle i k).simplex = Θ.app (op ⦋2⦌) (ComposableArrows.mk₂ p q) →
      u.app _ (unitSquareEdge 0 0 i k (Fin.zero_le _) (Fin.zero_le _)).edge =
        Θ.app (op ⦋1⦌) (ComposableArrows.mk₁ p) := fun i k h => by
    rw [← (unitSquareTriangle i k).d₂, δ_naturality_apply, h]
    exact δ_app_nerve (nerve.δ₂_mk₂_eq _ _)
  have hι₀ : SSet.yonedaEquiv (ι₀ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) =
      (unitSquareEdge 0 0 1 0).edge :=
    Prod.ext (SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl)
      (SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl)
  have he₀ : SSet.yonedaEquiv (endIncl 0 (Δ[1] : SSet.{u})) = (unitSquareEdge 0 0 0 1).edge :=
    Prod.ext (SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl)
      (SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl)
  have he₁ : SSet.yonedaEquiv (endIncl 1 (Δ[1] : SSet.{u})) = (unitSquareEdge 1 0 1 1).edge :=
    Prod.ext (SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl)
      (SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl)
  have hι₁ : SSet.yonedaEquiv (ι₁ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) =
      (unitSquareEdge 0 1 1 1).edge :=
    Prod.ext (SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl)
      (SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl)
  let β := SSet.yonedaEquiv.symm βe.edge
  let γK := SSet.yonedaEquiv.symm γe.edge
  have hβ₀ : edgeStart ≫ β = SSet.const xK := by
    rw [const_comp, SSet.yonedaEquiv_symm_app_vertex_zero, βe.src_eq]
  have hβ₁ : edgeEnd ≫ β = SSet.const t ≫ z := by
    rw [const_comp, const_comp, SSet.yonedaEquiv_symm_app_vertex_one, βe.tgt_eq, htz]
  have hγ₀ : edgeStart ≫ γK = SSet.const xK := by
    rw [const_comp, SSet.yonedaEquiv_symm_app_vertex_zero, γe.src_eq]
  have hγ₁ : edgeEnd ≫ γK = SSet.const (underObjects.ofEdge (G := 𝟙 V.left) c) := by
    rw [const_comp, SSet.yonedaEquiv_symm_app_vertex_one, γe.tgt_eq]
  have hv' : leftFibrations (π ≫ V.hom) :=
    MorphismProperty.comp_mem (W := leftHornInclusions.{u}.rlp) _ _ hπ hV
  obtain ⟨σK, τ, hσu, hσβ, hσγ, hσ₁, hτ₀⟩ :=
    exists_square_lift hv' hz t β γK (hγ₀.trans hβ₀.symm) hβ₁ u (SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, hι₀, hside 1 0 hι, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply]
        exact hES.symm.trans (congrArg (V.hom.app _) hβe.symm)))
      (SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, he₀, hside 0 1 hγ, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply]
        exact hc.symm.trans (congrArg (V.hom.app _) hγe.symm)))
  let σV := σK ≫ π
  have hσV : σV ≫ V.hom = u := by rw [← hσu, Category.assoc]
  -- the top comes from `X`
  let τX := τ ≫ pullback.snd π f.left
  let xR : X.left _⦋0⦌ := τX.app _ (stdSimplex.obj₀Equiv.symm 1)
  obtain ⟨aR, haR⟩ := exists_edge_of_map τX xS xR
    (by rw [← Category.assoc, hτ₀, const_comp, htx])
    (const_comp _ _)
  have htop : (unitSquareEdge 1 0 1 1).edge = SSet.yonedaEquiv (endIncl 1 (Δ[1] : SSet.{u})) :=
    he₁.symm
  have hfa : σV.app _ (unitSquareEdge 1 0 1 1).edge = (mapEdge f aR).edge := by
    show _ = f.left.app _ aR.edge
    rw [htop, haR, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
    refine congrArg SSet.yonedaEquiv ?_
    rw [← Category.assoc, hσ₁, Category.assoc, pullback.condition, Category.assoc]
  have hE : σV.app _ (unitSquareEdge 0 0 1 0).edge = ES.edge := by
    rw [← hι₀, ← SSet.yonedaEquiv_comp, ← Category.assoc, hσβ, SSet.yonedaEquiv_symm_comp,
      Equiv.apply_symm_apply]
    exact hβe
  have hcγ : σV.app _ (unitSquareEdge 0 0 0 1).edge = c.edge := by
    rw [← he₀, ← SSet.yonedaEquiv_comp, ← Category.assoc, hσγ, SSet.yonedaEquiv_symm_comp,
      Equiv.apply_symm_apply]
    exact hγe
  have hend₀ : ∀ i : Fin 2, SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ (ι₁ : (Δ[1] : SSet.{u}) ⟶ _) =
      SSet.const (X := (Δ[0] : SSet.{u})) (unitSquareVertex i 1) := fun i => by
    rw [const_comp]
    rfl
  have hinj : ∀ {W : SSet.{u}} {a b : W _⦋0⦌},
      (SSet.const a : (Δ[0] : SSet.{u}) ⟶ W) = SSet.const b → a = b := fun h => by
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h
  have hcor : σK.app _ (unitSquareVertex 0 1) = underObjects.ofEdge (G := 𝟙 V.left) c := by
    apply hinj
    rw [← const_comp, ← hend₀, ← hγ₁, ← hσγ, ← Category.assoc]
    exact congrArg (· ≫ σK) edgeStart_ι₁
  have hcor₁ : σK.app _ (unitSquareVertex 1 1) =
      z.app _ (τ.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
    apply hinj
    rw [← const_comp, ← hend₀, Category.assoc, ← reassoc_of% edgeEnd_endIncl_one, hσ₁,
      const_comp]
    rfl
  obtain ⟨r, hr⟩ := exists_edge_of_map (ι₁ ≫ σK) (underObjects.ofEdge (G := 𝟙 V.left) c)
    (z.app _ (τ.app _ (stdSimplex.obj₀Equiv.symm 1)))
    (by rw [← Category.assoc, hend₀, const_comp, hcor])
    (by rw [← Category.assoc, hend₀, const_comp, hcor₁])
  have hxR : σV.app _ (unitSquareVertex 1 1) = f.left.app _ xR :=
    (congrArg (π.app _) hcor₁).trans
      (congrArg (fun φ : T ⟶ V.left => φ.app _ (τ.app _ (stdSimplex.obj₀Equiv.symm 1)))
        pullback.condition)
  have hd₁ : σV.app _ (unitSquareVertex 0 1) = y :=
    (congrArg (π.app _) hcor).trans (underObjects.base_ofEdge _)
  have hv₀ : σV.app _ (unitSquareVertex 0 0) = v :=
    ((unitSquareEdge 0 0 1 0).map σV).src_eq.symm.trans
      ((congrArg (V.left.δ 1) hE).trans ES.src_eq)
  let d : Edge y (f.left.app _ xR) := ((unitSquareEdge 0 1 1 1).map σV).ofEq hd₁ hxR
  let M : Edge v (f.left.app _ xR) := ((unitSquareEdge 0 0 1 1).map σV).ofEq hv₀ hxR
  let g : Δ[0] ⟶ (ihom Δ[1]).obj (underObjects (𝟙 V.left) v) :=
    ArrowRetraction.toArrows (snd _ _ ≫ ι₁ ≫ σK)
  have hgσ : ArrowRetraction.toHomotopy g = snd _ _ ≫ ι₁ ≫ σK :=
    ArrowRetraction.toHomotopy_toArrows _
  have hg₀ : SSet.const (underObjects.ofEdge (G := 𝟙 V.left) c) = g ≫ ArrowRetraction.source _ := by
    rw [ArrowRetraction.comp_source, hgσ, ι₀_snd_assoc, ← Category.assoc, hend₀, const_comp, hcor]
  have hw : g ≫ ArrowRetraction.target _ = (edgeEnd ≫ τ) ≫ z := by
    rw [ArrowRetraction.comp_target, hgσ, ι₁_snd_assoc, ← Category.assoc, hend₀, const_comp,
      hcor₁, Category.assoc, const_comp]
    rfl
  have hp := isStronglyInitial_of_pushoutSquare hv' hxK hz ht σK τ
    (by rw [hσβ]; exact hβ₀) (by rw [hσβ]; exact hβ₁) (by rw [hσγ]; exact hγ₁) hσ₁ hτ₀
    (by rw [hσu]; exact (isPushoutSquare_iff_isColimitCocone u).1 hu) g hgσ hg₀ hw
  have hq : IsStronglyInitial (underObjects.ofEdge (G := z) r) := by
    have := isIso_underPairs z (underObjects.ofEdge (G := 𝟙 V.left) c)
    refine (isStronglyInitial_app_iff_of_isIso (underPairs z _) _).1 ?_
    convert hp using 1
    rw [underObjects.ofEdge, ← SSet.yonedaEquiv_comp]
    refine congrArg SSet.yonedaEquiv (pullback.hom_ext (pullback.hom_ext
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (ArrowRetraction.toHomotopy_injective ?_)) ?_)
    · simp only [underPairs, Category.assoc, pullback.lift_fst, pullback.lift_snd, hgσ,
        underObjects.mk]
      rw [hr, Equiv.symm_apply_apply]
      exact ArrowRetraction.toHomotopy_toArrows _
    · simp only [underPairs, Category.assoc, pullback.lift_snd, underObjects.mk_base]
      rw [const_comp]
  have huniv' : IsUniversalArrow f.left d := by
    refine underObjects.isUniversalArrow_of_isStronglyInitial ?_
    let w := τ.app _ (stdSimplex.obj₀Equiv.symm 1)
    let e : Edge (π.app _ (underObjects.ofEdge (G := 𝟙 V.left) c))
        (f.left.app _ ((pullback.snd π f.left).app _ w)) :=
      d.ofEq (underObjects.base_ofEdge _).symm rfl
    have he := (isStronglyInitial_app_iff_of_trivialFibration
      (underObjects.trivialFibrations_toBaseObjects hπ f.left
        (underObjects.ofEdge (G := 𝟙 V.left) c)) _).2 hq
    rw [underObjects.toBaseObjects_app_ofEdge w r e
      (by
        rw [hr, ← SSet.yonedaEquiv_comp, Category.assoc, SSet.yonedaEquiv_comp, hι₁]
        rfl)] at he
    have key : ∀ {c₀ c₁ : V.left _⦋0⦌} (h : c₀ = c₁) (a : Edge c₁ (f.left.app _ xR)),
        IsStronglyInitial (underObjects.ofEdge (G := f.left) (a.ofEq h.symm rfl)) →
          IsStronglyInitial (underObjects.ofEdge (G := f.left) a) := by
      intro c₀ c₁ h a ha
      subst h
      exact ha
    exact key (underObjects.base_ofEdge _) d he
  refine ⟨xR, aR, d, M, ?_, ?_, ?_, huniv'⟩
  · show X.hom.app _ aR.edge = _
    rw [← Over.w f]
    show V.hom.app _ (mapEdge f aR).edge = _
    rw [← hfa]
    show (σV ≫ V.hom).app _ _ = _
    rw [hσV, ← (unitSquareTriangle 1 0).d₀, δ_naturality_apply, hι]
    exact δ_app_nerve (nerve.δ₀_mk₂_eq _ _)
  · refine ⟨Edge.CompStruct.mk (σV.app _ (unitSquareTriangle 1 0).simplex) ?_ ?_ ?_, ?_⟩
    · rw [← δ_naturality_apply, (unitSquareTriangle 1 0).d₂]; exact hE
    · rw [← δ_naturality_apply, (unitSquareTriangle 1 0).d₀]; exact hfa
    · rw [← δ_naturality_apply, (unitSquareTriangle 1 0).d₁]; rfl
    · show V.hom.app _ (σV.app _ _) = _
      rw [← hι, ← hσV]; rfl
  · refine ⟨Edge.CompStruct.mk (σV.app _ (unitSquareTriangle 0 1).simplex) ?_ ?_ ?_, ?_⟩
    · rw [← δ_naturality_apply, (unitSquareTriangle 0 1).d₂]; exact hcγ
    · rw [← δ_naturality_apply, (unitSquareTriangle 0 1).d₀]; rfl
    · rw [← δ_naturality_apply, (unitSquareTriangle 0 1).d₁]; rfl
    · show V.hom.app _ (σV.app _ _) = _
      rw [← hγ, ← hσV]; rfl

end InfinityCat
