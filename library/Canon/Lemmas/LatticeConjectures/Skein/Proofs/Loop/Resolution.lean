/-
The moved loop beside a state, resolved into graphs of coupons.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.BandEnds
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.BandResolution
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.BandFused
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.BandStep
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.ContentCoupons
import Canon.Lemmas.LatticeConjectures.Skein.Loop.VertexValue

/-!
# The moved loop beside a state resolved

Given at every vertex the value of the stack and on every band the value of its lanes as a sum
over choices of two maps under a cap, an invariant takes on a moved loop beside a state the sum
over the choices of the graphs of coupons whose coupon at a vertex is the value of the stack
followed by the maps at its three legs.

## Main results

* `LatticeConjectures.Skein.IsRegionInvariant.map_movedRing_eq_sum_windowEnds`: the resolution.
* `LatticeConjectures.Skein.IsRegionInvariant.map_movedRing_eq_sum_choices`: its form for the
  choices of junctions on the edges.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function RibbonGraphB RibbonDiagramB
open RibbonSkein
open scoped ContDiff Manifold

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

open ThickGraph (lineEdge)

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} [Fintype V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F} {P : Type*}
  {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {θ : 𝟭 C ≅ 𝟭 C}
  {Z : Type*} [AddCommGroup Z] [Module ℂ Z] {U : Set (ℝ × ℝ × ℝ)}
  {f : InManifold C spaceManifoldOrientation → Z}

namespace ThickGraph

variable {G : ThickGraph Γ} {L : PlaquetteCurves Γ P} {p : P}

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The lines of an edge lie strictly between two places within the reach of its bent box. -/
theorem exists_bandBounds [Finite E] {B : BendProfile} {e : E}
    (hB : B.HasLanes (G.bandU L p e)) :
    ∃ lo hi : ℝ, B.across (-B.width) < lo ∧ hi < B.across B.width ∧ (lo < 0 ∧ 0 < hi) ∧
      lo ∈ Ioo (-1 : ℝ) 1 ∧ hi ∈ Ioo (-1 : ℝ) 1 ∧
      ∀ j, G.bandU L p e j ∈ Ioo lo hi := by
  obtain ⟨j₀, hj₀⟩ : ∃ j, G.bandU L p e j = 0 :=
    ⟨(G.lineAt L p e).symm ⟨Sum.inr e, rfl⟩, by simp [bandU, lineU]⟩
  have hne : (Finset.univ : Finset (Fin (Nat.card {i // lineEdge L p i = e}))).Nonempty :=
    ⟨j₀, Finset.mem_univ _⟩
  set m := Finset.univ.inf' hne (G.bandU L p e)
  set n := Finset.univ.sup' hne (G.bandU L p e)
  have hm : ∀ j, m ≤ G.bandU L p e j ∧ G.bandU L p e j ≤ n := fun j =>
    ⟨Finset.inf'_le _ (Finset.mem_univ j), Finset.le_sup' _ (Finset.mem_univ j)⟩
  have hmono := strictMono_of_deriv_pos B.deriv_across_pos
  have hin : ∀ j, G.bandU L p e j ∈ Ioo (max (B.across (-B.width)) (-1))
      (min (B.across B.width) 1) := fun j => by
    obtain ⟨h₁, h₂, -, -⟩ := hB j
    have h : G.bandU L p e j ∈ Ioo (-(3 / 4) : ℝ) (3 / 4) := lineU_mem_band _
    constructor
    · refine max_lt (h₂ ▸ hmono (by linarith [h₁.2])) (by linarith [h.1])
    · refine lt_min (h₂ ▸ hmono (by linarith [h₁.1])) (by linarith [h.2])
  obtain ⟨lo, hlo, hlo'⟩ := exists_between (show max (B.across (-B.width)) (-1) < m from
    (Finset.lt_inf'_iff hne).2 fun j _ => (hin j).1)
  obtain ⟨hi, hhi', hhi⟩ := exists_between (show n < min (B.across B.width) 1 from
    (Finset.sup'_lt_iff hne).2 fun j _ => (hin j).2)
  have hlo2 := max_lt_iff.1 hlo
  have hhi2 := lt_min_iff.1 hhi
  have h0 := hm j₀
  rw [hj₀] at h0
  exact ⟨lo, hi, hlo2.1, hhi2.1, ⟨by linarith, by linarith⟩,
    ⟨hlo2.2, by linarith⟩, ⟨by linarith, hhi2.2⟩,
    fun j => ⟨hlo'.trans_le (hm j).1, (hm j).2.trans_lt hhi'⟩⟩

end ThickGraph

/-- **The moved loop beside a state resolved.** With the values `φ₀` of the stacks and the value
`φb e` of the lanes of every band a sum over `x` of maps `atTail e x`, `atHead e x` under a cap,
an invariant takes on the graph the sum over the choices of the graphs of coupons whose coupons
are `φ₀` followed by the maps at the legs. -/
theorem IsRegionInvariant.map_movedRing_eq_sum_windowEnds (hf : IsRegionInvariant ℂ θ U f)
    (hθ : TensorCat.IsRibbon θ) {G : ThickGraph Γ} (hU : G.core ⊆ U) (hΓ : Γ.IsTrivalent)
    {L : PlaquetteCurves Γ P} {p : P} {X : C} {dir : Bool} {up : E → Bool} {col : E → C}
    {φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v} {K : V → StackProfile} {top : ℝ}
    (htop : top ∈ Ioo (1 : ℝ) (147 / 128)) (htop' : top ≤ 37 / 32)
    (hK : ∀ v, (K v).upright 1 = top)
    (hKtop : ∀ (v : V) (i : TopLabel L p v),
      (K v).across (G.topPlace L p v i) = G.topPosition i.1)
    {Bd : E → BendProfile} (hBd : ∀ e, (Bd e).HasLanes (G.bandU L p e))
    (φ₀ : ∀ v, 𝟙_ C ⟶ obj (G.topRow L p v X dir up col))
    (Λ₀ : ∀ v, Diagram
      (boundary (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit :
        FreeMonoidalCategory (C × Bool)))
      (boundary (G.topRow L p v X dir up col)))
    (hΛ₀ : ∀ v, (Λ₀ v).presentedVal hθ (isCentred_boundary _) (isCentred_boundary _) =
      (rowEval _).hom ≫ ((λ_ (𝟙_ C)).hom ≫ φ₀ v) ≫ (rowEval _).inv)
    (hfig₀ : ∀ v, (Λ₀ v).figure.map ((K v).stackBox G v) =
      G.lowLayer L p X dir up col φ v ⊔ G.crossLayer L p X dir up col v ⊔
        G.topLayer L top p X dir up col v)
    (Ξ₀ : ∀ e, Diagram (boundary (bandRow (G.bandColour L p X dir up col e)))
      (boundary (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))))
    (hΞ₀fig : ∀ e, (Ξ₀ e).figure.map ((Bd e).bendBox G e) =
      ⨆ i, curveFigureOn (Icc (19 / 512) (493 / 512)) (G.lanePoint e (G.bandU L p e i))
        (G.laneFraming e (G.bandU L p e i))
        (outward (G.bandColour L p X dir up col e i).2) (G.bandColour L p X dir up col e i).1)
    {κ : E → Type*} [∀ e, Fintype (κ e)] (col' : ∀ e, κ e → C)
    (atTail : ∀ e (x : κ e), obj (listRow (List.ofFn (G.bandColour L p X dir up col e))) ⟶
      obj (FreeMonoidalCategory.of (col' e x, up e)))
    (atHead : ∀ e (x : κ e), obj (listRow (List.ofFn fun j =>
        ((G.bandColour L p X dir up col e j.rev).1, 
          !(G.bandColour L p X dir up col e j.rev).2))) ⟶
      obj (FreeMonoidalCategory.of (col' e x, !up e)))
    (cap : ∀ e (x : κ e), TangleB.RibbonCat.signedObj (col' e x, up e) ⊗
      TangleB.RibbonCat.signedObj (col' e x, !up e) ⟶ 𝟙_ C)
    (hcap : ∀ e x, ∃ ha : (col' e x, up e) = (col' e x, !(!up e)),
      (eqToHom (congrArg TangleB.RibbonCat.signedObj ha) ▷
          TangleB.RibbonCat.signedObj (col' e x, !up e)) ≫
        (letterPairing θ (col' e x, !up e)).evaluation' = cap e x)
    (hΞ₀ : ∀ e, (Ξ₀ e).presentedVal hθ (isCentred_boundary _) (isCentred_boundary _) =
      (rowEval _).hom ≫
        (∑ x, (((atTail e x ≫ eqToHom (signedObj_eq (col' e x, up e)).symm) ⊗ₘ
          (atHead e x ≫ eqToHom (signedObj_eq (col' e x, !up e)).symm)) ≫ cap e x :
          obj (bandRow (G.bandColour L p X dir up col e)) ⟶
            obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))) ≫
          (rowEval _).inv)
    {W : Set (ℝ × ℝ × ℝ)} {T' : InManifold C spaceManifoldOrientation}
    (hT' : IsSpaceShape W T'
      (unionShape (G.stateShape hΓ up col φ) (G.movedRing L X dir p 1))) :
    f T' = ∑ k : ∀ e, κ e, f (G.couponGraph hΓ isSpaceChart_id (subset_univ _) up
      (fun e => col' e (k e)) fun v =>
        ((φ₀ v ≫ (rowTransport (ThickGraph.ends_topRow_eq_windows
            (line := fun e j => (G.lineAt L p e j).1)
            (fun i => ⟨(G.lineAt L p _).symm ⟨i, rfl⟩, by rw [Equiv.apply_symm_apply]⟩)
            (fun e j => (G.lineAt L p e j).2) (fun e => ThickGraph.strictAnti_bandU e)
            (fun _ _ => rfl))).hom) ≫
          G.windowEnds (G.bandColour L p X dir up col) up (fun e => col' e (k e))
            (G.endMap (G.bandColour L p X dir up col) up (fun e => col' e (k e))
              (fun e => atTail e (k e)) (fun e => atHead e (k e))) v) ≫
        eqToHom (G.obj_vertexRow up (fun e => col' e (k e)) v)) := by
  classical
  obtain ⟨Q, hQc, hQ⟩ := ThickGraph.exists_contentBoxes (V := V)
  choose lo hi hlo hhi h0 hlo1 hhi1 hu using fun e => ThickGraph.exists_bandBounds (hBd e)
  have hlineU : ∀ i, G.lineU L p i ∈ Ioo (lo (lineEdge L p i)) (hi (lineEdge L p i)) :=
    fun i => by
    have h := hu (lineEdge L p i) ((G.lineAt L p _).symm ⟨i, rfl⟩)
    simpa [ThickGraph.bandU] using h
  -- the fused diagrams
  choose Ξ hΞfig hΞ using fun (k : ∀ e, κ e) e =>
    (Bd e).exists_fusedDiagram G hθ (hBd e) (G.bandColour L p X dir up col e) (hlo e) (hhi e)
      (h0 e) (hu e) e
      (atTail e (k e) ≫ eqToHom (signedObj_eq (col' e (k e), up e)).symm)
      (atHead e (k e) ≫ eqToHom (signedObj_eq (col' e (k e), !up e)).symm)
      (cap e (k e)) (hcap e (k e))
  -- the coupons of the stacks
  choose Λ₁ hΛ₁fig hΛ₁val using fun v =>
    exists_couponDiagram_unit hθ (φ₀ v) (isCentred_boundary _) (isCentred_boundary _)
  let ends := fun k : ∀ e, κ e => G.endMap (G.bandColour L p X dir up col) up
    (fun e => col' e (k e)) (fun e => atTail e (k e)) (fun e => atHead e (k e))
  -- the contents
  choose Λ hΛval hΛfig using fun (k : ∀ e, κ e) v =>
    G.exists_contentCoupon (G.bandColour L p X dir up col) up (fun e => col' e (k e))
      (line := fun e j => (G.lineAt L p e j).1)
      (fun i => ⟨(G.lineAt L p _).symm ⟨i, rfl⟩, by rw [Equiv.apply_symm_apply]⟩)
      (fun e j => (G.lineAt L p e j).2) (fun e => ThickGraph.strictAnti_bandU e)
      (K := K v) (fun _ _ => rfl) (hKtop v) hθ (by rw [hK]; exact htop') hlo1 hhi1 hlineU (hQc v)
      (φ₀ v)
      (ends k)
  refine hf.map_movedRing_eq_sum_couponGraph hθ hU hΓ L p X dir up col φ htop hK hKtop hBd
    (isCentred_boundary _) (fun v => (λ_ (𝟙_ C)).hom ≫ φ₀ v) Λ₀ Λ₁
    (fun _ => isCentred_boundary _) hΛ₀ hΛ₁val hfig₀ (fun _ => isCentred_boundary _)
    (isCentred_boundary _) _ Ξ₀ hΞ₀ hΞ₀fig _ (fun _ => rfl) col' lo hi
    (fun k d => Arrow.mk ((rowIso _).hom ≫ ends k d ≫ (rowIso _).inv))
    Ξ (fun k e => hΞ k e _ _) ?_ hQ _ Λ (fun _ _ => isCentred_boundary _) ?_ ?_ hT'
  · intro k e
    refine (hΞfig k e).trans ?_
    have key : ∀ {A A' B B' : C} (h : A = A') (g : A' ⟶ B) (h' : B = B'),
        Arrow.mk (eqToHom h ≫ g ≫ eqToHom h') = Arrow.mk g := by
      rintro A A' B B' rfl g rfl
      simp
    have hsq : ∀ (Y : FreeMonoidalCategory (C × Bool)) (p : C × Bool)
        (g : obj Y ⟶ obj (FreeMonoidalCategory.of p)),
        Arrow.mk ((rowEval Y).hom ≫ g ≫ eqToHom (signedObj_eq p).symm) =
          Arrow.mk ((rowIso Y).hom ≫ g ≫ (rowIso (FreeMonoidalCategory.of p)).inv) :=
        fun Y p g => by
      refine Eq.trans ?_ ((key (congrArg tensorList (map_ptObj_pointList_boundary Y))
        ((rowIso Y).hom ≫ g) (signedObj_eq p).symm).trans
          (congrArg Arrow.mk (congrArg (CategoryStruct.comp _) (Category.comp_id g).symm)))
      simp only [rowEval, Iso.trans_hom, eqToIso.hom, Category.assoc]
    rw [fusedBandFigure, hsq, hsq, ThickGraph.arrow_endMap, ThickGraph.arrow_endMap]
    rfl
  · intro k v
    refine (hΛval k v).trans (congrArg (fun g => CategoryStruct.comp (rowEval _).hom
      (CategoryStruct.comp g (rowEval _).inv)) ?_)
    exact ((Category.assoc _ _ _).trans ((congrArg (CategoryStruct.comp _)
      (eqToHom_trans _ _)).trans
      (Category.comp_id _))).symm
  · intro k v
    refine (hΛfig k v).trans ?_
    rw [hK, hΛ₁fig]

section Choices

open FusionTheory LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} [DecidableEq P]
  [Limits.HasFiniteBiproducts C] {B : T.Braiding} {S : M → C} {σ : Splittings B θ S}
  (ν : σ.Vacuum) (pe : ∀ q, (realFunctor T S).obj (pointObj T q) ≅ pointColour S q)
  {b : {dir : E → D // Γ.IsBranching dir}} {c : (x : E ⊕ V) → T.SiteBasis Γ x}

/-- **The moved loop beside a state resolved into the choices on the edges.** With the values
`φ₀` of the stacks an invariant takes on the graph the sum over the choices of junctions on the
edges of the graphs of coupons whose coupons are `φ₀` followed by the junctions at the legs. -/
theorem IsRegionInvariant.map_movedRing_eq_sum_choices (hf : IsRegionInvariant ℂ θ U f)
    (hθ : TensorCat.IsRibbon θ) {G : ThickGraph Γ} (hU : G.core ⊆ U) (hΓ : Γ.IsTrivalent)
    {L : PlaquetteCurves Γ P} {p : P} {s : M} (htail : G.tail = b.1)
    {φ : ∀ v, 𝟙_ C ⟶ G.coupColour (G.alongBranching b.1)
      (fun e => S (T.dartLabel Γ c (b.1 e))) v}
    {K : V → StackProfile} {top : ℝ}
    (htop : top ∈ Ioo (1 : ℝ) (147 / 128)) (htop' : top ≤ 37 / 32)
    (hK : ∀ v, (K v).upright 1 = top)
    (hKtop : ∀ (v : V) (i : TopLabel L p v),
      (K v).across (G.topPlace L p v i) = G.topPosition i.1)
    (φ₀ : ∀ v, 𝟙_ C ⟶ obj (G.topRow L p v (S s) true (G.alongBranching b.1)
      fun e => S (T.dartLabel Γ c (b.1 e))))
    (hφ₀ : ∀ v, ∃ Λ₀ : Diagram
      (boundary (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit :
        FreeMonoidalCategory (C × Bool)))
      (boundary (G.topRow L p v (S s) true (G.alongBranching b.1)
        fun e => S (T.dartLabel Γ c (b.1 e)))),
      Λ₀.figure.map ((K v).stackBox G v) =
          G.lowLayer L p (S s) true (G.alongBranching b.1)
              (fun e => S (T.dartLabel Γ c (b.1 e))) φ v ⊔
            G.crossLayer L p (S s) true (G.alongBranching b.1)
              (fun e => S (T.dartLabel Γ c (b.1 e))) v ⊔
            G.topLayer L top p (S s) true (G.alongBranching b.1)
              (fun e => S (T.dartLabel Γ c (b.1 e))) v ∧
        Λ₀.presentedVal hθ (isCentred_boundary _) (isCentred_boundary _) =
          (rowEval _).hom ≫ ((λ_ (𝟙_ C)).hom ≫ φ₀ v) ≫ (rowEval _).inv)
    {W : Set (ℝ × ℝ × ℝ)} {T' : InManifold C spaceManifoldOrientation}
    (hT' : IsSpaceShape W T'
      (unionShape (G.stateShape hΓ (G.alongBranching b.1)
        (fun e => S (T.dartLabel Γ c (b.1 e))) φ) (G.movedRing L (S s) true p 1))) :
    f T' = ∑ k : ∀ e, EdgeChoice b
        (Modular.netBundle L (fun q => decide (q = p)) b.1 T fun _ => s) c e,
      f (G.couponGraph hΓ isSpaceChart_id (subset_univ _) (G.alongBranching b.1)
        (fun e => S (k e).1) fun v =>
        ((φ₀ v ≫ (rowTransport (ThickGraph.ends_topRow_eq_windows
            (line := fun e j => (G.lineAt L p e j).1)
            (fun i => ⟨(G.lineAt L p _).symm ⟨i, rfl⟩, by rw [Equiv.apply_symm_apply]⟩)
            (fun e j => (G.lineAt L p e j).2) (fun e => ThickGraph.strictAnti_bandU e)
            (fun _ _ => rfl))).hom) ≫
          G.windowEnds (G.bandColour L p (S s) true (G.alongBranching b.1)
              fun e => S (T.dartLabel Γ c (b.1 e)))
            (G.alongBranching b.1) (fun e => S (k e).1)
            (G.endMap _ (G.alongBranching b.1) (fun e => S (k e).1)
              (G.choiceTail S L p s htail ν pe k) (G.choiceHead S L p s htail ν pe k)) v) ≫
        eqToHom (G.obj_vertexRow (G.alongBranching b.1) (fun e => S (k e).1) v)) := by
  classical
  obtain ⟨Bd, hBd⟩ := ThickGraph.exists_bendProfiles (G := G) (L := L) (p := p)
  choose Λ₀ hfig₀ hΛ₀ using hφ₀
  choose Ξ₀ hΞ₀fig hΞ₀ using fun e =>
    G.exists_bandCaps S L p s htail ν pe (c := c) hθ (hBd e)
  exact hf.map_movedRing_eq_sum_windowEnds hθ hU hΓ (X := S s) (dir := true)
    (up := G.alongBranching b.1) (col := fun e => S (T.dartLabel Γ c (b.1 e))) (φ := φ)
    htop htop' hK hKtop hBd φ₀ Λ₀ hΛ₀ hfig₀
    Ξ₀ hΞ₀fig (κ := fun e => EdgeChoice b
      (Modular.netBundle L (fun q => decide (q = p)) b.1 T fun _ => s) c e) (fun e x => S x.1)
    _ _ _ (fun e x => twistedEvaluation_eq_evaluation θ (S x.1)
      (G.alongBranching_eq_true htail e))
    (fun e => hΞ₀ e _ _) hT'

end Choices

end LatticeConjectures.Skein
