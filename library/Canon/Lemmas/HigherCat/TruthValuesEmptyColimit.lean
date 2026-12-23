import Canon.Lemmas.HigherCat.AlgRowsTruncation
import Canon.Lemmas.HigherCat.DeltaPowerLift
import Canon.Lemmas.HigherCat.RowPresentationObjects
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.ElementsSymmetry
import Canon.Lemmas.InfinityCat.EmptyColimit
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.TensorColimitsComm

/-!
# The truth values are not compatible with empty colimits

A symmetric monoidal infinity-category that presents the truth values with disjunction, as a
`Γ`-object with discrete levels, has its objects classified by truth values, monotonically in
the edges and compatibly with the tensor product.  So the tensor product with a true object
does not carry an initial object to one: its value is true, and has no edge to a false object.

## Main results

* `HigherCat.not_isCompatibleWithColimitsOfShape_of_isRowPresentation_truthValues`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.PropFam

namespace HigherCat

namespace TruthValuesEmptyColimit

variable {V S : SSet.{u}} (q : V ⟶ S)

/-- There is an edge of the fibre over `s` from `a` to `b`. -/
def HasEdgeOver (s : S _⦋0⦌) (a b : V _⦋0⦌) : Prop :=
  ∃ e : V _⦋1⦌, V.δ 1 e = a ∧ V.δ 0 e = b ∧ q.app _ e = S.σ 0 s

variable {q}

theorem HasEdgeOver.trans (hq : InnerFibration q) {s : S _⦋0⦌} {a b c : V _⦋0⦌}
    (h : HasEdgeOver q s a b) (h' : HasEdgeOver q s b c) : HasEdgeOver q s a c := by
  obtain ⟨e, rfl, rfl, he⟩ := h
  obtain ⟨e', he'₁, rfl, he'⟩ := h'
  obtain ⟨σ, h₂, h₀, hσ⟩ := exists_two_simplex_of_innerFibration hq e e' he'₁.symm
    (S.σ 0 (S.σ 0 s))
    ((δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans
      ((congrArg (S.σ 0) (δ_comp_σ_succ_apply (i := 0) s)).trans he.symm))
    ((δ_comp_σ_self_apply (i := 0) _).trans he'.symm)
  refine ⟨V.δ 1 σ, ?_, ?_, ?_⟩
  · rw [← h₂]
    exact (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl σ).symm
  · rw [← h₀]
    exact (δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).symm
  · rw [δ_naturality_apply, hσ]
    exact δ_comp_σ_succ_apply (i := 0) _

/-- CoCartesian edges over one edge carry an edge of the fibre over its source to an edge of
the fibre over its target. -/
theorem HasEdgeOver.push (hq : InnerFibration q) {s : S _⦋0⦌} {a b : V _⦋0⦌}
    (h : HasEdgeOver q s a b) (φ : S _⦋1⦌) (hφ : S.δ 1 φ = s) {d d' : V _⦋1⦌}
    (hd : IsCoCartesianEdge q d) (hd₁ : V.δ 1 d = a) (hdφ : q.app _ d = φ)
    (hd' : V.δ 1 d' = b) (hd'φ : q.app _ d' = φ) :
    HasEdgeOver q (S.δ 0 φ) (V.δ 0 d) (V.δ 0 d') := by
  obtain ⟨e, he₁, he₀, he⟩ := h
  obtain ⟨u, h₁, h₀, hu⟩ := hd.exists_edge_of_comp hq e d' (he₁.trans hd₁.symm)
    (he₀.trans hd'.symm) (S.σ 0 φ)
    ((δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans
      ((congrArg (S.σ 0) hφ).trans he.symm))
    ((δ_comp_σ_self_apply (i := 0) _).trans hd'φ.symm)
    ((δ_comp_σ_succ_apply (i := 0) _).trans hdφ.symm)
  exact ⟨u, h₁, h₀, hu.trans (congrArg (fun g => S.σ 0 (S.δ 0 g)) hdφ)⟩

/-- An edge of the fibre over `s`. -/
theorem hasEdgeOver_of_edge {s : S _⦋0⦌} {a b : (fibre q s : SSet.{u}) _⦋0⦌} (e : Edge a b) :
    HasEdgeOver q s a.1 b.1 := by
  refine ⟨e.edge.1, congrArg Subtype.val e.src_eq, congrArg Subtype.val e.tgt_eq, ?_⟩
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 e.edge.2
  obtain rfl : f = SimplexCategory.σ 0 := SimplexCategory.isTerminalZero.hom_ext _ _
  exact hf.symm

/-- Naturally equivalent maps into a fibre have edges between their values in both
directions. -/
theorem hasEdgeOver_of_areNaturallyEquivalent {Z : SSet.{u}} {s : S _⦋0⦌}
    {f g : Z ⟶ (fibre q s : SSet.{u})} (h : AreNaturallyEquivalent f g) (z : Z _⦋0⦌) :
    HasEdgeOver q s (f.app _ z).1 (g.app _ z).1 ∧
      HasEdgeOver q s (g.app _ z).1 (f.app _ z).1 := by
  obtain ⟨H, rfl, rfl, hinv⟩ := h
  obtain ⟨g', -, -, -⟩ := hinv z
  have h₁ := δ_one_component H z
  have h₀ := δ_zero_component H z
  rw [← h₁, ← h₀]
  exact ⟨hasEdgeOver_of_edge (Edge.mk' _), hasEdgeOver_of_edge g'⟩

/-- In a symmetric monoidal infinity-category there is a tensor product with a fixed object
on the right. -/
theorem exists_tensorWith {W : SSet.{u}} (p : W ⟶ NFin.{u}) [InfinityCat.IsSymmetricMonoidal p]
    (a : (underlying p : SSet.{u}) _⦋0⦌) :
    ∃ G, IsCompatibleWithColimitsOfShape.IsTensorFunctor p (NFin.rho 2) (NFin.fold 2) (0 : Fin 2)
      (fun _ => a) G := by
  obtain ⟨F, hF, -, -, E, -, hE⟩ := InfinityCat.IsSymmetricMonoidal.segal (p := p) 2
  obtain ⟨T, hT⟩ := (InfinityCat.IsSymmetricMonoidal.isCoCartesianFibration
    (p := p)).exists_isAssociatedFunctor (NFin.fold 2)
  let M : (underlying p : SSet.{u}) ⟶
      ∏ᶜ fun _ : Fin 2 => (fibre p (NFin.pt 1) : SSet.{u}) :=
    Limits.Pi.lift fun j => if j = 0 then 𝟙 _ else SSet.const a
  have key : ∀ j, AreNaturallyEquivalent ((M ≫ E) ≫ F j) (M ≫ Limits.Pi.π _ j) := fun j => by
    simpa [Category.assoc] using (hE.comp_left M).comp_right (Limits.Pi.π _ j)
  exact ⟨(M ≫ E) ≫ T, F, T, M ≫ E, hF, hT, rfl, by simpa [M] using key 0,
    fun j => by simpa [M, j.2] using key j.1⟩

section Power

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- The objects of the power lie over the base vertex at the identity. -/
theorem app_deltaPowerEval (k : SegalGamma) (P : (deltaPower q 0 k : SSet.{u}) _⦋0⦌) :
    q.app _ ((deltaPowerEval k (p' := q)).app _ P) =
      (gammaBaseMap k).app _ (underInitVertex.{u} k) := by
  rw [deltaPowerEval_app_vertex]
  exact congrArg (fun φ : gammaUnder.{u}.obj (op k) ⟶ NFin.{u} => φ.app _ (underInitVertex.{u} k))
    (deltaPowerSection_comp P)

/-- An edge of the power gives an edge between the values at the identity. -/
theorem hasEdgeOver_deltaPowerEval (k : SegalGamma) (e : (deltaPower q 0 k : SSet.{u}) _⦋1⦌) :
    HasEdgeOver q ((gammaBaseMap k).app _ (underInitVertex.{u} k))
      ((deltaPowerEval k (p' := q)).app _ ((deltaPower q 0 k : SSet.{u}).δ 1 e))
      ((deltaPowerEval k (p' := q)).app _ ((deltaPower q 0 k : SSet.{u}).δ 0 e)) :=
  ⟨(deltaPowerEval k (p' := q)).app _ e, (δ_naturality_apply _ _ _).symm,
    (δ_naturality_apply _ _ _).symm,
    (congrArg (fun φ => φ.app _ e) (deltaPowerEval_comp k q)).trans
      (Eq.trans (SSet.const_app_edge _ e) (congrArg (fun v : NFin.{u} _⦋0⦌ => NFin.{u}.σ 0 v)
        (show nerveVertex ((gammaBaseFunctor.{u} k).obj (underInit.{u} k)) =
            (gammaBaseMap.{u} k).app _ (underInitVertex.{u} k) from
          (nerveMap_app_mk₀ (gammaBaseFunctor k) (underInit k)).symm)))⟩

/-- Every object over the identity has edges to and from the value of an object of the power at
which the degenerate edge is coCartesian. -/
theorem exists_deltaPower_hasEdgeOver (hq : IsCoCartesianFibration q) (k : SegalGamma)
    [IsDeltaMonoidal 0 (deltaPower.proj q 0 k)] (z : V _⦋0⦌) {s : NFin.{u} _⦋0⦌}
    (hs : (gammaBaseMap k).app _ (underInitVertex.{u} k) = s) (hz : q.app _ z = s) :
    ∃ P : (deltaPower q 0 k : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge (deltaPower.proj q 0 k) ((deltaPower q 0 k : SSet.{u}).σ 0 P) ∧
        HasEdgeOver q s z ((deltaPowerEval k (p' := q)).app _ P) ∧
          HasEdgeOver q s ((deltaPowerEval k (p' := q)).app _ P) z := by
  subst hs
  obtain ⟨P₀, d, hd₁, hd₀, hdq, hd⟩ := exists_vertex_deltaPower_zero hq z hz
  let s := (gammaBaseMap k).app _ (underInitVertex.{u} k)
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hd.exists_two_simplex (V.σ 0 z)
    ((δ_comp_σ_succ_apply (i := 0) z).trans hd₁.symm) (NFin.{u}.σ 0 (NFin.{u}.σ 0 s))
    ((δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans
      ((congrArg (NFin.{u}.σ 0) ((δ_comp_σ_succ_apply (i := 0) s).trans hz.symm)).trans
        hdq.symm))
    ((δ_comp_σ_succ_apply (i := 0) _).trans
      ((congrArg (NFin.{u}.σ 0) hz.symm).trans (σ_naturality_apply q 0 z).symm))
  have h₁ : HasEdgeOver q s z ((deltaPowerEval k (p' := q)).app _ P₀) :=
    ⟨d, hd₁, hd₀, hdq.trans (congrArg _ hz)⟩
  have h₂ : HasEdgeOver q s ((deltaPowerEval k (p' := q)).app _ P₀) z := by
    refine ⟨V.δ 0 σ, ?_, ?_, ?_⟩
    · rw [← hd₀, ← hσ₂]
      exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) σ).symm
    · exact (δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).trans
        ((congrArg (V.δ 0) hσ₁).trans (δ_comp_σ_self_apply (i := 0) z))
    · rw [δ_naturality_apply, hσ]
      exact δ_comp_σ_self_apply (i := 0) _
  obtain ⟨P, e, g, he₁, he₀, hg₁, hg₀, hP⟩ := exists_isCoCartesianEdge_σ_zero
    (IsDeltaMonoidal.isCoCartesianFibration (n := 0) (p := deltaPower.proj q 0 k)) P₀
  refine ⟨P, hP, h₁.trans hq.1 ?_, HasEdgeOver.trans hq.1 ?_ h₂⟩
  · have h := hasEdgeOver_deltaPowerEval (q := q) k e
    rwa [he₁, he₀] at h
  · have h := hasEdgeOver_deltaPowerEval (q := q) k g
    rwa [hg₁, hg₀] at h

/-- The chain of an object determines it. -/
theorem gammaChainMap_injective (k : SegalGamma) :
    Function.Injective fun P : (deltaPower q 0 k : SSet.{u}) _⦋0⦌ =>
      (((gammaChainMap q).app k).app (op (zeroIndex (0 + 1)))).app (op ⦋0⦌) P := by
  intro P P' h
  dsimp only at h
  rw [gammaChainMap_app_app, gammaChainMap_app_app] at h
  have := mono_algAmbient_map_app (deltaPower q 0 k).ι (op (zeroIndex (0 + 1)))
  exact (algChainVertex_bijective _ _).1
    ((mono_iff_injective _).1 (((NatTrans.mono_iff_mono_app _).1 this) (op ⦋0⦌)) h)

end Power

/-- An edge of a power of the truth values goes from a family to one that it implies. -/
theorem imp_of_edge (k : SegalGamma) (e : (deltaPower proj.{u} 0 k : SSet.{u}) _⦋1⦌) (b)
    (h : deltaPowerVertexEquiv k ((deltaPower proj.{u} 0 k : SSet.{u}).δ 1 e) b) :
    deltaPowerVertexEquiv k ((deltaPower proj.{u} 0 k : SSet.{u}).δ 0 e) b := by
  rw [deltaPowerVertexEquiv_apply] at h ⊢
  rw [δ_naturality_apply] at h ⊢
  obtain ⟨a, ha, h⟩ := h
  exact ⟨a, ha, (((ofDeltaPower k isPullback_id_proj).app _ e :
    ComposableArrows (Fibre.{u} (gammaCard k (𝟭 FinPtd.{u}))) 1).hom).down a h⟩

/-- The base edge of the second Segal morphism is the edge of `ρ²`. -/
theorem gammaBaseMap_segalMorphism :
    (gammaBaseMap.{u} (2 : ℕ)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (underInitHom (2 : ℕ)
          (Under.mk (FinPtd.ofGamma.{u}.map (SegalGamma.segalMorphism 2 1)))) :
          (nerve (Under (FinPtd.ofGamma.{u}.obj (2 : ℕ)))) _⦋1⦌) = (NFin.rho.{u} 2 1).edge := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  funext a
  fin_cases a <;> rfl

/-- The map of `Γ` that sends both points of `⟨2⟩` to the point of `⟨1⟩`. -/
def foldTwoGamma : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun j => (if j.val = 0 then 0 else 1 : Fin _)
      map_point := rfl }

/-- The base edge of the map sending both points to one is the fold edge. -/
theorem gammaBaseMap_foldTwoGamma :
    (gammaBaseMap.{u} (2 : ℕ)).app (op ⦋1⦌)
        (ComposableArrows.mk₁
          (underInitHom (2 : ℕ) (Under.mk (FinPtd.ofGamma.{u}.map foldTwoGamma))) :
          (nerve (Under (FinPtd.ofGamma.{u}.obj (2 : ℕ)))) _⦋1⦌) = (NFin.fold.{u} 2).edge := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  funext a
  fin_cases a <;> rfl

end TruthValuesEmptyColimit

open TruthValuesEmptyColimit

/-- A row that presents the truth values with disjunction is not compatible with the colimit
of the empty diagram: the tensor product with the true proposition does not preserve it. -/
theorem not_isCompatibleWithColimitsOfShape_of_isRowPresentation_truthValues {V : SSet.{u}}
    {q : V ⟶ NFin.{u}}
    (h : IsRowPresentation (m := 0) (constRows 0 q)
      (deltaPowerFunctor proj.{u} 0 ⋙ discreteSpace))
    (K : SSet.{u}) [IsEmpty (K _⦋0⦌)] :
    ¬ IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u}) q := by
  intro hK
  obtain ⟨hq, Y, B, i, j, hY, hw⟩ := h
  have : InfinityCat.IsSymmetricMonoidal q := hq (op (zeroIndex 0))
  have hqc := InfinityCat.IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  obtain ⟨ι, hι⟩ := (isAlgRows_constRows_zero_iff q 0 Y).1 hY
  -- a false and a true object
  obtain ⟨cF, hcF⟩ : ∃ c, ∀ b, ¬ deltaPowerVertexEquiv (1 : ℕ) c b :=
    ⟨(deltaPowerVertexEquiv (1 : ℕ)).symm fun _ => False, fun b => by simp⟩
  obtain ⟨cT, hcT⟩ : ∃ c, ∀ b, deltaPowerVertexEquiv (1 : ℕ) c b :=
    ⟨(deltaPowerVertexEquiv (1 : ℕ)).symm fun _ => True, fun b => by simp⟩
  obtain ⟨h1m, PF, hPF, hF⟩ := exists_isClassOf_right hι hw (1 : ℕ) cF
  obtain ⟨-, PT, hPT, hT⟩ := exists_isClassOf_right hι hw (1 : ℕ) cT
  obtain ⟨h2m, -⟩ := exists_isClassOf_right hι hw (2 : ℕ)
    ((deltaPowerVertexEquiv (2 : ℕ)).symm fun _ => False)
  have hb₁ : (gammaBaseMap.{u} (1 : ℕ)).app _ (underInitVertex.{u} (1 : ℕ)) =
      NFin.pt 1 := ComposableArrows.ext₀ rfl
  have hb₂ : (gammaBaseMap.{u} (2 : ℕ)).app _ (underInitVertex.{u} (2 : ℕ)) = NFin.pt 2 :=
    ComposableArrows.ext₀ rfl
  -- the value at the identity, as an object of the underlying infinity-category
  let pt₁ : (deltaPower q 0 (1 : ℕ) : SSet.{u}) _⦋0⦌ → (underlying q : SSet.{u}) _⦋0⦌ := fun P =>
    ⟨(deltaPowerEval (1 : ℕ) (p' := q)).app _ P,
      (vertex_mem_fibre_iff q _ _).2 ((app_deltaPowerEval _ P).trans hb₁)⟩
  -- classes are monotone
  have mono : ∀ {P P' : (deltaPower q 0 (1 : ℕ) : SSet.{u}) _⦋0⦌} {c c'},
      IsClassOf ι i j (1 : ℕ) P c → IsClassOf ι i j (1 : ℕ) P' c' →
      IsCoCartesianEdge (deltaPower.proj q 0 (1 : ℕ))
        ((deltaPower q 0 (1 : ℕ) : SSet.{u}).σ 0 P) →
      IsCoCartesianEdge (deltaPower.proj q 0 (1 : ℕ))
        ((deltaPower q 0 (1 : ℕ) : SSet.{u}).σ 0 P') →
      HasEdgeOver q (NFin.pt 1) (pt₁ P).1 (pt₁ P').1 →
      ∀ b, deltaPowerVertexEquiv (1 : ℕ) c b → deltaPowerVertexEquiv (1 : ℕ) c' b := by
    intro P P' c c' hc hc' hP hP' ⟨g, hg₁, hg₀, hg⟩ b hb
    obtain ⟨e, he₁, he₀⟩ := exists_edge_deltaPower_zero hqc P P' g hg₁ hg₀
      (hg.trans (congrArg _ hb₁.symm))
    obtain ⟨a, ha₁, ha₀⟩ := hc.exists_edge hι hw hc' hP hP' e he₁ he₀
    rw [← ha₁] at hb
    rw [← ha₀]
    exact imp_of_edge _ a b hb
  -- the initial object and the tensor product with the true object
  rw [InfinityCat.isCompatibleWithColimitsOfShape_id_iff] at hK
  obtain ⟨hcol, hten⟩ := hK
  obtain ⟨G, hG⟩ := exists_tensorWith q (pt₁ PT)
  have hKe : ∀ Δ : SimplexCategoryᵒᵖ, IsEmpty (K.obj Δ) := fun Δ =>
    ⟨fun x => IsEmpty.false (K.map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op x)⟩
  let p₀ : K ⟶ (underlying q : SSet.{u}) :=
    { app := fun Δ => ↾fun x => ((hKe Δ).false x).elim
      naturality := fun Δ _ _ => by ext x; exact ((hKe Δ).false x).elim }
  obtain ⟨h₀, x, -, hx⟩ := hcol p₀
  obtain ⟨eF⟩ := (hten 2 0 _ G hG h₀ x hx).nonempty_edge_of_isEmpty (pt₁ PF)
  obtain ⟨F, T, L, hFa, hTa, rfl, -, hV⟩ := hG
  let w := L.app _ x
  obtain ⟨P, hP, hwP, hPw⟩ := exists_deltaPower_hasEdgeOver (q := q) hqc (2 : ℕ) w.1 hb₂
    ((vertex_mem_fibre_iff q _ _).1 w.2)
  obtain ⟨c, hc⟩ := exists_isClassOf_left hι hw (2 : ℕ) P hP
  -- the class of an image of `P`
  have himg : ∀ f : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ),
      IsCoCartesianEdge (deltaPower.proj q 0 (1 : ℕ))
          ((deltaPower q 0 (1 : ℕ) : SSet.{u}).σ 0 ((deltaPowerMap q 0 f).app _ P)) := fun f => by
    obtain ⟨y, hy, -⟩ := hc.map f
    obtain ⟨-, P', hP', hy'⟩ := exists_eq_gammaChainMap hι (1 : ℕ) y
    exact gammaChainMap_injective _ (hy.symm.trans hy') ▸ hP'
  -- the true object is below the second coordinate
  have hrho : deltaPowerVertexEquiv (2 : ℕ) c (1 : Fin 2) := by
    let f := SegalGamma.segalMorphism 2 1
    obtain ⟨d, hd₁, hd₀, hdq, hd⟩ := exists_edge_deltaPowerEval_deltaPowerMap (q := q) f P
    obtain ⟨d', hd'₁, hd'₀, hd'q, hd'⟩ := (hFa 1).exists_isCoCartesianEdge w
    have h₁ := hwP.push hqc.1 (NFin.rho.{u} 2 1).edge (NFin.rho.{u} 2 1).src_eq hd' hd'₁ hd'q
      hd₁ (hdq.trans gammaBaseMap_segalMorphism)
    rw [(NFin.rho.{u} 2 1).tgt_eq, hd'₀, hd₀] at h₁
    have h₂ := (hasEdgeOver_of_areNaturallyEquivalent (hV ⟨1, by decide⟩) x).2
    rw [const_app_vertex] at h₂
    have hle := mono hT (hc.map f) hPT (himg f) (h₂.trans hqc.1 h₁) (0 : Fin 1) (hcT _)
    change deltaPowerVertexEquiv (1 : ℕ) ((deltaPowerMap proj.{u} 0 f).app _ c) (0 : Fin 1) at hle
    obtain ⟨a, ha, ha'⟩ := (congrFun (deltaPowerVertexEquiv_deltaPowerMap f c) (0 : Fin 1)).mp hle
    fin_cases a
    · exact absurd ha (by decide)
    · exact ha'
  -- the fold is below the false object
  obtain ⟨d, hd₁, hd₀, hdq, hd⟩ :=
    exists_edge_deltaPowerEval_deltaPowerMap (q := q) foldTwoGamma P
  obtain ⟨d', hd'₁, hd'₀, hd'q, hd'⟩ := hTa.exists_isCoCartesianEdge w
  have h₁ := hPw.push hqc.1 (NFin.fold.{u} 2).edge (NFin.fold.{u} 2).src_eq hd hd₁
    (hdq.trans gammaBaseMap_foldTwoGamma) hd'₁ hd'q
  rw [(NFin.fold.{u} 2).tgt_eq, hd'₀, hd₀] at h₁
  have hle := mono (hc.map foldTwoGamma) hF (himg _) hPF
    (h₁.trans hqc.1 (hasEdgeOver_of_edge eF)) (0 : Fin 1)
  refine hcF (0 : Fin 1) (hle ?_)
  change deltaPowerVertexEquiv (1 : ℕ) ((deltaPowerMap proj.{u} 0 foldTwoGamma).app _ c)
    (0 : Fin 1)
  exact (congrFun (deltaPowerVertexEquiv_deltaPowerMap foldTwoGamma c) (0 : Fin 1)).mpr
    ⟨(1 : Fin 2), rfl, hrho⟩

/-- Extending by constant directions and keeping the levels with last entries `0` changes
nothing. -/
theorem comp_extendRows_comp_truncation {a : ℕ} (X : SegalGamma ⥤ NUpleSimplicialSpace.{u} a)
    (m : ℕ) : (X ⋙ extendRows a m) ⋙ NUpleSimplicialSpace.truncation a m = X := by
  have h : ((appendZeroFunctor a m ⋙ takeFunctor a m).op : _ ⥤ _) =
      𝟭 (Fin a → SimplexCategory)ᵒᵖ := by
    rw [appendZeroFunctor_comp_takeFunctor]
    rfl
  exact (congrArg (fun F => X ⋙ (Functor.whiskeringLeft _ _ SSet.{u}).obj F) h).trans rfl

/-- The truth values with disjunction, with only identities in `m` further directions, are not
compatible with colimits indexed by a simplicial set without vertices, although every diagram
of such a shape has a colimit. -/
theorem not_isCompatibleWithColimitsGamma_truthValues_of_isEmpty (K : SSet.{u})
    [IsEmpty (K _⦋0⦌)] (m : ℕ) :
    ¬ IsCompatibleWithColimitsGamma K
      ((deltaPowerFunctor proj.{u} 0 ⋙ discreteSpace) ⋙ extendRows (0 + 1) m) := by
  rintro ⟨𝒱, π, hπ, hK, -⟩
  have h := isRowPresentation_truncation hπ
  rw [comp_extendRows_comp_truncation] at h
  exact not_isCompatibleWithColimitsOfShape_of_isRowPresentation_truthValues h K hK

end HigherCat
