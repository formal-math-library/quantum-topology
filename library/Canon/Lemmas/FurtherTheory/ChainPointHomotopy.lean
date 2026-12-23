/-
Points of chains of cartesian spaces are unique up to homotopy.
-/
import Canon.Lemmas.Bordism.Higher.ChainPoints

/-!
# Points of chains of cartesian spaces are unique up to homotopy

The chains `U_k → ⋯ → U₀` of cartesian spaces carry singular simplices in their first spaces,
compatibly with the simplicial operators and the maps of the chains. Any two such choices are
homotopic: there is a compatible choice that depends moreover on a continuous function on the
simplex and is the first one at the function `0` and the second one at the function `1`.

* `CartesianSpace.exists_chainPoint_forall_homotopic`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat

namespace FurtherTheory

open CartesianSpace

/-- Compatible singular simplices in the first spaces of the chains give every chain a family of
points. -/
noncomputable def chainPoints
    (u : ∀ (k : SimplexCategoryᵒᵖ) (c : (nerve CartesianSpaceᵒᵖ).obj k),
      C(ExtSimplex k.unop.len, ((c : ComposableArrows _ _).obj
        ((𝟙 k.unop : k.unop ⟶ k.unop).toOrderHom 0)).unop.carrier))
    (hu : ∀ (k k' : SimplexCategoryᵒᵖ) (θ : k ⟶ k') (c : (nerve CartesianSpaceᵒᵖ).obj k)
      (s : ExtSimplex k'.unop.len),
      chainMap (c : ComposableArrows _ _) (Fin.zero_le (θ.unop.toOrderHom 0))
        (u k' ((nerve CartesianSpaceᵒᵖ).map θ c) s) = u k c (extSimplexMap θ.unop s))
    {k : SimplexCategoryᵒᵖ} (c : (nerve CartesianSpaceᵒᵖ).obj k) :
    ChainPoints (k := k.unop) c :=
  ⟨fun m θ => u (op m) ((nerve CartesianSpaceᵒᵖ).map θ.op c), fun m l θ ψ =>
    ContinuousMap.ext fun s => by
      exact hu (op m) (op l) ψ.op ((nerve CartesianSpaceᵒᵖ).map θ.op c) s⟩

/-- The family of points restricts along the simplicial operators. -/
theorem chainPoints_map
    (u : ∀ (k : SimplexCategoryᵒᵖ) (c : (nerve CartesianSpaceᵒᵖ).obj k),
      C(ExtSimplex k.unop.len, ((c : ComposableArrows _ _).obj
        ((𝟙 k.unop : k.unop ⟶ k.unop).toOrderHom 0)).unop.carrier))
    (hu : ∀ (k k' : SimplexCategoryᵒᵖ) (θ : k ⟶ k') (c : (nerve CartesianSpaceᵒᵖ).obj k)
      (s : ExtSimplex k'.unop.len),
      chainMap (c : ComposableArrows _ _) (Fin.zero_le (θ.unop.toOrderHom 0))
        (u k' ((nerve CartesianSpaceᵒᵖ).map θ c) s) = u k c (extSimplexMap θ.unop s))
    {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (c : (nerve CartesianSpaceᵒᵖ).obj k) :
    chainPoints u hu ((nerve CartesianSpaceᵒᵖ).map θ c) = (chainPoints u hu c).restrict θ := by
  refine ChainPoints.ext (funext fun m => funext fun ψ => ?_)
  with_unfolding_all rfl

end FurtherTheory

namespace CartesianSpace

open FurtherTheory

/-- The family of points at the chain of a pointed chain. -/
theorem pointsAt_eq {k : SimplexCategoryᵒᵖ} {p : pointedChains.obj k}
    {c : (nerve CartesianSpaceᵒᵖ).obj k} {w : ChainPoints (k := k.unop) c} (h : p = ⟨c, w⟩)
    (h' : p.1 = c) : pointsAt p c h' = w := by
  subst h
  rfl

/-- The chains of cartesian spaces carry singular simplices in their first spaces, compatibly with
the simplicial operators and the maps of the chains, and any two such choices are homotopic: a
compatible choice depending on a continuous function on the simplex joins them. -/
theorem exists_chainPoint_forall_homotopic :
    ∃ u : ∀ (k : ℕ) (c : ComposableArrows CartesianSpaceᵒᵖ k),
        C(ExtSimplex k, (c.obj 0).unop.carrier),
      (∀ (k k' : ℕ) (θ : ⦋k'⦌ ⟶ ⦋k⦌) (c : ComposableArrows CartesianSpaceᵒᵖ k) (s : ExtSimplex k'),
        chainMap c (Fin.zero_le (θ.toOrderHom 0)) (u k' ((nerve CartesianSpaceᵒᵖ).map θ.op c) s) =
          u k c (extSimplexMap θ s)) ∧
      ∀ v : ∀ (k : ℕ) (c : ComposableArrows CartesianSpaceᵒᵖ k),
          C(ExtSimplex k, (c.obj 0).unop.carrier),
        (∀ (k k' : ℕ) (θ : ⦋k'⦌ ⟶ ⦋k⦌) (c : ComposableArrows CartesianSpaceᵒᵖ k)
          (s : ExtSimplex k'),
          chainMap c (Fin.zero_le (θ.toOrderHom 0)) (v k' ((nerve CartesianSpaceᵒᵖ).map θ.op c) s) =
            v k c (extSimplexMap θ s)) →
        ∃ H : ∀ (k : ℕ) (c : ComposableArrows CartesianSpaceᵒᵖ k),
            C(ExtSimplex k, ℝ) → C(ExtSimplex k, (c.obj 0).unop.carrier),
          (∀ (k k' : ℕ) (θ : ⦋k'⦌ ⟶ ⦋k⦌) (c : ComposableArrows CartesianSpaceᵒᵖ k)
            (t : C(ExtSimplex k, ℝ)) (s : ExtSimplex k'),
            chainMap c (Fin.zero_le (θ.toOrderHom 0))
              (H k' ((nerve CartesianSpaceᵒᵖ).map θ.op c) (t.comp (extSimplexMap θ)) s) =
                H k c t (extSimplexMap θ s)) ∧
          ∀ (k : ℕ) (c : ComposableArrows CartesianSpaceᵒᵖ k),
            H k c 0 = u k c ∧ H k c 1 = v k c := by
  classical
  obtain ⟨u, hu⟩ := exists_chainPoint
  refine ⟨fun k c => u (op ⦋k⦌) c, fun k k' θ c s => hu (op ⦋k⦌) (op ⦋k'⦌) θ.op c s, fun w hw => ?_⟩
  let v : ∀ (k : SimplexCategoryᵒᵖ) (c : (nerve CartesianSpaceᵒᵖ).obj k),
      C(ExtSimplex k.unop.len, ((c : ComposableArrows _ _).obj
        ((𝟙 k.unop : k.unop ⟶ k.unop).toOrderHom 0)).unop.carrier) := fun k c => w k.unop.len c
  have hv : ∀ (k k' : SimplexCategoryᵒᵖ) (θ : k ⟶ k') (c : (nerve CartesianSpaceᵒᵖ).obj k)
      (s : ExtSimplex k'.unop.len),
      chainMap (c : ComposableArrows _ _) (Fin.zero_le (θ.unop.toOrderHom 0))
        (v k' ((nerve CartesianSpaceᵒᵖ).map θ c) s) = v k c (extSimplexMap θ.unop s) :=
    fun k k' θ c s => hw k.unop.len k'.unop.len θ.unop c s
  let S : SSet.{0} := ContinuousMap.yonedaPresheaf extSimplexTop ℝ
  let A : (nerve CartesianSpaceᵒᵖ ⊗ S).Subcomplex :=
    { obj k := {p | (show C(ExtSimplex k.unop.len, ℝ) from p.2) = 0 ∨
        (show C(ExtSimplex k.unop.len, ℝ) from p.2) = 1}
      map θ := by
        rintro p (h | h)
        · exact .inl (congrArg (fun t : C(ExtSimplex _, ℝ) => t.comp (extSimplexMap θ.unop)) h)
        · exact .inr (congrArg (fun t : C(ExtSimplex _, ℝ) => t.comp (extSimplexMap θ.unop)) h) }
  let f : A.toSSet ⟶ pointedChains :=
    { app k := ↾fun p => ⟨p.1.1, if (show C(ExtSimplex k.unop.len, ℝ) from p.1.2) = 0 then
        chainPoints u hu p.1.1 else chainPoints v hv p.1.1⟩
      naturality k k' θ := by
        refine ConcreteCategory.hom_ext _ _ fun p => ?_
        refine congrArg (Sigma.mk ((nerve CartesianSpaceᵒᵖ).map θ p.1.1)) ?_
        have h0 : (show C(ExtSimplex k'.unop.len, ℝ) from (A.toSSet.map θ p).1.2) = 0 ↔
            (show C(ExtSimplex k.unop.len, ℝ) from p.1.2) = 0 := by
          refine ⟨fun h => p.2.resolve_right fun h1 => ?_, fun h =>
            congrArg (fun t : C(ExtSimplex _, ℝ) => t.comp (extSimplexMap θ.unop)) h⟩
          have h2 := h.symm.trans
            (congrArg (fun t : C(ExtSimplex _, ℝ) => t.comp (extSimplexMap θ.unop)) h1)
          exact zero_ne_one (DFunLike.congr_fun h2 (ExtSimplex.vertex 0))
        by_cases h : (show C(ExtSimplex k.unop.len, ℝ) from p.1.2) = 0
        · exact (if_pos (h0.2 h)).trans ((chainPoints_map u hu θ p.1.1).trans
            (congrArg (ChainPoints.restrict θ) (if_pos h)).symm)
        · exact (if_neg (h0.not.2 h)).trans ((chainPoints_map v hv θ p.1.1).trans
            (congrArg (ChainPoints.restrict θ) (if_neg h)).symm) }
  have sq : CommSq f A.ι pointedChainsProj (CartesianMonoidalCategory.fst _ S) := ⟨rfl⟩
  have := rlp_pointedChainsProj A.ι (MorphismProperty.monomorphisms.infer_property _)
  have hL : ∀ (k : SimplexCategoryᵒᵖ) (c : (nerve CartesianSpaceᵒᵖ).obj k) (t : S.obj k),
      (sq.lift.app k (c, t)).1 = c := fun k c t => congrArg (fun g => g.app k (c, t)) sq.fac_right
  have hA : ∀ (k : SimplexCategoryᵒᵖ) (x : A.obj k), sq.lift.app k x.1 = f.app k x :=
    fun k x => congrArg (fun g => g.app k x) sq.fac_left
  refine ⟨fun k c t => (pointsAt (sq.lift.app (op ⦋k⦌) (c, t)) c (hL (op ⦋k⦌) c t)).point ⦋k⦌ (𝟙 _),
    fun l l' φ c t s => ?_, fun l c => ⟨?_, ?_⟩⟩
  · let k : SimplexCategoryᵒᵖ := op ⦋l⦌
    let k' : SimplexCategoryᵒᵖ := op ⦋l'⦌
    let θ : k ⟶ k' := φ.op
    have h := pointsAt_restrict θ (sq.lift.app k (c, t))
      (sq.lift.app k' ((nerve CartesianSpaceᵒᵖ).map θ c, S.map θ t))
      (congrArg (fun g => g (c, t)) (sq.lift.naturality θ)).symm c (hL k c t) (hL k' _ _)
    refine Eq.trans ?_ (DFunLike.congr_fun ((pointsAt (sq.lift.app k (c, t)) c
      (hL k c t)).natural k.unop k'.unop (𝟙 k.unop) θ.unop) s)
    refine congrArg (fun y => chainMap (c : ComposableArrows _ _)
      (Fin.zero_le (θ.unop.toOrderHom 0)) y) ?_
    refine (congrArg (fun F : ChainPoints (k := k'.unop) ((nerve CartesianSpaceᵒᵖ).map θ c) =>
      F.point k'.unop (𝟙 _) s) h).trans ?_
    with_unfolding_all rfl
  · refine (congrArg (fun F : ChainPoints (k := ⦋l⦌) c => F.point ⦋l⦌ (𝟙 _))
      (pointsAt_eq ((hA (op ⦋l⦌) ⟨(c, (0 : C(ExtSimplex l, ℝ))), .inl rfl⟩).trans
        (congrArg (Sigma.mk c) (if_pos rfl))) _)).trans ?_
    with_unfolding_all rfl
  · refine (congrArg (fun F : ChainPoints (k := ⦋l⦌) c => F.point ⦋l⦌ (𝟙 _))
      (pointsAt_eq ((hA (op ⦋l⦌) ⟨(c, (1 : C(ExtSimplex l, ℝ))), .inr rfl⟩).trans
        (congrArg (Sigma.mk c) (if_neg fun h =>
          one_ne_zero (DFunLike.congr_fun h (ExtSimplex.vertex 0))))) _)).trans ?_
    with_unfolding_all rfl

end CartesianSpace
