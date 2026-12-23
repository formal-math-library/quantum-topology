import Canon.Lemmas.HigherCat.ClosedCellsLift
import Canon.Lemmas.HigherCat.CoherentNatZero
import Canon.Lemmas.HigherCat.Strictification
import Canon.Lemmas.HigherCat.PathSpace

/-!
# Evaluation out of the cobar resolution

A vertex of the cobar resolution of a diagram `G` at `d` is a family of values of `G` that is
natural only up to the homotopies it carries, and evaluation at the identities is a homotopy
coherent map from the cobar resolution to `G`, whose transpose is the identity. For a functor
`A` out of Segal's category this is a coherent map of `Γ`-objects, and its strict model is the
map from the cobar resolution to the resolution.

An edge `g` of `G(d)` and a function `χ` on the arrows out of `d` with values `0`, `1` that
grows under composition give a vertex of the cobar resolution, with the start of `g` on the
arrows where `χ` is `0`, the end on the others and `g` as the homotopy between them. It is
joined to the image of the end of `g` by a path that is constant over the arrows with `χ = 1`.

## Main definitions and results

* `HigherCat.cobar.evaluation G`, `HigherCat.cobar.transpose_evaluation`.
* `HigherCat.cobar.cutPath χ g`: the path of vertices.
* `HigherCat.symmMonoidalFun.cobarEval A`, `HigherCat.symmMonoidalFun.strictify_cobarEval`.
* `HigherCat.symmMonoidalFun.exists_hasUnitFaces_cobarEval`: for an edge from `b` to a cell
  `a` with unit faces, a cell with unit faces whose value under evaluation is `b` and whose
  closed cell lies in the component of that of `a`.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

variable {D : Type} [SmallCategory D]

/-- The maps of the evaluation of the cobar resolution: on a chain, a family `φ` goes to its
map on that chain at the identity of its start. -/
def cobar.evaluationFamily (G : D ⥤ SSet.{u}) : CoherentFamily (cobar G) G Δ[0] :=
  fun n σ =>
    lift (SSet.const (Y := (corepresented.{u} σ.left ⋙ discrete).obj σ.left)
        (ULift.up (𝟙 σ.left))) (lift (snd _ _ ≫ fst _ _) (fst _ _)) ≫
      coherentNat.universal (corepresented.{u} σ.left ⋙ discrete) G n σ

/-- The maps of the evaluation of the cobar resolution form a coherent family. -/
theorem cobar.evaluationFamily_isCoherent (G : D ⥤ SSet.{u}) :
    (cobar.evaluationFamily G).IsCoherent := by
  intro k n θ σ
  ext q ⟨φ, t, u⟩
  have h := congrArg
    (fun g => g (⟨ULift.up (𝟙 σ.left), t, SSet.stdSimplex.objEquiv.symm (𝟙 q.unop)⟩ :
        ((corepresented.{u} σ.left ⋙ discrete).obj σ.left ⊗ Δ[k] ⊗
          SSet.stdSimplex.obj q.unop).obj q))
    (congrArg (fun g => ConcreteCategory.hom (g.app q)) (φ.2 k n θ σ))
  refine Eq.trans ?_ h
  let a := σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))
  exact congrArg (fun v : σ.left ⟶ σ.obj (θ.toOrderHom 0) =>
    (G.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))))).app q
      ((φ.1 k ((nerve D).map θ.op σ)).app q
        ⟨ULift.up v, t, SSet.stdSimplex.objEquiv.symm (𝟙 q.unop)⟩))
    (show a ≫ 𝟙 _ = 𝟙 _ ≫ a by rw [Category.comp_id, Category.id_comp])

/-- Evaluation at the identities, as a homotopy coherent natural transformation from the cobar
resolution of `G` to `G`. -/
def cobar.evaluation (G : D ⥤ SSet.{u}) : coherentNat (cobar G) G _⦋0⦌ :=
  ⟨cobar.evaluationFamily G, cobar.evaluationFamily_isCoherent G⟩

/-- The transpose of evaluation is the identity. -/
theorem cobar.transpose_evaluation (G : D ⥤ SSet.{u}) :
    cobar.transpose (cobar.evaluation G) = 𝟙 (cobar G) := by
  ext d Δ φ
  refine Subtype.ext (funext fun n => funext fun σ => ?_)
  ext r ⟨p, t, κ⟩
  change (φ.1 n σ).app r ⟨ULift.up (p.down ≫ 𝟙 σ.left), t, _⟩ = (φ.1 n σ).app r ⟨p, t, κ⟩
  rw [Category.comp_id]
  congr 3
  exact (SSet.stdSimplex.map_objEquiv_symm _ _).trans
    ((congrArg SSet.stdSimplex.objEquiv.symm (Category.id_comp _)).trans
      (Equiv.symm_apply_apply _ _))

section Cut

variable {d : D} (χ : ∀ e : D, (d ⟶ e) → Fin 2)
  (hχ : ∀ (e e' : D) (p : d ⟶ e) (q : e ⟶ e'), χ e p ≤ χ e' (p ≫ q)) {G : D ⥤ SSet.{u}}
  (g : Δ[1] ⟶ G.obj d)

/-- For an arrow `p` out of `d` and a chain `σ` starting at its end, the map
`Δ[n] ⊗ Δ[1] ⟶ Δ[1]` that sends a pair of vertices `(i, s)` to the larger of `s` and the value
of `χ` on `p` followed by the chain up to `i`. -/
def cobar.cutMap {n : ℕ} (σ : ComposableArrows D n) (p : d ⟶ σ.left) :
    (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] where
  app m := ↾fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => max
      (χ _ (p ≫ σ.map (homOfLE (Fin.zero_le ((SSet.stdSimplex.objEquiv x.1).toOrderHom i)))))
      ((SSet.stdSimplex.objEquiv x.2).toOrderHom i), fun i j h => by
      have h₁ := (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone h
      refine max_le_max ((hχ _ _ _ (σ.map (homOfLE h₁))).trans (le_of_eq ?_))
        ((SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone h)
      rw [Category.assoc, ← σ.map_comp]
      rfl⟩)
  naturality m m' θ := by
    ext x
    rfl

/-- The family of paths of vertices of the cobar resolution cut by `χ`. -/
def cobar.cutFamily : CoherentFamily (corepresented.{u} d ⋙ discrete) G Δ[1] :=
  fun _ σ => discreteDesc fun p => cobar.cutMap χ hχ σ p.down ≫ g ≫ G.map (p.down ≫ σ.hom)

/-- The family of paths cut by `χ` is coherent. -/
theorem cobar.cutFamily_isCoherent : (cobar.cutFamily χ hχ g).IsCoherent := by
  intro k n θ σ
  ext m ⟨p, t, s⟩
  change (G.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))))).app m
      ((G.map ((p.down ≫ σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) ≫
        ((nerve D).map θ.op σ).hom)).app m (g.app m ((cobar.cutMap χ hχ ((nerve D).map θ.op σ)
          (p.down ≫ σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app m (t, s)))) =
    (G.map (p.down ≫ σ.hom)).app m (g.app m ((cobar.cutMap χ hχ σ p.down).app m
      ((SSet.stdSimplex.map θ).app m t, s)))
  have e₁ : ((p.down ≫ σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) ≫
      ((nerve D).map θ.op σ).hom) ≫
        σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))) = p.down ≫ σ.hom := by
    change ((p.down ≫ σ.map _) ≫ σ.map _) ≫ σ.map _ = p.down ≫ σ.map _
    exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (p.down ≫ ·)
      ((congrArg (σ.map _ ≫ ·) (σ.map_comp _ _).symm).trans (σ.map_comp _ _).symm)))
  have e₂ : (cobar.cutMap χ hχ ((nerve D).map θ.op σ)
      (p.down ≫ σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app m (t, s) =
      (cobar.cutMap χ hχ σ p.down).app m ((SSet.stdSimplex.map θ).app m t, s) := by
    refine congrArg SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.ext _ _ ?_)
    ext i : 2
    refine congrArg (fun c => max c _) ?_
    change χ _ ((p.down ≫ σ.map _) ≫ σ.map _) = χ _ (p.down ≫ σ.map _)
    exact congrArg (χ _) ((Category.assoc _ _ _).trans
      (congrArg (p.down ≫ ·) (σ.map_comp _ _).symm))
  rw [← e₁, e₂]
  exact (congrArg (fun h : G.obj d ⟶ G.obj σ.right => h.app m _) (G.map_comp _ _)).symm

/-- The path of vertices of the cobar resolution at `d` cut by `χ`. -/
def cobar.cutPath : Δ[1] ⟶ (cobar G).obj d :=
  coherentNat.ofFamily (cobar.cutFamily χ hχ g) (cobar.cutFamily_isCoherent χ hχ g)

/-- Along an arrow on which `χ` is `1` the path is constant at the image of the end of `g`. -/
theorem cobar.cutPath_map_of_eq_one {e : D} (f : d ⟶ e) (hf : χ e f = 1) :
    cobar.cutPath χ hχ g ≫ (cobar G).map f =
      SSet.const (((cobar.unit G).app e).app (op ⦋0⦌)
        ((G.map f).app (op ⦋0⦌) (g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)))) := by
  ext m s
  refine Subtype.ext (funext fun n => funext fun σ => ?_)
  ext r ⟨p, t, κ⟩
  have h₁ : ∀ w, (cobar.cutMap χ hχ σ (f ≫ p.down)).app r (t, w) =
      (SSet.const (X := (Δ[0] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app r
        (SSet.stdSimplex.objEquiv.symm (r.unop.const ⦋0⦌ 0)) := fun w => by
    refine congrArg SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.ext _ _ ?_)
    ext i : 2
    change max _ _ = (1 : Fin 2)
    have h := hχ e _ f
      (p.down ≫ σ.map (homOfLE (Fin.zero_le ((SSet.stdSimplex.objEquiv t).toOrderHom i))))
    rw [hf] at h
    refine le_antisymm (Fin.le_last _) (h.trans ?_)
    rw [← Category.assoc]
    exact le_max_left _ _
  change (G.map ((f ≫ p.down) ≫ σ.hom)).app r (g.app r ((cobar.cutMap χ hχ σ (f ≫ p.down)).app r
    (t, _))) = _
  refine (congrArg (fun w => (G.map ((f ≫ p.down) ≫ σ.hom)).app r (g.app r w)) (h₁ _)).trans ?_
  have e₁ : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : Δ[0] ⟶ Δ[1]) ≫ g ≫
      G.map ((f ≫ p.down) ≫ σ.hom) =
      SSet.yonedaEquiv.symm ((G.map f).app (op ⦋0⦌) (g.app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 1))) ≫ G.map (p.down ≫ σ.hom) := by
    rw [SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, ← SSet.const_comp, Category.assoc,
      Category.assoc, ← G.map_comp, Category.assoc]
  exact congrArg (fun h => h.app r (SSet.stdSimplex.objEquiv.symm (r.unop.const ⦋0⦌ 0))) e₁

/-- The end `1` of the path is the image of the end of `g` under the unit. -/
theorem cobar.cutPath_app_one :
    (cobar.cutPath χ hχ g).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) =
      ((cobar.unit G).app d).app (op ⦋0⦌)
        (g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)) := by
  refine Subtype.ext (funext fun n => funext fun σ => ?_)
  ext r ⟨p, t, κ⟩
  have h₁ : (cobar.cutMap χ hχ σ p.down).app r (t,
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app r κ) =
      (SSet.const (X := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app r κ := by
    refine congrArg SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.ext _ _ ?_)
    ext i : 2
    exact le_antisymm (Fin.le_last _) (le_max_right _ _)
  refine (congrArg (fun w => (G.map (p.down ≫ σ.hom)).app r (g.app r w)) h₁).trans ?_
  exact congrArg (fun h => (G.map (p.down ≫ σ.hom)).app r (h.app r κ))
    ((SSet.const_comp _ g).trans (SSet.yonedaEquiv_symm_zero _).symm)

/-- If `χ` is `0` on the identity, the value at the identity of the start of the path is the
start of `g`. -/
theorem cobar.eval_cutPath_app_zero (h₀ : χ d (𝟙 d) = 0) :
    (cobar.eval G d).app (op ⦋0⦌)
        ((cobar.cutPath χ hχ g).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) =
      g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  change (G.map (𝟙 d ≫ 𝟙 d)).app (op ⦋0⦌) (g.app (op ⦋0⦌)
    ((cobar.cutMap χ hχ (ComposableArrows.mk₀ d) (𝟙 d)).app (op ⦋0⦌)
      (_, _))) = _
  rw [Category.comp_id, G.map_id]
  refine congrArg (g.app (op ⦋0⦌)) ?_
  refine congrArg SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.ext _ _ ?_)
  ext i : 2
  change max (χ d (𝟙 d ≫ 𝟙 d)) 0 = 0
  rw [Category.comp_id, h₀]
  rfl

end Cut

/-! ### Functors out of Segal's category -/

open NUpleSimplicialSpace

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- The cobar resolution of the diagram of `A` over the product of `Γ` with the multi-indices,
as a functor out of `Γ`. -/
def symmMonoidalFun.cobarGamma : SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  Functor.curry.obj (cobar (Functor.uncurry.obj A))

/-- The uncurried form of the cobar resolution maps to it by identities. -/
def symmMonoidalFun.cobarGammaUncurry :
    Functor.uncurry.obj (symmMonoidalFun.cobarGamma A) ⟶ cobar (Functor.uncurry.obj A) where
  app _ := 𝟙 _
  naturality d d' f := by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change (cobar (Functor.uncurry.obj A)).map ((f.1, 𝟙 d.2) : d ⟶ (d'.1, d.2)) ≫
        (cobar (Functor.uncurry.obj A)).map ((𝟙 d'.1, f.2) : (d'.1, d.2) ⟶ d') =
      (cobar (Functor.uncurry.obj A)).map f
    rw [← Functor.map_comp]
    congr 1
    exact Prod.ext (Category.comp_id _) (Category.id_comp _)

/-- Evaluation at the identities, a homotopy coherent map of `Γ`-objects from the cobar
resolution of `A` to `A`. -/
def symmMonoidalFun.cobarEval : (symmMonoidalFun (symmMonoidalFun.cobarGamma A) A).Obj :=
  (coherentNat.precomp (fst _ _ ≫ symmMonoidalFun.cobarGammaUncurry A) _).app _
    (cobar.evaluation (Functor.uncurry.obj A))

/-- The map from the cobar resolution to the resolution. -/
noncomputable def symmMonoidalFun.cobarToResolution :
    symmMonoidalFun.cobarGamma A ⟶ symmMonoidalFun.resolution A :=
  Functor.curry.map (Functor.whiskerLeft (cobar (Functor.uncurry.obj A)) kanReplacementUnit)

/-- The strict model of evaluation is the map from the cobar resolution to the resolution. -/
theorem symmMonoidalFun.strictify_cobarEval :
    symmMonoidalFun.strictify (symmMonoidalFun.cobarEval A) =
      symmMonoidalFun.cobarToResolution A := by
  unfold symmMonoidalFun.strictify symmMonoidalFun.cobarEval
  rw [cobar.transpose_precomp, cobar.transpose_evaluation, Category.comp_id]
  have e : symmMonoidalFun.pointCell (symmMonoidalFun.cobarGamma A) ≫ fst _ _ = 𝟙 _ :=
    lift_fst _ _
  simp only [Category.assoc]
  rw [reassoc_of% e]
  ext m l : 4
  exact Category.id_comp _

/-- In the curried form of a diagram `H` on a product, two arrows of the first factor and one
of the second compose to the image under `H` of their composites. -/
theorem curry_obj_map_app_comp {C B E : Type*} [Category C] [Category B] [Category E]
    (H : C × B ⥤ E) {c e c' : C} {b b' : B} (z : c ⟶ e) (v : e ⟶ c') (φ : b ⟶ b') :
    (((Functor.curry.obj H).map z).app b ≫ ((Functor.curry.obj H).map v).app b) ≫
        ((Functor.curry.obj H).obj c').map φ = H.map ((z ≫ v, φ) : (c, b) ⟶ (c', b')) := by
  change (H.map ((z, 𝟙 b) : (c, b) ⟶ (e, b)) ≫ H.map ((v, 𝟙 b) : (e, b) ⟶ (c', b))) ≫
    H.map ((𝟙 c', φ) : (c', b) ⟶ (c', b')) = _
  rw [← H.map_comp, ← H.map_comp]
  congr 1
  exact Prod.ext (Category.comp_id _) ((congrArg (· ≫ φ) (Category.comp_id _)).trans
    (Category.id_comp _))

/-- The first `k` entries of the multi-index `(1, …, 1, K)` are `⦋1⦌`. -/
theorem NUpleSimplicialSpace.loopIndex_eq_one_at :
    ∀ (k : ℕ) {n : ℕ} (K : Fin n → SimplexCategory) (i : Fin (n + k)),
      (i : ℕ) < k → loopIndex k K i = ⦋1⦌
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ + 1, _, _, ⟨0, _⟩, _ => rfl
  | k + 1, _, K, ⟨v + 1, hv⟩, hi =>
      loopIndex_eq_one_at k K ⟨v, Nat.lt_of_succ_lt_succ hv⟩ (Nat.lt_of_succ_lt_succ hi)

open Classical in
/-- An edge from a cell `b` of `A⟨1⟩` to a cell `a` with unit faces gives a cell with unit faces
of the cobar resolution at which evaluation has the value `b`, while the strict model of
evaluation sends the closed cell on it into the component of the closed cell on `a`. -/
theorem symmMonoidalFun.exists_hasUnitFaces_cobarEval {n k : ℕ}
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) (K : Fin n → SimplexCategory)
    {a b : ((A.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌} (ha : closedCells.HasUnitFaces k A K a)
    (edge : SSet.Edge b a) :
    ∃ (p : (((symmMonoidalFun.cobarGamma A).obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
      (hp : closedCells.HasUnitFaces k (symmMonoidalFun.cobarGamma A) K p),
      (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin (n + k) → SimplexCategory)ᵒᵖ)
          (F := Functor.uncurry.obj (symmMonoidalFun.cobarGamma A))
          (G := Functor.uncurry.obj A) (((1 : ℕ), op (loopIndex k K)) : SegalGamma × _) p).app
            (op ⦋0⦌) (symmMonoidalFun.cobarEval A) = b ∧
        SSet.π₀.mk (((closedCellsMap k (symmMonoidalFun.strictify
            (symmMonoidalFun.cobarEval A))).app (op K)).app (op ⦋0⦌)
            (closedCells.ofCell k (symmMonoidalFun.cobarGamma A) K p hp)) =
          SSet.π₀.mk (((closedCellsMap k (symmMonoidalFun.resolutionUnit A)).app (op K)).app
            (op ⦋0⦌) (closedCells.ofCell k A K a ha)) := by
  let G := Functor.uncurry.obj A
  let d : SegalGamma × (Fin (n + k) → SimplexCategory)ᵒᵖ := ((1 : ℕ), op (loopIndex k K))
  let g : Δ[1] ⟶ (A.obj (1 : ℕ)).obj (op (loopIndex k K)) := SSet.yonedaEquiv.symm edge.edge
  have hg : g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = a :=
    (congrArg (fun t : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ =>
        ((A.obj (1 : ℕ)).obj (op (loopIndex k K))).map t.op edge.edge)
      SimplexCategory.δ_zero_eq_const.symm).trans edge.tgt_eq
  have hg₀ : g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = b :=
    (congrArg (fun t : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ =>
        ((A.obj (1 : ℕ)).obj (op (loopIndex k K))).map t.op edge.edge)
      SimplexCategory.δ_one_eq_const.symm).trans edge.src_eq
  let χ : ∀ e, (d ⟶ e) → Fin 2 := fun e f => if ∃ i : Fin (n + k), (i : ℕ) < k ∧
    ∀ x y, (f.2.unop i).toOrderHom x = (f.2.unop i).toOrderHom y then 1 else 0
  have hχ : ∀ e e' (f : d ⟶ e) (f' : e ⟶ e'), χ e f ≤ χ e' (f ≫ f') := fun e e' f f' => by
    by_cases h : ∃ i : Fin (n + k), (i : ℕ) < k ∧
        ∀ x y, (f.2.unop i).toOrderHom x = (f.2.unop i).toOrderHom y
    · obtain ⟨i, hi, hf⟩ := h
      exact (Fin.le_last _).trans (le_of_eq (if_pos ⟨i, hi, fun x y => hf _ _⟩).symm)
    · exact (le_of_eq (if_neg h)).trans (Fin.zero_le _)
  have h₀ : χ d (𝟙 d) = 0 := if_neg fun ⟨i, hi, h⟩ => by
    have hl : loopIndex k K i = ⦋1⦌ := loopIndex_eq_one_at k K i hi
    have h' : ∀ x y : Fin ((loopIndex k K i).len + 1), x = y := h
    rw [hl] at h'
    exact absurd (h' 0 1) (by decide)
  let γ := cobar.cutPath χ hχ (G := G) g
  let u := (symmMonoidalFun.cobarGamma A).map (SegalGamma.unitHom (1 : ℕ))
  let ε := γ ≫ ((symmMonoidalFun.cobarGamma A).map (SegalGamma.zeroHom (1 : ℕ))).app
    (op (loopIndex k K))
  have hγ : ∀ (L : Fin (n + k) → SimplexCategory) (φ : L ⟶ loopIndex k K) (i : Fin (n + k)),
      (i : ℕ) < k → (∀ x y, (φ i).toOrderHom x = (φ i).toOrderHom y) →
        γ ≫ ((symmMonoidalFun.cobarGamma A).obj (1 : ℕ)).map φ.op =
          (ε ≫ u.app (op (loopIndex k K))) ≫
            ((symmMonoidalFun.cobarGamma A).obj (1 : ℕ)).map φ.op := by
    intro L φ i hi hφ
    let f : d ⟶ ((1 : ℕ), op L) := (𝟙 _, φ.op)
    let f' : d ⟶ ((1 : ℕ), op L) :=
      (SegalGamma.zeroHom (1 : ℕ) ≫ SegalGamma.unitHom (1 : ℕ), φ.op)
    have hs : (G.map f).app (op ⦋0⦌) a = (G.map f').app (op ⦋0⦌) a := by
      have e₁ : G.map f = (A.obj (1 : ℕ)).map φ.op :=
        (congrArg (fun t : A.obj (1 : ℕ) ⟶ A.obj (1 : ℕ) => t.app (op (loopIndex k K)) ≫
          (A.obj (1 : ℕ)).map φ.op) (A.map_id _)).trans (Category.id_comp _)
      have e₂ : G.map f' = ((A.map (SegalGamma.zeroHom (1 : ℕ))).app (op (loopIndex k K)) ≫
          (A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K))) ≫
            (A.obj (1 : ℕ)).map φ.op :=
        congrArg (fun t : A.obj (1 : ℕ) ⟶ A.obj (1 : ℕ) => t.app (op (loopIndex k K)) ≫
          (A.obj (1 : ℕ)).map φ.op) (A.map_comp _ _)
      rw [e₁, e₂]
      exact ha L φ i hi hφ
    have hl : ((symmMonoidalFun.cobarGamma A).obj (1 : ℕ)).map φ.op = (cobar G).map f := rfl
    have hr : (((symmMonoidalFun.cobarGamma A).map (SegalGamma.zeroHom (1 : ℕ))).app
        (op (loopIndex k K)) ≫ u.app (op (loopIndex k K))) ≫
          ((symmMonoidalFun.cobarGamma A).obj (1 : ℕ)).map φ.op = (cobar G).map f' :=
      curry_obj_map_app_comp (cobar G) _ _ _
    have hf : χ _ f = 1 := if_pos ⟨i, hi, hφ⟩
    have hf' : χ _ f' = 1 := if_pos ⟨i, hi, hφ⟩
    have c₁ := cobar.cutPath_map_of_eq_one χ hχ (G := G) g f hf
    have c₂ := cobar.cutPath_map_of_eq_one χ hχ (G := G) g f' hf'
    have hc : γ ≫ (cobar G).map f = γ ≫ (cobar G).map f' := by
      refine (c₁.trans ?_).trans c₂.symm
      rw [hg, hs]
    rw [hl]
    refine hc.trans ?_
    rw [← hr, hl]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Category.assoc _ _ _).symm)
  have hface : ∀ w, HaveSameFaces k ((symmMonoidalFun.cobarGamma A).obj (1 : ℕ)) K
      (γ.app (op ⦋0⦌) w) ((u.app (op (loopIndex k K))).app (op ⦋0⦌) (ε.app (op ⦋0⦌) w)) :=
    fun w L φ i hi hφ => congrArg (fun t => t.app (op ⦋0⦌) w) (hγ L φ i hi hφ)
  have hw : ∀ w, closedCells.HasUnitFaces k (symmMonoidalFun.cobarGamma A) K
      (γ.app (op ⦋0⦌) w) := hface
  obtain ⟨q, -, hq⟩ := relLooping.exists_lift k u K γ ε hγ
  have hv : ∀ w, q.app (op ⦋0⦌) w =
      closedCells.ofCell k (symmMonoidalFun.cobarGamma A) K (γ.app (op ⦋0⦌) w) (hw w) := fun w =>
    (hq w _ _ rfl rfl (hface w)).trans
      (closedCells.ofCell_eq_ofParallel k _ K _ (hw w)).symm
  refine ⟨_, hw (SSet.stdSimplex.obj₀Equiv.symm 0), ?_, ?_⟩
  · exact (cobar.eval_cutPath_app_zero χ hχ (G := G) g h₀).trans hg₀
  · rw [symmMonoidalFun.strictify_cobarEval, ← hv]
    let F := (closedCellsMap k (symmMonoidalFun.cobarToResolution A)).app (op K)
    refine ((SSet.mapπ₀_mk F _).symm.trans ((congrArg (SSet.mapπ₀ F)
      ((SSet.mapπ₀_mk q _).symm.trans
      ((congrArg (SSet.mapπ₀ q) (SSet.π₀.sound
        ((stdSimplex_nonempty_edge_iff (0 : Fin 2) 1).2 (by decide)).some)).trans
          (SSet.mapπ₀_mk q _)))).trans (SSet.mapπ₀_mk F _))).trans ?_
    rw [hv]
    refine congrArg SSet.π₀.mk ((closedCellsMap_app_ofCell k
      (symmMonoidalFun.cobarToResolution A) K _ (hw _)).trans
        (Eq.trans ?_ (closedCellsMap_app_ofCell k (symmMonoidalFun.resolutionUnit A) K a ha).symm))
    have e : γ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) =
        ((cobar.unit G).app d).app (op ⦋0⦌) a :=
      (cobar.cutPath_app_one χ hχ (G := G) g).trans
        (congrArg (((cobar.unit G).app d).app (op ⦋0⦌)) hg)
    congr 1
    exact congrArg ((((symmMonoidalFun.cobarToResolution A).app (1 : ℕ)).app
      (op (loopIndex k K))).app (op ⦋0⦌)) e

end HigherCat
