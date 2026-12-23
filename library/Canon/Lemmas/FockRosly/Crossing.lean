/-
Crossings of legs on elementary tensors.
-/
import Canon.FockRosly.GraphAlgebra
import Canon.Lemmas.FockRosly.GraphTensor

/-!
# Crossings of legs

A function of two families of legs is pulled back along the crossing of a leg of the second
family over a leg of the first. Pulled back along all crossings at the vertices, the structure
map of the graph functor is the product leg by leg.

* `crossPull`, `pullList`: the pullback along a crossing and along a list, the first acting first.
* `crossPull_eq`: its value for a function that factors through the two legs linearly.
* `pullList_graphMu`: the structure map after all crossings.
-/

noncomputable section

open PowerSeries CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.HadicWeightRep Opposite
  Functor.LaxMonoidal TensorProduct Function

open Combinatorics.CiliatedGraph (crossingOp)

namespace FockRoslyModel

variable {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)] {S : Type}
  [BraidedCategory (HadicWeightRep Λ B α)] {x y : Pairs S Λ B α}

/-- A crossing over a factor `Y` of a factor `X` to its left, on an elementary tensor. -/
theorem crossingOp_tmul (Y X : HadicWeightRep Λ B α) (m : X.M) (v : Y.M) :
    crossingOp Y X (m ⊗ₜ[ℂ⟦X⟧] v) = (β_ Y X).hom.hom (v ⊗ₜ[ℂ⟦X⟧] m) :=
  rfl

/-- The inverse of the braiding cancels a crossing. -/
theorem braiding_inv_crossingOp (Y X : HadicWeightRep Λ B α) (m : X.M) (v : Y.M) :
    (β_ Y X).inv.hom (crossingOp Y X (m ⊗ₜ[ℂ⟦X⟧] v)) = v ⊗ₜ[ℂ⟦X⟧] m :=
  congrArg (fun f : Y ⊗ X ⟶ Y ⊗ X => f.hom (v ⊗ₜ[ℂ⟦X⟧] m)) (β_ Y X).hom_inv_id

/-- The unit crosses trivially. -/
theorem crossingOp_unit_right (Y : HadicWeightRep Λ B α) :
    crossingOp Y (𝟙_ (HadicWeightRep Λ B α)) = LinearMap.id :=
  TensorProduct.ext' fun (r : ℂ⟦X⟧) (v : Y.M) => by
    have h : ((β_ Y (𝟙_ (HadicWeightRep Λ B α))).hom ≫ (λ_ Y).hom).hom (v ⊗ₜ[ℂ⟦X⟧] r) =
        (ρ_ Y).hom.hom (v ⊗ₜ[ℂ⟦X⟧] r) :=
      congrArg (fun f : Y ⊗ 𝟙_ (HadicWeightRep Λ B α) ⟶ Y => f.hom (v ⊗ₜ[ℂ⟦X⟧] r))
        (braiding_leftUnitor Y)
    exact (TensorProduct.lid ℂ⟦X⟧ Y.M).injective (h.trans rfl)

/-- The unit crosses trivially over every factor. -/
theorem crossingOp_unit_left (X : HadicWeightRep Λ B α) :
    crossingOp (𝟙_ (HadicWeightRep Λ B α)) X = LinearMap.id :=
  TensorProduct.ext' fun (v : X.M) (r : ℂ⟦X⟧) => by
    have h : ((β_ (𝟙_ (HadicWeightRep Λ B α)) X).hom ≫ (ρ_ X).hom).hom (r ⊗ₜ[ℂ⟦X⟧] v) =
        (λ_ X).hom.hom (r ⊗ₜ[ℂ⟦X⟧] v) :=
      congrArg (fun f : 𝟙_ (HadicWeightRep Λ B α) ⊗ X ⟶ X => f.hom (r ⊗ₜ[ℂ⟦X⟧] v))
        (braiding_rightUnitor X)
    exact (TensorProduct.rid ℂ⟦X⟧ X.M).injective (h.trans rfl)

/-- Crossing a tensor product is crossing its first factor and then the second. -/
theorem crossingOp_tensor (Y X X' : HadicWeightRep Λ B α) (u : X.M) (m : X'.M) (v : Y.M) :
    crossingOp Y (X ⊗ X') ((u ⊗ₜ[ℂ⟦X⟧] m : X.M ⊗[ℂ⟦X⟧] X'.M) ⊗ₜ[ℂ⟦X⟧] v) =
      (TensorProduct.assoc ℂ⟦X⟧ X.M X'.M Y.M).symm
        (TensorProduct.map LinearMap.id (crossingOp Y X' ∘ₗ TensorProduct.mk ℂ⟦X⟧ X'.M Y.M m)
          (crossingOp Y X (u ⊗ₜ[ℂ⟦X⟧] v))) := by
  have h : TensorProduct.assoc ℂ⟦X⟧ X.M X'.M Y.M
      ((β_ Y (X ⊗ X')).hom.hom (v ⊗ₜ[ℂ⟦X⟧] (u ⊗ₜ[ℂ⟦X⟧] m : X.M ⊗[ℂ⟦X⟧] X'.M))) =
      TensorProduct.map LinearMap.id (β_ Y X').hom.hom (TensorProduct.assoc ℂ⟦X⟧ X.M Y.M X'.M
        ((β_ Y X).hom.hom (v ⊗ₜ[ℂ⟦X⟧] u) ⊗ₜ[ℂ⟦X⟧] m)) :=
    congrArg (fun f : (Y ⊗ X) ⊗ X' ⟶ X ⊗ X' ⊗ Y => f.hom ((v ⊗ₜ[ℂ⟦X⟧] u) ⊗ₜ[ℂ⟦X⟧] m))
      (BraidedCategory.hexagon_forward Y X X')
  refine (LinearEquiv.eq_symm_apply _).2 (h.trans ?_)
  rw [crossingOp_tmul]
  generalize (β_ Y X).hom.hom (v ⊗ₜ[ℂ⟦X⟧] u) = c
  induction c using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero]; exact map_zero _
  | tmul a b => rfl
  | add a b ha hb =>
    simp only [TensorProduct.add_tmul, map_add] at ha hb ⊢
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) ha hb)

variable [DecidableEq S] {P Q : Type*} [AddCommGroup P] [Module ℂ⟦X⟧ P] [AddCommGroup Q]
  [Module ℂ⟦X⟧ Q]

/-- The pullback of a function of two families of legs along the crossing of the leg `c.2` of
the second over the leg `c.1` of the first. -/
def crossPull (c : (S × Bool) × (S × Bool)) (Ψ : (∀ p, Leg x p) → (∀ p, Leg y p) → P)
    (a : ∀ p, Leg x p) (b : ∀ p, Leg y p) : P :=
  let Bx := Module.Free.chooseBasis ℂ⟦X⟧ (Leg x c.1)
  let By := Module.Free.chooseBasis ℂ⟦X⟧ (Leg y c.2)
  ∑ i, ∑ j, (Bx.tensorProduct By).repr
    (crossingOp ((leg c.2).obj y) ((leg c.1).obj x) (a c.1 ⊗ₜ[ℂ⟦X⟧] b c.2)) (i, j) •
      Ψ (update a c.1 (Bx i)) (update b c.2 (By j))

/-- The pullback along a list of crossings, the first acting first. -/
def pullList (cs : List ((S × Bool) × (S × Bool)))
    (Ψ : (∀ p, Leg x p) → (∀ p, Leg y p) → P) : (∀ p, Leg x p) → (∀ p, Leg y p) → P :=
  cs.foldr crossPull Ψ

theorem pullList_append (cs ds : List ((S × Bool) × (S × Bool)))
    (Ψ : (∀ p, Leg x p) → (∀ p, Leg y p) → P) :
    pullList (cs ++ ds) Ψ = pullList cs (pullList ds Ψ) :=
  List.foldr_append ..

/-- The pullback of a function that factors linearly through the two legs of the crossing. -/
theorem crossPull_eq {c : (S × Bool) × (S × Bool)}
    {Ψ : (∀ p, Leg x p) → (∀ p, Leg y p) → P} {a : ∀ p, Leg x p} {b : ∀ p, Leg y p}
    (F : Leg x c.1 ⊗[ℂ⟦X⟧] Leg y c.2 →ₗ[ℂ⟦X⟧] P)
    (h : ∀ u v, Ψ (update a c.1 u) (update b c.2 v) = F (u ⊗ₜ[ℂ⟦X⟧] v)) :
    crossPull c Ψ a b =
      F (crossingOp ((leg c.2).obj y) ((leg c.1).obj x) (a c.1 ⊗ₜ[ℂ⟦X⟧] b c.2)) := by
  simp only [crossPull, h]
  generalize crossingOp ((leg c.2).obj y) ((leg c.1).obj x) (a c.1 ⊗ₜ[ℂ⟦X⟧] b c.2) = z
  conv_rhs => rw [← ((Module.Free.chooseBasis ℂ⟦X⟧ (Leg x c.1)).tensorProduct
    (Module.Free.chooseBasis ℂ⟦X⟧ (Leg y c.2))).sum_repr z]
  rw [map_sum, Fintype.sum_prod_type]
  simp only [map_smul, Module.Basis.tensorProduct_apply]

/-- A factor that ignores the legs of a crossing passes through its pullback. -/
theorem crossPull_fix {K : Type*} {c : (S × Bool) × (S × Bool)}
    {k : (∀ p, Leg x p) → (∀ p, Leg y p) → K} (φ : K → Q →ₗ[ℂ⟦X⟧] P)
    (hk : ∀ a b u v, k (update a c.1 u) (update b c.2 v) = k a b)
    (Θ : (∀ p, Leg x p) → (∀ p, Leg y p) → Q) :
    crossPull c (fun a b => φ (k a b) (Θ a b)) = fun a b => φ (k a b) (crossPull c Θ a b) := by
  funext a b
  simp only [crossPull, hk, map_sum, map_smul]

/-- A factor that ignores the legs of all crossings passes through the pullback. -/
theorem pullList_fix {K : Type*} {k : (∀ p, Leg x p) → (∀ p, Leg y p) → K}
    (φ : K → Q →ₗ[ℂ⟦X⟧] P) : ∀ {cs : List ((S × Bool) × (S × Bool))},
    (∀ c ∈ cs, ∀ a b u v, k (update a c.1 u) (update b c.2 v) = k a b) →
    ∀ Θ : (∀ p, Leg x p) → (∀ p, Leg y p) → Q,
      pullList cs (fun a b => φ (k a b) (Θ a b)) = fun a b => φ (k a b) (pullList cs Θ a b)
  | [], _, _ => rfl
  | c :: cs, hk, Θ => by
    change crossPull c (pullList cs _) = _
    rw [pullList_fix φ (fun d hd => hk d (List.mem_cons_of_mem c hd)) Θ,
      crossPull_fix φ (hk c (List.mem_cons_self ..))]
    rfl

/-- The crossings of a leg of the second family over all legs at a vertex of the first. -/
theorem pullList_block (p : S × Bool) : ∀ {L : List (S × Bool)}, L.Nodup →
    pullList (L.map fun g => (g, p))
        (fun (a : ∀ p, Leg x p) (b : ∀ p, Leg y p) => vertexTprod L a ⊗ₜ[ℂ⟦X⟧] b p) =
      fun a b => crossingOp ((leg p).obj y) ((vertexFunctor L).obj x)
        (vertexTprod L a ⊗ₜ[ℂ⟦X⟧] b p)
  | [], _ => by
    funext a b
    change _ = crossingOp ((leg p).obj y) (𝟙_ (HadicWeightRep Λ B α)) _
    rw [crossingOp_unit_right]
    rfl
  | g :: L, h => by
    obtain ⟨hg, hL⟩ := List.nodup_cons.1 h
    funext a b
    let φ : Leg x g → ((vertexFunctor L).obj x).M ⊗[ℂ⟦X⟧] Leg y p →ₗ[ℂ⟦X⟧]
        (Leg x g ⊗[ℂ⟦X⟧] ((vertexFunctor L).obj x).M) ⊗[ℂ⟦X⟧] Leg y p := fun u =>
      (TensorProduct.assoc ℂ⟦X⟧ _ _ _).symm.toLinearMap ∘ₗ TensorProduct.mk ℂ⟦X⟧ _ _ u
    have hfix := pullList_fix (x := x) (y := y) (k := fun a _ => a g) φ
      (cs := L.map fun q => (q, p)) (fun c hc a b u v => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc
        exact update_of_ne (fun e : g = q => hg (by subst e; exact hq)) _ _)
      (fun a b => vertexTprod L a ⊗ₜ[ℂ⟦X⟧] b p)
    change crossPull (g, p) (pullList (L.map fun q => (q, p))
      fun a b => φ (a g) (vertexTprod L a ⊗ₜ[ℂ⟦X⟧] b p)) a b = _
    rw [hfix, pullList_block p hL]
    refine (crossPull_eq ((TensorProduct.assoc ℂ⟦X⟧ _ _ _).symm.toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (crossingOp ((leg p).obj y) ((vertexFunctor L).obj x) ∘ₗ
        TensorProduct.mk ℂ⟦X⟧ _ _ (vertexTprod L a))) fun u v => ?_).trans ?_
    · simp only [vertexTprod_update_of_notMem hg, update_self]
      rfl
    · exact (crossingOp_tensor ((leg p).obj y) ((leg g).obj x) ((vertexFunctor L).obj x)
        (a g) (vertexTprod L a) (b p)).symm

/-- The product of two values of a leg. -/
def legNormal (x y : Pairs S Λ B α) : ∀ p : S × Bool, Leg x p → Leg y p → Leg (x ⊗ y) p
  | (e, true), u, v => dualTensorMap (x.1.unop e) (y.1.unop e) (v ⊗ₜ[ℂ⟦X⟧] u)
  | (_, false), u, v => u ⊗ₜ[ℂ⟦X⟧] v

/-- The crossings at a vertex. -/
def legCrossings : List (S × Bool) → List ((S × Bool) × (S × Bool))
  | [] => []
  | p :: L => legCrossings L ++ (if p.2 then [(p, p)] else []) ++ L.map fun g => (g, p)

omit [DecidableEq S] in
theorem mem_of_mem_legCrossings : ∀ {L : List (S × Bool)} {c : (S × Bool) × (S × Bool)},
    c ∈ legCrossings L → c.1 ∈ L ∧ c.2 ∈ L
  | [], _, h => by simp [legCrossings] at h
  | p :: L, c, h => by
    simp only [legCrossings, List.mem_append] at h
    obtain (h | h) | h := h
    · exact ⟨List.mem_cons_of_mem p (mem_of_mem_legCrossings h).1,
        List.mem_cons_of_mem p (mem_of_mem_legCrossings h).2⟩
    · split at h <;> simp_all
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
      exact ⟨List.mem_cons_of_mem p hq, List.mem_cons_self ..⟩

/-- After the crossings the structure map at a vertex is the product leg by leg. -/
theorem pullList_vertexMu : ∀ {L : List (S × Bool)}, L.Nodup →
    pullList (legCrossings L)
        (fun (a : ∀ p, Leg x p) (b : ∀ p, Leg y p) =>
          vertexMu L x y (vertexTprod L a ⊗ₜ[ℂ⟦X⟧] vertexTprod L b)) =
      fun a b => vertexTprod L fun p => legNormal x y p (a p) (b p)
  | [], _ => by
    funext a b
    exact one_smul ℂ⟦X⟧ (1 : ℂ⟦X⟧)
  | p :: L, h => by
    obtain ⟨hp, hL⟩ := List.nodup_cons.1 h
    let φ : Leg x p × ((vertexFunctor L).obj y).M →
        ((vertexFunctor L).obj x).M ⊗[ℂ⟦X⟧] Leg y p →ₗ[ℂ⟦X⟧] Leg (x ⊗ y) p ⊗[ℂ⟦X⟧]
            ((vertexFunctor L).obj (x ⊗ y)).M := fun k =>
      TensorProduct.map (legMu p x y ∘ₗ TensorProduct.mk ℂ⟦X⟧ _ _ k.1)
        (vertexMu L x y ∘ₗ (TensorProduct.mk ℂ⟦X⟧ _ _).flip k.2) ∘ₗ
          (β_ ((leg p).obj y) ((vertexFunctor L).obj x)).inv.hom
    let N := fun (a : ∀ p, Leg x p) (b : ∀ p, Leg y p) =>
      vertexMu L x y (vertexTprod L a ⊗ₜ[ℂ⟦X⟧] vertexTprod L b)
    have hN : ∀ a b u v, N (update a p u) (update b p v) = N a b := fun a b u v => by
      simp only [N, vertexTprod_update_of_notMem hp]
    have h0 : (fun (a : ∀ p, Leg x p) (b : ∀ p, Leg y p) =>
        vertexMu (p :: L) x y (vertexTprod (p :: L) a ⊗ₜ[ℂ⟦X⟧] vertexTprod (p :: L) b)) =
          fun a b => φ (a p, vertexTprod L b) (vertexTprod L a ⊗ₜ[ℂ⟦X⟧] b p) :=
      funext fun a => funext fun b => vertexFunctor_μ_cons p L x y _ _ _ _
    have h1 : pullList (L.map fun g => (g, p))
        (fun a b => φ (a p, vertexTprod L b) (vertexTprod L a ⊗ₜ[ℂ⟦X⟧] b p)) =
          fun a b => legMu p x y (a p ⊗ₜ[ℂ⟦X⟧] b p) ⊗ₜ[ℂ⟦X⟧] N a b := by
      rw [pullList_fix φ (k := fun a b => (a p, vertexTprod L b)) (fun c hc a b u v => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc
        simp only [vertexTprod_update_of_notMem hp,
          update_of_ne (fun e : p = q => hp (by subst e; exact hq))]),
        pullList_block p hL]
      funext a b
      exact (congrArg (TensorProduct.map (legMu p x y ∘ₗ TensorProduct.mk ℂ⟦X⟧ _ _ (a p))
        (vertexMu L x y ∘ₗ (TensorProduct.mk ℂ⟦X⟧ _ _).flip (vertexTprod L b)))
          (braiding_inv_crossingOp _ _ (vertexTprod L a) (b p))).trans rfl
    have h2 : pullList (if p.2 then [(p, p)] else [])
        (fun a b => legMu p x y (a p ⊗ₜ[ℂ⟦X⟧] b p) ⊗ₜ[ℂ⟦X⟧] N a b) =
          fun a b => legNormal x y p (a p) (b p) ⊗ₜ[ℂ⟦X⟧] N a b := by
      obtain ⟨e, bb⟩ := p
      cases bb with
      | false => rfl
      | true =>
        funext a b
        refine (crossPull_eq (c := ((e, true), (e, true)))
          (((TensorProduct.mk ℂ⟦X⟧ _ _).flip (N a b)) ∘ₗ legMu (e, true) x y)
            fun u v => ?_).trans ?_
        · simp only [List.foldr_nil, update_self, hN]
          rfl
        · refine congrArg (· ⊗ₜ[ℂ⟦X⟧] N a b) ?_
          exact congrArg (dualTensorMap (x.1.unop e) (y.1.unop e)) (braiding_inv_crossingOp
            (dual (y.1.unop e)) (dual (x.1.unop e)) (a (e, true)) (b (e, true)))
    rw [legCrossings, pullList_append, pullList_append, h0]
    have h3 := pullList_fix (x := x) (y := y) (Q := ((vertexFunctor L).obj (x ⊗ y)).M)
        (P := Leg (x ⊗ y) p ⊗[ℂ⟦X⟧] ((vertexFunctor L).obj (x ⊗ y)).M)
      (k := fun a b => (a p, b p))
      (fun k => TensorProduct.mk ℂ⟦X⟧ _ ((vertexFunctor L).obj (x ⊗ y)).M (legNormal x y p k.1 k.2))
      (cs := legCrossings L) (fun c hc a b u v => by
        obtain ⟨h1, h2⟩ := mem_of_mem_legCrossings hc
        simp only [update_of_ne (fun e : p = c.1 => hp (e ▸ h1)),
          update_of_ne (fun e : p = c.2 => hp (e ▸ h2))]) N
    have h12 := (congrArg (pullList (if p.2 then [(p, p)] else [])) h1).trans h2
    have h123 := (congrArg (pullList (legCrossings L)) h12).trans h3
    refine Eq.trans h123 ?_
    funext a b
    exact congrArg (TensorProduct.mk ℂ⟦X⟧ _ ((vertexFunctor L).obj (x ⊗ y)).M (legNormal x y p (a p)
        (b p)))
      (congrFun (congrFun (pullList_vertexMu hL) a) b)

/-- The structure map of the graph functor. -/
def graphMu (LL : List (List (S × Bool))) (x y : Pairs S Λ B α) :
    (graphFunctor LL).obj x ⊗[ℂ⟦X⟧] (graphFunctor LL).obj y →ₗ[ℂ⟦X⟧]
      (graphFunctor LL).obj (x ⊗ y) :=
  (μ (graphFunctor LL).toFunctor x y).hom

/-- The crossings at all vertices. -/
def graphCrossings (LL : List (List (S × Bool))) : List ((S × Bool) × (S × Bool)) :=
  (LL.map legCrossings).flatten

omit [DecidableEq S] in
theorem mem_of_mem_graphCrossings {LL : List (List (S × Bool))}
    {c : (S × Bool) × (S × Bool)} (h : c ∈ graphCrossings LL) :
    c.1 ∈ LL.flatten ∧ c.2 ∈ LL.flatten := by
  obtain ⟨_, hl, hc⟩ := List.mem_flatten.1 h
  obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hl
  exact ⟨List.mem_flatten.2 ⟨L, hL, (mem_of_mem_legCrossings hc).1⟩,
    List.mem_flatten.2 ⟨L, hL, (mem_of_mem_legCrossings hc).2⟩⟩

/-- After all crossings the structure map is the product leg by leg. -/
theorem pullList_graphMu : ∀ {LL : List (List (S × Bool))}, LL.flatten.Nodup →
    pullList (graphCrossings LL)
        (fun (a : ∀ p, Leg x p) (b : ∀ p, Leg y p) =>
          graphMu LL x y (graphTprod LL a ⊗ₜ[ℂ⟦X⟧] graphTprod LL b)) =
      fun a b => graphTprod LL fun p => legNormal x y p (a p) (b p)
  | [], _ => by
    funext a b
    exact one_smul ℂ⟦X⟧ (1 : ℂ⟦X⟧)
  | L :: LL, h => by
    rw [List.flatten_cons, List.nodup_append] at h
    obtain ⟨hL, hLL, hd⟩ := h
    have h0 : (fun (a : ∀ p, Leg x p) (b : ∀ p, Leg y p) =>
        graphMu (L :: LL) x y (graphTprod (L :: LL) a ⊗ₜ[ℂ⟦X⟧] graphTprod (L :: LL) b)) =
          fun a b => TensorProduct.mk ℂ⟦X⟧ ((vertexFunctor L).obj (x ⊗ y)).M ((graphFunctor LL).obj
              (x ⊗ y))
            (vertexMu L x y (vertexTprod L a ⊗ₜ[ℂ⟦X⟧] vertexTprod L b))
            (graphMu LL x y (graphTprod LL a ⊗ₜ[ℂ⟦X⟧] graphTprod LL b)) :=
      funext fun a => funext fun b => graphFunctor_μ_cons L LL x y _ _ _ _
    have ne : ∀ {q r : S × Bool}, q ∈ L → r ∈ LL.flatten → q ≠ r := fun hq hr => hd _ hq _ hr
    have h1 := pullList_fix (x := x) (y := y) (Q := ((graphFunctor LL).obj (x ⊗ y)))
        (P := ((vertexFunctor L).obj (x ⊗ y)).M ⊗[ℂ⟦X⟧] ((graphFunctor LL).obj (x ⊗ y)))
      (fun k => TensorProduct.mk ℂ⟦X⟧ ((vertexFunctor L).obj (x ⊗ y)).M ((graphFunctor LL).obj
          (x ⊗ y)) k) (cs := graphCrossings LL)
      (k := fun a b => vertexMu L x y (vertexTprod L a ⊗ₜ[ℂ⟦X⟧] vertexTprod L b))
      (fun c hc a b u v => by
        obtain ⟨h1, h2⟩ := mem_of_mem_graphCrossings hc
        simp only [vertexTprod_update_of_notMem fun h => ne h h1 rfl,
          vertexTprod_update_of_notMem fun h => ne h h2 rfl])
      (fun a b => graphMu LL x y (graphTprod LL a ⊗ₜ[ℂ⟦X⟧] graphTprod LL b))
    have h2 := pullList_fix (x := x) (y := y) (Q := ((vertexFunctor L).obj (x ⊗ y)).M)
        (P := ((vertexFunctor L).obj (x ⊗ y)).M ⊗[ℂ⟦X⟧] ((graphFunctor LL).obj (x ⊗ y)))
      (fun k => (TensorProduct.mk ℂ⟦X⟧ ((vertexFunctor L).obj (x ⊗ y)).M ((graphFunctor LL).obj
          (x ⊗ y))).flip k) (cs := legCrossings L)
      (k := fun (a : ∀ p, Leg x p) (b : ∀ p, Leg y p) =>
        graphTprod LL fun p => legNormal x y p (a p) (b p))
      (fun c hc a b u v => by
        obtain ⟨h1, h2⟩ := mem_of_mem_legCrossings hc
        refine graphTprod_congr LL fun q hq => ?_
        rw [update_of_ne (ne h1 hq).symm, update_of_ne (ne h2 hq).symm])
      (fun a b => vertexMu L x y (vertexTprod L a ⊗ₜ[ℂ⟦X⟧] vertexTprod L b))
    rw [graphCrossings, List.map_cons, List.flatten_cons, pullList_append, h0]
    refine (congrArg (pullList (legCrossings L)) ?_).trans (h2.trans ?_)
    · refine h1.trans (funext fun a => funext fun b => ?_)
      exact congrArg (TensorProduct.mk ℂ⟦X⟧ ((vertexFunctor L).obj (x ⊗ y)).M ((graphFunctor LL).obj
          (x ⊗ y)) _)
        (congrFun (congrFun (pullList_graphMu hLL) a) b)
    · funext a b
      exact congrArg ((TensorProduct.mk ℂ⟦X⟧ ((vertexFunctor L).obj (x ⊗ y)).M
          ((graphFunctor LL).obj (x ⊗ y))).flip _)
        (congrFun (congrFun (pullList_vertexMu hL) a) b)

end FockRoslyModel
