/-
Evaluation of the coend algebra at natural families of endomorphisms.
-/
import Canon.Lemmas.FockRosly.ModelEntries

/-!
# Evaluation of the coend algebra

Endomorphisms of the modules of the representations, one family for each edge, evaluate a class:
an edge gives the value of its form at the image of its vector, and the edges are multiplied. The
values lie in a commutative algebra over `ℂ⟦X⟧` in which the families are natural.

* `evalModel`: the evaluation, a linear map.
* `evalModel_mul`: it is multiplicative when `X` acts by zero on the values, the crossings are
  trivial modulo `X` and the families respect tensor products there.
-/

noncomputable section

open PowerSeries CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.HadicWeightRep Opposite
  Functor.LaxMonoidal TensorProduct Function

open Combinatorics.CiliatedGraph (crossingOp EntrySpace)

namespace FockRoslyModel

variable {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)] {S : Type} [Fintype S] [DecidableEq S]
  {LL : List (List (S × Bool))} {K : Type*} [CommRing K] [Algebra ℂ⟦X⟧ K]

variable (K) in
/-- The value of a form at the image of a vector, in `K`. -/
def pairValue {W : HadicWeightRep Λ B α} (t : Module.End ℂ⟦X⟧ W.M) :
    Module.Dual ℂ⟦X⟧ W.M →ₗ[ℂ⟦X⟧] W.M →ₗ[ℂ⟦X⟧] K :=
  LinearMap.mk₂ ℂ⟦X⟧ (fun (φ : Module.Dual ℂ⟦X⟧ W.M) v => algebraMap ℂ⟦X⟧ K (φ (t v)))
    (fun φ φ' v => map_add (algebraMap ℂ⟦X⟧ K) (φ (t v)) (φ' (t v)))
    (fun r φ v => ((map_mul (algebraMap ℂ⟦X⟧ K) r (φ (t v))).trans (Algebra.smul_def r _).symm))
    (fun (φ : Module.Dual ℂ⟦X⟧ W.M) v v' => by rw [map_add, map_add, map_add])
    (fun r (φ : Module.Dual ℂ⟦X⟧ W.M) v => by
      rw [map_smul, map_smul, smul_eq_mul, map_mul, ← Algebra.smul_def])

omit [BraidedCategory (HadicWeightRep Λ B α)] in
theorem pairValue_apply {W : HadicWeightRep Λ B α} (t : Module.End ℂ⟦X⟧ W.M)
    (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) :
    pairValue K t φ v = algebraMap ℂ⟦X⟧ K (φ (t v)) :=
  rfl

variable (K) (η : S → ∀ W : HadicWeightRep Λ B α, Module.End ℂ⟦X⟧ W.M)

/-- The value of an edge in a family of legs. -/
def edgeValue (x : S → HadicWeightRep Λ B α) (a : ∀ p, Leg (dg x) p) (e : S) : K :=
  pairValue K (η e (x e)) (a (e, true)) (a (e, false))

/-- The product of the values of the edges. -/
def edgesValue (x : S → HadicWeightRep Λ B α) (a : ∀ p, Leg (dg x) p) : K :=
  ∏ e, edgeValue K η x a e

omit [BraidedCategory (HadicWeightRep Λ B α)] in
/-- The product of the values is linear in each leg. -/
theorem linearAt_edgesValue [BraidedCategory (HadicWeightRep Λ B α)]
    (x : S → HadicWeightRep Λ B α) (p : S × Bool) : LinearAt (edgesValue K η x) p := by
  obtain ⟨e, b⟩ := p
  intro a
  have hrest : ∀ u, edgesValue K η x (update a (e, b) u) =
      edgeValue K η x (update a (e, b) u) e * ∏ e' ∈ Finset.univ.erase e, edgeValue K η x a e' := by
    intro u
    rw [edgesValue, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
    refine congrArg _ (Finset.prod_congr rfl fun e' he' => ?_)
    have hne : e' ≠ e := Finset.ne_of_mem_erase he'
    rw [edgeValue, edgeValue, update_of_ne (fun h => hne (congrArg Prod.fst h)),
      update_of_ne (fun h => hne (congrArg Prod.fst h))]
  cases b
  · have key : (fun u => edgesValue K η x (update a (e, false) u)) =
        (LinearMap.mul ℂ⟦X⟧ K).flip (∏ e' ∈ Finset.univ.erase e, edgeValue K η x a e') ∘ₗ
          pairValue K (η e (x e)) (a (e, true)) := funext fun u => by
      rw [hrest u, edgeValue, update_of_ne (by simp), update_self]
      rfl
    rw [key]
    exact LinearMap.isLinear _
  · have key : (fun u => edgesValue K η x (update a (e, true) u)) =
        (LinearMap.mul ℂ⟦X⟧ K).flip (∏ e' ∈ Finset.univ.erase e, edgeValue K η x a e') ∘ₗ
          (pairValue K (η e (x e))).flip (a (e, false)) := funext fun u => by
      rw [hrest u, edgeValue, update_self, update_of_ne (by simp)]
      rfl
    rw [key]
    exact LinearMap.isLinear _

/-- The families commute with all morphisms, in the values. -/
def IsNatural : Prop :=
  ∀ (e : S) (W W' : HadicWeightRep Λ B α) (f : W ⟶ W') (φ : Module.Dual ℂ⟦X⟧ W'.M) (v : W.M),
    algebraMap ℂ⟦X⟧ K (φ (f.hom (η e W v))) = algebraMap ℂ⟦X⟧ K (φ (η e W' (f.hom v)))

/-- The linear map of the value at one family. -/
def diagValue (LL : List (List (S × Bool))) (x : S → HadicWeightRep Λ B α) :
    (graphFunctor LL).obj (dg x) →ₗ[ℂ⟦X⟧] K :=
  graphLift LL (edgesValue K η x) fun _ => 0

theorem diagValue_tprod (hLL : Covers LL) (x : S → HadicWeightRep Λ B α)
    (a : ∀ p, Leg (dg x) p) : diagValue K η LL x (graphTprod LL a) = edgesValue K η x a := by
  rw [diagValue, graphLift_tprod hLL.1 (linearAt_edgesValue K η x)]
  exact congrArg _ (funext fun p => if_pos (hLL.2 p))

variable {K η}

/-- The evaluation at families natural in the values. -/
def evalModel (hLL : Covers LL) (hη : IsNatural K η) :
    Model (Λ := Λ) (B := B) (α := α) LL →ₗ[ℂ⟦X⟧] K :=
  CoendAlgebra.desc (graphFunctor LL).toFunctor (fun x => diagValue K η LL x) fun x y f c => by
    induction (show c ∈ Submodule.span ℂ⟦X⟧ (Set.range (graphTprod LL)) by
      rw [span_graphTprod hLL.1]; trivial) using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb =>
      erw [map_add, map_add, map_add, map_add, ha, hb]
    | smul r a _ ha => erw [map_smul, map_smul, map_smul, map_smul, ha]
    | mem c hc =>
      obtain ⟨c, rfl⟩ := hc
      rw [graphFunctor_map_tprod, graphFunctor_map_tprod]
      erw [diagValue_tprod K η hLL, diagValue_tprod K η hLL]
      exact Finset.prod_congr rfl fun e _ => hη e (x e) (y e) (f e) (c (e, true)) (c (e, false))

theorem evalModel_cls (hLL : Covers LL) (hη : IsNatural K η) (x : S → HadicWeightRep Λ B α)
    (a : ∀ p, Leg (dg x) p) : evalModel hLL hη (cls LL x a) = edgesValue K η x a := by
  rw [evalModel, cls, CoendAlgebra.desc_incl]
  exact diagValue_tprod K η hLL x a

omit [Fintype S] in
/-- Two linear maps out of the model agree if they agree on elementary classes. -/
theorem model_hom_ext (hLL : Covers LL) {P : Type*} [AddCommGroup P] [Module ℂ⟦X⟧ P]
    {f g : Model (Λ := Λ) (B := B) (α := α) LL →ₗ[ℂ⟦X⟧] P}
    (h : ∀ x a, f (cls LL x a) = g (cls LL x a)) : f = g :=
  CoendAlgebra.hom_ext fun x => LinearMap.congr_fun (f := f ∘ₗ CoendAlgebra.incl _ x)
    (g := g ∘ₗ CoendAlgebra.incl _ x) (graph_hom_ext hLL.1 fun a => h x a)

/-- The crossings are trivial modulo `X`. -/
def FlatCrossings (Λ : AddSubgroup (Module.Dual ℂ 𝔥))
    (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) (α : ι → Module.Dual ℂ 𝔥)
    [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)] [BraidedCategory (HadicWeightRep Λ B α)] : Prop :=
  ∀ (Y U : HadicWeightRep Λ B α) (z : U.M ⊗[ℂ⟦X⟧] Y.M),
    ∃ w, crossingOp Y U z = z + (X : ℂ⟦X⟧) • w

omit [Fintype S] in
/-- Crossings do not matter for functions with values killed by `X`. -/
theorem pullList_eq_self (hflat : FlatCrossings Λ B α) {P : Type*} [AddCommGroup P]
    [Module ℂ⟦X⟧ P] (hX : ∀ p : P, (X : ℂ⟦X⟧) • p = 0) {x y : Pairs S Λ B α}
    {Θ : (∀ p, Leg x p) → (∀ p, Leg y p) → P} (hΘ : Bilin Θ) :
    ∀ cs, pullList cs Θ = Θ
  | [] => rfl
  | c :: cs => by
    change crossPull c (pullList cs Θ) = Θ
    rw [pullList_eq_self hflat hX hΘ cs]
    funext a b
    let F : Leg x c.1 ⊗[ℂ⟦X⟧] Leg y c.2 →ₗ[ℂ⟦X⟧] P :=
      TensorProduct.lift <| LinearMap.mk₂ ℂ⟦X⟧
        (fun u v => Θ (update a c.1 u) (update b c.2 v))
        (fun u u' v => (hΘ.1 c.1 _ a).map_add u u') (fun r u v => (hΘ.1 c.1 _ a).map_smul r u)
        (fun u v v' => (hΘ.2 c.2 _ b).map_add v v') (fun r u v => (hΘ.2 c.2 _ b).map_smul r v)
    obtain ⟨w, hw⟩ := hflat ((leg c.2).obj y) ((leg c.1).obj x) (a c.1 ⊗ₜ[ℂ⟦X⟧] b c.2)
    rw [crossPull_eq F (fun u v => rfl), hw, map_add, map_smul, hX, add_zero]
    change Θ (update a c.1 (a c.1)) (update b c.2 (b c.2)) = _
    rw [update_eq_self, update_eq_self]

/-- The evaluation is multiplicative where the crossings do not matter and the families respect
tensor products. -/
theorem evalModel_mul (hLL : Covers LL) (hη : IsNatural K η) (hflat : FlatCrossings Λ B α)
    (hX : algebraMap ℂ⟦X⟧ K X = 0)
    (hmul : ∀ (e : S) (W W' : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M)
      (ψ : Module.Dual ℂ⟦X⟧ W'.M) (w : W'.M),
        algebraMap ℂ⟦X⟧ K (dualTensorMap W W' (ψ ⊗ₜ[ℂ⟦X⟧] φ) (η e (W ⊗ W') (v ⊗ₜ[ℂ⟦X⟧] w))) =
          algebraMap ℂ⟦X⟧ K (φ (η e W v)) * algebraMap ℂ⟦X⟧ K (ψ (η e W' w)))
    (q q' : Model (Λ := Λ) (B := B) (α := α) LL) :
    evalModel hLL hη (q * q') = evalModel hLL hη q * evalModel hLL hη q' := by
  suffices h : (LinearMap.mul ℂ⟦X⟧ (Model (Λ := Λ) (B := B) (α := α) LL)).compr₂
      (evalModel hLL hη) =
        (LinearMap.mul ℂ⟦X⟧ K).compl₁₂ (evalModel hLL hη) (evalModel hLL hη) from
    LinearMap.congr_fun (LinearMap.congr_fun h q) q'
  refine model_hom_ext hLL fun x a => model_hom_ext hLL fun y b => ?_
  have hK : ∀ p : K, (X : ℂ⟦X⟧) • p = 0 := fun p => by rw [Algebra.smul_def, hX, zero_mul]
  let Θ := fun a b => evalModel hLL hη (clsMul LL x y a b)
  have hΘ : Bilin Θ :=
    ⟨fun p b a => ((evalModel hLL hη) ∘ₗ ((bilin_clsMul hLL x y).1 p b a).mk').isLinear,
      fun p a b => ((evalModel hLL hη) ∘ₗ ((bilin_clsMul hLL x y).2 p a b).mk').isLinear⟩
  have hfix := pullList_fix (x := dg x) (y := dg y) (k := fun _ _ => ())
    (fun _ : Unit => evalModel hLL hη) (cs := graphCrossings LL) (fun _ _ _ _ _ _ => rfl)
    (clsMul LL x y)
  change Θ a b = evalModel hLL hη (cls LL x a) * evalModel hLL hη (cls LL y b)
  rw [← congrFun (congrFun (pullList_eq_self hflat hK hΘ (graphCrossings LL)) a) b]
  refine (congrFun (congrFun hfix a) b).trans ?_
  rw [pullList_clsMul hLL x y]
  simp only [evalModel_cls, edgesValue, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ => hmul e (x e) (y e) _ _ _ _

end FockRoslyModel
