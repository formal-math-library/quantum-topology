/-
Elementary tensors of the legs of a list of vertices.
-/
import Canon.Lemmas.FockRosly.GraphFunctor

/-!
# Elementary tensors of the legs of a list of vertices

* `vertexFunctor_map_tprod`, `graphFunctor_map_tprod`: naturality of the elementary tensors.
* `span_vertexTprod`, `span_graphTprod`: they span when no leg occurs twice.
* `graphLift`: the linear form of a function of all legs that is linear in each of them.
-/

noncomputable section

open PowerSeries CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.HadicWeightRep Opposite
  Functor.LaxMonoidal TensorProduct Function

namespace FockRoslyModel

variable {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)] {S : Type}
  [BraidedCategory (HadicWeightRep Λ B α)] {x y : Pairs S Λ B α}

/-- The tensor at a vertex depends on the legs there alone. -/
theorem vertexTprod_congr : ∀ (L : List (S × Bool)) {a b : ∀ p, Leg x p},
    (∀ p ∈ L, a p = b p) → vertexTprod L a = vertexTprod L b
  | [], _, _, _ => rfl
  | p :: L, a, b, h => by
    simp only [vertexTprod]
    rw [h p (List.mem_cons_self ..), vertexTprod_congr L fun q hq =>
        h q (List.mem_cons_of_mem p hq)]

/-- The tensor of all legs depends on the legs of the list alone. -/
theorem graphTprod_congr : ∀ (LL : List (List (S × Bool))) {a b : ∀ p, Leg x p},
    (∀ p ∈ LL.flatten, a p = b p) → graphTprod LL a = graphTprod LL b
  | [], _, _, _ => rfl
  | L :: LL, a, b, h => by
    simp only [graphTprod]
    rw [vertexTprod_congr L fun q hq => h q (by simp [hq]),
      graphTprod_congr LL fun q hq => h q (by rw [List.flatten_cons]; simp [hq])]

/-- Morphisms act on the tensor at a vertex leg by leg. -/
theorem vertexFunctor_map_tprod (f : x ⟶ y) : ∀ (L : List (S × Bool)) (a : ∀ p, Leg x p),
    ((vertexFunctor L).map f).hom (vertexTprod L a) =
      vertexTprod L fun p => ((leg p).map f).hom (a p)
  | [], _ => rfl
  | p :: L, a => by
    change ((leg p).map f).hom (a p) ⊗ₜ[ℂ⟦X⟧] ((vertexFunctor L).map f).hom (vertexTprod L a) = _
    rw [vertexFunctor_map_tprod f L a]
    rfl

/-- Morphisms act on the tensor of all legs leg by leg. -/
theorem graphFunctor_map_tprod (f : x ⟶ y) : ∀ (LL : List (List (S × Bool))) (a : ∀ p, Leg x p),
    ((graphFunctor LL).map f).hom (graphTprod LL a) =
      graphTprod LL fun p => ((leg p).map f).hom (a p)
  | [], _ => rfl
  | L :: LL, a => by
    change ((vertexFunctor L).map f).hom (vertexTprod L a) ⊗ₜ[ℂ⟦X⟧]
      ((graphFunctor LL).map f).hom (graphTprod LL a) = _
    rw [vertexFunctor_map_tprod f L a, graphFunctor_map_tprod f LL a]
    rfl

variable [DecidableEq S]

/-- The tensor at a vertex ignores a change away from it. -/
theorem vertexTprod_update_of_notMem {L : List (S × Bool)} {p : S × Bool} (hp : p ∉ L)
    (a : ∀ p, Leg x p) (u : Leg x p) : vertexTprod L (update a p u) = vertexTprod L a :=
  vertexTprod_congr L fun _ hq => update_of_ne (fun e => hp (by rwa [e] at hq)) _ _

/-- The tensor of all legs ignores a change away from the list. -/
theorem graphTprod_update_of_notMem {LL : List (List (S × Bool))} {p : S × Bool}
    (hp : p ∉ LL.flatten) (a : ∀ p, Leg x p) (u : Leg x p) :
    graphTprod LL (update a p u) = graphTprod LL a :=
  graphTprod_congr LL fun _ hq => update_of_ne (fun e => hp (by rwa [e] at hq)) _ _

/-- The elementary tensors at a vertex span. -/
theorem span_vertexTprod : ∀ {L : List (S × Bool)}, L.Nodup →
    Submodule.span ℂ⟦X⟧ (Set.range (vertexTprod (x := x) L)) = ⊤
  | [], _ => by
    refine eq_top_iff.2 fun (r : ℂ⟦X⟧) _ => ?_
    have h : r • vertexTprod (x := x) [] (fun _ => 0) ∈
        Submodule.span ℂ⟦X⟧ (Set.range (vertexTprod (x := x) [])) :=
      Submodule.smul_mem _ r (Submodule.subset_span ⟨_, rfl⟩)
    change r * 1 ∈ _ at h
    rwa [mul_one] at h
  | p :: L, h => by
    obtain ⟨hp, hL⟩ := List.nodup_cons.1 h
    refine eq_top_iff.2 fun (t : Leg x p ⊗[ℂ⟦X⟧] ((vertexFunctor L).obj x).M) ht => ?_
    clear ht
    induction t using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | add s t hs ht => exact Submodule.add_mem _ hs ht
    | tmul u w =>
      have hw : w ∈ Submodule.span ℂ⟦X⟧ (Set.range (vertexTprod (x := x) L)) := by
        rw [span_vertexTprod hL]; trivial
      refine (Submodule.mem_comap (f := TensorProduct.mk ℂ⟦X⟧ (Leg x p)
        ((vertexFunctor L).obj x).M u)).1 (Submodule.span_le.2 ?_ hw)
      rintro _ ⟨a, rfl⟩
      refine Submodule.subset_span ⟨update a p u, ?_⟩
      change update a p u p ⊗ₜ[ℂ⟦X⟧] vertexTprod L (update a p u) = _
      rw [update_self, vertexTprod_update_of_notMem hp]
      rfl

/-- The elementary tensors of all legs span. -/
theorem span_graphTprod : ∀ {LL : List (List (S × Bool))}, LL.flatten.Nodup →
    Submodule.span ℂ⟦X⟧ (Set.range (graphTprod (x := x) LL)) = ⊤
  | [], _ => by
    refine eq_top_iff.2 fun (r : ℂ⟦X⟧) _ => ?_
    have h : r • graphTprod (x := x) [] (fun _ => 0) ∈
        Submodule.span ℂ⟦X⟧ (Set.range (graphTprod (x := x) [])) :=
      Submodule.smul_mem _ r (Submodule.subset_span ⟨_, rfl⟩)
    change r * 1 ∈ _ at h
    rwa [mul_one] at h
  | L :: LL, h => by
    classical
    rw [List.flatten_cons, List.nodup_append] at h
    obtain ⟨hL, hLL, hd⟩ := h
    refine eq_top_iff.2 fun
      (t : ((vertexFunctor L).obj x).M ⊗[ℂ⟦X⟧] (graphFunctor LL).obj x) ht => ?_
    clear ht
    induction t using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | add s t hs ht => exact Submodule.add_mem _ hs ht
    | tmul u w =>
      have hu : u ∈ Submodule.span ℂ⟦X⟧ (Set.range (vertexTprod (x := x) L)) := by
        rw [span_vertexTprod hL]; trivial
      have hw : w ∈ Submodule.span ℂ⟦X⟧ (Set.range (graphTprod (x := x) LL)) := by
        rw [span_graphTprod hLL]; trivial
      induction hu using Submodule.span_induction with
      | zero => rw [zero_tmul]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [add_tmul]; exact Submodule.add_mem _ ha hb
      | smul r a _ ha => rw [← smul_tmul']; exact Submodule.smul_mem _ r ha
      | mem a ha =>
        obtain ⟨a, rfl⟩ := ha
        induction hw using Submodule.span_induction with
        | zero => rw [tmul_zero]; exact Submodule.zero_mem _
        | add c b _ _ hc hb => rw [tmul_add]; exact Submodule.add_mem _ hc hb
        | smul r c _ hc => rw [tmul_smul]; exact Submodule.smul_mem _ r hc
        | mem c hc =>
          obtain ⟨c, rfl⟩ := hc
          refine Submodule.subset_span ⟨fun p => if p ∈ L then a p else c p, ?_⟩
          simp only [graphTprod]
          rw [vertexTprod_congr L (b := a) fun q hq => if_pos hq,
            graphTprod_congr LL (b := c) fun q hq => if_neg fun hq' => hd q hq' q hq rfl]

/-- Linear maps out of the tensors of all legs agree if they agree on elementary tensors. -/
theorem graph_hom_ext {LL : List (List (S × Bool))} (hLL : LL.flatten.Nodup) {P : Type*}
    [AddCommGroup P] [Module ℂ⟦X⟧ P] {f g : (graphFunctor LL).obj x →ₗ[ℂ⟦X⟧] P}
    (h : ∀ a, f (graphTprod LL a) = g (graphTprod LL a)) : f = g :=
  LinearMap.ext_on (span_graphTprod hLL) (by rintro _ ⟨a, rfl⟩; exact h a)

section Lift

variable {P : Type*} [AddCommGroup P] [Module ℂ⟦X⟧ P]

/-- The linear map of a function of the legs at a vertex, the other legs being those of `a`: the
function is read on bases of the legs. -/
def vertexLift : ∀ (L : List (S × Bool)), ((∀ p, Leg x p) → P) → (∀ p, Leg x p) →
    ((vertexFunctor L).obj x).M →ₗ[ℂ⟦X⟧] P
  | [], Ψ, a => LinearMap.toSpanSingleton ℂ⟦X⟧ P (Ψ a)
  | p :: L, Ψ, a => ∑ i, vertexLift L Ψ (update a p (Module.Free.chooseBasis ℂ⟦X⟧ (Leg x p) i)) ∘ₗ
      (TensorProduct.lid ℂ⟦X⟧ _).toLinearMap ∘ₗ
        TensorProduct.map ((Module.Free.chooseBasis ℂ⟦X⟧ (Leg x p)).coord i) LinearMap.id

/-- The linear map of a function of all legs. -/
def graphLift : ∀ (LL : List (List (S × Bool))), ((∀ p, Leg x p) → P) → (∀ p, Leg x p) →
    (graphFunctor LL).obj x →ₗ[ℂ⟦X⟧] P
  | [], Ψ, a => LinearMap.toSpanSingleton ℂ⟦X⟧ P (Ψ a)
  | L :: LL, Ψ, a => TensorProduct.lift
      (vertexLift (P := (graphFunctor LL).obj x →ₗ[ℂ⟦X⟧] P) L (fun b => graphLift LL Ψ b) a)

/-- A function of all legs is linear in the leg `p`. -/
def LinearAt (Ψ : (∀ p, Leg x p) → P) (p : S × Bool) : Prop :=
  ∀ a, IsLinearMap ℂ⟦X⟧ fun u => Ψ (update a p u)

/-- The value of the linear map of a function of the legs at a vertex on an elementary tensor. -/
theorem vertexLift_tprod : ∀ {L : List (S × Bool)}, L.Nodup → ∀ {Ψ : (∀ p, Leg x p) → P},
    (∀ p ∈ L, LinearAt Ψ p) → ∀ a b : ∀ p, Leg x p,
      vertexLift L Ψ a (vertexTprod L b) = Ψ fun p => if p ∈ L then b p else a p
  | [], _, Ψ, _, a, b => by
    simp only [vertexLift, List.not_mem_nil, if_false]
    exact one_smul ℂ⟦X⟧ (Ψ a)
  | p :: L, hn, Ψ, hΨ, a, b => by
    obtain ⟨hp, hL⟩ := List.nodup_cons.1 hn
    let B := Module.Free.chooseBasis ℂ⟦X⟧ (Leg x p)
    let l : Leg x p →ₗ[ℂ⟦X⟧] P := (hΨ p (List.mem_cons_self ..)
      (fun q => if q ∈ L then b q else a q)).mk'
    have key : ∀ u, vertexLift L Ψ (update a p u) (vertexTprod L b) = l u := fun u => by
      rw [vertexLift_tprod hL fun q hq => hΨ q (List.mem_cons_of_mem p hq)]
      refine congrArg Ψ (funext fun q => ?_)
      by_cases e : q = p
      · subst e; simp [hp]
      · simp [update_of_ne e]
    calc vertexLift (p :: L) Ψ a (vertexTprod (p :: L) b)
        = ∑ i, vertexLift L Ψ (update a p (B i)) (B.coord i (b p) • vertexTprod L b) := by
          simp only [vertexLift]
          erw [LinearMap.sum_apply]
          rfl
      _ = ∑ i, B.coord i (b p) • l (B i) := by
          simp only [map_smul, key]
      _ = l (b p) := by
          conv_rhs => rw [← B.sum_repr (b p), map_sum]
          simp only [map_smul, Module.Basis.coord_apply]
      _ = _ := by
          refine congrArg Ψ (funext fun q => ?_)
          by_cases e : q = p
          · subst e; simp
          · simp [e]

/-- A combination of functions linear in a leg. -/
theorem LinearAt.comp_linear {Q : Type*} [AddCommGroup Q] [Module ℂ⟦X⟧ Q]
    {Ψ : (∀ p, Leg x p) → P} {p : S × Bool} (h : LinearAt Ψ p) (f : P →ₗ[ℂ⟦X⟧] Q) :
    LinearAt (fun a => f (Ψ a)) p :=
  fun a => (f ∘ₗ (h a).mk').isLinear

/-- The linear map of all legs is linear in the legs outside the list. -/
theorem graphLift_tprod : ∀ {LL : List (List (S × Bool))}, LL.flatten.Nodup →
    ∀ {Ψ : (∀ p, Leg x p) → P}, (∀ p, LinearAt Ψ p) → ∀ a b : ∀ p, Leg x p,
      graphLift LL Ψ a (graphTprod LL b) = Ψ fun p => if p ∈ LL.flatten then b p else a p
  | [], _, Ψ, _, a, b => by
    simp only [graphLift, List.flatten_nil, List.not_mem_nil, if_false]
    exact one_smul ℂ⟦X⟧ (Ψ a)
  | L :: LL, hn, Ψ, hΨ, a, b => by
    rw [List.flatten_cons, List.nodup_append] at hn
    obtain ⟨hL, hLL, hd⟩ := hn
    have key : ∀ c, graphLift LL Ψ c (graphTprod LL b) =
        Ψ fun p => if p ∈ LL.flatten then b p else c p := fun c => graphLift_tprod hLL hΨ c b
    have hlin : ∀ p ∈ L, LinearAt (fun c => graphLift LL Ψ c) p := fun p hp c => by
      have hp' : p ∉ LL.flatten := fun h => hd p hp p h rfl
      have e : ∀ (u : Leg x p) (b' : ∀ q, Leg x q),
          graphLift LL Ψ (update c p u) (graphTprod LL b') =
            Ψ (update (fun q => if q ∈ LL.flatten then b' q else c q) p u) := fun u b' => by
        rw [graphLift_tprod hLL hΨ]
        refine congrArg Ψ (funext fun q => ?_)
        by_cases e : q = p
        · subst e; simp [hp']
        · simp [update_of_ne e]
      constructor
      · intro u v
        refine graph_hom_ext hLL fun b' => ?_
        simp only [LinearMap.add_apply, e]
        exact (hΨ p _).map_add u v
      · intro r u
        refine graph_hom_ext hLL fun b' => ?_
        simp only [LinearMap.smul_apply, e]
        exact (hΨ p _).map_smul r u
    simp only [graphLift]
    erw [TensorProduct.lift.tmul, vertexLift_tprod hL hlin a b]
    refine (key _).trans ?_
    refine congrArg Ψ (funext fun q => ?_)
    by_cases h1 : q ∈ L
    · have h2 : q ∉ LL.flatten := fun h => hd q h1 q h rfl
      simp [h1, h2]
    · simp [h1]

end Lift

end FockRoslyModel
