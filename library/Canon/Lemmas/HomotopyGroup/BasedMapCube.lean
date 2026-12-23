import Canon.Lemmas.HomotopyGroup.CollapseOrder
import Canon.Topology.Homotopy.Basic

/-!
# Cubes of based maps out of a sphere

Let `c : I^m → K`, `m ≥ 1`, be a generalized loop that collapses exactly the boundary of the cube,
so that `K` is an `m`-sphere.  A `k`-dimensional cube of based maps `K → T` is the same as a
`(k + m)`-dimensional cube of `T`.  This gives an injective homomorphism
`π_k (Map_* (K, T)) → π_{k+m} (T)`.

## Main definitions and results

* `GenLoop.IsCollapse`: a generalized loop collapses exactly the boundary of the cube.
* `GenLoop.evalAlongHom`: the homomorphism `π_k (Map_* (K, T)) → π_{k+m} (T)`.
* `GenLoop.injective_evalAlongHom`: it is injective.
* `GenLoop.bijective_zpow_of_evalAlong`: if `T` is a sphere with fundamental loop the image of `ℓ`,
  then the class of `ℓ` generates `π_k (Map_* (K, T))` freely.
-/

open Set Topology
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace GenLoop

variable {k m : ℕ} {K T : Type*} [TopologicalSpace K] [TopologicalSpace T] {q : K} {x : T}

/-- A generalized loop that is onto and identifies two points only when both lie on the boundary of
the cube. -/
structure IsCollapse (c : Ω^ (Fin m) K q) : Prop where
  surjective : Function.Surjective c
  mem_boundary_or_eq (u u' : Fin m → I) (h : c u = c u') :
    (u ∈ Cube.boundary (Fin m) ∧ u' ∈ Cube.boundary (Fin m)) ∨ u = u'

namespace IsCollapse

theorem mem_boundary [Nonempty (Fin m)] {c : Ω^ (Fin m) K q} (hc : IsCollapse c) {u : Fin m → I}
    (h : c u = q) : u ∈ Cube.boundary (Fin m) := by
  have h₀ : (fun _ => 0 : Fin m → I) ∈ Cube.boundary (Fin m) := Cube.zero_mem_boundary
  rcases hc.mem_boundary_or_eq u (fun _ => 0) (h.trans (c.2 _ h₀).symm) with h | rfl
  exacts [h.1, h₀]

/-- The class of a collapse loop generates the homotopy group freely. -/
theorem bijective_zpow [Nonempty (Fin m)] [T2Space K] {c : Ω^ (Fin m) K q} (hc : IsCollapse c) :
    Function.Bijective fun n : ℤ => (homotopyClass c : HomotopyGroup (Fin m) K q) ^ n := by
  refine ⟨injective_zpow_homotopyClass_of_collapse c hc.surjective hc.mem_boundary_or_eq,
    fun a => ?_⟩
  induction a using Quotient.inductionOn with
  | h p =>
    exact Subgroup.mem_zpowers_iff.1
      (homotopyClass_mem_zpowers_of_collapse c hc.surjective hc.mem_boundary_or_eq p)

/-- A map on `Z × I^m` that is constant on the boundary of each cube factors through `Z × K`. -/
theorem exists_eq_comp [T2Space K] {c : Ω^ (Fin m) K q} (hc : IsCollapse c) {Z : Type*}
    [TopologicalSpace Z] (F : C(Z × (Fin m → I), T))
    (hF : ∀ z, ∀ u ∈ Cube.boundary (Fin m), F (z, u) = x) :
    ∃ G : C(Z × K, T), ∀ z u, G (z, c u) = F (z, u) := by
  have hp : IsProperMap c := c.1.continuous.isProperMap
  let Q : C(Z × (Fin m → I), Z × K) := (ContinuousMap.id Z).prodMap c.1
  have hQ : IsQuotientMap Q :=
    (isProperMap_id.prodMap hp).isClosedMap.isQuotientMap Q.continuous
      (Function.surjective_id.prodMap hc.surjective)
  have hfac : Function.FactorsThrough F Q := by
    rintro ⟨z, u⟩ ⟨z', u'⟩ h
    obtain rfl : z = z' := congrArg Prod.fst h
    rcases hc.mem_boundary_or_eq u u' (congrArg Prod.snd h) with ⟨hu, hu'⟩ | rfl
    exacts [(hF z u hu).trans (hF z u' hu').symm, rfl]
  exact ⟨hQ.lift F hfac, fun z u => congrArg (fun f : C(_, T) => f (z, u)) (hQ.lift_comp F hfac)⟩

end IsCollapse

/-- The constant map as a based map. -/
abbrev constBased (q : K) (x : T) : ContinuousMap.BasedMap q x := ⟨.const K x, rfl⟩

section

variable [LocallyCompactSpace K]

/-- A cube of based maps out of `K`, evaluated along a cube of `K`. -/
def evalAlong (c : Ω^ (Fin m) K q) (g : Ω^ (Fin k) (ContinuousMap.BasedMap q x) (constBased q x)) :
    Ω^ (Fin (k + m)) T x :=
  ⟨⟨fun u => (g fun i => u (Fin.castAdd m i)).1 (c fun j => u (Fin.natAdd k j)),
      continuous_eval.comp ((continuous_subtype_val.comp (g.1.continuous.comp
        (by fun_prop))).prodMk (c.1.continuous.comp (by fun_prop)))⟩,
    fun u ⟨i, hi⟩ => by
      induction i using Fin.addCases with
      | left i =>
        exact congrArg (fun f : ContinuousMap.BasedMap q x => f.1 _)
          (g.2 (fun i => u (Fin.castAdd m i)) ⟨i, hi⟩)
      | right j =>
        exact (congrArg (g _).1 (c.2 (fun j => u (Fin.natAdd k j)) ⟨j, hi⟩)).trans (g _).2⟩

theorem evalAlong_apply (c : Ω^ (Fin m) K q)
    (g : Ω^ (Fin k) (ContinuousMap.BasedMap q x) (constBased q x)) (u : Fin (k + m) → I) :
    evalAlong c g u = (g fun i => u (Fin.castAdd m i)).1 (c fun j => u (Fin.natAdd k j)) := rfl

theorem evalAlong_append (c : Ω^ (Fin m) K q)
    (g : Ω^ (Fin k) (ContinuousMap.BasedMap q x) (constBased q x)) (a : Fin k → I)
    (b : Fin m → I) : evalAlong c g (Fin.append a b) = (g a).1 (c b) := by
  rw [evalAlong_apply]
  simp only [Fin.append_left, Fin.append_right]

theorem Homotopic.evalAlong (c : Ω^ (Fin m) K q)
    {g g' : Ω^ (Fin k) (ContinuousMap.BasedMap q x) (constBased q x)} (h : Homotopic g g') :
    Homotopic (evalAlong c g) (evalAlong c g') := by
  obtain ⟨H⟩ := h
  exact ⟨{
    toFun := fun p => (H (p.1, fun i => p.2 (Fin.castAdd m i))).1 (c fun j => p.2 (Fin.natAdd k j))
    continuous_toFun := continuous_eval.comp ((continuous_subtype_val.comp (H.continuous.comp
      (by fun_prop))).prodMk (c.1.continuous.comp (by fun_prop)))
    map_zero_left := fun u => congrArg (fun f : ContinuousMap.BasedMap q x => f.1 _)
      (H.apply_zero _)
    map_one_left := fun u => congrArg (fun f : ContinuousMap.BasedMap q x => f.1 _)
      (H.apply_one _)
    prop' := fun t u ⟨i, hi⟩ => by
      induction i using Fin.addCases with
      | left i =>
        exact congrArg (fun f : ContinuousMap.BasedMap q x => f.1 _)
          (H.eq_fst t (x := fun i => u (Fin.castAdd m i)) ⟨i, hi⟩)
      | right j =>
        have hc : c (fun j => u (Fin.natAdd k j)) = q := c.2 _ ⟨j, hi⟩
        exact (congrArg (H _).1 hc).trans ((H _).2.trans
          ((congrArg (g _).1 hc).trans (g _).2).symm) }⟩

/-- Cubes of based maps are homotopic when the cubes made from them are. -/
theorem Homotopic.of_evalAlong [T2Space K] {c : Ω^ (Fin m) K q} (hc : IsCollapse c)
    [Nonempty (Fin m)]
    {g g' : Ω^ (Fin k) (ContinuousMap.BasedMap q x) (constBased q x)}
    (h : Homotopic (GenLoop.evalAlong c g) (GenLoop.evalAlong c g')) : Homotopic g g' := by
  obtain ⟨H⟩ := h
  have hb (a : Fin k → I) (b : Fin m → I)
      (h : a ∈ Cube.boundary (Fin k) ∨ b ∈ Cube.boundary (Fin m)) :
      Fin.append a b ∈ Cube.boundary (Fin (k + m)) := by
    obtain ⟨i, hi⟩ | ⟨j, hj⟩ := h
    exacts [⟨Fin.castAdd m i, by simpa using hi⟩, ⟨Fin.natAdd k j, by simpa using hj⟩]
  obtain ⟨G, hG⟩ := hc.exists_eq_comp (x := x) (Z := I × (Fin k → I))
    ⟨fun p => H (p.1.1, Fin.append p.1.2 p.2), H.continuous.comp
      (continuous_fst.fst.prodMk ((Fin.continuous_append k m).comp
        (continuous_fst.snd.prodMk continuous_snd)))⟩
    fun z u hu => (H.eq_fst z.1 (hb z.2 u (.inr hu))).trans
      ((GenLoop.evalAlong c g).2 _ (hb z.2 u (.inr hu)))
  have hq : c (fun _ => 0) = q := c.2 _ Cube.zero_mem_boundary
  have hG' (s : I) (a : Fin k → I) : G.curry (s, a) q = x := by
    rw [← hq]
    exact (hG (s, a) _).trans ((H.eq_fst s (hb a _ (.inr Cube.zero_mem_boundary))).trans
      ((GenLoop.evalAlong c g).2 _ (hb a _ (.inr Cube.zero_mem_boundary))))
  have key {s : I} {a : Fin k → I} {f : ContinuousMap.BasedMap q x}
      (hf : ∀ b, H (s, Fin.append a b) = f.1 (c b)) :
      (⟨G.curry (s, a), hG' s a⟩ : ContinuousMap.BasedMap q x) = f :=
    Subtype.ext <| ContinuousMap.ext fun y => by
      obtain ⟨b, rfl⟩ := hc.surjective y
      exact (hG (s, a) b).trans (hf b)
  exact ⟨{
    toFun := fun p => ⟨G.curry p, hG' p.1 p.2⟩
    continuous_toFun := G.curry.continuous.subtype_mk _
    map_zero_left := fun a => key fun b => (H.apply_zero _).trans (evalAlong_append c g a b)
    map_one_left := fun a => key fun b => (H.apply_one _).trans (evalAlong_append c g' a b)
    prop' := fun s a ha => key fun b =>
      (H.eq_fst s (hb a b (.inl ha))).trans (evalAlong_append c g a b) }⟩

omit [LocallyCompactSpace K] in
theorem update_comp_castAdd (u : Fin (k + m) → I) (i : Fin k) (s : I) :
    (fun j => Function.update u (Fin.castAdd m i) s (Fin.castAdd m j)) =
      Function.update (fun j => u (Fin.castAdd m j)) i s := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · rw [Function.update_of_ne h, Function.update_of_ne (by simpa using h)]

theorem evalAlong_transAt (c : Ω^ (Fin m) K q) (i : Fin k)
    (g g' : Ω^ (Fin k) (ContinuousMap.BasedMap q x) (constBased q x)) :
    evalAlong c (transAt i g g') =
      transAt (Fin.castAdd m i) (evalAlong c g) (evalAlong c g') := by
  have e (u : Fin (k + m) → I) (s : I) :
      (fun j => Function.update u (Fin.castAdd m i) s (Fin.natAdd k j)) =
        fun j => u (Fin.natAdd k j) :=
    funext fun j => Function.update_of_ne (fun h => by
      have := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega) _ _
  refine GenLoop.ext _ _ fun u => ?_
  simp only [evalAlong_apply, transAt, GenLoop.coe_copy, update_comp_castAdd, e]
  split_ifs <;> rfl

/-- The homomorphism `π_k (Map_* (K, T)) → π_{k+m} (T)`. -/
def evalAlongHom (c : Ω^ (Fin m) K q) (x : T) [Nonempty (Fin k)] [Nonempty (Fin (k + m))] :
    HomotopyGroup (Fin k) (ContinuousMap.BasedMap q x) (constBased q x) →*
      HomotopyGroup (Fin (k + m)) T x :=
  let f : HomotopyGroup (Fin k) (ContinuousMap.BasedMap q x) (constBased q x) →
      HomotopyGroup (Fin (k + m)) T x :=
    Quotient.map' (s₁ := Homotopic.setoid _ _) (s₂ := Homotopic.setoid _ _) (evalAlong c)
      fun _ _ h => Homotopic.evalAlong c h
  MonoidHom.mk' f fun a b => by
    induction a, b using Quotient.inductionOn₂ with
    | h g g' =>
      let i : Fin k := Classical.arbitrary _
      exact (congrArg f (homotopyClass_transAt i g' g).symm).trans
        ((congrArg homotopyClass (evalAlong_transAt c i g' g)).trans (homotopyClass_transAt _ _ _))

theorem injective_evalAlongHom [T2Space K] {c : Ω^ (Fin m) K q} (hc : IsCollapse c)
    [Nonempty (Fin m)] [Nonempty (Fin k)] [Nonempty (Fin (k + m))] :
    Function.Injective (evalAlongHom c x (k := k)) := by
  intro a b h
  induction a, b using Quotient.inductionOn₂ with
  | h g g' => exact homotopyClass_eq_iff.2 (.of_evalAlong hc (homotopyClass_eq_iff.1 h))

/-- If the cube of `T` made from `ℓ` collapses exactly the boundary, the class of `ℓ` generates the
homotopy group of the based maps freely. -/
theorem bijective_zpow_of_evalAlong [T2Space K] [T2Space T] {c : Ω^ (Fin m) K q}
    (hc : IsCollapse c) [Nonempty (Fin m)] [Nonempty (Fin k)]
    {ℓ : Ω^ (Fin k) (ContinuousMap.BasedMap q x) (constBased q x)}
    (hℓ : IsCollapse (evalAlong c ℓ)) :
    Function.Bijective fun n : ℤ =>
      (homotopyClass ℓ : HomotopyGroup (Fin k) (ContinuousMap.BasedMap q x) _) ^ n := by
  have : Nonempty (Fin (k + m)) := ⟨Fin.castAdd m (Classical.arbitrary _)⟩
  have e (n : ℤ) : evalAlongHom c x (homotopyClass ℓ ^ n) = homotopyClass (evalAlong c ℓ) ^ n :=
    map_zpow _ _ n
  refine ⟨fun n n' h => hℓ.bijective_zpow.injective ?_, fun a => ?_⟩
  · exact (e n).symm.trans ((congrArg (evalAlongHom c x) h).trans (e n'))
  · obtain ⟨n, hn⟩ := hℓ.bijective_zpow.surjective (evalAlongHom c x a)
    exact ⟨n, injective_evalAlongHom hc ((e n).trans hn)⟩

end

end GenLoop

end
