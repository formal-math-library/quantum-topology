import Canon.FurtherTheory.CubesProduct
import Canon.FurtherTheory.IntervalModules
import Canon.Lemmas.ChainFactorization.ModuleEnvelopeEdges
import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal
import Canon.Lemmas.InfinityCat.CoCartesianPreserveLifts

/-!
# Products and colours of coCartesian edges of unions of cubes

The product of families of unions of cubes lies over the smash product and takes a coCartesian
edge and a point to a coCartesian edge.  The colours of unions of intervals lie over the members
and take coCartesian edges to coCartesian edges.  Both are tested on the edges to unions.

## Main results

* `FurtherTheory.cubesProduct_comp_proj`, `FurtherTheory.intervalModules_comp_moduleEnvelope`.
* `FurtherTheory.isCoCartesianEdge_cubesProduct_σ`.
* `FurtherTheory.isCoCartesianEdge_intervalModules`.
-/

universe w

open CategoryTheory FactorizationHomology InfinityCat ChainFactorization Opposite MonoidalCategory
open Simplicial SSet

noncomputable section

namespace FurtherTheory

open CubePairs LittleIntervals

variable {k l n : ℕ} (h : k + l = n)

variable {X X' : FrFam.{w} k} {Y Y' : FrFam.{w} l} in
/-- The index map of a product of morphisms is the smash product of the index maps. -/
theorem index_pairHom (f : X ⟶ X') (hf : FrFam.Hom.IsRectilinear f) (g : Y ⟶ Y')
    (hg : FrFam.Hom.IsRectilinear g) :
    (FrFam.indexFunctor n).map (pairHom h f hf g hg) = pairIndex f g :=
  funext fun _ => FrFam.Slot.index_ofOption (Y := pairFam n X' Y') _ _
    fun _ hz => pairData_ne_none h hf hg hz

/-- The product of families of unions of cubes lies over the smash product of their members. -/
theorem cubesProduct_comp_proj :
    cubesProduct.{w} h ≫ cubeFamilies.proj n =
      smashProj (cubeFamilies.proj k) (cubeFamilies.proj l) := by
  ext Δ p
  obtain ⟨S, T⟩ := p
  change CoherentNerve.toNerveApp (FrFam.isConstantOnEdges_indexFunctor n) Δ.unop.len
      (pairSimplex h S T) =
    CategoryTheory.Functor.prod'
      (CoherentNerve.toNerveApp (FrFam.isConstantOnEdges_indexFunctor k) Δ.unop.len S.1)
      (CoherentNerve.toNerveApp (FrFam.isConstantOnEdges_indexFunctor l) Δ.unop.len T.1) ⋙
        FinPtd.smash
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j hij => heq_of_eq ?_
  let p₀ : (⟨⟨i⟩⟩ : SimplicialThickening (ULift (Fin (Δ.unop.len + 1)))) ⟶ ⟨⟨j⟩⟩ :=
    CoherentNerve.edgePath (⟨i⟩ : ULift (Fin (Δ.unop.len + 1))) ⟨j⟩ (leOfHom hij)
  have hf := FrFam.homEquiv'_symm_eq
    ((S.1.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app _ (SimplicialCategory.homEquiv' _ _ p₀))
  have hg := FrFam.homEquiv'_symm_eq
    ((T.1.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app _ (SimplicialCategory.homEquiv' _ _ p₀))
  have hF := FrFam.homEquiv'_symm_eq
    (((pairSimplex h S T).map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app _ (SimplicialCategory.homEquiv' _ _ p₀))
  change (FrFam.indexFunctor n).map ((CoherentNerve.underlying (pairSimplex h S T)).map p₀) = _
  refine (congrArg (FrFam.indexFunctor n).map
    ((CoherentNerve.underlying_map _ _).trans hF)).trans ?_
  refine (index_pairHom h _ _ _ _).trans ?_
  unfold pairIndex
  exact congrArg₂ (fun f g => FinPtd.smash.map
    (((FrFam.indexFunctor k).map f, (FrFam.indexFunctor l).map g) :
      ((FrFam.indexFunctor k).obj (S.1.obj ⟨⟨i⟩⟩), (FrFam.indexFunctor l).obj (T.1.obj ⟨⟨i⟩⟩)) ⟶
        ((FrFam.indexFunctor k).obj (S.1.obj ⟨⟨j⟩⟩), (FrFam.indexFunctor l).obj (T.1.obj ⟨⟨j⟩⟩))))
    (hf.symm.trans (CoherentNerve.underlying_map _ _).symm)
    (hg.symm.trans (CoherentNerve.underlying_map _ _).symm)

/-- The colours of unions of intervals lie over their members. -/
theorem intervalModules_comp_moduleEnvelope :
    intervalModules.{w} ≫ moduleEnvelope = cubeFamilies.proj 1 := by
  rw [intervalModules, Category.assoc, Iso.inv_comp_eq, RectFam.nerveIso_hom_comp_proj]
  ext Δ S
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The edge of a morphism of families of unions of cubes. -/
abbrev edgeOf {X Y : FrFam.{w} n} (f : X ⟶ Y)
    (hm : (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈
      (cubeFamilies.{w} n).obj (op ⦋1⦌)) : (cubeFamilies.{w} n : SSet.{w}) _⦋1⦌ :=
  ⟨_, hm⟩

/-- On edges the product is the product of morphisms. -/
theorem cubesProduct_app_edge {X X' : FrFam.{w} k} (f : X ⟶ X') (hf : FrFam.Hom.IsRectilinear f)
    (hm : (FrOp.ofNerve k).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈
      (cubeFamilies.{w} k).obj (op ⦋1⦌)) {Y Y' : FrFam.{w} l} (g : Y ⟶ Y')
    (hg : FrFam.Hom.IsRectilinear g)
    (hm' : (FrOp.ofNerve l).app (op ⦋1⦌) (ComposableArrows.mk₁ g) ∈
      (cubeFamilies.{w} l).obj (op ⦋1⦌)) :
    ((cubesProduct h).app (op ⦋1⦌) (edgeOf f hm, edgeOf g hm')).1 =
      (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (pairHom h f hf g hg)) := by
  refine (CoherentNerve.eq_ofOrderFunctor_mk₁ _).trans ?_
  let p₀ : (⟨⟨(0 : Fin 2)⟩⟩ : SimplicialThickening (ULift (Fin 2))) ⟶ ⟨⟨(1 : Fin 2)⟩⟩ :=
    CoherentNerve.edgePath (⟨0⟩ : ULift (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))
  have he : ∀ {m : ℕ} {A B : FrFam.{w} m} (φ : A ⟶ B),
      (CoherentNerve.underlying ((FrOp.ofNerve m).app (op ⦋1⦌) (ComposableArrows.mk₁ φ))).map p₀ =
        φ := fun φ =>
    FrOp.ofNerve_app_mk₁_injective (CoherentNerve.eq_ofOrderFunctor_mk₁ _).symm
  refine congrArg (fun φ => (FrOp.ofNerve.{w} n).app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) ?_
  refine ((CoherentNerve.underlying_map _ _).trans (FrFam.homEquiv'_symm_eq _)).trans ?_
  let q := SimplicialCategory.homEquiv'
    (⟨⟨(0 : Fin 2)⟩⟩ : SimplicialThickening (ULift (Fin 2))) ⟨⟨(1 : Fin 2)⟩⟩ p₀
  exact pairPath_eq h (edgeOf f hm) (edgeOf g hm') q _
    ((FrFam.homEquiv'_symm_eq (((edgeOf f hm).1.map ⟨⟨(0 : Fin 2)⟩⟩ ⟨⟨(1 : Fin 2)⟩⟩).app _
      q)).symm.trans (((CoherentNerve.underlying_map _ p₀).symm).trans (he f)))
    ((FrFam.homEquiv'_symm_eq (((edgeOf g hm').1.map ⟨⟨(0 : Fin 2)⟩⟩ ⟨⟨(1 : Fin 2)⟩⟩).app _
      q)).symm.trans (((CoherentNerve.underlying_map _ p₀).symm).trans (he g))) hf hg

/-- Every edge has the source and the image in pointed sets of an edge to unions. -/
theorem exists_union_edge (e : (cubeFamilies.{w} n : SSet.{w}) _⦋1⦌) :
    ∃ (m l : ℕ) (c : Fin m → ℕ) (N : Fin l → ℕ) (α : Fin m → Option (Fin l))
      (u : ∀ j, (Σ i : {i // α i = some j}, Fin (c i)) ≃ Fin (N j)),
      (cubeFamilies.{w} n : SSet.{w}).δ 1 e = (cubeFamilies.{w} n : SSet.{w}).δ 1
          (edgeOf (RectFam.unionHom.{w} u).1 (RectFam.unionHom_mem_cubeFamilies u)) ∧
        (cubeFamilies.proj n).app _
            (edgeOf (RectFam.unionHom.{w} u).1 (RectFam.unionHom_mem_cubeFamilies u)) =
          (cubeFamilies.proj n).app _ e := by
  obtain ⟨v, hv⟩ : ∃ v, (cubeFamilies.{w} n : SSet.{w}).δ 1 e = v := ⟨_, rfl⟩
  obtain ⟨v, hm⟩ := v
  obtain ⟨X, rfl⟩ : ∃ X : FrFam.{w} n, v = FrOp.vertex X := ⟨_, (FrOp.vertex_family v).symm⟩
  obtain ⟨⟨m⟩, P⟩ := X
  obtain ⟨c, rfl⟩ : ∃ c : Fin m → ℕ, P = fun i => Sum.inl (c i) := by
    choose c hc using (vertex_mem_cubeFamilies_iff _).1 hm
    exact ⟨c, funext hc⟩
  have hf : NFin.δ 1 ((cubeFamilies.proj n).app _ e) = NFin.pt m :=
    ((δ_naturality_apply (cubeFamilies.proj n) (1 : Fin 2) e).symm.trans
      (congrArg ((cubeFamilies.proj n).app _) hv)).trans (FrOp.proj_vertex _)
  obtain ⟨l, α, hα⟩ := NFin.exists_mk₁_of_δ_one _ hf
  let N : Fin l → ℕ := fun j => ∑ i with α i = some j, c i
  have u : ∀ j, (Σ i : {i // α i = some j}, Fin (c i)) ≃ Fin (∑ i with α i = some j, c i) :=
      fun j =>
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      exact Finset.sum_subtype_eq_sum_filter (f := c) (p := fun i => α i = some j) ▸
        (Finset.sum_congr (by ext; simp) fun _ _ => rfl))
  refine ⟨m, l, c, N, α, u, hv.trans (Subtype.ext (FrOp.δ_one_ofNerve_app_mk₁ _).symm), ?_⟩
  refine ((FrOp.proj_app_edge _).trans ?_).trans hα.symm
  exact congrArg ComposableArrows.mk₁ (RectFam.index_unionHom u)

/-- The colours of unions of intervals take coCartesian edges to coCartesian edges. -/
theorem isCoCartesianEdge_intervalModules (e : (cubeFamilies.{w} 1 : SSet.{w}) _⦋1⦌)
    (he : IsCoCartesianEdge (cubeFamilies.proj 1) e) :
    IsCoCartesianEdge moduleEnvelope (intervalModules.app _ e) := by
  obtain ⟨m, l, c, N, α, u, hs, hb⟩ := exists_union_edge e
  refine isCoCartesianEdge_app_of_same_source (isCoCartesianFibration_cubeFamilies 1)
    (innerFibration_nerveMap ModuleFamily.indexFunctor) he
    (RectFam.isCoCartesianEdge_unionHom u) hs hb ?_
  have hin : RectFam.nerveIso.inv.app (op ⦋1⦌)
      (edgeOf (RectFam.unionHom.{w} (n := 1) u).1 (RectFam.unionHom_mem_cubeFamilies u)) =
      (CoherentNerve.ofNerve (RectFam.{w} 1)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (RectFam.unionHom u)) := by
    rw [← show RectFam.nerveIso.hom.app (op ⦋1⦌) ((CoherentNerve.ofNerve (RectFam.{w} 1)).app _
        (ComposableArrows.mk₁ (RectFam.unionHom u))) =
      edgeOf (RectFam.unionHom.{w} (n := 1) u).1 (RectFam.unionHom_mem_cubeFamilies u) from
        Subtype.ext (RectFam.nerveMap_app_edge _)]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app RectFam.nerveIso.hom_inv_id _) _
  have himg : intervalModules.app (op ⦋1⦌)
      (edgeOf (RectFam.unionHom.{w} (n := 1) u).1 (RectFam.unionHom_mem_cubeFamilies u)) =
      ComposableArrows.mk₁ (operation (RectFam.unionHom u)) := by
    refine (congrArg
      (CoherentNerve.toNerveApp isConstantOnEdges_intervalModulesFunctor 1) hin).trans
      ((CoherentNerve.toNerveApp_ofOrderFunctor _ _ _).trans ?_)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [himg]
  have hσ : ∀ b : Σ j : Fin l, Fin (N j), ∀ a : Σ i : Fin m, Fin (c i),
      pointImage (RectFam.unionHom.{w} (n := 1) u).1 (a, middle) = some (b, middle) ↔
        ∃ hi : α a.1 = some b.1, u b.1 ⟨⟨a.1, hi⟩, a.2⟩ = b.2 := by
    rintro ⟨j, d⟩ ⟨i, c'⟩
    change slotImage (RectFam.unionSlot.{w} u i) (c', middle) = _ ↔ _
    constructor
    · intro hp
      have hidx := RectFam.index_unionSlot.{w} (n := 1) u i
      obtain ⟨j', hi⟩ : ∃ j', α i = some j' := by
        rcases hs : RectFam.unionSlot.{w} (n := 1) u i with v | s
        · rw [hs] at hp
          exact (Option.some_ne_none _ hp.symm).elim
        · rw [hs] at hidx
          exact ⟨_, hidx.symm⟩
      rw [RectFam.unionSlot_of_some u hi] at hp
      obtain ⟨hjd, -⟩ := Prod.mk.inj (Option.some.inj hp)
      obtain ⟨rfl, hd⟩ := Sigma.mk.inj hjd
      exact ⟨hi, eq_of_heq hd⟩
    · rintro ⟨hi, hd⟩
      rw [RectFam.unionSlot_of_some u hi]
      change some ((⟨j, u j ⟨⟨i, hi⟩, c'⟩⟩ : Σ j, Fin (N j)), middle) = _
      rw [show u j ⟨⟨i, hi⟩, c'⟩ = d from hd]
  let ι : Fin (modulesOf (RectFam.cubes.{w} (n := 1) N)).points.1 →
      Fin (modulesOf (RectFam.cubes.{w} (n := 1) c)).points.1 := fun b =>
    finSigmaFinEquiv ⟨((u _).symm (finSigmaFinEquiv.symm b).2).1.1,
      ((u _).symm (finSigmaFinEquiv.symm b).2).2⟩
  refine ModuleFamily.isCoCartesianEdge_of_fibre_singleton _ ι fun b => ?_
  refine fibre_eq _ b (List.pairwise_singleton _ _) fun a => ?_
  rw [List.mem_singleton]
  constructor
  · rintro rfl
    have := (hσ (finSigmaFinEquiv.symm b) ⟨((u _).symm (finSigmaFinEquiv.symm b).2).1.1,
      ((u _).symm (finSigmaFinEquiv.symm b).2).2⟩).2 ⟨((u _).symm (finSigmaFinEquiv.symm b).2).1.2,
        Equiv.apply_symm_apply _ _⟩
    change (pointImage _ (finSigmaFinEquiv.symm (finSigmaFinEquiv _), middle)).map _ = _
    rw [Equiv.symm_apply_apply]
    exact (congrArg (Option.map _) this).trans (congrArg some (finSigmaFinEquiv.apply_symm_apply b))
  · intro ha
    obtain ⟨z, hz, -⟩ := middleImage_eq ha
    obtain ⟨hi, hd⟩ := (hσ (finSigmaFinEquiv.symm b) (finSigmaFinEquiv.symm a)).1 (by
      obtain ⟨σ, hσ'⟩ := exists_rect_pointImage (RectFam.unionHom.{w} (n := 1) u).2 hz
      have key : z = middle := by
        have hidx : α (finSigmaFinEquiv.symm a).1 = some (finSigmaFinEquiv.symm b).1 :=
          (RectFam.index_unionSlot.{w} (n := 1) u _).symm.trans
            ((map_pointImage (RectFam.unionHom.{w} (n := 1) u).2
              (finSigmaFinEquiv.symm a, middle)).symm.trans (congrArg (Option.map _) hz))
        have hz' := hz
        change slotImage (RectFam.unionSlot.{w} u _) _ = _ at hz'
        rw [RectFam.unionSlot_of_some u hidx] at hz'
        exact (congrArg Prod.snd (Option.some.inj hz')).symm
      exact hz.trans (congrArg (fun t => some (finSigmaFinEquiv.symm b, t)) key))
    refine (finSigmaFinEquiv.apply_symm_apply a).symm.trans (congrArg finSigmaFinEquiv ?_)
    have hs := congrArg (u _).symm hd
    rw [Equiv.symm_apply_apply] at hs
    exact congrArg (fun p : Σ i : {i // α i = some (finSigmaFinEquiv.symm b).1}, Fin (c i) =>
      (⟨p.1.1, p.2⟩ : Σ i, Fin (c i))) hs

/-- The product of a coCartesian edge with a point is coCartesian. -/
theorem isCoCartesianEdge_cubesProduct_σ (e : (cubeFamilies.{w} k : SSet.{w}) _⦋1⦌)
    (he : IsCoCartesianEdge (cubeFamilies.proj k) e)
    (x : (cubeFamilies.{w} l : SSet.{w}) _⦋0⦌) :
    IsCoCartesianEdge (cubeFamilies.proj n)
      ((cubesProduct h).app _ (e, (cubeFamilies.{w} l : SSet.{w}).σ 0 x)) := by
  obtain ⟨m, m', c, N, α, u, hs, hb⟩ := exists_union_edge e
  let T : (cubeFamilies.{w} k : SSet.{w}) ⟶ (cubeFamilies.{w} n : SSet.{w}) :=
    CartesianMonoidalCategory.lift (𝟙 _) (SSet.const x) ≫ cubesProduct h
  have hT : ∀ e' : (cubeFamilies.{w} k : SSet.{w}) _⦋1⦌,
      T.app _ e' = (cubesProduct h).app _ (e', (cubeFamilies.{w} l : SSet.{w}).σ 0 x) := fun e' =>
    congrArg (fun z => (cubesProduct h).app _ (e', z))
      (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => (cubeFamilies.{w} l : SSet.{w}).map θ.op x)
        (Subsingleton.elim _ _))
  rw [← hT]
  have hq : InnerFibration (cubeFamilies.proj.{w} n) := (isCoCartesianFibration_cubeFamilies n).1
  refine isCoCartesianEdge_app_of_same_source (T := T) (isCoCartesianFibration_cubeFamilies k) hq
    he (RectFam.isCoCartesianEdge_unionHom u) hs hb ?_
  refine (congrArg (IsCoCartesianEdge (cubeFamilies.proj.{w} n))
    (hT (edgeOf (RectFam.unionHom.{w} u).1 (RectFam.unionHom_mem_cubeFamilies u)))).mpr ?_
  obtain ⟨v, hv⟩ := x
  obtain ⟨X, rfl⟩ : ∃ X : FrFam.{w} l, v = FrOp.vertex X := ⟨_, (FrOp.vertex_family v).symm⟩
  obtain ⟨⟨b⟩, P⟩ := X
  obtain ⟨r, rfl⟩ : ∃ r : Fin b → ℕ, P = fun i => Sum.inl (r i) := by
    choose r hr using (vertex_mem_cubeFamilies_iff _).1 hv
    exact ⟨r, funext hr⟩
  let R : RectFam.{w} l := RectFam.cubes r
  have hid : FrFam.Hom.IsRectilinear (𝟙 R.1) := R.2
  have hm : (FrOp.ofNerve l).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 R.1)) ∈
      (cubeFamilies.{w} l).obj (op ⦋1⦌) :=
    edge_mem_cubeFamilies _ (fun i => ⟨r i, rfl⟩) (fun i => ⟨r i, rfl⟩) hid
  have hσ : (cubeFamilies.{w} l : SSet.{w}).σ 0
      (⟨_, hv⟩ : (cubeFamilies.{w} l : SSet.{w}) _⦋0⦌) = edgeOf (𝟙 R.1) hm :=
    Subtype.ext ((σ_naturality_apply (FrOp.ofNerve.{w} l) 0
      (ComposableArrows.mk₀ R.1)).symm.trans (congrArg _ (nerve.σ₀_mk₀_eq _)))
  rw [hσ]
  let c' : Fin (m * b) → ℕ := fun z => c (finProdFinEquiv.symm z).1 * r (finProdFinEquiv.symm z).2
  let N' : Fin (m' * b) → ℕ := fun z => N (finProdFinEquiv.symm z).1 * r (finProdFinEquiv.symm z).2
  let α' : Fin (m * b) → Option (Fin (m' * b)) := fun z =>
    (α (finProdFinEquiv.symm z).1).map fun j => finProdFinEquiv (j, (finProdFinEquiv.symm z).2)
  have hα : ∀ {z z'}, α' z = some z' → α (finProdFinEquiv.symm z).1 =
      some (finProdFinEquiv.symm z').1 ∧
        (finProdFinEquiv.symm z).2 = (finProdFinEquiv.symm z').2 := by
    intro z z' hz
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hz
    rw [Equiv.symm_apply_apply]
    exact ⟨hj, rfl⟩
  let f : ∀ z' : Fin (m' * b),
      (Σ z : {z // α' z = some z'}, Fin (c' z)) → Fin (N' z') := fun z' p =>
    finProdFinEquiv (u _ ⟨⟨_, (hα p.1.2).1⟩, (finProdFinEquiv.symm p.2).1⟩,
      (finProdFinEquiv.symm p.2).2.cast (congrArg r (hα p.1.2).2))
  have hf : ∀ z', Function.Bijective (f z') := fun z' => by
    constructor
    · rintro ⟨⟨z₁, h₁⟩, c₁⟩ ⟨⟨z₂, h₂⟩, c₂⟩ hp
      obtain ⟨hp₁, hp₂⟩ := Prod.mk.inj (finProdFinEquiv.injective hp)
      have hi := congrArg (fun p : Σ i : {i // α i = some _}, Fin (c i) => p.1.1)
        ((u _).injective hp₁)
      obtain rfl : z₁ = z₂ := finProdFinEquiv.symm.injective
        (Prod.ext hi ((hα h₁).2.trans (hα h₂).2.symm))
      obtain ⟨-, hc⟩ := Sigma.mk.inj ((u _).injective hp₁)
      exact congrArg (Sigma.mk _) (finProdFinEquiv.symm.injective
        (Prod.ext (eq_of_heq hc) (Fin.cast_injective _ hp₂)))
    · intro d
      obtain ⟨⟨⟨i, hi⟩, c₀⟩, hd⟩ := (u _).surjective (finProdFinEquiv.symm d).1
      let z := finProdFinEquiv (i, (finProdFinEquiv.symm z').2)
      have hz : α' z = some z' := by
        change Option.map _ (α (finProdFinEquiv.symm (finProdFinEquiv _)).1) = _
        rw [Equiv.symm_apply_apply, hi]
        exact congrArg some (finProdFinEquiv.apply_symm_apply z')
      have hzi : (finProdFinEquiv.symm z).1 = i := by rw [Equiv.symm_apply_apply]
      have hzr : (finProdFinEquiv.symm z).2 = (finProdFinEquiv.symm z').2 := by
        rw [Equiv.symm_apply_apply]
      refine ⟨⟨⟨z, hz⟩, finProdFinEquiv (c₀.cast (congrArg c hzi.symm),
        (finProdFinEquiv.symm d).2.cast (congrArg r hzr.symm))⟩, ?_⟩
      change finProdFinEquiv _ = d
      refine (congrArg finProdFinEquiv (Prod.ext ?_ ?_)).trans (finProdFinEquiv.apply_symm_apply d)
      · refine Eq.trans ?_ hd
        refine congrArg (u _) ?_
        have gen : ∀ {i₁ i₂ : Fin m} (e₁ : α i₁ = some (finProdFinEquiv.symm z').1)
            (e₂ : α i₂ = some (finProdFinEquiv.symm z').1) (hh : i₁ = i₂) (c₁ : Fin (c i₁))
            (c₂ : Fin (c i₂)), (c₁ : ℕ) = c₂ → (⟨⟨i₁, e₁⟩, c₁⟩ :
              Σ i : {i // α i = some (finProdFinEquiv.symm z').1}, Fin (c i)) = ⟨⟨i₂, e₂⟩, c₂⟩ := by
          intro i₁ i₂ e₁ e₂ hh c₁ c₂ hc
          subst hh
          rw [Fin.ext hc]
        refine gen _ hi hzi _ _ ?_
        exact congrArg
          (fun p : Fin (c (finProdFinEquiv.symm z).1) × Fin (r (finProdFinEquiv.symm z).2)
          => (p.1 : ℕ)) (Equiv.symm_apply_apply finProdFinEquiv _)
      · refine Fin.ext ?_
        exact congrArg
          (fun p : Fin (c (finProdFinEquiv.symm z).1) × Fin (r (finProdFinEquiv.symm z).2)
          => (p.2 : ℕ)) (Equiv.symm_apply_apply finProdFinEquiv _)
  let u' := fun z' => Equiv.ofBijective (f z') (hf z')
  have hpair : pairHom h (RectFam.unionHom.{w} (n := k) u).1 (RectFam.unionHom u).2 (𝟙 R.1) hid =
      (RectFam.unionHom.{w} (n := n) u').1 := by
    have hi : pairIndex (RectFam.unionHom.{w} (n := k) u).1 (𝟙 R.1) = α' := by
      funext z
      change Option.bind ((FrFam.indexFunctor k).map _ _) (fun i => Option.map _
        ((FrFam.indexFunctor l).map (𝟙 R.1) _)) = _
      rw [(FrFam.indexFunctor l).map_id,
        show (FrFam.indexFunctor k).map (RectFam.unionHom.{w} (n := k) u).1 = α from
          RectFam.index_unionHom u]
      exact Option.map_eq_bind.symm
    refine Subtype.ext (funext fun z => ?_)
    change FrFam.Slot.ofOption (pairIndex (RectFam.unionHom.{w} (n := k) u).1 (𝟙 R.1) z) _ =
      RectFam.unionSlot u' z
    rcases hz : α' z with _ | z'
    · rw [congrFun hi z, hz]
      have h0 := RectFam.index_unionSlot.{w} (n := n) u' z
      rw [hz] at h0
      rcases hs : RectFam.unionSlot.{w} (n := n) u' z with v | s
      · rfl
      · rw [hs] at h0
        exact (Option.some_ne_none _ h0).elim
    · rw [congrFun hi z, hz, RectFam.unionSlot_of_some u' hz]
      obtain ⟨hx, hy⟩ := pairIndex_eq_some ((congrFun hi z).trans hz)
      refine FrFam.Slot.ofOption_some_of_eq_some ((pairData_eq h (RectFam.unionHom u).2 hid hx
        hy).trans (congrArg some ?_))
      have e₁ := slotEmb_eq hx (RectFam.unionSlot_of_some u (hα hz).1)
      refine Emb1.eq_of_isRect_of_map_eq (isRect_pairPieceEmb h _ _ _ _)
        (Emb1.isRect_inclCubes _ _) (ContinuousMap.ext fun p => ?_)
      obtain ⟨q, y⟩ := p
      have gen : ∀ {bq : Fin b} (hzr : (finProdFinEquiv.symm z).2 = bq)
          (hy : (((𝟙 R.1 : R.1 ⟶ R.1)).1 (finProdFinEquiv.symm z).2).index = some bq)
          (cy : Cube l) (d : Fin (r (finProdFinEquiv.symm z).2)),
          (slotEmb _ hy).map (d, cy) = (d.cast (congrArg r hzr), cy) := by
        intro bq hzr hy cy d
        subst hzr
        rw [slotEmb_eq hy rfl]
        rfl
      have hr₁ := rectCoeffs_eq (slotEmb _ hx) (isRect_slotEmb ((RectFam.unionHom u).2 _) hx)
        (c := (finProdFinEquiv.symm q).1) (c' := u _ ⟨⟨_, (hα hz).1⟩, (finProdFinEquiv.symm q).1⟩)
        (ρ := RectMap.one) fun y => by
          rw [e₁, RectMap.apply_one]
          exact Emb1.inclCubes_map_apply _ _ _ _
      have hr₂ := rectCoeffs_eq (slotEmb _ hy) (isRect_slotEmb (hid _) hy)
        (c := (finProdFinEquiv.symm q).2)
        (c' := (finProdFinEquiv.symm q).2.cast (congrArg r (hα hz).2))
        (ρ := RectMap.one) fun y => by
          rw [RectMap.apply_one]
          exact gen (hα hz).2 hy y _
      change (finProdFinEquiv (rectTarget (slotEmb _ hx) (finProdFinEquiv.symm q).1,
          rectTarget (slotEmb _ hy) (finProdFinEquiv.symm q).2),
        (joinRect h (rectPart (slotEmb _ hx) _ (finProdFinEquiv.symm q).1)
          (rectPart (slotEmb _ hy) _ (finProdFinEquiv.symm q).2)).apply y) = (f z' ⟨⟨z, hz⟩, q⟩, y)
      refine Prod.ext (congrArg finProdFinEquiv (Prod.ext hr₁.1 hr₂.1)) ?_
      refine (congrArg₂ (fun σ ρ => (joinRect h σ ρ).apply y)
        (Subtype.ext hr₁.2 : rectPart _ (isRect_slotEmb ((RectFam.unionHom u).2 _) hx) _ = _)
        (Subtype.ext hr₂.2 : rectPart _ (isRect_slotEmb (hid _) hy) _ = _)).trans ?_
      exact (congrArg (RectMap.apply · y) (joinRect_one h)).trans (RectMap.apply_one y)
  have himg : (cubesProduct h).app (op ⦋1⦌)
      (edgeOf (RectFam.unionHom.{w} (n := k) u).1 (RectFam.unionHom_mem_cubeFamilies u),
        edgeOf (𝟙 R.1) hm) =
      edgeOf (RectFam.unionHom.{w} (n := n) u').1 (RectFam.unionHom_mem_cubeFamilies u') :=
    Subtype.ext ((cubesProduct_app_edge h _ (RectFam.unionHom u).2 _ _ hid hm).trans
      (congrArg (fun φ => (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) hpair))
  rw [himg]
  exact RectFam.isCoCartesianEdge_unionHom u'

end FurtherTheory
