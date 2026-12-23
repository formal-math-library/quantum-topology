import Canon.Lemmas.FurtherTheory.DefectTriples.CoCartesianPairs

/-!
# Products of points with coCartesian edges of unions of cubes

The product of families of unions of cubes takes a point and a coCartesian edge to a coCartesian
edge, so it is coCartesian in its second variable as in its first.

## Main results

* `FurtherTheory.isCoCartesianEdge_cubesProduct_σ_left`.
-/

universe w

open CategoryTheory FactorizationHomology InfinityCat ChainFactorization Opposite MonoidalCategory
open Simplicial SSet

noncomputable section

namespace FurtherTheory

open CubePairs

variable {k l n : ℕ} (h : k + l = n)

/-- The product of a point with a coCartesian edge is coCartesian. -/
theorem isCoCartesianEdge_cubesProduct_σ_left (x : (cubeFamilies.{w} k : SSet.{w}) _⦋0⦌)
    (e : (cubeFamilies.{w} l : SSet.{w}) _⦋1⦌)
    (he : IsCoCartesianEdge (cubeFamilies.proj l) e) :
    IsCoCartesianEdge (cubeFamilies.proj n)
      ((cubesProduct h).app _ ((cubeFamilies.{w} k : SSet.{w}).σ 0 x, e)) := by
  obtain ⟨m, m', c, N, α, u, hs, hb⟩ := exists_union_edge e
  let T : (cubeFamilies.{w} l : SSet.{w}) ⟶ (cubeFamilies.{w} n : SSet.{w}) :=
    CartesianMonoidalCategory.lift (SSet.const x) (𝟙 _) ≫ cubesProduct h
  have hT : ∀ e' : (cubeFamilies.{w} l : SSet.{w}) _⦋1⦌,
      T.app _ e' = (cubesProduct h).app _ ((cubeFamilies.{w} k : SSet.{w}).σ 0 x, e') := fun e' =>
    congrArg (fun z => (cubesProduct h).app _ (z, e'))
      (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => (cubeFamilies.{w} k : SSet.{w}).map θ.op x)
        (Subsingleton.elim _ _))
  rw [← hT]
  have hq : InnerFibration (cubeFamilies.proj.{w} n) := (isCoCartesianFibration_cubeFamilies n).1
  refine isCoCartesianEdge_app_of_same_source (T := T) (isCoCartesianFibration_cubeFamilies l) hq
    he (RectFam.isCoCartesianEdge_unionHom u) hs hb ?_
  refine (congrArg (IsCoCartesianEdge (cubeFamilies.proj.{w} n))
    (hT (edgeOf (RectFam.unionHom.{w} u).1 (RectFam.unionHom_mem_cubeFamilies u)))).mpr ?_
  obtain ⟨v, hv⟩ := x
  obtain ⟨X, rfl⟩ : ∃ X : FrFam.{w} k, v = FrOp.vertex X := ⟨_, (FrOp.vertex_family v).symm⟩
  obtain ⟨⟨b⟩, P⟩ := X
  obtain ⟨r, rfl⟩ : ∃ r : Fin b → ℕ, P = fun i => Sum.inl (r i) := by
    choose r hr using (vertex_mem_cubeFamilies_iff _).1 hv
    exact ⟨r, funext hr⟩
  let R : RectFam.{w} k := RectFam.cubes r
  have hid : FrFam.Hom.IsRectilinear (𝟙 R.1) := R.2
  have hm : (FrOp.ofNerve k).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 R.1)) ∈
      (cubeFamilies.{w} k).obj (op ⦋1⦌) :=
    edge_mem_cubeFamilies _ (fun i => ⟨r i, rfl⟩) (fun i => ⟨r i, rfl⟩) hid
  have hσ : (cubeFamilies.{w} k : SSet.{w}).σ 0
      (⟨_, hv⟩ : (cubeFamilies.{w} k : SSet.{w}) _⦋0⦌) = edgeOf (𝟙 R.1) hm :=
    Subtype.ext ((σ_naturality_apply (FrOp.ofNerve.{w} k) 0
      (ComposableArrows.mk₀ R.1)).symm.trans (congrArg _ (nerve.σ₀_mk₀_eq _)))
  rw [hσ]
  let c' : Fin (b * m) → ℕ := fun z =>
    r (finProdFinEquiv.symm z).1 * c (finProdFinEquiv.symm z).2
  let N' : Fin (b * m') → ℕ := fun z =>
    r (finProdFinEquiv.symm z).1 * N (finProdFinEquiv.symm z).2
  let α' : Fin (b * m) → Option (Fin (b * m')) := fun z =>
    (α (finProdFinEquiv.symm z).2).map fun j => finProdFinEquiv ((finProdFinEquiv.symm z).1, j)
  have hα : ∀ {z z'}, α' z = some z' → α (finProdFinEquiv.symm z).2 =
      some (finProdFinEquiv.symm z').2 ∧
        (finProdFinEquiv.symm z).1 = (finProdFinEquiv.symm z').1 := by
    intro z z' hz
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hz
    rw [Equiv.symm_apply_apply]
    exact ⟨hj, rfl⟩
  let f : ∀ z' : Fin (b * m'),
      (Σ z : {z // α' z = some z'}, Fin (c' z)) → Fin (N' z') := fun z' p =>
    finProdFinEquiv ((finProdFinEquiv.symm p.2).1.cast (congrArg r (hα p.1.2).2),
      u _ ⟨⟨_, (hα p.1.2).1⟩, (finProdFinEquiv.symm p.2).2⟩)
  have hf : ∀ z', Function.Bijective (f z') := fun z' => by
    constructor
    · rintro ⟨⟨z₁, h₁⟩, c₁⟩ ⟨⟨z₂, h₂⟩, c₂⟩ hp
      obtain ⟨hp₁, hp₂⟩ := Prod.mk.inj (finProdFinEquiv.injective hp)
      have hi := congrArg (fun p : Σ i : {i // α i = some _}, Fin (c i) => p.1.1)
        ((u _).injective hp₂)
      obtain rfl : z₁ = z₂ := finProdFinEquiv.symm.injective
        (Prod.ext ((hα h₁).2.trans (hα h₂).2.symm) hi)
      obtain ⟨-, hc⟩ := Sigma.mk.inj ((u _).injective hp₂)
      exact congrArg (Sigma.mk _) (finProdFinEquiv.symm.injective
        (Prod.ext (Fin.cast_injective _ hp₁) (eq_of_heq hc)))
    · intro d
      obtain ⟨⟨⟨i, hi⟩, c₀⟩, hd⟩ := (u _).surjective (finProdFinEquiv.symm d).2
      let z := finProdFinEquiv ((finProdFinEquiv.symm z').1, i)
      have hz : α' z = some z' := by
        change Option.map _ (α (finProdFinEquiv.symm (finProdFinEquiv _)).2) = _
        rw [Equiv.symm_apply_apply, hi]
        exact congrArg some (finProdFinEquiv.apply_symm_apply z')
      have hzi : (finProdFinEquiv.symm z).2 = i := by rw [Equiv.symm_apply_apply]
      have hzr : (finProdFinEquiv.symm z).1 = (finProdFinEquiv.symm z').1 := by
        rw [Equiv.symm_apply_apply]
      refine ⟨⟨⟨z, hz⟩, finProdFinEquiv ((finProdFinEquiv.symm d).1.cast (congrArg r hzr.symm),
        c₀.cast (congrArg c hzi.symm))⟩, ?_⟩
      change finProdFinEquiv _ = d
      refine (congrArg finProdFinEquiv (Prod.ext ?_ ?_)).trans (finProdFinEquiv.apply_symm_apply d)
      · refine Fin.ext ?_
        exact congrArg
          (fun p : Fin (r (finProdFinEquiv.symm z).1) × Fin (c (finProdFinEquiv.symm z).2)
          => (p.1 : ℕ)) (Equiv.symm_apply_apply finProdFinEquiv _)
      · refine Eq.trans ?_ hd
        refine congrArg (u _) ?_
        have gen : ∀ {i₁ i₂ : Fin m} (e₁ : α i₁ = some (finProdFinEquiv.symm z').2)
            (e₂ : α i₂ = some (finProdFinEquiv.symm z').2) (hh : i₁ = i₂) (c₁ : Fin (c i₁))
            (c₂ : Fin (c i₂)), (c₁ : ℕ) = c₂ → (⟨⟨i₁, e₁⟩, c₁⟩ :
              Σ i : {i // α i = some (finProdFinEquiv.symm z').2}, Fin (c i)) = ⟨⟨i₂, e₂⟩, c₂⟩ := by
          intro i₁ i₂ e₁ e₂ hh c₁ c₂ hc
          subst hh
          rw [Fin.ext hc]
        refine gen _ hi hzi _ _ ?_
        exact congrArg
          (fun p : Fin (r (finProdFinEquiv.symm z).1) × Fin (c (finProdFinEquiv.symm z).2)
          => (p.2 : ℕ)) (Equiv.symm_apply_apply finProdFinEquiv _)
  let u' := fun z' => Equiv.ofBijective (f z') (hf z')
  have hpair : pairHom h (𝟙 R.1) hid (RectFam.unionHom.{w} (n := l) u).1 (RectFam.unionHom u).2 =
      (RectFam.unionHom.{w} (n := n) u').1 := by
    have hi : pairIndex (𝟙 R.1) (RectFam.unionHom.{w} (n := l) u).1 = α' := by
      funext z
      refine (congrArg (fun φ : Fin b → Option (Fin b) =>
        (φ (finProdFinEquiv.symm z).1).bind fun i =>
          ((FrFam.indexFunctor l).map (RectFam.unionHom.{w} (n := l) u).1
            (finProdFinEquiv.symm z).2).map fun j => finProdFinEquiv (i, j))
        ((FrFam.indexFunctor k).map_id R.1)).trans ?_
      exact congrArg (fun φ : Fin m → Option (Fin m') => (φ (finProdFinEquiv.symm z).2).map
        fun j => finProdFinEquiv ((finProdFinEquiv.symm z).1, j)) (RectFam.index_unionHom u)
    refine Subtype.ext (funext fun z => ?_)
    change FrFam.Slot.ofOption (pairIndex (𝟙 R.1) (RectFam.unionHom.{w} (n := l) u).1 z) _ =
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
      refine FrFam.Slot.ofOption_some_of_eq_some ((pairData_eq h hid (RectFam.unionHom u).2 hx
        hy).trans (congrArg some ?_))
      have e₂ := slotEmb_eq hy (RectFam.unionSlot_of_some u (hα hz).1)
      refine Emb1.eq_of_isRect_of_map_eq (isRect_pairPieceEmb h _ _ _ _)
        (Emb1.isRect_inclCubes _ _) (ContinuousMap.ext fun p => ?_)
      obtain ⟨q, y⟩ := p
      have gen : ∀ {bq : Fin b} (hzr : (finProdFinEquiv.symm z).1 = bq)
          (hx : (((𝟙 R.1 : R.1 ⟶ R.1)).1 (finProdFinEquiv.symm z).1).index = some bq)
          (cy : Cube k) (d : Fin (r (finProdFinEquiv.symm z).1)),
          (slotEmb _ hx).map (d, cy) = (d.cast (congrArg r hzr), cy) := by
        intro bq hzr hx cy d
        subst hzr
        rw [slotEmb_eq hx rfl]
        rfl
      have hr₁ := rectCoeffs_eq (slotEmb _ hx) (isRect_slotEmb (hid _) hx)
        (c := (finProdFinEquiv.symm q).1)
        (c' := (finProdFinEquiv.symm q).1.cast (congrArg r (hα hz).2))
        (ρ := RectMap.one) fun y => by
          rw [RectMap.apply_one]
          exact gen (hα hz).2 hx y _
      have hr₂ := rectCoeffs_eq (slotEmb _ hy) (isRect_slotEmb ((RectFam.unionHom u).2 _) hy)
        (c := (finProdFinEquiv.symm q).2) (c' := u _ ⟨⟨_, (hα hz).1⟩, (finProdFinEquiv.symm q).2⟩)
        (ρ := RectMap.one) fun y => by
          rw [e₂, RectMap.apply_one]
          exact Emb1.inclCubes_map_apply _ _ _ _
      change (finProdFinEquiv (rectTarget (slotEmb _ hx) (finProdFinEquiv.symm q).1,
          rectTarget (slotEmb _ hy) (finProdFinEquiv.symm q).2),
        (joinRect h (rectPart (slotEmb _ hx) _ (finProdFinEquiv.symm q).1)
          (rectPart (slotEmb _ hy) _ (finProdFinEquiv.symm q).2)).apply y) = (f z' ⟨⟨z, hz⟩, q⟩, y)
      refine Prod.ext (congrArg finProdFinEquiv (Prod.ext hr₁.1 hr₂.1)) ?_
      refine (congrArg₂ (fun σ ρ => (joinRect h σ ρ).apply y)
        (Subtype.ext hr₁.2 : rectPart _ (isRect_slotEmb (hid _) hx) _ = _)
        (Subtype.ext hr₂.2 :
          rectPart _ (isRect_slotEmb ((RectFam.unionHom u).2 _) hy) _ = _)).trans ?_
      exact (congrArg (RectMap.apply · y) (joinRect_one h)).trans (RectMap.apply_one y)
  have himg : (cubesProduct h).app (op ⦋1⦌)
      (edgeOf (𝟙 R.1) hm,
        edgeOf (RectFam.unionHom.{w} (n := l) u).1 (RectFam.unionHom_mem_cubeFamilies u)) =
      edgeOf (RectFam.unionHom.{w} (n := n) u').1 (RectFam.unionHom_mem_cubeFamilies u') :=
    Subtype.ext ((cubesProduct_app_edge h _ hid hm _ (RectFam.unionHom u).2
      (RectFam.unionHom_mem_cubeFamilies u)).trans
      (congrArg (fun φ => (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) hpair))
  rw [himg]
  exact RectFam.isCoCartesianEdge_unionHom u'

end FurtherTheory
