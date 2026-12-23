import Canon.InfinityCat.CoCartesian
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Cones of coCartesian edges

The décalage of a simplicial set `X` has as `n`-simplices the `(n + 1)`-simplices of `X`: cones
over their faces opposite to the vertex `0`.  For a coCartesian fibration `p` a map into the
décalage of the base, with cone point under a vertex `z` of `X`, lifts to a map into the
décalage of `X` with cone point `z` all of whose cone edges are `p`-coCartesian
(`InfinityCat.IsCoCartesianFibration.exists_cone`): the horns to fill are those that define
coCartesian edges.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MorphismProperty Limits

namespace InfinityCat

/-- The map of ordinals that fixes a new first element. -/
def consHom {a b : SimplexCategory} (φ : a ⟶ b) : ⦋a.len + 1⦌ ⟶ ⦋b.len + 1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := Fin.cases 0 fun i => (φ.toOrderHom i).succ
      monotone' := fun i j h => by
        induction i using Fin.cases with
        | zero => exact Fin.zero_le _
        | succ i =>
          induction j using Fin.cases with
          | zero => exact absurd h (Fin.succ_pos i).not_ge
          | succ j => exact Fin.succ_le_succ_iff.2 (φ.toOrderHom.monotone (Fin.succ_le_succ_iff.1 h)) }

theorem consHom_id (a : SimplexCategory) : consHom (𝟙 a) = 𝟙 _ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  induction i using Fin.cases <;> rfl

theorem consHom_comp {a b c : SimplexCategory} (φ : a ⟶ b) (ψ : b ⟶ c) :
    consHom (φ ≫ ψ) = consHom φ ≫ consHom ψ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  induction i using Fin.cases <;> rfl

theorem δ_zero_comp_consHom {a b : SimplexCategory} (φ : a ⟶ b) :
    SimplexCategory.δ (n := a.len) 0 ≫ consHom φ = φ ≫ SimplexCategory.δ (n := b.len) 0 :=
  rfl

theorem consHom_δ {k : ℕ} (i : Fin (k + 2)) :
    consHom (SimplexCategory.δ i) = SimplexCategory.δ i.succ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
  induction j using Fin.cases with
  | zero => exact (Fin.succ_succAbove_zero i).symm
  | succ j => exact (Fin.succ_succAbove_succ i j).symm

variable {X S : SSet.{u}}

theorem map_map_op_apply (Y : SSet.{u}) {a b c : SimplexCategory} (φ : a ⟶ b) (ψ : b ⟶ c)
    {χ : a ⟶ c} (h : φ ≫ ψ = χ) (x : Y.obj (op c)) :
    Y.map φ.op (Y.map ψ.op x) = Y.map χ.op x := by
  subst h
  exact (Functor.map_comp_apply Y ψ.op φ.op x).symm

/-- The décalage of `X`: its `n`-simplices are the `(n + 1)`-simplices of `X`. -/
def decalage (X : SSet.{u}) : SSet.{u} where
  obj Δ := X.obj (op ⦋Δ.unop.len + 1⦌)
  map f := X.map (consHom f.unop).op
  map_id Δ := by rw [unop_id, consHom_id, op_id, X.map_id]
  map_comp f g := by rw [unop_comp, consHom_comp, op_comp, X.map_comp]

/-- The map induced on décalages. -/
def decalageMap (p : X ⟶ S) : decalage X ⟶ decalage S where
  app Δ := p.app _
  naturality _ _ f := p.naturality (consHom f.unop).op

/-- The faces opposite to the cone points. -/
def decalageTail (X : SSet.{u}) : decalage X ⟶ X where
  app Δ := X.map (SimplexCategory.δ (n := Δ.unop.len) 0).op
  naturality _ _ f := by
    change X.map (consHom f.unop).op ≫ X.map _ = X.map _ ≫ X.map f
    rw [← X.map_comp, ← X.map_comp, ← op_comp, δ_zero_comp_consHom, op_comp]
    rfl

theorem decalage_δ {k : ℕ} (i : Fin (k + 2)) (x : (decalage X) _⦋k + 1⦌) :
    (decalage X).δ i x = (X.δ i.succ (x : X _⦋k + 2⦌) : X _⦋k + 1⦌) :=
  congrArg (fun g => X.map (Quiver.Hom.op g) x) (consHom_δ i)

/-- The inclusion of the cone point. -/
def apexHom (n : ℕ) : ⦋0⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.const _ _ 0

/-- The inclusion of the cone edge to a vertex. -/
def coneEdgeHom {n : ℕ} (i : Fin (n + 1)) : ⦋1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkOfLe 0 i.succ (Fin.zero_le _)

theorem apexHom_consHom {a b : SimplexCategory} (φ : a ⟶ b) :
    apexHom a.len ≫ consHom φ = apexHom b.len :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))

theorem coneEdgeHom_consHom {a b : SimplexCategory} (φ : a ⟶ b) (i : Fin (a.len + 1)) :
    coneEdgeHom i ≫ consHom φ = coneEdgeHom (φ.toOrderHom i) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_))
  fin_cases k <;> rfl

variable (p : X ⟶ S)

/-- The cones with cone point `z` all of whose cone edges are `p`-coCartesian. -/
def coCartesianCones (z : X _⦋0⦌) : (decalage X).Subcomplex where
  obj Δ := {x | X.map (apexHom Δ.unop.len).op x = z ∧
    ∀ i, IsCoCartesianEdge p (X.map (coneEdgeHom i).op x)}
  map {_ _} f x hx := by
    refine ⟨?_, fun i => ?_⟩
    · exact (map_map_op_apply X _ _ (apexHom_consHom f.unop) x).trans hx.1
    · have h := map_map_op_apply X _ _ (coneEdgeHom_consHom f.unop i) x
      exact h.symm ▸ hx.2 _

/-- The cones with cone point `s`. -/
def conesFrom (s : S _⦋0⦌) : (decalage S).Subcomplex where
  obj Δ := {x | S.map (apexHom Δ.unop.len).op x = s}
  map {_ _} f x hx := (map_map_op_apply S _ _ (apexHom_consHom f.unop) x).trans hx

/-- The map of cones induced by `p`. -/
def conesMap (z : X _⦋0⦌) :
    (coCartesianCones p z : SSet.{u}) ⟶ (conesFrom (p.app _ z) : SSet.{u}) :=
  Subcomplex.lift ((coCartesianCones p z).ι ≫ decalageMap p) (by
    rintro Δ _ ⟨⟨x, hx⟩, rfl⟩
    exact (NatTrans.naturality_apply p _ x).symm.trans (congrArg (fun y => p.app _ y) hx.1))

variable {p}

/-- The cones of coCartesian edges of a coCartesian fibration lift against boundaries. -/
theorem IsCoCartesianFibration.exists_lift_conesMap (hp : IsCoCartesianFibration p) (z : X _⦋0⦌)
    (k : ℕ) (t : (∂Δ[k] : SSet.{u}) ⟶ (coCartesianCones p z : SSet.{u}))
    (b : Δ[k] ⟶ (conesFrom (p.app _ z) : SSet.{u})) (h : t ≫ conesMap p z = ∂Δ[k].ι ≫ b) :
    ∃ l : Δ[k] ⟶ (coCartesianCones p z : SSet.{u}),
      ∂Δ[k].ι ≫ l = t ∧ l ≫ conesMap p z = b := by
  let x := SSet.yonedaEquiv b
  obtain _ | k := k
  · have hx : S.δ 1 (x.1 : S _⦋1⦌) = p.app _ z := by
      refine Eq.trans ?_ x.2
      exact congrArg (fun g => S.map (Quiver.Hom.op g) x.1)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)))
    obtain ⟨e, he₁, he₂, he₃⟩ := hp.2 z x.1 hx
    have hap : X.map (apexHom 0).op e = z := by
      refine Eq.trans ?_ he₁
      exact congrArg (fun g => X.map (Quiver.Hom.op g) e)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)))
    have hed : ∀ i : Fin 1, IsCoCartesianEdge p (X.map (coneEdgeHom i).op e) := fun i => by
      have : coneEdgeHom i = 𝟙 ⦋1⦌ :=
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by
          fin_cases i; fin_cases j <;> rfl))
      rw [this, op_id]
      rw [X.map_id]
      exact he₃
    refine ⟨SSet.yonedaEquiv.symm ⟨e, hap, hed⟩, boundary.hom_ext₀,
      SSet.yonedaEquiv.injective ?_⟩
    refine (SSet.yonedaEquiv_comp _ _).trans ?_
    refine (congrArg (fun w => (conesMap p z).app _ w) (Equiv.apply_symm_apply _ _)).trans ?_
    exact Subtype.ext he₂
  -- the faces opposite to the other vertices than the cone point
  let g : Fin (k + 2) → X _⦋k + 1⦌ := fun i => (SSet.yonedaEquiv (boundary.ι i ≫ t)).1
  let f : ∀ (j : Fin (k + 3)) (_ : j ≠ 0), Δ[k + 1] ⟶ X := fun j hj =>
    SSet.yonedaEquiv.symm (g (j.pred hj))
  have hg : ∀ i, (∀ a, IsCoCartesianEdge p (X.map (coneEdgeHom a).op (g i))) ∧
      X.map (apexHom k).op (g i) = z := fun i =>
    ⟨(SSet.yonedaEquiv (boundary.ι i ≫ t)).2.2, (SSet.yonedaEquiv (boundary.ι i ≫ t)).2.1⟩
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j l hj hl hjl
    refine (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      (Eq.trans (congrArg SSet.yonedaEquiv.symm ?_) (stdSimplex.δ_comp_yonedaEquiv_symm _ _).symm)
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
    obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 hl
    have hii : i < i' := Fin.succ_lt_succ_iff.1 hjl
    simp only [Fin.pred_succ]
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hii)
    obtain ⟨i, rfl⟩ := i.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hii)
    obtain _ | k := k
    · obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      have h1 : apexHom 0 = SimplexCategory.δ (1 : Fin 2) :=
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => by fin_cases c; rfl))
      have h2 : ∀ c, X.δ (1 : Fin 2) (g c) = z := fun c =>
        (congrArg (fun φ => X.map (Quiver.Hom.op φ) (g c)) h1.symm).trans (hg c).2
      exact (h2 _).trans (h2 _).symm
    · have he : stdSimplex.δ l ≫ boundary.ι i.castSucc =
          stdSimplex.δ i ≫ boundary.ι.{u} l.succ := by
        rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.assoc, boundary.ι_ι,
          boundary.ι_ι]
        exact (stdSimplex.δ_comp_δ (Fin.castSucc_lt_succ_iff.1 hii)).symm
      have hd : ∀ (a : Fin (k + 2)) (c : Fin (k + 3)),
          X.δ a.succ (g c) = (SSet.yonedaEquiv (stdSimplex.δ a ≫ boundary.ι c ≫ t)).1 := by
        intro a c
        refine Eq.trans ?_ (congrArg Subtype.val (stdSimplex.yonedaEquiv_δ_comp _ a)).symm
        exact (decalage_δ a _).symm
      refine (hd l i.castSucc).trans (Eq.trans ?_ (hd i l.succ).symm)
      rw [← Category.assoc, he, Category.assoc]
  let τ : Δ[k + 2] ⟶ S := SSet.yonedaEquiv.symm x.1
  have hcomm : hf.desc ≫ p = Λ[k + 2, 0].ι ≫ τ := by
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, horn.IsCompatible.ι_desc, horn.ι_ι_assoc]
    refine (yonedaEquiv_symm_comp _ _).trans
      (Eq.trans (congrArg SSet.yonedaEquiv.symm ?_) (stdSimplex.δ_comp_yonedaEquiv_symm _ _).symm)
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
    simp only [Fin.pred_succ]
    have h' : SSet.yonedaEquiv ((boundary.ι i ≫ t) ≫ conesMap p z) =
        SSet.yonedaEquiv (stdSimplex.δ i ≫ b) := by
      rw [Category.assoc, h, boundary.ι_ι_assoc]
    refine Eq.trans (congrArg Subtype.val h') ?_
    refine (congrArg Subtype.val (stdSimplex.yonedaEquiv_δ_comp b i)).trans ?_
    exact decalage_δ i x.1
  -- the faces of a filler, as a cone
  have key : ∀ (y : X _⦋k + 2⦌) (i : Fin (k + 2)) {d : SimplexCategory} (φ : d ⟶ ⦋k + 1⦌)
      (ψ : d ⟶ ⦋k + 2⦌), φ ≫ SimplexCategory.δ i.succ = ψ → X.δ i.succ y = g i →
        X.map ψ.op y = X.map φ.op (g i) := by
    rintro y i d φ _ rfl hi
    rw [← hi]
    exact (Functor.map_comp_apply X (SimplexCategory.δ i.succ).op φ.op y)
  have hedge : hf.desc.app _ (hornInitialEdge k) =
      X.map (coneEdgeHom (n := k) 0).op (g (Fin.last _)) := by
    have hlast : (Fin.last (k + 2)) ≠ 0 := by simp [Fin.ext_iff]
    have h0 : hornInitialEdge.{u} k = (Λ[k + 2, 0] : SSet.{u}).map (coneEdgeHom (n := k) 0).op
        (horn.face (0 : Fin (k + 3)) (Fin.last (k + 2)) hlast) := by
      apply Subtype.ext
      apply stdSimplex.objEquiv.injective
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
      fin_cases a
      · exact (Fin.succAbove_of_castSucc_lt (Fin.last (k + 2)) 0 (by simp [Fin.lt_def])).symm
      · exact (Fin.succAbove_of_castSucc_lt (Fin.last (k + 2)) 1 (by simp [Fin.lt_def])).symm
    rw [h0, NatTrans.naturality_apply]
    refine congrArg (fun y => X.map _ y) ?_
    rw [← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, horn.IsCompatible.ι_desc]
    refine (Equiv.apply_symm_apply _ _).trans (congrArg g ?_)
    exact Fin.ext rfl
  obtain ⟨σ, hσ, hσp⟩ := (hg (Fin.last _)).1 0 k hf.desc τ hcomm hedge
  let y : X _⦋k + 2⦌ := SSet.yonedaEquiv σ
  have hface : ∀ i : Fin (k + 2), X.δ i.succ y = g i := by
    intro i
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
      ← horn.ι_ι_assoc 0 i.succ (Fin.succ_ne_zero i), hσ, horn.IsCompatible.ι_desc]
    simp only [f, Fin.pred_succ]
  let w : (decalage X) _⦋k + 1⦌ := y
  have hy : w ∈ (coCartesianCones p z).obj _ := by
    refine ⟨?_, fun a => ?_⟩
    · rw [key y (Fin.last _) (apexHom k) _ ?_ (hface _)]
      · exact (hg _).2
      · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
          Fin.succ_succAbove_zero (Fin.last (k + 1))))
    · obtain ⟨i, hi⟩ := exists_ne a
      obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hi.symm
      rw [key y i (coneEdgeHom a') _ ?_ (hface i)]
      · exact (hg i).1 a'
      · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun c => ?_))
        fin_cases c
        · exact Fin.succ_succAbove_zero i
        · exact Fin.succ_succAbove_succ i a'
  refine ⟨SSet.yonedaEquiv.symm ⟨w, hy⟩, boundary.hom_ext fun i => ?_,
    SSet.yonedaEquiv.injective ?_⟩
  · rw [boundary.ι_ι_assoc]
    refine (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans ?_
    refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans (Subtype.ext ?_))
    exact (decalage_δ i w).trans (hface i)
  · refine (SSet.yonedaEquiv_comp _ _).trans ?_
    refine (congrArg (fun w => (conesMap p z).app _ w) (Equiv.apply_symm_apply _ _)).trans ?_
    refine Subtype.ext ?_
    change p.app _ y = x.1
    rw [← SSet.yonedaEquiv_comp, hσp]
    exact Equiv.apply_symm_apply _ _

/-- A map into the décalage of the base with cone point under `z` lifts to coCartesian cones
with cone point `z`. -/
theorem IsCoCartesianFibration.exists_cone (hp : IsCoCartesianFibration p) (z : X _⦋0⦌)
    {K : SSet.{u}} (b : K ⟶ (conesFrom (p.app _ z) : SSet.{u})) :
    ∃ l : K ⟶ (coCartesianCones p z : SSet.{u}), l ≫ conesMap p z = b := by
  have hq : (monomorphisms SSet.{u}).rlp (conesMap p z) := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {t b} sq ↦ ?_⟩
    obtain ⟨l, h₁, h₂⟩ := hp.exists_lift_conesMap z n t b sq.w
    exact ⟨⟨⟨l, h₁, h₂⟩⟩⟩
  have : HasLiftingProperty (initial.to K) (conesMap p z) :=
    hq _ (monomorphisms.infer_property _)
  have sq : CommSq (initial.to (coCartesianCones p z : SSet.{u})) (initial.to K)
      (conesMap p z) b := ⟨initialIsInitial.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

end InfinityCat
