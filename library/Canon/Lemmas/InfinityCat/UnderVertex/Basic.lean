import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The arrows out of a vertex, by simplices of one dimension more

For a vertex `a` of a simplicial set `X` the simplices of dimension `n + 1` with first vertex `a`
are the `n`-simplices of a simplicial set over `X`, the projection forgetting that vertex.  In a
quasicategory a left horn in it with a filler of its projection is an inner horn of one dimension
more, so the projection is a left fibration.  It contracts onto the degenerate edge at `a`.

See more: Lurie, *Higher topos theory*, Proposition 2.1.2.1.

## Main definitions and results

* `InfinityCat.underVertex a`, `InfinityCat.underVertex.forget a`.
* `InfinityCat.underVertex.leftFibrations_forget`: the projection is a left fibration.
* `InfinityCat.underVertex.collapse a`: the contraction onto `InfinityCat.underVertex.idVertex a`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X : SSet.{u}}

namespace underVertex

/-- The extension of a monotone map by a first vertex sent to the first vertex. -/
def cons {a b : SimplexCategory} (f : a ⟶ b) : ⦋a.len + 1⦌ ⟶ ⦋b.len + 1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := Fin.cases 0 fun i ↦ (f.toOrderHom i).succ
      monotone' := fun i j hij ↦ by
        induction i using Fin.cases with
        | zero => exact Fin.zero_le _
        | succ i =>
          induction j using Fin.cases with
          | zero => exact absurd hij (not_le.2 (Fin.succ_pos i))
          | succ j =>
            exact Fin.succ_le_succ_iff.2 (f.toOrderHom.monotone (Fin.succ_le_succ_iff.1 hij)) }

/-- The extension sends the first vertex to the first vertex. -/
@[simp]
theorem cons_zero {a b : SimplexCategory} (f : a ⟶ b) : (cons f).toOrderHom 0 = 0 :=
  rfl

/-- The extension is the map on the further vertices. -/
@[simp]
theorem cons_succ {a b : SimplexCategory} (f : a ⟶ b) (i : Fin (a.len + 1)) :
    (cons f).toOrderHom i.succ = (f.toOrderHom i).succ :=
  rfl

/-- Two maps out of a simplex with a first vertex agree if they agree there and after it. -/
theorem hom_ext_cons {a b : SimplexCategory} {f g : ⦋a.len + 1⦌ ⟶ b}
    (h₀ : f.toOrderHom 0 = g.toOrderHom 0)
    (h : ∀ i : Fin (a.len + 1), f.toOrderHom i.succ = g.toOrderHom i.succ) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (Fin.cases h₀ h)))

/-- Extending a face by a first vertex gives the next face. -/
theorem cons_δ {n : ℕ} (j : Fin (n + 2)) :
    cons (SimplexCategory.δ j) = SimplexCategory.δ j.succ :=
  hom_ext_cons (Fin.succ_succAbove_zero j).symm fun i ↦ (Fin.succ_succAbove_succ j i).symm

/-- The inclusion of the vertices other than the first one. -/
def tailFace (a : SimplexCategory) : a ⟶ ⦋a.len + 1⦌ :=
  SimplexCategory.Hom.mk ⟨Fin.succ, fun _ _ h ↦ Fin.succ_le_succ_iff.2 h⟩

/-- The inclusion of the further vertices is the face opposite the first one. -/
theorem tailFace_eq_δ (n : ℕ) : tailFace ⦋n⦌ = SimplexCategory.δ (0 : Fin (n + 2)) := by
  ext i : 3
  exact (Fin.zero_succAbove i).symm

/-- The map of a simplex with a first vertex that fixes it, sends a vertex at the time `0` to it
and keeps a vertex at the time `1`. -/
def collapseCons (a : SimplexCategory) (t : a ⟶ ⦋1⦌) : ⦋a.len + 1⦌ ⟶ ⦋a.len + 1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := Fin.cases 0 fun i ↦ if t.toOrderHom i = 0 then 0 else i.succ
      monotone' := fun i j hij ↦ by
        induction i using Fin.cases with
        | zero => exact Fin.zero_le _
        | succ i =>
          induction j using Fin.cases with
          | zero => exact absurd hij (not_le.2 (Fin.succ_pos i))
          | succ j =>
            simp only [Fin.cases_succ]
            split_ifs with hi hj hj
            · exact le_rfl
            · exact Fin.zero_le _
            · exact absurd (le_antisymm
                (hj ▸ t.toOrderHom.monotone (Fin.succ_le_succ_iff.1 hij)) (Fin.zero_le _)) hi
            · exact hij }

/-- The first vertex is fixed. -/
theorem collapseCons_zero (a : SimplexCategory) (t : a ⟶ ⦋1⦌) :
    (collapseCons a t).toOrderHom 0 = 0 :=
  rfl

end underVertex

open underVertex

/-- The simplices of one dimension more with first vertex `a`. -/
def underVertex (a : X _⦋0⦌) : SSet.{u} where
  obj n := {σ : X _⦋n.unop.len + 1⦌ //
    X.map (SimplexCategory.const ⦋0⦌ ⦋n.unop.len + 1⦌ 0).op σ = a}
  map {m n} g := ↾fun σ ↦ ⟨X.map (cons g.unop).op σ.1, by
    rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp, cons_zero]
    exact σ.2⟩
  map_id n := ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext (by
    have h : cons (𝟙 n.unop) = 𝟙 _ := hom_ext_cons rfl fun i ↦ rfl
    show X.map _ σ.1 = σ.1
    rw [unop_id, h, op_id]
    exact X.map_id_apply _ _)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext (by
    have h : cons (g.unop ≫ f.unop) = cons g.unop ≫ cons f.unop :=
      hom_ext_cons rfl fun i ↦ rfl
    show X.map _ σ.1 = X.map _ (X.map _ σ.1)
    rw [unop_comp, h, op_comp]
    exact X.map_comp_apply _ _ _)

namespace underVertex

variable (a : X _⦋0⦌)

/-- The projection forgetting the first vertex. -/
def forget : underVertex a ⟶ X where
  app n := ↾fun σ ↦ X.map (tailFace n.unop).op σ.1
  naturality m n g := ConcreteCategory.hom_ext _ _ fun σ ↦ by
    show X.map _ (X.map _ σ.1) = X.map g (X.map _ σ.1)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
    refine congrArg (fun k ↦ X.map k σ.1) (Quiver.Hom.unop_inj ?_)
    ext i : 3
    exact cons_succ g.unop i

/-- The degenerate edge at `a`, as an arrow out of it. -/
def idVertex : (underVertex a) _⦋0⦌ :=
  ⟨X.map (SimplexCategory.const ⦋0 + 1⦌ ⦋0⦌ 0).op a, by
    rw [← Functor.map_comp_apply, ← op_comp,
      Subsingleton.elim (_ ≫ _ : ⦋0⦌ ⟶ ⦋0⦌) (𝟙 _), op_id]
    exact X.map_id_apply _ _⟩

/-- The contraction onto the degenerate edge at `a`. -/
noncomputable def collapse : underVertex a ⊗ Δ[1] ⟶ underVertex a where
  app n := ↾fun z ↦ ⟨X.map (collapseCons n.unop (stdSimplex.objEquiv z.2)).op z.1.1, by
    rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp, collapseCons_zero]
    exact z.1.2⟩
  naturality m n g := ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext (by
    show X.map _ (X.map _ z.1.1) = X.map _ (X.map _ z.1.1)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
    refine congrArg (fun k ↦ X.map k z.1.1) (Quiver.Hom.unop_inj (hom_ext_cons rfl fun i ↦ ?_))
    show (cons g.unop).toOrderHom
        (if (stdSimplex.objEquiv z.2).toOrderHom (g.unop.toOrderHom i) = 0 then 0 else i.succ) =
      if (stdSimplex.objEquiv z.2).toOrderHom (g.unop.toOrderHom i) = 0 then 0 else
        (g.unop.toOrderHom i).succ
    split_ifs <;> rfl)

variable {a}

/-- A face of an arrow out of `a` is the next face of its simplex. -/
theorem δ_val {n : ℕ} (j : Fin (n + 2)) (σ : (underVertex a) _⦋n + 1⦌) :
    ((underVertex a).δ j σ).1 = X.δ j.succ σ.1 := by
  show X.map (cons (SimplexCategory.δ j)).op σ.1 = _
  rw [cons_δ]
  rfl

/-- The projection of an arrow out of `a` is the face opposite the first vertex. -/
theorem forget_app_eq_δ {n : ℕ} (σ : (underVertex a) _⦋n⦌) :
    (forget a).app (op ⦋n⦌) σ = X.δ 0 σ.1 := by
  show X.map (tailFace ⦋n⦌).op σ.1 = _
  rw [tailFace_eq_δ]
  rfl

/-- The projection of the degenerate edge is `a`. -/
theorem forget_idVertex (a : X _⦋0⦌) : (forget a).app _ (idVertex a) = a := by
  show X.map _ (X.map _ a) = a
  rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (_ ≫ _ : ⦋0⦌ ⟶ ⦋0⦌) (𝟙 _), op_id]
  exact X.map_id_apply _ _

variable (a)

/-- The contraction starts at the degenerate edge. -/
theorem ι₀_collapse : ι₀ ≫ collapse a = const (idVertex a) := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext ?_
  show X.map _ σ.1 = X.map _ (X.map _ a)
  conv_rhs => rw [← σ.2, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
  refine congrArg (fun k ↦ X.map k σ.1) (Quiver.Hom.unop_inj (hom_ext_cons rfl fun i ↦ ?_))
  show (if (0 : Fin 2) = 0 then (0 : Fin (n.unop.len + 2)) else i.succ) = 0
  exact if_pos rfl

/-- The contraction ends at the identity. -/
theorem ι₁_collapse : ι₁ ≫ collapse a = 𝟙 (underVertex a) := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext ?_
  show X.map _ σ.1 = σ.1
  conv_rhs => rw [← X.map_id_apply _ σ.1, ← op_id]
  refine congrArg (fun k ↦ X.map k σ.1) (Quiver.Hom.unop_inj (hom_ext_cons rfl fun i ↦ ?_))
  show (if (1 : Fin 2) = 0 then (0 : Fin (n.unop.len + 2)) else i.succ) = i.succ
  exact if_neg (by decide)

/-- The contraction keeps the degenerate edge. -/
theorem const_collapse (A : SSet.{u}) :
    (const (idVertex a) : A ⟶ underVertex a) ▷ Δ[1] ≫ collapse a = const (idVertex a) := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
  show X.map _ (X.map _ (X.map _ a)) = X.map _ (X.map _ a)
  simp only [← Functor.map_comp_apply]
  exact congrArg (fun g ↦ X.map g a)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- In a quasicategory the projection forgetting the first vertex is a left fibration. -/
theorem leftFibrations_forget [Quasicategory X] : leftFibrations (forget a) := by
  intro A B h hh
  cases hh with | @intro n i hi => ?_
  refine ⟨fun {f g} sq ↦ ?_⟩
  let face := fun (j : Fin (n + 2)) (hj : j ≠ i) ↦ f.app _ (horn.face i j hj)
  have hface : ∀ j hj, (forget a).app _ (face j hj) = X.δ j (SSet.yonedaEquiv g) := fun j hj ↦ by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋n⦌))
      (horn.face i j hj)).trans ?_
    show g.app _ (Λ[n + 1, i].ι.app _ (horn.face i j hj)) = _
    rw [show Λ[n + 1, i].ι.app _ (horn.face i j hj) = SSet.yonedaEquiv (stdSimplex.δ j) from rfl,
      ← SSet.yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp]
  -- the faces of the inner horn
  let F : ∀ j : Fin (n + 3), j ≠ i.succ → (Δ[n + 1] ⟶ X) := fun j hj ↦
    if h : j = 0 then g
    else SSet.yonedaEquiv.symm (face (j.pred h) fun e ↦ hj (by rw [← e, Fin.succ_pred])).1
  have hF : horn.IsCompatible F := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    have hk₀ : k ≠ 0 := Fin.ne_zero_of_lt hjk
    obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero hk₀
    have hk' : k ≠ i := fun e ↦ hk (congrArg Fin.succ e)
    refine SSet.yonedaEquiv.injective ?_
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
    simp only [F, dif_neg hk₀, Fin.pred_succ, Equiv.apply_symm_apply]
    by_cases hj₀ : j = 0
    · subst hj₀
      rw [dif_pos rfl]
      refine (hface k hk').symm.trans ?_
      rw [forget_app_eq_δ]
      rfl
    obtain ⟨j, rfl⟩ := j.eq_succ_of_ne_zero hj₀
    have hj' : j ≠ i := fun e ↦ hj (congrArg Fin.succ e)
    simp only [dif_neg hj₀, Fin.pred_succ, Equiv.apply_symm_apply]
    obtain _ | n := n
    · exfalso
      have h₀ : (j : ℕ) ≠ i := fun e ↦ hj' (Fin.ext e)
      have h₁ : (k : ℕ) ≠ i := fun e ↦ hk' (Fin.ext e)
      have : (j : ℕ) < k := Fin.succ_lt_succ_iff.1 hjk
      omega
    have hjk' : j < k := Fin.succ_lt_succ_iff.1 hjk
    have hk₁ : k ≠ 0 := Fin.ne_zero_of_lt hjk'
    have hjl : j ≠ Fin.last (n + 2) := Fin.ne_last_of_lt hjk'
    have key : (underVertex a).δ (k.pred hk₁) (face j hj') =
        (underVertex a).δ (j.castPred hjl) (face k hk') := by
      simp only [face, ← δ_naturality_apply]
      refine congrArg (f.app _) (Subtype.ext ?_)
      show (Δ[n + 2] : SSet.{u}).δ (k.pred hk₁) (SSet.yonedaEquiv (stdSimplex.δ j)) =
        (Δ[n + 2] : SSet.{u}).δ (j.castPred hjl) (SSet.yonedaEquiv (stdSimplex.δ k))
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
      refine congrArg SSet.yonedaEquiv ?_
      obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last hjl
      obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero hk₁
      rw [Fin.pred_succ, Fin.castPred_castSucc]
      exact (stdSimplex.δ_comp_δ (Fin.castSucc_lt_succ_iff.1 hjk')).symm
    have h := congrArg Subtype.val key
    rw [δ_val, δ_val] at h
    refine Eq.trans ?_ (h.trans ?_) <;> 
      exact congrArg (fun b ↦ X.δ b _) (Fin.ext (by simp))
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (i := i.succ) (Fin.succ_pos i)
    (by rw [← Fin.succ_last]; exact Fin.succ_lt_succ_iff.2 hi) hF.desc
  let s := SSet.yonedaEquiv σ
  have hs : ∀ j hj, X.δ j s = SSet.yonedaEquiv (F j hj) := fun j hj ↦ by
    rw [← hF.ι_desc j hj, hσ, ← Category.assoc, horn.ι_ι]
    exact (stdSimplex.yonedaEquiv_δ_comp σ j).symm
  -- a face after the first keeps the first vertex
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n + 2), j₀ ≠ i := exists_ne i
  have hj₀' : j₀.succ ≠ i.succ := fun e ↦ hj₀ (Fin.succ_injective _ e)
  have hfirst : X.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ 0).op s = a := by
    have e : SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ 0 =
        SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0 ≫ SimplexCategory.δ j₀.succ := by
      ext k : 3
      exact (Fin.succ_succAbove_zero j₀).symm
    rw [e, op_comp, Functor.map_comp_apply]
    refine (congrArg _ (hs j₀.succ hj₀')).trans ?_
    simp only [F, dif_neg (Fin.succ_ne_zero j₀), Fin.pred_succ, Equiv.apply_symm_apply]
    exact (face j₀ hj₀).2
  refine ⟨⟨⟨SSet.yonedaEquiv.symm (⟨s, hfirst⟩ : (underVertex a) _⦋n + 1⦌), ?_, ?_⟩⟩⟩
  · refine horn.hom_ext _ _ fun j hj ↦ ?_
    refine Eq.trans (b := (underVertex a).δ j ⟨s, hfirst⟩) ?_ ?_
    · rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
      rw [show Λ[n + 1, i].ι.app _ (horn.face i j hj) = SSet.yonedaEquiv (stdSimplex.δ j) from rfl,
        ← SSet.yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp]
      exact congrArg _ (Equiv.apply_symm_apply _ _)
    refine Subtype.ext ((δ_val j _).trans ?_)
    refine (hs j.succ fun e ↦ hj (Fin.succ_injective _ e)).trans ?_
    simp only [F, dif_neg (Fin.succ_ne_zero j), Fin.pred_succ, Equiv.apply_symm_apply]
    rfl
  · refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans ((forget_app_eq_δ _).trans ?_)
    refine (hs 0 (Fin.succ_ne_zero i).symm).trans ?_
    simp only [F, dif_pos]

end underVertex

end InfinityCat
