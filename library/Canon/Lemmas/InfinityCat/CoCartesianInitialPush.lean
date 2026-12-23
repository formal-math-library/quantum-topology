import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.InfinityCat.CoCartesian
import Canon.InfinityCat.StronglyInitial
import Canon.Lemmas.InfinityCat.CoCartesianInitialExtension
import Canon.Lemmas.InfinityCat.CoCartesianThree
import Canon.Lemmas.InfinityCat.StronglyInitialExtension
import Mathlib.AlgebraicTopology.SimplicialSet.Coskeletal

/-!
# Pushing a strongly initial vertex along a coCartesian edge

Let `q : X ⟶ D` be a left fibration, `π : D ⟶ N` a map to a `2`-coskeletal quasicategory, for
instance the nerve of a category, and `y` strongly initial among the vertices in a set `P`.  An
edge `e` from `y` to `z` whose image in `D` is coCartesian for `π` makes `z` strongly initial
among the vertices of a subset `Q` of `P`, if the image of `e` in `N` can be cancelled on the
left and every edge from `y` into `Q` factors through it there.

## Main results

* `InfinityCat.exists_horn_zero_extension`: horns at the vertex `0` with such a first edge.
* `InfinityCat.IsStronglyInitial.push`: the statement.
* `InfinityCat.IsStronglyInitial.push_nerve`: the same over the nerve of a category.
-/

universe u v

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {N : SSet.{u}}

/-- The first edge of a horn of dimension three lies on its face opposite to the vertex `3`. -/
theorem δ_two_ι_three (σ : (Λ[3, 0] : SSet.{u}) ⟶ N) :
    N.δ 2 (SSet.yonedaEquiv (horn.ι 0 3 (by decide) ≫ σ)) = σ.app _ (hornInitialEdge 1) := by
  rw [hornInitialEdge_one, δ_naturality_apply, SSet.yonedaEquiv_comp, horn.yonedaEquiv_ι]

variable [Quasicategory N] [SimplicialObject.IsCoskeletal N 2]

/-- In a `2`-coskeletal quasicategory a horn of dimension at least three at the vertex `0` whose
first edge can be cancelled on the left has a filler. -/
theorem exists_horn_zero_extension {e : N _⦋1⦌}
    (he : ∀ s t : N _⦋2⦌, N.δ 2 s = e → N.δ 2 t = e → N.δ 1 s = N.δ 1 t → s = t) (n : ℕ)
    (σ : (Λ[n + 3, 0] : SSet.{u}) ⟶ N) (hσ : σ.app _ (hornInitialEdge (n + 1)) = e) :
    ∃ τ : Δ[n + 3] ⟶ N, Λ[n + 3, 0].ι ≫ τ = σ := by
  obtain _ | n := n
  swap
  · refine (existsUnique_extension_of_isCoskeletal (Λ[n + 4, 0]).ι (fun m hm => ?_) σ).exists
    refine ⟨fun a b hab => Subtype.ext hab, fun x => ⟨⟨x, ?_⟩, rfl⟩⟩
    rw [mem_horn_iff]
    intro h
    have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin (n + 5))) ⊆
      insert 0 (Finset.univ.image fun l => x l) from fun j _ => by
        rcases Set.eq_univ_iff_forall.1 h j with ⟨l, hl⟩ | hj
        · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨l, Finset.mem_univ _, hl⟩)
        · exact Finset.mem_insert.2 (Or.inl hj))
    have h₁ := Finset.card_insert_le (0 : Fin (n + 5)) (Finset.univ.image fun l => x l)
    have h₂ := Finset.card_image_le (s := (Finset.univ : Finset (Fin (m + 1)))) (f := fun l => x l)
    simp only [Finset.card_univ, Fintype.card_fin] at hle h₁ h₂
    omega
  let a : ∀ j : Fin 4, j ≠ 0 → (Δ[2] ⟶ N) := fun j hj => horn.ι 0 j hj ≫ σ
  have hc : horn.IsCompatible a := horn.IsCompatible.of_hom σ
  let b₁ := SSet.yonedaEquiv (a 1 (by decide))
  let b₂ := SSet.yonedaEquiv (a 2 (by decide))
  let b₃ := SSet.yonedaEquiv (a 3 (by decide))
  have hδ : ∀ (j k : Fin 4) (hj : j ≠ 0) (hk : k ≠ 0) (hjk : j < k),
      N.δ (k.pred (Fin.ne_zero_of_lt hjk)) (SSet.yonedaEquiv (a j hj)) =
        N.δ (j.castPred (Fin.ne_last_of_lt hjk)) (SSet.yonedaEquiv (a k hk)) := by
    intro j k hj hk hjk
    rw [← yonedaEquiv_δ_comp, ← yonedaEquiv_δ_comp, hc.δ_pred_comp j k hj hk hjk]
  -- the missing face, composed
  obtain ⟨τ₀, hτ₀⟩ := Quasicategory.hornFilling (n := 2) (i := 1) (by decide) (by decide)
    (horn₂₁.isPushout.desc (SSet.yonedaEquiv.symm (N.δ 0 b₃))
      (SSet.yonedaEquiv.symm (N.δ 0 b₁)) (by
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        refine (δ_comp_δ_apply (S := N) (i := (0 : Fin 2)) (j := 0) (by decide) _).symm.trans ?_
        refine (congrArg (N.δ 0) (hδ 1 3 (by decide) (by decide) (by decide)).symm).trans ?_
        exact δ_comp_δ_apply (S := N) (i := (0 : Fin 2)) (j := 1) (by decide) _))
  let b₀ := SSet.yonedaEquiv τ₀
  have hb₂ : N.δ 2 b₀ = N.δ 0 b₃ := by
    rw [← yonedaEquiv_δ_comp, ← horn.ι_ι (i := (1 : Fin 3)) 2 (by decide), Category.assoc, ← hτ₀]
    exact (SSet.yonedaEquiv.symm_apply_eq.1 (horn₂₁.isPushout.inl_desc _ _ _).symm).symm
  have hb₀ : N.δ 0 b₀ = N.δ 0 b₁ := by
    rw [← yonedaEquiv_δ_comp, ← horn.ι_ι (i := (1 : Fin 3)) 0 (by decide), Category.assoc, ← hτ₀]
    exact (SSet.yonedaEquiv.symm_apply_eq.1 (horn₂₁.isPushout.inr_desc _ _ _).symm).symm
  obtain ⟨σ', h₀, h₁, h₃⟩ := horn₃₂.exists_desc (SSet.yonedaEquiv.symm b₀) (a 1 (by decide))
    (a 3 (by decide))
    (by apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp]
        exact hδ 1 3 (by decide) (by decide) (by decide))
    (by apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact hb₂)
    (by apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact hb₀)
  obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling (n := 3) (i := 2) (by decide) (by decide) σ'
  have hface : ∀ (j : Fin 4) (hj : j ≠ 2),
      stdSimplex.δ j ≫ τ = horn.ι (2 : Fin 4) j hj ≫ σ' := fun j hj => by
    rw [hτ, horn.ι_ι_assoc]
  refine ⟨τ, horn.hom_ext' fun j hj => ?_⟩
  rw [horn.ι_ι_assoc]
  fin_cases j
  · exact absurd rfl hj
  · exact (hface 1 (by decide)).trans h₁
  swap
  · exact (hface 3 (by decide)).trans h₃
  -- the face opposite to `2`, by cancellation
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv (stdSimplex.δ 2 ≫ τ) = b₂
  let t := SSet.yonedaEquiv τ
  rw [yonedaEquiv_δ_comp]
  have ht₁ : N.δ 1 t = b₁ := by
    rw [← yonedaEquiv_δ_comp]
    exact congrArg SSet.yonedaEquiv ((hface 1 (by decide)).trans h₁)
  have ht₃ : N.δ 3 t = b₃ := by
    rw [← yonedaEquiv_δ_comp]
    exact congrArg SSet.yonedaEquiv ((hface 3 (by decide)).trans h₃)
  have h₂₃ : N.δ 2 b₂ = N.δ 2 b₃ := hδ 2 3 (by decide) (by decide) (by decide)
  have hb₃e : N.δ 2 b₃ = e := (δ_two_ι_three σ).trans hσ
  refine he _ _ ?_ (h₂₃.trans hb₃e) ?_
  · refine Eq.trans ?_ hb₃e
    rw [← ht₃]
    exact (δ_comp_δ_apply (S := N) (i := (2 : Fin 3)) (j := 2) (by decide) t).symm
  · refine Eq.trans ?_ (hδ 1 2 (by decide) (by decide) (by decide))
    refine Eq.trans ?_ (congrArg (N.δ 1) ht₁)
    exact (δ_comp_δ_apply (S := N) (i := (1 : Fin 3)) (j := 1) (by decide) t)

variable {X D : SSet.{u}} {q : X ⟶ D} {π : D ⟶ N}

/-- **Pushing initial vertices along coCartesian edges.**  If `y` is strongly initial among the
vertices in `P` and `e : y ⟶ z` lies over an edge that is coCartesian for `π` and whose image can
be cancelled on the left and factors every edge from `y` into `Q ⊆ P`, then `z` is strongly
initial among the vertices in `Q`. -/
theorem IsStronglyInitial.push (hq : leftFibrations q) {P Q : Set (X _⦋0⦌)} (hQP : Q ⊆ P)
    {y : (fullSubcomplex X P : SSet.{u}) _⦋0⦌} (hy : IsStronglyInitial y)
    {z : (fullSubcomplex X Q : SSet.{u}) _⦋0⦌} (e : Edge y.1 z.1)
    (he : IsCoCartesianEdge π (q.app _ e.edge))
    (hmono : ∀ s t : N _⦋2⦌, N.δ 2 s = π.app _ (q.app _ e.edge) →
      N.δ 2 t = π.app _ (q.app _ e.edge) → N.δ 1 s = N.δ 1 t → s = t)
    (hex : ∀ x ∈ Q, ∀ h : Edge y.1 x, ∃ t : N _⦋2⦌, N.δ 2 t = π.app _ (q.app _ e.edge) ∧
      N.δ 1 t = π.app _ (q.app _ h.edge)) :
    IsStronglyInitial z := by
  intro n σ hσ
  let σX : (∂Δ[n + 1] : SSet.{u}) ⟶ X := σ ≫ (fullSubcomplex X Q).ι
  have hQ : ∀ v, σX.app _ v ∈ Q := fun v => (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ v).2
  have hσ0 : σX.app _ (boundaryVertex n 0) = z.1 := congrArg Subtype.val hσ
  have hface : Subcomplex.range (∂Δ[n + 1].ι ≫ stdSimplex.δ 0) ≤ Λ[n + 2, 0] := by
    rintro d _ ⟨x, rfl⟩
    rw [mem_horn_iff]
    intro h
    refine x.2 fun j => ?_
    rcases Set.eq_univ_iff_forall.1 h j.succ with ⟨l, hl⟩ | hj
    · exact ⟨l, Fin.succ_injective _ hl⟩
    · exact absurd hj (Fin.succ_ne_zero j)
  let f₁ : (∂Δ[n + 1] : SSet.{u}) ⟶ (Λ[n + 2, 0] : SSet.{u}) :=
    Subcomplex.lift (∂Δ[n + 1].ι ≫ stdSimplex.δ 0) hface
  let f₂ : (Δ[1] : SSet.{u}) ⟶ (Λ[n + 2, 0] : SSet.{u}) :=
    SSet.yonedaEquiv.symm (hornInitialEdge n)
  have hf₂v : ∀ d (b : (Δ[1] : SSet.{u}).obj d) (l : Fin (d.unop.len + 1)),
      (stdSimplex.asOrderHom (f₂.app d b).1 l).val = (stdSimplex.asOrderHom b l).val := by
    intro d b l
    obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective b
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) (θ.toOrderHom l) with h | h
    · exact (congrArg (fun i : Fin 2 => ((hornInitialEdge.{u} n).1 i).val) h).trans
        (congrArg Fin.val h).symm
    · exact (congrArg (fun i : Fin 2 => ((hornInitialEdge.{u} n).1 i).val) h).trans
        (congrArg Fin.val h).symm
  have : Mono f₂ := by
    have : ∀ d, Mono (f₂.app d) := fun d => (mono_iff_injective _).2 fun b b' hb =>
      stdSimplex.ext _ _ fun l => Fin.ext ((hf₂v d b l).symm.trans
        ((congrArg (fun w : (Λ[n + 2, 0] : SSet.{u}).obj d => (stdSimplex.asOrderHom w.1 l).val) hb).trans
          (hf₂v d b' l)))
    exact NatTrans.mono_of_mono_app _
  have : Mono f₁ := by
    have : Mono (f₁ ≫ Λ[n + 2, 0].ι) := by rw [Subcomplex.lift_ι]; infer_instance
    exact mono_of_mono f₁ Λ[n + 2, 0].ι
  -- the edge and the boundary on the horn, in `P`
  let vP : (Δ[1] : SSet.{u}) ⟶ (fullSubcomplex X P : SSet.{u}) :=
    Subcomplex.lift (SSet.yonedaEquiv.symm e.edge) (range_le_fullSubcomplex _ fun v => by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
      · rw [yonedaEquiv_symm_app_zero, e.src_eq]
        exact (vertex_mem_fullSubcomplex_iff _).1 y.2
      · rw [yonedaEquiv_symm_app_one, e.tgt_eq]
        exact hQP ((vertex_mem_fullSubcomplex_iff _).1 z.2))
  let uP : (∂Δ[n + 1] : SSet.{u}) ⟶ (fullSubcomplex X P : SSet.{u}) :=
    Subcomplex.lift σX (range_le_fullSubcomplex _ fun v => hQP (hQ v))
  have hagree : ∀ d (a : (∂Δ[n + 1] : SSet.{u}).obj d) (b : (Δ[1] : SSet.{u}).obj d),
      f₁.app d a = f₂.app d b → uP.app d a = vP.app d b := by
    intro d a b hab
    have hv : ∀ l, (stdSimplex.asOrderHom a.1 l).val + 1 = (stdSimplex.asOrderHom b l).val :=
      fun l => by
      rw [← hf₂v d b l, ← hab]
      exact (Fin.val_succ _).symm
    let θ : d.unop ⟶ ⦋0⦌ := SimplexCategory.const d.unop ⦋0⦌ 0
    have ha : (∂Δ[n + 1] : SSet.{u}).map θ.op (boundaryVertex n 0) = a :=
      Subtype.ext (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => Fin.ext (by
        have := hv l
        have := (stdSimplex.asOrderHom b l).isLt
        change 0 = (stdSimplex.asOrderHom a.1 l).val
        omega)))))
    have hb : (Δ[1] : SSet.{u}).map θ.op (stdSimplex.obj₀Equiv.symm 1) = b :=
      stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => Fin.ext (by
        have := hv l
        have := (stdSimplex.asOrderHom b l).isLt
        change 1 = (stdSimplex.asOrderHom b l).val
        omega))))
    rw [← ha, ← hb, NatTrans.naturality_apply, NatTrans.naturality_apply]
    refine congrArg _ (Subtype.ext ?_)
    exact hσ0.trans ((yonedaEquiv_symm_app_one e.edge).trans e.tgt_eq).symm
  obtain ⟨w, hw₁, hw₂⟩ := exists_map_on_union f₁ f₂ uP vP hagree
  let A : (Λ[n + 2, 0] : SSet.{u}).Subcomplex := Subcomplex.range f₁ ⊔ Subcomplex.range f₂
  have hA : ∀ b : (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => by
    rcases Fin.eq_zero_or_eq_succ (b.1 0) with h | ⟨j, hj⟩
    · refine Or.inr ⟨stdSimplex.obj₀Equiv.symm 0, Subtype.ext (stdSimplex.ext _ _ fun l => ?_)⟩
      rw [Subsingleton.elim (α := Fin 1) l 0, h]
      exact Fin.ext (hf₂v _ _ 0)
    · refine Or.inl ⟨boundaryVertex n j, Subtype.ext (stdSimplex.ext _ _ fun l => ?_)⟩
      rw [Subsingleton.elim (α := Fin 1) l 0, hj]
      rfl
  have hfirst : ∀ (m : ℕ) (b : (Λ[n + 2, 0] : SSet.{u}) _⦋m + 1⦌),
      b ∉ A.obj (op ⦋m + 1⦌) → b.1 0 = 0 := fun m b hb => by
    by_contra h0
    have hpos : ∀ l, b.1 l ≠ 0 := fun l hl => h0 (le_antisymm
      (((stdSimplex.asOrderHom b.1).monotone (Fin.zero_le l)).trans hl.le) (Fin.zero_le _))
    let θ : (Δ[n + 1] : SSet.{u}) _⦋m + 1⦌ := stdSimplex.objMk
      { toFun := fun l => (b.1 l).pred (hpos l)
        monotone' := fun l l' hll => Fin.pred_le_pred_iff.2
          ((stdSimplex.asOrderHom b.1).monotone hll) }
    refine hb (Or.inl ⟨⟨θ, fun hs => ?_⟩, Subtype.ext (stdSimplex.ext _ _ fun l =>
      Fin.succ_pred _ (hpos l))⟩)
    refine (mem_horn_iff _ _).1 b.2 (Set.eq_univ_iff_forall.2 fun j => ?_)
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · exact Or.inr rfl
    · obtain ⟨l, hl⟩ := hs j
      refine Or.inl ⟨l, ?_⟩
      rw [← hl]
      exact (Fin.succ_pred _ (hpos l)).symm
  obtain ⟨F, hF⟩ := hy.exists_extension A hA w (fun m b _ hb => by
    have hb0 : f₂.app _ (stdSimplex.obj₀Equiv.symm 0) = (Λ[n + 2, 0] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b :=
      Subtype.ext (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun l => Fin.ext ((hf₂v _ _ l).trans (congrArg Fin.val (hfirst m b hb)).symm)))))
    refine (congrArg (w.app _) (Subtype.ext hb0.symm)).trans
      ((hw₂ _ _ (Or.inr ⟨_, rfl⟩)).trans (Subtype.ext ?_))
    exact (yonedaEquiv_symm_app_zero e.edge).trans e.src_eq)
  let σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X := F ≫ (fullSubcomplex X P).ι
  have h₁ : f₁ ≫ σ₀ = σX := by
    ext d a
    exact congrArg Subtype.val ((congrArg (fun φ => φ.app d ⟨f₁.app d a, Or.inl ⟨a, rfl⟩⟩) hF).trans
      (hw₁ d a _))
  have h₂ : σ₀.app _ (hornInitialEdge n) = e.edge := by
    have h := congrArg Subtype.val ((congrArg (fun φ => φ.app _ ⟨f₂.app _
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)), Or.inr ⟨_, rfl⟩⟩) hF).trans
        (hw₂ _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) _))
    have hid : ∀ {Z : SSet.{u}} (g : (Δ[1] : SSet.{u}) ⟶ Z),
        g.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = SSet.yonedaEquiv g := fun g => rfl
    refine Eq.trans ?_ (h.trans ((hid _).trans (Equiv.apply_symm_apply _ _)))
    exact congrArg (σ₀.app _) ((hid f₂).trans (Equiv.apply_symm_apply _ _)).symm
  obtain ⟨τN, hτN⟩ : ∃ τN : Δ[n + 2] ⟶ N, σ₀ ≫ q ≫ π = Λ[n + 2, 0].ι ≫ τN := by
    obtain _ | m := n
    · have hs : X.δ 1 (SSet.yonedaEquiv (horn₂₀.ι₀₂ ≫ σ₀)) = y.1 := by
        have h01 : SSet.yonedaEquiv (horn₂₀.ι₀₁ ≫ σ₀) = e.edge := by
          rw [SSet.yonedaEquiv_comp, horn.yonedaEquiv_ι, horn_face_zero_two]
          exact h₂
        rw [← yonedaEquiv_δ_comp, ← reassoc_of% horn₂₀.isPushout.w, yonedaEquiv_δ_comp, h01]
        exact e.src_eq
      have ht : X.δ 0 (SSet.yonedaEquiv (horn₂₀.ι₀₂ ≫ σ₀)) ∈ Q := by
        rw [← yonedaEquiv_δ_comp]
        have hv : stdSimplex.δ 0 ≫ horn₂₀.ι₀₂ =
            SSet.yonedaEquiv.symm (f₁.app _ (boundaryVertex 0 1)) := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply]
          refine Subtype.ext (stdSimplex.ext _ _ fun l => ?_)
          rw [Subsingleton.elim (α := Fin 1) l 0]
          rfl
        rw [← Category.assoc, hv, yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
        exact (congrArg (fun φ => φ.app _ (boundaryVertex 0 1)) h₁).symm ▸ hQ _
      obtain ⟨t, ht₂, ht₁⟩ := hex _ ht (Edge.mk _ hs rfl)
      refine ⟨SSet.yonedaEquiv.symm t, horn₂₀.isPushout.hom_ext ?_ ?_⟩
      · apply SSet.yonedaEquiv.injective
        rw [horn.ι_ι_assoc, yonedaEquiv_δ_comp, Equiv.apply_symm_apply, ht₂, SSet.yonedaEquiv_comp,
          horn.yonedaEquiv_ι, horn_face_zero_two]
        exact congrArg (fun w => π.app _ (q.app _ w)) h₂
      · apply SSet.yonedaEquiv.injective
        rw [horn.ι_ι_assoc, yonedaEquiv_δ_comp, Equiv.apply_symm_apply, ht₁]
        refine ((SSet.yonedaEquiv_comp _ (q ≫ π)).symm.trans ?_).symm
        exact SSet.yonedaEquiv_comp _ _
    · obtain ⟨τN, hτ⟩ := exists_horn_zero_extension hmono m (σ₀ ≫ q ≫ π)
        (congrArg (fun w => π.app _ (q.app _ w)) h₂)
      exact ⟨τN, hτ.symm⟩
  obtain ⟨σ₁, hσ₁, -⟩ := he n (σ₀ ≫ q) τN ((Category.assoc _ _ _).trans hτN)
    (congrArg (q.app _) h₂)
  have := hq _ (leftHornInclusions.intro (n := n + 1) 0 Fin.last_pos)
  have sq : CommSq σ₀ Λ[n + 2, 0].ι q σ₁ := ⟨hσ₁.symm⟩
  have hl : ∂Δ[n + 1].ι ≫ stdSimplex.δ 0 ≫ sq.lift = σX := by
    refine Eq.trans ?_ ((congrArg (f₁ ≫ ·) sq.fac_left).trans h₁)
    rw [← Category.assoc, ← Category.assoc, Subcomplex.lift_ι]
  refine ⟨Subcomplex.lift (stdSimplex.δ 0 ≫ sq.lift) (range_le_fullSubcomplex _ fun v => ?_), ?_⟩
  · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    have h := congrArg (fun φ => φ.app (op ⦋0⦌) (boundaryVertex n i)) hl
    exact h.symm ▸ hQ (boundaryVertex n i)
  · rw [← cancel_mono (fullSubcomplex X Q).ι, Category.assoc, Subcomplex.lift_ι]
    exact hl

section Nerve

variable {C : Type u} [Category.{v} C]

/-- Triangles of a nerve on a first edge that is an epimorphism are determined by their long
edge. -/
theorem nerve_eq_of_epi {a b : (nerve C) _⦋0⦌} (e : Edge a b) [Epi (nerve.homEquiv e)]
    {s t : (nerve C) _⦋2⦌} (hs : (nerve C).δ 2 s = e.edge) (ht : (nerve C).δ 2 t = e.edge)
    (h : (nerve C).δ 1 s = (nerve C).δ 1 t) : s = t := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  have hepi : Epi (ComposableArrows.mk₁ f).hom := by
    rw [← nerve.homEquiv_edgeMk f]
    assumption
  rw [nerve.edgeMk_edge] at hs ht
  let S : ComposableArrows C 2 := s
  let T : ComposableArrows C 2 := t
  have o0 : S.obj 0 = T.obj 0 := congrArg (fun x : ComposableArrows C 1 => x.obj 0) (hs.trans ht.symm)
  have o1 : S.obj 1 = T.obj 1 := congrArg (fun x : ComposableArrows C 1 => x.obj 1) (hs.trans ht.symm)
  have o2 : S.obj 2 = T.obj 2 := congrArg (fun x : ComposableArrows C 1 => x.obj 1) h
  have m01 : S.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) =
      eqToHom o0 ≫ T.map (homOfLE (by decide)) ≫ eqToHom o1.symm :=
    Functor.congr_hom (hs.trans ht.symm) (homOfLE (Fin.zero_le (1 : Fin 2)))
  have m02 : S.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) =
      eqToHom o0 ≫ T.map (homOfLE (by decide)) ≫ eqToHom o2.symm :=
    Functor.congr_hom h (homOfLE (Fin.zero_le (1 : Fin 2)))
  refine ComposableArrows.ext₂ (f := S) (g := T) o0 o1 o2 m01 ?_
  have : Epi (S.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))) := by
    have h' : (((nerve C).δ 2 s : ComposableArrows C 1).hom) =
        eqToHom (congrArg (fun x : ComposableArrows C 1 => x.obj 0) hs) ≫
          (ComposableArrows.mk₁ f).hom ≫
          eqToHom (congrArg (fun x : ComposableArrows C 1 => x.obj 1) hs).symm :=
      Functor.congr_hom hs (homOfLE (Fin.zero_le (1 : Fin 2)))
    change Epi ((((nerve C).δ 2 s : ComposableArrows C 1)).hom)
    rw [h']
    infer_instance
  show S.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) =
    eqToHom o1 ≫ T.map (homOfLE (by decide)) ≫ eqToHom o2.symm
  rw [← cancel_epi (S.map (homOfLE (Fin.zero_le (1 : Fin 3)))), ← S.map_comp]
  refine Eq.trans m02 ?_
  rw [m01]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← T.map_comp_assoc]
  rfl

/-- A factorisation of one edge of a nerve through another with the same source gives a
triangle. -/
theorem nerve_exists_triangle {a b c : (nerve C) _⦋0⦌} (e : Edge a b) (h : Edge a c)
    (g : nerveEquiv b ⟶ nerveEquiv c) (w : nerve.homEquiv e ≫ g = nerve.homEquiv h) :
    ∃ t : (nerve C) _⦋2⦌, (nerve C).δ 2 t = e.edge ∧ (nerve C).δ 1 t = h.edge := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective c
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  obtain ⟨f', rfl⟩ := nerve.edgeMk_surjective h
  rw [nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk] at w
  exact ⟨ComposableArrows.mk₂ f g, nerve.δ₂_mk₂_eq f g,
    (nerve.δ₁_mk₂_eq f g).trans (congrArg ComposableArrows.mk₁ w)⟩

variable {X D : SSet.{max u v}} {q : X ⟶ D} {π : D ⟶ nerve C}

/-- `InfinityCat.IsStronglyInitial.push` over the nerve of a category: the morphism under the
edge is an epimorphism through which those under the edges into `Q` factor. -/
theorem IsStronglyInitial.push_nerve (hq : leftFibrations q) {P Q : Set (X _⦋0⦌)} (hQP : Q ⊆ P)
    {y : (fullSubcomplex X P : SSet.{max u v}) _⦋0⦌} (hy : IsStronglyInitial y)
    {z : (fullSubcomplex X Q : SSet.{max u v}) _⦋0⦌} (e : Edge y.1 z.1)
    (he : IsCoCartesianEdge π (q.app _ e.edge)) [Epi (nerve.homEquiv (e.map (q ≫ π)))]
    (hex : ∀ x ∈ Q, ∀ h : Edge y.1 x,
      ∃ g, nerve.homEquiv (e.map (q ≫ π)) ≫ g = nerve.homEquiv (h.map (q ≫ π))) :
    IsStronglyInitial z := by
  refine hy.push hq hQP e he (fun s t hs ht h => nerve_eq_of_epi (e.map (q ≫ π)) hs ht h)
    fun x hx h => ?_
  obtain ⟨g, hg⟩ := hex x hx h
  exact nerve_exists_triangle (e.map (q ≫ π)) (h.map (q ≫ π)) g hg

end Nerve

end InfinityCat
