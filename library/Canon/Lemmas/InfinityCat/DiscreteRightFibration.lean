import Canon.Lemmas.InfinityCat.RightAnodyne

/-!
# Discrete right fibrations

A map `q : X ⟶ T` of simplicial sets is a discrete right fibration when every simplex of `T`
has exactly one lift to `X` with a prescribed last vertex.  Such a map is a right fibration,
maps into `X` are determined by their composite with `q` and their values on vertices, and a
homotopy into `X` over a constant homotopy of `T` is constant.  Consequently a cofinal map has
the extension property for sections of discrete right fibrations.

## Main definitions and results

* `InfinityCat.IsDiscreteRightFibration`: unique lifting of simplices with prescribed last
  vertex.
* `InfinityCat.IsDiscreteRightFibration.hom_ext`: maps into the source with the same composite
  to the base that agree on vertices are equal.
* `InfinityCat.IsDiscreteRightFibration.ι₀_comp_eq_ι₁_comp`: a homotopy over a constant
  homotopy of the base has equal ends.
* `InfinityCat.IsDiscreteRightFibration.isRightFibration`: a discrete right fibration is a
  right fibration.
* `InfinityCat.IsDiscreteRightFibration.exists_section_of_isCofinal`: a lift of a cofinal map
  through a discrete right fibration is the restriction of a section.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {S T X A : SSet.{u}}

/-- A map `q : X ⟶ T` of simplicial sets is a *discrete right fibration* if every simplex of
`T` has exactly one lift to `X` with a prescribed last vertex over its last vertex. -/
def IsDiscreteRightFibration (q : X ⟶ T) : Prop :=
  ∀ (n : ℕ) (t : T _⦋n⦌) (x : X _⦋0⦌), q.app _ x = vertexOf t (Fin.last n) →
    ∃! y : X _⦋n⦌, q.app _ y = t ∧ vertexOf y (Fin.last n) = x

/-- The vertex `i` of the simplex classified by a map `τ : Δ[m] ⟶ X` is the image of the
vertex `i` of `Δ[m]`. -/
lemma vertexOf_yonedaEquiv {m : ℕ} (τ : (Δ[m] : SSet.{u}) ⟶ X) (i : Fin (m + 1)) :
    vertexOf (SSet.yonedaEquiv τ) i = τ.app _ (stdSimplex.obj₀Equiv.symm i) := by
  have h : SSet.yonedaEquiv τ = τ.app _ (SSet.yonedaEquiv (𝟙 Δ[m])) :=
    congrArg SSet.yonedaEquiv (Category.id_comp τ).symm
  rw [h, vertexOf_app]
  rfl

/-- The last vertex of an edge is its face opposite to the vertex `0`. -/
lemma vertexOf_last_one (y : X _⦋1⦌) : vertexOf y (Fin.last 1) = X.δ 0 y :=
  congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦ X.map f.op y)
    (SimplexCategory.Hom.ext_zero_left _ _)

namespace IsDiscreteRightFibration

variable {q : X ⟶ T}

/-- Two simplices of the source of a discrete right fibration with the same image and the same
last vertex are equal. -/
lemma eq_of_app_eq (hq : IsDiscreteRightFibration q) {n : ℕ} {y y' : X _⦋n⦌}
    (h : q.app _ y = q.app _ y') (hv : vertexOf y (Fin.last n) = vertexOf y' (Fin.last n)) :
    y = y' :=
  (hq n (q.app _ y') (vertexOf y' (Fin.last n)) (vertexOf_app q y' _).symm).unique ⟨h, hv⟩
    ⟨rfl, rfl⟩

/-- Two maps into the source of a discrete right fibration with the same composite to the base
that agree on vertices are equal. -/
lemma hom_ext (hq : IsDiscreteRightFibration q) {f₀ f₁ : S ⟶ X} (h : f₀ ≫ q = f₁ ≫ q)
    (hv : ∀ s : S _⦋0⦌, f₀.app _ s = f₁.app _ s) : f₀ = f₁ := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  induction n using Opposite.rec with | _ n =>
  induction n using SimplexCategory.rec with | _ n =>
  refine hq.eq_of_app_eq ?_ ?_
  · exact congrFun (congrArg (fun g : S ⟶ T ↦ (g.app (op ⦋n⦌) : _ → _)) h) x
  · rw [vertexOf_app, vertexOf_app]
    exact hv _

/-- Two maps into the source of a discrete right fibration with the same composite to the base
that agree at the target of an edge agree at its source. -/
lemma app_δ_one_eq (hq : IsDiscreteRightFibration q) {f₀ f₁ : S ⟶ X} (h : f₀ ≫ q = f₁ ≫ q)
    (e : S _⦋1⦌) (he : f₀.app _ (S.δ 0 e) = f₁.app _ (S.δ 0 e)) :
    f₀.app _ (S.δ 1 e) = f₁.app _ (S.δ 1 e) := by
  have key : f₀.app _ e = f₁.app _ e := by
    refine hq.eq_of_app_eq ?_ ?_
    · exact congrFun (congrArg (fun g : S ⟶ T ↦ (g.app (op ⦋1⦌) : _ → _)) h) e
    · rw [vertexOf_app, vertexOf_app]
      rw [vertexOf_last_one]
      exact he
  exact (NatTrans.naturality_apply f₀ _ e).trans
    ((congrArg (X.δ 1) key).trans (NatTrans.naturality_apply f₁ _ e).symm)

/-- An edge of the source of a discrete right fibration over a degenerate edge of the base has
equal ends. -/
lemma δ_one_eq_δ_zero (hq : IsDiscreteRightFibration q) (e : X _⦋1⦌) (t : T _⦋0⦌)
    (he : q.app _ e = T.σ 0 t) : X.δ 1 e = X.δ 0 e := by
  have h0 : T.δ 0 (T.σ 0 t) = t :=
    congrFun (congrArg (fun g : T _⦋0⦌ ⟶ T _⦋0⦌ ↦ (g : T _⦋0⦌ → T _⦋0⦌))
      (SimplicialObject.δ_comp_σ_self T (i := 0))) t
  have h1 : X.δ 1 (X.σ 0 (X.δ 0 e)) = X.δ 0 e :=
    congrFun (congrArg (fun g : X _⦋0⦌ ⟶ X _⦋0⦌ ↦ (g : X _⦋0⦌ → X _⦋0⦌))
      (SimplicialObject.δ_comp_σ_succ X (i := 0))) (X.δ 0 e)
  have h2 : X.δ 0 (X.σ 0 (X.δ 0 e)) = X.δ 0 e :=
    congrFun (congrArg (fun g : X _⦋0⦌ ⟶ X _⦋0⦌ ↦ (g : X _⦋0⦌ → X _⦋0⦌))
      (SimplicialObject.δ_comp_σ_self X (i := 0))) (X.δ 0 e)
  have key : e = X.σ 0 (X.δ 0 e) := by
    refine hq.eq_of_app_eq ?_ ?_
    · have e1 : q.app _ (X.σ 0 (X.δ 0 e)) = T.σ 0 (T.δ 0 (q.app _ e)) :=
        (NatTrans.naturality_apply q _ _).trans
          (congrArg (T.σ 0) (NatTrans.naturality_apply q _ _))
      rw [e1, he, h0]
    · rw [vertexOf_last_one, vertexOf_last_one, h2]
  calc X.δ 1 e = X.δ 1 (X.σ 0 (X.δ 0 e)) := congrArg (X.δ 1) key
    _ = X.δ 0 e := h1

/-- A homotopy into the source of a discrete right fibration that lies over a constant
homotopy of the base is constant: its two ends are equal. -/
lemma ι₀_comp_eq_ι₁_comp (hq : IsDiscreteRightFibration q) (H : A ⊗ Δ[1] ⟶ X) (π : A ⟶ T)
    (hH : H ≫ q = fst _ _ ≫ π) : ι₀ ≫ H = ι₁ ≫ H := by
  refine hq.hom_ext ?_ fun a ↦ ?_
  · rw [Category.assoc, Category.assoc, hH, ι₀_fst_assoc, ι₁_fst_assoc]
  · have he : q.app _ (homotopyEdge H a).edge = T.σ 0 (π.app _ a) := by
      have e1 : q.app _ (homotopyEdge H a).edge =
          (H ≫ q).app _ ((A.σ 0 a, SSet.yonedaEquiv (𝟙 Δ[1])) : (A ⊗ Δ[1]) _⦋1⦌) := rfl
      rw [e1, hH]
      exact NatTrans.naturality_apply π _ a
    exact (homotopyEdge H a).src_eq.symm.trans
      ((hq.δ_one_eq_δ_zero _ _ he).trans (homotopyEdge H a).tgt_eq)

/-- A discrete right fibration is a right fibration: the unique lift of a simplex of the base
with the last vertex prescribed by a horn restricts to the horn. -/
theorem isRightFibration (hq : IsDiscreteRightFibration q) : IsRightFibration q := by
  intro n i hi σ₀ τ hsq
  have lift : ∀ x : X _⦋0⦌,
      q.app _ x = τ.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) →
      ∃ σ : Δ[n + 1] ⟶ X, σ ≫ q = τ ∧
        σ.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) = x := by
    intro x hx
    obtain ⟨y, ⟨hy, hyv⟩, -⟩ := hq (n + 1) (SSet.yonedaEquiv τ) x
      (by rw [vertexOf_yonedaEquiv]; exact hx)
    refine ⟨SSet.yonedaEquiv.symm y, ?_, ?_⟩
    · apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hy
    · rw [← vertexOf_yonedaEquiv, Equiv.apply_symm_apply]
      exact hyv
  obtain _ | m := n
  · have hi1 : i = 1 := by
      fin_cases i
      · exact absurd hi (lt_irrefl _)
      · rfl
    subst hi1
    obtain ⟨σ, hσ, hσv⟩ := lift (σ₀.app _ hornOneVertex)
      (congrFun (congrArg (fun g : (Λ[1, 1] : SSet.{u}) ⟶ T ↦ (g.app (op ⦋0⦌) : _ → _)) hsq)
        hornOneVertex)
    exact ⟨σ, horn_one_one_hom_ext hσv, hσ⟩
  · obtain ⟨σ, hσ, hσv⟩ := lift (σ₀.app _ (hornVertex m i (Fin.last _)))
      (congrFun (congrArg (fun g : (Λ[m + 2, i] : SSet.{u}) ⟶ T ↦ (g.app (op ⦋0⦌) : _ → _))
        hsq) (hornVertex m i (Fin.last _)))
    refine ⟨σ, ?_, hσ⟩
    have hcomp : (Λ[m + 2, i].ι ≫ σ) ≫ q = σ₀ ≫ q := by rw [Category.assoc, hσ, hsq]
    have hne : ∀ a : Fin (m + 3), a ≠ 0 →
        (Λ[m + 2, i].ι ≫ σ).app _ (hornVertex m i a) = σ₀.app _ (hornVertex m i a) := by
      intro a ha
      have hs : ({i, a, Fin.last (m + 2)} : Finset (Fin (m + 3))) ⊆ Finset.univ.erase 0 := by
        intro b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        rcases hb with rfl | rfl | rfl
        · exact hi.ne'
        · exact ha
        · exact (Fin.last_pos).ne'
      have hc : Finset.card {i, a, Fin.last (m + 2)} ≤ m + 2 :=
        (Finset.card_le_card hs).trans
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega)
      obtain ⟨e, he1, he0⟩ := exists_horn_edge m i a (Fin.last _) (Fin.le_last a) hc
      rw [← he1]
      exact hq.app_δ_one_eq hcomp e (by rw [he0]; exact hσv)
    refine hq.hom_ext hcomp fun w ↦ ?_
    rw [eq_hornVertex m i w]
    by_cases h0 : stdSimplex.obj₀Equiv w.1 = 0
    · rw [h0]
      have hs : ({i, 0, i} : Finset (Fin (m + 3))) ⊆ {i, 0} := by
        intro b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb ⊢
        tauto
      have hc : Finset.card {i, 0, i} ≤ m + 2 :=
        (Finset.card_le_card hs).trans (Finset.card_le_two.trans (by omega))
      obtain ⟨e, he1, he0⟩ := exists_horn_edge m i 0 i (Fin.zero_le i) hc
      rw [← he1]
      exact hq.app_δ_one_eq hcomp e (by rw [he0]; exact hne i hi.ne')
    · exact hne _ h0

end IsDiscreteRightFibration


namespace IsDiscreteRightFibration

variable {q : X ⟶ T}

/-- A discrete right fibration followed by an isomorphism is a discrete right fibration. -/
lemma comp_iso (hq : IsDiscreteRightFibration q) {T' : SSet.{u}} (e : T ≅ T') :
    IsDiscreteRightFibration (q ≫ e.hom) := by
  have h₁ : ∀ {m : SimplexCategoryᵒᵖ} (t : T.obj m), e.inv.app m (e.hom.app m t) = t :=
    fun {m} t ↦ congrFun (congrArg (fun g : T ⟶ T ↦ (g.app m : _ → _)) e.hom_inv_id) t
  have h₂ : ∀ {m : SimplexCategoryᵒᵖ} (t : T'.obj m), e.hom.app m (e.inv.app m t) = t :=
    fun {m} t ↦ congrFun (congrArg (fun g : T' ⟶ T' ↦ (g.app m : _ → _)) e.inv_hom_id) t
  intro n t x hx
  have hx' : q.app _ x = vertexOf (e.inv.app _ t) (Fin.last n) := by
    rw [vertexOf_app, ← hx]
    exact (h₁ _).symm
  obtain ⟨y, ⟨hy, hyv⟩, hu⟩ := hq n (e.inv.app _ t) x hx'
  refine ⟨y, ⟨(congrArg (e.hom.app _) hy).trans (h₂ t), hyv⟩, ?_⟩
  rintro y' ⟨hy', hyv'⟩
  exact hu y' ⟨(h₁ _).symm.trans (congrArg (e.inv.app _) hy'), hyv'⟩

/-- A cofinal map has the extension property for sections of discrete right fibrations: a
lift of the cofinal map `p : S ⟶ T` through a discrete right fibration `q : X ⟶ T` is the
restriction of a section of `q`. -/
theorem exists_section_of_isCofinal (hq : IsDiscreteRightFibration q) {p : S ⟶ T}
    (hp : IsCofinal p) (l : S ⟶ X) (hl : l ≫ q = p) :
    ∃ k : T ⟶ X, k ≫ q = 𝟙 T ∧ p ≫ k = l := by
  obtain ⟨g, -, ⟨H⟩⟩ := hp X q hq.isRightFibration
  let β : Δ[0] ⟶ mapOver p q :=
    mapOver.curry p q (fst S Δ[0] ≫ l) (by rw [Category.assoc, hl])
  have hβ : (S ◁ β) ≫ mapOver.ev p q = fst S Δ[0] ≫ l := mapOver.whiskerLeft_curry_ev p q _ _
  let Ψ : (S ⊗ Δ[0]) ⊗ Δ[1] ⟶ X :=
    (α_ S Δ[0] Δ[1]).hom ≫ (S ◁ ((β ▷ Δ[1]) ≫ H.h)) ≫ mapOver.ev p q
  have hΨ : Ψ ≫ q = fst _ _ ≫ (fst S Δ[0] ≫ p) := by
    simp only [Ψ, Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc,
      associator_hom_fst_assoc]
  have hends := hq.ι₀_comp_eq_ι₁_comp Ψ _ hΨ
  have e₀ : (ι₀ : S ⊗ Δ[0] ⟶ _) ≫ (α_ S Δ[0] Δ[1]).hom = S ◁ ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, associator_hom_fst, ι₀_fst_assoc, whiskerLeft_fst]
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, associator_hom_snd_fst, ι₀_fst_assoc,
          whiskerLeft_snd, Category.assoc, ι₀_fst, Category.comp_id]
      · rw [Category.assoc, Category.assoc, associator_hom_snd_snd, ι₀_snd,
          whiskerLeft_snd, Category.assoc, ι₀_snd, comp_const]
  have e₁ : (ι₁ : S ⊗ Δ[0] ⟶ _) ≫ (α_ S Δ[0] Δ[1]).hom = S ◁ ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, associator_hom_fst, ι₁_fst_assoc, whiskerLeft_fst]
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, associator_hom_snd_fst, ι₁_fst_assoc,
          whiskerLeft_snd, Category.assoc, ι₁_fst, Category.comp_id]
      · rw [Category.assoc, Category.assoc, associator_hom_snd_snd, ι₁_snd,
          whiskerLeft_snd, Category.assoc, ι₁_snd, comp_const]
  have key : (S ◁ (β ≫ g ≫ mapOver.restrict p q)) ≫ mapOver.ev p q =
      (S ◁ β) ≫ mapOver.ev p q := by
    have h0 : ι₀ ≫ Ψ = (S ◁ (β ≫ g ≫ mapOver.restrict p q)) ≫ mapOver.ev p q := by
      change ι₀ ≫ (α_ S Δ[0] Δ[1]).hom ≫ (S ◁ ((β ▷ Δ[1]) ≫ H.h)) ≫ mapOver.ev p q = _
      rw [← Category.assoc, e₀, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        ← Category.assoc, ι₀_comp, Category.assoc, H.h₀]
    have h1 : ι₁ ≫ Ψ = (S ◁ β) ≫ mapOver.ev p q := by
      change ι₁ ≫ (α_ S Δ[0] Δ[1]).hom ≫ (S ◁ ((β ▷ Δ[1]) ≫ H.h)) ≫ mapOver.ev p q = _
      rw [← Category.assoc, e₁, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        ← Category.assoc, ι₁_comp, Category.assoc, H.h₁, Category.comp_id]
    rw [← h0, ← h1, hends]
  refine ⟨lift (𝟙 T) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ (T ◁ (β ≫ g)) ≫
    mapOver.ev (𝟙 T) q, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, mapOver.ev_comp, Category.comp_id, whiskerLeft_fst,
      lift_fst]
  · have e : p ≫ lift (𝟙 T) (const (stdSimplex.obj₀Equiv.symm 0)) =
        lift (𝟙 S) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ (p ▷ Δ[0]) := by
      rw [lift_whiskerRight, Category.id_comp, comp_lift, Category.comp_id, comp_const]
    rw [← Category.assoc, e, Category.assoc, ← Category.assoc (p ▷ _), ← whisker_exchange,
      Category.assoc, ← mapOver.whiskerLeft_restrict_ev, ← Category.assoc (S ◁ _),
      ← MonoidalCategory.whiskerLeft_comp, Category.assoc, key, hβ, lift_fst_assoc,
      Category.id_comp]

end IsDiscreteRightFibration

end InfinityCat
