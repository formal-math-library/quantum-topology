import Canon.Lemmas.InfinityCat.StronglyInitialExtension
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Strong initiality is invariant under equivalence

* `InfinityCat.IsStronglyInitial.of_invStruct`: in a quasicategory, a vertex with an invertible
  edge from a strongly initial vertex is strongly initial.
* `InfinityCat.IsStronglyInitial.exists_invStruct`: two strongly initial vertices are joined by
  an invertible edge.

For the first, let `e : x ⟶ y` have an inverse and let `σ` be a boundary at `y`.  Two inner horns
factor the cone of `y` on the faces of `σ` through `x`; the face that avoids `y` is filled by
strong initiality of `x`, and one more inner horn gives a simplex one of whose faces fills `σ`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X : SSet.{u}}

/-- The map `Δ[a] ⟶ Δ[b]` of a monotone map of vertices. -/
def mapOfMonotone {a b : ℕ} (f : Fin (a + 1) →o Fin (b + 1)) : (Δ[a] : SSet.{u}) ⟶ Δ[b] :=
  stdSimplex.map (SimplexCategory.Hom.mk f)

/-- In a quasicategory, the cones of `y` on a simplicial set factor through `x` when `x ⟶ y`
has an inverse. -/
theorem exists_factor_cone [Quasicategory X] {x y : X _⦋0⦌} {e : Edge x y} (I : e.InvStruct)
    {L : SSet.{u}} (c : L ⊗ Δ[1] ⟶ X)
    (hc : ∀ d l, c.app d (l, (Δ[1] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (stdSimplex.obj₀Equiv.symm 0)) = X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op y) :
    ∃ M : L ⊗ Δ[2] ⟶ X,
      (∀ d l (w : (Δ[2] : SSet.{u}).obj d),
        w ∈ (stdSimplex.face {0, 2} : (Δ[2] : SSet.{u}).Subcomplex).obj d →
          M.app d (l, w) = c.app d (l, (stdSimplex.map (SimplexCategory.σ 0)).app d w)) ∧
      ∀ l, M.app (op ⦋0⦌) (l, stdSimplex.obj₀Equiv.symm 1) = x := by
  let E : L ⊗ Δ[2] ⟶ X :=
    snd _ _ ≫ stdSimplex.map (SimplexCategory.σ 1) ≫ SSet.yonedaEquiv.symm e.edge
  let P₀₁ : (L ⊗ Δ[2]).Subcomplex :=
    (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).preimage (snd L Δ[2])
  let P₁₂ : (L ⊗ Δ[2]).Subcomplex :=
    (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex).preimage (snd L Δ[2])
  have hy : ∀ (m : ℕ) (w : (Δ[1] : SSet.{u}) _⦋m⦌), (∀ j, w j = 1) →
      (SSet.yonedaEquiv.symm e.edge).app _ w = X.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op y := by
    intro m w hw
    have h : w = (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op
        (stdSimplex.obj₀Equiv.symm 1) := stdSimplex.ext _ _ fun j ↦ hw j
    rw [h, NatTrans.naturality_apply]
    refine congrArg _ (Eq.trans ?_ e.tgt_eq)
    exact congrArg (X.map · e.edge) (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun j ↦ by
        obtain rfl := Subsingleton.elim (α := Fin 1) j 0
        rfl))))
  have hc' : ∀ (m : ℕ) l (w : (Δ[1] : SSet.{u}) _⦋m⦌), (∀ j, w j = 0) →
      c.app _ (l, w) = X.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op y := fun m l w hw ↦
    (congrArg (fun w ↦ c.app _ (l, w)) (stdSimplex.ext _ _ fun j ↦ hw j)).trans (hc (op ⦋m⦌) l)
  obtain ⟨f, hf₀₁, hf₁₂⟩ := exists_glue P₀₁ P₁₂
    ((⊥ : L.Subcomplex).unionProd Λ[2, 1]) (by
      intro d q hq
      have h := ((Subcomplex.mem_unionProd_iff _ _ _).1 hq).resolve_right fun h ↦ h.elim
      rw [← horn₂₁.sq.sup_eq] at h
      exact h.imp id id)
    (P₀₁.ι ≫ E) (P₁₂.ι ≫ (L ◁ stdSimplex.map (SimplexCategory.σ 0)) ≫ c) (by
    rintro ⟨⟨m⟩⟩ ⟨l, w⟩ h₁ h₂
    have hw : ∀ j, w j = 1 := fun j ↦ by
      have key : ∀ i : Fin 3, i ∈ ({0, 1} : Finset (Fin 3)) → i ∈ ({1, 2} : Finset (Fin 3)) →
          i = 1 := by decide
      exact key _ ((stdSimplex.mem_face_iff _ w).1 h₁ j) ((stdSimplex.mem_face_iff _ w).1 h₂ j)
    refine (hy m _ fun j ↦ ?_).trans (hc' m l _ fun j ↦ ?_).symm
    · change Fin.predAbove 1 (w j) = 1
      rw [hw j]
      rfl
    · change Fin.predAbove 0 (w j) = 0
      rw [hw j]
      rfl)
  obtain ⟨W, hW⟩ := exists_inner_extension (innerAnodyneExtensions_unionProd_ι
    (⊥ : L.Subcomplex) (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex)
    (innerAnodyneExtensions.horn_ι (by decide) (by decide))) f
  have hW₀₁ : ∀ d l (w : (Δ[2] : SSet.{u}).obj d),
      w ∈ (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).obj d →
        W.app d (l, w) = E.app d (l, w) := fun d l w hw ↦ by
    have hq : (l, w) ∈ ((⊥ : L.Subcomplex).unionProd Λ[2, 1]).obj d :=
      (Subcomplex.mem_unionProd_iff (⊥ : L.Subcomplex) Λ[2, 1] _).2
        (Or.inl (horn₂₁.sq.le₂₄ _ hw))
    exact (congrArg (fun φ ↦ φ.app d ⟨(l, w), hq⟩) hW).trans (hf₀₁ d _ hq hw)
  have hW₁₂ : ∀ d l (w : (Δ[2] : SSet.{u}).obj d),
      w ∈ (stdSimplex.face {1, 2} : (Δ[2] : SSet.{u}).Subcomplex).obj d →
        W.app d (l, w) = c.app d (l, (stdSimplex.map (SimplexCategory.σ 0)).app d w) :=
    fun d l w hw ↦ by
    have hq : (l, w) ∈ ((⊥ : L.Subcomplex).unionProd Λ[2, 1]).obj d :=
      (Subcomplex.mem_unionProd_iff (⊥ : L.Subcomplex) Λ[2, 1] _).2
        (Or.inl (horn₂₁.sq.le₃₄ _ hw))
    exact (congrArg (fun φ ↦ φ.app d ⟨(l, w), hq⟩) hW).trans (hf₁₂ d _ hq hw)
  let θ : (Δ[2] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm I.invHomId.simplex
  have hθ : ∀ i, stdSimplex.δ i ≫ θ = SSet.yonedaEquiv.symm (X.δ i I.invHomId.simplex) := fun i ↦
    SSet.yonedaEquiv.injective (by
      rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  have hθ₂ : stdSimplex.δ 0 ≫ θ = SSet.yonedaEquiv.symm e.edge := by rw [hθ, I.invHomId.d₀]
  have hθ₁ : stdSimplex.δ 1 ≫ θ = SSet.yonedaEquiv.symm (Edge.id y).edge := by
    rw [hθ, I.invHomId.d₁]
  let F₃ : (L ⊗ Δ[3]).Subcomplex :=
    (stdSimplex.face {0, 1, 2} : (Δ[3] : SSet.{u}).Subcomplex).preimage (snd L Δ[3])
  let F₁ : (L ⊗ Δ[3]).Subcomplex :=
    (stdSimplex.face {0, 2, 3} : (Δ[3] : SSet.{u}).Subcomplex).preimage (snd L Δ[3])
  let F₀ : (L ⊗ Δ[3]).Subcomplex :=
    (stdSimplex.face {1, 2, 3} : (Δ[3] : SSet.{u}).Subcomplex).preimage (snd L Δ[3])
  let cone : L ⊗ Δ[3] ⟶ X :=
    (L ◁ stdSimplex.map (SimplexCategory.σ 0 ≫ SimplexCategory.σ 0)) ≫ c
  let back : L ⊗ Δ[3] ⟶ X := snd _ _ ≫ stdSimplex.map (SimplexCategory.σ 2) ≫ θ
  obtain ⟨g, hg₁, hg₀⟩ := exists_glue F₁ F₀ (F₁ ⊔ F₀) le_rfl (F₁.ι ≫ cone)
    (F₀.ι ≫ (L ◁ stdSimplex.map (SimplexCategory.σ 0)) ≫ W) (by
    rintro ⟨⟨m⟩⟩ ⟨l, w⟩ h₁ h₀
    have key : ∀ i : Fin 4, i ∈ ({0, 2, 3} : Finset (Fin 4)) → i ∈ ({1, 2, 3} : Finset (Fin 4)) →
        i = 2 ∨ i = 3 := by decide
    have hw : ∀ j, w j = 2 ∨ w j = 3 := fun j ↦
      key _ ((stdSimplex.mem_face_iff _ w).1 h₁ j) ((stdSimplex.mem_face_iff _ w).1 h₀ j)
    refine Eq.trans ?_ (hW₁₂ _ l _ ((stdSimplex.mem_face_iff _ _).2 fun j ↦ ?_)).symm
    · rfl
    · change Fin.predAbove 0 (w j) ∈ _
      rcases hw j with h | h <;> rw [h] <;> decide)
  obtain ⟨G₀, hG₀₃, hG₀⟩ := exists_glue F₃ (F₁ ⊔ F₀) ((⊥ : L.Subcomplex).unionProd Λ[3, 2]) (by
      rintro ⟨⟨m⟩⟩ q hq
      have h := ((Subcomplex.mem_unionProd_iff _ _ _).1 hq).resolve_right fun h ↦ h.elim
      obtain ⟨j, hj, hjw⟩ := (mem_horn_iff_notMem_range _ _).1 h
      have h₀ : ∀ i : Fin 4, i ≠ 0 → i ∈ ({1, 2, 3} : Finset (Fin 4)) := by decide
      have h₁ : ∀ i : Fin 4, i ≠ 1 → i ∈ ({0, 2, 3} : Finset (Fin 4)) := by decide
      have h₃ : ∀ i : Fin 4, i ≠ 3 → i ∈ ({0, 1, 2} : Finset (Fin 4)) := by decide
      fin_cases j
      · exact Or.inr (Or.inr ((stdSimplex.mem_face_iff _ q.2).2 fun k ↦
          h₀ _ fun hk ↦ hjw ⟨k, hk⟩))
      · exact Or.inr (Or.inl ((stdSimplex.mem_face_iff _ q.2).2 fun k ↦
          h₁ _ fun hk ↦ hjw ⟨k, hk⟩))
      · exact absurd rfl hj
      · exact Or.inl ((stdSimplex.mem_face_iff _ q.2).2 fun k ↦ h₃ _ fun hk ↦ hjw ⟨k, hk⟩))
    (F₃.ι ≫ back) g (by
    rintro ⟨⟨m⟩⟩ ⟨l, w⟩ h₃ h
    rcases id h with h' | h'
    · refine Eq.trans ?_ (hg₁ _ _ h h').symm
      have key : ∀ i : Fin 4, i ∈ ({0, 1, 2} : Finset (Fin 4)) →
          i ∈ ({0, 2, 3} : Finset (Fin 4)) → i = 0 ∨ i = 2 := by decide
      have hw : ∀ j, w j = 0 ∨ w j = 2 := fun j ↦
        key _ ((stdSimplex.mem_face_iff _ w).1 h₃ j) ((stdSimplex.mem_face_iff _ w).1 h' j)
      refine Eq.trans ?_ (hc' m l _ fun j ↦ ?_).symm
      · change θ.app _ ((stdSimplex.map (SimplexCategory.σ 2)).app _ w) = _
        have hv : (stdSimplex.map (SimplexCategory.σ 2)).app _ w =
            (stdSimplex.map (SimplexCategory.δ 1)).app _
              ((stdSimplex.map (SimplexCategory.σ 0 ≫ SimplexCategory.σ 1)).app _ w) :=
          stdSimplex.ext _ _ fun j ↦ by
            change Fin.predAbove 2 (w j) =
              Fin.succAbove 1 (Fin.predAbove 1 (Fin.predAbove 0 (w j)))
            rcases hw j with h | h <;> rw [h] <;> rfl
        rw [hv]
        refine (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ X ↦ φ.app _ _) hθ₁).trans ?_
        refine (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ X ↦ φ.app _ _)
          (yonedaEquiv_symm_naturality_left (SimplexCategory.σ 0) y).symm).trans ?_
        exact congrArg (X.map · y) (Quiver.Hom.unop_inj
          (SimplexCategory.isTerminalZero.hom_ext _ _))
      · change Fin.predAbove 0 (Fin.predAbove 0 (w j)) = 0
        rcases hw j with h | h <;> rw [h] <;> rfl
    · refine Eq.trans ?_ (hg₀ _ _ h h').symm
      have key : ∀ i : Fin 4, i ∈ ({0, 1, 2} : Finset (Fin 4)) →
          i ∈ ({1, 2, 3} : Finset (Fin 4)) → i = 1 ∨ i = 2 := by decide
      have hw : ∀ j, w j = 1 ∨ w j = 2 := fun j ↦
        key _ ((stdSimplex.mem_face_iff _ w).1 h₃ j) ((stdSimplex.mem_face_iff _ w).1 h' j)
      refine Eq.trans ?_ (hW₀₁ _ l _ ((stdSimplex.mem_face_iff _ _).2 fun j ↦ ?_)).symm
      · change θ.app _ ((stdSimplex.map (SimplexCategory.σ 2)).app _ w) =
          (SSet.yonedaEquiv.symm e.edge).app _ ((stdSimplex.map (SimplexCategory.σ 1)).app _
            ((stdSimplex.map (SimplexCategory.σ 0)).app _ w))
        rw [← hθ₂]
        refine congrArg (θ.app _) (stdSimplex.ext _ _ fun j ↦ ?_)
        change Fin.predAbove 2 (w j) = Fin.succAbove 0 (Fin.predAbove 1 (Fin.predAbove 0 (w j)))
        rcases hw j with h | h <;> rw [h] <;> rfl
      · change Fin.predAbove 0 (w j) ∈ _
        rcases hw j with h | h <;> rw [h] <;> decide)
  obtain ⟨G, hG⟩ := exists_inner_extension (innerAnodyneExtensions_unionProd_ι
    (⊥ : L.Subcomplex) (Λ[3, 2] : (Δ[3] : SSet.{u}).Subcomplex)
    (innerAnodyneExtensions.horn_ι (by decide) (by decide))) G₀
  have hmem : ∀ d l (w : (Δ[3] : SSet.{u}).obj d) (hw : w ∈ (Λ[3, 2]).obj d),
      G.app d (l, w) = G₀.app d ⟨(l, w),
        (Subcomplex.mem_unionProd_iff (⊥ : L.Subcomplex) Λ[3, 2] _).2 (Or.inl hw)⟩ :=
    fun d l w hw ↦ congrArg (fun φ ↦ φ.app d ⟨(l, w),
      (Subcomplex.mem_unionProd_iff (⊥ : L.Subcomplex) Λ[3, 2] _).2 (Or.inl hw)⟩) hG
  refine ⟨(L ◁ stdSimplex.map (SimplexCategory.δ 2)) ≫ G, ?_, fun l ↦ ?_⟩
  · rintro ⟨⟨m⟩⟩ l w hw
    have key : ∀ i : Fin 3, i ∈ ({0, 2} : Finset (Fin 3)) → i = 0 ∨ i = 2 := by decide
    have hv : ∀ j, w j = 0 ∨ w j = 2 := fun j ↦ key _ ((stdSimplex.mem_face_iff _ w).1 hw j)
    let w' := (stdSimplex.map (SimplexCategory.δ 2)).app (op ⦋m⦌) w
    have h₁ : w' ∈ (stdSimplex.face {0, 2, 3} : (Δ[3] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) :=
      (stdSimplex.mem_face_iff _ _).2 fun j ↦ by
        change Fin.succAbove 2 (w j) ∈ _
        rcases hv j with h | h <;> rw [h] <;> decide
    have hΛ : w' ∈ (Λ[3, 2] : (Δ[3] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) :=
      (mem_horn_iff_notMem_range _ _).2 ⟨1, by decide, by
        rintro ⟨j, hj⟩
        change Fin.succAbove 2 (w j) = 1 at hj
        rcases hv j with h | h <;> rw [h] at hj <;> exact absurd hj (by decide)⟩
    have hq : (l, w') ∈ ((⊥ : L.Subcomplex).unionProd Λ[3, 2]).obj (op ⦋m⦌) :=
      (Subcomplex.mem_unionProd_iff (⊥ : L.Subcomplex) Λ[3, 2] _).2 (Or.inl hΛ)
    refine (hmem _ l w' hΛ).trans ((hG₀ (op ⦋m⦌) (l, w') hq (Or.inl h₁)).trans
      ((hg₁ (op ⦋m⦌) (l, w') (Or.inl h₁) h₁).trans ?_))
    refine congrArg (fun w ↦ c.app _ (l, w)) (stdSimplex.ext _ _ fun j ↦ ?_)
    change Fin.predAbove 0 (Fin.predAbove 0 (Fin.succAbove 2 (w j))) = Fin.predAbove 0 (w j)
    rcases hv j with h | h <;> rw [h] <;> rfl
  · let w' := (stdSimplex.map (SimplexCategory.δ 2)).app (op ⦋0⦌)
      ((stdSimplex.obj₀Equiv (n := 2)).symm 1 : (Δ[2] : SSet.{u}) _⦋0⦌)
    have hΛ : w' ∈ (Λ[3, 2] : (Δ[3] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) :=
      (mem_horn_iff_notMem_range _ _).2 ⟨0, by decide, by
        rintro ⟨j, hj⟩
        exact absurd (show (1 : Fin 4) = 0 from hj) (by decide)⟩
    have h₃ : w' ∈ (stdSimplex.face {0, 1, 2} : (Δ[3] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) :=
      (stdSimplex.mem_face_iff _ _).2 fun j ↦ show (1 : Fin 4) ∈ _ by decide
    have hq : (l, w') ∈ ((⊥ : L.Subcomplex).unionProd Λ[3, 2]).obj (op ⦋0⦌) :=
      (Subcomplex.mem_unionProd_iff (⊥ : L.Subcomplex) Λ[3, 2] _).2 (Or.inl hΛ)
    refine (hmem _ l w' hΛ).trans ((hG₀₃ (op ⦋0⦌) (l, w') hq h₃).trans ?_)
    refine Eq.trans ?_ e.src_eq
    have hv : (stdSimplex.map (SimplexCategory.σ 2)).app _ w' =
        (stdSimplex.δ (0 : Fin 3)).app _ (stdSimplex.obj₀Equiv.symm 0) :=
      stdSimplex.ext _ _ fun j ↦ by
        obtain rfl := Subsingleton.elim (α := Fin 1) j 0
        rfl
    change θ.app _ ((stdSimplex.map (SimplexCategory.σ 2)).app _ w') = _
    rw [hv]
    refine (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ X ↦ φ.app _ _) hθ₂).trans ?_
    exact congrArg (X.map · e.edge) (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun j ↦ by
        obtain rfl := Subsingleton.elim (α := Fin 1) j 0
        rfl))))

/-- A vertex with an invertible edge from a strongly initial vertex is strongly initial. -/
theorem IsStronglyInitial.of_invStruct [Quasicategory X] {x y : X _⦋0⦌}
    (hx : IsStronglyInitial x) {e : Edge x y} (I : e.InvStruct) : IsStronglyInitial y := by
  intro n σ hσ
  let L : (Δ[n + 1] : SSet.{u}).Subcomplex := Λ[n + 1, 0]
  let q : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n + 1] := mapOfPair
    ⟨fun a ↦ if a.2 = 0 then 0 else a.1, fun a b h ↦ by
      dsimp only
      split_ifs with ha hb hb
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd (le_antisymm (h.2.trans_eq hb) (Fin.zero_le _)) ha
      · exact h.1⟩
  let c : (L : SSet.{u}) ⊗ Δ[1] ⟶ X := Subcomplex.lift ((L.ι ▷ Δ[1]) ≫ q) (by
    rintro ⟨⟨d⟩⟩ _ ⟨⟨z, s⟩, rfl⟩
    obtain ⟨j, hj, hjz⟩ := (mem_horn_iff_notMem_range z.1 0).1 z.2
    refine (mem_boundary_iff_notMem_range _).2 ⟨j, ?_⟩
    rintro ⟨k, hk⟩
    change (if s k = 0 then (0 : Fin (n + 2)) else z.1 k) = j at hk
    split_ifs at hk with h
    · exact hj hk.symm
    · exact hjz ⟨k, hk⟩) ≫ σ
  obtain ⟨M, hM, hMx⟩ := exists_factor_cone I c (by
    rintro ⟨⟨d⟩⟩ z
    rw [← hσ, ← NatTrans.naturality_apply σ]
    exact congrArg (σ.app _) (Subtype.ext (stdSimplex.ext _ _ fun k ↦ rfl)))
  have hMσ : ∀ (d : ℕ) (z : (L : SSet.{u}) _⦋d⦌) (w : (Δ[2] : SSet.{u}) _⦋d⦌)
      (hz : z.1 ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋d⦌)),
      (∀ j, z.1 j = 0 ∧ w j = 0 ∨ w j = 2) → M.app _ (z, w) = σ.app _ ⟨z.1, hz⟩ := by
    intro d z w hz hw
    refine (hM _ z w ((stdSimplex.mem_face_iff _ w).2 fun j ↦ ?_)).trans
      (congrArg (σ.app _) (Subtype.ext (stdSimplex.ext _ _ fun j ↦ ?_)))
    · rcases hw j with ⟨-, h⟩ | h <;> rw [h] <;> decide
    · change (if Fin.predAbove 0 (w j) = 0 then (0 : Fin (n + 2)) else z.1 j) = z.1 j
      rcases hw j with ⟨h', h⟩ | h
      · rw [h, if_pos (by rfl)]
        exact h'.symm
      · rw [h, if_neg (by decide)]
  let a : (Δ[n + 1] : SSet.{u}) ⟶ Δ[2] := mapOfMonotone
    ⟨fun i ↦ if i = 0 then 1 else 2, fun i j hij ↦ by
      dsimp only
      split_ifs with hi hj hj
      · exact le_rfl
      · decide
      · exact absurd (le_antisymm (hij.trans_eq hj) (Fin.zero_le _)) hi
      · exact le_rfl⟩
  let F₁ : (Δ[n + 1] : SSet.{u}).Subcomplex := stdSimplex.face {0}ᶜ
  have hF₁ : ∀ (d : ℕ) (z : (Δ[n + 1] : SSet.{u}) _⦋d⦌), z ∈ F₁.obj (op ⦋d⦌) → ∀ j, z j ≠ 0 :=
    fun d z hz j ↦ by simpa using (stdSimplex.mem_face_iff _ z).1 hz j
  obtain ⟨β, hβL, hβF⟩ := exists_glue L (F₁ ⊓ ∂Δ[n + 1]) ∂Δ[n + 1] (by
      rintro ⟨⟨d⟩⟩ z hz
      obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range z).1 hz
      by_cases h : j = 0
      · subst h
        exact Or.inr ⟨(stdSimplex.mem_face_iff _ z).2 fun k ↦
          (by simpa using fun hk : z k = 0 ↦ hj ⟨k, hk⟩), hz⟩
      · exact Or.inl ((mem_horn_iff_notMem_range z 0).2 ⟨j, h, hj⟩))
    (CartesianMonoidalCategory.lift (𝟙 _) (L.ι ≫ a) ≫ M)
    (Subcomplex.lift (F₁ ⊓ ∂Δ[n + 1]).ι (by rintro d _ ⟨z, rfl⟩; exact z.2.2) ≫ σ) (by
    rintro ⟨⟨d⟩⟩ z hL hF
    refine hMσ d ⟨z, hL⟩ _ hF.2 fun j ↦ Or.inr ?_
    change (if z j = 0 then (1 : Fin 3) else 2) = 2
    rw [if_neg (hF₁ d z hF.1 j)])
  have h0L : (stdSimplex.obj₀Equiv.symm 0 : (Δ[n + 1] : SSet.{u}) _⦋0⦌) ∈ L.obj _ :=
    (mem_horn_iff_notMem_range _ 0).2 ⟨Fin.last _, (Fin.last_pos' ).ne', by
      rintro ⟨j, hj⟩
      exact (Fin.last_pos' (n := n + 1)).ne hj⟩
  obtain ⟨τ', hτ'⟩ := hx n β ((hβL _ _ (boundaryVertex n 0).2 h0L).trans
    ((congrArg (fun w ↦ M.app _ ((⟨_, h0L⟩ : (L : SSet.{u}) _⦋0⦌), w))
      (stdSimplex.ext _ (stdSimplex.obj₀Equiv.symm 1) fun j ↦ rfl)).trans (hMx _)))
  let R : (Δ[n + 2] : SSet.{u}).Subcomplex := L.preimage (stdSimplex.map (SimplexCategory.σ 0))
  let F : (Δ[n + 2] : SSet.{u}).Subcomplex := stdSimplex.face {0}ᶜ
  let b : (Δ[n + 2] : SSet.{u}) ⟶ Δ[2] := mapOfMonotone
    ⟨fun i ↦ ⟨min i.val 2, by omega⟩, fun i j hij ↦ Fin.mk_le_mk.2 (min_le_min hij le_rfl)⟩
  obtain ⟨f, hfR, hfF⟩ := exists_glue R F Λ[n + 2, 1] (by
      rintro ⟨⟨d⟩⟩ z hz
      obtain ⟨j, hj, hjz⟩ := (mem_horn_iff_notMem_range z 1).1 hz
      by_cases h : j = 0
      · subst h
        exact Or.inr ((stdSimplex.mem_face_iff _ z).2 fun k ↦
          (by simpa using fun hk : z k = 0 ↦ hjz ⟨k, hk⟩))
      · obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero h
        refine Or.inl ((mem_horn_iff_notMem_range _ 0).2 ⟨i, fun hi ↦ hj (by simp [hi]), ?_⟩)
        rintro ⟨k, hk⟩
        change Fin.predAbove 0 (z k) = i at hk
        by_cases hzk : z k = 0
        · rw [hzk] at hk
          exact hj (by simp [← hk])
        · obtain ⟨l, hl⟩ := Fin.eq_succ_of_ne_zero hzk
          rw [hl, Fin.predAbove_succ_of_le _ _ (Fin.zero_le _)] at hk
          exact hjz ⟨k, hl.trans (congrArg Fin.succ hk)⟩)
    (CartesianMonoidalCategory.lift (Subcomplex.lift (R.ι ≫ stdSimplex.map (SimplexCategory.σ 0))
      (by rintro d _ ⟨z, rfl⟩; exact z.2)) (R.ι ≫ b) ≫ M)
    (F.ι ≫ stdSimplex.map (SimplexCategory.σ 0) ≫ τ') (by
    rintro ⟨⟨d⟩⟩ z hR hF
    let z' := (stdSimplex.map (SimplexCategory.σ 0)).app (op ⦋d⦌) z
    have hz' : z' ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋d⦌) :=
      let ⟨j, _, hj⟩ := (mem_horn_iff_notMem_range z' 0).1 hR
      (mem_boundary_iff_notMem_range z').2 ⟨j, hj⟩
    refine Eq.trans ?_ (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ X ↦ φ.app _ ⟨z', hz'⟩) hτ').symm
    refine Eq.trans ?_ (hβL _ z' hz' hR).symm
    refine congrArg (fun w ↦ M.app _ ((⟨z', hR⟩ : (L : SSet.{u}) _⦋d⦌), w))
      (stdSimplex.ext _ _ fun j ↦ ?_)
    have hzj : z j ≠ 0 := by simpa using (stdSimplex.mem_face_iff _ z).1 hF j
    have key : ∀ i : Fin (n + 3), i ≠ 0 →
        (⟨min i.val 2, by omega⟩ : Fin 3) = if Fin.predAbove 0 i = 0 then 1 else 2 := by
      intro i hi
      obtain ⟨l, rfl⟩ := Fin.eq_succ_of_ne_zero hi
      rw [Fin.predAbove_succ_of_le _ _ (Fin.zero_le _), Fin.ext_iff]
      split_ifs with h
      · subst h
        rfl
      · have hl : l.val ≠ 0 := fun h' ↦ h (Fin.ext h')
        change min (l.val + 1) 2 = 2
        omega
    exact key (z j) hzj)
  obtain ⟨G, hG⟩ := exists_inner_extension (innerAnodyneExtensions.horn_ι
    (show (0 : Fin (n + 3)) < 1 by simp)
    (show (1 : Fin (n + 3)) < Fin.last (n + 2) by simp [Fin.lt_def])) f
  refine ⟨stdSimplex.δ 1 ≫ G, ?_⟩
  ext ⟨⟨d⟩⟩ z
  let z' := (stdSimplex.δ (1 : Fin (n + 3))).app (op ⦋d⦌) z.1
  have hz' : ∀ j, z' j = Fin.succAbove 1 (z.1 j) := fun j ↦ rfl
  have hback : (stdSimplex.map (SimplexCategory.σ 0)).app _ z' = z.1 :=
    stdSimplex.ext _ _ fun j ↦ by
      change Fin.predAbove 0 (z' j) = z.1 j
      rw [hz']
      cases z.1 j using Fin.cases with
      | zero => simp
      | succ l => simp
  obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range z.1).1 z.2
  have hΛ : z' ∈ (Λ[n + 2, 1] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋d⦌) :=
    (mem_horn_iff_notMem_range _ 1).2 ⟨Fin.succAbove 1 j, Fin.succAbove_ne 1 j, by
      rintro ⟨k, hk⟩
      exact hj ⟨k, Fin.succAbove_right_injective ((hz' k).symm.trans hk)⟩⟩
  change G.app _ z' = σ.app _ z
  refine (congrArg (fun φ : (Λ[n + 2, 1] : SSet.{u}) ⟶ X ↦ φ.app _ ⟨z', hΛ⟩) hG).trans ?_
  by_cases hzL : z.1 ∈ L.obj (op ⦋d⦌)
  · have hzR : z' ∈ R.obj (op ⦋d⦌) := by
      change _ ∈ L.obj (op ⦋d⦌)
      rw [hback]
      exact hzL
    refine (hfR _ z' hΛ hzR).trans (Eq.trans ?_ (hMσ d ⟨z.1, hzL⟩ (b.app _ z') z.2 fun k ↦ ?_))
    · exact congrArg (fun l ↦ M.app _ (l, b.app _ z'))
        (Subtype.ext hback : (⟨_, hzR⟩ : (L : SSet.{u}) _⦋d⦌) = ⟨z.1, hzL⟩)
    · have key : ∀ i : Fin (n + 2), i = 0 ∧
          (⟨min (Fin.succAbove (1 : Fin (n + 3)) i).val 2, by omega⟩ : Fin 3) = 0 ∨
          (⟨min (Fin.succAbove (1 : Fin (n + 3)) i).val 2, by omega⟩ : Fin 3) = 2 := by
        intro i
        cases i using Fin.cases with
        | zero => left; simp
        | succ l =>
          right
          rw [Fin.ext_iff]
          change min ((Fin.succAbove (1 : Fin (n + 3)) l.succ).val) 2 = 2
          rw [Fin.one_succAbove_succ]
          simp only [Fin.val_succ]
          omega
      exact key (z.1 k)
  · have h0 : ∀ k, z.1 k ≠ 0 := fun k hk ↦ hzL ((mem_horn_iff_notMem_range _ 0).2 ⟨j,
      fun h ↦ hj ⟨k, hk.trans h.symm⟩, hj⟩)
    have hzF₁ : z.1 ∈ F₁.obj (op ⦋d⦌) :=
      (stdSimplex.mem_face_iff _ _).2 fun k ↦ by simpa using h0 k
    have hzF : z' ∈ F.obj (op ⦋d⦌) := (stdSimplex.mem_face_iff _ _).2 fun k ↦ by
      obtain ⟨l, hl⟩ := Fin.eq_succ_of_ne_zero (h0 k)
      rw [hz', hl, Fin.one_succAbove_succ]
      simp [Fin.succ_ne_zero]
    refine (hfF _ z' hΛ hzF).trans ((congrArg (τ'.app _) hback).trans ?_)
    refine (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ X ↦ φ.app _ z) hτ').trans ?_
    exact hβF _ _ z.2 ⟨hzF₁, z.2⟩

/-- Two strongly initial vertices are joined by an invertible edge. -/
theorem IsStronglyInitial.exists_invStruct {x y : X _⦋0⦌} (hx : IsStronglyInitial x)
    (hy : IsStronglyInitial y) : ∃ e : Edge x y, Nonempty e.InvStruct := by
  obtain ⟨σ, h₀, h₁⟩ := exists_boundary_one x y
  obtain ⟨e⟩ := (boundary_one_extension_iff σ).1 (hx 0 σ h₀)
  obtain ⟨σ', h₀', h₁'⟩ := exists_boundary_one y x
  obtain ⟨g⟩ := (boundary_one_extension_iff σ').1 (hy 0 σ' h₀')
  rw [h₀, h₁] at e
  rw [h₀', h₁'] at g
  obtain ⟨σ₁, h₁₀, hσ₁⟩ := exists_boundary_two e g (Edge.id x)
  obtain ⟨σ₂, h₂₀, hσ₂⟩ := exists_boundary_two g e (Edge.id y)
  exact ⟨e, ⟨⟨g, (hσ₁.1 (hx 1 σ₁ h₁₀)).some, (hσ₂.1 (hy 1 σ₂ h₂₀)).some⟩⟩⟩

end InfinityCat
