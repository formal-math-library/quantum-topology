/-
Edges that are coCartesian for a composite.
-/
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase

/-!
# CoCartesian edges of a composite

Let `p : X ⟶ Y` be an inner fibration over a quasicategory and `q : Y ⟶ S` a map.  An edge of
`X` that is coCartesian for `p ≫ q` and has a `q`-coCartesian image is coCartesian for `p`.

A filler for `p ≫ q` and the wanted simplex of `Y` are joined by a simplex one dimension higher,
by the universal property of the image edge; this simplex lifts by a horn at a degenerate first
edge followed by an inner horn.

See more: Lurie, *Higher topos theory*, Proposition 2.4.1.3 (3).

## Main results

* `InfinityCat.IsCoCartesianEdge.of_comp`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {X Y S : SSet.{u}} {m : ℕ}

/-- The edge on the first two vertices of a simplex of positive dimension. -/
def firstEdge (x : X _⦋m + 1⦌) : X _⦋1⦌ :=
  X.map (SimplexCategory.mkOfSucc (0 : Fin (m + 1))).op x

/-- The first edge of a face opposite to a vertex from `2` on. -/
theorem firstEdge_δ (x : X _⦋m + 2⦌) (j : Fin (m + 3)) (hj : 2 ≤ j.val) :
    firstEdge (X.δ j x) = firstEdge x := by
  change X.map _ (X.map _ x) = X.map _ x
  rw [← Functor.map_comp_apply]
  refine congrArg (fun φ => X.map φ x) (Quiver.Hom.unop_inj ?_)
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
  fin_cases a
  · exact Fin.succAbove_of_castSucc_lt j 0 (show 0 < j.val by omega)
  · exact Fin.succAbove_of_castSucc_lt j 1 (show 1 % (m + 2) < j.val by
      rw [Nat.mod_eq_of_lt (by omega)]; omega)

/-- A map commutes with first edges. -/
theorem app_firstEdge (p : X ⟶ Y) (x : X _⦋m + 1⦌) :
    p.app _ (firstEdge x) = firstEdge (p.app _ x) :=
  NatTrans.naturality_apply p _ x

/-- The first edge of a simplex that repeats the first vertex is degenerate. -/
theorem firstEdge_σ_zero (x : X _⦋m + 1⦌) :
    firstEdge (X.σ 0 x) = X.σ 0 (X.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op x) := by
  change X.map _ (X.map _ x) = X.map _ (X.map _ x)
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
  refine congrArg (fun φ => X.map φ x) (Quiver.Hom.unop_inj ?_)
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
  fin_cases a <;> rfl

/-- Repeating the second vertex does not change the first edge. -/
theorem firstEdge_σ_one (x : X _⦋m + 1⦌) : firstEdge (X.σ 1 x) = firstEdge x := by
  change X.map _ (X.map _ x) = X.map _ x
  rw [← Functor.map_comp_apply]
  refine congrArg (fun φ => X.map φ x) (Quiver.Hom.unop_inj ?_)
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
  fin_cases a <;> rfl

/-- A compatible family of faces off `i` is a map on the horn at `i`. -/
theorem exists_hornMap (i : Fin (m + 3)) (g : Fin (m + 3) → X _⦋m + 1⦌)
    (hg : ∀ (a b : Fin (m + 2)), a ≤ b → a.castSucc ≠ i → b.succ ≠ i →
      X.δ a (g b.succ) = X.δ b (g a.castSucc)) :
    ∃ σ₀ : (Λ[m + 2, i] : SSet.{u}) ⟶ X,
      ∀ (j : Fin (m + 3)) (hj : j ≠ i), horn.ι i j hj ≫ σ₀ = SSet.yonedaEquiv.symm (g j) := by
  have hf : horn.IsCompatible (i := i) fun j (_ : j ≠ i) => SSet.yonedaEquiv.symm (g j) := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    obtain ⟨a, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
    obtain ⟨b, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hjk)
    simp only [Fin.pred_succ, Fin.castPred_castSucc]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg SSet.yonedaEquiv.symm (hg a b (Fin.castSucc_lt_succ_iff.1 hjk) hj hk).symm
  exact ⟨hf.desc, fun j hj => horn.IsCompatible.ι_desc hf j hj⟩

/-- The faces and the image of a lift of a horn given by its faces. -/
theorem exists_simplex_of_lift (p : X ⟶ Y) (i : Fin (m + 3)) (g : Fin (m + 3) → X _⦋m + 1⦌)
    (hg : ∀ (a b : Fin (m + 2)), a ≤ b → a.castSucc ≠ i → b.succ ≠ i →
      X.δ a (g b.succ) = X.δ b (g a.castSucc))
    (τ : Y _⦋m + 2⦌) (hτ : ∀ j, j ≠ i → Y.δ j τ = p.app _ (g j))
    (hlift : ∀ σ₀ : (Λ[m + 2, i] : SSet.{u}) ⟶ X,
      (∀ (j : Fin (m + 3)) (hj : j ≠ i), horn.ι i j hj ≫ σ₀ = SSet.yonedaEquiv.symm (g j)) →
      σ₀ ≫ p = Λ[m + 2, i].ι ≫ SSet.yonedaEquiv.symm τ →
      ∃ σ, Λ[m + 2, i].ι ≫ σ = σ₀ ∧ σ ≫ p = SSet.yonedaEquiv.symm τ) :
    ∃ x : X _⦋m + 2⦌, (∀ j, j ≠ i → X.δ j x = g j) ∧ p.app _ x = τ := by
  obtain ⟨σ₀, h₀⟩ := exists_hornMap i g hg
  obtain ⟨σ, hσ, hσp⟩ := hlift σ₀ h₀ (by
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, h₀, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hτ j hj]
    exact yonedaEquiv_symm_comp _ _)
  refine ⟨SSet.yonedaEquiv σ, fun j hj => ?_, ?_⟩
  · apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← horn.ι_ι_assoc i j hj,
      hσ, h₀]
  · rw [← SSet.yonedaEquiv_comp, hσp, Equiv.apply_symm_apply]

/-- The first edge of a horn at `0` given by its faces. -/
theorem app_hornInitialEdge {n : ℕ} (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X) (y : X _⦋n + 1⦌)
    (h : horn.ι (0 : Fin (n + 3)) (Fin.last (n + 2)) (by simp [Fin.ext_iff]) ≫ σ₀ =
      SSet.yonedaEquiv.symm y) :
    σ₀.app _ (hornInitialEdge n) = firstEdge y := by
  have h0 : hornInitialEdge.{u} n = (Λ[n + 2, 0] : SSet.{u}).map
      (SimplexCategory.mkOfSucc (0 : Fin (n + 1))).op
      (horn.face (0 : Fin (n + 3)) (Fin.last (n + 2)) (by simp [Fin.ext_iff])) := by
    apply Subtype.ext
    apply stdSimplex.objEquiv.injective
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    fin_cases a
    · exact (Fin.succAbove_of_castSucc_lt (Fin.last (n + 2)) 0 (by simp [Fin.lt_def])).symm
    · exact (Fin.succAbove_of_castSucc_lt (Fin.last (n + 2)) 1 (by simp [Fin.lt_def])).symm
  rw [h0, NatTrans.naturality_apply, ← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, h,
    Equiv.apply_symm_apply]
  rfl

/-- A coCartesian edge extends a family of faces whose first edge it is. -/
theorem IsCoCartesianEdge.exists_simplex {p : X ⟶ Y} {e : X _⦋1⦌} (he : IsCoCartesianEdge p e)
    (g : Fin (m + 3) → X _⦋m + 1⦌)
    (hg : ∀ (a b : Fin (m + 2)), a ≤ b → a.castSucc ≠ 0 → b.succ ≠ 0 →
      X.δ a (g b.succ) = X.δ b (g a.castSucc))
    (τ : Y _⦋m + 2⦌) (hτ : ∀ j, j ≠ 0 → Y.δ j τ = p.app _ (g j))
    (hge : firstEdge (g (Fin.last _)) = e) :
    ∃ x : X _⦋m + 2⦌, (∀ j, j ≠ 0 → X.δ j x = g j) ∧ p.app _ x = τ :=
  exists_simplex_of_lift p 0 g hg τ hτ fun σ₀ h₀ w =>
    he m σ₀ _ w ((app_hornInitialEdge σ₀ _ (h₀ _ _)).trans hge)

/-- An inner fibration extends a family of faces off an inner vertex. -/
theorem exists_simplex_of_innerFibration (p : X ⟶ Y) [InnerFibration p] (i : Fin (m + 3))
    (hi₀ : 0 < i) (hi : i < Fin.last (m + 2)) (g : Fin (m + 3) → X _⦋m + 1⦌)
    (hg : ∀ (a b : Fin (m + 2)), a ≤ b → a.castSucc ≠ i → b.succ ≠ i →
      X.δ a (g b.succ) = X.δ b (g a.castSucc))
    (τ : Y _⦋m + 2⦌) (hτ : ∀ j, j ≠ i → Y.δ j τ = p.app _ (g j)) :
    ∃ x : X _⦋m + 2⦌, (∀ j, j ≠ i → X.δ j x = g j) ∧ p.app _ x = τ :=
  exists_simplex_of_lift p i g hg τ hτ fun σ₀ _ w => by
    have : HasLiftingProperty Λ[m + 2, i].ι p :=
      mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions hi₀ hi)
    exact ⟨(CommSq.mk w).lift, (CommSq.mk w).fac_left, (CommSq.mk w).fac_right⟩

/-- An edge that is coCartesian for a composite `p ≫ q` and has a `q`-coCartesian image is
coCartesian for the inner fibration `p`. -/
theorem IsCoCartesianEdge.of_comp [Quasicategory Y] {p : X ⟶ Y} {q : Y ⟶ S}
    (hp : InnerFibration p) {e : X _⦋1⦌} (he : IsCoCartesianEdge (p ≫ q) e)
    (hpe : IsCoCartesianEdge q (p.app _ e)) : IsCoCartesianEdge p e := by
  intro n σ₀ τ w hd
  have := hp
  let t : Y _⦋n + 2⦌ := SSet.yonedaEquiv τ
  obtain ⟨σ', hσ', hσ'q⟩ := he n σ₀ (τ ≫ q) (by rw [← Category.assoc, w, Category.assoc]) hd
  let x : X _⦋n + 2⦌ := SSet.yonedaEquiv σ'
  have hs : ∀ (j : Fin (n + 3)) (hj : j ≠ 0),
      X.δ j x = SSet.yonedaEquiv (horn.ι 0 j hj ≫ σ₀) := fun j hj => by
    rw [← hσ', horn.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp]
  have ht : ∀ (j : Fin (n + 3)), j ≠ 0 → Y.δ j t = p.app _ (X.δ j x) := fun j hj => by
    rw [hs j hj, ← SSet.yonedaEquiv_comp, Category.assoc, w, horn.ι_ι_assoc,
      stdSimplex.yonedaEquiv_δ_comp]
  have hxe : firstEdge (X.δ (Fin.last (n + 2)) x) = e := by
    rw [← hd, hs _ (by simp [Fin.ext_iff])]
    exact (app_hornInitialEdge σ₀ _ (Equiv.symm_apply_apply _ _).symm).symm
  -- in `Y`: the two simplices over `q τ` are joined by a simplex
  let y₀ : Y _⦋n + 3⦌ := Y.σ 1 t
  let x₀ : X _⦋n + 3⦌ := X.σ 1 x
  have hdeg : ∀ j : Fin (n + 4), 3 ≤ j.val → Y.δ j y₀ = p.app _ (X.δ j x₀) := fun j hj => by
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (fun h : j = 0 => by simp [h] at hj)
    have hk : (1 : Fin (n + 2)).castSucc < k := by
      simp only [Fin.val_succ] at hj
      rw [Fin.lt_def]
      change (1 % (n + 2)) < k.val
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    change Y.δ k.succ (Y.σ (1 : Fin (n + 2)).castSucc t) =
      p.app _ (X.δ k.succ (X.σ (1 : Fin (n + 2)).castSucc x))
    rw [δ_comp_σ_of_gt_apply hk, δ_comp_σ_of_gt_apply hk, σ_naturality_apply,
      ht k (Fin.ne_zero_of_lt hk)]
  have hx₂ : X.δ (2 : Fin (n + 4)) x₀ = x := δ_comp_σ_succ_apply (i := (1 : Fin (n + 3))) x
  have hy₂ : Y.δ (2 : Fin (n + 4)) y₀ = t := δ_comp_σ_succ_apply (i := (1 : Fin (n + 3))) t
  have hy₁ : Y.δ (1 : Fin (n + 4)) y₀ = t := δ_comp_σ_self_apply (i := (1 : Fin (n + 3))) t
  have h2v : ((2 : Fin (n + 4)) : ℕ) = 2 := Nat.mod_eq_of_lt (show 2 < n + 4 by omega)
  have h1v : ((1 : Fin (n + 4)) : ℕ) = 1 := Nat.mod_eq_of_lt (show 1 < n + 4 by omega)
  let gY : Fin (n + 4) → Y _⦋n + 2⦌ := Function.update (fun j => Y.δ j y₀) 2 (p.app _ x)
  obtain ⟨T, hT, hTq⟩ := hpe.exists_simplex gY
    (fun a b hab ha hb => by
      rcases eq_or_ne a.castSucc 2 with h2 | h2
      · have hb2 : b.succ ≠ 2 := fun h => absurd (congrArg Fin.val h) (by
          have e := congrArg Fin.val h2
          rw [h2v] at e ⊢
          simp only [Fin.val_succ, Fin.val_castSucc] at e ⊢
          omega)
        simp only [gY, h2, Function.update_self, Function.update_of_ne hb2]
        rw [δ_comp_δ_apply hab, h2, hy₂, ← δ_naturality_apply,
          ht b (fun h => by
            subst h
            have e := congrArg Fin.val h2
            rw [h2v, Fin.val_castSucc] at e
            have := Fin.le_def.1 hab
            simp only [Fin.val_zero] at this
            omega)]
      · rcases eq_or_ne b.succ 2 with h3 | h3
        · simp only [gY, h3, Function.update_self, Function.update_of_ne h2]
          rw [← δ_naturality_apply, ← ht a (by rintro rfl; exact ha (by simp)),
            ← δ_comp_δ_apply hab, h3, hy₂]
        · simp only [gY, Function.update_of_ne h2, Function.update_of_ne h3]
          exact δ_comp_δ_apply hab y₀)
    (q.app _ y₀) (fun j _ => by
      rcases eq_or_ne j 2 with rfl | h
      · simp only [gY, Function.update_self]
        rw [← δ_naturality_apply, hy₂]
        exact (congrArg SSet.yonedaEquiv hσ'q).symm
      · simp only [gY, Function.update_of_ne h]
        exact (δ_naturality_apply q j y₀).symm)
    (by
      have hl : (Fin.last (n + 3)) ≠ 2 := fun h =>
        absurd (congrArg Fin.val h) (by rw [h2v, Fin.val_last]; omega)
      simp only [gY, Function.update_of_ne hl]
      rw [firstEdge_δ _ _ (by simp), firstEdge_σ_one,
        ← firstEdge_δ t (Fin.last _) (by simp), ht _ (by simp [Fin.ext_iff]), ← app_firstEdge, hxe])
  have hT₂ : ∀ j : Fin (n + 4), 2 ≤ j.val → Y.δ j T = p.app _ (X.δ j x₀) := fun j hj => by
    rw [hT j (by rintro rfl; simp at hj)]
    rcases eq_or_ne j 2 with rfl | h
    · simp only [gY, Function.update_self, hx₂]
    · simp only [gY, Function.update_of_ne h]
      refine hdeg j (lt_of_le_of_ne hj fun h' => h (Fin.ext ?_))
      rw [← h']
      rfl
  -- in `X`: the face opposite to `0`, then an inner horn
  have he₀ : IsCoCartesianEdge p (firstEdge (X.δ 0 x₀)) := by
    rw [show X.δ (0 : Fin (n + 4)) x₀ = X.σ 0 (X.δ 0 x) from
      δ_comp_σ_of_le_apply (i := (0 : Fin (n + 3))) (j := (0 : Fin (n + 2))) le_rfl x,
      firstEdge_σ_zero]
    exact isCoCartesianEdge_σ hp _
  obtain ⟨v, hv, hvp⟩ := he₀.exists_simplex (fun j => X.δ j (X.δ 0 x₀))
    (fun a b hab _ _ => δ_comp_δ_apply hab _) (Y.δ 0 T)
    (fun j hj => by
      have h₁ := δ_comp_δ_apply (S := Y) (Fin.zero_le j) T
      have h₂ := δ_comp_δ_apply (S := X) (Fin.zero_le j) x₀
      rw [Fin.castSucc_zero] at h₁ h₂
      rw [← h₁, ← h₂, hT₂ j.succ (by
        have := Fin.val_ne_of_ne hj
        simp only [Fin.val_zero, Fin.val_succ] at this ⊢
        omega)]
      exact (δ_naturality_apply p _ _).symm)
    (firstEdge_δ _ _ (by simp))
  let gX : Fin (n + 4) → X _⦋n + 2⦌ := Function.update (fun j => X.δ j x₀) 0 v
  obtain ⟨Z, hZ, hZT⟩ := exists_simplex_of_innerFibration p (1 : Fin (n + 4))
    (by rw [Fin.lt_def, h1v]; simp) (by rw [Fin.lt_def, h1v, Fin.val_last]; omega) gX
    (fun a b hab ha hb => by
      rcases eq_or_ne a.castSucc 0 with h₀ | h₀
      · have hb₀ : b ≠ 0 := fun h => hb (by rw [h]; rfl)
        simp only [gX, h₀, Function.update_self, Function.update_of_ne (Fin.succ_ne_zero b)]
        rw [hv b hb₀, δ_comp_δ_apply hab, h₀]
      · simp only [gX, Function.update_of_ne h₀, Function.update_of_ne (Fin.succ_ne_zero b)]
        exact δ_comp_δ_apply hab x₀)
    T (fun j hj => by
      rcases eq_or_ne j 0 with rfl | h
      · simp only [gX, Function.update_self, hvp]
      · simp only [gX, Function.update_of_ne h]
        refine hT₂ j ?_
        by_contra h'
        exact hj (Fin.ext (by
          have := Fin.val_ne_of_ne h
          simp only [Fin.val_zero] at this
          rw [h1v]
          omega)))
  let z : X _⦋n + 2⦌ := X.δ 1 Z
  have hz : ∀ b : Fin (n + 3), b ≠ 0 → X.δ b z = X.δ b x := fun b hb => by
    have h₁ : (1 : Fin (n + 3)) ≤ b := Fin.one_le_of_ne_zero hb
    have hb₁ : b.succ ≠ 1 := fun h => hb (Fin.succ_injective _ (h.trans rfl))
    have e₁ := δ_comp_δ_apply (S := X) h₁ Z
    have e₂ := δ_comp_δ_apply (S := X) h₁ x₀
    rw [hZ b.succ hb₁] at e₁
    simp only [gX, Function.update_of_ne (Fin.succ_ne_zero b)] at e₁
    rw [e₂] at e₁
    exact (e₁.symm.trans (congrArg (X.δ b) (δ_comp_σ_self_apply (i := (1 : Fin (n + 3))) x)) :)
  refine ⟨SSet.yonedaEquiv.symm z, ?_, ?_⟩
  · apply horn.hom_ext'
    intro j hj
    rw [horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hz j hj, hs j hj,
      Equiv.symm_apply_apply]
  · refine (yonedaEquiv_symm_comp _ _).trans ?_
    rw [show p.app _ z = Y.δ 1 (p.app _ Z) from δ_naturality_apply p 1 Z, hZT, hT 1 (by simp)]
    have h12 : (1 : Fin (n + 4)) ≠ 2 := fun h => absurd (congrArg Fin.val h) (by omega)
    simp only [gY, Function.update_of_ne h12, hy₁]
    exact Equiv.symm_apply_apply _ _

end InfinityCat
