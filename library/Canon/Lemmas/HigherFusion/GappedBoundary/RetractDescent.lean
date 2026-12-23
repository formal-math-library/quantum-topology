/-
Descent of a natural retract along a faithful functor with a retraction.
-/
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Retract

/-!
# Descent of retracts

Let `W : 𝒞 ⥤ 𝒟` be faithful and let `c` be a retract of `G (W c)`. A natural retract `P` of the
identity of `𝒟` has an idempotent at `W c`; if `W G` commutes with `P` there and endomorphisms in
`𝒟` with one-sided inverses are invertible, then this idempotent is the image of one of `c`, so
`P (W c)` is the image of a retract of `c` when idempotents of `𝒞` split.

* `CategoryTheory.exists_retract_map_iso`
-/

namespace CategoryTheory

variable {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]

/-- A retraction onto an isomorphic object is invertible when one-sided inverses of endomorphisms
are two-sided. -/
theorem Retract.r_comp_i_eq_id {x y : 𝒟} (r : Retract x y) (i : x ≅ y)
    (hfin : ∀ u v : y ⟶ y, u ≫ v = 𝟙 y → v ≫ u = 𝟙 y) : r.r ≫ r.i = 𝟙 y := by
  have h := hfin (i.inv ≫ r.i) (r.r ≫ i.hom) (by simp)
  simpa using h

/-- **A natural retract descends along a faithful functor with a retraction.** -/
theorem exists_retract_map_iso [IsIdempotentComplete 𝒞] (W : 𝒞 ⥤ 𝒟) [W.Faithful] (G : 𝒟 ⥤ 𝒞)
    {c : 𝒞} (r : Retract c (G.obj (W.obj c))) {P : 𝒟 ⥤ 𝒟} (R : Retract P (𝟭 𝒟))
    (h₁ : Nonempty (W.obj (G.obj (P.obj (W.obj c))) ≅ P.obj (W.obj (G.obj (W.obj c)))))
    (h₂ : Nonempty (P.obj (W.obj (G.obj (P.obj (W.obj c)))) ≅
      W.obj (G.obj (P.obj (W.obj c)))))
    (hfin : ∀ (d : 𝒟) (u v : d ⟶ d), u ≫ v = 𝟙 d → v ≫ u = 𝟙 d) :
    ∃ (e : 𝒞) (_ : Retract e c), Nonempty (W.obj e ≅ P.obj (W.obj c)) := by
  obtain ⟨j₁⟩ := h₁
  obtain ⟨j₂⟩ := h₂
  let M : 𝟭 𝒟 ⟶ 𝟭 𝒟 := R.r ≫ R.i
  have hM : ∀ d, M.app d ≫ M.app d = M.app d := fun d => by
    simp only [M, NatTrans.comp_app]
    rw [Category.assoc, ← Category.assoc (R.i.app d), ← NatTrans.comp_app, R.retract,
      NatTrans.id_app, Category.id_comp]
  let d := W.obj c
  let S := G ⋙ W
  -- the two idempotents of `S d` agree, as both split at `S (P d)`
  let ρ : Retract (S.obj (P.obj d)) (S.obj d) :=
    (R.map ((evaluation 𝒟 𝒟).obj d)).map S
  let σ : ∀ z, Retract (P.obj z) z := fun z => R.map ((evaluation 𝒟 𝒟).obj z)
  have hσ : (σ (S.obj (P.obj d))).r ≫ (σ (S.obj (P.obj d))).i = 𝟙 _ :=
    (σ (S.obj (P.obj d))).r_comp_i_eq_id j₂ (hfin _)
  have hρ : (ρ.map P).r ≫ (ρ.map P).i = 𝟙 _ :=
    (ρ.map P).r_comp_i_eq_id (j₂ ≪≫ j₁) (hfin _)
  have key : S.map (M.app d) = M.app (S.obj d) := by
    have e₁ : ρ.r ≫ ρ.i = S.map (M.app d) := (S.map_comp _ _).symm
    have e₂ : ρ.r ≫ M.app (S.obj (P.obj d)) = ρ.r := by
      change ρ.r ≫ (σ (S.obj (P.obj d))).r ≫ (σ (S.obj (P.obj d))).i = ρ.r
      rw [hσ, Category.comp_id]
    have e₃ : S.map (M.app d) ≫ M.app (S.obj d) = S.map (M.app d) := by
      rw [← e₁, Category.assoc]
      conv_rhs => rw [← e₂, Category.assoc]
      exact congrArg _ (M.naturality ρ.i)
    have e₄ : S.map (M.app d) ≫ M.app (S.obj d) = M.app (S.obj d) := by
      change S.map (M.app d) ≫ R.r.app (S.obj d) ≫ R.i.app (S.obj d) = _
      have n := R.r.naturality (S.map (M.app d))
      simp only [Functor.id_map] at n
      rw [reassoc_of% n, ← e₁, P.map_comp]
      change R.r.app (S.obj d) ≫ ((ρ.map P).r ≫ (ρ.map P).i) ≫ _ = _
      rw [hρ, Category.id_comp]
      rfl
    exact e₃.symm.trans e₄
  let β : c ⟶ c := r.i ≫ G.map (M.app d) ≫ r.r
  have hβ : W.map β = M.app d := by
    have n := M.naturality (W.map r.r)
    simp only [Functor.id_map, Functor.id_obj] at n
    change W.map (r.i ≫ G.map (M.app d) ≫ r.r) = _
    rw [Functor.map_comp, Functor.map_comp]
    change W.map r.i ≫ S.map (M.app d) ≫ W.map r.r = _
    rw [key]
    erw [← n]
    rw [← Category.assoc, ← Functor.map_comp, r.retract, Functor.map_id, Category.id_comp]
  have hidem : β ≫ β = β := W.map_injective (by rw [Functor.map_comp, hβ]; exact hM d)
  obtain ⟨e, i, q, hiq, hqi⟩ := IsIdempotentComplete.idempotents_split c β hidem
  refine ⟨e, ⟨i, q, hiq⟩, ⟨⟨W.map i ≫ R.r.app d, R.i.app d ≫ W.map q, ?_, ?_⟩⟩⟩
  · have h : W.map i ≫ M.app d ≫ W.map q = 𝟙 _ := by
      rw [← hβ, ← W.map_comp, ← W.map_comp, ← hqi, ← W.map_id]
      simp [hiq]
    simpa [M] using h
  · have h : W.map q ≫ W.map i = M.app d := by rw [← W.map_comp, hqi, hβ]
    rw [Category.assoc, reassoc_of% h]
    simp only [M, NatTrans.comp_app, ← Category.assoc]
    rw [← NatTrans.comp_app, R.retract]
    simp only [NatTrans.id_app, Category.assoc]
    rw [← NatTrans.comp_app, R.retract, NatTrans.id_app]
    exact Category.id_comp _

end CategoryTheory
