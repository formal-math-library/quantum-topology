import Canon.Lemmas.HigherCat.InvertibleArrow
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.Discrete

/-!
# Invertible arrows and path components

Maps of simplicial spaces send invertible arrows to invertible arrows, and identity arrows are
invertible. In a simplicial space `X` whose levels are Kan complexes, invertibility of an arrow
depends only on its path component in the space `X_1` of arrows
(`isInvertible_congr_of_π₀_mk_eq`), so that the space of invertible arrows is a union of path
components of `X_1` and a Kan complex (`kanComplex_invSpace`). A map to `X_1` takes its values in
the space of invertible arrows as soon as its vertices are invertible (`range_le_invSpace`).
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

variable {X X' : SimplicialObject SSet.{u}}

/-- A map of simplicial spaces sends invertible arrows to invertible arrows. -/
theorem IsInvertible.map (φ : X ⟶ X') {e : (X _⦋1⦌) _⦋0⦌} (h : IsInvertible X e) :
    IsInvertible X' ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) e) := by
  rw [← HoArrow.isIso_ofEdge_iff, ← HoArrow.map_ofEdge]
  exact ((HoArrow.isIso_ofEdge_iff e).2 h).map φ

variable (X) in
/-- The identity arrows of a simplicial space, the degenerate points of its level `1`, are
invertible. -/
theorem isInvertible_degenerate (x : (X _⦋0⦌) _⦋0⦌) :
    IsInvertible X ((X.σ 0).app (op ⦋0⦌) x) := by
  rw [← HoArrow.isIso_ofEdge_iff, ← HoArrow.id_eq_ofEdge]
  exact HoArrow.isIso_id x

/-- In a simplicial space whose levels are Kan complexes, two arrows joined by an edge of the
space `X_1` are invertible together. -/
theorem isInvertible_congr_of_edge (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌))
    {a b : (X _⦋1⦌) _⦋0⦌} (ed : SSet.Edge a b) : IsInvertible X a ↔ IsInvertible X b := by
  have := hX 0
  have := hX 1
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌)
  have hσ₀ : intervalVertex 0 ≫ SSet.yonedaEquiv.symm ed.edge = SSet.const a :=
    intervalVertex_zero_comp_edge ed
  have hσ₁ : intervalVertex 1 ≫ SSet.yonedaEquiv.symm ed.edge = SSet.const b :=
    intervalVertex_one_comp_edge ed
  generalize SSet.yonedaEquiv.symm ed.edge = σ at hσ₀ hσ₁
  have hv : ∀ (j : Fin 2) (c : (X _⦋1⦌) _⦋0⦌) (i : Fin 2), intervalVertex i ≫ σ = SSet.const c →
      intervalVertex i ≫ σ ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op =
        SSet.const ((X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) c) := by
    intro j c i h
    rw [reassoc_of% h, SSet.const_comp]
  have key : SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint X a _ _ (hv 0 a 0 hσ₀)
      (hv 0 b 1 hσ₁) (hv 1 a 0 hσ₀) (hv 1 b 1 hσ₁))) = SSet.π₀.mk (mapSpace.ofEdge X b) := by
    rw [← mapSpace.pathEquiv_mk_ofEdge X a _ _ (hv 0 a 0 hσ₀) (hv 0 b 1 hσ₁) (hv 1 a 0 hσ₀)
      (hv 1 b 1 hσ₁)]
    have gen : ∀ (γ : Δ[1] ⟶ X _⦋0⦌ ⊗ X _⦋0⦌)
        (_ : γ = σ ≫ lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
        (h₀ : lift (SSet.const (edgeSource X a)) (SSet.const (edgeTarget X a)) ≫ 𝟙 _ =
          intervalVertex 0 ≫ γ)
        (h₁ : lift (SSet.const (edgeSource X b)) (SSet.const (edgeTarget X b)) ≫ 𝟙 _ =
          intervalVertex 1 ≫ γ),
        hoPullback.pathEquiv _ γ h₀ h₁ (SSet.π₀.mk (mapSpace.ofEdge X a)) =
          SSet.π₀.mk (mapSpace.ofEdge X b) := by
      rintro γ rfl h₀ h₁
      exact hoPullback.pathEquiv_mk_lift _ σ hσ₀ hσ₁ h₀ h₁ (mapSpace.ofEdge_comm X a)
        (mapSpace.ofEdge_comm X b)
    exact gen _ (comp_lift _ _ _).symm _ _
  rw [isInvertible_iff_pathPoint X hX a _ _ (hv 0 a 0 hσ₀) (hv 0 b 1 hσ₁) (hv 1 a 0 hσ₀)
    (hv 1 b 1 hσ₁), key]
  rfl

/-- In a simplicial space whose levels are Kan complexes, invertibility of an arrow depends only
on its path component in the space `X_1`. -/
theorem isInvertible_congr_of_π₀_mk_eq (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌))
    {a b : (X _⦋1⦌) _⦋0⦌} (h : SSet.π₀.mk a = SSet.π₀.mk b) :
    IsInvertible X a ↔ IsInvertible X b := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel a b hab => exact isInvertible_congr_of_edge hX hab.some
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A vertex of the space of invertible arrows is an invertible arrow. -/
theorem isInvertible_of_mem_invSpace {e : (X _⦋1⦌) _⦋0⦌} (h : e ∈ (invSpace X).obj (op ⦋0⦌)) :
    IsInvertible X e := by
  have h₀ := h 0
  have e₀ : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := SimplexCategory.const_eq_id
  simpa [e₀] using h₀

/-- A map to the level `1` of a simplicial space that sends every vertex to an invertible arrow
takes its values in the space of invertible arrows. -/
theorem range_le_invSpace {T : SSet.{u}} (h : T ⟶ X _⦋1⦌)
    (hh : ∀ t : T _⦋0⦌, IsInvertible X (h.app (op ⦋0⦌) t)) :
    SSet.Subcomplex.range h ≤ invSpace X := by
  rintro n _ ⟨t, rfl⟩ i
  have := hh (T.map (SimplexCategory.const ⦋0⦌ n.unop i).op t)
  rwa [NatTrans.naturality_apply] at this

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- In a simplicial space whose levels are Kan complexes, the space of invertible arrows, a
union of path components of the Kan complex of arrows, is a Kan complex. -/
theorem kanComplex_invSpace {V : SimplicialObject SSet.{u}}
    (hV : ∀ m : ℕ, SSet.KanComplex (V _⦋m⦌)) : SSet.KanComplex (invSpace V : SSet.{u}) := by
  have := hV 1
  rw [SSet.KanComplex, isFibrant_iff, fibration_iff]
  intro A B j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  constructor
  intro f g sq
  obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling (f ≫ (invSpace V).ι)
  obtain ⟨j, hj⟩ := exists_ne i
  have hface : (V _⦋1⦌).map (SimplexCategory.δ j).op (SSet.yonedaEquiv σ) =
      (f.app _ (SSet.horn.face i j hj)).1 := by
    have e₁ : Λ[n + 1, i].ι.app _ (SSet.horn.face i j hj) =
        SSet.yonedaEquiv (SSet.stdSimplex.δ j) := by
      rw [SSet.horn.face, ← SSet.yonedaEquiv_comp]
      rfl
    have e₂ : SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ σ) =
        (V _⦋1⦌).map (SimplexCategory.δ j).op (SSet.yonedaEquiv σ) := by
      have h := SSet.stdSimplex.δ_comp_yonedaEquiv_symm (SSet.yonedaEquiv σ) j
      rw [Equiv.symm_apply_apply] at h
      rw [h, Equiv.apply_symm_apply]
      rfl
    have h := congrArg (fun ψ => ψ.app _ (SSet.horn.face i j hj)) hσ
    simp only [NatTrans.comp_app] at h
    rw [← e₂, SSet.yonedaEquiv_comp, ← e₁]
    exact h.symm
  have hs : SSet.yonedaEquiv σ ∈ (invSpace V).obj (op ⦋n + 1⦌) := by
    intro k
    have h0 : IsInvertible V
        (vertex (SSet.yonedaEquiv σ) ((SimplexCategory.δ j).toOrderHom 0)) := by
      rw [← vertex_map, hface]
      exact (f.app _ (SSet.horn.face i j hj)).2 0
    exact (isInvertible_congr_of_π₀_mk_eq hV (π₀_mk_vertex_eq _ _ _)).1 h0
  have hr : SSet.Subcomplex.range σ ≤ invSpace V := by
    rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.Subcomplex.ofSimplex_le_iff]
    exact hs
  exact ⟨⟨{ l := SSet.Subcomplex.lift σ hr
            fac_left := by
              rw [← cancel_mono (invSpace V).ι, Category.assoc, SSet.Subcomplex.lift_ι, hσ]
            fac_right := by apply IsTerminal.hom_ext terminalIsTerminal }⟩⟩

end HigherCat
