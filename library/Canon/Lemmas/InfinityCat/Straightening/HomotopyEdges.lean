import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.LeftStraighten.BoundaryMaps
import Canon.Lemmas.InfinityCat.Straightening.Homotopy

/-!
# Edges of vertical homotopies

A vertical homotopy that starts with a coCartesian edge has all the edges over that edge
coCartesian.  A homotopy is vertical when it lies over a constant one and the edges over the
degenerate edges in the interval are coCartesian, and two vertical homotopies with the same end
and the same restriction to a simplicial subset span a square that is constant on it.

## Main results

* `InfinityCat.Straightening.IsVerticalHomotopy.isCoCartesianEdge_app`
* `InfinityCat.Straightening.exists_square_of_eqOn`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.Straightening

variable {Z Y T : SSet.{u}} {q : Y ⟶ T} {b : Z ⟶ T} {H : Z ⊗ Δ[1] ⟶ Y}

/-- A simplex of the interval with last vertex `0` is constant. -/
theorem eq_const_zero {d : SimplexCategoryᵒᵖ} {t : (Δ[1] : SSet.{u}).obj d}
    (h : (stdSimplex.objEquiv t).toOrderHom (Fin.last _) = 0) : t = stdSimplex.const 1 0 d :=
  eq_ι₀_snd (Z := (Δ[1] : SSet.{u})) t h

/-- A simplex of the interval with first vertex `1` is constant. -/
theorem eq_const_one {d : SimplexCategoryᵒᵖ} {t : (Δ[1] : SSet.{u}).obj d}
    (h : (stdSimplex.objEquiv t).toOrderHom 0 = 1) : t = stdSimplex.const 1 1 d :=
  eq_ι₁_snd (Z := (Δ[1] : SSet.{u})) t h

/-- The constant simplices at `0` lie over the end `0`. -/
theorem const_zero_last (d : SimplexCategoryᵒᵖ) :
    (stdSimplex.objEquiv (stdSimplex.const.{u} 1 0 d)).toOrderHom (Fin.last _) = 0 :=
  rfl

/-- The constant simplices at `1` lie over the end `1`. -/
theorem const_one_zero (d : SimplexCategoryᵒᵖ) :
    (stdSimplex.objEquiv (stdSimplex.const.{u} 1 1 d)).toOrderHom 0 = 1 :=
  rfl

/-- An edge of the interval is constant at an end or the edge itself. -/
theorem edge_interval_cases (j : (Δ[1] : SSet.{u}) _⦋1⦌) :
    j = stdSimplex.const 1 0 _ ∨ j = stdSimplex.const 1 1 _ ∨
      j = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := by
  by_cases h₁ : (stdSimplex.objEquiv j).toOrderHom (Fin.last _) = 0
  · exact Or.inl (eq_const_zero h₁)
  by_cases h₀ : (stdSimplex.objEquiv j).toOrderHom 0 = 1
  · exact Or.inr (Or.inl (eq_const_one h₀))
  refine Or.inr (Or.inr (stdSimplex.ext _ _ fun i ↦ ?_))
  have a₁ : stdSimplex.asOrderHom j 1 = 1 := by
    have h := (stdSimplex.asOrderHom j 1).isLt
    refine Fin.ext ?_
    have : (stdSimplex.asOrderHom j 1).val ≠ 0 := fun h' ↦ h₁ (Fin.ext h')
    change (stdSimplex.asOrderHom j 1).val = 1
    simp only [SimplexCategory.len_mk] at h this ⊢
    omega
  have a₀ : stdSimplex.asOrderHom j 0 = 0 := by
    have h := (stdSimplex.asOrderHom j 0).isLt
    refine Fin.ext ?_
    have : (stdSimplex.asOrderHom j 0).val ≠ 1 := fun h' ↦ h₀ (Fin.ext h')
    change (stdSimplex.asOrderHom j 0).val = 0
    simp only [SimplexCategory.len_mk] at h this ⊢
    omega
  fin_cases i
  · exact a₀
  · exact a₁

/-- A homotopy over a constant one is vertical when its edges over the degenerate edges are
coCartesian. -/
theorem isVerticalHomotopy_mk' (hH : H ≫ q = fst _ _ ≫ b)
    (h : ∀ z : Z _⦋0⦌, IsCoCartesianEdge q
      (H.app _ ((Z.σ 0 z, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : (Z ⊗ Δ[1]) _⦋1⦌))) :
    IsVerticalHomotopy q b H :=
  ⟨hH, fun z ↦ by rw [component_eq_app_σ]; exact h z⟩

/-- The components of a vertical homotopy are its edges over degenerate edges. -/
theorem IsVerticalHomotopy.isCoCartesianEdge_σ (h : IsVerticalHomotopy q b H) (z : Z _⦋0⦌) :
    IsCoCartesianEdge q
      (H.app _ ((Z.σ 0 z, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : (Z ⊗ Δ[1]) _⦋1⦌)) := by
  rw [← component_eq_app_σ]
  exact h.component z

/-- A constant homotopy is vertical. -/
theorem isVerticalHomotopy_fst (hq : IsCoCartesianFibration q) (a : Z ⟶ Y) :
    IsVerticalHomotopy q (a ≫ q) (fst Z Δ[1] ≫ a) :=
  isVerticalHomotopy_mk' (Category.assoc _ _ _) fun z ↦
    (σ_naturality_apply a (0 : Fin 1) z).symm ▸ isCoCartesianEdge_degenerateEdge hq _

/-- The edges of a vertical homotopy over an edge that it starts with as a coCartesian edge are
coCartesian. -/
theorem IsVerticalHomotopy.isCoCartesianEdge_app (hq : IsCoCartesianFibration q)
    (h : IsVerticalHomotopy q b H) (e : Z _⦋1⦌) (he : IsCoCartesianEdge q ((ι₀ ≫ H).app _ e))
    (j : (Δ[1] : SSet.{u}) _⦋1⦌) :
    IsCoCartesianEdge q (H.app _ ((e, j) : (Z ⊗ Δ[1]) _⦋1⦌)) := by
  rcases edge_interval_cases j with rfl | rfl | rfl
  · exact he
  · exact (isCoCartesianEdge_iff_of_verticalHomotopy hq H b h.comp_eq h.component e).1 he
  · let i₁ : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
    let t : Y _⦋2⦌ := H.app _ ((Z.σ 1 e, (Δ[1] : SSet.{u}).σ 0 i₁) : (Z ⊗ Δ[1]) _⦋2⦌)
    have hδ : ∀ (i : Fin 3) (e' : Z _⦋1⦌) (j' : (Δ[1] : SSet.{u}) _⦋1⦌), Z.δ i (Z.σ 1 e) = e' →
        (Δ[1] : SSet.{u}).δ i ((Δ[1] : SSet.{u}).σ 0 i₁) = j' →
        Y.δ i t = H.app _ ((e', j') : (Z ⊗ Δ[1]) _⦋1⦌) := by
      rintro i _ _ rfl rfl
      exact (δ_naturality_apply H i _).symm
    have e₁ : Y.δ 1 t = H.app _ ((e, i₁) : (Z ⊗ Δ[1]) _⦋1⦌) :=
      hδ 1 _ _ (δ_comp_σ_self_apply (n := 1) (1 : Fin 2) e) (δ_comp_σ_succ_apply (n := 1) 0 i₁)
    rw [show SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) = i₁ from rfl, ← e₁]
    refine isCoCartesianEdge_long hq t ?_ ?_
    · rw [hδ 2 e (stdSimplex.const 1 0 _) (δ_comp_σ_succ_apply (n := 1) (1 : Fin 2) e)
        ((δ_comp_σ_of_gt_apply (n := 0) (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) i₁).trans
          (eq_const_zero rfl))]
      exact he
    · rw [hδ 0 (Z.σ 0 (Z.δ 0 e)) i₁
        (δ_comp_σ_of_le_apply (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl e)
        (δ_comp_σ_self_apply (n := 1) 0 i₁)]
      exact h.isCoCartesianEdge_σ _

/-- **Squares between homotopies that agree on a simplicial subset.** Two vertical homotopies
with the same end and the same restriction to `A` extend to a square that is constant on `A` and
at that end; its other side is vertical. -/
theorem exists_square_of_eqOn (hq : IsCoCartesianFibration q) (A : Z.Subcomplex)
    {H₀ H₁ : Z ⊗ Δ[1] ⟶ Y} (h₀ : IsVerticalHomotopy q b H₀) (h₁ : IsVerticalHomotopy q b H₁)
    (he : ι₁ ≫ H₀ = ι₁ ≫ H₁) (hA : A.ι ▷ Δ[1] ≫ H₀ = A.ι ▷ Δ[1] ≫ H₁) :
    ∃ G : (Z ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y, IsVerticalHomotopy q (fst _ _ ≫ b) G ∧
      IsVerticalHomotopy q b (ι₀ ≫ G) ∧
      ∀ d (z : Z.obj d) (σ τ : (Δ[1] : SSet.{u}).obj d),
        ((stdSimplex.objEquiv σ).toOrderHom (Fin.last _) = 0 →
          G.app d ((z, σ), τ) = H₀.app d (z, τ)) ∧
        ((stdSimplex.objEquiv σ).toOrderHom 0 = 1 → G.app d ((z, σ), τ) = H₁.app d (z, τ)) ∧
        (z ∈ A.obj d → G.app d ((z, σ), τ) = H₀.app d (z, τ)) ∧
        ((stdSimplex.objEquiv τ).toOrderHom 0 = 1 →
          G.app d ((z, σ), τ) = H₀.app d (z, τ)) := by
  obtain ⟨G, hG, hGA, hG₀, hG₁, hGe, hG'⟩ := exists_square hq A h₀ h₁ he
    ((fst _ _) ▷ Δ[1] ≫ A.ι ▷ Δ[1] ≫ H₀)
    (by
      have h := (h₀.whiskerRight (fst (A : SSet.{u}) Δ[1] ≫ A.ι))
      rwa [comp_whiskerRight_assoc, Category.assoc] at h)
    (by rw [← comp_whiskerRight_assoc, ι₀_fst, id_whiskerRight, Category.id_comp])
    (by rw [← comp_whiskerRight_assoc, ι₁_fst, id_whiskerRight, Category.id_comp, hA])
    (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨a, σ⟩ ↦ rfl)
  refine ⟨G, hG, hG', fun d z σ τ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · obtain rfl := eq_const_zero h
    exact congrArg (fun φ : Z ⊗ Δ[1] ⟶ Y ↦ φ.app d (z, τ)) hG₀
  · obtain rfl := eq_const_one h
    exact congrArg (fun φ : Z ⊗ Δ[1] ⟶ Y ↦ φ.app d (z, τ)) hG₁
  · exact congrArg (fun φ : ((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y ↦ φ.app d ((⟨z, h⟩, σ), τ)) hGA
  · obtain rfl := eq_const_one h
    exact congrArg (fun φ : Z ⊗ Δ[1] ⟶ Y ↦ φ.app d (z, σ)) hGe

end InfinityCat.Straightening
