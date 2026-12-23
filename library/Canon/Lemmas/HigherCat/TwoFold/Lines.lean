import Canon.Lemmas.HigherCat.InvertibleTriangle
import Canon.Lemmas.HigherCat.TwoFold.Values

/-!
# The lines of a complete 2-fold Segal space and triangles in a Segal space

Along each horizontal line a complete 2-fold Segal space is a Segal space, along each vertical
line and along the horizontal line at `0` it is a complete one.  In a Segal space a triangle with a
side that is an identity up to paths has its two other sides in one path component.

## Main results

* `HigherCat.TwoFold.isSegalSpace_horLine`, `HigherCat.TwoFold.isCompleteSegalSpace_vertLine`,
  `HigherCat.TwoFold.isCompleteSegalSpace_horLine_zero`: the lines.
* `HigherCat.π₀_mk_δ_one_eq_δ_two`: triangles with a side that is an identity up to paths.
* `HigherCat.exists_π₀_mk_σ_eq`: in a complete Segal space an invertible arrow is an identity up
  to paths.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

universe u

namespace HigherCat

variable {Y : SimplicialObject SSet.{u}}

/-- In a complete Segal space an invertible arrow lies in the path component of an identity. -/
theorem exists_π₀_mk_σ_eq (h : IsCompleteSegalSpace Y) {e : (Y _⦋1⦌) _⦋0⦌}
    (he : IsInvertible Y e) :
    ∃ x : (Y _⦋0⦌) _⦋0⦌, SSet.π₀.mk ((Y.σ 0).app (op ⦋0⦌) x) = SSet.π₀.mk e := by
  have hmem : e ∈ (invSpace Y).obj (op ⦋0⦌) := fun i => by
    have : SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 _ := Subsingleton.elim _ _
    simpa [this] using he
  obtain ⟨z, hz⟩ := h.2.bijective_mapπ₀.2 (SSet.π₀.mk ⟨e, hmem⟩)
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
  exact ⟨z, congrArg (SSet.mapπ₀ (invSpace Y).ι) hz⟩

/-- Moving a class of arrows along paths of its ends keeps the path component of the arrow. -/
theorem mapSpace.mapπ₀_fst_pathEquiv (p q : Δ[1] ⟶ Y _⦋0⦌) {x y x' y' : (Y _⦋0⦌) _⦋0⦌}
    (hp₀ : intervalVertex 0 ≫ p = SSet.const x) (hp₁ : intervalVertex 1 ≫ p = SSet.const x')
    (hq₀ : intervalVertex 0 ≫ q = SSet.const y) (hq₁ : intervalVertex 1 ≫ q = SSet.const y')
    [SSet.KanComplex (Y _⦋0⦌ ⊗ Y _⦋0⦌)] [SSet.KanComplex (Y _⦋1⦌)]
    (u : SSet.π₀ (mapSpace Y x y)) :
    SSet.mapπ₀ (hoPullback.fst _ _) (mapSpace.pathEquiv Y p q hp₀ hp₁ hq₀ hq₁ u) =
      SSet.mapπ₀ (hoPullback.fst _ _) u := by
  have key : ∀ {K M : SSet.{u}} [SSet.KanComplex K] [SSet.KanComplex M] (f : K ⟶ M)
      (γ : Δ[1] ⟶ M) {g₀ g₁ : Δ[0] ⟶ M} (h₀ : g₀ ≫ 𝟙 M = intervalVertex 0 ≫ γ)
      (h₁ : g₁ ≫ 𝟙 M = intervalVertex 1 ≫ γ) (v : SSet.π₀ (hoPullback f g₀)),
      SSet.mapπ₀ (hoPullback.fst f g₁) (hoPullback.pathEquiv f γ h₀ h₁ v) =
        SSet.mapπ₀ (hoPullback.fst f g₀) v := by
    intro K M _ _ f γ g₀ g₁ h₀ h₁ v
    obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective v
    have hv := (Equiv.ofBijective _
      (isWeakEquivalence_hoPullback_map_const f γ 1 h₁).bijective_mapπ₀).apply_symm_apply
        (SSet.mapπ₀ (hoPullback.map (f := f) (g := g₀) (f' := f) (g' := γ) (𝟙 K)
          (intervalVertex 0) (𝟙 M) (by simp) h₀) (SSet.π₀.mk v))
    obtain ⟨w, hw⟩ := SSet.π₀.mk_surjective (hoPullback.pathEquiv f γ h₀ h₁ (SSet.π₀.mk v))
    rw [← hw]
    have hw' : SSet.mapπ₀ (hoPullback.map (f := f) (g := g₁) (f' := f) (g' := γ) (𝟙 K)
          (intervalVertex 1) (𝟙 M) (by simp) h₁) (SSet.π₀.mk w) =
        SSet.mapπ₀ (hoPullback.map (f := f) (g := g₀) (f' := f) (g' := γ) (𝟙 K)
          (intervalVertex 0) (𝟙 M) (by simp) h₀) (SSet.π₀.mk v) := by
      rw [hw]
      exact hv
    have h' := congrArg (SSet.mapπ₀ (hoPullback.fst f γ)) hw'
    simp only [SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, hoPullback.map_fst,
      Category.comp_id] at h'
    simpa only [SSet.mapπ₀_mk] using h'
  exact key _ _ _ _ u

/-- An arrow that is an identity up to paths is moved to an identity along paths of its ends. -/
theorem exists_pathEquiv_mk_point_eq_idPoint [SSet.KanComplex (Y _⦋0⦌ ⊗ Y _⦋0⦌)]
    [SSet.KanComplex (Y _⦋1⦌)] {c : (Y _⦋1⦌) _⦋0⦌} {w y z : (Y _⦋0⦌) _⦋0⦌}
    (hy : edgeSource Y c = y) (hz : edgeTarget Y c = z)
    (hw : SSet.π₀.mk c = SSet.π₀.mk ((Y.σ 0).app (op ⦋0⦌) w)) :
    ∃ (p q : Δ[1] ⟶ Y _⦋0⦌) (hp₀ : intervalVertex 0 ≫ p = SSet.const y)
      (hp₁ : intervalVertex 1 ≫ p = SSet.const w) (hq₀ : intervalVertex 0 ≫ q = SSet.const z)
      (hq₁ : intervalVertex 1 ≫ q = SSet.const w),
      mapSpace.pathEquiv Y p q hp₀ hp₁ hq₀ hq₁ (SSet.π₀.mk (mapSpace.point Y c hy hz)) =
        SSet.π₀.mk (mapSpace.idPoint Y w) := by
  subst hy hz
  obtain ⟨ed⟩ := nonempty_edge_of_π₀_mk_eq (Y _⦋1⦌) hw
  have hσ₀ : intervalVertex 0 ≫ SSet.yonedaEquiv.symm ed.edge = SSet.const c :=
    intervalVertex_zero_comp_edge ed
  have hσ₁ : intervalVertex 1 ≫ SSet.yonedaEquiv.symm ed.edge =
      SSet.const ((Y.σ 0).app (op ⦋0⦌) w) :=
    intervalVertex_one_comp_edge ed
  generalize SSet.yonedaEquiv.symm ed.edge = σ at hσ₀ hσ₁
  refine ⟨σ ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op,
    σ ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reassoc_of% hσ₀, SSet.const_comp]
  · rw [reassoc_of% hσ₁, SSet.const_comp]
    exact congrArg SSet.const (mapSpace.edgeSource_σ Y w)
  · rw [reassoc_of% hσ₀, SSet.const_comp]
  · rw [reassoc_of% hσ₁, SSet.const_comp]
    exact congrArg SSet.const (mapSpace.edgeTarget_σ Y w)
  · have gen : ∀ (γ : Δ[1] ⟶ Y _⦋0⦌ ⊗ Y _⦋0⦌)
        (_ : γ = σ ≫ lift (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
        (h₀ : lift (SSet.const (edgeSource Y c)) (SSet.const (edgeTarget Y c)) ≫ 𝟙 _ =
          intervalVertex 0 ≫ γ)
        (h₁ : lift (SSet.const w) (SSet.const w) ≫ 𝟙 _ = intervalVertex 1 ≫ γ),
        hoPullback.pathEquiv _ γ h₀ h₁ (SSet.π₀.mk (mapSpace.ofEdge Y c)) =
          SSet.π₀.mk (mapSpace.idPoint Y w) := by
      rintro γ rfl h₀ h₁
      exact hoPullback.pathEquiv_mk_lift _ σ hσ₀ hσ₁ h₀ h₁ (mapSpace.ofEdge_comm Y c)
        (mapSpace.idPoint_comm Y w)
    exact gen _ (comp_lift _ _ _).symm _ _

/-- The path component of a class of arrows given by an arrow with constant paths. -/
theorem mapSpace.mapπ₀_fst_point {x y : (Y _⦋0⦌) _⦋0⦌} (e : (Y _⦋1⦌) _⦋0⦌)
    (hx : edgeSource Y e = x) (hy : edgeTarget Y e = y) :
    SSet.mapπ₀ (hoPullback.fst _ _) (SSet.π₀.mk (mapSpace.point Y e hx hy)) =
      SSet.π₀.mk e := by
  exact congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const _)))

/-- If the second short side of a triangle is an identity up to paths, the long side and the
first short side lie in one path component. -/
theorem π₀_mk_δ_one_eq_δ_two (h : IsSegalSpace Y) (t : (Y _⦋2⦌) _⦋0⦌) {w : (Y _⦋0⦌) _⦋0⦌}
    (hw : SSet.π₀.mk ((Y.δ 0).app (op ⦋0⦌) t) = SSet.π₀.mk ((Y.σ 0).app (op ⦋0⦌) w)) :
    SSet.π₀.mk ((Y.δ 1).app (op ⦋0⦌) t) = SSet.π₀.mk ((Y.δ 2).app (op ⦋0⦌) t) := by
  have := h.1 0
  have := h.1 1
  have := h.1 2
  have := kanComplex_tensor (Y _⦋0⦌) (Y _⦋0⦌)
  have := kanComplex_tensor (Y _⦋0⦌) (Y _⦋0⦌ ⊗ Y _⦋0⦌)
  obtain ⟨p, q, hp₀, hp₁, hq₀, hq₁, e⟩ := exists_pathEquiv_mk_point_eq_idPoint
    (y := triangleVertex Y t 1) (z := triangleVertex Y t 2)
    (edgeSource_δ Y t 0) (edgeTarget_δ Y t 0) hw
  have hc : IsComposite Y (SSet.π₀.mk (mapSpace.point Y ((Y.δ 2).app (op ⦋0⦌) t)
      (edgeSource_δ Y t 2) (edgeTarget_δ Y t 2)))
      (SSet.π₀.mk (mapSpace.point Y ((Y.δ 0).app (op ⦋0⦌) t)
        (edgeSource_δ Y t 0) (edgeTarget_δ Y t 0)))
      (SSet.π₀.mk (mapSpace.point Y ((Y.δ 1).app (op ⦋0⦌) t)
        (edgeSource_δ Y t 1) (edgeTarget_δ Y t 1))) :=
    ⟨compSpace.point Y t rfl rfl rfl,
      congrArg SSet.π₀.mk (compSpace.first_point Y t rfl rfl rfl),
      congrArg SSet.π₀.mk (compSpace.second_point Y t rfl rfl rfl),
      congrArg SSet.π₀.mk (compSpace.composite_point Y t rfl rfl rfl)⟩
  have hx : ∀ i, intervalVertex i ≫ (SSet.const (triangleVertex Y t 0) : Δ[1] ⟶ Y _⦋0⦌) =
      SSet.const (triangleVertex Y t 0) := fun i => SSet.comp_const _ _
  have hc' := (isComposite_pathEquiv_iff Y (SSet.const (triangleVertex Y t 0)) p q
    (hx 0) (hx 1) hp₀ hp₁ hq₀ hq₁ _ _ _).1 hc
  have hc'' := (congrArg (fun v => IsComposite Y _ v _) e).mp hc'
  have := congrArg (SSet.mapπ₀ (hoPullback.fst _ _))
    ((SegalComposition.existsUnique h _ _).unique hc'' (SegalComposition.id_right h _))
  exact (mapSpace.mapπ₀_fst_point _ _ _).symm.trans
    ((mapSpace.mapπ₀_fst_pathEquiv _ _ _ _ _ _ _).symm.trans (this.trans
      ((mapSpace.mapπ₀_fst_pathEquiv _ _ _ _ _ _ _).trans (mapSpace.mapπ₀_fst_point _ _ _))))

namespace TwoFold

variable {X : NUpleSimplicialSpace.{u} (1 + 1)}

/-- A horizontal line is a Segal space. -/
theorem isSegalSpace_horLine (hX : IsCompleteNFoldSegal X) (b : ℕ) :
    IsSegalSpace ((horLine b).op ⋙ X) := by
  have e : horLine b = sliceFunctor 0 (index 0 b) :=
    Functor.pi_ext _ _ fun i => by fin_cases i <;> rfl
  rw [e]
  exact hX.1.1 0 _

/-- The horizontal line at `0` is a complete Segal space. -/
theorem isCompleteSegalSpace_horLine_zero (hX : IsCompleteNFoldSegal X) :
    IsCompleteSegalSpace ((horLine 0).op ⋙ X) := by
  have e : horLine 0 = sliceFunctor 0 (zeroAfter 0 (index 0 0)) :=
    Functor.pi_ext _ _ fun i => by fin_cases i <;> rfl
  rw [e]
  exact hX.2.2 0 _

/-- A vertical line is a complete Segal space. -/
theorem isCompleteSegalSpace_vertLine (hX : IsCompleteNFoldSegal X) (a : ℕ) :
    IsCompleteSegalSpace ((vertLine a).op ⋙ X) := by
  have e : vertLine a = sliceFunctor 1 (zeroAfter 1 (index a 0)) :=
    Functor.pi_ext _ _ fun i => by fin_cases i <;> rfl
  rw [e]
  exact hX.2.2 1 _

end TwoFold

end HigherCat
