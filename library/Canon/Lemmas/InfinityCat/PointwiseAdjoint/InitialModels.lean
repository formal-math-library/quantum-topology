import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.LeftAnodyneHomotopy
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ArrowsFromSection
import Canon.Lemmas.InfinityCat.VerticalPrecomposition

/-!
# Sections of vertical arrows from their value at an initial vertex

Let `q` be an inner fibration, let `k₀` be a vertex of `K` whose inclusion is left anodyne and let
`a` be a map that sends edges to coCartesian edges. A vertical arrow from `a k₀` to `b k₀` extends
to a section of the vertical arrows from `a` to `b`, uniquely up to homotopy over `K`. If `b`
sends edges to coCartesian edges too and the arrow at `k₀` is coCartesian, the section is
pointwise invertible, so that coCartesian sections with equivalent values at `k₀` are equivalent.

## Main results

* `InfinityCat.sectionArrows.exists_section_of_leftAnodyne`: existence.
* `InfinityCat.sectionArrows.exists_homotopy_of_leftAnodyne`: uniqueness.
* `InfinityCat.sectionArrows.isInvertibleTransformation_cylinder`: invertibility.
* `InfinityCat.sectionArrows.exists_invertible_section_of_leftAnodyne`: coCartesian sections are
  determined by their values at such a vertex, for instance an initial object of a nerve.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.sectionArrows

variable {E S K : SSet.{u}} {q : E ⟶ S} {a b : K ⟶ E} {k₀ : K _⦋0⦌}

/-- The inclusion of a vertex is a monomorphism. -/
theorem mono_vertex (k₀ : K _⦋0⦌) : Mono (SSet.yonedaEquiv.symm k₀) := by
  have : ∀ d, Mono ((SSet.yonedaEquiv.symm k₀).app d) := fun d => (mono_iff_injective _).2
    fun a b _ => stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  exact NatTrans.mono_of_mono_app _

/-- An edge over a degenerate edge from the value of `a` to that of `b` is an arrow at the
vertex. -/
theorem exists_arrowAt (e : E _⦋1⦌) (h₁ : E.δ 1 e = a.app _ k₀) (h₀ : E.δ 0 e = b.app _ k₀)
    (hq : q.app _ e = S.σ 0 ((a ≫ q).app _ k₀)) :
    ∃ m₀ : Δ[0] ⟶ sectionArrows q a b, m₀ ≫ proj q a b = SSet.yonedaEquiv.symm k₀ ∧
      cylinder m₀ = snd _ _ ≫ SSet.yonedaEquiv.symm e := by
  rw [SSet.yonedaEquiv_symm_zero]
  have hend : ∀ ε : Fin 2,
      (lift (𝟙 Δ[0]) (SSet.const (stdSimplex.obj₀Equiv.symm ε)) : Δ[0] ⟶ Δ[0] ⊗ Δ[1]) ≫
        snd _ _ ≫ SSet.yonedaEquiv.symm e =
      SSet.const ((SSet.yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm ε)) := fun ε => by
    rw [lift_snd_assoc, const_comp]
  refine exists_lift_cylinder (SSet.const k₀) _ ?_ ?_ ?_
  · rw [SSet.ι₀, hend, yonedaEquiv_symm_app_vertex_zero, h₁, const_comp]
  · rw [SSet.ι₁, hend, yonedaEquiv_symm_app_vertex_one, h₀, const_comp]
  · rw [Category.assoc, yonedaEquiv_symm_app, hq, const_comp, comp_const]
    refine (congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv.injective ?_)).trans (comp_const _ _)
    rw [Equiv.apply_symm_apply, yonedaEquiv_const_one]

/-- The component at a vertex of a family whose cylinder there is an edge is that edge. -/
theorem component_of_cylinder_vertex (m : K ⟶ sectionArrows q a b) (e : E _⦋1⦌)
    (h : cylinder (SSet.yonedaEquiv.symm k₀ ≫ m) = snd _ _ ≫ SSet.yonedaEquiv.symm e) :
    SSet.yonedaEquiv (lift (SSet.const k₀) (𝟙 Δ[1]) ≫ cylinder m) = e := by
  rw [SSet.yonedaEquiv_symm_zero, cylinder_comp] at h
  have hc := congrArg (lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1]) ≫ ·) h
  simp only [lift_whiskerRight_assoc, lift_snd_assoc, Category.id_comp, comp_const] at hc
  rw [hc, Equiv.apply_symm_apply]

/-- **An arrow at a left anodyne vertex extends to a section.** -/
theorem exists_section_of_leftAnodyne [InnerFibration q]
    (hk : SSet.leftAnodyne (SSet.yonedaEquiv.symm k₀)) (hab : a ≫ q = b ≫ q)
    (ha : ∀ e : K _⦋1⦌, IsCoCartesianEdge q (a.app _ e)) (m₀ : Δ[0] ⟶ sectionArrows q a b)
    (hm₀ : m₀ ≫ proj q a b = SSet.yonedaEquiv.symm k₀) :
    ∃ m : K ⟶ sectionArrows q a b, m ≫ proj q a b = 𝟙 K ∧
      SSet.yonedaEquiv.symm k₀ ≫ m = m₀ := by
  have := hk _ (leftFibrations_proj_of_source hab ha)
  have sq : CommSq m₀ (SSet.yonedaEquiv.symm k₀) (proj q a b) (𝟙 K) :=
    ⟨by rw [hm₀, Category.comp_id]⟩
  exact ⟨sq.lift, sq.fac_right, sq.fac_left⟩

/-- **Sections with the same arrow at a left anodyne vertex are homotopic over the base.** -/
theorem exists_homotopy_of_leftAnodyne [InnerFibration q]
    (hk : SSet.leftAnodyne (SSet.yonedaEquiv.symm k₀)) (hab : a ≫ q = b ≫ q)
    (ha : ∀ e : K _⦋1⦌, IsCoCartesianEdge q (a.app _ e)) {m m' : K ⟶ sectionArrows q a b}
    (hm : m ≫ proj q a b = 𝟙 K) (hm' : m' ≫ proj q a b = 𝟙 K)
    (h : SSet.yonedaEquiv.symm k₀ ≫ m = SSet.yonedaEquiv.symm k₀ ≫ m') :
    ∃ H : K ⊗ Δ[1] ⟶ sectionArrows q a b, ι₀ ≫ H = m ∧ ι₁ ≫ H = m' ∧
      H ≫ proj q a b = fst _ _ ∧
      SSet.yonedaEquiv.symm k₀ ▷ Δ[1] ≫ H = fst _ _ ≫ SSet.yonedaEquiv.symm k₀ ≫ m := by
  have := mono_vertex k₀
  obtain ⟨H, h₀, h₁, hH, hH'⟩ :=
    (leftFibrations_proj_of_source hab ha).exists_homotopy_of_leftAnodyne _ hk m m' h
      (hm.trans hm'.symm)
  exact ⟨H, h₀, h₁, by rw [hH, hm, Category.comp_id], hH'⟩

variable [Quasicategory S]

/-- A section keeps coCartesian arrows along an edge that both ends send to coCartesian edges. -/
theorem isCoCartesianEdge_component_of_edge [InnerFibration q] (m : K ⟶ sectionArrows q a b)
    (hm : m ≫ proj q a b = 𝟙 K) (f : K _⦋1⦌) (ha : IsCoCartesianEdge q (a.app _ f))
    (hb : IsCoCartesianEdge q (b.app _ f))
    (h : IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const (K.δ 1 f)) (𝟙 Δ[1]) ≫
      cylinder m))) :
    IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const (K.δ 0 f)) (𝟙 Δ[1]) ≫
      cylinder m)) := by
  have hq : InnerFibration q := inferInstance
  have h₀ : (cylinder m).app _ (ι₀.app _ f) = a.app _ f := by
    rw [← NatTrans.comp_app_apply, ι₀_cylinder, ← Category.assoc, hm, Category.id_comp]
  have h₁ : (cylinder m).app _ (ι₁.app _ f) = b.app _ f := by
    rw [← NatTrans.comp_app_apply, ι₁_cylinder, ← Category.assoc, hm, Category.id_comp]
  rw [component_eq_app_σ] at h ⊢
  have hdiag : IsCoCartesianEdge q
      ((cylinder m).app _ ((f, SSet.yonedaEquiv (𝟙 Δ[1])) : (K ⊗ Δ[1] : SSet.{u}) _⦋1⦌)) := by
    rw [← δ_one_cylinderLower, δ_naturality_apply]
    refine IsCoCartesianEdge.long_of_triangle hq _ ?_ ?_
    · rw [← δ_naturality_apply, δ_two_cylinderLower]
      exact h
    · rw [← δ_naturality_apply, δ_zero_cylinderLower, h₁]
      exact hb
  rw [← δ_zero_cylinderUpper, δ_naturality_apply]
  refine IsCoCartesianEdge.second_of_triangle hq _ ?_ ?_
  · rw [← δ_naturality_apply, δ_two_cylinderUpper, h₀]
    exact ha
  · rw [← δ_naturality_apply, δ_one_cylinderUpper]
    exact hdiag

/-- **A section between coCartesian sections is pointwise invertible if it is coCartesian at a
vertex with an edge to every other.** -/
theorem isInvertibleTransformation_cylinder [InnerFibration q]
    (hedge : ∀ k : K _⦋0⦌, ∃ f : K _⦋1⦌, K.δ 1 f = k₀ ∧ K.δ 0 f = k)
    (ha : ∀ e : K _⦋1⦌, IsCoCartesianEdge q (a.app _ e))
    (hb : ∀ e : K _⦋1⦌, IsCoCartesianEdge q (b.app _ e))
    (m : K ⟶ sectionArrows q a b) (hm : m ≫ proj q a b = 𝟙 K)
    (h : IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const k₀) (𝟙 Δ[1]) ≫ cylinder m))) :
    IsInvertibleTransformation (cylinder m) := by
  intro k
  obtain ⟨f, hf₁, hf₀⟩ := hedge k
  have hk := isCoCartesianEdge_component_of_edge m hm f (ha f) (hb f) (by rwa [hf₁])
  rw [hf₀] at hk
  obtain ⟨I⟩ := hk.invStruct_of_degenerate (s := (a ≫ q).app _ k) (by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, cylinder_comp_proj, reassoc_of% hm,
      lift_fst_assoc, const_comp]
    exact yonedaEquiv_const_one _)
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- An edge in a fibre between the values at a left anodyne vertex with an edge to every other, if
coCartesian, extends to a pointwise invertible section of vertical arrows. -/
theorem exists_invertible_section_of_leftAnodyne [InnerFibration q]
    (hk : SSet.leftAnodyne (SSet.yonedaEquiv.symm k₀))
    (hedge : ∀ k : K _⦋0⦌, ∃ f : K _⦋1⦌, K.δ 1 f = k₀ ∧ K.δ 0 f = k) (hab : a ≫ q = b ≫ q)
    (ha : ∀ e : K _⦋1⦌, IsCoCartesianEdge q (a.app _ e))
    (hb : ∀ e : K _⦋1⦌, IsCoCartesianEdge q (b.app _ e)) (e : E _⦋1⦌)
    (h₁ : E.δ 1 e = a.app _ k₀) (h₂ : E.δ 0 e = b.app _ k₀)
    (hq : q.app _ e = S.σ 0 ((a ≫ q).app _ k₀)) (he : IsCoCartesianEdge q e) :
    ∃ m : K ⟶ sectionArrows q a b, m ≫ proj q a b = 𝟙 _ ∧
      cylinder (SSet.yonedaEquiv.symm k₀ ≫ m) = snd _ _ ≫ SSet.yonedaEquiv.symm e ∧
      IsInvertibleTransformation (cylinder m) := by
  obtain ⟨m₀, hm₀, hm₀'⟩ := exists_arrowAt e h₁ h₂ hq
  obtain ⟨m, hm, hm'⟩ := exists_section_of_leftAnodyne hk hab ha m₀ hm₀
  subst hm'
  exact ⟨m, hm, hm₀', isInvertibleTransformation_cylinder hedge ha hb m hm
    ((component_of_cylinder_vertex m e hm₀').symm ▸ he)⟩

/-- The inclusion of an initial object in a nerve is left anodyne. -/
theorem leftAnodyne_vertex_of_isInitial {J : Type u} [Category.{v} J] {j₀ : J}
    (h₀ : Limits.IsInitial j₀) :
    SSet.leftAnodyne ((SSet.yonedaEquiv (X := nerve J) (n := ⦋0⦌)).symm (nerveEquiv.symm j₀)) :=
  IsStronglyInitial.leftAnodyne fun n σ hσ =>
    nerve_boundary_extension_of_isInitial h₀ n σ hσ

/-- A vertex of a nerve receives an edge from an initial object. -/
theorem exists_edge_of_isInitial {J : Type u} [Category.{v} J] {j₀ : J}
    (h₀ : Limits.IsInitial j₀) (k : (nerve J) _⦋0⦌) :
    ∃ f : (nerve J) _⦋1⦌, (nerve J).δ 1 f = nerveEquiv.symm j₀ ∧ (nerve J).δ 0 f = k := by
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective k
  exact ⟨(nerve.edgeMk (h₀.to j)).edge, (nerve.edgeMk (h₀.to j)).src_eq,
    (nerve.edgeMk (h₀.to j)).tgt_eq⟩

end InfinityCat.sectionArrows
