import Canon.Lemmas.InfinityCat.CommaInitialOverSource
import Canon.Lemmas.InfinityCat.InitialSectionAnodyne
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.Affine

/-!
# Initial arrows into a map, chosen over the whole base

If every comma of `z : Z ⟶ K` under a vertex has a strongly initial vertex, these assemble to a
map `s : K ⟶ Z` with arrows `γ` from each point to the image of its value, and arrows `η` from
the value at `z w` to `w` whose image composes with `γ` to the identity.  The other composite,
of `s` along `γ` with `η`, is an identity too.  This is the data of a left adjoint of `z`,
in the form that transports along the arrows can use.

## Main results

* `InfinityCat.IsInitialOver.exists_filled_triangle`: triangles out of an initial vertex.
* `InfinityCat.exists_initial_arrows`: the data.
* `DerivedGeometry.IsAffineMorphism.exists_underObjects`: affine morphisms give the hypothesis.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

variable {K Z P : SSet.{u}} {π : P ⟶ K}

/-- Three edges out of a vertex initial over `π` bound a triangle over any triangle bounded by
their images. -/
theorem IsInitialOver.exists_filled_triangle {x₀ : P _⦋0⦌} (h : IsInitialOver π x₀)
    {x₁ x₂ : P _⦋0⦌} (a : Edge x₀ x₁) (b : Edge x₁ x₂) (c : Edge x₀ x₂) (t : K _⦋2⦌)
    (h₂ : K.δ 2 t = π.app _ a.edge) (h₀ : K.δ 0 t = π.app _ b.edge)
    (h₁ : K.δ 1 t = π.app _ c.edge) : Nonempty (Edge.CompStruct a b c) := by
  obtain ⟨σ, hσ⟩ := boundary.exists_desc (X := P) (n := 0)
    ![SSet.yonedaEquiv.symm b.edge, SSet.yonedaEquiv.symm c.edge,
      SSet.yonedaEquiv.symm a.edge] (by
    intro j k hjk
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp]
    fin_cases j <;> fin_cases k <;> first
      | exact absurd hjk (by decide)
      | simp)
  have hface : ∀ i, SSet.yonedaEquiv (boundary.ι i ≫ σ) = ![b.edge, c.edge, a.edge] i := fun i => by
    rw [hσ]
    fin_cases i <;> exact Equiv.apply_symm_apply _ _
  obtain ⟨l, hl, -⟩ := h 1 σ (SSet.yonedaEquiv.symm t) (by
    refine ((boundary_ι_comp_eq_iff _ _).2 fun i => ?_).symm
    rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp, hface]
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂) (by
    have h' := boundary_two_src σ 2
    rw [hface] at h'
    exact h'.symm.trans a.src_eq)
  have hd := (boundary_ι_comp_eq_iff σ l).1 hl
  exact ⟨Edge.CompStruct.mk (SSet.yonedaEquiv l) ((hd 2).trans (hface 2))
    ((hd 0).trans (hface 0)) ((hd 1).trans (hface 1))⟩

/-- A map out of the interval is an edge between the images of its ends. -/
theorem exists_edge_of_map {E : SSet.{u}} (e : Δ[1] ⟶ E) (a b : E _⦋0⦌)
    (ha : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ e = SSet.const a)
    (hb : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ e = SSet.const b) :
    ∃ e' : Edge a b, e'.edge = SSet.yonedaEquiv e :=
  ⟨Edge.mk _
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, ha,
      SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, hb,
      SSet.yonedaEquiv_const]), rfl⟩

/-- The pair of an arrow out of a vertex and a point over its end, read in the comma. -/
def underPairs (z : Z ⟶ K) (y : K _⦋0⦌) :
    underObjects z y ⟶ pullback (outArrows (SSet.const y : Δ[0] ⟶ K)).hom z :=
  pullback.lift
    (pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (pullback.fst _ _) (by
      have h := (pullback.condition (f := lift (arrowEnd K 0) (arrowEnd K 1))
        (g := lift (SSet.const y) z)) =≫ fst K K
      simp only [Category.assoc, lift_fst, SSet.comp_const] at h
      exact (SSet.comp_const _ _).trans h.symm))
    (underObjects.base z y) (by
      have h := (pullback.condition (f := lift (arrowEnd K 0) (arrowEnd K 1))
        (g := lift (SSet.const y) z)) =≫ snd K K
      simp only [Category.assoc, lift_snd] at h
      exact (pullback.lift_snd_assoc _ _ _ _).trans h)

/-- A comma is the simplicial set of pairs. -/
theorem isIso_underPairs (z : Z ⟶ K) (y : K _⦋0⦌) : IsIso (underPairs z y) := by
  let j : pullback (outArrows (SSet.const y : Δ[0] ⟶ K)).hom z ⟶ underObjects z y :=
    pullback.lift (pullback.fst _ _ ≫ pullback.snd _ _) (pullback.snd _ _) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst, SSet.comp_const]
        refine (congrArg (pullback.fst _ _ ≫ ·) (pullback.condition (f := (SSet.const y : Δ[0] ⟶ K))
          (g := source K)).symm).trans ?_
        simp only [SSet.comp_const]
      · simp only [Category.assoc, lift_snd]
        exact (pullback.condition (f := (outArrows (SSet.const y : Δ[0] ⟶ K)).hom) (g := z)))
  refine ⟨j, pullback.hom_ext ?_ ?_, pullback.hom_ext (pullback.hom_ext
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_) ?_⟩ <;>
    simp only [j, underPairs, underObjects.base, Category.assoc, pullback.lift_fst,
      pullback.lift_snd, pullback.lift_fst_assoc, Category.id_comp]

/-- **Initial arrows over the base.**  There are a map `s` with arrows `γ` from the points to
the images of its values, initial in the commas, and arrows `η` from `s (z w)` to `w`, such
that both triangles of an adjunction commute. -/
theorem exists_initial_arrows [Quasicategory K] (z : Z ⟶ K)
    (h : ∀ y, ∃ u : (underObjects z y) _⦋0⦌, IsStronglyInitial u) :
    ∃ (s : K ⟶ Z) (g : K ⟶ (ihom Δ[1]).obj K) (hg₀ : g ≫ source K = 𝟙 K)
      (hg : g ≫ target K = s ≫ z) (η : Z ⊗ Δ[1] ⟶ Z), SSet.ι₀ ≫ η = z ≫ s ∧ SSet.ι₁ ≫ η = 𝟙 Z ∧
      (∃ π₂ : Z ⊗ Δ[2] ⟶ K, Z ◁ stdSimplex.δ 2 ≫ π₂ = z ▷ Δ[1] ≫ toHomotopy g ∧
        Z ◁ stdSimplex.δ 0 ≫ π₂ = η ≫ z ∧ Z ◁ stdSimplex.δ 1 ≫ π₂ = fst _ _ ≫ z) ∧
      (∀ y : K _⦋0⦌, SSet.leftAnodyne (pullback.lift
        (pullback.lift (𝟙 _) ((SSet.const y : Δ[0] ⟶ K) ≫ g) (by
          simp only [Category.id_comp, Category.assoc]
          rw [hg₀, Category.comp_id]))
        ((SSet.const y : Δ[0] ⟶ K) ≫ s)
        ((pullback.lift_snd_assoc _ _ _ _).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hg).trans (Category.assoc _ _ _).symm))) :
          Δ[0] ⟶ pullback (outArrows (SSet.const y : Δ[0] ⟶ K)).hom z)) ∧
      ∀ y : K _⦋0⦌, ∃ T : Z _⦋2⦌,
        Z.δ 2 T = SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ toHomotopy g ≫ s) ∧
        Z.δ 0 T = SSet.yonedaEquiv (lift (SSet.const (s.app _ y)) (𝟙 Δ[1]) ≫ η) ∧
        Z.δ 1 T = SSet.yonedaEquiv (SSet.const (s.app _ y)) := by
  choose u hu using h
  let P := pullback z (arrowTarget K)
  let π : P ⟶ K := pullback.snd z (arrowTarget K) ≫ arrowSource K
  let m : K _⦋0⦌ → P _⦋0⦌ := fun y => (underToArrowsInto z y).app _ (u y)
  have hm : ∀ y, π.app _ (m y) = y := fun y => by
    have e : underToArrowsInto z y ≫ π = SSet.const y := by
      have h := (pullback.condition (f := lift (arrowEnd K 0) (arrowEnd K 1))
        (g := lift (SSet.const y) z)) =≫ fst K K
      simp only [Category.assoc, lift_fst, SSet.comp_const] at h
      exact (pullback.lift_snd_assoc _ _ _ _).trans h
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app e _) (u y)).trans
      (SSet.const_app_vertex _ _)
  have hminit : ∀ y, IsInitialOver π (m y) := fun y =>
    isInitialOver_source_of_isStronglyInitial z (hu y)
  obtain ⟨σ, hσ, hσm⟩ := IsInitialOver.exists_section m hm hminit
  let g : K ⟶ (ihom Δ[1]).obj K := σ ≫ pullback.snd z (arrowTarget K)
  let s : K ⟶ Z := σ ≫ pullback.fst z (arrowTarget K)
  have hg₀ : g ≫ source K = 𝟙 K := (Category.assoc _ _ _).trans hσ
  have hg : g ≫ target K = s ≫ z :=
    (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) pullback.condition.symm).trans
      (Category.assoc _ _ _).symm)
  -- the arrows to the points of `Z`
  let ρ : Z ⟶ P := pullback.lift (𝟙 Z) (z ≫ ArrowRetraction.constArrow K) (by
    rw [Category.id_comp]
    exact ((Category.assoc _ _ _).trans
      ((congrArg (z ≫ ·) ArrowRetraction.constArrow_target).trans (Category.comp_id _))).symm)
  have hρ : ρ ≫ π = z := (pullback.lift_snd_assoc _ _ _ _).trans
    ((Category.assoc _ _ _).trans ((congrArg (z ≫ ·) ArrowRetraction.constArrow_source).trans (Category.comp_id _)))
  let GS : ((⊥ : Z.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ P :=
    { app := fun d ↦ ↾fun x ↦ (x.1.2 : False).elim
      naturality := fun d d' f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (x.1.2 : False).elim }
  obtain ⟨H, -, hH₀, hH₁, hHπ⟩ := IsInitialOver.exists_cylinder_lift (π := π) ⊥ GS
    (g₀ := z ≫ σ) (g₁ := ρ) (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (x.2 : False).elim)
    (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (x.2 : False).elim) (fst _ _ ≫ z)
    (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (x.1.2 : False).elim)
    (by rw [Category.assoc, hσ, Category.comp_id, SSet.ι₀_fst_assoc])
    (by rw [hρ, SSet.ι₁_fst_assoc]) fun k c _ => by
      rw [NatTrans.comp_app_apply, hσm]
      exact hminit _
  let η : Z ⊗ Δ[1] ⟶ Z := H ≫ pullback.fst z (arrowTarget K)
  have hη₀ : SSet.ι₀ ≫ η = z ≫ s := by rw [← Category.assoc, hH₀, Category.assoc]
  have hη₁ : SSet.ι₁ ≫ η = 𝟙 Z := by rw [← Category.assoc, hH₁, pullback.lift_fst]
  refine ⟨s, g, hg₀, hg, η, hη₀, hη₁, ?_, fun y => ?_, fun y => ?_⟩
  · let G := H ≫ pullback.snd z (arrowTarget K)
    let φ := toHomotopy G
    have e₀ : SSet.ι₀ ≫ φ = fst _ _ ≫ z :=
      ((comp_source G).symm.trans (Category.assoc _ _ _)).trans hHπ
    have e₁ : SSet.ι₁ ▷ Δ[1] ≫ φ = fst _ _ ≫ z := by
      rw [← toHomotopy_comp, ← Category.assoc, hH₁, pullback.lift_snd, ArrowRetraction.toHomotopy_comp_constArrow]
    have e₀' : SSet.ι₀ ▷ Δ[1] ≫ φ = z ▷ Δ[1] ≫ toHomotopy g := by
      rw [← toHomotopy_comp, ← toHomotopy_comp, ← Category.assoc, hH₀, Category.assoc]
    have e₁' : SSet.ι₁ ≫ φ = η ≫ z :=
      ((comp_target G).symm.trans (Category.assoc _ _ _)).trans
        ((congrArg (H ≫ ·) pullback.condition.symm).trans (Category.assoc _ _ _).symm)
    have hc₀ : SSet.ι₀ ≫ fst Z Δ[1] ≫ z = z := SSet.ι₀_fst_assoc _ _
    have hc₁ : SSet.ι₁ ≫ fst Z Δ[1] ≫ z = z := SSet.ι₁_fst_assoc _ _
    have hγ₀ : SSet.ι₀ ≫ z ▷ Δ[1] ≫ toHomotopy g = z := by
      rw [SSet.ι₀_comp_assoc, ← comp_source, hg₀, Category.comp_id]
    have hγ₁ : SSet.ι₁ ≫ z ▷ Δ[1] ≫ toHomotopy g = z ≫ s ≫ z := by
      rw [SSet.ι₁_comp_assoc, ← comp_target, hg]
    have hb₀ : SSet.ι₀ ≫ η ≫ z = z ≫ s ≫ z := by rw [reassoc_of% hη₀]
    have hb₁ : SSet.ι₁ ≫ η ≫ z = z := by rw [reassoc_of% hη₁]
    have h := MapEdge.cls_square φ (fst _ _ ≫ z) (fst _ _ ≫ z) (z ▷ Δ[1] ≫ toHomotopy g) (η ≫ z)
      hc₀ hc₁ hc₀ hc₁ hγ₀ hγ₁ hb₀ hb₁ e₀ e₁ e₀' e₁'
    rw [MapEdge.cls_fst, Category.id_comp, ← MapEdge.cls_fst z hc₀ hc₁] at h
    obtain ⟨π₂, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ hγ₀ hγ₁ hb₀ hb₁ hc₀ hc₁).1 h.symm
    exact ⟨π₂, h₂, h₀, h₁⟩
  · have := isIso_underPairs z y
    convert ((isStronglyInitial_app_iff_of_isIso (underPairs z y) (u y)).2 (hu y)).leftAnodyne
      using 1
    have hσy : (SSet.const y : Δ[0] ⟶ K) ≫ σ =
        SSet.yonedaEquiv.symm (u y) ≫ underToArrowsInto z y :=
      SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          SSet.yonedaEquiv_const]
        exact hσm y)
    rw [← SSet.yonedaEquiv_symm_comp]
    refine pullback.hom_ext (pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_) ?_
    · simp only [g, underPairs, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        reassoc_of% hσy, underToArrowsInto]
      exact congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)
    · simp only [s, underPairs, Category.assoc, pullback.lift_snd,
        reassoc_of% hσy, underToArrowsInto]
      exact congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)
  · let w : Z _⦋0⦌ := s.app _ y
    let t₀ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
    let t₁ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 1)
    let α : Δ[1] ⟶ K := lift (SSet.const y) (𝟙 Δ[1]) ≫ toHomotopy g
    have hi : ∀ {Y : SSet.{u}} (G : K ⊗ Δ[1] ⟶ Y) (i : Fin 2),
        (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ≫ lift (SSet.const y) (𝟙 _) ≫ G =
          SSet.const y ≫ lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ G := fun G i => by
      rw [← Category.assoc, ← Category.assoc]
      congr 1
    have hα₀ : t₀ ≫ α = SSet.const y := by
      rw [hi]
      exact (congrArg (SSet.const y ≫ ·) ((comp_source g).symm.trans hg₀)).trans
        (Category.comp_id _)
    have hα₁ : t₁ ≫ α = SSet.const y ≫ s ≫ z := by
      rw [hi]
      exact congrArg (SSet.const y ≫ ·) ((comp_target g).symm.trans hg)
    have hwz : SSet.const y ≫ s ≫ z = (SSet.const (z.app _ w) : Δ[0] ⟶ K) := by
      rw [SSet.const_comp]
      rfl
    have hι : ∀ (v : Z _⦋0⦌) (i : Fin 2) {Y : SSet.{u}} (G : Z ⊗ Δ[1] ⟶ Y),
        (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ≫ lift (SSet.const v) (𝟙 _) ≫ G =
          SSet.const v ≫ lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ G := fun v i Y G => by
      rw [← Category.assoc, ← Category.assoc]
      congr 1
    let k : (Δ[0] : SSet.{u}) ⟶ K := SSet.const y
    let d : Δ[1] ⟶ P := pullback.lift (SSet.const w)
      (lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ shrink (k ≫ g)) (by
        rw [Category.assoc]
        refine Eq.trans ?_ (congrArg (_ ≫ ·) (shrink_target (k ≫ g))).symm
        rw [lift_fst_assoc, Category.assoc, hg, hwz, SSet.comp_const, SSet.const_comp])
    have hk₀ : t₀ ≫ d = SSet.const y ≫ σ := by
      refine pullback.hom_ext ?_ ?_
      · simp only [d, Category.assoc, pullback.lift_fst, SSet.comp_const]
        exact (SSet.const_comp y s).symm
      · simp only [d, Category.assoc, pullback.lift_snd]
        refine Eq.trans ?_ ((ι₀_shrink (k ≫ g)).trans rfl)
        rw [← Category.assoc]
        refine congrArg (· ≫ _) ?_
        exact CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
          (by simp [t₀, SSet.ι₀])
    have hk₁ : t₁ ≫ d = SSet.const w ≫ ρ := by
      refine pullback.hom_ext ?_ ?_
      · simp only [d, ρ, Category.assoc, pullback.lift_fst, SSet.comp_const, Category.comp_id]
      · simp only [d, ρ, Category.assoc, pullback.lift_snd]
        refine Eq.trans (Eq.trans ?_ (ι₁_shrink (k ≫ g))) ?_
        · rw [← Category.assoc]
          refine congrArg (· ≫ _) ?_
          exact CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
            (by simp [t₁, SSet.ι₁])
        · rw [Category.assoc k, hg, hwz, ← SSet.const_comp, Category.assoc]
    let zw : K _⦋0⦌ := z.app _ w
    obtain ⟨a, ha⟩ := exists_edge_of_map (α ≫ σ) (σ.app _ y) (σ.app _ zw)
      (by rw [reassoc_of% hα₀, SSet.const_comp])
      (by rw [reassoc_of% hα₁, reassoc_of% hwz, SSet.const_comp])
    obtain ⟨b, hb⟩ := exists_edge_of_map (lift (SSet.const w) (𝟙 Δ[1]) ≫ H) (σ.app _ zw) (ρ.app _ w)
      (by
        rw [hι]
        refine (congrArg (SSet.const w ≫ ·) hH₀).trans ?_
        rw [← Category.assoc, SSet.const_comp, SSet.const_comp])
      (by
        rw [hι]
        exact (congrArg (SSet.const w ≫ ·) hH₁).trans (SSet.const_comp _ _))
    obtain ⟨c, hc⟩ := exists_edge_of_map d (σ.app _ y) (ρ.app _ w)
      (by rw [hk₀, SSet.const_comp]) (by rw [hk₁, SSet.const_comp])
    have hbπ : (lift (SSet.const w) (𝟙 Δ[1]) ≫ H) ≫ π = SSet.const zw := by
      rw [Category.assoc, hHπ, lift_fst_assoc, SSet.const_comp]
    have haπ : (α ≫ σ) ≫ π = α := by rw [Category.assoc, hσ, Category.comp_id]
    have hcπ : d ≫ π = α := by
      refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
      rw [Category.assoc]
      refine Eq.trans (congrArg (_ ≫ ·) (shrink_source (k ≫ g))) ?_
      rw [toHomotopy_comp, lift_whiskerRight_assoc, SSet.comp_const]
    obtain ⟨S⟩ := IsInitialOver.exists_filled_triangle (π := π)
      (hσm y ▸ hminit y) a b c (K.σ 1 (SSet.yonedaEquiv α))
      (by
        rw [ha, ← SSet.yonedaEquiv_comp, haπ]
        exact δ_comp_σ_succ_apply (i := (1 : Fin 2)) _)
      (by
        rw [hb, ← SSet.yonedaEquiv_comp, hbπ]
        refine Eq.trans (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide) _) ?_
        rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, hα₁, hwz,
          SSet.yonedaEquiv_const]
        exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => K.map φ.op zw) (Subsingleton.elim _ _))
      (by
        rw [hc, ← SSet.yonedaEquiv_comp, hcπ]
        exact δ_comp_σ_self_apply (i := (1 : Fin 2)) _)
    refine ⟨(pullback.fst z (arrowTarget K)).app _ S.simplex, ?_, ?_, ?_⟩
    · rw [← SSet.δ_naturality_apply, S.d₂, ha, ← SSet.yonedaEquiv_comp]
      simp only [α, s, Category.assoc]
    · rw [← SSet.δ_naturality_apply, S.d₀, hb, ← SSet.yonedaEquiv_comp]
      simp only [η, w, Category.assoc]
    · rw [← SSet.δ_naturality_apply, S.d₁, hc, ← SSet.yonedaEquiv_comp, pullback.lift_fst]

end InfinityCat

/-- The commas of the points of an affine morphism have strongly initial vertices. -/
theorem DerivedGeometry.IsAffineMorphism.exists_underObjects {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : IsAffineMorphism f) (y : Y _⦋0⦌) :
    ∃ c : (InfinityCat.underObjects f y) _⦋0⦌, InfinityCat.IsStronglyInitial c := by
  obtain ⟨v, hv⟩ := hf y
  have := InfinityCat.isIso_underPairs f y
  refine ⟨(inv (InfinityCat.underPairs f y)).app _ ((pointFibreProduct.pairsIso f y).hom.app _ v),
    ?_⟩
  exact (InfinityCat.isStronglyInitial_app_iff_of_isIso _ _).2
    ((InfinityCat.isStronglyInitial_app_iff_of_isIso _ v).2 hv)
