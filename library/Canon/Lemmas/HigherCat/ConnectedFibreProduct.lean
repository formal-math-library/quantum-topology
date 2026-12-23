import Canon.Lemmas.HigherCat.LoopCriterion
import Canon.Lemmas.InfinityCat.CompactObjects.EventuallyTrivial
import Canon.Lemmas.SSet.LoopSpacesDiscrete

/-!
# Connected homotopy fibre products

The homotopy fibre product of two connected Kan complexes over a Kan complex with connected spaces
of loops is connected: two of its points move to points over the same ends, and the space of paths
between two points of one component is a space of loops.

## Main results

* `HigherCat.π₀_mk_eq_of_legs`: two points with ends in the same components.
* `HigherCat.π₀_mk_eq_of_section`: two points over a value of a section.
* `HigherCat.subsingleton_π₀_hoPullback`
* `HigherCat.π₀_mk_eq_of_rigidified_legs`: two points of a rigidified fibre product.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace HigherCat

variable {A B C : SSet.{u}} [SSet.KanComplex A] [SSet.KanComplex B] [SSet.KanComplex C]

/-- Paths between two points form a connected space when the loops at the first do. -/
theorem subsingleton_π₀_hoPullback_points {p q : Δ[0] ⟶ C}
    (h : Subsingleton (SSet.π₀ (hoPullback p p))) : Subsingleton (SSet.π₀ (hoPullback p q)) := by
  refine ⟨fun v v' => ?_⟩
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective v
  have := kanComplex_stdSimplex_zero.{u}
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq C (π₀_mk_eq_of_hoPullback v)
  let γ : Δ[1] ⟶ C := SSet.yonedaEquiv.symm e.edge
  have h₀ : p ≫ 𝟙 C = intervalVertex 0 ≫ γ := by
    rw [Category.comp_id, intervalVertex_zero_comp_edge, const_yonedaEquiv]
  have h₁ : q ≫ 𝟙 C = intervalVertex 1 ≫ γ := by
    rw [Category.comp_id, intervalVertex_one_comp_edge, const_yonedaEquiv]
  have := (isWeakEquivalence_hoPullback_map_const p γ 0 h₀).bijective_mapπ₀.2.subsingleton
  exact ((isWeakEquivalence_hoPullback_map_const p γ 1 h₁).bijective_mapπ₀.1.subsingleton).elim _ _

/-- Whether the loops at a point are connected depends only on its component. -/
theorem subsingleton_π₀_loops_congr {p q : Δ[0] ⟶ C}
    (h : SSet.π₀.mk (SSet.yonedaEquiv p) = SSet.π₀.mk (SSet.yonedaEquiv q))
    (hp : Subsingleton (SSet.π₀ (hoPullback p p))) :
    Subsingleton (SSet.π₀ (hoPullback q q)) := by
  have := kanComplex_stdSimplex_zero.{u}
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq C h
  let γ : Δ[1] ⟶ C := SSet.yonedaEquiv.symm e.edge
  have := kanComplex_pathSpace C
  have h₀ : pathSpace.ofHom γ ≫ pathSpace.ev C 0 = p := by
    rw [pathSpace.ofHom_ev, intervalVertex_zero_comp_edge, const_yonedaEquiv]
  have h₁ : pathSpace.ofHom γ ≫ pathSpace.ev C 1 = q := by
    rw [pathSpace.ofHom_ev, intervalVertex_one_comp_edge, const_yonedaEquiv]
  have hγ : Subsingleton (SSet.π₀ (hoPullback (pathSpace.ofHom γ) (pathSpace.ofHom γ))) :=
    (isWeakEquivalence_hoPullback_map_base (isWeakEquivalence_pathSpace_ev C 0)
      (h₀.trans (Category.id_comp p).symm) (h₀.trans (Category.id_comp p).symm)
      ).bijective_mapπ₀.1.subsingleton
  exact (isWeakEquivalence_hoPullback_map_base (isWeakEquivalence_pathSpace_ev C 1)
    (h₁.trans (Category.id_comp q).symm) (h₁.trans (Category.id_comp q).symm)
    ).bijective_mapπ₀.2.subsingleton

/-- Two points of a homotopy fibre product with their ends in the same components are in one
component when the base has connected loops at their image. -/
theorem π₀_mk_eq_of_legs (a : A ⟶ C) (b : B ⟶ C) {v v' : (hoPullback a b) _⦋0⦌}
    (h₁ : SSet.π₀.mk ((hoPullback.fst a b).app _ v) =
      SSet.π₀.mk ((hoPullback.fst a b).app _ v'))
    (h₂ : SSet.π₀.mk ((hoPullback.snd a b).app _ v) =
      SSet.π₀.mk ((hoPullback.snd a b).app _ v'))
    (h : Subsingleton (SSet.π₀ (hoPullback
      ((SSet.const ((hoPullback.fst a b).app _ v') : Δ[0] ⟶ A) ≫ a)
      ((SSet.const ((hoPullback.fst a b).app _ v') : Δ[0] ⟶ A) ≫ a)))) :
    SSet.π₀.mk v = SSet.π₀.mk v' := by
  have := fibration_hoPullback_fst_snd a b
  let x := (hoPullback.fst a b).app _ v'
  let y := (hoPullback.snd a b).app _ v'
  obtain ⟨e₁⟩ := nonempty_edge_of_π₀_mk_eq A h₁
  obtain ⟨e₂⟩ := nonempty_edge_of_π₀_mk_eq B h₂
  let e : SSet.Edge ((lift (hoPullback.fst a b) (hoPullback.snd a b)).app _ v)
      ((x, y) : (A ⊗ B : SSet.{u}) _⦋0⦌) :=
    SSet.Edge.mk (X := A ⊗ B) (e₁.edge, e₂.edge) (Prod.ext e₁.src_eq e₂.src_eq)
      (Prod.ext e₁.tgt_eq e₂.tgt_eq)
  obtain ⟨w, hw, ⟨d⟩⟩ := SSet.exists_edge_over_of_fibration _ v e
  rw [SSet.π₀.sound d]
  -- both points lie over the ends `x` and `y`
  let px : Δ[0] ⟶ A := SSet.const x
  let py : Δ[0] ⟶ B := SSet.const y
  let φ : hoPullback (px ≫ a) (py ≫ b) ⟶ hoPullback a b :=
    hoPullback.map px py (𝟙 C) (Category.comp_id _) (Category.comp_id _)
  have hmem : ∀ u : (hoPullback a b) _⦋0⦌, (hoPullback.fst a b).app _ u = x →
      (hoPullback.snd a b).app _ u = y →
      ∃ s, φ.app _ s = u := fun u hx hy => by
    have hpx : SSet.const u ≫ hoPullback.fst a b = px := by rw [SSet.const_comp, hx]
    have hpy : SSet.const u ≫ hoPullback.snd a b = py := by rw [SSet.const_comp, hy]
    let s : Δ[0] ⟶ hoPullback (px ≫ a) (py ≫ b) :=
      hoPullback.mk (𝟙 _) (𝟙 _) (SSet.const u ≫ hoPullback.path a b)
        (by rw [Category.assoc, ← hoPullback.condition₀, reassoc_of% hpx, Category.id_comp])
        (by rw [Category.assoc, ← hoPullback.condition₁, reassoc_of% hpy, Category.id_comp])
    refine ⟨SSet.yonedaEquiv s, ?_⟩
    rw [← SSet.yonedaEquiv_comp, show s ≫ φ = SSet.const u from ?_, SSet.yonedaEquiv_const]
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp [s, φ, hpx]
    · simp [s, φ, hpy]
    · simp [s, φ]
  obtain ⟨s, hs⟩ := hmem w (congrArg Prod.fst hw) (congrArg Prod.snd hw)
  obtain ⟨s', hs'⟩ := hmem v' rfl rfl
  have := subsingleton_π₀_hoPullback_points (q := py ≫ b) h
  rw [← hs, ← hs', ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk]
  exact congrArg _ (Subsingleton.elim _ _)

/-- Two points of a homotopy fibre product whose first map has a section are in one component
when their first ends lie in that of a value of the section over the connected second factor. -/
theorem π₀_mk_eq_of_section [Subsingleton (SSet.π₀ B)] {a : A ⟶ C} {b : B ⟶ C} (σ : C ⟶ A)
    (hσ : σ ≫ a = 𝟙 C) {v v' : (hoPullback a b) _⦋0⦌} (t : B _⦋0⦌)
    (h : SSet.π₀.mk ((hoPullback.fst a b).app _ v) = SSet.π₀.mk ((b ≫ σ).app _ t))
    (h' : SSet.π₀.mk ((hoPullback.fst a b).app _ v') = SSet.π₀.mk ((b ≫ σ).app _ t)) :
    SSet.π₀.mk v = SSet.π₀.mk v' := by
  have := (isWeakEquivalence_hoPullback_lift_of_fibration_fst
    (IsPullback.of_vert_isIso ⟨(Category.comp_id b).trans (Category.id_comp b).symm⟩ :
      IsPullback b (𝟙 B) (𝟙 C) b)).bijective_mapπ₀.2.subsingleton
  have := fibration_hoPullback_fst a b
  -- the points over the value of the section come from the connected product with the identity
  let P : hoPullback (𝟙 C) b ⟶ hoPullback a b := hoPullback.map σ (𝟙 B) (𝟙 C)
    ((Category.comp_id _).trans hσ.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
  suffices key : ∀ v : (hoPullback a b) _⦋0⦌,
      SSet.π₀.mk ((hoPullback.fst a b).app _ v) = SSet.π₀.mk ((b ≫ σ).app _ t) →
      ∃ z, SSet.π₀.mk v = SSet.mapπ₀ P z by
    obtain ⟨z, hz⟩ := key v h
    obtain ⟨z', hz'⟩ := key v' h'
    rw [hz, hz']
    exact congrArg _ (Subsingleton.elim _ _)
  intro v hv
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq A hv
  obtain ⟨w, hw, ⟨d⟩⟩ := SSet.exists_edge_over_of_fibration _ v e
  let W : Δ[0] ⟶ hoPullback a b := SSet.const w
  have hW : W ≫ hoPullback.fst a b = SSet.const t ≫ b ≫ σ := by
    rw [SSet.const_comp, SSet.const_comp, hw]
  let z : Δ[0] ⟶ hoPullback (𝟙 C) b := hoPullback.mk (SSet.const t ≫ b)
    (W ≫ hoPullback.snd a b) (W ≫ hoPullback.path a b)
    (by simp only [Category.assoc, ← hoPullback.condition₀, reassoc_of% hW, hσ])
    (by simp only [Category.assoc, hoPullback.condition₁])
  refine ⟨SSet.π₀.mk (SSet.yonedaEquiv z), ?_⟩
  rw [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, SSet.π₀.sound d,
    show z ≫ P = W from hoPullback.hom_ext (by simp [z, P, hW]) (by simp [z, P])
      (by simp [z, P]), SSet.yonedaEquiv_const]

/-- A homotopy fibre product over a Kan complex with connected loops at the images of the first
connected factor is connected when all its points have one component in the second factor. -/
theorem subsingleton_π₀_hoPullback_of_snd [Subsingleton (SSet.π₀ A)] (a : A ⟶ C) (b : B ⟶ C)
    (hb : ∀ v v' : (hoPullback a b) _⦋0⦌, SSet.π₀.mk ((hoPullback.snd a b).app _ v) =
      SSet.π₀.mk ((hoPullback.snd a b).app _ v'))
    (h : ∀ z : Δ[0] ⟶ A, Subsingleton (SSet.π₀ (hoPullback (z ≫ a) (z ≫ a)))) :
    Subsingleton (SSet.π₀ (hoPullback a b)) := by
  refine ⟨fun z z' => ?_⟩
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective z
  obtain ⟨v', rfl⟩ := SSet.π₀.mk_surjective z'
  exact π₀_mk_eq_of_legs a b (Subsingleton.elim _ _) (hb v v') (h _)

/-- **Connected fibre products.** The homotopy fibre product of connected Kan complexes over one
with connected loops at the images of the first is connected. -/
theorem subsingleton_π₀_hoPullback [Subsingleton (SSet.π₀ A)] [Subsingleton (SSet.π₀ B)]
    (a : A ⟶ C) (b : B ⟶ C)
    (h : ∀ z : Δ[0] ⟶ A, Subsingleton (SSet.π₀ (hoPullback (z ≫ a) (z ≫ a)))) :
    Subsingleton (SSet.π₀ (hoPullback a b)) :=
  subsingleton_π₀_hoPullback_of_snd a b (fun _ _ => Subsingleton.elim _ _) h

/-- **Two points of a rigidified fibre product.** Let `C` map to `G` and let `s` be a map to `G`.
Two points of the fibre product of `A` and `B` over `C`, taken with `s` over `G` through `A`, are
in one component when their ends lie in sets over which the homotopy fibre products of `A` and of
`B` with `s` have one component and that of `C` has connected loops at the images of those of the
first. -/
theorem π₀_mk_eq_of_rigidified_legs {G S : SSet.{u}} [SSet.KanComplex G]
    [SSet.KanComplex S] (a : A ⟶ C) (b : B ⟶ C) (e : C ⟶ G) (s : S ⟶ G) (SA : Set (A _⦋0⦌))
    (SB : Set (B _⦋0⦌))
    (hA : ∀ v v' : (hoPullback (a ≫ e) s) _⦋0⦌, (hoPullback.fst _ _).app _ v ∈ SA →
      (hoPullback.fst _ _).app _ v' ∈ SA → SSet.π₀.mk v = SSet.π₀.mk v')
    (hB : ∀ v v' : (hoPullback (b ≫ e) s) _⦋0⦌, (hoPullback.fst _ _).app _ v ∈ SB →
      (hoPullback.fst _ _).app _ v' ∈ SB → SSet.π₀.mk v = SSet.π₀.mk v')
    (h : ∀ z : Δ[0] ⟶ hoPullback (a ≫ e) s,
      SSet.yonedaEquiv (z ≫ hoPullback.fst _ _) ∈ SA → Subsingleton (SSet.π₀ (hoPullback
      (z ≫ hoPullback.map (f := a ≫ e) (g := s) (f' := e) (g' := s) a (𝟙 S) (𝟙 G)
        (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm))
      (z ≫ hoPullback.map (f := a ≫ e) (g := s) (f' := e) (g' := s) a (𝟙 S) (𝟙 G)
        (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)))))
    {w w' : (hoPullback (hoPullback.fst a b ≫ a ≫ e) s) _⦋0⦌}
    (hw : (hoPullback.fst _ _ ≫ hoPullback.fst a b).app _ w ∈ SA ∧
      (hoPullback.fst _ _ ≫ hoPullback.snd a b).app _ w ∈ SB)
    (hw' : (hoPullback.fst _ _ ≫ hoPullback.fst a b).app _ w' ∈ SA ∧
      (hoPullback.fst _ _ ≫ hoPullback.snd a b).app _ w' ∈ SB) :
    SSet.π₀.mk w = SSet.π₀.mk w' := by
  have := kanComplex_hoPullback (a ≫ e) s
  have := kanComplex_hoPullback (b ≫ e) s
  have := kanComplex_hoPullback e s
  let α : hoPullback (a ≫ e) s ⟶ hoPullback e s := hoPullback.map a (𝟙 S) (𝟙 G)
    (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)
  let β : hoPullback (b ≫ e) s ⟶ hoPullback e s := hoPullback.map b (𝟙 S) (𝟙 G)
    (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)
  let q := hoPullback.fst e s
  have hq : SSet.leftFibrations q := by
    have := fibration_hoPullback_fst e s
    exact leftFibrations_of_fibration q
  let u : hoPullback α β ⟶ hoPullback a b := hoPullback.map (hoPullback.fst _ _)
    (hoPullback.fst _ _) q (hoPullback.map_fst _ _ _ _ _) (hoPullback.map_fst _ _ _ _ _)
  let Φ : hoPullback α β ⟶ hoPullback (hoPullback.fst a b ≫ a ≫ e) s :=
    hoPullback.mk u (hoPullback.fst α β ≫ hoPullback.snd _ _)
      (hoPullback.fst α β ≫ hoPullback.path _ _)
      (by simp only [u, Category.assoc, hoPullback.map_fst_assoc, hoPullback.condition₀])
      (by simp only [Category.assoc, hoPullback.condition₁])
  suffices hsurj : ∀ w : (hoPullback (hoPullback.fst a b ≫ a ≫ e) s) _⦋0⦌,
      ∃ v, Φ.app _ v = w by
    have hmem : ∀ v : (hoPullback α β) _⦋0⦌,
        ((hoPullback.fst _ _ ≫ hoPullback.fst a b).app _ (Φ.app _ v) ∈ SA ∧
          (hoPullback.fst _ _ ≫ hoPullback.snd a b).app _ (Φ.app _ v) ∈ SB) →
        (hoPullback.fst α β ≫ hoPullback.fst _ _).app _ v ∈ SA ∧
          (hoPullback.snd α β ≫ hoPullback.fst _ _).app _ v ∈ SB := fun v hv => by
      have h₁ : Φ ≫ hoPullback.fst _ _ ≫ hoPullback.fst a b =
          hoPullback.fst α β ≫ hoPullback.fst _ _ := by simp [Φ, u]
      have h₂ : Φ ≫ hoPullback.fst _ _ ≫ hoPullback.snd a b =
          hoPullback.snd α β ≫ hoPullback.fst _ _ := by simp [Φ, u]
      rw [← h₁, ← h₂]
      exact hv
    obtain ⟨v, rfl⟩ := hsurj w
    obtain ⟨v', rfl⟩ := hsurj w'
    have hv := hmem v hw
    have hv' := hmem v' hw'
    rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk]
    refine congrArg _ (π₀_mk_eq_of_legs α β (hA _ _ hv.1 hv'.1)
      (hB _ _ hv.2 hv'.2) (h _ ?_))
    rw [SSet.const_comp, SSet.yonedaEquiv_const]
    exact hv'.1
  clear hw hw' w w'
  intro w
  let W : Δ[0] ⟶ hoPullback (hoPullback.fst a b ≫ a ≫ e) s := SSet.const w
  let x := W ≫ hoPullback.fst _ _ ≫ hoPullback.fst a b
  let y := W ≫ hoPullback.fst _ _ ≫ hoPullback.snd a b
  let p := W ≫ hoPullback.fst _ _ ≫ hoPullback.path a b
  let x' : Δ[0] ⟶ hoPullback (a ≫ e) s := hoPullback.mk x
    (W ≫ hoPullback.snd _ _) (W ≫ hoPullback.path _ _)
    (by simp only [x, Category.assoc, hoPullback.condition₀])
    (by simp only [Category.assoc, hoPullback.condition₁])
  obtain ⟨γ, hγ⟩ := pathSpace.exists_ofHom_eq p
  have hγ₀ : intervalVertex 0 ≫ γ = x ≫ a := by
    rw [← pathSpace.ofHom_ev, hγ]
    simp only [p, x, Category.assoc, hoPullback.condition₀]
  have hγ₁ : intervalVertex 1 ≫ γ = y ≫ b := by
    rw [← pathSpace.ofHom_ev, hγ]
    simp only [p, y, Category.assoc, hoPullback.condition₁]
  -- the path lifts from the point over its start
  obtain ⟨L, hL, hL₀⟩ := hq.exists_homotopy_lift₀ (snd Δ[0] Δ[1] ≫ γ) (x' ≫ α) (by
    rw [← Category.assoc SSet.ι₀, SSet.ι₀_snd, Category.assoc]
    simp only [α, q, x', hoPullback.map_fst, hoPullback.mk_fst_assoc]
    exact hγ₀.symm)
  let L₁ : Δ[1] ⟶ hoPullback e s := lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ L
  have hι : ∀ i : Fin 2, intervalVertex i ≫
      lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (𝟙 _) =
      lift (𝟙 _) (intervalVertex i) := fun i =>
    CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  have hL₁q : L₁ ≫ q = γ := by
    rw [Category.assoc, hL, lift_snd_assoc, Category.id_comp]
  have hL₁₀ : intervalVertex 0 ≫ L₁ = x' ≫ α := by
    rw [← hL₀, ← Category.assoc, hι]
    rfl
  let c := intervalVertex 1 ≫ L₁
  let y' : Δ[0] ⟶ hoPullback (b ≫ e) s := hoPullback.mk y
    (c ≫ hoPullback.snd _ _) (c ≫ hoPullback.path _ _)
    (by
      simp only [c, Category.assoc]
      rw [← hoPullback.condition₀]
      rw [show L₁ ≫ hoPullback.fst e s ≫ e = γ ≫ e from (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ e) hL₁q), reassoc_of% hγ₁])
    (by simp only [Category.assoc, hoPullback.condition₁])
  have hy' : y' ≫ β = c := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp only [y', β, Category.assoc, hoPullback.map_fst, hoPullback.mk_fst_assoc]
      rw [← hγ₁]
      exact (congrArg (intervalVertex 1 ≫ ·) hL₁q).symm.trans (Category.assoc _ _ _).symm
    · simp [y', β]
    · simp [y', β]
  let v : Δ[0] ⟶ hoPullback α β := hoPullback.mk x' y' (pathSpace.ofHom L₁)
    ((pathSpace.ofHom_ev _ _).trans hL₁₀).symm ((pathSpace.ofHom_ev _ _).trans hy'.symm).symm
  refine ⟨SSet.yonedaEquiv v, ?_⟩
  rw [← SSet.yonedaEquiv_comp, show v ≫ Φ = W from ?_, SSet.yonedaEquiv_const]
  refine hoPullback.hom_ext (hoPullback.hom_ext ?_ ?_ ?_) ?_ ?_
  · simp [v, Φ, u, x', x]
  · simp [v, Φ, u, y', y]
  · simp only [v, Φ, u, Category.assoc, hoPullback.mk_fst_assoc, hoPullback.map_path,
      hoPullback.mk_path_assoc]
    rw [pathSpace.ofHom, ← MonoidalClosed.curry_natural_right, Category.assoc, hL₁q]
    exact hγ
  · simp [v, Φ, x']
  · simp [v, Φ, x']


/-- **Connected rigidified fibre products.** Let `C` map to `G` and let `s` be a map to `G`. The
fibre product of `A` and `B` over `C`, taken with `s` over `G` through `A`, is connected when its
points have their ends in sets over which the homotopy fibre products of `A` and of `B` with `s`
have one component and that of `C` has connected loops at the images of those of the first. -/
theorem subsingleton_π₀_hoPullback_fst_comp {G S : SSet.{u}} [SSet.KanComplex G]
    [SSet.KanComplex S] (a : A ⟶ C) (b : B ⟶ C) (e : C ⟶ G) (s : S ⟶ G) (SA : Set (A _⦋0⦌))
    (SB : Set (B _⦋0⦌))
    (hA : ∀ v v' : (hoPullback (a ≫ e) s) _⦋0⦌, (hoPullback.fst _ _).app _ v ∈ SA →
      (hoPullback.fst _ _).app _ v' ∈ SA → SSet.π₀.mk v = SSet.π₀.mk v')
    (hB : ∀ v v' : (hoPullback (b ≫ e) s) _⦋0⦌, (hoPullback.fst _ _).app _ v ∈ SB →
      (hoPullback.fst _ _).app _ v' ∈ SB → SSet.π₀.mk v = SSet.π₀.mk v')
    (hw : ∀ w : (hoPullback (hoPullback.fst a b ≫ a ≫ e) s) _⦋0⦌,
      (hoPullback.fst _ _ ≫ hoPullback.fst a b).app _ w ∈ SA ∧
        (hoPullback.fst _ _ ≫ hoPullback.snd a b).app _ w ∈ SB)
    (h : ∀ z : Δ[0] ⟶ hoPullback (a ≫ e) s,
      SSet.yonedaEquiv (z ≫ hoPullback.fst _ _) ∈ SA → Subsingleton (SSet.π₀ (hoPullback
      (z ≫ hoPullback.map (f := a ≫ e) (g := s) (f' := e) (g' := s) a (𝟙 S) (𝟙 G)
        (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm))
      (z ≫ hoPullback.map (f := a ≫ e) (g := s) (f' := e) (g' := s) a (𝟙 S) (𝟙 G)
        (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm))))) :
    Subsingleton (SSet.π₀ (hoPullback (hoPullback.fst a b ≫ a ≫ e) s)) := by
  refine ⟨fun z z' => ?_⟩
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective z
  obtain ⟨w', rfl⟩ := SSet.π₀.mk_surjective z'
  exact π₀_mk_eq_of_rigidified_legs a b e s SA SB hA hB h (hw w) (hw w')

end HigherCat

end
