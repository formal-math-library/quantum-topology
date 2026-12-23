import Canon.Lemmas.InfinityCat.FreeSections.DiscreteRim
import Canon.Lemmas.InfinityCat.HomotopyIndexFibre

/-!
# Colimit cones over a category with no arrows but identities

A colimit cone over `p : X ⟶ N(D)` on a thin category all of whose arrows are loops is a sum in
the homotopy category of `X` relative to `D`: families of arrows out of its objects over the legs
of the base factor uniquely through the legs by an arrow over the identity.

## Main results

* `InfinityCat.FreeSections.existsUnique_leg_comp`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.FreeSections

open NerveCone

variable {K D : Type u} [Category.{0} K] [Category.{0} D] {X : SSet.{u}} {p : X ⟶ nerve D}

/-- An edge whose class lifts an arrow lies over the edge of that arrow. -/
theorem app_edge_of_isHomLift {a b : X _⦋0⦌} (e : Edge a b) {R S : D} (f : R ⟶ S)
    [(indexFunctor p).IsHomLift f (HomotopyCategory.homMk e.toTruncated)] :
    p.app _ e.edge = ComposableArrows.mk₁ f :=
  (mk₁_arrowBelow p e).symm.trans
    ((congrArg ComposableArrows.mk₁ (indexFunctor_map p e).symm).trans
      (congrArg ComposableArrows.arrowEquiv.symm (arrowMk_eq_of_isHomLift (indexFunctor p) f
        (HomotopyCategory.homMk e.toTruncated))))

/-- The last vertices are sent to `0`. -/
abbrev toLast (K : Type u) [Category.{0} K] (n : ℕ) : Join K (Fin (n + 1)) ⥤ Join K (Fin 1) :=
  Join.mapPair (𝟭 K) ((CategoryTheory.Functor.const _).obj 0)

variable [Quiver.IsThin K]

/-- The arrows of `K ⋆ [n]` are unique. -/
theorem subsingleton_joinHom {n : ℕ} (a b : Join K (Fin (n + 1))) : Subsingleton (a ⟶ b) :=
  ⟨fun f g => by
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg ULift.up (Subsingleton.elim f.down g.down)
    · exact Subsingleton.elim (α := PUnit) f g
    · exact (Join.false_of_right_to_left f).elim
    · exact congrArg ULift.up (Subsingleton.elim f.down g.down)⟩

/-- Chains with the same objects are equal. -/
theorem chain_ext {n : ℕ} {d : ℕ} {x y : ComposableArrows (Join K (Fin (n + 1))) d}
    (h : ∀ i, x.obj i = y.obj i) : x = y :=
  CategoryTheory.Functor.ext h fun _ _ _ => (subsingleton_joinHom _ _).elim _ _

/-- The cone at the vertex `0` is the edge from `0` to the first vertex of the cone. -/
theorem coneSimplex_inclZero (k : K) :
    coneSimplex k 0 ≫ nerveMap (inclZero K 1) = stdSimplex.δ 2 ≫ coneSimplex k 1 :=
  SSet.yonedaEquiv.injective (chain_ext fun i => by fin_cases i <;> rfl)

/-- The cone at the vertex `0` in a triangle of vertices. -/
theorem coneSimplex_inclZero_two (k : K) :
    coneSimplex k 0 ≫ nerveMap (inclZero K 2) =
      stdSimplex.δ 2 ≫ stdSimplex.δ 3 ≫ coneSimplex k 2 :=
  SSet.yonedaEquiv.injective (chain_ext fun i => by fin_cases i <;> rfl)

/-- The chain of a cone on one vertex is its edge. -/
theorem coneFunctor_zero (k : K) :
    coneFunctor k 0 = ComposableArrows.mk₁ (Join.edge k (0 : Fin 1)) :=
  chain_ext fun i => by fin_cases i <;> rfl

/-- An edge of a cone out of `k`, moved to the last vertex, is the leg. -/
theorem mk₁_toLast_left (γ : Join K (Fin 1) ⥤ D) (k : K) {n : ℕ}
    (s : ComposableArrows (Fin (n + 2)) 1) (h₀ : s.obj 0 = 0) (h₁ : s.obj 1 ≠ 0) :
    s ⋙ coneFunctor k n ⋙ toLast K n ⋙ γ =
      ComposableArrows.mk₁ (γ.map (Join.edge k (0 : Fin 1))) := by
  have e : (s ⋙ coneFunctor k n ⋙ toLast K n :) =
      ComposableArrows.mk₁ (Join.edge k (0 : Fin 1)) := chain_ext fun i => by
    obtain ⟨l, hl⟩ := Fin.exists_succ_eq.2 h₁
    fin_cases i
    · exact (congrArg (toLast K n).obj (congrArg (coneFunctor k n).obj h₀))
    · exact (congrArg (toLast K n).obj (congrArg (coneFunctor k n).obj hl.symm)).trans rfl
  exact (congrArg (fun z : ComposableArrows (Join K (Fin 1)) 1 => z ⋙ γ) e).trans
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- An edge of a cone between last vertices, moved to the last vertex, is the identity. -/
theorem mk₁_toLast_right (γ : Join K (Fin 1) ⥤ D) (k : K) {n : ℕ}
    (s : ComposableArrows (Fin (n + 2)) 1) (h₀ : s.obj 0 ≠ 0) (h₁ : s.obj 1 ≠ 0) :
    s ⋙ coneFunctor k n ⋙ toLast K n ⋙ γ =
      ComposableArrows.mk₁ (𝟙 (γ.obj (Join.right 0))) := by
  have e : (s ⋙ coneFunctor k n ⋙ toLast K n :) =
      ComposableArrows.mk₁ (𝟙 (Join.right (0 : Fin 1))) := chain_ext fun i => by
    obtain ⟨l, hl⟩ := Fin.exists_succ_eq.2 h₀
    obtain ⟨l', hl'⟩ := Fin.exists_succ_eq.2 h₁
    fin_cases i
    · exact (congrArg (toLast K n).obj (congrArg (coneFunctor k n).obj hl.symm)).trans rfl
    · exact (congrArg (toLast K n).obj (congrArg (coneFunctor k n).obj hl'.symm)).trans rfl
  exact (congrArg (fun z : ComposableArrows (Join K (Fin 1)) 1 => z ⋙ γ) e).trans
    (ComposableArrows.ext₁ rfl rfl
      ((γ.map_id _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm))

variable [Nonempty K] (hK : ∀ {k k' : K}, (k ⟶ k') → k = k')
  {F : nerve (Join K (Fin 1)) ⟶ X} (hF : IsColimitOver p F)
  (γ : Join K (Fin 1) ⥤ D) (hFp : F ≫ p = nerveMap γ)

include hFp in
omit [Quiver.IsThin K] [Nonempty K] in
/-- The leg of the cone lies over the leg of the base. -/
theorem app_leg (k : K) : p.app _ ((nerve.edgeMk (Join.edge k (0 : Fin 1))).map F).edge =
    ComposableArrows.mk₁ (γ.map (Join.edge k (0 : Fin 1))) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hFp (op ⦋1⦌))
    (nerve.edgeMk (Join.edge k (0 : Fin 1))).edge).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable [InnerFibration p] {z : X _⦋0⦌}
  (ψ : ∀ k : K, HomotopyCategory.mk (V := (truncation 2).obj X)
    (F.app (op ⦋0⦌) (nerveEquiv.symm (Join.left (D := Fin 1) k))) ⟶ HomotopyCategory.mk z)
  (hψ : ∀ k, (indexFunctor p).IsHomLift (γ.map (Join.edge k (0 : Fin 1))) (ψ k))

include hK hF hFp hψ in
/-- A family over the legs factors through them. -/
theorem exists_leg_comp :
    ∃ r : HomotopyCategory.mk (F.app (op ⦋0⦌) (nerveEquiv.symm (Join.right (C := K) (0 : Fin 1)))) ⟶
        HomotopyCategory.mk z,
      (indexFunctor p).IsHomLift (𝟙 (γ.obj (Join.right 0))) r ∧ ∀ k,
        HomotopyCategory.homMk ((nerve.edgeMk (Join.edge k (0 : Fin 1))).map F).toTruncated ≫ r =
          ψ k := by
  have := quasicategory_of_innerFibration p
  choose e he using fun k => TwoCells.exists_homMk_eq (ψ k)
  have hep : ∀ k, p.app _ (e k).edge = ComposableArrows.mk₁ (γ.map (Join.edge k (0 : Fin 1))) :=
    fun k => @app_edge_of_isHomLift _ _ _ _ _ _ (e k) _ _ _ (he k ▸ hψ k)
  let leg : ∀ k : K, Edge (F.app (op ⦋0⦌) (nerveEquiv.symm (Join.left (D := Fin 1) k)))
      (F.app (op ⦋0⦌) (nerveEquiv.symm (Join.right (C := K) (0 : Fin 1)))) :=
    fun k => (nerve.edgeMk (Join.edge k (0 : Fin 1))).map F
  let f : ∀ (_ : K) (j : Fin 3) (_ : j ≠ 0), (Δ[1] : SSet.{u}) ⟶ X := fun k j _ =>
    if j = 1 then SSet.yonedaEquiv.symm (e k).edge else SSet.yonedaEquiv.symm (leg k).edge
  have hf : ∀ k, horn.IsCompatible (f k) := fun k => by
    rw [horn.isCompatible_iff]
    intro a b ha hb hab
    obtain rfl : a = 1 := by fin_cases a <;> fin_cases b <;> simp_all
    obtain rfl : b = 2 := by fin_cases b <;> simp_all
    refine SSet.yonedaEquiv.injective ?_
    simp only [f, if_true, show (2 : Fin 3) ≠ 1 by decide, if_false,
      stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
    exact (e k).src_eq.trans (leg k).src_eq.symm
  obtain ⟨φ, hφ⟩ := exists_rim_desc hK (r := 0) (fun k => (hf k).desc) fun k k' j hj => by
    rw [(hf k).ι_desc, (hf k').ι_desc]
    refine SSet.yonedaEquiv.injective ?_
    by_cases h : j = 1
    · simp only [f, if_pos h, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
      exact (e k).tgt_eq.trans (e k').tgt_eq.symm
    · simp only [f, if_neg h, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
      exact (leg k).tgt_eq.trans (leg k').tgt_eq.symm
  let w : nerve (Join K (Fin 2)) ⟶ nerve D := nerveMap (toLast K 1 ⋙ γ)
  have hφp : φ ≫ p = (rim K 1).ι ≫ w := rim_hom_ext hK fun k => horn.hom_ext' fun j hj => by
    rw [reassoc_of% hφ k, horn.IsCompatible.ι_desc_assoc, reassoc_of% rimPart_ι,
      horn.ι_ι_assoc]
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      (Eq.trans ?_ (mk₁_toLast_left γ k (SimplexCategory.toCat.map (SimplexCategory.δ j)).toFunctor
        (Fin.succAbove_ne_zero_zero hj) (by
          fin_cases j
          · exact absurd rfl hj
          · decide
          · decide)).symm))
    by_cases h : j = 1
    · simp only [f, if_pos h, Equiv.apply_symm_apply]
      exact hep k
    · simp only [f, if_neg h, Equiv.apply_symm_apply]
      exact app_leg γ hFp k
  obtain ⟨G, hG, hGw⟩ := hF 0 φ w hφp (join_hom_ext hK fun k => by
    have h : coneSimplex k 0 ≫ toRim 0 = horn.ι 0 2 (by decide) ≫ rimPart k 1 := by
      rw [← cancel_mono (rim K 1).ι, Category.assoc, Category.assoc, rimPart_ι, horn.ι_ι_assoc]
      exact coneSimplex_inclZero k
    rw [reassoc_of% h, hφ, horn.IsCompatible.ι_desc]
    refine SSet.yonedaEquiv.injective ?_
    simp only [f, show (2 : Fin 3) ≠ 1 by decide, if_false, Equiv.apply_symm_apply]
    exact ((SSet.yonedaEquiv_comp _ _).trans (congrArg (F.app _)
      ((Equiv.apply_symm_apply _ _).trans (coneFunctor_zero k)))).symm)
  -- the triangles
  let σ : K → X _⦋2⦌ := fun k => SSet.yonedaEquiv (coneSimplex k 1 ≫ G)
  have hσ : ∀ k j (hj : j ≠ 0), X.δ j (σ k) = SSet.yonedaEquiv (f k j hj) := fun k j hj => by
    refine (yonedaEquiv_δ_comp j _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    rw [← (hf k).ι_desc j hj, ← hφ k, ← horn.ι_ι_assoc 0 j hj, ← reassoc_of% rimPart_ι, hG]
  have hσ₂ : ∀ k, X.δ 2 (σ k) = (leg k).edge := fun k =>
    (hσ k 2 (by decide)).trans (by simp [f])
  have hσ₁ : ∀ k, X.δ 1 (σ k) = (e k).edge := fun k =>
    (hσ k 1 (by decide)).trans (by simp [f])
  have hσ₀ : ∀ k k', X.δ 0 (σ k) = X.δ 0 (σ k') := fun k k' => by
    refine (yonedaEquiv_δ_comp 0 _).symm.trans (Eq.trans ?_ (yonedaEquiv_δ_comp 0 _))
    refine congrArg SSet.yonedaEquiv ?_
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ G) (SSet.yonedaEquiv.injective (chain_ext fun i => ?_))
    fin_cases i <;> rfl
  obtain ⟨k₀⟩ := ‹Nonempty K›
  let r : Edge (F.app (op ⦋0⦌) (nerveEquiv.symm (Join.right (C := K) (0 : Fin 1)))) z :=
    Edge.mk (X.δ 0 (σ k₀))
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) (σ k₀)).symm.trans
        ((congrArg (X.δ 0) (hσ₂ k₀)).trans (leg k₀).tgt_eq))
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl (σ k₀)).symm.trans
        ((congrArg (X.δ 0) (hσ₁ k₀)).trans (e k₀).tgt_eq))
  refine ⟨HomotopyCategory.homMk r.toTruncated, isHomLift_homMk p r _ ?_, fun k => ?_⟩
  · change p.app _ (X.δ 0 (σ k₀)) = _
    refine (congrArg (p.app _) (yonedaEquiv_δ_comp 0 _).symm).trans
      ((SSet.yonedaEquiv_comp _ p).symm.trans ?_)
    rw [Category.assoc, Category.assoc, hGw]
    exact mk₁_toLast_right γ k₀ (SimplexCategory.toCat.map (SimplexCategory.δ 0)).toFunctor
      (by decide) (by decide)
  · exact ((HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (σ k) (hσ₂ k)
      (hσ₀ k k₀) (hσ₁ k) : Edge.CompStruct (leg k) r (e k)).toTruncated)).trans (he k)

include hK hF hFp hψ in
/-- **A colimit cone on a category with no arrows but identities is a sum relative to the base.** -/
theorem existsUnique_leg_comp :
    ∃! r : HomotopyCategory.mk (F.app (op ⦋0⦌) (nerveEquiv.symm (Join.right (C := K) (0 : Fin 1)))) ⟶
        HomotopyCategory.mk z,
      (indexFunctor p).IsHomLift (𝟙 (γ.obj (Join.right 0))) r ∧ ∀ k,
        HomotopyCategory.homMk ((nerve.edgeMk (Join.edge k (0 : Fin 1))).map F).toTruncated ≫ r =
          ψ k := by
  refine existsUnique_of_exists_of_unique (exists_leg_comp hK hF γ hFp ψ hψ)
    fun r r' ⟨hr, hrψ⟩ ⟨hr', hr'ψ⟩ => ?_
  have := quasicategory_of_innerFibration p
  obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq r
  obtain ⟨a', rfl⟩ := TwoCells.exists_homMk_eq r'
  have ha := app_edge_of_isHomLift (p := p) a (𝟙 (γ.obj (Join.right 0)))
  have ha' := app_edge_of_isHomLift (p := p) a' (𝟙 (γ.obj (Join.right 0)))
  choose e he using fun k => TwoCells.exists_homMk_eq (ψ k)
  have hep : ∀ k, p.app _ (e k).edge = ComposableArrows.mk₁ (γ.map (Join.edge k (0 : Fin 1))) :=
    fun k => @app_edge_of_isHomLift _ _ _ _ _ _ (e k) _ _ _ (he k ▸ hψ k)
  let leg : ∀ k : K, Edge (F.app (op ⦋0⦌) (nerveEquiv.symm (Join.left (D := Fin 1) k)))
      (F.app (op ⦋0⦌) (nerveEquiv.symm (Join.right (C := K) (0 : Fin 1)))) :=
    fun k => (nerve.edgeMk (Join.edge k (0 : Fin 1))).map F
  choose t₃ _ using fun k => (⟨((TwoCells.nonempty_compStruct_iff (leg k) a (e k)).2
    ((hrψ k).trans (he k).symm)).some, trivial⟩ : ∃ _ : Edge.CompStruct (leg k) a (e k), True)
  choose t₂ _ using fun k => (⟨((TwoCells.nonempty_compStruct_iff (leg k) a' (e k)).2
    ((hr'ψ k).trans (he k).symm)).some, trivial⟩ : ∃ _ : Edge.CompStruct (leg k) a' (e k), True)
  choose t₁ _ using fun k => (⟨((TwoCells.nonempty_compStruct_iff (e k) (Edge.id z) (e k)).2
    ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _))).some, trivial⟩ :
      ∃ _ : Edge.CompStruct (e k) (Edge.id z) (e k), True)
  let f : ∀ (_ : K) (j : Fin 4) (_ : j ≠ 0), (Δ[2] : SSet.{u}) ⟶ X := fun k j _ =>
    SSet.yonedaEquiv.symm
      (if j = 1 then (t₁ k).simplex else if j = 2 then (t₂ k).simplex else (t₃ k).simplex)
  have hf : ∀ k, horn.IsCompatible (f k) := fun k => by
    rw [horn.isCompatible_iff]
    intro i j hi hj hij
    refine SSet.yonedaEquiv.injective ?_
    simp only [f, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hi
      | exact absurd hij (by decide)
      | skip
    · exact (t₁ k).d₁.trans (t₂ k).d₁.symm
    · exact (t₁ k).d₂.trans (t₃ k).d₁.symm
    · exact (t₂ k).d₂.trans (t₃ k).d₂.symm
  obtain ⟨φ, hφ⟩ := exists_rim_desc hK (r := 1) (fun k => (hf k).desc) fun k k' j hj => by
    rw [(hf k).ι_desc, (hf k').ι_desc]
    refine SSet.yonedaEquiv.injective ?_
    simp only [f, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
    fin_cases j
    · exact absurd rfl hj
    · exact (t₁ k).d₀.trans (t₁ k').d₀.symm
    · exact (t₂ k).d₀.trans (t₂ k').d₀.symm
    · exact (t₃ k).d₀.trans (t₃ k').d₀.symm
  let w : nerve (Join K (Fin 3)) ⟶ nerve D := nerveMap (toLast K 2 ⋙ γ)
  have hid : p.app _ (Edge.id z).edge = ComposableArrows.mk₁ (𝟙 (γ.obj (Join.right 0))) := by
    have hz : p.app _ z = nerveEquiv.symm (γ.obj (Join.right 0)) := by
      rw [← a.tgt_eq, δ_naturality_apply, ha]
      exact ComposableArrows.ext₀ rfl
    refine (σ_naturality_apply p 0 z).trans ?_
    rw [hz]
    exact (nerve.σ₀_mk₀_eq _).trans rfl
  have hφp : φ ≫ p = (rim K 2).ι ≫ w := rim_hom_ext hK fun k => horn.hom_ext' fun j hj => by
    rw [reassoc_of% hφ k, horn.IsCompatible.ι_desc_assoc, reassoc_of% rimPart_ι,
      horn.ι_ι_assoc]
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    simp only [f, Equiv.apply_symm_apply]
    refine nerve_ext_two ?_ ?_ <;> rw [← δ_naturality_apply]
    all_goals fin_cases j
    all_goals first
      | exact absurd rfl hj
      | skip
    · refine ((congrArg (p.app _) (t₁ k).d₂).trans (hep k)).trans
        (mk₁_toLast_left γ k (SimplexCategory.toCat.map
          (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4))).toFunctor rfl ?_).symm
      decide
    · refine ((congrArg (p.app _) (t₂ k).d₂).trans (app_leg γ hFp k)).trans
        (mk₁_toLast_left γ k (SimplexCategory.toCat.map
          (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4))).toFunctor rfl ?_).symm
      decide
    · refine ((congrArg (p.app _) (t₃ k).d₂).trans (app_leg γ hFp k)).trans
        (mk₁_toLast_left γ k (SimplexCategory.toCat.map
          (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))).toFunctor rfl ?_).symm
      decide
    · refine ((congrArg (p.app _) (t₁ k).d₀).trans hid).trans
        (mk₁_toLast_right γ k (SimplexCategory.toCat.map
          (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4))).toFunctor ?_ ?_).symm
      all_goals decide
    · refine ((congrArg (p.app _) (t₂ k).d₀).trans ha').trans
        (mk₁_toLast_right γ k (SimplexCategory.toCat.map
          (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4))).toFunctor ?_ ?_).symm
      all_goals decide
    · refine ((congrArg (p.app _) (t₃ k).d₀).trans ha).trans
        (mk₁_toLast_right γ k (SimplexCategory.toCat.map
          (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))).toFunctor ?_ ?_).symm
      all_goals decide
  obtain ⟨G, hG, -⟩ := hF 1 φ w hφp (join_hom_ext hK fun k => by
    have h : coneSimplex k 0 ≫ toRim 1 =
        stdSimplex.δ 2 ≫ horn.ι 0 3 (by decide) ≫ rimPart k 2 := by
      rw [← cancel_mono (rim K 2).ι, Category.assoc, Category.assoc, Category.assoc, rimPart_ι,
        horn.ι_ι_assoc]
      exact coneSimplex_inclZero_two k
    rw [reassoc_of% h, hφ, horn.IsCompatible.ι_desc]
    refine SSet.yonedaEquiv.injective ?_
    simp only [f, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
    exact (t₃ k).d₂.trans ((SSet.yonedaEquiv_comp _ _).trans (congrArg (F.app _)
      ((Equiv.apply_symm_apply _ _).trans (coneFunctor_zero k)))).symm)
  obtain ⟨k⟩ := ‹Nonempty K›
  let τ : X _⦋3⦌ := SSet.yonedaEquiv (coneSimplex k 2 ≫ G)
  have hτ : ∀ j (hj : j ≠ 0), X.δ j τ = SSet.yonedaEquiv (f k j hj) := fun j hj => by
    refine (yonedaEquiv_δ_comp j _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    rw [← (hf k).ι_desc j hj, ← hφ k, ← horn.ι_ι_assoc 0 j hj, ← reassoc_of% rimPart_ι, hG]
  have hτ' : ∀ (j : Fin 3), X.δ j (X.δ 0 τ) =
      X.δ 0 (SSet.yonedaEquiv (f k j.succ (Fin.succ_ne_zero j))) := fun j =>
    (δ_comp_δ_apply (i := (0 : Fin 3)) (j := j) (Fin.zero_le j) τ).symm.trans
      (congrArg (X.δ 0) (hτ j.succ (Fin.succ_ne_zero j)))
  have T : Edge.CompStruct a (Edge.id z) a' := Edge.CompStruct.mk (X.δ 0 τ)
    ((hτ' 2).trans (by simp [f, (t₃ k).d₀]))
    ((hτ' 0).trans (by simp [f, (t₁ k).d₀]))
    ((hτ' 1).trans (by simp [f, (t₂ k).d₀]))
  exact ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _).symm)
    ).trans (HomotopyCategory.homMk_comp_homMk T.toTruncated)

omit ψ hψ in
include hK hF hFp in
/-- The same for edges with the values of the legs, at vertices equal to those of the cone. -/
theorem existsUnique_edge_comp {b : X _⦋0⦌}
    (hb : F.app (op ⦋0⦌) (nerveEquiv.symm (Join.right (C := K) (0 : Fin 1))) = b)
    {a : K → X _⦋0⦌}
    (ha : ∀ k, F.app (op ⦋0⦌) (nerveEquiv.symm (Join.left (D := Fin 1) k)) = a k)
    (ε : ∀ k, Edge (a k) b)
    (hε : ∀ k, (ε k).edge = F.app _ (nerve.edgeMk (Join.edge k (0 : Fin 1))).edge)
    (φ : ∀ k, HomotopyCategory.mk (V := (truncation 2).obj X) (a k) ⟶ HomotopyCategory.mk z)
    (hφ : ∀ k, (indexFunctor p).IsHomLift (γ.map (Join.edge k (0 : Fin 1))) (φ k)) :
    ∃! r : HomotopyCategory.mk b ⟶ HomotopyCategory.mk z,
      (indexFunctor p).IsHomLift (𝟙 (γ.obj (Join.right 0))) r ∧
        ∀ k, HomotopyCategory.homMk (ε k).toTruncated ≫ r = φ k := by
  subst hb
  obtain rfl := funext ha
  obtain rfl : ε = fun k => (nerve.edgeMk (Join.edge k (0 : Fin 1))).map F :=
    funext fun k => Edge.ext (hε k)
  exact existsUnique_leg_comp hK hF γ hFp φ hφ

end InfinityCat.FreeSections
