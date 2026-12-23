import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.Limits.FunctorLimit
import Canon.Lemmas.InfinityCat.Stable.ConeSquare
import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence
import Canon.Lemmas.InfinityCat.Stable.SuspensionTarget
import Canon.Lemmas.InfinityCat.TerminalSquare
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# Loops of spectrum objects

The map `(p, (0, 0)) ↦ p`, `(p, (1, 1)) ↦ (p₂ + 1, p₁ + 1)` from the product of the staircase with
the square to the band pulls every diagram on the band back to a loop square of spectrum objects:
its first corner is the diagram, the two next ones are zero, and the last is the diagram shifted
and transposed.  Shifting is a trivial fibration, so when every object is the last corner of a
loop square, loops of spectrum objects are invertible (Lurie, *Higher algebra*, Proposition
1.4.2.24).

## Main definitions and results

* `InfinityFoundations.staircaseShift`: the shift of the staircase, transposed.
* `InfinityFoundations.spectra.objects.hasLiftingProperty_shift`: it induces a trivial fibration.
* `InfinityFoundations.spectra.objects.isEquivalence_loopFirstCorner`: loops are invertible.
* `InfinityFoundations.exists_loopSquare`: the hypothesis, from a zero object and pullbacks.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open MonoidalClosed (curry uncurry)

noncomputable section

namespace InfinityFoundations

open InfinityCat (Band squareTransposition)

/-- The shift of the staircase, transposed: `(a, b) ↦ (b + 1, a + 1)`. -/
def staircaseShift : (staircase.{u} : SSet.{u}) ⟶ (staircase.{u} : SSet.{u}) where
  app m := ↾fun x ↦
    ⟨Monotone.functor (f := fun i : Fin (m.unop.len + 1) ↦
        ULift.up.{u} ((x.1.obj i).down.2 + 1, (x.1.obj i).down.1 + 1))
      (fun _ _ h ↦ ⟨Nat.add_le_add_right (leOfHom (x.1.map (homOfLE h))).2 1,
        Nat.add_le_add_right (leOfHom (x.1.map (homOfLE h))).1 1⟩),
      x.2.elim fun n hn ↦ ⟨n + 1, fun i ↦ ⟨Nat.add_le_add_right (hn i).2.2.1 1,
        Nat.add_le_add_right (hn i).2.2.2 1, Nat.add_le_add_right (hn i).1 1,
        Nat.add_le_add_right (hn i).2.1 1⟩⟩⟩
  naturality _ _ _ := rfl

/-- The shift carries a square to the transpose of the next. -/
theorem staircaseSquare_comp_staircaseShift (n : ℕ) :
    staircaseSquare.{u} n ≫ staircaseShift =
      squareTransposition ≫ staircaseSquare (n + 1) := by
  ext m s
  exact staircase.ext (fun _ ↦ Nat.add_right_comm _ _ _) fun _ ↦ Nat.add_right_comm _ _ _

/-- The map from the staircase times the square to the band whose values at the four corners are
`p`, `(p₂ + 1, p₂)`, `(p₁, p₁ + 1)` and `(p₂ + 1, p₁ + 1)`. -/
def bandShift : (staircase.{u} : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ nerve Band.{u} where
  app m := ↾fun q ↦ Monotone.functor (f := fun i : Fin (m.unop.len + 1) ↦
      (⟨⟨(max (q.1.1.obj i).down.1 ((stdSimplex.asOrderHom q.2.1 i).val * ((q.1.1.obj i).down.2 + 1)),
        max (q.1.1.obj i).down.2 ((stdSimplex.asOrderHom q.2.2 i).val * ((q.1.1.obj i).down.1 + 1))),
        by
          have h := staircase_mem_band q.1 i
          have hs : (stdSimplex.asOrderHom q.2.1 i).val = 0 ∨
              (stdSimplex.asOrderHom q.2.1 i).val = 1 := by
            have : (stdSimplex.asOrderHom q.2.1 i).val < 2 := (stdSimplex.asOrderHom q.2.1 i).2
            omega
          have ht : (stdSimplex.asOrderHom q.2.2 i).val = 0 ∨
              (stdSimplex.asOrderHom q.2.2 i).val = 1 := by
            have : (stdSimplex.asOrderHom q.2.2 i).val < 2 := (stdSimplex.asOrderHom q.2.2 i).2
            omega
          rcases hs with hs | hs <;> rcases ht with ht | ht <;> rw [hs, ht] <;> omega⟩⟩ : Band.{u}))
    fun i j h ↦ ⟨max_le_max (leOfHom (q.1.1.map (homOfLE h))).1
        (Nat.mul_le_mul ((stdSimplex.asOrderHom q.2.1).monotone h)
          (Nat.add_le_add_right (leOfHom (q.1.1.map (homOfLE h))).2 1)),
      max_le_max (leOfHom (q.1.1.map (homOfLE h))).2
        (Nat.mul_le_mul ((stdSimplex.asOrderHom q.2.2).monotone h)
          (Nat.add_le_add_right (leOfHom (q.1.1.map (homOfLE h))).1 1))⟩
  naturality _ _ _ := rfl

/-- The first coordinates of the band at a vertex of the square. -/
theorem bandShift_obj_fst {m : SimplexCategoryᵒᵖ} (x : (staircase.{u} : SSet.{u}).obj m)
    (s : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj m) (i : Fin (m.unop.len + 1)) :
    ((bandShift.app m (x, s) : ComposableArrows Band.{u} _).obj i).down.1.1 =
      max (x.1.obj i).down.1 ((stdSimplex.asOrderHom s.1 i).val * ((x.1.obj i).down.2 + 1)) :=
  rfl

/-- The second coordinates of the band at a vertex of the square. -/
theorem bandShift_obj_snd {m : SimplexCategoryᵒᵖ} (x : (staircase.{u} : SSet.{u}).obj m)
    (s : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj m) (i : Fin (m.unop.len + 1)) :
    ((bandShift.app m (x, s) : ComposableArrows Band.{u} _).obj i).down.1.2 =
      max (x.1.obj i).down.2 ((stdSimplex.asOrderHom s.2 i).val * ((x.1.obj i).down.1 + 1)) :=
  rfl

/-- Simplices of the band with the same vertices are equal. -/
theorem band_ext {m : SimplexCategoryᵒᵖ} {x y : (nerve Band.{u}).obj m}
    (h₁ : ∀ i, ((x : ComposableArrows Band.{u} _).obj i).down.1.1 =
      ((y : ComposableArrows Band.{u} _).obj i).down.1.1)
    (h₂ : ∀ i, ((x : ComposableArrows Band.{u} _).obj i).down.1.2 =
      ((y : ComposableArrows Band.{u} _).obj i).down.1.2) : x = y :=
  nerve.ext_of_isThin (funext fun i ↦ ULift.ext _ _ (Subtype.ext (Prod.ext (h₁ i) (h₂ i))))

/-- At the first corner the map is the inclusion of the staircase. -/
theorem lift_const_bandShift_first :
    lift (𝟙 _) (const (unitSquareVertex.{u} 0 0)) ≫ bandShift = staircaseToBand := by
  apply NatTrans.ext
  funext m
  refine ConcreteCategory.hom_ext _ _ fun x ↦ band_ext (fun i ↦ ?_) fun i ↦ ?_
  · show max (x.1.obj i).down.1 (0 * ((x.1.obj i).down.2 + 1)) = (x.1.obj i).down.1
    omega
  · show max (x.1.obj i).down.2 (0 * ((x.1.obj i).down.1 + 1)) = (x.1.obj i).down.2
    omega

/-- At the last corner the map is the shift. -/
theorem lift_const_bandShift_last :
    lift (𝟙 _) (const (unitSquareVertex.{u} 1 1)) ≫ bandShift =
      staircaseShift ≫ staircaseToBand := by
  apply NatTrans.ext
  funext m
  refine ConcreteCategory.hom_ext _ _ fun x ↦ band_ext (fun i ↦ ?_) fun i ↦ ?_
  · show max (x.1.obj i).down.1 (1 * ((x.1.obj i).down.2 + 1)) = (x.1.obj i).down.2 + 1
    have := staircase_mem_band x i
    omega
  · show max (x.1.obj i).down.2 (1 * ((x.1.obj i).down.1 + 1)) = (x.1.obj i).down.1 + 1
    have := staircase_mem_band x i
    omega

/-- At a vertex of the diagonal the map is the square at that vertex. -/
theorem lift_const_bandShift_diag {p : (staircase.{u} : SSet.{u}) _⦋0⦌}
    (hp : (p.1.obj 0).down.1 = (p.1.obj 0).down.2) :
    lift (const p) (𝟙 _) ≫ bandShift =
      staircaseSquare.{u} (p.1.obj 0).down.1 ≫ staircaseToBand := by
  apply NatTrans.ext
  funext m
  refine ConcreteCategory.hom_ext _ _ fun s ↦ band_ext (fun i ↦ ?_) fun i ↦ ?_
  · show max (p.1.obj 0).down.1 ((stdSimplex.asOrderHom s.1 i).val * ((p.1.obj 0).down.2 + 1)) =
      (p.1.obj 0).down.1 + (stdSimplex.asOrderHom s.1 i).val
    have : (stdSimplex.asOrderHom s.1 i).val < 2 := (stdSimplex.asOrderHom s.1 i).2
    rcases Nat.lt_succ_iff.1 this |>.lt_or_eq with h | h
    · rw [Nat.lt_one_iff.1 h]
      omega
    · rw [h]
      omega
  · show max (p.1.obj 0).down.2 ((stdSimplex.asOrderHom s.2 i).val * ((p.1.obj 0).down.1 + 1)) =
      (p.1.obj 0).down.1 + (stdSimplex.asOrderHom s.2 i).val
    have : (stdSimplex.asOrderHom s.2 i).val < 2 := (stdSimplex.asOrderHom s.2 i).2
    rcases Nat.lt_succ_iff.1 this |>.lt_or_eq with h | h
    · rw [Nat.lt_one_iff.1 h]
      omega
    · rw [h]
      omega

/-- Off the diagonal, and at the two middle corners, the values are off the diagonal. -/
theorem bandShift_obj_ne {p : (staircase.{u} : SSet.{u}) _⦋0⦌} {i j : Fin 2}
    (h : (p.1.obj 0).down.1 ≠ (p.1.obj 0).down.2 ∨ i ≠ j) :
    ((bandShift.app _ (p, unitSquareVertex i j) : ComposableArrows Band.{u} _).obj 0).down.1.1 ≠
      ((bandShift.app _ (p, unitSquareVertex i j) :
        ComposableArrows Band.{u} _).obj 0).down.1.2 := by
  rw [bandShift_obj_fst, bandShift_obj_snd]
  show max (p.1.obj 0).down.1 (i.val * ((p.1.obj 0).down.2 + 1)) ≠
    max (p.1.obj 0).down.2 (j.val * ((p.1.obj 0).down.1 + 1))
  have := staircase_mem_band p 0
  fin_cases i <;> fin_cases j <;> simp_all
  all_goals omega

/-- A vertex of the band off the diagonal is a middle corner of one of the squares. -/
theorem exists_middleCorner_eq {q : (nerve Band.{u}) _⦋0⦌}
    (hq : ((q : ComposableArrows Band.{u} 0).obj 0).down.1.1 ≠
      ((q : ComposableArrows Band.{u} 0).obj 0).down.1.2) :
    ∃ n, q = staircaseToBand.app _ ((staircaseSquare n).app _ (unitSquareVertex 0 1)) ∨
      q = staircaseToBand.app _ ((staircaseSquare n).app _ (unitSquareVertex 1 0)) := by
  have hb := ((q : ComposableArrows Band.{u} 0).obj 0).down.2
  generalize hv : ((q : ComposableArrows Band.{u} 0).obj 0).down.1 = v at hq hb
  have hext : ∀ x : (staircase.{u} : SSet.{u}) _⦋0⦌, (x.1.obj 0).down = v →
      q = staircaseToBand.app _ x := fun x hx ↦ by
    refine nerve.ext_of_isThin (funext fun i ↦ ?_)
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    exact ULift.ext _ _ (Subtype.ext (hv.trans hx.symm))
  rcases Nat.lt_or_gt_of_ne hq with h | h
  · refine ⟨v.1, Or.inl (hext _ (Prod.ext (Nat.add_zero _) ?_))⟩
    show v.1 + 1 = v.2
    omega
  · refine ⟨v.2, Or.inr (hext _ (Prod.ext ?_ (Nat.add_zero _)))⟩
    show v.2 + 1 = v.1
    omega

variable {X : SSet.{u}}

/-- Membership of a diagram on the staircase in the spectrum objects, square by square. -/
theorem diagramVertex_mem_spectrumObjects_iff (f : (staircase.{u} : SSet.{u}) ⟶ X) :
    diagramVertex f ∈ (spectra.objects X).obj (op ⦋0⦌) ↔
      ∀ n, diagramVertex (staircaseSquare n ≫ f) ∈ (loopDiagrams X).obj (op ⦋0⦌) := by
  rw [spectra.objects, InfinityCat.vertex_mem_fullSubcomplex_iff]
  exact forall_congr' fun n ↦ by rw [pre_app_diagramVertex]

variable [Quasicategory X]

/-- The transpose of a loop square is a loop square. -/
theorem transposition_mem_loopDiagrams {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (hz : diagramVertex z ∈ (loopDiagrams X).obj (op ⦋0⦌)) :
    diagramVertex (squareTransposition ≫ z) ∈ (loopDiagrams X).obj (op ⦋0⦌) := by
  rw [InfinityCat.mem_loopDiagrams_iff, homOfVertex_diagramVertex_eq] at hz ⊢
  exact ⟨⟨hz.2, (InfinityCat.isPullbackSquare_transposition_iff z).2 hz.1.2⟩, hz.1.1⟩

/-- A diagram on the staircase with zero values is a spectrum object. -/
theorem mem_spectrumObjects_of_isZeroVertex {f : (staircase.{u} : SSet.{u}) ⟶ X}
    (hf : ∀ p, IsZeroVertex X (f.app _ p)) :
    diagramVertex f ∈ (spectra.objects X).obj (op ⦋0⦌) := by
  refine (diagramVertex_mem_spectrumObjects_iff f).2 fun n ↦ ?_
  rw [InfinityCat.mem_loopDiagrams_iff, homOfVertex_diagramVertex_eq]
  exact ⟨⟨hf _, InfinityCat.isPullbackSquare_map_of_isHomTerminal _ fun i j ↦ (hf _).2⟩, hf _⟩

omit [Quasicategory X] in
/-- Restriction of a shifted diagram to a square is the transpose of its restriction to the next. -/
theorem pre_staircaseShift_comp (k : ℕ) :
    (MonoidalClosed.pre staircaseShift.{u}).app X ≫
        (MonoidalClosed.pre (staircaseSquare.{u} k)).app X =
      (MonoidalClosed.pre (staircaseSquare.{u} (k + 1))).app X ≫
        (MonoidalClosed.pre squareTransposition.{u}).app X := by
  rw [← InfinityCat.pre_app_comp, ← InfinityCat.pre_app_comp,
    staircaseSquare_comp_staircaseShift]

omit [Quasicategory X] in
/-- Transposing twice changes nothing. -/
theorem pre_transposition_self :
    (MonoidalClosed.pre squareTransposition.{u}).app X ≫
      (MonoidalClosed.pre squareTransposition.{u}).app X = 𝟙 _ := by
  rw [← InfinityCat.pre_app_comp, InfinityCat.squareTransposition_comp_self,
    MonoidalClosed.pre_id]
  rfl

/-- With a zero object and pullbacks, every object is the last corner of a loop square. -/
theorem exists_loopSquare (h₀ : ∃ v, IsZeroVertex X v)
    (hpb : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ InfinityCat.IsFinalCone c y) (x : X _⦋0⦌) :
    ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      diagramVertex z ∈ (loopDiagrams X).obj (op ⦋0⦌) ∧ z.app _ (unitSquareVertex 1 1) = x := by
  obtain ⟨o, ho⟩ := h₀
  obtain ⟨a⟩ := InfinityCat.IsStronglyInitial.nonempty_edge
    (InfinityCat.isStronglyInitial_of_isHomInitial ho.1) x
  obtain ⟨c, y, hc, hy, hf⟩ := hpb (hornCospan a a)
  obtain ⟨z, hz, hz'⟩ := InfinityCat.exists_pullbackSquare hy hf
  rw [hc, InfinityCat.ι₁_cospanCollapse_comp] at hz
  have h₁ : z.app _ (unitSquareEdge 1 0 1 1).edge = a.edge := by
    have e := congrArg (fun φ ↦ SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ φ)) hz
    simp only [hornCospan, horn₂₂.isPushout.inl_desc, Equiv.apply_symm_apply] at e
    exact e
  have h₂ : z.app _ (unitSquareEdge 0 1 1 1).edge = a.edge := by
    have e := congrArg (fun φ ↦ SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ φ)) hz
    simp only [hornCospan, horn₂₂.isPushout.inr_desc, Equiv.apply_symm_apply] at e
    exact e
  refine ⟨z, ?_, ((unitSquareEdge 1 0 1 1).map z).tgt_eq.symm.trans
    ((congrArg (X.δ 0) h₁).trans a.tgt_eq)⟩
  rw [InfinityCat.mem_loopDiagrams_iff, homOfVertex_diagramVertex_eq]
  refine ⟨⟨(congrArg (IsZeroVertex X) ?_).mpr ho, hz'⟩, (congrArg (IsZeroVertex X) ?_).mpr ho⟩
  · exact ((unitSquareEdge 0 1 1 1).map z).src_eq.symm.trans
      ((congrArg (X.δ 1) h₂).trans a.src_eq)
  · exact ((unitSquareEdge 1 0 1 1).map z).src_eq.symm.trans
      ((congrArg (X.δ 1) h₁).trans a.src_eq)

namespace spectra.objects

/-- The shift of a spectrum object is one. -/
theorem range_shift_le :
    Subcomplex.range ((spectra.objects X).ι ≫ (MonoidalClosed.pre staircaseShift.{u}).app X) ≤
      spectra.objects X := by
  refine InfinityCat.range_le_fullSubcomplex _ fun F ↦ ?_
  refine (InfinityCat.vertex_mem_fullSubcomplex_iff
    (P := {G | ∀ n, ((MonoidalClosed.pre (staircaseSquare n)).app X).app _ G ∈
      (loopDiagrams X).obj (op ⦋0⦌)}) _).1 ?_
  show ((MonoidalClosed.pre staircaseShift).app X).app _ F.1 ∈ _
  rw [← diagramVertex_homOfVertex_eq F.1, pre_app_diagramVertex]
  refine (diagramVertex_mem_spectrumObjects_iff _).2 fun n ↦ ?_
  rw [← Category.assoc, staircaseSquare_comp_staircaseShift, Category.assoc]
  refine transposition_mem_loopDiagrams ((diagramVertex_mem_spectrumObjects_iff _).1 ?_ (n + 1))
  rw [diagramVertex_homOfVertex_eq]
  exact F.2

/-- The shift of spectrum objects, transposed. -/
def shift (X : SSet.{u}) [Quasicategory X] :
    (spectra.objects X : SSet.{u}) ⟶ (spectra.objects X : SSet.{u}) :=
  Subcomplex.lift _ range_shift_le

/-- The shift is restriction along the shift of the staircase. -/
theorem shift_ι : shift X ≫ (spectra.objects X).ι =
    (spectra.objects X).ι ≫ (MonoidalClosed.pre staircaseShift.{u}).app X :=
  Subcomplex.lift_ι _ _

/-- **Shifting spectrum objects is a trivial fibration**, if every object is the last corner of a
loop square. -/
theorem hasLiftingProperty_shift
    (hX : ∀ x : X _⦋0⦌, ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      diagramVertex z ∈ (loopDiagrams X).obj (op ⦋0⦌) ∧ z.app _ (unitSquareVertex 1 1) = x)
    (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (shift X) := by
  refine ⟨fun {σ τ} sq ↦ ?_⟩
  let D : (Δ[n] : SSet.{u}).Subcomplex := ∂Δ[n]
  let T := (MonoidalClosed.pre (squareTransposition.{u})).app X
  let P := fun k ↦ (MonoidalClosed.pre (staircaseSquare.{u} k)).app X
  let τ' := τ ≫ (spectra.objects X).ι
  let σ' := σ ≫ (spectra.objects X).ι
  have hσ : ∀ k, D.ι ≫ τ' ≫ P k ≫ T = σ' ≫ P (k + 1) := fun k ↦ by
    have h : D.ι ≫ τ' = σ' ≫ (MonoidalClosed.pre staircaseShift.{u}).app X := by
      simp only [τ', σ']
      rw [← Category.assoc, ← sq.w, Category.assoc, shift_ι, Category.assoc]
    rw [← Category.assoc, h, Category.assoc]
    simp only [P, T]
    rw [← Category.assoc ((MonoidalClosed.pre staircaseShift.{u}).app X), pre_staircaseShift_comp]
    simp only [σ', Category.assoc, pre_transposition_self, Category.comp_id]
  have hnext : ∀ k, (staircaseSquare.{u} k).app _ (unitSquareVertex 1 1) =
      (staircaseSquare (k + 1)).app _ (unitSquareVertex 0 0) := fun k ↦
    staircase.ext (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hT : ∀ i, (squareTransposition.{u}).app _ (unitSquareVertex i i) = unitSquareVertex i i :=
    fun i ↦ rfl
  -- the square at the origin
  have hmem : Subcomplex.range (σ' ≫ P 0) ≤ loopDiagrams X :=
    InfinityCat.range_le_fullSubcomplex
      (P := {F | IsExactTriangle X F ∧ IsZeroVertex X (squareCorner X F 1 0)}) _ fun y ↦
      (InfinityCat.vertex_mem_fullSubcomplex_iff _).1
        ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (σ.app _ y).2 0)
  have sq₀ : CommSq (Subcomplex.lift _ hmem) D.ι
      ((loopDiagrams X).ι ≫ evalAt X (unitSquareVertex 1 1))
      (τ' ≫ evalAt X ((staircaseSquare 0).app _ (unitSquareVertex 0 0))) := ⟨by
    rw [Subcomplex.lift_ι_assoc, Category.assoc]
    simp only [P]
    rw [pre_comp_evalAt, hnext, ← pre_comp_evalAt, ← Category.assoc]
    have h := congrArg (· ≫ evalAt X (unitSquareVertex 0 0)) (hσ 0)
    simp only [T, P, Category.assoc, pre_comp_evalAt] at h
    rw [hT] at h
    rw [Category.assoc, pre_comp_evalAt]
    exact h.symm⟩
  have := InfinityCat.hasLiftingProperty_loopLastCorner hX n
  let l : ℕ → (Δ[n] ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj X) := fun k ↦
    Nat.casesOn k (sq₀.lift ≫ (loopDiagrams X).ι) fun k ↦ τ' ≫ P k ≫ T
  obtain ⟨G, hG⟩ := staircase.exists_desc (fun k ↦ uncurry (l k)) fun k ↦ by
    rw [const_whiskerRight_uncurry, const_whiskerRight_uncurry]
    congr 1
    cases k with
    | zero =>
      show (sq₀.lift ≫ (loopDiagrams X).ι) ≫ _ = (τ' ≫ P 0 ≫ T) ≫ _
      rw [Category.assoc, sq₀.fac_right]
      simp only [T, P, Category.assoc, pre_comp_evalAt]
      rw [hT]
    | succ k =>
      show (τ' ≫ P k ≫ T) ≫ _ = (τ' ≫ P (k + 1) ≫ T) ≫ _
      simp only [T, P, Category.assoc, pre_comp_evalAt]
      rw [hT, hT, hnext]
  let g : Δ[n] ⟶ (ihom (staircase.{u} : SSet.{u})).obj X := curry G
  have hg : ∀ k, g ≫ P k = l k := fun k ↦
    MonoidalClosed.uncurry_injective (by
      rw [InfinityCat.uncurry_comp_pre, MonoidalClosed.uncurry_curry, hG])
  have hgmem : Subcomplex.range g ≤ spectra.objects X :=
    InfinityCat.range_le_fullSubcomplex _ fun y k ↦ by
      have e := congrArg (fun φ : Δ[n] ⟶ _ ↦ φ.app _ y) (hg k)
      refine e.symm ▸ ?_
      cases k with
      | zero => exact (sq₀.lift.app _ y).2
      | succ k =>
        show T.app _ ((P k).app _ (τ.app _ y).1) ∈ _
        have h := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (τ.app _ y).2 k
        rw [← diagramVertex_homOfVertex_eq ((P k).app _ (τ.app _ y).1)] at h ⊢
        rw [pre_app_diagramVertex]
        exact transposition_mem_loopDiagrams h
  refine ⟨⟨⟨Subcomplex.lift g hgmem, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (spectra.objects X).ι, Category.assoc, Subcomplex.lift_ι]
    refine MonoidalClosed.uncurry_injective (staircase.hom_ext fun k ↦ ?_)
    rw [← InfinityCat.uncurry_comp_pre, ← InfinityCat.uncurry_comp_pre, Category.assoc, hg]
    congr 1
    cases k with
    | zero =>
      show D.ι ≫ sq₀.lift ≫ (loopDiagrams X).ι = _
      rw [sq₀.fac_left_assoc, Subcomplex.lift_ι]
    | succ k => exact (hσ k).trans (Category.assoc _ _ _)
  · rw [← cancel_mono (spectra.objects X).ι, Category.assoc, shift_ι, Subcomplex.lift_ι_assoc]
    refine MonoidalClosed.uncurry_injective (staircase.hom_ext fun k ↦ ?_)
    rw [← InfinityCat.uncurry_comp_pre, ← InfinityCat.uncurry_comp_pre, Category.assoc,
      pre_staircaseShift_comp, ← Category.assoc]
    congr 1
    rw [show g ≫ (MonoidalClosed.pre (staircaseSquare (k + 1))).app X = l (k + 1) from hg (k + 1)]
    show (τ' ≫ P k ≫ T) ≫ T = _
    simp only [T, P, τ', Category.assoc, pre_transposition_self, Category.comp_id]

/-- **Loops of spectrum objects are invertible**, if every object is the last corner of a loop
square: evaluation of loop squares of spectrum objects at the first corner is an equivalence. -/
theorem isEquivalence_loopFirstCorner
    (hX : ∀ x : X _⦋0⦌, ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      diagramVertex z ∈ (loopDiagrams X).obj (op ⦋0⦌) ∧ z.app _ (unitSquareVertex 1 1) = x) :
    InfinityCat.IsEquivalence ((loopDiagrams (spectra.objects X : SSet.{u})).ι ≫
      evalAt (spectra.objects X : SSet.{u}) (unitSquareVertex 0 0)) := by
  let S : SSet.{u} := (spectra.objects X : SSet.{u})
  have : Quasicategory S := InfinityCat.quasicategory_fullSubcomplex _
  have : Quasicategory (loopDiagrams S : SSet.{u}) := InfinityCat.quasicategory_fullSubcomplex
    {F | IsExactTriangle S F ∧ IsZeroVertex S (squareCorner S F 1 0)}
  let R := (MonoidalClosed.pre staircaseToBand.{u}).app X
  let B := InfinityCat.fullSubcomplex ((ihom (nerve Band.{u})).obj X)
    {G | R.app _ G ∈ (spectra.objects X).obj (op ⦋0⦌)}
  have : Quasicategory (B : SSet.{u}) := InfinityCat.quasicategory_fullSubcomplex _
  have hB : ∀ G : (B : SSet.{u}) _⦋0⦌, R.app _ G.1 ∈ (spectra.objects X).obj (op ⦋0⦌) := fun G ↦
    (InfinityCat.vertex_mem_fullSubcomplex_iff
      (P := {G | R.app _ G ∈ (spectra.objects X).obj (op ⦋0⦌)}) _).1 G.2
  let r : (B : SSet.{u}) ⟶ S := Subcomplex.lift (B.ι ≫ R)
    (InfinityCat.range_le_fullSubcomplex _ fun G ↦
      (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (hB G))
  have hrι : r ≫ (spectra.objects X).ι = B.ι ≫ R := Subcomplex.lift_ι _ _
  have hr : ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι r := fun n ↦ by
    refine ⟨fun {σ τ} sq ↦ ?_⟩
    have := hasLiftingProperty_pre_staircaseToBand (X := X) n
    have s : CommSq (σ ≫ B.ι) (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι R
        (τ ≫ (spectra.objects X).ι) := ⟨by
      rw [← Category.assoc (_ : (∂Δ[n] : SSet.{u}) ⟶ _), ← sq.w, Category.assoc, Category.assoc,
        hrι]⟩
    have hs : Subcomplex.range s.lift ≤ B := InfinityCat.range_le_fullSubcomplex _ fun y ↦ by
      have e : R.app _ (s.lift.app _ y) = (τ.app _ y).1 :=
        congrArg (fun φ : Δ[n] ⟶ _ ↦ φ.app _ y) s.fac_right
      show R.app _ (s.lift.app _ y) ∈ (spectra.objects X).obj (op ⦋0⦌)
      rw [e]
      exact (τ.app _ y).2
    refine ⟨⟨⟨Subcomplex.lift _ hs, ?_, ?_⟩⟩⟩
    · rw [← cancel_mono B.ι, Category.assoc, Subcomplex.lift_ι, s.fac_left]
    · rw [← cancel_mono (spectra.objects X).ι, Category.assoc, hrι, Subcomplex.lift_ι_assoc,
        s.fac_right]
  -- the family of squares
  let ψ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ (B : SSet.{u}) ⟶ (ihom (staircase.{u} : SSet.{u})).obj X :=
    curry (lift ((_ ◁ fst _ _) ≫ bandShift) (snd _ _ ≫ snd _ _ ≫ B.ι) ≫ (ihom.ev _).app X)
  have hψ : ∀ (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌),
      lift (const v) (𝟙 _) ≫ ψ =
        B.ι ≫ (MonoidalClosed.pre (lift (𝟙 _) (const v) ≫ bandShift.{u})).app X := fun v ↦ by
    refine MonoidalClosed.uncurry_injective ?_
    rw [InfinityCat.uncurry_comp_pre, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq]
    rfl
  have hψv : ∀ (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) (G : (B : SSet.{u}) _⦋0⦌),
      ψ.app _ (v, G) = diagramVertex
        ((lift (𝟙 _) (const v) ≫ bandShift.{u}) ≫ homOfVertex G.1) := fun v G ↦ by
    rw [← pre_app_diagramVertex, diagramVertex_homOfVertex_eq]
    refine (congrArg (ψ.app _) (Prod.ext (SSet.const_app_vertex v G).symm rfl :
      (v, G) = (lift (const v) (𝟙 (B : SSet.{u}))).app _ G)).trans ?_
    exact congrArg (fun φ : (B : SSet.{u}) ⟶ _ ↦ φ.app _ G) (hψ v)
  have hzero : ∀ (G : (B : SSet.{u}) _⦋0⦌) (q : (nerve Band.{u}) _⦋0⦌),
      ((q : ComposableArrows Band.{u} 0).obj 0).down.1.1 ≠
          ((q : ComposableArrows Band.{u} 0).obj 0).down.1.2 →
        IsZeroVertex X ((homOfVertex G.1).app _ q) := fun G q hq ↦ by
    obtain ⟨n, hn⟩ := exists_middleCorner_eq hq
    have h := hB G
    rw [← diagramVertex_homOfVertex_eq G.1, pre_app_diagramVertex] at h
    have h' := (InfinityCat.mem_loopDiagrams_iff _).1
      ((diagramVertex_mem_spectrumObjects_iff _).1 h n)
    rw [homOfVertex_diagramVertex_eq] at h'
    rcases hn with rfl | rfl
    · exact h'.1.1
    · exact h'.2
  have hψmem : Subcomplex.range ψ ≤ spectra.objects X := by
    refine InfinityCat.range_le_fullSubcomplex _ fun w ↦
      (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (?_ : ψ.app _ w ∈ _)
    obtain ⟨⟨a, b⟩, G⟩ := w
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
    refine (hψv (unitSquareVertex i j) G).symm ▸ ?_
    by_cases hij : i = j
    · subst hij
      have h := hB G
      rw [← diagramVertex_homOfVertex_eq G.1, pre_app_diagramVertex] at h
      fin_cases i
      · exact lift_const_bandShift_first.symm ▸ h
      · refine lift_const_bandShift_last.symm ▸ ?_
        rw [Category.assoc, ← pre_app_diagramVertex]
        exact range_shift_le _ ⟨⟨_, h⟩, rfl⟩
    · refine mem_spectrumObjects_of_isZeroVertex fun p ↦ hzero G _ ?_
      have e : (lift (𝟙 _) (const (unitSquareVertex i j)) ≫ bandShift.{u}).app _ p =
          bandShift.app _ (p, unitSquareVertex i j) :=
        congrArg (bandShift.app _) (Prod.ext rfl
          (SSet.const_app_vertex (unitSquareVertex i j) p) :
            (lift (𝟙 _) (const (unitSquareVertex i j))).app _ p = (p, unitSquareVertex i j))
      exact (congrArg (fun x : (nerve Band.{u}) _⦋0⦌ ↦
        ((x : ComposableArrows Band.{u} 0).obj 0).down.1.1 ≠
          ((x : ComposableArrows Band.{u} 0).obj 0).down.1.2) e).mpr (bandShift_obj_ne (Or.inr hij))
  let φ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ (B : SSet.{u}) ⟶ S := Subcomplex.lift ψ hψmem
  have hφι : φ ≫ (spectra.objects X).ι = ψ := Subcomplex.lift_ι _ _
  have hcurry : ∀ G : (B : SSet.{u}) _⦋0⦌,
      homOfVertex ((curry φ).app _ G) = lift (𝟙 _) (const G) ≫ φ := fun G ↦ by
    rw [← homVertexEquiv_symm_eq_homOfVertex,
      InfinityCat.homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
  have hcell : ∀ (G : (B : SSet.{u}) _⦋0⦌) (p : (staircase.{u} : SSet.{u}) _⦋0⦌),
      homOfVertex ((curry φ).app _ G) ≫ (spectra.objects X).ι ≫ evalAt X p =
        (lift (const p) (𝟙 _) ≫ bandShift.{u}) ≫ homOfVertex G.1 := fun G p ↦ by
    rw [hcurry, Category.assoc, ← Category.assoc φ, hφι, InfinityCat.comp_evalAt]
    simp only [ψ, MonoidalClosed.uncurry_curry]
    ext m s
    rfl
  have hmem : ∀ (G : (B : SSet.{u}) _⦋0⦌),
      (curry φ).app _ G ∈ (loopDiagrams S).obj (op ⦋0⦌) := fun G ↦ by
    rw [InfinityCat.mem_loopDiagrams_iff]
    let z := homOfVertex ((curry φ).app _ G)
    have hz : ∀ {i j : Fin 2}, i ≠ j → IsZeroVertex S (z.app _ (unitSquareVertex i j)) :=
        fun {i j} hij ↦ by
      refine (SSet.isFullInclusion_infinityCat_fullSubcomplex _).isZeroVertex_of_app
        (InfinityCat.isZeroVertex_of_evalAt fun p ↦ ?_)
      have e := congrArg (fun f : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X ↦ f.app _ (unitSquareVertex i j))
        (hcell G p)
      refine (congrArg (IsZeroVertex X) e).mpr (hzero G _ ?_)
      exact (congrArg (fun x : (nerve Band.{u}) _⦋0⦌ ↦
        ((x : ComposableArrows Band.{u} 0).obj 0).down.1.1 ≠
          ((x : ComposableArrows Band.{u} 0).obj 0).down.1.2)
            (congrArg (bandShift.app _) (Prod.ext (SSet.const_app_vertex p (unitSquareVertex i j))
              rfl : (lift (const p) (𝟙 _)).app _ (unitSquareVertex i j) =
                (p, unitSquareVertex i j)))).mpr (bandShift_obj_ne (Or.inr hij))
    refine ⟨⟨hz (by decide), ?_⟩, hz (by decide)⟩
    rw [InfinityCat.isPullbackSquare_iff_isFinalCone]
    refine InfinityCat.IsFinalCone.of_isFullInclusion (i := (spectra.objects X).ι)
      (SSet.isFullInclusion_infinityCat_fullSubcomplex _)
      (InfinityCat.isFinalCone_of_evalAt fun p ↦ ?_)
    have hpb : IsPullbackSquare ((unitSquareTriangle 0 1).map (z ≫ (spectra.objects X).ι ≫ evalAt X p))
        ((unitSquareTriangle 1 0).map (z ≫ (spectra.objects X).ι ≫ evalAt X p)) := by
      rw [hcell G p]
      by_cases hp : (p.1.obj 0).down.1 = (p.1.obj 0).down.2
      · rw [lift_const_bandShift_diag hp, Category.assoc]
        have h := hB G
        rw [← diagramVertex_homOfVertex_eq G.1, pre_app_diagramVertex] at h
        have h' := (InfinityCat.mem_loopDiagrams_iff _).1
          ((diagramVertex_mem_spectrumObjects_iff _).1 h (p.1.obj 0).down.1)
        rw [homOfVertex_diagramVertex_eq] at h'
        exact h'.1.2
      · refine InfinityCat.isPullbackSquare_map_of_isHomTerminal _ fun i j ↦ (hzero G _ ?_).2
        exact bandShift_obj_ne (Or.inl hp)
    have h := (InfinityCat.isPullbackSquare_iff_isFinalCone _).1 hpb
    simp only [Category.assoc]
    exact h
  let Φ : (B : SSet.{u}) ⟶ (loopDiagrams S : SSet.{u}) :=
    Subcomplex.lift (curry φ) (InfinityCat.range_le_fullSubcomplex _ fun G ↦
      (vertex_mem_fullSubcomplex_iff_pred _ _).1 (hmem G))
  have hΦι : Φ ≫ (loopDiagrams S).ι = curry φ := Subcomplex.lift_ι _ _
  have hΦ : ∀ v, Φ ≫ (loopDiagrams S).ι ≫ evalAt S v = lift (const v) (𝟙 _) ≫ φ := fun v ↦ by
    rw [← Category.assoc, hΦι, InfinityCat.comp_evalAt, MonoidalClosed.uncurry_curry]
  have h₀ : Φ ≫ (loopDiagrams S).ι ≫ evalAt S (unitSquareVertex 0 0) = r := by
    rw [hΦ, ← cancel_mono (spectra.objects X).ι, Category.assoc, hφι, hrι, hψ,
      lift_const_bandShift_first]
  have h₁ : Φ ≫ (loopDiagrams S).ι ≫ evalAt S (unitSquareVertex 1 1) = r ≫ shift X := by
    rw [hΦ, ← cancel_mono (spectra.objects X).ι, Category.assoc, hφι, Category.assoc, shift_ι,
      ← Category.assoc r, hrι, hψ, lift_const_bandShift_last, InfinityCat.pre_app_comp,
      Category.assoc]
  have hrs : InfinityCat.IsEquivalence (r ≫ shift X) :=
    (InfinityCat.isEquivalence_of_trivialFibration r hr).comp
      (InfinityCat.isEquivalence_of_trivialFibration _ (hasLiftingProperty_shift hX))
  have hlast : InfinityCat.IsEquivalence
      ((loopDiagrams S).ι ≫ evalAt S (unitSquareVertex 1 1)) :=
    InfinityCat.isEquivalence_of_trivialFibration _
      (InfinityCat.hasLiftingProperty_loopLastCorner fun Y ↦ by
        obtain ⟨s₁, -, h₁', -⟩ :=
          InfinityCat.exists_section_homotopy_over _ (hasLiftingProperty_shift hX)
        obtain ⟨s₂, -, h₂', -⟩ := InfinityCat.exists_section_homotopy_over r hr
        have hF : (shift X).app _ (s₁.app _ Y) = Y :=
          congrArg (fun f : S ⟶ S ↦ f.app _ Y) h₁'
        have hG : r.app _ (s₂.app _ (s₁.app _ Y)) = s₁.app _ Y :=
          congrArg (fun f : S ⟶ S ↦ f.app _ (s₁.app _ Y)) h₂'
        generalize s₂.app _ (s₁.app _ Y) = G at hG
        rw [← hG] at hF
        refine ⟨homOfVertex (Φ.app _ G).1, ?_, ?_⟩
        · rw [diagramVertex_homOfVertex_eq]
          exact (Φ.app _ G).2
        · exact (evalAt_app_eq_homOfVertex_app _ _).symm.trans
            ((congrArg (fun f : (B : SSet.{u}) ⟶ S ↦ f.app _ G) h₁).trans hF))
  have hΦe : InfinityCat.IsEquivalence Φ :=
    InfinityCat.IsEquivalence.of_comp_right hlast (h₁.symm ▸ hrs)
  exact InfinityCat.IsEquivalence.of_comp_left hΦe
    (h₀.symm ▸ InfinityCat.isEquivalence_of_trivialFibration r hr)

end spectra.objects

end InfinityFoundations
