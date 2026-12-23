import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.FurtherProofs.CoherentPoint.Chains
import Canon.Lemmas.FurtherProofs.Hurewicz.DegreeFour

/-!
# Coherent families of simplices

Let `X` be a functor from a small category `E` to Kan complexes in which every boundary of a
simplex extends, except those of dimension five. Simplices for all chains of arrows of `E`, with
the right faces, are chosen by recursion on the length of the chain. In degree five the alternating
sums of the classes of the faces form a cocycle with values in the fourth homology groups. If it is
a coboundary, the simplices of degree four can be changed so that the next ones exist.

## Main results

* `CoherentPoint.sum_δ_comp_δ`: the alternating sum of a function over the composites of two coface
  maps vanishes.
* `CoherentPoint.exists_isCoherent`: a coherent family of simplices exists if the cohomology of `E`
  with values in the fourth homology groups of `X` vanishes in degree five.
-/

open CategoryTheory Simplicial Opposite

namespace CoherentPoint

/-- The alternating sum of a function over the composites of two coface maps vanishes. -/
theorem sum_δ_comp_δ {M : Type*} [AddCommGroup M] {n : ℕ} (F : (⦋n⦌ ⟶ ⦋n + 2⦌) → M) :
    ∑ j : Fin (n + 3), (-1 : ℤ) ^ (j : ℕ) • ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      F (SimplexCategory.δ i ≫ SimplexCategory.δ j) = 0 := by
  simp_rw [Finset.smul_sum, smul_smul, ← pow_add]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  let P := Fin (n + 3) × Fin (n + 2)
  let S : Finset P := {ji : P | (ji.1 : ℕ) ≤ (ji.2 : ℕ)}
  let φ : ∀ ji : P, ji ∈ S → P := fun ji h ↦
    (ji.2.succ, ji.1.castLT ((Finset.mem_filter.mp h).2.trans_lt ji.2.is_lt))
  rw [← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij φ (fun ji h ↦ ?_) (fun ji h ji' h' e ↦ ?_) (fun ji h ↦ ?_) fun ji h ↦ ?_
  · simp only [S, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at h ⊢
    lia
  · have h₁ := congrArg (fun x : P ↦ (x.1 : ℕ)) e
    have h₂ := congrArg (fun x : P ↦ (x.2 : ℕ)) e
    simp only [φ, Fin.val_succ, Fin.val_castLT] at h₁ h₂
    exact Prod.ext (Fin.ext h₂) (Fin.ext (by lia))
  · simp only [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at h
    refine ⟨(ji.2.castSucc, ji.1.pred fun h0 ↦ ?_), ?_, ?_⟩
    · simp [h0] at h
    · simpa [S] using Nat.le_sub_one_of_lt h
    · simp [φ]
  · have h₀ := (Finset.mem_filter.mp h).2
    rw [← neg_smul]
    congr 1
    · simp only [φ, Fin.val_succ, Fin.val_castLT]
      ring
    · rw [← SimplexCategory.δ_comp_δ'' (Fin.le_def.2 h₀)]

variable {E : Type} [SmallCategory E] {X : E ⥤ SSet.{0}}

/-! ### Simplices for all chains of one length -/

variable (X) in
/-- A simplex of the value of `X` for every chain of `n` arrows. -/
abbrev Family (n : ℕ) : Type :=
  ∀ s : ComposableArrows Eᵒᵖ n, (X.obj s.left.unop) _⦋n⦌

/-- The faces of the simplices `y` are the simplices `x` of the faces of the chains. -/
def IsStep {n : ℕ} (x : Family X n) (y : Family X (n + 1)) : Prop :=
  ∀ (s : ComposableArrows Eᵒᵖ (n + 1)) (i : Fin (n + 2)),
    (X.obj s.left.unop).δ i (y s) = (X.map (faceHom s i)).app _ (x ((nerve Eᵒᵖ).δ i s))

/-- The simplex of a part of a chain, given by a monotone map `φ`, in the value of `X` at the first
object of the whole chain. -/
def pull {m n : ℕ} (x : Family X m) (s : ComposableArrows Eᵒᵖ n) (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    (X.obj s.left.unop) _⦋m⦌ :=
  (X.map (s.map (homOfLE (Fin.zero_le (φ.toOrderHom 0)))).unop).app _
    (x ((nerve Eᵒᵖ).map φ.op s))

/-- Two arrows of a chain, one after the other, act as their composite. -/
theorem map_map_app {m n : ℕ} (s : ComposableArrows Eᵒᵖ n) {i j : Fin (n + 1)} (hi : 0 ≤ i)
    (hij : i ≤ j) (z : (X.obj (s.obj j).unop) _⦋m⦌) :
    (X.map (s.map (homOfLE hi)).unop).app _ ((X.map (s.map (homOfLE hij)).unop).app _ z) =
      (X.map (s.map (homOfLE (hi.trans hij))).unop).app _ z := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← X.map_comp, ← unop_comp, ← s.map_comp]
  rfl

theorem map_faceHom_pull {m n : ℕ} (x : Family X m) (s : ComposableArrows Eᵒᵖ (n + 1))
    (φ : ⦋m⦌ ⟶ ⦋n⦌) (j : Fin (n + 2)) :
    (X.map (faceHom s j)).app _ (pull x ((nerve Eᵒᵖ).δ j s) φ) =
      pull x s (φ ≫ SimplexCategory.δ j) :=
  map_map_app s (Fin.zero_le _)
    ((SimplexCategory.δ j).toOrderHom.monotone (Fin.zero_le (φ.toOrderHom 0))) _

theorem IsStep.δ_pull {m n : ℕ} {x : Family X m} {y : Family X (m + 1)} (h : IsStep x y)
    (s : ComposableArrows Eᵒᵖ n) (φ : ⦋m + 1⦌ ⟶ ⦋n⦌) (i : Fin (m + 2)) :
    (X.obj s.left.unop).δ i (pull y s φ) = pull x s (SimplexCategory.δ i ≫ φ) :=
  (SSet.δ_naturality_apply _ _ _).symm.trans <|
    (congrArg _ (h ((nerve Eᵒᵖ).map φ.op s) i)).trans <|
      map_map_app s (Fin.zero_le _) (φ.toOrderHom.monotone (Fin.zero_le (i.succAbove 0))) _

/-! ### The next degree -/

/-- Simplices with the right faces give the next degree. -/
theorem exists_isStep {n : ℕ} {x : Family X n}
    (hx : ∀ s : ComposableArrows Eᵒᵖ (n + 1), ∃ g : Δ[n + 1] ⟶ X.obj s.left.unop,
      ∀ i, SSet.yonedaEquiv (SSet.boundary.ι i ≫ ∂Δ[n + 1].ι ≫ g) =
        pull x s (SimplexCategory.δ i)) :
    ∃ y : Family X (n + 1), IsStep x y := by
  choose g hg using hx
  exact ⟨fun s ↦ SSet.yonedaEquiv (g s), fun s i ↦
    ((InfinityCat.boundary_ι_comp_eq_iff _ (g s)).1 rfl i).trans (hg s i)⟩

/-- The faces of the simplex sought for a chain of at least two arrows fit together. -/
theorem IsStep.exists_boundary {n : ℕ} {x : Family X n} {y : Family X (n + 1)} (h : IsStep x y)
    (s : ComposableArrows Eᵒᵖ (n + 2)) :
    ∃ f : (∂Δ[n + 2] : SSet.{0}) ⟶ X.obj s.left.unop,
      ∀ i, SSet.yonedaEquiv (SSet.boundary.ι i ≫ f) = pull y s (SimplexCategory.δ i) := by
  obtain ⟨f, hf⟩ := SSet.boundary.exists_desc
    (fun i ↦ SSet.yonedaEquiv.symm (pull y s (SimplexCategory.δ i))) fun j k hjk ↦ by
      apply SSet.yonedaEquiv.injective
      rw [InfinityCat.yonedaEquiv_δ_comp, InfinityCat.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, h.δ_pull, h.δ_pull,
        SimplexCategory.δ_comp_δ' (i := j.castPred (Fin.ne_last_of_lt hjk)) (by simpa using hjk)]
      rfl
  exact ⟨f, fun i ↦ by rw [hf, Equiv.apply_symm_apply]⟩

/-- If boundaries extend, the next degree exists. -/
theorem IsStep.exists_next {n : ℕ} {x : Family X n} {y : Family X (n + 1)} (h : IsStep x y)
    (hfill : ∀ e, ∀ f : (∂Δ[n + 2] : SSet.{0}) ⟶ X.obj e,
      ∃ g : Δ[n + 2] ⟶ X.obj e, ∂Δ[n + 2].ι ≫ g = f) :
    ∃ z : Family X (n + 2), IsStep y z :=
  exists_isStep fun s ↦ by
    obtain ⟨f, hf⟩ := h.exists_boundary s
    obtain ⟨g, rfl⟩ := hfill _ f
    exact ⟨g, hf⟩

/-! ### The obstruction in degree five -/

/-- The alternating sum of the classes of the faces of the simplex sought for a chain. -/
noncomputable def obstruction (y : Family X 4) (s : ComposableArrows Eᵒᵖ 5) :
    ((X.obj s.left.unop).chainComplex (AddCommGrpCat.of ℤ)).opcycles 4 :=
  ∑ i : Fin 6, (-1 : ℤ) ^ (i : ℕ) • simplexClass (pull y s (SimplexCategory.δ i))

/-- The obstructions are homology classes. -/
theorem IsStep.fromOpcycles_obstruction {x : Family X 3} {y : Family X 4} (h : IsStep x y)
    (s : ComposableArrows Eᵒᵖ 5) :
    ((X.obj s.left.unop).chainComplex (AddCommGrpCat.of ℤ)).fromOpcycles 4 3
      (obstruction y s) = 0 := by
  simp_rw [obstruction, map_sum, map_zsmul, fromOpcycles_simplexClass, h.δ_pull]
  exact sum_δ_comp_δ fun φ ↦
    ((X.obj s.left.unop).ιChainComplex (R := AddCommGrpCat.of ℤ) (pull x s φ)) (1 : ℤ)

/-- The obstructions form a cocycle. -/
theorem sum_opcyclesMap_obstruction (y : Family X 4) (s : ComposableArrows Eᵒᵖ 6) :
    ∑ j : Fin 7, (-1 : ℤ) ^ (j : ℕ) •
      HomologicalComplex.opcyclesMap
        (SSet.chainComplexMap (X.map (faceHom s j)) (AddCommGrpCat.of ℤ)) 4
          (obstruction y ((nerve Eᵒᵖ).δ j s)) = 0 := by
  simp_rw [obstruction, map_sum, map_zsmul, opcyclesMap_simplexClass, map_faceHom_pull]
  exact sum_δ_comp_δ fun φ ↦ simplexClass (pull y s φ)

/-- The differential of a cochain of homology classes, as a class modulo boundaries. -/
theorem homologyι_sum_homologyMap {m n : ℕ}
    (b : ∀ s : ComposableArrows Eᵒᵖ m,
      ((X.obj s.left.unop).homology (AddCommGrpCat.of ℤ) n : AddCommGrpCat.{0}))
    (s : ComposableArrows Eᵒᵖ (m + 1)) :
    ((X.obj s.left.unop).chainComplex (AddCommGrpCat.of ℤ)).homologyι n
        (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
          SSet.homologyMap (X.map (faceHom s i)) (AddCommGrpCat.of ℤ) n
            (b ((nerve Eᵒᵖ).δ i s))) =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
        HomologicalComplex.opcyclesMap
          (SSet.chainComplexMap (X.map (faceHom s i)) (AddCommGrpCat.of ℤ)) n
            (((X.obj _).chainComplex (AddCommGrpCat.of ℤ)).homologyι n
              (b ((nerve Eᵒᵖ).δ i s))) := by
  simp_rw [map_sum, map_zsmul, ← ConcreteCategory.comp_apply,
    HomologicalComplex.homologyι_naturality]

/-- A change of the simplices by homology classes changes the obstructions by a coboundary. -/
theorem obstruction_eq_add {y y' : Family X 4}
    {b : ∀ s : ComposableArrows Eᵒᵖ 4,
      ((X.obj s.left.unop).homology (AddCommGrpCat.of ℤ) 4 : AddCommGrpCat.{0})}
    (h : ∀ s, simplexClass (y s) = simplexClass (y' s) +
      ((X.obj s.left.unop).chainComplex (AddCommGrpCat.of ℤ)).homologyι 4 (b s))
    (s : ComposableArrows Eᵒᵖ 5) :
    obstruction y s = obstruction y' s +
      ((X.obj s.left.unop).chainComplex (AddCommGrpCat.of ℤ)).homologyι 4
        (∑ i : Fin 6, (-1 : ℤ) ^ (i : ℕ) •
          SSet.homologyMap (X.map (faceHom s i)) (AddCommGrpCat.of ℤ) 4
            (b ((nerve Eᵒᵖ).δ i s))) := by
  rw [homologyι_sum_homologyMap, obstruction, obstruction, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_add]
  exact congrArg _ ((opcyclesMap_simplexClass _ _).symm.trans ((congrArg _ (h _)).trans
    ((map_add _ _ _).trans (congrArg₂ (· + ·) (opcyclesMap_simplexClass _ _) rfl))))

/-- If the cohomology of the category with values in the fourth homology groups vanishes in degree
five, the simplices of degree four can be changed, their faces kept, so that degree five exists. -/
theorem IsStep.exists_five (hX : ∀ e, SSet.KanComplex (X.obj e))
    (hfill : ∀ e, ∀ n ≤ 4, ∀ f : (∂Δ[n] : SSet.{0}) ⟶ X.obj e,
      ∃ g : Δ[n] ⟶ X.obj e, ∂Δ[n].ι ≫ g = f)
    (hH : CohomologyVanishes (X ⋙ SSet.homologyFunctor (AddCommGrpCat.of ℤ) 4) 4)
    {x : Family X 3} {y : Family X 4} (h : IsStep x y) :
    ∃ (y' : Family X 4) (z : Family X 5), IsStep x y' ∧ IsStep y' z := by
  choose c hc using fun s ↦ exists_homology _ (h.fromOpcycles_obstruction s)
  obtain ⟨b, hb⟩ : ∃ b : ∀ s : ComposableArrows Eᵒᵖ 4,
      ((X.obj s.left.unop).homology (AddCommGrpCat.of ℤ) 4 : AddCommGrpCat.{0}),
        ∀ s : ComposableArrows Eᵒᵖ 5, ∑ i : Fin 6, (-1 : ℤ) ^ (i : ℕ) •
          SSet.homologyMap (X.map (faceHom s i)) (AddCommGrpCat.of ℤ) 4
            (b ((nerve Eᵒᵖ).δ i s)) = c s :=
    hH c fun s ↦ homologyι_injective <| (homologyι_sum_homologyMap c s).trans <|
      (Finset.sum_congr rfl fun j _ ↦ congrArg _ (congrArg _ (hc _))).trans <|
        (sum_opcyclesMap_obstruction y s).trans (map_zero _).symm
  choose y' hy' hadd using fun s : ComposableArrows Eᵒᵖ 4 ↦
    exists_simplex_add (hfill _) (y s) (-(b s))
  have h' : IsStep x y' := fun s i ↦ (hy' s i).trans (h s i)
  have ho (s : ComposableArrows Eᵒᵖ 5) : obstruction y' s = 0 := by
    have h₀ := obstruction_eq_add (y := y) (y' := y') (b := b)
      (fun s ↦ by rw [hadd, map_neg, neg_add_cancel_right]) s
    rwa [hb, hc, right_eq_add] at h₀
  obtain ⟨z, hz⟩ : ∃ z : Family X 5, IsStep y' z := exists_isStep fun s ↦ by
    obtain ⟨f, hf⟩ := h'.exists_boundary s
    obtain ⟨g, rfl⟩ := exists_boundary_extension (hfill _) f (by simp_rw [hf]; exact ho s)
    exact ⟨g, hf⟩
  exact ⟨y', z, h', hz⟩

/-! ### All degrees -/

/-- A relation between consecutive elements of a sequence of types, in which every pair has a next
element, extends a pair to a sequence. -/
theorem exists_seq {F : ℕ → Type*} {R : ∀ n, F n → F (n + 1) → Prop}
    (hR : ∀ n (x : F n) (y : F (n + 1)), R n x y → ∃ z, R (n + 1) y z) {x₀ : F 0} {x₁ : F 1}
    (h : R 0 x₀ x₁) : ∃ x : ∀ n, F n, x 0 = x₀ ∧ ∀ n, R n (x n) (x (n + 1)) := by
  choose z hz using hR
  let p : ∀ n, { p : F n × F (n + 1) // R n p.1 p.2 } :=
    Nat.rec ⟨(x₀, x₁), h⟩ fun n p ↦ ⟨(p.1.2, z n p.1.1 p.1.2 p.2), hz n p.1.1 p.1.2 p.2⟩
  exact ⟨fun n ↦ (p n).1.1, rfl, fun n ↦ (p n).2⟩

/-- A functor to Kan complexes in which every boundary of a simplex extends, except those of
dimension five, has a coherent family of simplices if the cohomology of the category with values in
the fourth homology groups vanishes in degree five. -/
theorem exists_isCoherent (X : E ⥤ SSet.{0}) (hX : ∀ e, SSet.KanComplex (X.obj e))
    (hfill : ∀ e n, n ≠ 5 → ∀ f : (∂Δ[n] : SSet.{0}) ⟶ X.obj e,
      ∃ g : Δ[n] ⟶ X.obj e, ∂Δ[n].ι ≫ g = f)
    (h : CohomologyVanishes (X ⋙ SSet.homologyFunctor (AddCommGrpCat.of ℤ) 4) 4) :
    ∃ x, IsCoherent X x := by
  choose g₀ _ using fun e ↦ hfill e 0 (by decide)
    (SSet.Subcomplex.homOfLE SSet.boundary_zero.le ≫ SSet.Subcomplex.isInitialBot.to _)
  let x₀ : Family X 0 := fun s ↦ SSet.yonedaEquiv (g₀ s.left.unop)
  obtain ⟨x₁, h₁⟩ : ∃ x₁ : Family X 1, IsStep x₀ x₁ := exists_isStep fun s ↦ by
    obtain ⟨f, hf⟩ := SSet.boundary.exists_desc₁
      (fun i ↦ SSet.yonedaEquiv.symm (pull x₀ s (SimplexCategory.δ i)))
    obtain ⟨g, rfl⟩ := hfill _ 1 (by decide) f
    exact ⟨g, fun i ↦ by rw [hf, Equiv.apply_symm_apply]⟩
  obtain ⟨x₂, h₂⟩ := h₁.exists_next fun e ↦ hfill e 2 (by decide)
  obtain ⟨x₃, h₃⟩ := h₂.exists_next fun e ↦ hfill e 3 (by decide)
  obtain ⟨y, hy⟩ := h₃.exists_next fun e ↦ hfill e 4 (by decide)
  obtain ⟨x₄, x₅, h₄, h₅⟩ := hy.exists_five hX (fun e n hn ↦ hfill e n (by lia)) h
  obtain ⟨x, rfl, hx⟩ := exists_seq (F := fun n ↦ Family X (n + 4)) (R := fun n ↦ IsStep)
    (fun n _ _ h ↦ h.exists_next fun e ↦ hfill e (n + 4 + 2) (by lia)) h₅
  exact ⟨fun
    | 0 => x₀
    | 1 => x₁
    | 2 => x₂
    | 3 => x₃
    | n + 4 => x n, fun
    | 0 => h₁
    | 1 => h₂
    | 2 => h₃
    | 3 => h₄
    | n + 4 => hx n⟩

end CoherentPoint
