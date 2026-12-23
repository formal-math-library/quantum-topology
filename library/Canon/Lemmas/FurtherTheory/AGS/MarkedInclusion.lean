import Canon.Lemmas.FurtherTheory.AGS.GeneratorExt
import Canon.Lemmas.FurtherTheory.AGS.MarkedPattern

/-!
# Marked points as handles

The loop algebra of a surface with marked points is a subalgebra, and a retract, of the loop algebra
of a surface without marked points and with more handles: the loop around a marked point becomes
the first loop of a handle.

## Main definitions

* `FurtherTheory.AGS.handleIndex g m`: the loops with marked points as loops of handles.

## Main results

* `FurtherTheory.AGS.exists_graphAlgebra_inclusion`: the inclusion and the retraction.
* `FurtherTheory.AGS.tensorPow_hom_induction`: what holds for the factors of a tensor power and is
  closed under products holds for its multiplicative maps.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory MonObj GluingPattern
open _root_.AGS

namespace FurtherTheory.AGS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The loops of `g` handles and `m` marked points as loops of `g + m` handles: those of the first
handles stay, and a marked point becomes the first loop of a further handle. -/
def handleIndex (g m : ℕ) (i : Fin (2 * g + m)) : Fin (2 * (g + m)) :=
  ⟨if i.val < 2 * g then i.val else 2 * (i.val - g), by split_ifs <;> omega⟩

section Passing

variable {T T' F : C} {μT : T ⊗ T ⟶ T} {μT' : T' ⊗ T' ⟶ T'} {μF : F ⊗ F ⟶ F}
  {τ : F ⊗ T ⟶ T ⊗ F} {τ' : F ⊗ T' ⟶ T' ⊗ F}

/-- A multiplicative map of the first factors that passes the crossings is multiplicative on the
products along them. -/
theorem passingMul_whiskerRight (a : T ⟶ T') (hm : μT ≫ a = (a ⊗ₘ a) ≫ μT')
    (h : F ◁ a ≫ τ' = τ ≫ a ▷ F) :
    passingMul μT μF τ ≫ a ▷ F = (a ▷ F ⊗ₘ a ▷ F) ≫ passingMul μT' μF τ' := by
  calc
    _ = 𝟙 _ ⊗≫ T ◁ τ ▷ F ⊗≫ μT ▷ (F ⊗ F) ≫ (T ◁ μF ≫ a ▷ F) := by
      simp only [passingMul, MonoidalCategory.tensorHom_def]
      monoidal
    _ = 𝟙 _ ⊗≫ T ◁ τ ▷ F ⊗≫ (μT ≫ a) ▷ (F ⊗ F) ≫ T' ◁ μF := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (τ ≫ a ▷ F) ▷ F ⊗≫ (a ▷ T' ≫ μT') ▷ (F ⊗ F) ≫ T' ◁ μF := by
      rw [hm, MonoidalCategory.tensorHom_def']; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ F ◁ a ▷ F ⊗≫ (T ◁ τ' ≫ a ▷ (T' ⊗ F)) ▷ F ⊗≫ μT' ▷ (F ⊗ F) ≫ T' ◁ μF := by
      rw [← h]; monoidal
    _ = _ := by
      rw [whisker_exchange, passingMul, MonoidalCategory.tensorHom_def μT',
        MonoidalCategory.tensorHom_def']
      monoidal

end Passing

/-- A crossing of a tensor power depends only on the crossings of its factors. -/
theorem passAcross_congr {F : C} {c c' : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)} {j : ℕ} :
    ∀ {k : ℕ}, (∀ i < k, c i j = c' i j) → passAcross c j k = passAcross c' j k
  | 0, _ => rfl
  | k + 1, h => by
    rw [passAcross, passAcross, passAcross_congr fun i hi => h i (Nat.lt_succ_of_lt hi),
      h k (Nat.lt_succ_self k)]

/-- The product of a tensor power depends only on the crossings of its factors. -/
theorem tensorPowMul_congr {F : C} {p : F ⊗ F ⟶ F} {c c' : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)} :
    ∀ {k : ℕ}, (∀ i j, i < j → j < k → c i j = c' i j) →
      tensorPowMul (fun _ => p) c k = tensorPowMul (fun _ => p) c' k
  | 0, _ => rfl
  | k + 1, h => by
    rw [tensorPowMul, tensorPowMul, passAcross_congr fun i hi => h i k hi (Nat.lt_succ_self k),
      tensorPowMul_congr fun i j hij hj => h i j hij (Nat.lt_succ_of_lt hj)]

/-- Crossing every factor by the braiding is the braiding. -/
theorem passAcross_braiding [BraidedCategory C] {F : C} {c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)} {j : ℕ} :
    ∀ {k : ℕ}, (∀ i < k, c i j = (β_ F F).hom) → passAcross c j k = (β_ F (tensorPow F k)).hom
  | 0, _ => (braiding_tensorUnit_right F).symm
  | k + 1, h => by
    rw [passAcross, passAcross_braiding fun i hi => h i (Nat.lt_succ_of_lt hi),
      h k (Nat.lt_succ_self k)]
    exact (braiding_tensor_right_hom F (tensorPow F k) F).symm


/-- The step of `exists_markedInclusion`: one marked point more, and one handle more. -/
theorem exists_markedInclusion_succ [BraidedCategory C] {F : C} {e : 𝟙_ C ⟶ F} {p : F ⊗ F ⟶ F}
    {ε : F ⟶ 𝟙_ C} (hε : e ≫ ε = 𝟙 _) (he : e ▷ F ≫ p = (λ_ F).hom)
    {c c' : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)} {n N : ℕ} (hn : ∀ i < n, c i n = (β_ F F).hom)
    (hN : ∀ i < N, c' i N = (β_ F F).hom)
    (hp : ∀ i j, i < j → j < N + 2 → IsPassing e p e p (c' i j))
    (hb : ∀ i j l, i < j → j < l → l < N + 2 → IsBraided (c' i j) (c' i l) (c' j l))
    {a : tensorPow F n ⟶ tensorPow F N} {r : tensorPow F N ⟶ tensorPow F n} (har : a ≫ r = 𝟙 _)
    (h1 : tensorPowUnit e n ≫ a = tensorPowUnit e N)
    (hm : tensorPowMul (fun _ => p) c n ≫ a = (a ⊗ₘ a) ≫ tensorPowMul (fun _ => p) c' N)
    {f : Fin n → Fin N} (hf : ∀ i, factorIncl e n i ≫ a = factorIncl e N (f i)) :
    ∃ (a : tensorPow F (n + 1) ⟶ tensorPow F (N + 2))
      (r : tensorPow F (N + 2) ⟶ tensorPow F (n + 1)), a ≫ r = 𝟙 _ ∧
        tensorPowUnit e (n + 1) ≫ a = tensorPowUnit e (N + 2) ∧
        tensorPowMul (fun _ => p) c (n + 1) ≫ a =
          (a ⊗ₘ a) ≫ tensorPowMul (fun _ => p) c' (N + 2) ∧
        ∀ i, factorIncl e (n + 1) i ≫ a = factorIncl e (N + 2)
          (Fin.lastCases (Fin.last N).castSucc (fun i => (f i).castSucc.castSucc) i) := by
  let b : ∀ M, tensorPow F M ⟶ tensorPow F (M + 1) := fun M => (ρ_ _).inv ≫ tensorPow F M ◁ e
  let s : tensorPow F (N + 2) ⟶ tensorPow F (N + 1) := tensorPow F (N + 1) ◁ ε ≫ (ρ_ _).hom
  let a₁ : tensorPow F (n + 1) ⟶ tensorPow F (N + 1) := a ▷ F
  let r₁ : tensorPow F (N + 1) ⟶ tensorPow F (n + 1) := r ▷ F
  have hτ : F ◁ a ≫ passAcross c' N N = passAcross c n n ≫ a ▷ F := by
    rw [passAcross_braiding hn, passAcross_braiding hN, braiding_naturality_right]
  have hbm : tensorPowMul (fun _ => p) c' (N + 1) ≫ b (N + 1) =
      (b (N + 1) ⊗ₘ b (N + 1)) ≫ tensorPowMul (fun _ => p) c' (N + 2) :=
    (passingMul_left (isPassing_passAcross c' (N + 1) (N + 1)
      (fun i hi => hp i (N + 1) hi (Nat.lt_succ_self _)) fun i l hil hl =>
        hb i l (N + 1) hil hl (Nat.lt_succ_self _)) he).symm
  have ham : tensorPowMul (fun _ => p) c (n + 1) ≫ a₁ =
      (a₁ ⊗ₘ a₁) ≫ tensorPowMul (fun _ => p) c' (N + 1) := passingMul_whiskerRight a hm hτ
  have hbs : b (N + 1) ≫ s = 𝟙 _ := by
    show ((ρ_ (tensorPow F (N + 1))).inv ≫ tensorPow F (N + 1) ◁ e) ≫
      tensorPow F (N + 1) ◁ ε ≫ (ρ_ (tensorPow F (N + 1))).hom = _
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hε,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
  have hr : a₁ ≫ r₁ = 𝟙 _ := by
    show a ▷ F ≫ r ▷ F = 𝟙 (tensorPow F n ⊗ F)
    rw [← comp_whiskerRight, har, id_whiskerRight]
  have hincl : ∀ {M : ℕ} {X : C} (x : X ⟶ tensorPow F M), x ≫ b M = (ρ_ X).inv ≫ (x ⊗ₘ e) :=
    fun x => by
      rw [MonoidalCategory.tensorHom_def, ← rightUnitor_inv_naturality_assoc]
      rfl
  have hcast : ∀ {M : ℕ} (i : Fin M), factorIncl e M i ≫ b M = factorIncl e (M + 1) i.castSucc :=
    fun i => by
      rw [hincl]
      simp only [factorIncl, Fin.lastCases_castSucc]
      rfl
  have hfac : ∀ i : Fin (n + 1), factorIncl e (n + 1) i ≫ a₁ = factorIncl e (N + 1)
      (Fin.lastCases (Fin.last N) (fun i => (f i).castSucc) i) := fun i => by
    induction i using Fin.lastCases with
    | last =>
      simp only [factorIncl, Fin.lastCases_last]
      show ((λ_ F).inv ≫ tensorPowUnit e n ▷ F) ≫ a ▷ F = _
      rw [Category.assoc, ← comp_whiskerRight, h1]
      rfl
    | cast i =>
      simp only [factorIncl, Fin.lastCases_castSucc]
      show ((ρ_ F).inv ≫ (factorIncl e n i ⊗ₘ e)) ≫ a ▷ F = _
      rw [Category.assoc, tensorHom_comp_whiskerRight, hf]
      rfl
  refine ⟨a₁ ≫ b (N + 1), s ≫ r₁, ?_, ?_, ?_, fun i => ?_⟩
  · rw [Category.assoc, reassoc_of% hbs, hr]
  · have hu : tensorPowUnit e (n + 1) ≫ a₁ = tensorPowUnit e (N + 1) := by
      show ((λ_ _).inv ≫ (tensorPowUnit e n ⊗ₘ e)) ≫ a ▷ F = (λ_ _).inv ≫ (tensorPowUnit e N ⊗ₘ e)
      rw [Category.assoc, tensorHom_comp_whiskerRight, h1]
    rw [reassoc_of% hu, hincl, ← unitors_inv_equal]
    rfl
  · rw [reassoc_of% ham, hbm, tensorHom_comp_tensorHom_assoc]
  · rw [reassoc_of% hfac i]
    refine (hcast _).trans (congrArg (factorIncl e (N + 2)) ?_)
    induction i using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]
    | cast i => simp only [Fin.lastCases_castSucc]

/-- **Marked points as handles.**  When the marked points cross everything by the braiding, the
tensor power of the loops of `g` handles and `m` marked points is a subalgebra of that of `g + m`
handles, and a retract. -/
theorem exists_markedInclusion [BraidedCategory C] {F : C} {e : 𝟙_ C ⟶ F} {p : F ⊗ F ⟶ F}
    {ε : F ⟶ 𝟙_ C} (hε : e ≫ ε = 𝟙 _) (he : e ▷ F ≫ p = (λ_ F).hom)
    {c c' : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)} {g : ℕ} : ∀ {m : ℕ},
    (∀ i j, i < j → j < 2 * g → c i j = c' i j) →
    (∀ i j, i < j → 2 * g ≤ j → j < 2 * g + m → c i j = (β_ F F).hom) →
    (∀ i j, i < 2 * j → g ≤ j → j < g + m → c' i (2 * j) = (β_ F F).hom) →
    (∀ i j, i < j → j < 2 * (g + m) → IsPassing e p e p (c' i j)) →
    (∀ i j l, i < j → j < l → l < 2 * (g + m) → IsBraided (c' i j) (c' i l) (c' j l)) →
    ∃ (a : tensorPow F (2 * g + m) ⟶ tensorPow F (2 * (g + m)))
      (r : tensorPow F (2 * (g + m)) ⟶ tensorPow F (2 * g + m)), a ≫ r = 𝟙 _ ∧
        tensorPowUnit e (2 * g + m) ≫ a = tensorPowUnit e (2 * (g + m)) ∧
        tensorPowMul (fun _ => p) c (2 * g + m) ≫ a =
          (a ⊗ₘ a) ≫ tensorPowMul (fun _ => p) c' (2 * (g + m)) ∧
        ∀ i, factorIncl e (2 * g + m) i ≫ a = factorIncl e (2 * (g + m)) (handleIndex g m i)
  | 0, h₀, _, _, _, _ => by
    refine ⟨𝟙 (tensorPow F (2 * g)), 𝟙 _, Category.comp_id _, Category.comp_id _, ?_, fun i => ?_⟩
    · exact (Category.comp_id _).trans ((tensorPowMul_congr h₀).trans
        ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm)
    · exact (Category.comp_id _).trans
        (congrArg (factorIncl e (2 * g)) (Fin.ext (if_pos i.isLt).symm))
  | m + 1, h₀, h₁, h₂, hp, hb => by
    obtain ⟨a, r, har, ha1, ham, hai⟩ := exists_markedInclusion (m := m) hε he h₀
      (fun i j hij hj hjm => h₁ i j hij hj (by omega))
      (fun i j hij hj hjm => h₂ i j hij hj (by omega)) (fun i j hij hj => hp i j hij (by omega))
      fun i j l hij hjl hl => hb i j l hij hjl (by omega)
    obtain ⟨a', r', h⟩ := exists_markedInclusion_succ hε he
      (fun i hi => h₁ i _ hi (by omega) (by omega))
      (fun i hi => h₂ i (g + m) hi (by omega) (by omega))
      hp hb har ha1 ham hai
    refine ⟨a', r', h.1, h.2.1, h.2.2.1, fun i => (h.2.2.2 i).trans
      (congrArg (factorIncl e (2 * (g + m) + 2)) ?_)⟩
    refine Fin.ext ?_
    change Fin (2 * g + m + 1) at i
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last]
      simp only [handleIndex, Fin.val_castSucc, Fin.val_last]
      rw [if_neg (by omega)]
      omega
    | cast i =>
      rw [Fin.lastCases_castSucc]
      rfl

/-- A class of maps into an algebra that contains the unit and is closed under products contains a
multiplicative map out of a tensor power as soon as it contains its restrictions to the factors. -/
theorem tensorPow_hom_induction {F B : C} [MonObj B] {u : 𝟙_ C ⟶ F} {p : F ⊗ F ⟶ F}
    (hη : u ▷ F ≫ p = (λ_ F).hom) (hη' : F ◁ u ≫ p = (ρ_ F).hom)
    (hμ : p ▷ F ≫ p = (α_ F F F).hom ≫ F ◁ p ≫ p) (c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F))
    (S : ∀ Z : C, Set (Z ⟶ B)) (hS : η[B] ∈ S (𝟙_ C))
    (hmul : ∀ (Y Z : C), ∀ y ∈ S Y, ∀ z ∈ S Z, (y ⊗ₘ z) ≫ μ[B] ∈ S (Y ⊗ Z)) :
    ∀ k, (∀ i j, i < j → j < k → IsPassing u p u p (c i j)) →
      (∀ i j l, i < j → j < l → l < k → IsBraided (c i j) (c i l) (c j l)) →
      ∀ f : tensorPow F k ⟶ B, tensorPowUnit u k ≫ f = η[B] →
        tensorPowMul (fun _ => p) c k ≫ f = (f ⊗ₘ f) ≫ μ[B] →
        (∀ i, factorIncl u k i ≫ f ∈ S F) → f ∈ S (tensorPow F k)
  | 0, _, _, f, h1, _, _ => by
    have hf : f = η[B] := (Category.id_comp f).symm.trans h1
    exact hf ▸ hS
  | k + 1, hc, hb, f, h1, hm, h => by
    have hc' := fun i j hij hj => hc i j hij (Nat.lt_succ_of_lt hj)
    have hb' := fun i j l hij hjl hl => hb i j l hij hjl (Nat.lt_succ_of_lt hl)
    obtain ⟨-, hT, -⟩ := tensorPowMul_laws hη hη' hμ c k hc' hb'
    have hp := isPassing_passAcross c k k (fun i hi => hc i k hi (Nat.lt_succ_self k))
      fun i l hil hl => hb i l k hil hl (Nat.lt_succ_self k)
    let x : tensorPow F k ⟶ tensorPow F (k + 1) := (ρ_ _).inv ≫ tensorPow F k ◁ u
    let y : F ⟶ tensorPow F (k + 1) := (λ_ F).inv ≫ tensorPowUnit u k ▷ F
    have hxy : (x ⊗ₘ y) ≫ tensorPowMul (fun _ => p) c (k + 1) = 𝟙 _ := incl_mul_incl hp hT hη
    have hxx : (x ⊗ₘ x) ≫ tensorPowMul (fun _ => p) c (k + 1) =
        tensorPowMul (fun _ => p) c k ≫ x := passingMul_left hp hη
    have hincl : ∀ {X : C} (j : X ⟶ tensorPow F k), j ≫ x = (ρ_ X).inv ≫ (j ⊗ₘ u) := fun j => by
      rw [MonoidalCategory.tensorHom_def, ← Category.assoc, ← rightUnitor_inv_naturality,
        Category.assoc]
      rfl
    have hy : y ≫ f ∈ S F := by
      simpa only [factorIncl, Fin.lastCases_last] using h (Fin.last k)
    have hx : x ≫ f ∈ S (tensorPow F k) := by
      refine tensorPow_hom_induction hη hη' hμ c S hS hmul k hc' hb' _ ?_ ?_ fun i => ?_
      · rw [← Category.assoc, hincl, ← unitors_inv_equal]
        exact h1
      · rw [← Category.assoc, ← hxx, Category.assoc, hm, ← Category.assoc,
          MonoidalCategory.tensorHom_comp_tensorHom]
      · have hi := h i.castSucc
        simp only [factorIncl, Fin.lastCases_castSucc] at hi
        rw [← Category.assoc, hincl]
        exact hi
    have key : f = (x ≫ f ⊗ₘ y ≫ f) ≫ μ[B] := by
      rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, ← hm, ← Category.assoc, hxy]
      exact (Category.id_comp f).symm
    rw [key]
    exact hmul _ _ _ hx _ hy

variable [BraidedCategory C] [RightRigidCategory C]

omit [RightRigidCategory C] in
/-- The coend has a counit, which is the evaluation on every object. -/
theorem exists_counit (F : CoendAlgebra C) : ∃ ε : F.X ⟶ 𝟙_ C, F.one ≫ ε = 𝟙 _ := by
  obtain ⟨ε, hε, -⟩ := F.universal (𝟙_ C) (fun V _ => ε_ V (Vᘁ : C))
    fun V W _ _ f => rightAdjointMate_comp_evaluation f
  refine ⟨ε, ?_⟩
  rw [F.one_eq, Category.assoc, hε, unitors_inv_equal]
  exact Iso.inv_hom_id (ρ_ (𝟙_ C))

variable [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- **The loop algebra with marked points is a subalgebra of one with more handles**, and a retract:
the loops around the marked points become the first loops of the further handles. -/
theorem exists_graphAlgebra_inclusion (F : CoendAlgebra C) (g m : ℕ) :
    ∃ (a : graphAlgebra F g m ⟶ graphAlgebra F (g + m))
      (r : (graphAlgebra F (g + m)).X ⟶ (graphAlgebra F g m).X), a.hom ≫ r = 𝟙 _ ∧
        ∀ i V, generator (graphPattern g m) F i V ≫ a.hom =
          generator (graphPattern (g + m) 0) F (handleIndex g m i) V := by
  obtain ⟨ε, hε⟩ := exists_counit F
  have h₀ : ∀ i j, i < j → j < 2 * g →
      (graphPattern g m).crossing F.linkedCrossing F.nestedCrossing i j =
        (graphPattern (g + m) 0).crossing F.linkedCrossing F.nestedCrossing i j :=
    fun i j hij hj => by
      rw [crossing_graphPattern _ _ hij (by omega), crossing_graphPattern _ _ hij (by omega)]
      exact if_congr (and_congr_right fun _ => by omega) rfl rfl
  obtain ⟨a, r, har, h1, hm, hi⟩ := exists_markedInclusion hε F.one_mul h₀
    (fun i j hij hj hjm => by rw [crossing_graphPattern _ _ hij hjm, if_neg (by omega)])
    (fun i j hij hj hjm => by
      rw [crossing_graphPattern _ _ hij (by omega), if_neg (by omega)])
    (fun i j hij hj => isPassing_crossing F (graphPattern (g + m) 0) (i := ⟨i, by omega⟩)
      (j := ⟨j, hj⟩) (by simp [Fin.ext_iff, hij.ne]))
    fun i j l hij hjl hl => isBraided_crossing F (graphPattern (g + m) 0) (i := ⟨i, by omega⟩)
      (j := ⟨j, by omega⟩) (l := ⟨l, hl⟩) (by simp [Fin.ext_iff, hij.ne])
      (by simp [Fin.ext_iff, (hij.trans hjl).ne]) (by simp [Fin.ext_iff, hjl.ne])
  have : @IsMonHom C _ _ (graphAlgebra F g m).X (graphAlgebra F (g + m)).X _ _ a := ⟨h1, hm⟩
  exact ⟨⟨a⟩, r, har, fun i V => (Category.assoc _ _ _).trans (congrArg _ (hi i))⟩

omit [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- Maps out of the coend are determined by their restrictions to the matrices of all objects. -/
theorem coend_hom_ext (F : CoendAlgebra C) {B : C} {f f' : F.X ⟶ B}
    (h : ∀ V : C, F.ι V ≫ f = F.ι V ≫ f') : f = f' := by
  refine F.hom_ext fun V d => ?_
  have hd := @CoendAlgebra.dinatural C _ _ _ F V V (RightRigidCategory.rightDual V) d (𝟙 V)
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] at hd
  rw [← hd, Category.assoc, Category.assoc, h]

end FurtherTheory.AGS
