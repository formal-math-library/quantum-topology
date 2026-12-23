/-
The foams of the steps between two blocks are visible in the colouring model.
-/
import Canon.Lemmas.FoamCategories.Bending.BentRelations
import Canon.Lemmas.FoamCategories.Comparison.InvisibleFoams
import Canon.Lemmas.FoamCategories.Comparison.LatticeSpan
import Canon.Lemmas.FoamCategories.Comparison.TurnValues
import Canon.Lemmas.FoamCategories.Invariance.StringCells
import Canon.Lemmas.FoamCategories.Rickard.BlocksValues
import Canon.Lemmas.FoamCategories.SymModel.LayerGroups

/-!
# The steps between two blocks are not zero

At weights with at most `n` in total the foams of a cup and of a cap between two words are seen by
the colouring model.

* `FoamCat.exists_modelOp_gen_ne_zero`: a layer whose generator is seen at every colouring is
  seen.
* `FoamCat.exists_modelOp_capGen_ne_zero`, `FoamCat.exists_modelOp_cupGen_ne_zero`: cups and caps.
* `FoamCat.exists_modelOp_capStep_ne_zero`, `FoamCat.exists_modelOp_cupStep_ne_zero`: the steps
  between two blocks, between their idempotents.
* `FoamCat.foamQuotMap_capStep_ne_zero`, `FoamCat.foamQuotMap_cupStep_ne_zero`: so their maps of
  bimodules are not zero.
-/

noncomputable section

namespace FoamCat

open CategoryTheory PresentedBicategory SymModel KacMoody

section Whiskered

variable {K : Type*} [Field K] {n : ℕ} {x : Fin n → K}

/-- A foam that is seen from every colouring of the web on its right is seen inside a larger
web. -/
theorem exists_stateOp_whisk_ne_zero {o : Option (List ℕ)} {u y v : List WebStep}
    {c : List (Finset (Fin n))} (hc : disjointOk o c) (hv : wordAct (webAct n) v o ≠ none)
    (hu : wordAct (webAct n) u (wordAct (webAct n) v o) ≠ none) {f : FoamCell K}
    (hf : ∀ c₁, disjointOk (wordAct (webAct n) v o) c₁ →
      ∃ t, IsPath (succStep webSucc) y c₁ c₁ t ∧
        stateOp (foamLoc x) f (Finsupp.single t 1) ≠ 0) :
    ∃ s ∈ disjointStates o (u ++ y ++ v),
      stateOp (foamLoc x) (whisk K u v f) (Finsupp.single s 1) ≠ 0 := by
  obtain ⟨c₁, sv, hsv⟩ := exists_isPath_of_disjointOk hc hv
  have hc₁ := stepsAllowed_disjointOk.ok_of_isPath hc hsv
  obtain ⟨c₂, su, hsu⟩ := exists_isPath_of_disjointOk hc₁ hu
  obtain ⟨t, ht, hne⟩ := hf c₁ hc₁
  obtain ⟨post, rfl⟩ := hsv.exists_cons
  obtain ⟨pre, rfl⟩ := hsu.exists_concat
  obtain ⟨t₀, rfl⟩ := ht.exists_concat
  refine ⟨pre ++ (t₀ ++ [c₁]) ++ post, ⟨c, c₂, hc, ?_⟩, ?_⟩
  · rw [List.append_assoc u]
    exact isPath_append.2 ⟨c₁, pre, t₀ ++ [c₁] ++ post, hsu,
      isPath_append.2 ⟨c₁, t₀, c₁ :: post, ht, hsv, by simp⟩, by simp⟩
  · have hpre : pre.length = u.length := by simpa using hsu.length_eq
    have hpost : post.length = v.length := by simpa using hsv.length_eq
    have e := LinearMap.congr_fun (stateOp_whisk_comp_embed (foamLoc x) u v hpre hpost f)
      (Finsupp.single (t₀ ++ [c₁]) 1)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, embed_single] at e
    rw [e]
    intro h
    refine hne (Finsupp.mapDomain_injective (f := fun t => pre ++ t ++ post)
      (fun a b hab => List.append_cancel_left (List.append_cancel_right hab)) ?_)
    exact h.trans Finsupp.mapDomain_zero.symm

end Whiskered

section Relations

universe u v w

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {Q : I → I → MvPolynomial (Fin 2) k} [hcore : HasCoreRel α Q R] {ε : ℤˣ} {i : I} {lam : X}
  {a b : ℕ} (hQ0 : Q i i = 0)

include hQ0

/-- If the cap between two blocks follows from the relations between their idempotents, so does
the cap between their words. -/
theorem capGen_mem_of_capStep_mem
    (h : seqIdem k α lam (twoBlock ε i (a + 1) (b + 1)) [] * capDiagram k α lam ε i a b *
        seqIdem k α lam (twoBlock ε i a b) [] ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
        (plainWord (twoBlock ε i (a + 1) (b + 1))) (plainWord (twoBlock ε i a b))) :
    gen k α lam (List.replicate a (ε, i)) (capGen ε i) (List.replicate b (-ε, i)) ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
        (List.replicate a (ε, i) ++ [(ε, i), (-ε, i)] ++ List.replicate b (-ε, i))
        (List.replicate a (ε, i) ++ List.replicate b (-ε, i)) := by
  have hw₀ : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i a b) =
      lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i (a + 1) (b + 1)) := by
    simp [wtDiv_twoBlock]
  refine capGen_mem_of_capCell_eq_zero hQ0 rfl hw₀ ?_
  rw [← divIdem_capCell_divIdem hQ0 rfl hw₀]
  unfold KacMoody.divIdem capCell
  erw [cell_comp_cell, cell_eq_zero_iff]
  rw [mul_assoc] at h
  exact h

/-- If the cup between two blocks follows from the relations between their idempotents, so does
the cup between their words. -/
theorem cupGen_mem_of_cupStep_mem
    (h : seqIdem k α lam (twoBlock ε i a b) [] * cupDiagram k α lam ε i a b *
        seqIdem k α lam (twoBlock ε i (a + 1) (b + 1)) [] ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
        (plainWord (twoBlock ε i a b)) (plainWord (twoBlock ε i (a + 1) (b + 1)))) :
    gen k α lam (List.replicate a (ε, i)) (cupGen ε i) (List.replicate b (-ε, i)) ∈
      ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam
        (List.replicate a (ε, i) ++ List.replicate b (-ε, i))
        (List.replicate a (ε, i) ++ [(ε, i), (-ε, i)] ++ List.replicate b (-ε, i)) := by
  have hw₀ : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i a b) =
      lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i (a + 1) (b + 1)) := by
    simp [wtDiv_twoBlock]
  refine cupGen_mem_of_cupCell_eq_zero hQ0 rfl hw₀ ?_
  unfold KacMoody.divIdem cupCell
  erw [cell_comp_cell, cell_eq_zero_iff]
  rw [mul_assoc] at h
  exact h

end Relations

section Layers

variable {k : Type} [Field k] {K : Type*} [Field K] [Algebra k K] {n m : ℕ} {x : Fin n → K}
  {lam : Fin m → ℤ} {u v : List (Letter (Fin (m - 1)))}

/-- The erased labels of a bounded weight with total at most `n` have colourings. -/
theorem exists_disjointOk_weightLabels (h : IsBounded n lam) (htot : (labels lam).sum ≤ n) :
    ∃ c : List (Finset (Fin n)), disjointOk (weightLabels n lam) c := by
  have hs : (eraseZeros (labels lam)).sum ≤ n := by
    refine le_of_eq_of_le ?_ htot
    induction labels lam with
    | nil => rfl
    | cons a l ih => by_cases ha : a = 0 <;> simp_all [eraseZeros]
  obtain ⟨c, ⟨⟨_, e, hc⟩, hd⟩, -⟩ := exists_disjointOk hs
  cases e
  exact ⟨c, ⟨_, if_pos h, hc⟩, hd⟩

/-- **A layer whose generator is seen at every colouring is seen.** -/
theorem exists_modelOp_gen_ne_zero (htot : (labels lam).sum ≤ n)
    {g : (Fin m → ℤ) → Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ))}
    {d d' : List (Letter (Fin (m - 1)))} (hdom : ∀ mu, (g mu).dom leftDom = d)
    (hcod : ∀ mu, (g mu).cod leftCod = d')
    (hd : WordBounded n (u ++ d ++ v) lam) (hd' : WordBounded n (u ++ d' ++ v) lam)
    (hkeep : wordAct (act (glRoot m)) d (wordAct (act (glRoot m)) v lam) =
      wordAct (act (glRoot m)) v lam)
    (hg : ∀ c, disjointOk (weightLabels n (wordAct (act (glRoot m)) v lam)) c →
      ∃ t, IsPath (succStep webSucc) (rungWord n d (wordAct (act (glRoot m)) v lam)) c c t ∧
        modelOp x (generatorFoam k (g (wordAct (act (glRoot m)) v lam))) (Finsupp.single t 1) ≠
          0) :
    ∃ s ∈ disjointStates (weightLabels n lam) (rungWord n (u ++ d ++ v) lam),
      modelOp x (diagramFoam n k lam (gen k (glRoot m) lam u g v)) (Finsupp.single s 1) ≠ 0 := by
  have hlow : WordBounded n (d ++ v) lam := by
    rw [List.append_assoc] at hd
    exact ((Translation.good_append _ u).1 hd).1
  have hlow' : WordBounded n (d' ++ v) lam := by
    rw [List.append_assoc] at hd'
    exact ((Translation.good_append _ u).1 hd').1
  have hv : WordBounded n v lam := ((Translation.good_append v d).1 hlow).1
  rw [List.append_assoc] at hd
  have hu := ((Translation.good_append _ u).1 hd).2
  rw [wordAct_append, hkeep] at hu
  set mu := wordAct (act (glRoot m)) v lam with hmu
  have hfoam : diagramFoam n k lam (gen k (glRoot m) lam u g v) =
      whisk k (rungWord n u mu) (rungWord n v lam) (generatorFoam k (g mu)) := by
    rw [gen, diagramFoam_ι, if_pos (by simp only [hdom, hcod]; exact ⟨hlow, hlow'⟩)]
    simp only [hdom, wordAct_append, ← hmu, hkeep]
  have hword : rungWord n (u ++ d ++ v) lam =
      rungWord n u mu ++ rungWord n d mu ++ rungWord n v lam := by
    rw [List.append_assoc, rungWord_append, rungWord_append, wordAct_append, ← hmu, hkeep,
      List.append_assoc]
  have hact : wordAct (webAct n) (rungWord n v lam) (weightLabels n lam) = weightLabels n mu :=
    wordAct_rungWord_of_bounded hv
  obtain ⟨c, hc⟩ := exists_disjointOk_weightLabels (n := n) hv.source htot
  rw [hword, hfoam, modelOp, BaseChange.map_whisk (fun _ => FreeAlgebra.lift_ι_apply _ _)]
  refine exists_stateOp_whisk_ne_zero hc ?_ ?_ fun c₁ hc₁ => hg c₁ (hact ▸ hc₁)
  · rw [hact, weightLabels, if_pos hu.source]
    simp
  · rw [hact, wordAct_rungWord_of_bounded hu, weightLabels, if_pos hu.target]
    simp

/-- **A cap between two words is seen.** -/
theorem exists_modelOp_capGen_ne_zero (hx : Function.Injective x) (htot : (labels lam).sum ≤ n)
    (ε : ℤˣ) (i : Fin (m - 1)) (hd : WordBounded n (u ++ [(ε, i), (-ε, i)] ++ v) lam) :
    ∃ s ∈ disjointStates (weightLabels n lam) (rungWord n (u ++ [(ε, i), (-ε, i)] ++ v) lam),
      modelOp x (diagramFoam n k lam (gen k (glRoot m) lam u (capGen ε i) v))
        (Finsupp.single s 1) ≠ 0 := by
  have hkeep : ∀ mu : Fin m → ℤ, wordAct (act (glRoot m)) [(ε, i), (-ε, i)] mu = mu := fun mu => by
    simp [wordAct_cons, wordAct_nil, act]
  have hd₁ := hd
  rw [List.append_assoc] at hd₁
  obtain ⟨hlow, hu⟩ := (Translation.good_append _ u).1 hd₁
  obtain ⟨hv, hturn⟩ := (Translation.good_append v _).1 hlow
  rw [wordAct_append, hkeep] at hu
  refine exists_modelOp_gen_ne_zero (d' := []) htot (fun mu => ?_) (fun mu => ?_) hd
    (by rw [List.append_nil]; exact (Translation.good_append v u).2 ⟨hv, hu⟩) (hkeep _)
    fun c hc => ?_
  · rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp [capGen, Gen.counit, Gen.lcounit, Gen.extra, Gen.dom, leftDom]
  · rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp [capGen, Gen.counit, Gen.lcounit, Gen.extra, Gen.cod, leftCod]
  set mu := wordAct (act (glRoot m)) v lam
  have h₀ : IsBounded n mu := hturn.source
  have h₁ : IsBounded n (act (glRoot m) (-ε, i) mu) := hturn.1.2
  have h₂ : IsBounded n (act (glRoot m) (ε, i) (act (glRoot m) (-ε, i) mu)) := hturn.2
  rw [show [(ε, i), (-ε, i)] = [(ε, i)] ++ [(-ε, i)] from rfl, rungWord_append, wordAct_cons,
    wordAct_nil]
  rw [weightLabels, if_pos h₀] at hc
  rcases Int.units_eq_one_or ε with rfl | rfl
  · obtain ⟨L, a, b, R, hcut, hL, -, -⟩ := exists_cut_neg i h₀ h₁
    obtain ⟨w₁, d₁⟩ := rungWord_of_cut_neg hL hcut h₀ h₁
    obtain ⟨w₂, -⟩ := rungWord_of_cut hL d₁ h₁ h₂
    rw [hcut, show L ++ (a + 1) :: b :: R = L ++ [a + 1, b] ++ R by simp] at hc
    obtain ⟨t, ht, hne⟩ := exists_stateOp_capEFFoam_ne_zero hx hc
    refine ⟨t, by rw [w₁, w₂]; exact ht, ?_⟩
    rw [capGen, if_pos rfl, (capEFImage_of_cut k hL hcut).1, modelOp, map_smul,
      ← algebraMap_smul K, map_smul, LinearMap.smul_apply, capEFFoam, map_mul,
      BaseChange.map_placed (fun _ => FreeAlgebra.lift_ι_apply _ _),
      BaseChange.map_placed (fun _ => FreeAlgebra.lift_ι_apply _ _)]
    exact smul_ne_zero (by simp) hne
  · simp only [neg_neg] at h₁ h₂ ⊢
    obtain ⟨L, a, b, R, hcut, hL, -, -⟩ := exists_cut i h₀ h₁
    obtain ⟨w₁, d₁⟩ := rungWord_of_cut hL hcut h₀ h₁
    obtain ⟨w₂, -⟩ := rungWord_of_cut_neg hL d₁ h₁ h₂
    rw [hcut, show L ++ a :: (b + 1) :: R = L ++ [a, b + 1] ++ R by simp] at hc
    obtain ⟨t, ht, hne⟩ := exists_stateOp_capFEFoam_ne_zero hx hc
    refine ⟨t, by rw [w₁, w₂]; exact ht, ?_⟩
    rw [capGen, if_neg (by decide), (cupFEImage_of_cut k hL hcut).2, modelOp, map_smul,
      ← algebraMap_smul K, map_smul, LinearMap.smul_apply, capFEFoam, map_mul,
      BaseChange.map_placed (fun _ => FreeAlgebra.lift_ι_apply _ _),
      BaseChange.map_placed (fun _ => FreeAlgebra.lift_ι_apply _ _)]
    exact smul_ne_zero (by simp) hne

/-- **A cup between two words is seen.** -/
theorem exists_modelOp_cupGen_ne_zero (hx : Function.Injective x) (htot : (labels lam).sum ≤ n)
    (ε : ℤˣ) (i : Fin (m - 1)) (hd : WordBounded n (u ++ [(ε, i), (-ε, i)] ++ v) lam) :
    ∃ s ∈ disjointStates (weightLabels n lam) (rungWord n (u ++ [] ++ v) lam),
      modelOp x (diagramFoam n k lam (gen k (glRoot m) lam u (cupGen ε i) v))
        (Finsupp.single s 1) ≠ 0 := by
  have hkeep : ∀ mu : Fin m → ℤ, wordAct (act (glRoot m)) [(ε, i), (-ε, i)] mu = mu := fun mu => by
    simp [wordAct_cons, wordAct_nil, act]
  have hd₁ := hd
  rw [List.append_assoc] at hd₁
  obtain ⟨hlow, hu⟩ := (Translation.good_append _ u).1 hd₁
  obtain ⟨hv, hturn⟩ := (Translation.good_append v _).1 hlow
  rw [wordAct_append, hkeep] at hu
  refine exists_modelOp_gen_ne_zero htot (fun mu => ?_) (fun mu => ?_)
    (by rw [List.append_nil]; exact (Translation.good_append v u).2 ⟨hv, hu⟩) hd rfl
    fun c hc => ?_
  · rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp [cupGen, Gen.unit, Gen.lunit, Gen.extra, Gen.dom, leftDom]
  · rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp [cupGen, Gen.unit, Gen.lunit, Gen.extra, Gen.cod, leftCod]
  set mu := wordAct (act (glRoot m)) v lam
  have h₀ : IsBounded n mu := hturn.source
  have h₁ : IsBounded n (act (glRoot m) (-ε, i) mu) := hturn.1.2
  rw [weightLabels, if_pos h₀] at hc
  refine ⟨[c], ⟨rfl, rfl⟩, ?_⟩
  rcases Int.units_eq_one_or ε with rfl | rfl
  · obtain ⟨L, a, b, R, hcut, hL, -, -⟩ := exists_cut_neg i h₀ h₁
    rw [hcut, show L ++ (a + 1) :: b :: R = L ++ [a + 1, b] ++ R by simp] at hc
    rw [cupGen, if_pos rfl, (capEFImage_of_cut k hL hcut).2, modelOp, map_smul,
      ← algebraMap_smul K, map_smul, LinearMap.smul_apply, cupEFFoam, map_mul,
      BaseChange.map_placed (fun _ => FreeAlgebra.lift_ι_apply _ _),
      BaseChange.map_placed (fun _ => FreeAlgebra.lift_ι_apply _ _)]
    exact smul_ne_zero (by simp) (stateOp_cupEFFoam_ne_zero hx hc)
  · simp only [neg_neg] at h₁
    obtain ⟨L, a, b, R, hcut, hL, -, -⟩ := exists_cut i h₀ h₁
    rw [hcut, show L ++ a :: (b + 1) :: R = L ++ [a, b + 1] ++ R by simp] at hc
    rw [cupGen, if_neg (by decide), (cupFEImage_of_cut k hL hcut).1, modelOp, map_smul,
      ← algebraMap_smul K, map_smul, LinearMap.smul_apply, cupFEFoam, map_mul,
      BaseChange.map_placed (fun _ => FreeAlgebra.lift_ι_apply _ _),
      BaseChange.map_placed (fun _ => FreeAlgebra.lift_ι_apply _ _)]
    exact smul_ne_zero (by simp) (stateOp_cupFEFoam_ne_zero hx hc)

/-- The relations of `gl_m` are invisible. -/
theorem modelOp_diagramFoam_rel_eq_zero (hx : Function.Injective x) {mu : Fin m → ℤ}
    {d d' : List (Letter (Fin (m - 1)))} {ρ : GlCell k m} (hd : WordBounded n d mu)
    (hd' : WordBounded n d' mu) (hρ : ρ ∈ coreRel k (glRoot m) (glQ k m) mu d d' ∪
      extendedRel k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m) mu d d')
    (hmem : ρ ∈ glCells k mu d d') {s : List (List (Finset (Fin n)))}
    (hs : s ∈ disjointStates (weightLabels n mu) (rungWord n d mu)) :
    modelOp x (diagramFoam n k mu ρ) (Finsupp.single s 1) = 0 := by
  have h := respectsRelations mu d d' ρ hd hd' hρ hmem
  rw [FoamEq, sub_zero] at h
  exact modelOp_eq_zero_of_mem_ideal
    (ideal_le_of_rel_subset (foamRel_subset_invisibleRel hx) _ _ _ h)
    (Finsupp.single_mem_supported K _ hs)

variable (k n x) in
/-- The relations of `gl_m` with the diagrams that have invisible foams. -/
def invisibleGlRel (mu : Fin m → ℤ) (d d' : List (Letter (Fin (m - 1)))) : Set (GlCell k m) :=
  (coreRel k (glRoot m) (glQ k m) mu d d' ∪
      extendedRel k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m) mu d d') ∪
    {ρ | ∀ s ∈ disjointStates (weightLabels n mu) (rungWord n d mu),
      modelOp x (diagramFoam n k mu ρ) (Finsupp.single s 1) = 0}

/-- Diagrams that follow from those with invisible foams have invisible foams. -/
theorem modelOp_eq_zero_of_mem_invisibleGlRel (hx : Function.Injective x)
    {d d' : List (Letter (Fin (m - 1)))} {γ : GlCell k m}
    (hγ : γ ∈ ideal k (act (glRoot m)) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (invisibleGlRel k n x) lam d d') {s : List (List (Finset (Fin n)))}
    (hs : s ∈ disjointStates (weightLabels n lam) (rungWord n d lam)) :
    modelOp x (diagramFoam n k lam γ) (Finsupp.single s 1) = 0 := by
  refine modelOp_diagramFoam_eq_zero hx (fun mu a b ρ ha hb h hρ t ht => ?_) hγ
    (Finsupp.single_mem_supported K _ hs)
  rcases h with h | h
  · exact modelOp_diagramFoam_rel_eq_zero hx ha hb h hρ ht
  · exact h t ht

variable (ε : ℤˣ) (i : Fin (m - 1)) (a b : ℕ)

/-- The cap between two blocks goes between their words. -/
theorem capStep_mem_cells (lam : Fin m → ℤ) (ε : ℤˣ) (i : Fin (m - 1)) (a b : ℕ) :
    seqIdem k (glRoot m) lam (twoBlock ε i (a + 1) (b + 1)) [] *
        capDiagram k (glRoot m) lam ε i a b * seqIdem k (glRoot m) lam (twoBlock ε i a b) [] ∈
      glCells k lam (plainWord (twoBlock ε i (a + 1) (b + 1))) (plainWord (twoBlock ε i a b)) := by
  refine mul_mem_cells (mul_mem_cells (seqIdem_mem_cells_twoBlock lam ε _ _) ?_)
    (seqIdem_mem_cells_twoBlock lam ε _ _)
  rw [plainWord_twoBlock, plainWord_twoBlock]
  exact capDiagram_mem_cells lam ε i a b

/-- The cup between two blocks goes between their words. -/
theorem cupStep_mem_cells (lam : Fin m → ℤ) (ε : ℤˣ) (i : Fin (m - 1)) (a b : ℕ) :
    seqIdem k (glRoot m) lam (twoBlock ε i a b) [] * cupDiagram k (glRoot m) lam ε i a b *
        seqIdem k (glRoot m) lam (twoBlock ε i (a + 1) (b + 1)) [] ∈
      glCells k lam (plainWord (twoBlock ε i a b)) (plainWord (twoBlock ε i (a + 1) (b + 1))) := by
  refine mul_mem_cells (mul_mem_cells (seqIdem_mem_cells_twoBlock lam ε _ _) ?_)
    (seqIdem_mem_cells_twoBlock lam ε _ _)
  rw [plainWord_twoBlock, plainWord_twoBlock]
  exact cupDiagram_mem_cells lam ε i a b

/-- **The cap between two blocks, between their idempotents, is seen.** -/
theorem exists_modelOp_capStep_ne_zero (hx : Function.Injective x) (htot : (labels lam).sum ≤ n)
    (hd : WordBounded n (plainWord (twoBlock ε i (a + 1) (b + 1))) lam) :
    ∃ s ∈ disjointStates (weightLabels n lam)
        (rungWord n (plainWord (twoBlock ε i (a + 1) (b + 1))) lam),
      modelOp x (diagramFoam n k lam (seqIdem k (glRoot m) lam (twoBlock ε i (a + 1) (b + 1)) [] *
        capDiagram k (glRoot m) lam ε i a b * seqIdem k (glRoot m) lam (twoBlock ε i a b) []))
        (Finsupp.single s 1) ≠ 0 := by
  by_contra! h0
  have : HasCoreRel (glRoot m) (glQ k m) (invisibleGlRel k n x) :=
    ⟨fun _ _ _ => Set.subset_union_left.trans Set.subset_union_left⟩
  have hQ : glQ k m i i = 0 := if_pos rfl
  rw [plainWord_twoBlock, ← replicate_pair] at hd
  obtain ⟨s, hs, hne⟩ := exists_modelOp_capGen_ne_zero (k := k) hx htot ε i hd
  exact hne (modelOp_eq_zero_of_mem_invisibleGlRel hx
    (capGen_mem_of_capStep_mem (R := invisibleGlRel k n x) hQ
      (mem_ideal_of_mem (Or.inr h0) (capStep_mem_cells lam ε i a b))) hs)

/-- **The cup between two blocks, between their idempotents, is seen.** -/
theorem exists_modelOp_cupStep_ne_zero (hx : Function.Injective x) (htot : (labels lam).sum ≤ n)
    (hd : WordBounded n (plainWord (twoBlock ε i (a + 1) (b + 1))) lam) :
    ∃ s ∈ disjointStates (weightLabels n lam) (rungWord n (plainWord (twoBlock ε i a b)) lam),
      modelOp x (diagramFoam n k lam (seqIdem k (glRoot m) lam (twoBlock ε i a b) [] *
        cupDiagram k (glRoot m) lam ε i a b * seqIdem k (glRoot m) lam
          (twoBlock ε i (a + 1) (b + 1)) []))
        (Finsupp.single s 1) ≠ 0 := by
  by_contra! h0
  have : HasCoreRel (glRoot m) (glQ k m) (invisibleGlRel k n x) :=
    ⟨fun _ _ _ => Set.subset_union_left.trans Set.subset_union_left⟩
  have hQ : glQ k m i i = 0 := if_pos rfl
  rw [plainWord_twoBlock, ← replicate_pair] at hd
  obtain ⟨s, hs, hne⟩ := exists_modelOp_cupGen_ne_zero (k := k) hx htot ε i hd
  rw [List.append_nil] at hs
  exact hne (modelOp_eq_zero_of_mem_invisibleGlRel hx
    (cupGen_mem_of_cupStep_mem (R := invisibleGlRel k n x) hQ
      (mem_ideal_of_mem (Or.inr h0) (cupStep_mem_cells lam ε i a b))) hs)

section Maps

variable [CharZero k] {l l' : List ℕ} (hl : l.sum ≤ n)
  (hlam : weightLabels n lam = some l) (N : ℕ)

include hlam

/-- **The map of bimodules of the cap between two blocks is not zero.** -/
theorem foamQuotMap_capStep_ne_zero (hx : AlgebraicIndependent k x)
    (htot : (labels lam).sum ≤ n)
    (hd : WordBounded n (plainWord (twoBlock ε i (a + 1) (b + 1))) lam)
    (h : wordAct (webAct n) (rungWord n (plainWord (twoBlock ε i (a + 1) (b + 1))) lam) (some l) =
      some l')
    (h' : wordAct (webAct n) (rungWord n (plainWord (twoBlock ε i a b)) lam) (some l) = some l')
    (hm : diagramFoam n k lam (seqIdem k (glRoot m) lam (twoBlock ε i (a + 1) (b + 1)) [] *
        capDiagram k (glRoot m) lam ε i a b * seqIdem k (glRoot m) lam (twoBlock ε i a b) []) ∈
      cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l)
        (rungWord n (plainWord (twoBlock ε i (a + 1) (b + 1))) lam)
        (rungWord n (plainWord (twoBlock ε i a b)) lam)) :
    foamQuotMap h h' hx hl N _ hm ≠ 0 := fun h0 => by
  obtain ⟨s, hs, hne⟩ := exists_modelOp_capStep_ne_zero (k := k) ε i a b hx.injective htot hd
  exact hne (modelOp_single_eq_zero_of_foamQuotMap_eq_zero h0 (hlam ▸ hs))

/-- **The map of bimodules of the cup between two blocks is not zero.** -/
theorem foamQuotMap_cupStep_ne_zero (hx : AlgebraicIndependent k x)
    (htot : (labels lam).sum ≤ n)
    (hd : WordBounded n (plainWord (twoBlock ε i (a + 1) (b + 1))) lam)
    (h : wordAct (webAct n) (rungWord n (plainWord (twoBlock ε i a b)) lam) (some l) = some l')
    (h' : wordAct (webAct n) (rungWord n (plainWord (twoBlock ε i (a + 1) (b + 1))) lam) (some l) =
      some l')
    (hm : diagramFoam n k lam (seqIdem k (glRoot m) lam (twoBlock ε i a b) [] *
        cupDiagram k (glRoot m) lam ε i a b * seqIdem k (glRoot m) lam
          (twoBlock ε i (a + 1) (b + 1)) []) ∈
      cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l)
        (rungWord n (plainWord (twoBlock ε i a b)) lam)
        (rungWord n (plainWord (twoBlock ε i (a + 1) (b + 1))) lam)) :
    foamQuotMap h h' hx hl N _ hm ≠ 0 := fun h0 => by
  obtain ⟨s, hs, hne⟩ := exists_modelOp_cupStep_ne_zero (k := k) ε i a b hx.injective htot hd
  exact hne (modelOp_single_eq_zero_of_foamQuotMap_eq_zero h0 (hlam ▸ hs))

end Maps

end Layers

end FoamCat

end
