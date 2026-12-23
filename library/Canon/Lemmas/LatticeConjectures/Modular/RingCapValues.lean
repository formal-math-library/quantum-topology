/-
The values of the caps of a vertex with rings on chains of its corners.
-/
import Canon.Lemmas.LatticeConjectures.Modular.CapValue
import Canon.Lemmas.LatticeConjectures.Modular.PairCaps
import Canon.Lemmas.LatticeConjectures.Modular.RingCaps
import Canon.Lemmas.LatticeConjectures.Modular.SheetValue

/-!
# The caps of a vertex with rings, on chains

After killing, each corner of a vertex with rings is capped together with the ends of the rings
beside it. On the blocks of chains in the two sheets such a cap is zero unless the chains on a leg
are those of its ring, and then the coupling of the chains of the corner times the dimension of
the gap on its left, the ring scale and the spins of the rims.

## Main results

* `LatticeConjectures.Modular.qtrace_firstCap`, `LatticeConjectures.Modular.qtrace_middleCap`,
  `LatticeConjectures.Modular.qtrace_lastCap`: the three values.
-/

open CategoryTheory MonoidalCategory FusionTheory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u w

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)

/-- Multiples of the two sheets are a multiple of their product. -/
theorem tensor_map_smul {p q : T.Obj × T.Obj} (x y : ℂ) (f : p.1 ⟶ q.1) (g : p.2 ⟶ q.2) :
    (tensor T.Obj).map (X := p) (Y := q) (x • f, y • g) =
      (x * y) • (tensor T.Obj).map (X := p) (Y := q) (f, g) := by
  change (x • f) ⊗ₘ (y • g) = (x * y) • (f ⊗ₘ g)
  rw [smul_tensorHom, tensorHom_smul, smul_smul]

/-- Paired caps are linear in the second cap. -/
theorem pairCap_smul {k' k : T.Obj × T.Obj} (r : ℂ)
    (κ' : letI := B.braidedCategory; (tensor T.Obj).obj k' ⟶ 𝟙_ T.Obj)
    (κ : letI := B.braidedCategory; (tensor T.Obj).obj k ⟶ 𝟙_ T.Obj) :
    letI := B.braidedCategory
    pairCap κ' (r • κ) = r • pairCap κ' κ := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  simp only [pairCap, tensorHom_smul, Linear.smul_comp, Linear.comp_smul]

/-- Paired caps are linear in the first cap. -/
theorem smul_pairCap {k' k : T.Obj × T.Obj} (r : ℂ)
    (κ' : letI := B.braidedCategory; (tensor T.Obj).obj k' ⟶ 𝟙_ T.Obj)
    (κ : letI := B.braidedCategory; (tensor T.Obj).obj k ⟶ 𝟙_ T.Obj) :
    letI := B.braidedCategory
    pairCap (r • κ') κ = r • pairCap κ' κ := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  simp only [pairCap, smul_tensorHom, Linear.smul_comp, Linear.comp_smul]

/-- The two rims of a label capped beside each other, with a multiple. -/
theorem qtrace_rims_smul (g : M) (c : ℂ) :
    letI := B.braidedCategory
    qtrace (ε (tensor T.Obj) ≫ (tensor T.Obj).map
        ((adjointHom (labelEvaluation (T.dual g)), adjointHom (labelEvaluation g)) :
          𝟙_ (T.Obj × T.Obj) ⟶ leftRim T g ⊗ rimPair T g) ≫
      pairCap (k' := leftRim T g) (k := rimPair T g) (labelEvaluation (T.dual g))
        (c • labelEvaluation g)) =
      c * (star (T.topologicalSpin B g) * (T.qdim g : ℂ)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  rw [pairCap_smul B, Linear.comp_smul, Linear.comp_smul, qtrace_smul, qtrace_pairCap_rims B g]

variable {α : Type w} {pt : α → M × Bool}

variable {Wb Wt lb lt : List α} {kb kt gA hA : M}

open scoped Classical in
/-- A chain of a leg followed by the adjoint of a chain of a ring. -/
theorem chainVec_comp_adjointHom_smul {l : List α} {k g h : M} (r : ℂ) (hr : star r = r)
    (a : Chain T pt l k h) (c : Chain T pt l g h) :
    chainVec a ≫ adjointHom (r • chainVec c) =
      if e : k = g then
        (if e ▸ a = c then r else 0) • eqToHom (congrArg (simpleObj T) e)
      else 0 := by
  by_cases e : k = g
  · subst e
    simp [adjointHom_smul, Linear.comp_smul, chainVec_comp_adjointHom, hr]
  · rw [dif_neg e]
    exact hom_simpleObj_eq_zero e _

open scoped Classical in
/-- Chains of a corner and of a leg in the two sheets, the leg capped by its ring: zero unless
the chains of the leg are those of the ring, and then the chains of the corner up to the scale. -/
theorem map_corner_comp_ring {g' g : M} (tb : Chain T pt Wb g' kb) (tt : Chain T pt Wt g kt)
    (ab : Chain T pt lb kb (T.dual hA)) (at' : Chain T pt lt kt hA)
    (cb : Chain T pt lb (T.dual gA) (T.dual hA)) (ct : Chain T pt lt gA hA) :
    (tensor T.Obj).map (X := (simpleObj T g', simpleObj T g))
        ((chainVec tb ≫ pointsObj T pt Wb ◁
            (chainVec ab ≫ adjointHom ((√(T.qdim hA / T.qdim gA) : ℂ) • chainVec cb)),
          chainVec tt ≫ pointsObj T pt Wt ◁ (chainVec at' ≫ adjointHom (chainVec ct))) :
          (simpleObj T g', simpleObj T g) ⟶
            ((pointsObj T pt Wb, pointsObj T pt Wt) : T.Obj × T.Obj) ⊗ rimPair T gA) =
      if h : kb = T.dual gA ∧ kt = gA then
        (if h.1 ▸ ab = cb ∧ h.2 ▸ at' = ct then (√(T.qdim hA / T.qdim gA) : ℂ) else 0) •
          (tensor T.Obj).map (X := (simpleObj T g', simpleObj T g))
            ((chainVec (h.1 ▸ tb), chainVec (h.2 ▸ tt)) :
              (simpleObj T g', simpleObj T g) ⟶
                ((pointsObj T pt Wb, pointsObj T pt Wt) : T.Obj × T.Obj) ⊗ rimPair T gA)
      else 0 := by
  have h₁ := chainVec_comp_adjointHom_smul (√(T.qdim hA / T.qdim gA) : ℂ) (Complex.conj_ofReal _)
    ab cb
  have h₂ := chainVec_comp_adjointHom_smul (1 : ℂ) (star_one ℂ) at' ct
  rw [one_smul] at h₂
  by_cases h : kb = T.dual gA ∧ kt = gA
  · obtain ⟨rfl, rfl⟩ := h
    rw [dif_pos ⟨rfl, rfl⟩]
    rw [dif_pos rfl] at h₁ h₂
    simp only [h₁, h₂, eqToHom_refl, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
      Linear.comp_smul]
    refine (tensor_map_smul _ _ _ _).trans (congrArg₂ (· • ·) ?_ ?_)
    · split_ifs <;> simp_all
    · congr 1
      exact Prod.ext (Category.comp_id _) (Category.comp_id _)
  · rw [dif_neg h]
    change _ ⊗ₘ _ = _
    rcases not_and_or.1 h with h' | h'
    · rw [h₁, dif_neg h', MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]
      exact MonoidalPreadditive.zero_tensor _
    · rw [h₂, dif_neg h', MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]
      exact MonoidalPreadditive.tensor_zero _

variable {gR : M}

open scoped Classical in
/-- **The cap of the corner after the root.** -/
theorem qtrace_firstCap
    (κ₀ : letI := B.braidedCategory; (tensor T.Obj).obj
      ((pointsObj T pt Wb, pointsObj T pt Wt) : T.Obj × T.Obj) ⟶ 𝟙_ T.Obj)
    (c : Chain T pt Wb (T.dual gR) (T.dual gA) → Chain T pt Wt gR gA → ℂ)
    (hκ : ∀ tb tt, letI := B.braidedCategory
      (tensor T.Obj).map (X := rimPair T gR) (Y := (pointsObj T pt Wb, pointsObj T pt Wt) ⊗
          rimPair T gA) (chainVec tb, chainVec tt) ≫
        pairCap κ₀ (labelEvaluation gA) = c tb tt • labelEvaluation gR)
    (cb : Chain T pt lb (T.dual gA) (T.dual hA)) (ct : Chain T pt lt gA hA)
    (tb : Chain T pt Wb (T.dual gR) kb) (ab : Chain T pt lb kb (T.dual hA))
    (tt : Chain T pt Wt gR kt) (at' : Chain T pt lt kt hA) :
    letI := B.braidedCategory
    qtrace ((λ_ (𝟙_ T.Obj)).inv ≫ (firstBlock tb ab ⊗ₘ firstBlock tt at') ≫
        pairCap (pairCap (k' := leftRim T gR) (labelEvaluation (T.dual gR)) κ₀)
          (mirrorCap (L := leftRim T gA) (p := ringBundle T pt pt lb lt ⊗ rimPair T hA)
            (pairAdjoint (ringWord gA hA cb ct))
            (adjointHom (labelEvaluation (T.dual gA))))) =
      if h : kb = T.dual gA ∧ kt = gA then
        if h.1 ▸ ab = cb ∧ h.2 ▸ at' = ct then
          T.topologicalSpin B gA * (√(T.qdim hA / T.qdim gA) : ℂ) *
            (c (h.1 ▸ tb) (h.2 ▸ tt) * (star (T.topologicalSpin B gR) * (T.qdim gR : ℂ)))
        else 0
      else 0 := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  let K₀ : T.Obj × T.Obj := (pointsObj T pt Wb, pointsObj T pt Wt)
  let κL : (tensor T.Obj).obj (leftRim T gR) ⟶ 𝟙_ T.Obj := labelEvaluation (T.dual gR)
  let ρ : 𝟙_ (T.Obj × T.Obj) ⟶ leftRim T gR ⊗ rimPair T gR :=
    (adjointHom (labelEvaluation (T.dual gR)), adjointHom (labelEvaluation gR))
  let A : ((simpleObj T kb, simpleObj T kt) : T.Obj × T.Obj) ⟶
      ringBundle T pt pt lb lt ⊗ rimPair T hA := (chainVec ab, chainVec at')
  let U : rimPair T gR ⟶ K₀ ⊗ ((simpleObj T kb, simpleObj T kt) : T.Obj × T.Obj) :=
    (chainVec tb, chainVec tt)
  have hblock : (λ_ (𝟙_ T.Obj)).inv ≫ (firstBlock tb ab ⊗ₘ firstBlock tt at') =
      ε (tensor T.Obj) ≫ (tensor T.Obj).map
        (ρ ≫ leftRim T gR ◁ (U ≫ K₀ ◁ A) ≫ (α_ _ _ _).inv) := rfl
  have hmove : (ρ ≫ leftRim T gR ◁ (U ≫ K₀ ◁ A) ≫ (α_ _ _ _).inv) ≫
      (leftRim T gR ⊗ K₀) ◁ pairAdjoint (ringChains gA hA cb ct) =
      (ρ ≫ leftRim T gR ◁ (U ≫ K₀ ◁ (A ≫ pairAdjoint (ringChains gA hA cb ct)))) ≫
        (α_ _ _ _).inv := by
    monoidal
  have hmid : (tensor T.Obj).map (U ≫ K₀ ◁ (A ≫ pairAdjoint (ringChains gA hA cb ct))) = _ :=
    map_corner_comp_ring tb tt ab at' cb ct
  rw [mirrorCap_ringWord, pairCap_smul B, ← map_whiskerLeft_pairCap, Linear.comp_smul,
    Linear.comp_smul, qtrace_smul]
  erw [reassoc_of% hblock]
  rw [← Functor.map_comp_assoc, hmove, Functor.map_comp, Category.assoc, pairCap_assoc_inv]
  rw [Functor.map_comp, Category.assoc, map_whiskerLeft_pairCap, hmid]
  split_ifs with h h'
  · obtain ⟨rfl, rfl⟩ := h
    rw [Linear.smul_comp]
    erw [hκ, smul_smul, qtrace_rims_smul B gR]
    ring
  · obtain ⟨rfl, rfl⟩ := h
    rw [zero_smul, Limits.zero_comp]
    simp [pairCap]
  · rw [Limits.zero_comp]
    simp [pairCap]

open scoped Classical in
/-- **The cap of the corner between the legs.** -/
theorem qtrace_middleCap {hB gB hA' : M}
    (κ₁ : letI := B.braidedCategory; (tensor T.Obj).obj
      ((pointsObj T pt Wb, pointsObj T pt Wt) : T.Obj × T.Obj) ⟶ 𝟙_ T.Obj)
    (c : Chain T pt Wb (T.dual hA') (T.dual gB) → Chain T pt Wt hA' gB → ℂ)
    (hκ : ∀ tb tt, letI := B.braidedCategory
      (tensor T.Obj).map (X := rimPair T hA') (Y := (pointsObj T pt Wb, pointsObj T pt Wt) ⊗
          rimPair T gB) (chainVec tb, chainVec tt) ≫
        pairCap κ₁ (labelEvaluation gB) = c tb tt • labelEvaluation hA')
    (cb : Chain T pt lb (T.dual gB) (T.dual hB)) (ct : Chain T pt lt gB hB)
    (tb : Chain T pt Wb (T.dual hA') kb) (ab : Chain T pt lb kb (T.dual hB))
    (tt : Chain T pt Wt hA' kt) (at' : Chain T pt lt kt hB) :
    letI := B.braidedCategory
    letI := rimPairing (T := T) hA'
    qtrace ((λ_ (𝟙_ T.Obj)).inv ≫ (middleBlock tb ab ⊗ₘ middleBlock tt at') ≫
        pairCap (bentCap (rimPair T hA') (leftRim T hA') (adjointHom (labelEvaluation hA')))
          (pairCap κ₁ (mirrorCap (L := leftRim T gB) (p := ringBundle T pt pt lb lt ⊗ rimPair T hB)
            (pairAdjoint (ringWord gB hB cb ct))
            (adjointHom (labelEvaluation (T.dual gB)))))) =
      if h : kb = T.dual gB ∧ kt = gB then
        if h.1 ▸ ab = cb ∧ h.2 ▸ at' = ct then
          T.topologicalSpin B gB * (√(T.qdim hB / T.qdim gB) : ℂ) *
            (c (h.1 ▸ tb) (h.2 ▸ tt) * (T.qdim hA' : ℂ))
        else 0
      else 0 := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  let _ := rimPairing (T := T) hA'
  let K₁ : T.Obj × T.Obj := (pointsObj T pt Wb, pointsObj T pt Wt)
  let ρ : 𝟙_ (T.Obj × T.Obj) ⟶ leftRim T hA' ⊗ rimPair T hA' :=
    (adjointHom (labelEvaluation (T.dual hA')), adjointHom (labelEvaluation hA'))
  let A : ((simpleObj T kb, simpleObj T kt) : T.Obj × T.Obj) ⟶
      ringBundle T pt pt lb lt ⊗ rimPair T hB := (chainVec ab, chainVec at')
  let U : rimPair T hA' ⟶ K₁ ⊗ ((simpleObj T kb, simpleObj T kt) : T.Obj × T.Obj) :=
    (chainVec tb, chainVec tt)
  have hblock : (λ_ (𝟙_ T.Obj)).inv ≫ (middleBlock tb ab ⊗ₘ middleBlock tt at') =
      ε (tensor T.Obj) ≫ (tensor T.Obj).map (ρ ≫ leftRim T hA' ◁ (U ≫ K₁ ◁ A)) := rfl
  have hmove : (ρ ≫ leftRim T hA' ◁ (U ≫ K₁ ◁ A)) ≫
      leftRim T hA' ◁ (K₁ ◁ pairAdjoint (ringChains gB hB cb ct)) =
      ρ ≫ leftRim T hA' ◁ (U ≫ K₁ ◁ (A ≫ pairAdjoint (ringChains gB hB cb ct))) := by
    simp only [whiskerLeft_comp, Category.assoc]
  have hmid : (tensor T.Obj).map (U ≫ K₁ ◁ (A ≫ pairAdjoint (ringChains gB hB cb ct))) = _ :=
    map_corner_comp_ring tb tt ab at' cb ct
  rw [mirrorCap_ringWord, bentCap_rim, pairCap_smul B, smul_pairCap B, pairCap_smul B,
    ← map_whiskerLeft_pairCap, ← map_whiskerLeft_pairCap, smul_smul, Linear.comp_smul,
    Linear.comp_smul, qtrace_smul]
  erw [reassoc_of% hblock]
  rw [← Functor.map_comp_assoc, hmove, Functor.map_comp, Category.assoc, map_whiskerLeft_pairCap,
    hmid]
  split_ifs with h h'
  · obtain ⟨rfl, rfl⟩ := h
    rw [Linear.smul_comp]
    erw [hκ, smul_smul, qtrace_rims_smul B hA']
    have hs := B.star_topologicalSpin_mul hA'
    linear_combination (T.topologicalSpin B kt * (√(T.qdim hB / T.qdim kt) : ℂ) *
      c tb tt * (T.qdim hA' : ℂ)) * hs
  · obtain ⟨rfl, rfl⟩ := h
    rw [zero_smul, Limits.zero_comp]
    simp [pairCap]
  · rw [Limits.zero_comp]
    simp [pairCap]

/-- **The cap of the corner before the root.** -/
theorem qtrace_lastCap {hB' hR : M}
    (κ₂ : letI := B.braidedCategory; (tensor T.Obj).obj
      ((pointsObj T pt Wb, pointsObj T pt Wt) : T.Obj × T.Obj) ⟶ 𝟙_ T.Obj)
    (c : Chain T pt Wb (T.dual hB') (T.dual hR) → Chain T pt Wt hB' hR → ℂ)
    (hκ : ∀ tb tt, letI := B.braidedCategory
      (tensor T.Obj).map (X := rimPair T hB') (Y := (pointsObj T pt Wb, pointsObj T pt Wt) ⊗
          rimPair T hR) (chainVec tb, chainVec tt) ≫
        pairCap κ₂ (labelEvaluation hR) = c tb tt • labelEvaluation hB')
    (tb : Chain T pt Wb (T.dual hB') (T.dual hR)) (tt : Chain T pt Wt hB' hR) :
    letI := B.braidedCategory
    letI := rimPairing (T := T) hB'
    qtrace ((λ_ (𝟙_ T.Obj)).inv ≫ (coupon tb ⊗ₘ coupon tt) ≫
        pairCap (bentCap (rimPair T hB') (leftRim T hB') (adjointHom (labelEvaluation hB')))
          (pairCap κ₂ (k := rimPair T hR) (labelEvaluation hR))) =
      c tb tt * (T.qdim hB' : ℂ) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  let _ := rimPairing (T := T) hB'
  let ρ : 𝟙_ (T.Obj × T.Obj) ⟶ leftRim T hB' ⊗ rimPair T hB' :=
    (adjointHom (labelEvaluation (T.dual hB')), adjointHom (labelEvaluation hB'))
  let U : rimPair T hB' ⟶
      ((pointsObj T pt Wb, pointsObj T pt Wt) : T.Obj × T.Obj) ⊗ rimPair T hR :=
    (chainVec tb, chainVec tt)
  have hblock : (λ_ (𝟙_ T.Obj)).inv ≫ (coupon tb ⊗ₘ coupon tt) =
      ε (tensor T.Obj) ≫ (tensor T.Obj).map (ρ ≫ leftRim T hB' ◁ U) := rfl
  rw [bentCap_rim, smul_pairCap B, Linear.comp_smul, Linear.comp_smul, qtrace_smul]
  erw [reassoc_of% hblock]
  rw [Functor.map_comp, Category.assoc, map_whiskerLeft_pairCap]
  erw [hκ tb tt, qtrace_rims_smul B hB']
  linear_combination (c tb tt * (T.qdim hB' : ℂ)) * B.star_topologicalSpin_mul hB'

end LatticeConjectures.Modular
