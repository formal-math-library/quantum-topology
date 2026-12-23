/-
Relations of the categorified quantum group of gl_m between the images of its generators.
-/
import Canon.Lemmas.FurtherTheory.Foamation.Generators
import Canon.Lemmas.FoamCategories.Foamation.BubbleFoams
import Canon.Lemmas.FoamCategories.Foamation.FunctorImages
import Canon.Lemmas.FoamCategories.Foamation.RelationsCore
import Canon.Lemmas.FoamCategories.SymModel.NonDegenerate

/-!
# Relations between the images of the generators

The foams of `FurtherTheory.Foamation.sourceImage` satisfy the relations of the categorified quantum
group.

* `FurtherTheory.Foamation.crossImage_sq`, `FurtherTheory.Foamation.crossImage_dot`: the nilHecke
  relations for the crossing of one colour.
* `FurtherTheory.Foamation.crossImage_double`: a crossing of neighbours and back is a difference of
  dots.
* `FurtherTheory.Foamation.crossImage_same_ne_zero`: the crossing of one colour is not zero.
* `FurtherTheory.Foamation.crossImage_far`: the crossings of distant colours are inverse.
* `FurtherTheory.Foamation.bubbleImage_FE`, `FurtherTheory.Foamation.bubbleImage_EF`: bubbles of
  degree zero are identities.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody FoamCat
open FoamCat.FoamHomogeneous

noncomputable section

namespace FurtherTheory.Foamation

variable {k : Type u} [CommRing k] {n m : ℕ} {lam : Fin m → ℤ} {b : NFoam k n}
  {x : List (Letter (Fin (m - 1)))} {w w' w'' : List WebStep} {s t u : ℤ} {ρ σ τ : FoamCell k}

/-- A ladder through a weight that is not `n`-bounded is the empty sum. -/
theorem isEmpty_ladder (h : ¬ WordBounded n x lam) :
    IsEmpty (webSum (foamObj k n lam) b (rungWord n x lam) s).ι := by
  refine ⟨fun p => ?_⟩
  have hp := leadsTo_of_index p
  rw [LeadsTo, eraseObject_foamObj] at hp
  exact hp.2 (hp.1.symm.trans (wordAct_rungWord_of_not h))

/-- Foams that agree modulo the relations have one matrix. -/
theorem foamMatrix_congr (hρ : ρ ∈ foamCells k n (weightLabels n lam) w w')
    (hσ : σ ∈ foamCells k n (weightLabels n lam) w w')
    (h : FoamEq k n (weightLabels n lam) w w' ρ σ) :
    foamMatrix ρ (webSum (foamObj k n lam) b w s) (webSum (foamObj k n lam) b w' t) =
      foamMatrix σ (webSum (foamObj k n lam) b w s) (webSum (foamObj k n lam) b w' t) := by
  classical
  refine funext fun p => funext fun q => ?_
  have hp := ((webSum_spec (a := foamObj k n lam) (b := b) w s).2.1 p).1
  have hq := ((webSum_spec (a := foamObj k n lam) (b := b) w' t).2.1 q).1
  have e : FoamTwoCategory.foam ((webSum (foamObj k n lam) b w s).X p).1
      ((webSum (foamObj k n lam) b w' t).X q).1 ρ = FoamTwoCategory.foam _ _ σ := by
    refine (FoamTwoCategory.foam_eq_foam_iff ?_ ?_).2 ?_
    · rw [FoamTwoCategory.cellsBetween, eraseObject_foamObj, hp, hq]; exact hρ
    · rw [FoamTwoCategory.cellsBetween, eraseObject_foamObj, hp, hq]; exact hσ
    · rw [eraseObject_foamObj, hp, hq]; exact h
  simp only [foamMatrix, e]

/-- The matrix of the zero foam is zero. -/
theorem foamMatrix_zero {a b : NFoam k n} (F G : a ⟶ b) : foamMatrix (0 : FoamCell k) F G = 0 :=
  funext fun p => funext fun q => Subtype.ext
    ((foamMatrix_apply p q (zero_mem _)).trans (FoamTwoCategory.foam_zero _ _))

/-- A foam of another degree than the difference of the shifts has the matrix zero. -/
theorem foamMatrix_eq_zero_of_deg {a b : NFoam k n} {d : ℤ} (hρ : IsDeg ρ d) (h : d ≠ s - t) :
    foamMatrix ρ (webSum a b w s) (webSum a b w' t) = 0 := by
  refine (funext fun p => funext fun q => ?_ : _ = foamMatrix 0 _ _).trans (foamMatrix_zero _ _)
  refine foamMatrix_eq_foamMatrix_zero p q hρ.mem ?_
  rwa [((webSum_spec w s).2.1 p).2, ((webSum_spec w' t).2.1 q).2]

/-- The matrices of two foams compose to that of a foam equal to their product. -/
theorem foamMatrix_comp_of_foamEq (hρ : ρ ∈ foamCells k n (weightLabels n lam) w w')
    (hρd : IsDeg ρ (s - t)) (hσ : σ ∈ foamCells k n (weightLabels n lam) w' w'')
    (hσd : IsDeg σ (t - u))
    (h : FoamEq k n (weightLabels n lam) w w'' (ρ * σ) τ) :
    foamMatrix ρ (webSum (foamObj k n lam) b w s) (webSum (foamObj k n lam) b w' t) ≫
        foamMatrix σ (webSum (foamObj k n lam) b w' t) (webSum (foamObj k n lam) b w'' u) =
      foamMatrix τ (webSum (foamObj k n lam) b w s) (webSum (foamObj k n lam) b w'' u) := by
  rw [foamMatrix_comp (by rw [eraseObject_foamObj]; exact hρ) hρd.mem
    (by rw [eraseObject_foamObj]; exact hσ) hσd.mem]
  exact foamMatrix_congr (mul_mem_cells hρ hσ) (h.mem_cells (mul_mem_cells hρ hσ)) h

/-- Matrices of foams between the same ladders add. -/
theorem foamMatrix_add (hρ : ρ ∈ foamCells k n (weightLabels n lam) w w')
    (hρd : IsDeg ρ (s - t)) (hσ : σ ∈ foamCells k n (weightLabels n lam) w w')
    (hσd : IsDeg σ (s - t)) :
    foamMatrix (ρ + σ) (webSum (foamObj k n lam) b w s) (webSum (foamObj k n lam) b w' t) =
      foamMatrix ρ (webSum (foamObj k n lam) b w s) (webSum (foamObj k n lam) b w' t) +
        foamMatrix σ (webSum (foamObj k n lam) b w s) (webSum (foamObj k n lam) b w' t) := by
  refine funext fun p => funext fun q => Subtype.ext ?_
  have e := foamMatrix_smul_add (1 : k) (by rw [eraseObject_foamObj]; exact hρ) hρd.mem
    (by rw [eraseObject_foamObj]; exact hσ) hσd.mem p q
  rw [one_smul, one_smul] at e
  exact e

/-- A composite through a ladder that is the empty sum is zero. -/
theorem comp_eq_zero_of_not_bounded {F H : foamObj k n lam ⟶ b} (h : ¬ WordBounded n x lam)
    (η : F ⟶ webSum (foamObj k n lam) b (rungWord n x lam) s)
    (θ : webSum (foamObj k n lam) b (rungWord n x lam) s ⟶ H) : η ≫ θ = 0 :=
  have := isEmpty_ladder (b := b) (s := s) h
  funext fun p => funext fun q => Subtype.ext (comp_apply_of_isEmpty η θ p q)

/-- The image of a crossing of one colour squares to zero. -/
theorem crossImage_sq (i : Fin (m - 1)) (lam : Fin m → ℤ) (b : NFoam k n) (s t u : ℤ) :
    sourceImage (foamObj k n lam) b (Gen.cross i i lam) s t ≫
      sourceImage (foamObj k n lam) b (Gen.cross i i lam) t u = 0 := by
  by_cases h : WordBounded n [((1 : ℤˣ), i), (1, i)] lam
  swap
  · exact funext fun p => ((isEmpty_ladder (b := b) (s := s) h).false p).elim
  have hm := crossImage_mem (k := k) h h
  have hd := isDeg_foamationImage (k := k) (Gen.cross i i lam) h h
  by_cases hs : glDegree m (Gen.cross i i lam) = s - t
  swap
  · exact (congrArg (· ≫ _) (foamMatrix_eq_zero_of_deg hd hs)).trans Limits.zero_comp
  by_cases ht : glDegree m (Gen.cross i i lam) = t - u
  swap
  · exact (congrArg (_ ≫ ·) (foamMatrix_eq_zero_of_deg hd ht)).trans Limits.comp_zero
  have e := doubleCrossing_same (k := k) h
  rw [map_sub, map_mul, diagramFoam_gen_cross, if_pos ⟨h, h⟩,
    show glQ k m i i = 0 by simp [glQ], KLRAlgebra.evalTwo_zero, map_zero, sub_zero] at e
  simp only [crossLayer, rungWord_nil, wordAct_nil, whisk_nil] at e
  exact (foamMatrix_comp_of_foamEq hm (hs ▸ hd) hm (ht ▸ hd) e).trans (foamMatrix_zero _ _)

/-- The degree of a crossing of neighbours is `1`. -/
theorem glDegree_cross_adjacent {i j : Fin (m - 1)} (hj : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1)
    (lam : Fin m → ℤ) : glDegree m (Gen.cross i j lam) = 1 := by
  have hd1 : ∀ i, (QuantumGroup.glCartan m).d i = 1 := fun i => by
    simp [QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA, QuantumGroup.CartanDatum.ofSymm]
  have hij : (QuantumGroup.glCartan m).cartan i j = -1 := by
    simp [QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA, QuantumGroup.CartanDatum.ofSymm,
      CartanMatrix.A, Fin.ext_iff]
    split_ifs <;> omega
  simp [glDegree, Gen.cross, Gen.deg, hd1, hij]

/-- The image of a crossing of neighbours and back is the dot on the larger colour minus the dot on
the smaller one. -/
theorem crossImage_double {i j : Fin (m - 1)} (hj : (j : ℕ) = i + 1) (lam : Fin m → ℤ)
    (b : NFoam k n) (s : ℤ) :
    sourceImage (foamObj k n lam) b (Gen.cross i j lam) s (s - 1) ≫
        sourceImage (foamObj k n lam) b (Gen.cross j i lam) (s - 1) (s - 2) =
      foamMatrix (dotLayer n k [(1, i)] j [] lam - dotLayer n k [] i [(1, j)] lam)
        (webSum (foamObj k n lam) b (rungWord n [(1, i), (1, j)] lam) s)
        (webSum (foamObj k n lam) b (rungWord n [(1, i), (1, j)] lam) (s - 2)) := by
  have hne : i ≠ j := fun h => by subst h; omega
  by_cases h : WordBounded n [((1 : ℤˣ), i), (1, j)] lam
  swap
  · exact funext fun p => ((isEmpty_ladder (b := b) (s := s) h).false p).elim
  have e := doubleCrossing_of_ne (k := k) (lam := lam) (n := n) hne
  rw [(evalTwo_glQ_adjacent hj _ _).2, map_sub, map_sub, map_mul, diagramFoam_gen_dot,
    diagramFoam_gen_dot, if_pos h, diagramFoam_gen_cross, diagramFoam_gen_cross, if_pos h.1] at e
  set δ := dotLayer n k [(1, i)] j [] lam - dotLayer n k [] i [(1, j)] lam
  have hx : δ ∈ foamCells k n (weightLabels n lam) (rungWord n [(1, i), (1, j)] lam)
        (rungWord n [(1, i), (1, j)] lam) :=
    sub_mem (dotLayer_mem (u := [(1, i)]) (v := []) h.1) (dotLayer_mem (u := []) h)
  have e' := (e.add (FoamEq.refl δ)).trans (FoamEq.of_eq (zero_add δ))
  rw [sub_add_cancel] at e'
  by_cases h' : WordBounded n [((1 : ℤˣ), j), (1, i)] lam
  · rw [if_pos ⟨h, h'⟩, if_pos ⟨h', h⟩] at e'
    simp only [crossLayer, rungWord_nil, wordAct_nil, whisk_nil] at e'
    have d₁ := isDeg_foamationImage (k := k) (Gen.cross i j lam) h h'
    have d₂ := isDeg_foamationImage (k := k) (Gen.cross j i lam) h' h
    rw [glDegree_cross_adjacent (Or.inl hj)] at d₁
    rw [glDegree_cross_adjacent (Or.inr hj)] at d₂
    exact foamMatrix_comp_of_foamEq (crossImage_mem h h') (of_eq d₁ (by ring))
      (crossImage_mem h' h) (of_eq d₂ (by ring)) e'
  · rw [if_neg (fun hc => h' hc.2), zero_mul] at e'
    exact (comp_eq_zero_of_not_bounded h' _ _).trans
      ((foamMatrix_zero _ _).symm.trans (foamMatrix_congr (zero_mem _) hx e'))

/-- The images of the two crossings of distant colours are inverse. -/
theorem crossImage_far {i j : Fin (m - 1)} (hij : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i)
    (lam : Fin m → ℤ) (b : NFoam k n) (s : ℤ) :
    sourceImage (foamObj k n lam) b (Gen.cross i j lam) s s ≫
        sourceImage (foamObj k n lam) b (Gen.cross j i lam) s s =
      𝟙 (webSum (foamObj k n lam) b (rungWord n [(1, i), (1, j)] lam) s) := by
  by_cases h : WordBounded n [((1 : ℤˣ), i), (1, j)] lam
  swap
  · exact funext fun p => ((isEmpty_ladder (b := b) (s := s) h).false p).elim
  have h' := wordBounded_far hij h
  have e := crossLayer_mul_far (k := k) hij h
  simp only [crossLayer, rungWord_nil, wordAct_nil, whisk_nil] at e
  have hd : ∀ i j : Fin (m - 1), (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i →
      WordBounded n [((1 : ℤˣ), i), (1, j)] lam →
      IsDeg (generatorFoam k (Gen.cross i j lam)) 0 := by
    intro i j hij h
    refine of_eq (isDeg_foamationImage (k := k) (Gen.cross i j lam) h (wordBounded_far hij h)) ?_
    have hc : (QuantumGroup.glCartan m).cartan i j = 0 := by
      simp [QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA, QuantumGroup.CartanDatum.ofSymm,
        CartanMatrix.A, Fin.ext_iff]
      split_ifs <;> omega
    simp [glDegree, Gen.cross, Gen.deg, hc]
  refine (foamMatrix_comp_of_foamEq (crossImage_mem h h') (of_eq (hd i j hij h) (by ring))
    (crossImage_mem h' h) (of_eq (hd j i hij.symm h') (by ring)) e).trans ?_
  exact foamMatrix_one _ _ _ _

/-- A dot slides through the image of a crossing of one colour up to the identity. -/
theorem crossImage_dot (i : Fin (m - 1)) (lam : Fin m → ℤ) (b : NFoam k n) (s : ℤ) :
    foamMatrix (dotLayer n k [] i [(1, i)] lam)
        (webSum (foamObj k n lam) b (rungWord n [(1, i), (1, i)] lam) s)
        (webSum (foamObj k n lam) b (rungWord n [(1, i), (1, i)] lam) (s - 2)) ≫
        sourceImage (foamObj k n lam) b (Gen.cross i i lam) (s - 2) s =
      sourceImage (foamObj k n lam) b (Gen.cross i i lam) s (s + 2) ≫
        foamMatrix (dotLayer n k [(1, i)] i [] lam)
          (webSum (foamObj k n lam) b (rungWord n [(1, i), (1, i)] lam) (s + 2))
          (webSum (foamObj k n lam) b (rungWord n [(1, i), (1, i)] lam) s) + 𝟙 _ := by
  by_cases h : WordBounded n [((1 : ℤˣ), i), (1, i)] lam
  swap
  · exact funext fun p => ((isEmpty_ladder (b := b) (s := s) h).false p).elim
  have e := dotSlide_first_same (k := k) h
  rw [map_sub, map_sub, map_mul, map_mul, map_one, diagramFoam_gen_cross, if_pos ⟨h, h⟩,
    diagramFoam_gen_dot, if_pos h, diagramFoam_gen_dot, if_pos h.1] at e
  simp only [crossLayer, rungWord_nil, wordAct_nil, whisk_nil] at e
  set ρ := generatorFoam k (Gen.cross i i lam) with hρ
  have hX : ρ ∈ foamCells k n (weightLabels n lam) (rungWord n [((1 : ℤˣ), i), (1, i)] lam)
      (rungWord n [((1 : ℤˣ), i), (1, i)] lam) := crossImage_mem (k := k) h h
  have hc : glDegree m (Gen.cross i i lam) = -2 := by
    simp [glDegree, Gen.cross, Gen.deg, QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA,
      QuantumGroup.CartanDatum.ofSymm, CartanMatrix.A]
  have hX' : IsDeg ρ (-2) := of_eq (isDeg_foamationImage (k := k) (Gen.cross i i lam) h h) hc
  have hD₁ : dotLayer n k [] i [(1, i)] lam ∈ foamCells k n (weightLabels n lam)
    (rungWord n [((1 : ℤˣ), i), (1, i)] lam) (rungWord n [((1 : ℤˣ), i), (1, i)] lam) :=
      dotLayer_mem (k := k) (u := []) h
  have hD₂ : dotLayer n k [(1, i)] i [] lam ∈ foamCells k n (weightLabels n lam)
    (rungWord n [((1 : ℤˣ), i), (1, i)] lam) (rungWord n [((1 : ℤˣ), i), (1, i)] lam) :=
      dotLayer_mem (k := k) (u := [(1, i)]) (v := []) h.1
  have hD : ∀ u v, IsDeg (dotLayer n k u i v lam) 2 := fun u v =>
    isDeg_whisk _ _ (isDeg_dotFoam ..)
  have e₂ : FoamEq k n (weightLabels n lam) (rungWord n [((1 : ℤˣ), i), (1, i)] lam)
      (rungWord n [((1 : ℤˣ), i), (1, i)] lam) (dotLayer n k [] i [(1, i)] lam * ρ)
      (ρ * dotLayer n k [(1, i)] i [] lam + 1) := by
    have := e.add (FoamEq.refl (ρ * dotLayer n k [(1, i)] i [] lam + 1))
    rw [zero_add] at this
    convert this using 1
    abel
  have d₁ : IsDeg (dotLayer n k [] i [(1, i)] lam) (s - (s - 2)) := of_eq (hD _ _) (by ring)
  have d₂ : IsDeg ρ (s - 2 - s) := of_eq hX' (by ring)
  have d₃ : IsDeg ρ (s - (s + 2)) := of_eq hX' (by ring)
  have d₄ : IsDeg (dotLayer n k [(1, i)] i [] lam) (s + 2 - s) := of_eq (hD _ _) (by ring)
  refine (foamMatrix_comp_of_foamEq hD₁ d₁ hX d₂ e₂).trans ?_
  refine (foamMatrix_add (mul_mem_cells hX hD₂)
    (of_eq (isDeg_mul d₃ d₄) (by ring)) (one_mem_cells _ _) (of_eq isDeg_one (by ring))).trans ?_
  exact congrArg₂ (· + ·) (foamMatrix_comp_of_foamEq hX d₃ hD₂ d₄ (FoamEq.refl _)).symm
    (foamMatrix_one _ _ _ _)

/-- If the matrix of a foam is zero between two shifts that differ by its degree, then it is zero
between any two. -/
theorem foamMatrix_eq_zero_of_isDeg {a b : NFoam k n} (hρ : IsDeg ρ (s - t))
    (h : foamMatrix ρ (webSum a b w s) (webSum a b w' t) = 0) (s' t' : ℤ) :
    foamMatrix ρ (webSum a b w s') (webSum a b w' t') = 0 := by
  by_cases hst : s - t = s' - t'
  swap
  · exact foamMatrix_eq_zero_of_deg hρ hst
  by_cases h₁ : LeadsTo a b w
  swap
  · rw [webSum_of_not_leadsTo s' h₁]
    exact funext fun p => p.elim
  by_cases h₂ : LeadsTo a b w'
  swap
  · rw [webSum_of_not_leadsTo t' h₂]
    exact funext fun p => funext fun q => q.elim
  rw [webSum_of_leadsTo s h₁, webSum_of_leadsTo t h₂] at h
  have e : FoamTwoCategory.foam (FoamTwoCategory.web w h₁.1) (FoamTwoCategory.web w' h₂.1) ρ = 0 :=
    (foamMatrix_oneSum_apply hρ.mem PUnit.unit PUnit.unit).symm.trans
      (congrArg Subtype.val (congrFun (congrFun h PUnit.unit) PUnit.unit))
  rw [hst] at hρ
  rw [webSum_of_leadsTo s' h₁, webSum_of_leadsTo t' h₂]
  exact funext fun p => funext fun q => Subtype.ext ((foamMatrix_oneSum_apply hρ.mem p q).trans e)

/-- The identity of a ladder between sequences is not zero. -/
theorem ladder_id_ne_zero {k : Type u} [Field k] [CharZero k] {mu : Fin m → ℤ}
    (hw : wordAct (act (glRoot m)) x lam = mu) (h : WordBounded n x lam) (s : ℤ) :
    𝟙 (webSum (foamObj k n lam) (foamObj k n mu) (rungWord n x lam) s) ≠ 0 := by
  have hl := (leadsTo_rungWord_iff (k := k) hw).2 h
  rw [webSum_of_leadsTo s hl]
  intro h0
  have := congrArg Subtype.val (congrFun (congrFun h0 PUnit.unit) PUnit.unit)
  refine NFoamDiagrams.id_ne_zero (FoamTwoCategory.web (rungWord n x lam) hl.1)
    (fun e => hl.2 (hl.1.symm.trans e)) ?_
  refine Eq.trans ?_ this
  refine (congrArg Subtype.val (Mat_.id_apply_self
    (Shifted.oneSum (Shifted.Hom.mk (FoamTwoCategory.web (rungWord n x lam) hl.1) s) :
      foamObj k n lam ⟶ foamObj k n mu) PUnit.unit)).symm

/-- The image of a crossing of one colour is not zero. -/
theorem crossImage_same_ne_zero {k : Type u} [Field k] [CharZero k] {i : Fin (m - 1)}
    {mu : Fin m → ℤ} (hw : wordAct (act (glRoot m)) [((1 : ℤˣ), i), (1, i)] lam = mu)
    (h : WordBounded n [((1 : ℤˣ), i), (1, i)] lam) (s : ℤ) :
    sourceImage (foamObj k n lam) (foamObj k n mu) (Gen.cross i i lam) s (s + 2) ≠ 0 := by
  intro h0
  have hX : ∀ s' t', sourceImage (foamObj k n lam) (foamObj k n mu) (Gen.cross i i lam) s' t' =
      0 := by
    refine foamMatrix_eq_zero_of_isDeg (s := s) (t := s + 2) ?_ h0
    refine of_eq (isDeg_foamationImage (k := k) (Gen.cross i i lam) h h) ?_
    simp [glDegree, Gen.cross, Gen.deg, QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA,
      QuantumGroup.CartanDatum.ofSymm, CartanMatrix.A]
  have e := crossImage_dot (k := k) (n := n) i lam (foamObj k n mu) s
  refine ladder_id_ne_zero (k := k) hw h s ?_
  simp only [hX] at e
  exact (zero_add _).symm.trans ((congrArg (· + 𝟙 _) Limits.zero_comp.symm).trans
    (e.symm.trans Limits.comp_zero))

/-- The square of the sign of a weight is `1`. -/
theorem glBubble_mul_self (lam : Fin m → ℤ) (i : Fin (m - 1)) :
    (glBubble k m lam i : k) * glBubble k m lam i = 1 := by
  rw [← Units.val_mul]
  simp [glBubble, ← mul_zpow]

/-- The image of a counterclockwise bubble of degree zero is the identity. -/
theorem bubbleImage_FE (i : Fin (m - 1)) (lam : Fin m → ℤ) (r : ℕ)
    (hr : lam (leftUpright i) + r + 1 = lam (rightUpright i)) (b : NFoam k n) (s : ℤ) :
    let W := fun x t => webSum (foamObj k n lam) b (rungWord n x lam) t
    let cup : W [] s ⟶ W [(-1, i), (1, i)] (s + r) := sourceImage _ b (Gen.unit i lam) _ _
    let cap : W [(-1, i), (1, i)] (s - r) ⟶ W [] s := sourceImage _ b (Gen.lcounit i lam) _ _
    cup ≫ foamMatrix (dotLayer n k [(-1, i)] i [] lam ^ r) _ _ ≫ cap =
      foamMatrix 1 (W [] s) (W [] s) := by
  intro W cup cap
  by_cases h₀ : IsBounded n lam
  swap
  · exact funext fun p => ((isEmpty_ladder (x := []) (b := b) (s := s) h₀).false p).elim
  have h₁ : IsBounded n (act (glRoot m) (1, i) lam) := by
    have hl := h₀ (leftUpright i); have hr' := h₀ (rightUpright i)
    intro p
    have := h₀ p
    rw [act_E_apply]
    split_ifs with h h'
    · obtain rfl : p = leftUpright i := Fin.ext h
      omega
    · obtain rfl : p = rightUpright i := Fin.ext h'
      omega
    · omega
  obtain ⟨L, a, c, R, hd, hL, ha, hc⟩ := exists_cut i h₀ h₁
  obtain ⟨w₁, d₁⟩ := rungWord_of_cut hL hd h₀ h₁
  obtain ⟨w₂, -⟩ := rungWord_of_cut_neg (n := n) hL d₁ h₁ (by rwa [(act_neg_act lam).1])
  obtain ⟨-, ha', hc', -⟩ := toNat_of_cut hL hd
  have hl := h₀ (leftUpright i)
  have hr' := h₀ (rightUpright i)
  have hac : r + a = c := by omega
  have hb : WordBounded n [((-1 : ℤˣ), i), (1, i)] lam :=
    ⟨⟨h₀, h₁⟩, (by simpa [wordAct_cons, wordAct_nil, (act_neg_act lam).1] using h₀)⟩
  have hw : rungWord n [((-1 : ℤˣ), i), (1, i)] lam = fRung L a c 1 ++ eRung L a c 1 := by
    rw [rungWord_cons, wordAct_cons, wordAct_nil, w₁, w₂]
  have key := cupFE_dot_capFE (k := k) (n := n) L a c R r (by omega) hac.le
  rw [if_pos hac] at key
  have hu := (cupFEImage_of_cut k hL hd).1
  have hv := (cupFEImage_of_cut k hL hd).2
  have hD : dotLayer n k [(-1, i)] i [] lam = whisk k (fRung L a c 1) [] (dotFoam k L a c R) := by
    simp only [dotLayer, wordAct_cons, wordAct_nil, rungWord_nil, w₂, dotImage_of_cut k hL hd]
  have e₀ : weightLabels n lam = some (eraseZeros (L ++ [a, c + 1] ++ R)) := by
    rw [weightLabels, if_pos h₀, hd]
    simp
  have hs : sourceFoam k (Gen.lcounit i lam) =
      (glBubble k m lam i : k) • generatorFoam k (Gen.lcounit i lam) := sourceFoam_eq _
  have hm₁ := (cupFEImage_mem (k := k) hb).1
  have hm₂ := Submodule.smul_mem _ (glBubble k m lam i : k) (cupFEImage_mem (k := k) hb).2
  rw [← hs] at hm₂
  have hm₃ : dotLayer n k [(-1, i)] i [] lam ^ r ∈ foamCells k n (weightLabels n lam)
      (rungWord n [((-1 : ℤˣ), i), (1, i)] lam) (rungWord n [((-1 : ℤˣ), i), (1, i)] lam) :=
    pow_mem_cells (dotLayer_mem (k := k) (u := [(-1, i)]) (v := []) ⟨h₀, h₁⟩) r
  have g₁ : IsDeg (generatorFoam k (Gen.unit i lam)) (s - (s + r)) := by
    refine of_eq (isDeg_foamationImage (k := k) (Gen.unit i lam) h₀ hb) ?_
    simp [glDegree, Gen.unit, Gen.deg, coroot_of_cut h₀ hL hd, QuantumGroup.glCartan,
      QuantumGroup.CartanDatum.typeA, QuantumGroup.CartanDatum.ofSymm]
    omega
  have g₂ : IsDeg (sourceFoam k (Gen.lcounit i lam)) (s - r - s) := by
    rw [hs]
    refine of_eq (isDeg_smul _ (isDeg_foamationImage (k := k) (Gen.lcounit i lam) hb h₀)) ?_
    simp [glDegree, Gen.lcounit, Gen.extra, Gen.deg, leftDeg, coroot_of_cut h₀ hL hd,
      QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA, QuantumGroup.CartanDatum.ofSymm]
    omega
  have g₃ : IsDeg (dotLayer n k [(-1, i)] i [] lam ^ r) (s + r - (s - r)) :=
    of_eq (isDeg_pow (isDeg_whisk _ _ (isDeg_dotFoam ..)) r) (by ring)
  refine (congrArg (cup ≫ ·) (foamMatrix_comp_of_foamEq hm₃ g₃ hm₂ g₂ (FoamEq.refl _))).trans ?_
  refine (foamMatrix_comp_of_foamEq hm₁ g₁ (mul_mem_cells hm₃ hm₂)
    (of_eq (isDeg_mul g₃ g₂) (by ring)) ?_)
  have key' := key.smul ((-1 : k) ^ c)
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at key'
  refine (FoamEq.of_eq ?_).trans (e₀ ▸ key')
  have hg := glBubble_mul_self (k := k) lam i
  change generatorFoam k (Gen.unit i lam) * (_ * sourceFoam k (Gen.lcounit i lam)) = _
  rw [hs, hu, hv, hD]
  simp [mul_assoc, smul_smul, hg]

/-- The image of a clockwise bubble of degree zero is the identity. -/
theorem bubbleImage_EF (i : Fin (m - 1)) (lam : Fin m → ℤ) (r : ℕ)
    (hr : lam (rightUpright i) + r + 1 = lam (leftUpright i)) (b : NFoam k n) (s : ℤ) :
    let W := fun x t => webSum (foamObj k n lam) b (rungWord n x lam) t
    let cup : W [] s ⟶ W [(1, i), (-1, i)] (s + r) := sourceImage _ b (Gen.lunit i lam) _ _
    let cap : W [(1, i), (-1, i)] (s - r) ⟶ W [] s := sourceImage _ b (Gen.counit i lam) _ _
    cup ≫ foamMatrix (dotLayer n k [] i [(-1, i)] lam ^ r) _ _ ≫ cap =
      foamMatrix 1 (W [] s) (W [] s) := by
  intro W cup cap
  by_cases h₀ : IsBounded n lam
  swap
  · exact funext fun p => ((isEmpty_ladder (x := []) (b := b) (s := s) h₀).false p).elim
  have h₁ : IsBounded n (act (glRoot m) (-1, i) lam) := by
    have hl := h₀ (leftUpright i); have hr' := h₀ (rightUpright i)
    intro p
    have := h₀ p
    have e := act_E_apply i (act (glRoot m) (-1, i) lam) p
    rw [(act_neg_act lam).2] at e
    split_ifs at e with h h'
    · obtain rfl : p = leftUpright i := Fin.ext h
      omega
    · obtain rfl : p = rightUpright i := Fin.ext h'
      omega
    · omega
  obtain ⟨L, a, c, R, hd, hL, ha, hc⟩ := exists_cut_neg i h₀ h₁
  obtain ⟨w₁, d₁⟩ := rungWord_of_cut_neg hL hd h₀ h₁
  obtain ⟨w₂, -⟩ := rungWord_of_cut (n := n) hL d₁ h₁ (by rwa [(act_neg_act lam).2])
  obtain ⟨-, ha', hc', -⟩ := toNat_of_cut hL hd
  have hl := h₀ (leftUpright i)
  have hr' := h₀ (rightUpright i)
  have hac : r + c = a := by omega
  have hb : WordBounded n [((1 : ℤˣ), i), (-1, i)] lam :=
    ⟨⟨h₀, h₁⟩, (by simpa [wordAct_cons, wordAct_nil, (act_neg_act lam).2] using h₀)⟩
  have key := cupEF_dot_capEF (k := k) (n := n) L a c R r (by omega) hac.le
  rw [if_pos hac] at key
  have hu := (capEFImage_of_cut k hL hd).1
  have hv := (capEFImage_of_cut k hL hd).2
  have hD : dotLayer n k [] i [(-1, i)] lam = whisk k [] (fRung L a c 1) (dotFoam k L a c R) := by
    simp only [dotLayer, wordAct_cons, wordAct_nil, rungWord_nil, w₁, dotImage_of_cut k hL d₁]
  have e₀ : weightLabels n lam = some (eraseZeros (L ++ [a + 1, c] ++ R)) := by
    rw [weightLabels, if_pos h₀, hd]
    simp
  have hs : sourceFoam k (Gen.lunit i lam) =
      (glBubble k m lam i : k) • generatorFoam k (Gen.lunit i lam) := by
    rw [sourceFoam_eq]
    simp [sourceScalar, Gen.lunit, Gen.extra, glBubble, ← inv_zpow]
  have hm₁ := Submodule.smul_mem _ (glBubble k m lam i : k) (capEFImage_mem (k := k) hb).1
  rw [← hs] at hm₁
  have hm₂ := (capEFImage_mem (k := k) hb).2
  have hm₃ : dotLayer n k [] i [(-1, i)] lam ^ r ∈ foamCells k n (weightLabels n lam)
      (rungWord n [((1 : ℤˣ), i), (-1, i)] lam) (rungWord n [((1 : ℤˣ), i), (-1, i)] lam) :=
    pow_mem_cells (dotLayer_mem (k := k) (u := []) (v := [(-1, i)]) hb) r
  have g₁ : IsDeg (sourceFoam k (Gen.lunit i lam)) (s - (s + r)) := by
    rw [hs]
    refine of_eq (isDeg_smul _ (isDeg_foamationImage (k := k) (Gen.lunit i lam) h₀ hb)) ?_
    simp [glDegree, Gen.lunit, Gen.extra, Gen.deg, leftDeg, coroot_of_cut h₀ hL hd,
      QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA, QuantumGroup.CartanDatum.ofSymm]
    omega
  have g₂ : IsDeg (generatorFoam k (Gen.counit i lam)) (s - r - s) := by
    refine of_eq (isDeg_foamationImage (k := k) (Gen.counit i lam) hb h₀) ?_
    simp [glDegree, Gen.counit, Gen.deg, coroot_of_cut h₀ hL hd,
      QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA, QuantumGroup.CartanDatum.ofSymm]
    omega
  have g₃ : IsDeg (dotLayer n k [] i [(-1, i)] lam ^ r) (s + r - (s - r)) :=
    of_eq (isDeg_pow (isDeg_whisk _ _ (isDeg_dotFoam ..)) r) (by ring)
  refine (congrArg (cup ≫ ·) (foamMatrix_comp_of_foamEq hm₃ g₃ hm₂ g₂ (FoamEq.refl _))).trans ?_
  refine (foamMatrix_comp_of_foamEq hm₁ g₁ (mul_mem_cells hm₃ hm₂)
    (of_eq (isDeg_mul g₃ g₂) (by ring)) ?_)
  have key' := key.smul ((-1 : k) ^ c)
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at key'
  refine (FoamEq.of_eq ?_).trans (e₀ ▸ key')
  have hg := glBubble_mul_self (k := k) lam i
  change sourceFoam k (Gen.lunit i lam) * (_ * generatorFoam k (Gen.counit i lam)) = _
  rw [hs, hu, hv, hD]
  simp [mul_assoc, smul_smul, hg]

end FurtherTheory.Foamation
