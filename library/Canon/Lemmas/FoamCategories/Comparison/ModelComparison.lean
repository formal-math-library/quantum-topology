/-
The comparison of foam homology with a model at the top weight.
-/
import Canon.Lemmas.FoamCategories.Comparison.KilledDiagram
import Canon.Lemmas.FoamCategories.Comparison.ScalarComparison
import Canon.Lemmas.FoamCategories.Comparison.ShiftedMultiples

/-!
# Comparison with a model

At the weight of the empty word of a stage every raising letter leaves the bounded weights.  Let
the foams on its identity web be scalars.  Then a family of scalar functors on this weight,
without unbounded weights, whose values on the shifts of the identity are those of the foam
functors with one multiplicity space, computes the dual foam homology of a diagram: the
multiplicity space cancels.

* `FoamCat.isBounded_stageWeight_empty`, `FoamCat.not_isBounded_act_stageWeight_empty`,
  `FoamCat.eraseZeros_labels_stageWeight_empty`: the weight.
* `FoamCat.IsFoamation.exists_finite_dualFoamHomology`: the foam homology is finite.
* `FoamCat.IsFoamation.nonempty_dualFoamHomology_of_model`: **the comparison**.
-/

universe u v

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody HomologicalComplex

noncomputable section

namespace FoamCat

section Weight

variable {n s : ℕ}

/-- The labels of the empty word of a stage. -/
theorem stageWeight_empty_apply (a : Fin (2 * s)) :
    stageWeight s ([] : List (Strand n)) a = if (a : ℕ) < s then (n : ℤ) else 0 := by
  simp [stageWeight, stageObject, List.getD_eq_getElem?_getD, List.getElem?_append,
    List.getElem?_replicate]
  split_ifs <;> simp_all

/-- The weight of the empty word is bounded. -/
theorem isBounded_stageWeight_empty : IsBounded n (stageWeight s ([] : List (Strand n))) :=
  fun a => by rw [stageWeight_empty_apply]; split_ifs <;> omega

/-- Every raising letter takes the weight of the empty word out of the bounded ones. -/
theorem not_isBounded_act_stageWeight_empty (i : Fin (2 * s - 1)) :
    ¬ IsBounded n (act (glRoot (2 * s)) (1, i) (stageWeight s ([] : List (Strand n)))) := by
  intro h
  have h1 := h ⟨i, by omega⟩
  have h2 := h ⟨i + 1, by omega⟩
  simp only [act, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stageWeight_empty_apply, glRoot,
    QuantumGroup.ReductiveDatum.gl, Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Units.val_one,
    one_mul] at h1 h2
  split_ifs at h1 h2 <;> omega

/-- The non-zero labels of the empty word are the `n`-labels. -/
theorem eraseZeros_labels_stageWeight_empty (hn : n ≠ 0) :
    eraseZeros (labels (stageWeight s ([] : List (Strand n)))) = List.replicate s n := by
  have h : labels (stageWeight s ([] : List (Strand n))) =
      List.replicate s n ++ List.replicate s 0 := by
    refine List.ext_getElem (by simp [labels]; omega) fun a h₁ h₂ => ?_
    simp [labels, stageWeight_empty_apply, List.getElem_append]
    split_ifs <;> simp
  simp [h, eraseZeros, hn]

end Weight

variable {k : Type u} [Field k]

/-- The homology in a degree with a finite-dimensional term is finite-dimensional, and zero if
that term is. -/
theorem finite_homology_of_finite_term (K : CochainComplex (ModuleCat.{u} k) ℤ) (i : ℤ)
    [Module.Finite k (K.X i)] :
    Module.Finite k (K.homology i) ∧ (Subsingleton (K.X i) → Subsingleton (K.homology i)) := by
  have hi := (ModuleCat.mono_iff_injective (K.iCycles i)).1 inferInstance
  have hπ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).1 inferInstance
  have : Module.Finite k (K.cycles i) := Module.Finite.of_injective (K.iCycles i).hom hi
  exact ⟨Module.Finite.of_surjective (K.homologyπ i).hom hπ, fun _ =>
    have : Subsingleton (K.cycles i) := hi.subsingleton
    hπ.subsingleton⟩

variable {n m : ℕ}

/-- At a top weight with scalar foams the foam homology of the dual of an image is
finite-dimensional in each bidegree, and zero in large quantum degrees. -/
theorem IsFoamation.exists_finite_dualFoamHomology
    {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)} (h : IsFoamation n Φ)
    {lam : Fin m → ℤ} (hb : IsBounded n lam) (hs : HasScalarEnd k n (eraseZeros (labels lam)))
    (htop : ∀ i : Fin (m - 1), ¬ IsBounded n (act (glRoot m) (1, i) lam))
    (K : BoundedHomComplex (completedObj Φ lam) (completedObj Φ lam))
    (L : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n lam))
    (e : HomotopyEquiv K.1 (h.killedImage L).1) (i : ℤ) :
    (∀ j, Module.Finite k (dualFoamHomology (a := Φ.obj (glWeight k lam)) K.1 i j)) ∧
      ∃ N, ∀ j, N < j →
        Subsingleton (dualFoamHomology (a := Φ.obj (glWeight k lam)) K.1 i j) := by
  let M := (CochainComplex.opEquivalence _).functor.obj (Opposite.op L.1)
  have hgen : ∀ X : killedWeight (k := k) n lam ⟶ killedWeight n lam,
      ∃ P, HasMultiplicity (fun s : ℤ => killedWord (k := k) n [] lam lam rfl s) X P :=
    fun X => exists_hasMultiplicity_of_top (h.unitSurvives_of_hasScalarEnd hb hs) htop X.as
  obtain ⟨P, S, _, _, d, ⟨D⟩, -⟩ := hgen (M.X i).unop
  let F := h.foamsTo lam
  have : ∀ j, (F j).Additive := h.foamsTo_additive lam
  let p : ∀ j, ((∀ a, (F j).obj (Opposite.op (killedWord (k := k) n [] lam lam rfl (d a)))) →ₗ[k]
      (F j).obj (M.X i)) := fun j =>
    ∑ a, ((F j).map (D.proj a).op).hom ∘ₗ LinearMap.proj a
  have hp : ∀ j, Function.Surjective (p j) := fun j x => by
    refine ⟨fun a => ((F j).map (D.incl a).op).hom x, ?_⟩
    have hx : ∑ a, (F j).map (D.incl a).op ≫ (F j).map (D.proj a).op = 𝟙 _ := by
      refine Eq.trans (Finset.sum_congr rfl fun a _ => ((F j).map_comp _ _).symm)
        (((F j).map_sum _ _).symm.trans (Eq.trans (congrArg (F j).map ?_) ((F j).map_id _)))
      exact ((congrArg Quiver.Hom.op D.sum_proj_incl).symm.trans
        ((op_sum _ _ _ _).trans rfl)).symm
    refine Eq.trans (LinearMap.sum_apply _ _ _) ?_
    have hx' := congrArg (fun f => f.hom x) hx
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply] at hx'
    exact hx'
  have hT : ∀ a j, Module.Finite k
      ((F j).obj (Opposite.op (killedWord (k := k) n [] lam lam rfl (d a)))) := fun a j => by
    by_cases ht : d a = -j
    · rw [ht]
      exact Module.Finite.equiv (h.nonempty_foamsTo_unit hb hs j).some
    · have := h.subsingleton_foamsTo_unit hb hs j (d a) ht
      infer_instance
  have hfin : ∀ j, Module.Finite k ((((F j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      M).X i) := fun j =>
    have := fun a => hT a j
    Module.Finite.of_surjective (p j) (hp j)
  have eH : ∀ j, Nonempty (dualFoamHomology (a := Φ.obj (glWeight k lam)) K.1 i j ≅
      (((F j).mapHomologicalComplex (ComplexShape.up ℤ)).obj M).homology i) := fun j =>
    h.nonempty_dualFoamHomology_iso K L e i j
  refine ⟨fun j => ?_, ∑ a, |d a|, fun j hj => ?_⟩
  · have := hfin j
    have := (finite_homology_of_finite_term
      (((F j).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) i).1
    exact Module.Finite.equiv (eH j).some.toLinearEquiv.symm
  · have := hfin j
    have hT0 : ∀ a, Subsingleton
        ((F j).obj (Opposite.op (killedWord (k := k) n [] lam lam rfl (d a)))) := fun a =>
      h.subsingleton_foamsTo_unit hb hs j (d a) fun ha => by
        have := Finset.single_le_sum (fun b _ => abs_nonneg (d b)) (Finset.mem_univ a)
        rw [ha, abs_neg] at this
        exact absurd (le_abs_self j) (by omega)
    have := (finite_homology_of_finite_term
      (((F j).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) i).2 (hp j).subsingleton
    exact (eH j).some.toLinearEquiv.toEquiv.subsingleton

variable {s : ℕ} {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- **Comparison with a model.**  Let a family of functors indexed by the quantum degree kill the
maps between different shifts of the identity of the top weight, take on them the values of the
foam functors tensor a space with a basis of degrees `d`, and give the complex of a diagram with
left-directed crossings the homology `g` tensor that space, both tensor one more space with a basis
of degrees `w`.  Then `g` is the dual foam homology of the diagram. -/
theorem IsFoamation.nonempty_dualFoamHomology_of_model (h : IsFoamation n Φ) (hn : n ≠ 0)
    (D : LinkDiagram n)
    (hD : ∀ l ∈ D.1, ∀ x y over, l.2.1 = Diagram.Layered.Piece.cross x y over →
      x.forward = true ∧ y.forward = true)
    (hs : HasScalarEnd k n (List.replicate s n))
    (G : ℤ → (killedWeight (k := k) n (stageWeight s ([] : List (Strand n))) ⟶
      killedWeight n (stageWeight s ([] : List (Strand n))))ᵒᵖ ⥤ ModuleCat.{u} k)
    [∀ j, (G j).Additive]
    (hGl : ∀ j (X Z : killedWeight (k := k) n (stageWeight s ([] : List (Strand n))) ⟶
      killedWeight n (stageWeight s ([] : List (Strand n)))) (r : k) (f : X ⟶ Z),
      (G j).map (r • f).op = r • (G j).map f.op)
    (hG : ∀ j ⦃t t' : ℤ⦄, t ≠ t' → ∀ f : killedWord (k := k) n []
        (stageWeight s ([] : List (Strand n))) (stageWeight s []) rfl t ⟶
      killedWord n [] (stageWeight s []) (stageWeight s []) rfl t', (G j).map f.op = 0)
    {B : Type} [Fintype B] [Nonempty B] (d : B → ℤ)
    (eG : ∀ j t, Nonempty ((G j).obj (Opposite.op (killedWord (k := k) n []
      (stageWeight s ([] : List (Strand n))) (stageWeight s []) rfl t)) ≃ₗ[k]
        ({b // j - d b = -t} → k)))
    (g : ℤ → ℤ → ModuleCat.{v} k) {W : Type} [Fintype W] [Nonempty W] (w : W → ℤ)
    (hg : ∀ i j, Nonempty ((∀ c, (((G (j - w c)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.opEquivalence _).functor.obj
          (Opposite.op (killedDiagram k s D).1))).homology i) ≃ₗ[k]
        ∀ c b, g i (j - w c - d b)))
    (i j : ℤ) : Nonempty (dualFoamHomology (foamComplex h D) i j ≃ₗ[k] g i j) := by
  obtain ⟨e⟩ := h.nonempty_directComplex_killedDiagram D
  rw [← ladderComplex_eq_directComplex h D.2 hD] at e
  have hb : IsBounded n (stageWeight s ([] : List (Strand n))) := isBounded_stageWeight_empty
  have hs' : HasScalarEnd k n (eraseZeros (labels (stageWeight s ([] : List (Strand n))))) := by
    rwa [eraseZeros_labels_stageWeight_empty hn]
  have htop := not_isBounded_act_stageWeight_empty (n := n) (s := s)
  obtain ⟨hfin, N, hN⟩ := h.exists_finite_dualFoamHomology hb hs' htop
    (ladderComplex h D.1 D.2) (killedDiagram k s D) e i
  have : ∀ j, Module.Finite k (dualFoamHomology (foamComplex h D) i j) := hfin
  refine nonempty_linearEquiv_of_pi_shift (f := fun j => dualFoamHomology (foamComplex h D) i j)
    (g := g i) (fun c : W × B => w c.1 + d c.2) hN (fun j => ?_) j
  have e₁ := fun c => (h.nonempty_homology_of_scalar hb hs' htop (G (j - w c)) (hGl _) (hG _)
    (fun b => j - w c - d b) (eG _) (ladderComplex h D.1 D.2)
    (killedDiagram k s D) e i).some
  obtain ⟨e₂⟩ := hg i j
  suffices H : ∀ u : W × B → ℤ, (∀ c, u c = j - w c.1 - d c.2) → Nonempty
      ((∀ c, dualFoamHomology (foamComplex h D) i (u c)) ≃ₗ[k] ∀ c, g i (u c)) from
    H _ fun _ => sub_add_eq_sub_sub _ _ _
  intro u hu
  obtain rfl : u = fun c => j - w c.1 - d c.2 := funext hu
  exact ⟨(({ toFun := fun x c b => x (c, b)
             map_add' := fun _ _ => rfl
             map_smul' := fun _ _ => rfl
             invFun := fun x (c : W × B) => x c.1 c.2 } :
      (∀ c : W × B, dualFoamHomology (foamComplex h D) i (j - w c.1 - d c.2)) ≃ₗ[k]
        ∀ c b, dualFoamHomology (foamComplex h D) i (j - w c - d b)).trans
      (LinearEquiv.piCongrRight fun c => (e₁ c).symm)).trans (e₂.trans
        { toFun := fun x (c : W × B) => x c.1 c.2
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun x c b => x (c, b) })⟩

end FoamCat

end
