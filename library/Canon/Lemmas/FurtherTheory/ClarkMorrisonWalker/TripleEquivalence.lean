/-
Chain maps are given up to homotopy by their entries between the summands outside of triples.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.MatrixEquivalence
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.TripleRetract

/-!
# Chain maps between the retracts

If triples of states of two diagrams cancel, a chain map between the complexes gives one between the
retracts.  That map decides the class up to homotopy, and whether the chain map is a homotopy
equivalence.

## Main definitions and results

* `ClarkMorrisonWalker.Triples.restDiff`: the differential of the retract.
* `ClarkMorrisonWalker.Triples.onRest_comp_restDiff`: the map between the retracts is a chain map.
* `ClarkMorrisonWalker.Triples.homotopic`: it gives the class of the chain map.
* `ClarkMorrisonWalker.Triples.exists_homotopyEquiv`: if it has an inverse, the chain map is a
  homotopy equivalence.
-/

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan CategoryTheory

namespace Triples

section Retract

variable {C : Type*} [Category C] [Preadditive C] {M N : Mat_ C} {Ω Ω' : Type} [Fintype Ω]
  [Fintype Ω'] {d : M ⟶ M} {q : Fin 3 × Ω → M.ι} (t : Triples d q)
  {d' : N ⟶ N} {q' : Fin 3 × Ω' → N.ι} (t' : Triples d' q')

theorem contraction_comp_comp : t.contraction ≫ d ≫ t.contraction = t.contraction := by
  have := congrArg (summandProj q ≫ · ≫ summandIncl q) (t.back_comp_edge_comp t.back_comp_back)
  simpa only [contraction, Category.assoc] using this

/-- The differential between the homotopy and the map onto the rest vanishes. -/
theorem contraction_comp_toRest : t.contraction ≫ d ≫ t.toRest = 0 := by
  simp only [toRest, Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, Category.assoc,
    reassoc_of% t.contraction_comp_comp, sub_self]

/-- The differential between the map from the rest and the homotopy vanishes. -/
theorem ofRest_comp_contraction : t.ofRest ≫ d ≫ t.contraction = 0 := by
  simp only [ofRest, Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, Category.assoc,
    t.contraction_comp_comp, sub_self]

/-- A map that avoids the caps and births, and whose source is a part of the complex, is that from
the rest. -/
theorem comp_rest_comp_ofRest (hd : d ≫ d = 0) {G : N ⟶ M} {δ : N ⟶ N} (h : G ≫ t.contraction = 0)
    (hG : G ≫ d = δ ≫ G) : G ≫ rest q ≫ t.ofRest = G := by
  have e : G ≫ t.toRest = G ≫ rest q := by
    rw [toRest, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.assoc,
      reassoc_of% h, Limits.zero_comp, sub_zero]
  rw [← Category.assoc, ← e, Category.assoc, t.toRest_comp_ofRest hd]
  simp only [Preadditive.comp_sub, Preadditive.comp_add, Category.comp_id, reassoc_of% h,
    reassoc_of% hG, h, Limits.zero_comp, Limits.comp_zero, add_zero, sub_zero]

/-- A map that vanishes after the caps and births, and whose target is a part of the complex, comes
from the rest. -/
theorem toRest_comp_rest_comp (hd : d ≫ d = 0) {G : M ⟶ N} {δ : N ⟶ N} (h : t.contraction ≫ G = 0)
    (hG : d ≫ G = G ≫ δ) : t.toRest ≫ rest q ≫ G = G := by
  have e : t.ofRest ≫ G = rest q ≫ G := by
    rw [ofRest, Category.assoc, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
      Category.assoc, h, Limits.comp_zero, Limits.comp_zero, sub_zero]
  rw [← e, ← Category.assoc, t.toRest_comp_ofRest hd]
  simp only [Preadditive.sub_comp, Preadditive.add_comp, Category.id_comp, Category.assoc, h, hG,
    reassoc_of% h, Limits.zero_comp, Limits.comp_zero, add_zero, sub_zero]

/-- The map between the retracts has no entries at the triples. -/
theorem onRest_apply_part (f : M ⟶ N) :
    (∀ z y, (t.ofRest ≫ f ≫ t'.toRest) (q z) y = 0) ∧
      ∀ x z, (t.ofRest ≫ f ≫ t'.toRest) x (q' z) = 0 := by
  refine ⟨fun z y => Finset.sum_eq_zero fun x _ =>
    (congrArg (· ≫ _) (t.ofRest_apply_part z x)).trans Limits.zero_comp, fun x z => ?_⟩
  rw [← Category.assoc]
  exact Finset.sum_eq_zero fun y _ =>
    (congrArg (_ ≫ ·) (t'.toRest_apply_part y z)).trans Limits.comp_zero

/-- The differential of the retract. -/
def restDiff : M ⟶ M := t.ofRest ≫ d ≫ t.toRest

/-- The differential of the retract is that of the complex with a correction. -/
theorem restDiff_apply {x y} (hx : ∀ z, q z ≠ x) (hy : ∀ z, q z ≠ y) :
    t.restDiff x y = d x y - ∑ o, (d x (q (1, o)) ≫ t.cap o ≫ d (q (0, o)) y +
      d x (q (2, o)) ≫ t.birth o ≫ d (q (1, o)) y) := by
  have : t.restDiff = rest q ≫ d ≫ t.toRest := by
    rw [restDiff, ofRest, Category.assoc, Preadditive.sub_comp, Category.id_comp, Category.assoc,
      t.contraction_comp_toRest, Limits.comp_zero, sub_zero]
  rw [this, (rest_comp_apply _ y).1 x hx, t.comp_toRest_apply d x hy]

/-- **A chain map gives a chain map between the retracts.** -/
theorem onRest_comp_restDiff (hd : d ≫ d = 0) (hd' : d' ≫ d' = 0) {f : M ⟶ N}
    (hf : f ≫ d' = d ≫ f) : (t.ofRest ≫ f ≫ t'.toRest) ≫ t'.restDiff =
      t.restDiff ≫ t.ofRest ≫ f ≫ t'.toRest := by
  have h₁ : t'.toRest ≫ t'.ofRest ≫ d' ≫ t'.toRest = d' ≫ t'.toRest := by
    rw [← Category.assoc, t'.toRest_comp_ofRest hd']
    simp only [Preadditive.sub_comp, Preadditive.add_comp, Category.id_comp, Category.assoc,
      t'.contraction_comp_toRest, reassoc_of% hd', Limits.comp_zero, Limits.zero_comp, add_zero,
      sub_zero]
  have h₂ : t.ofRest ≫ d ≫ t.toRest ≫ t.ofRest = t.ofRest ≫ d := by
    rw [t.toRest_comp_ofRest hd]
    simp only [Preadditive.comp_sub, Preadditive.comp_add, Category.comp_id,
      reassoc_of% t.ofRest_comp_contraction, reassoc_of% hd, Limits.comp_zero, Limits.zero_comp,
      add_zero, sub_zero]
  have h₂' := congrArg (· ≫ f ≫ t'.toRest) h₂
  simp only [Category.assoc] at h₂'
  simp only [restDiff, Category.assoc, h₁, h₂', reassoc_of% hf]

omit [Fintype Ω'] in
/-- Matrices that undo each other between summands that correspond, on one side those outside of
triples. -/
theorem comp_eq_rest {m : M ⟶ N} {n : N ⟶ M} {r : M.ι → N.ι → Prop} (hq : Function.Injective q)
    (hr : ∀ x, (∀ z, q z ≠ x) ↔ ∃ y, r x y) (h₁ : ∀ x y y', r x y → r x y' → y = y')
    (h₂ : ∀ x x' y, r x y → r x' y → x = x') (hmn : ∀ x y, r x y → m x y ≫ n y x = 𝟙 _)
    (hm : ∀ x y, ¬r x y → m x y = 0) (hn : ∀ x y, ¬r x y → n y x = 0) : m ≫ n = rest q := by
  ext x x'
  have e := rest_comp_apply (q := q) (𝟙 M) x'
  rw [Category.comp_id] at e
  by_cases hx : ∃ y, r x y
  · rw [e.1 x ((hr x).2 hx)]
    obtain ⟨y, hy⟩ := hx
    refine (Finset.sum_eq_single (f := fun y => m x y ≫ n y x') y (fun y' _ hne => ?_)
      fun h => absurd (Finset.mem_univ _) h).trans ?_
    · exact (congrArg (· ≫ _) (hm x y' fun h => hne (h₁ x y' y h hy))).trans Limits.zero_comp
    · by_cases hxx : x = x'
      · subst hxx
        exact (hmn x y hy).trans (Mat_.id_apply_self M x).symm
      · exact ((congrArg (_ ≫ ·) (hn x' y fun h => hxx (h₂ x x' y hy h))).trans
          Limits.comp_zero).trans (Mat_.id_apply_of_ne M x x' hxx).symm
  · obtain ⟨z, rfl⟩ : ∃ z, q z = x := by
      by_contra! h
      exact hx ((hr x).1 h)
    exact (Finset.sum_eq_zero fun y _ => (congrArg (· ≫ _) (hm _ y fun h => hx ⟨y, h⟩)).trans
      Limits.zero_comp).trans (e.2 z hq).symm

/-- **A matrix that matches the summands outside of triples by isomorphisms has an inverse
there.** -/
theorem exists_inverse_of_matching {m : M ⟶ N} {r : M.ι → N.ι → Prop} (hq : Function.Injective q)
    (hq' : Function.Injective q') (hr : ∀ x, (∀ z, q z ≠ x) ↔ ∃ y, r x y)
    (hr' : ∀ y, (∀ z, q' z ≠ y) ↔ ∃ x, r x y) (h₁ : ∀ x y y', r x y → r x y' → y = y')
    (h₂ : ∀ x x' y, r x y → r x' y → x = x') (hm : ∀ x y, r x y → IsIso (m x y))
    (hm' : ∀ x y, ¬r x y → m x y = 0) : ∃ n : N ⟶ M, m ≫ n = rest q ∧ n ≫ m = rest q' := by
  classical
  let n : N ⟶ M := fun y x => if h : r x y then @inv _ _ _ _ (m x y) (hm x y h) else 0
  have hn : ∀ x y (h : r x y), n y x = @inv _ _ _ _ (m x y) (hm x y h) := fun x y h => dif_pos h
  refine ⟨n, comp_eq_rest hq hr h₁ h₂ (fun x y h => ?_) hm' fun x y h => dif_neg h,
    comp_eq_rest (r := flip r) hq' hr' (fun x y y' => h₂ y y' x) (fun x x' y => h₁ y x x')
      (fun y x h => ?_) (fun y x h => dif_neg h) fun y x => hm' x y⟩
  · have := hm x y h
    rw [hn x y h, IsIso.hom_inv_id]
  · have := hm x y h
    rw [hn x y h, IsIso.inv_hom_id]

end Retract

section Complex

variable {R : Type} [CommRing R] {ω : Rˣ} {X Y : OrientedTangleDiagram []} {Ω Ω' : Type}
  [Fintype Ω] [Fintype Ω'] {q : Fin 3 × Ω → (Fin X.numCrossings → Bool)}
  {q' : Fin 3 × Ω' → (Fin Y.numCrossings → Bool)} (t : Triples (statesDiff R ω X) q)
  (t' : Triples (statesDiff R ω Y) q')

/-- The caps and births lower the height by one. -/
theorem ofShift_contraction :
    ofShift (height X) (height X) (-1) t.contraction = t.contraction := by
  have hd : ∀ {s u}, ¬ height X u = height X s + 1 → statesDiff R ω X s u = 0 := fun h =>
    FurtherTheory.OutsideEntries.edgeMap_eq_zero_of_height h
  have h₁ : ∀ o, ¬ height X (q (0, o)) = height X (q (1, o)) + -1 → t.cap o = 0 := fun o h => by
    have := t.edge_cap o
    rw [hd (fun e => h (by omega)), Limits.zero_comp] at this
    exact (Category.comp_id _).symm.trans ((congrArg (t.cap o ≫ ·) this.symm).trans
      Limits.comp_zero)
  have h₂ : ∀ o, ¬ height X (q (1, o)) = height X (q (2, o)) + -1 → t.birth o = 0 := fun o h => by
    have := t.birth_edge o
    rw [hd (fun e => h (by omega)), Limits.comp_zero] at this
    exact (Category.id_comp _).symm.trans ((congrArg (· ≫ t.birth o) this.symm).trans
      Limits.zero_comp)
  ext x y
  refine ite_eq_left_iff.2 fun h => Eq.symm ?_
  have e : t.contraction x y = (t.contraction ≫ 𝟙 (statesObject R ω X)) x y :=
    congrFun (congrFun (Category.comp_id t.contraction).symm x) y
  obtain ⟨hq, hx⟩ := t.contraction_comp (𝟙 (statesObject R ω X)) y
  rw [e]
  by_cases hx' : ∀ z, q z ≠ x
  · exact hx x hx'
  push Not at hx'
  obtain ⟨⟨i, o⟩, rfl⟩ := hx'
  obtain ⟨e₀, e₁, e₂⟩ := hq o
  have off : ∀ {z : Fin 3 × Ω} {Z : DisCob R ω} {c : Z ⟶ stateObject R ω X (q z)},
      (q z = y → c = 0) → c ≫ (𝟙 (statesObject R ω X) : statesObject R ω X ⟶ _) (q z) y = 0 :=
    fun {z} _ c hc => by
      by_cases hz : q z = y
      · rw [hc hz, Limits.zero_comp]
      · exact (congrArg (c ≫ ·) (Mat_.id_apply_of_ne _ _ _ hz)).trans Limits.comp_zero
  obtain rfl | rfl | rfl := three i
  · exact e₀
  · exact e₁.trans (off fun hy => h₁ o (hy ▸ h))
  · exact e₂.trans (off fun hy => h₂ o (hy ▸ h))

/-- The retraction onto the rest, as a chain map homotopic to the identity. -/
theorem exists_retraction : ∃ ρ : recordComplex R ω X ⟶ recordComplex R ω X,
    Nonempty (Homotopy ρ (𝟙 _)) ∧ statesHom ρ = t.toRest ≫ t.ofRest := by
  obtain ⟨ρ, hρ, e⟩ := exists_hom_homotopic_id t.contraction fun a b hab => by
    rw [← t.ofShift_contraction]
    exact if_neg fun e => hab (eq_add_neg_iff_add_eq.1 e)
  refine ⟨ρ, hρ, (Mat_.hom_ext _ _ e).trans ?_⟩
  rw [t.toRest_comp_ofRest statesDiff_comp_statesDiff, ← statesHom_id]
  rfl

variable {t t'}

/-- A chain map is homotopic to the one through the retracts. -/
theorem exists_homotopy_between (t : Triples (statesDiff R ω X) q)
    (t' : Triples (statesDiff R ω Y) q') (φ : recordComplex R ω X ⟶ recordComplex R ω Y) :
    ∃ ψ : recordComplex R ω X ⟶ recordComplex R ω Y, Nonempty (Homotopy φ ψ) ∧
      statesHom ψ = t.toRest ≫ (t.ofRest ≫ statesHom φ ≫ t'.toRest) ≫ t'.ofRest := by
  obtain ⟨ρ, ⟨hρ⟩, e⟩ := t.exists_retraction
  obtain ⟨ρ', ⟨hρ'⟩, e'⟩ := t'.exists_retraction
  refine ⟨ρ ≫ φ ≫ ρ', ⟨?_⟩, ?_⟩
  · have h := (hρ.compRight (φ ≫ ρ')).trans (Homotopy.ofEq (Category.id_comp _))
    exact (h.trans ((hρ'.compLeft φ).trans (Homotopy.ofEq (Category.comp_id _)))).symm
  · simp only [statesHom_comp, e, e', Category.assoc]

/-- **Chain maps that give one map between the retracts are homotopic.** -/
theorem homotopic {φ ψ : recordComplex R ω X ⟶ recordComplex R ω Y}
    (h : t.ofRest ≫ statesHom φ ≫ t'.toRest = t.ofRest ≫ statesHom ψ ≫ t'.toRest) :
    Nonempty (Homotopy φ ψ) := by
  obtain ⟨φ', ⟨H⟩, e⟩ := exists_homotopy_between t t' φ
  obtain ⟨ψ', ⟨H'⟩, e'⟩ := exists_homotopy_between t t' ψ
  obtain rfl : φ' = ψ' := eq_of_statesHom_eq (by rw [e, e', h])
  exact ⟨H.trans H'.symm⟩

/-- **A chain map is a homotopy equivalence** if that between the retracts has an inverse. -/
theorem exists_homotopyEquiv {φ : recordComplex R ω X ⟶ recordComplex R ω Y}
    {n : statesObject R ω Y ⟶ statesObject R ω X}
    (h₁ : (t.ofRest ≫ statesHom φ ≫ t'.toRest) ≫ n = rest q)
    (h₂ : n ≫ t.ofRest ≫ statesHom φ ≫ t'.toRest = rest q') :
    ∃ e : HomotopyEquiv (recordComplex R ω X) (recordComplex R ω Y), e.hom = φ := by
  obtain ⟨ψ, ⟨H⟩, e⟩ := exists_homotopy_between t t' φ
  obtain ⟨m, hm⟩ : ∃ m, m = t.ofRest ≫ statesHom φ ≫ t'.toRest := ⟨_, rfl⟩
  rw [← hm] at h₁ h₂ e
  have r : rest q ≫ t.ofRest = t.ofRest := by
    rw [ofRest, ← Category.assoc, t.rest_comp_rest]
  have r' : rest q' ≫ t'.ofRest = t'.ofRest := by
    rw [ofRest, ← Category.assoc, t'.rest_comp_rest]
  have p := t.ofRest_comp_toRest statesDiff_comp_statesDiff
  have p' := t'.ofRest_comp_toRest statesDiff_comp_statesDiff
  have hm' : m ≫ rest q' = m := by
    rw [hm, Category.assoc, Category.assoc, toRest, Category.assoc, t'.rest_comp_rest]
  have e₁ : statesHom ψ ≫ t'.toRest ≫ n ≫ t.ofRest = t.toRest ≫ t.ofRest := by
    simp only [e, Category.assoc, reassoc_of% p', reassoc_of% hm', reassoc_of% h₁, r]
  have e₂ : (t'.toRest ≫ n ≫ t.ofRest) ≫ statesHom ψ = t'.toRest ≫ t'.ofRest := by
    have hr : n ≫ rest q ≫ m = rest q' := by
      rw [← h₁, Category.assoc, h₂, hm', h₂]
    have hr' := congrArg (· ≫ t'.ofRest) hr
    simp only [Category.assoc, r'] at hr'
    simp only [e, Category.assoc, reassoc_of% p, hr']
  obtain ⟨f, hf⟩ := exists_homotopyEquiv_of_matrix ψ (χ := t'.toRest ≫ n ≫ t.ofRest)
    (by rw [e₂, e]; simp only [Category.assoc, reassoc_of% p', r'])
    (by rw [e₁]; exact isHomotopicToId_of_add_eq (s := t.contraction)
          (by rw [t.toRest_comp_ofRest statesDiff_comp_statesDiff, sub_add_cancel]))
    (by rw [e₂]; exact isHomotopicToId_of_add_eq (s := t'.contraction)
          (by rw [t'.toRest_comp_ofRest statesDiff_comp_statesDiff, sub_add_cancel]))
  subst hf
  exact ⟨⟨φ, f.inv, (H.compRight _).trans f.homotopyHomInvId,
    (H.compLeft _).trans f.homotopyInvHomId⟩, rfl⟩

end Complex

end Triples

end ClarkMorrisonWalker
