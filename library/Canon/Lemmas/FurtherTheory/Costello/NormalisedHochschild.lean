/-
Hochschild homology through the normalised complex.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.HochschildHomology

/-!
# The normalised Hochschild complex

In the normalised complex of an extended Calabi–Yau category a word with a unit off the first
place is zero.  The Hochschild complex maps to it by a quasi-isomorphism.  When there is one object
and every value is a multiple of a unit, only words of one letter remain.

* `FurtherTheory.Costello.isHomologyIso_normalise`: the quasi-isomorphism.
* `FurtherTheory.Costello.nonempty_homology_hochschildComplex_iso`: the Hochschild homology of
  one object whose values are spanned by units.
* `FurtherTheory.Costello.homology_degree_zero`: the homology of a complex in degree zero.
-/

universe w v u u₁

noncomputable section

namespace FurtherTheory.Costello

open CategoryTheory ChainFactorization UnitalExtendedCalabiYau
open scoped DirectSum

/-- A complex that sits in degree zero is its own homology. -/
theorem homology_degree_zero {R : Type w} [CommRing R] {ι : Type u₁} (M : ComplexFamily.{w, v} R ι)
    (a : ι) (h : M.deg a 0 = ⊤) (hd : M.d a = 0) :
    Nonempty (homology M a 0 ≅ M.obj a) ∧ ∀ m ≠ 0, Subsingleton (homology M a m) := by
  let := M.decomposition a
  have hz : ∀ m ≠ 0, M.deg a m = ⊥ := fun m hm => by
    refine eq_bot_iff.2 fun x hx => ?_
    have h₁ := DirectSum.decompose_of_mem_ne (M.deg a) hx hm
    rwa [DirectSum.decompose_of_mem_same (M.deg a) (h ▸ Submodule.mem_top : x ∈ M.deg a 0)] at h₁
  have hb : ∀ m, boundaries M a m = ⊥ := fun m => by
    rw [boundaries, hd, Submodule.map_zero, Submodule.comap_bot, Submodule.ker_subtype]
  refine ⟨⟨((Submodule.quotEquivOfEqBot _ (hb 0)).trans ((LinearEquiv.ofEq _ _ ?_).trans
    Submodule.topEquiv)).toModuleIso⟩, fun m hm => ?_⟩
  · rw [cycles, h, hd, LinearMap.ker_zero, inf_top_eq]
  · have : Subsingleton (cycles M a m) := by
      rw [cycles, hz m hm, bot_inf_eq]
      infer_instance
    exact inferInstanceAs (Subsingleton (_ ⧸ _))

variable {K : Type u} [Field K] {Λ : Type u} {dim : ℤ}
  (Φ : UnitalExtendedCalabiYau.{u, u, u} K Λ dim)

/-- The values at cyclic words, modulo those with a unit off the first place. -/
abbrev NormalisedWords : Type u := Φ.WordValues ⧸ Φ.wordUnits.degenerate

/-- The differential of the normalised complex. -/
def normalisedBoundary : Module.End K (NormalisedWords Φ) :=
  Φ.wordUnits.degenerate.mapQ Φ.wordUnits.degenerate Φ.wordCyclicBar.boundary
    Φ.wordUnits.degenerate_le_comap

/-- From the Hochschild chains of all degrees to the normalised complex: the arrows of a closed
path are multiplied. -/
def normalise : (⨁ m, (Φ.hochschildComplex.X m : Type u)) →ₗ[K] NormalisedWords Φ :=
  Φ.wordUnits.degenerate.mkQ ∘ₗ Φ.closedWordsMap ∘ₗ Φ.gatherChains

/-- **Normalisation.** The Hochschild complex is quasi-isomorphic to the normalised one. -/
theorem isHomologyIso_normalise :
    IsHomologyIso (ClosedSector.totalDiff Φ.hochschildComplex) (normalisedBoundary Φ)
      (normalise Φ) :=
  ((IsHomologyIso.of_bijective closedBoundary_gatherChains bijective_gatherChains).comp
    Φ.isHomologyIso_closedWordsMap).comp Φ.wordUnits.isHomologyIso_mkQ_degenerate

section OneObject

/-- Permutations of intervals act by bijections. -/
theorem surjective_perm {α β : List (Λ × Λ)} (σ : IntervalPerm α β) :
    Function.Surjective (Φ.perm σ) := fun y => by
  let τ : IntervalPerm β α :=
    ⟨σ.equiv.symm, fun i => by rw [← σ.get_equiv, σ.equiv.apply_symm_apply]⟩
  refine ⟨Φ.perm τ y, ?_⟩
  rw [← Φ.perm_trans, show τ.trans σ = IntervalPerm.refl β from
    IntervalPerm.ext (Equiv.ext fun i => σ.equiv.apply_symm_apply i), Φ.perm_refl]

variable [Subsingleton Λ] (a : Λ)

/-- The value at the word of one letter. -/
def letterValue : Φ.WordValues →ₗ[K] Φ.obj [(a, a)] :=
  Φ.onWords fun W => if h : arcs W.1 = [(a, a)] then Φ.perm (IntervalPerm.ofEq h) else 0

variable {Φ a}

/-- With one object sequences of intervals are equal when their lengths are. -/
theorem eq_of_length_eq {S : Type*} [Subsingleton S] {l m : List S} (h : l.length = m.length) :
    l = m :=
  List.ext_getElem h fun _ _ _ => Subsingleton.elim _ _

theorem letterValue_eq_zero {n : ℕ} (hn : n ≠ 1) {x : Φ.WordValues} (hx : x ∈ Φ.wordLength n) :
    letterValue Φ a x = 0 := by
  refine Φ.wordLength_induction (P := fun x => letterValue Φ a x = 0) (map_zero _)
    (fun y z hy hz => by rw [map_add, hy, hz, add_zero]) (fun W hW x => ?_) hx
  rw [letterValue, Φ.onWords_incl, dif_neg fun h => hn ?_, LinearMap.zero_apply]
  rw [← hW, ← W.length_arcs_val, h]
  rfl

/-- If every value is a multiple of a unit, words of two or more letters are zero in the
normalised complex. -/
theorem wordIncl_mem_degenerate (h : ∀ α, Function.Surjective (Φ.act (.unit a) α))
    (W : ClosedWord Λ) (hW : 2 ≤ W.size) (y : Φ.obj (arcs W.1)) :
    Φ.wordIncl W y ∈ Φ.wordUnits.degenerate := by
  obtain ⟨n, hn⟩ : ∃ n, W.size = n + 1 := ⟨W.size - 1, by omega⟩
  let V : ClosedWord Λ := ⟨List.replicate (n + 1) a, by simp; omega, by
    simp [List.head?_replicate, List.getLast?_replicate]⟩
  have hV : V.size = n := by simp [V, ClosedWord.size]
  have hVl : (arcs V.1).length = n := by rw [V.length_arcs_val, hV]
  have hWl := W.length_arcs_val
  have e : arcs V.1 = (arcs V.1 ++ []) ++ [] := by simp
  have e' : (arcs V.1 ++ [(a, a)]) ++ [] = arcs W.1 :=
    eq_of_length_eq (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  obtain ⟨x, hx⟩ : ∃ x, Φ.perm (IntervalPerm.ofEq e')
      (Φ.place (.unit a) (arcs V.1) [] (Φ.perm (IntervalPerm.ofEq e) x)) = y := by
    have hp : Function.Surjective (Φ.place (.unit a) (arcs V.1) []) :=
      (surjective_perm Φ _).comp ((h _).comp (surjective_perm Φ _))
    exact ((surjective_perm Φ _).comp (hp.comp (surjective_perm Φ _))) y
  have key := Φ.wordUnit_incl (p := n) (W := V) (W' := W) hV.ge (Subsingleton.elim _ a)
    (eq_of_length_eq (by
      have := V.length_eq
      have := W.length_eq
      simp only [List.length_append, List.length_take, List.length_drop]
      omega)) hVl e e' x
  rw [hx] at key
  have hmem : Φ.wordUnit n (Φ.wordIncl V x) ∈ Φ.wordUnits.degenerate :=
    Φ.wordUnits.mem_degenerate.2 ⟨n, Φ.wordUnits.mem_filtered (by omega) le_rfl le_rfl
      (hV ▸ Φ.wordIncl_mem V x)⟩
  have := zsmul_mem hmem (((n : ℤ).negOnePow : ℤˣ) : ℤ)
  rwa [key, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] at this

/-- The word of one letter. -/
def letterWord (a : Λ) : ClosedWord Λ := ⟨[a, a], le_rfl, rfl⟩

variable (Φ a) in
/-- The values at the word of one letter, among those at all words. -/
def letterIncl : Φ.obj [(a, a)] →ₗ[K] Φ.WordValues := Φ.wordIncl (letterWord a)

theorem letterValue_letterIncl (x : Φ.obj [(a, a)]) :
    letterValue Φ a (letterIncl Φ a x) = x := by
  refine (Φ.onWords_incl _ (letterWord a) x).trans ?_
  rw [dif_pos (show arcs (letterWord a).1 = [(a, a)] from rfl)]
  exact Φ.perm_refl _ x

theorem wordIncl_eq_or_mem_degenerate (h : ∀ α, Function.Surjective (Φ.act (.unit a) α))
    (W : ClosedWord Λ) (y : Φ.obj (arcs W.1)) :
    (∃ x, Φ.wordIncl W y = letterIncl Φ a x) ∨ Φ.wordIncl W y ∈ Φ.wordUnits.degenerate := by
  by_cases hW : 2 ≤ W.size
  · exact .inr (wordIncl_mem_degenerate h W hW y)
  · obtain rfl : W = letterWord a := Subtype.ext (eq_of_length_eq (by
      have := W.length_eq
      have := W.one_le_size
      simp only [letterWord, List.length_cons, List.length_nil]
      omega))
    exact .inl ⟨y, rfl⟩

theorem letterValue_of_mem_degenerate {x : Φ.WordValues} (hx : x ∈ Φ.wordUnits.degenerate) :
    letterValue Φ a x = 0 := by
  refine (iSup_le fun p => iSup₂_le fun j hj => ?_ :
    Φ.wordUnits.degenerate ≤ LinearMap.ker (letterValue Φ a)) hx
  rintro _ ⟨y, rfl⟩
  refine CyclicBar.mem_of_length Φ.wordCyclicBar (f := Φ.wordUnits.unitFrom j) (fun n z hz => ?_) y
  rw [LinearMap.mem_ker]
  have := Finset.mem_Icc.1 hj
  by_cases hn : j ≤ n
  · rw [Φ.wordUnits.unitFrom_apply hz hn]
    exact letterValue_eq_zero (by omega) (Φ.wordUnits.unit_mem hn hz)
  · rw [Φ.wordUnits.unitFrom_eq_zero hz hn, map_zero]

omit [Subsingleton Λ] in
theorem boundary_letterIncl (x : Φ.obj [(a, a)]) :
    Φ.wordCyclicBar.boundary (letterIncl Φ a x) = letterIncl Φ a (Φ.d [(a, a)] x) := by
  refine (Φ.wordCyclicBar.boundary_apply (n := 1) (Φ.wordIncl_mem (letterWord a) x)).trans ?_
  rw [CyclicBar.boundaryTerm, Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero]
  exact (Φ.wordD_incl (letterWord a) x).trans (one_smul ℤ _)

/-- If every value is a multiple of a unit, the values at words are quasi-isomorphic to the values
at the word of one letter. -/
theorem isHomologyIso_letterValue (h : ∀ α, Function.Surjective (Φ.act (.unit a) α)) :
    IsHomologyIso Φ.wordCyclicBar.boundary (Φ.d [(a, a)]) (letterValue Φ a) := by
  have hker : Φ.wordUnits.degenerate ≤ LinearMap.ker (letterValue Φ a) := fun x hx =>
    letterValue_of_mem_degenerate hx
  have key := Φ.wordUnits.isHomologyIso_mkQ_degenerate.comp
    (IsHomologyIso.of_bijective (dN := Φ.d [(a, a)])
      (f := Φ.wordUnits.degenerate.liftQ (letterValue Φ a) hker) ?_ ?_)
  · rwa [Submodule.liftQ_mkQ] at key
  · refine Submodule.linearMap_qext _ (Φ.words_ext fun W y => ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      Submodule.liftQ_apply]
    rcases wordIncl_eq_or_mem_degenerate h W y with ⟨x, hx⟩ | hy
    · rw [hx, boundary_letterIncl, letterValue_letterIncl, letterValue_letterIncl]
    · rw [letterValue_of_mem_degenerate hy, map_zero]
      exact letterValue_of_mem_degenerate (Φ.wordUnits.degenerate_le_comap hy)
  · refine ⟨(injective_iff_map_eq_zero _).2 fun q hq => ?_, fun x =>
      ⟨Φ.wordUnits.degenerate.mkQ (letterIncl Φ a x), letterValue_letterIncl x⟩⟩
    have e : Φ.wordUnits.degenerate.mkQ ∘ₗ letterIncl Φ a ∘ₗ letterValue Φ a =
        Φ.wordUnits.degenerate.mkQ := Φ.words_ext fun W y => by
      simp only [LinearMap.comp_apply]
      rcases wordIncl_eq_or_mem_degenerate h W y with ⟨x, hx⟩ | hy
      · rw [hx, letterValue_letterIncl]
      · rw [letterValue_of_mem_degenerate hy, map_zero, map_zero]
        exact ((Submodule.Quotient.mk_eq_zero _).2 hy).symm
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [← e]
    simp only [LinearMap.comp_apply]
    rw [show letterValue Φ a z = 0 from hq, map_zero, map_zero]

variable (Φ a) in
/-- **Hochschild homology of units.** With one object, and every value a multiple of a unit, the
Hochschild homology is that of the endomorphisms of the object. -/
theorem nonempty_homology_hochschildComplex_iso
    (h : ∀ α, Function.Surjective (Φ.act (.unit a) α)) (m : ℤ) :
    Nonempty (Φ.hochschildComplex.homology m ≅ homology Φ.toComplexFamily [(a, a)] m) := by
  refine (((hasHomology_hochschild (M := Φ.toComplexFamily) (a := [(a, a)]) (letterValue Φ a)
    (fun W p x hx => ?_) (isHomologyIso_letterValue h)).nonempty_homology_iso m)).map Iso.symm
  rw [letterValue, Φ.onWords_incl]
  split_ifs with hW
  · have hs : W.size = 1 := by rw [← W.length_arcs_val, hW]; rfl
    rw [hs, Nat.cast_one, add_sub_cancel_right]
    exact Φ.perm_mem _ hx
  · exact zero_mem _

end OneObject

end FurtherTheory.Costello

end
