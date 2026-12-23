/-
The Jucys–Murphy element after two strands for `q = ±1`.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Symmetric.Ways

/-!
# The eigenvalues after two steps for `q = ±1`

The label after the unit has two neighbours `y` and `y'` besides the unit, and these have one more
common neighbour `z`. If the Jucys–Murphy element did not have the eigenvalue of the step to `y'` on
the step from `y` to `z`, the two crossings of three strands would agree on all labels but the one
after the unit.

* `TubaWenzl.Tower.OnGraph.comp_g_one`: they agree.
* `TubaWenzl.Tower.OnGraph.val_two`: the eigenvalue.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat

universe w v u z

namespace TubaWenzl.Tower.OnGraph

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [BraidedCategory C] {ι : Type z}
  {nb : ι → Finset ι} {L : ι → C} {X : C} {P : Param k} {T : Tower P fun n => End (lpow X n)}
  {p : ExactPairing X X} {γ : k} {o : ι} {c : T.OnGraph p γ nb L o}

/-- The label after the unit is the generator. -/
theorem nonempty_iso_one (c : T.OnGraph p γ nb L o) (x : nb o) : Nonempty (L x ≅ X) := by
  have h : (c.retract (.cons .nil x)).r ≫ (c.retract (.cons .nil x)).i = 𝟙 _ := c.idem_one x
  let e : L x ≅ lpow X 1 := ⟨_, _, (c.retract (.cons .nil x)).retract, h⟩
  exact ⟨e ≪≫ λ_ X⟩

/-- The first crossing acts on a path of two steps by a number. -/
theorem exists_g_zero_mul (c : T.OnGraph p γ nb L o) {x : nb o} (y : nb (x : ι))
    (hy : (y : ι) ≠ o) : ∃ s : k, s ≠ 0 ∧ (T.g 0 : End (lpow X 2)) *
      c.idem ((GraphPath.nil.cons x).cons y) = s • c.idem ((GraphPath.nil.cons x).cons y) := by
  obtain ⟨s, hs⟩ := c.exists_mul_idem_eq .nil x y (fun y' _ => c.eq_of_nil _ _) (T.commute_g 0 _)
  exact ⟨s, (T.g_scalar_relation (c.isLine _).ne_zero hs (c.e_mul_idem _ _ _ hy)).1, hs⟩

section Two

variable (hη : P.eta = 0) {x : nb o} {y y' : nb (x : ι)} (hyy' : y ≠ y') (hy : (y : ι) ≠ o)
  (hy' : (y' : ι) ≠ o) (hnb : ∀ y'' : nb (x : ι), (y'' : ι) = o ∨ y'' = y ∨ y'' = y')
  {z : nb (y : ι)}
  (hz : (z : ι) ≠ x) (hz' : (z : ι) ∈ nb (y' : ι))
  (hu : ∀ z' ∈ nb (y : ι), z' ∈ nb (y' : ι) → z' = x ∨ z' = z)
  (hval : c.val (.cons .nil x) y' ≠ c.val (.cons .nil x) y)
  (hg : c.Good ((GraphPath.nil.cons x).cons y))
  (hne : c.val ((GraphPath.nil.cons x).cons y) z ≠ c.val (.cons .nil x) y')

include hη hyy' hy hy' hnb hz hz' hu hval hg hne in
/-- **The two crossings of three strands agree** on the paths that do not turn back. -/
theorem g_one_mul_idem (y₁ : nb (x : ι)) (z₁ : nb (y₁ : ι)) (hz₁ : (z₁ : ι) ≠ x) :
    (T.g 1 : End (lpow X 3)) * c.idem (((GraphPath.nil.cons x).cons y₁).cons z₁) =
      T.incl 2 (T.g 0 : End (lpow X 2)) * c.idem (((GraphPath.nil.cons x).cons y₁).cons z₁) := by
  have hone : ∀ y z' : ι, y = o → z' ∈ nb y → z' = x := fun y z' hy h =>
    congrArg Subtype.val (c.eq_of_nil x ⟨z', hy ▸ h⟩)
  have ho : (y₁ : ι) ≠ o := fun h => hz₁ (hone _ _ h z₁.2)
  obtain ⟨l, s, hl, -, -, -, hor⟩ := exists_g_way hη (good_one x) z hz (y' := y')
    (fun y'' h => (hnb y'').resolve_left fun h' => hz (hone _ _ h' h)) hval
  obtain ⟨hs, hs'⟩ := hor.resolve_left fun h => hne (h ▸ val_eq_of_jm_mul hg hl)
  -- the last crossing acts by a number
  obtain ⟨t, ht⟩ : ∃ t : k, (T.g 1 : End (lpow X 3)) *
      c.idem (((GraphPath.nil.cons x).cons y₁).cons z₁) =
        t • c.idem (((GraphPath.nil.cons x).cons y₁).cons z₁) := by
    obtain ⟨t, ht, -⟩ := exists_mul_way (.cons .nil x) y₁ z₁ (T.commute_g 1 _) fun y₂ h₂ h12 => by
      have ho₂ : (y₂ : ι) ≠ o := fun h => hz₁ (hone _ _ h h₂)
      rcases (hnb y₁).resolve_left ho with rfl | rfl <;>
        rcases (hnb y₂).resolve_left ho₂ with rfl | rfl
      · exact absurd rfl h12
      · obtain rfl : z₁ = z := Subtype.ext ((hu _ z₁.2 h₂).resolve_left hz₁)
        rw [mul_assoc, hs, hs', mul_smul_comm, smul_mul_assoc, way_mul_way _ _ _ h12,
          way_mul_way _ _ _ h12.symm, smul_zero]
        exact ⟨rfl, rfl⟩
      · have hzz : (z₁ : ι) = z := (hu _ h₂ z₁.2).resolve_left hz₁
        obtain ⟨z₁, h₁⟩ := z₁
        obtain rfl : z₁ = z := hzz
        constructor
        · change c.idem (((GraphPath.nil.cons x).cons y₂).cons z) * _ * _ = _
          rw [hs', smul_mul_assoc, way_mul_way _ _ _ h12, smul_zero]
        · change _ * _ * c.idem (((GraphPath.nil.cons x).cons y₂).cons z) = _
          rw [mul_assoc, hs, mul_smul_comm, way_mul_way _ _ _ h12.symm, smul_zero]
      · exact absurd rfl h12
    exact ⟨t, ht⟩
  obtain ⟨r, hr0, hr⟩ := c.exists_g_zero_mul y₁ ho
  have h1 : T.incl 2 (T.g 0 : End (lpow X 2)) *
      c.idem (((GraphPath.nil.cons x).cons y₁).cons z₁) =
        r • c.idem (((GraphPath.nil.cons x).cons y₁).cons z₁) := by
    have hm := (c.isSplitting ((GraphPath.nil.cons x).cons y₁)).incl_mul z₁
    conv_lhs => rw [← hm]
    rw [← mul_assoc, ← map_mul, hr, map_smul, smul_mul_assoc, hm]
  have hn := (c.isLine (((GraphPath.nil.cons x).cons y₁).cons z₁)).ne_zero
  rw [ht, h1, T.scalar_eq_of_braid hn hr0
    (T.g_scalar_relation hn ht (c.e_mul_idem _ _ _ hz₁)).1 h1 ht]

include hη hyy' hy hy' hnb hz hz' hu hval hg hne in
/-- **The two crossings of three strands agree** outside of the generator. -/
theorem comp_g_one {Z : C} [Simple Z] (hZ : IsEmpty (Z ≅ X)) (f : Z ⟶ lpow X 3) :
    f ≫ (T.g 1 : End (lpow X 3)) = f ≫ (T.incl 2 (T.g 0) : End (lpow X 3)) := by
  have hsum : ∑ σ : Σ y : nb (x : ι), nb (y : ι),
      c.idem (((GraphPath.nil.cons x).cons σ.1).cons σ.2) = 1 := by
    rw [Fintype.sum_sigma]
    calc ∑ y : nb (x : ι), ∑ z : nb (y : ι), c.idem (((GraphPath.nil.cons x).cons y).cons z)
        = ∑ y : nb (x : ι), T.incl 2 (c.idem ((GraphPath.nil.cons x).cons y)) :=
          Finset.sum_congr rfl fun y _ => (c.isSplitting ((GraphPath.nil.cons x).cons y)).sum
      _ = 1 := by rw [← map_sum, (c.isSplitting (.cons .nil x)).sum, c.idem_one, map_one, map_one]
  have key (t : End (lpow X 3)) : f ≫ t = ∑ σ : Σ y : nb (x : ι), nb (y : ι),
      f ≫ (t * c.idem (((GraphPath.nil.cons x).cons σ.1).cons σ.2) : End (lpow X 3)) := by
    calc f ≫ t = f ≫ (∑ σ : Σ y : nb (x : ι), nb (y : ι),
          t * c.idem (((GraphPath.nil.cons x).cons σ.1).cons σ.2) : End (lpow X 3)) := by
          rw [← Finset.mul_sum, hsum, mul_one]
      _ = _ := Preadditive.comp_sum ..
  rw [key, key]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hσ : (σ.2 : ι) = x
  · obtain ⟨e⟩ := c.nonempty_iso_one x
    have := c.labelling.simple σ.2
    have := IsLocallyFinite.hasKernels k C
    have h0 : f ≫ (c.idem (((GraphPath.nil.cons x).cons σ.1).cons σ.2) : End (lpow X 3)) = 0 := by
      have h1 : f ≫ (c.retract (((GraphPath.nil.cons x).cons σ.1).cons σ.2)).r = 0 := by
        by_contra h
        have := isIso_of_hom_simple h
        exact hZ.false (asIso (f ≫ (c.retract (((GraphPath.nil.cons x).cons σ.1).cons σ.2)).r) ≪≫
          eqToIso (congrArg L hσ) ≪≫ e)
      exact (Category.assoc ..).symm.trans ((congrArg (· ≫ _) h1).trans zero_comp)
    have h2 (t : End (lpow X 3)) :
        f ≫ (t * c.idem (((GraphPath.nil.cons x).cons σ.1).cons σ.2) : End (lpow X 3)) = 0 :=
      (Category.assoc ..).symm.trans ((congrArg (· ≫ t) h0).trans zero_comp)
    rw [h2, h2]
  · rw [g_one_mul_idem hη hyy' hy hy' hnb hz hz' hu hval hg hne _ _ hσ]

include hη hyy' hy hy' hnb hz hz' hu hval hg in
/-- **The eigenvalue after two steps**, if the crossings of three strands differ outside of the
generator. -/
theorem val_two {Z : C} [Simple Z] (hZ : IsEmpty (Z ≅ X)) {f : Z ⟶ lpow X 3}
    (hf : f ≫ (T.g 1 : End (lpow X 3)) ≠ f ≫ (T.incl 2 (T.g 0) : End (lpow X 3))) :
    c.val ((GraphPath.nil.cons x).cons y) z = c.val (.cons .nil x) y' := by
  by_contra hne
  exact hf (comp_g_one hη hyy' hy hy' hnb hz hz' hu hval hg hne hZ f)

end Two

end TubaWenzl.Tower.OnGraph
