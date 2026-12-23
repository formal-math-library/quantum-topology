import Canon.Lemmas.FoundationalLemmas.OmegaReplacement.Spectrum
import Canon.Lemmas.StableHomotopy.Basic
import Mathlib.CategoryTheory.NatIso

/-!
# The map to the replacement is a weak equivalence

A cube in the telescope has bounded height, and each suspension lowers the height by one, down to
`0`; the points of height `0` come from the spectrum.  So `X → LX` induces bijections on all
homotopy groups, the replacement functor preserves weak equivalences and it is isomorphic to the
identity on the homotopy category.

## Main statements

* `weakEquivalences_toReplacement`: `X → LX` is a weak equivalence.
* `weakEquivalences_replacementMap`: the replacement preserves weak equivalences.
* `toHomotopyReplacementIso`: in `ho S` a spectrum is naturally isomorphic to its replacement.
-/

universe u

open CategoryTheory
open scoped unitInterval Topology

noncomputable section

namespace FoundationalLemmas.OmegaReplacement

variable {X : SequentialSpectrum.{u}}

/-- A continuous family of points of a telescope on a compact space has heights below some
natural number. -/
theorem exists_nat_height_le {W : Type*} [TopologicalSpace W] [CompactSpace W] {n : ℕ}
    {g : W → Telescope X n} (hg : Continuous g) : ∃ M : ℕ, ∀ w, (g w).height ≤ M := by
  obtain ⟨b, hb⟩ := (isCompact_range (Telescope.continuous_height.comp hg)).bddAbove
  exact ⟨⌈b⌉₊, fun w => (hb ⟨w, rfl⟩).trans (Nat.le_ceil b)⟩

/-- The structure map lowers heights by one. -/
theorem height_step_le {n M : ℕ} (t : I) {p : Telescope X n} (h : p.height ≤ (M + 1 : ℕ)) :
    (step t p).height ≤ M :=
  (climb_le _ _).trans (max_le (by push_cast at h; linarith) M.cast_nonneg)

/-- A cube of height `0` comes from the spectrum. -/
theorem exists_mapLoop_of_height_zero {k m : ℕ}
    (γ : GenLoop (Fin m) ((replacementObj X).space k) ((replacementObj X).base k))
    (h : ∀ y, (show Telescope X k from γ y).height = 0) :
    ∃ δ : GenLoop (Fin m) (X.space k) (X.base k), (toReplacement X).mapLoop k δ = γ := by
  let g : C(Fin m → I, Telescope X k) := γ.1
  have hg : ∀ y, (g y).height < ((0 : ℕ) : ℝ) + 1 := fun y => by
    rw [show (g y).height = 0 from h y]; norm_num
  refine ⟨⟨⟨fun y => (g y).pt 0 (hg y), Telescope.continuous_pt_comp g.continuous 0 hg⟩,
    fun y hy => Telescope.pt_congr (p := g y) (q := Telescope.base X k) (γ.2 y hy) 0 (hg y)⟩,
    GenLoop.ext _ _ fun y => Telescope.unit_pt_zero (g y) (h y)⟩

/-- The class of a cube of height at most `M` is in the image of `π_* X`. -/
theorem exists_homotopyGroupMap_eq (n : ℤ) (M : ℕ) :
    ∀ (j : ℕ) (γ : GenLoop (Fin (n.toNat + 2 + j))
        ((replacementObj X).space ((-n).toNat + 2 + j))
        ((replacementObj X).base ((-n).toNat + 2 + j))),
      (∀ y, (show Telescope X ((-n).toNat + 2 + j) from γ y).height ≤ M) →
        ∃ z, (toReplacement X).homotopyGroupMap n z =
          (replacementObj X).homotopyGroupOf n j (Quotient.mk' γ) := by
  induction M with
  | zero =>
    intro j γ h
    obtain ⟨δ, rfl⟩ := exists_mapLoop_of_height_zero γ fun y =>
      le_antisymm (by simpa using h y) (Telescope.height_nonneg _)
    exact ⟨X.homotopyGroupOf n j (Quotient.mk' δ),
      SequentialSpectrum.Hom.homotopyGroupMap_of _ _ _ _⟩
  | succ M ih =>
    intro j γ h
    obtain ⟨z, hz⟩ := ih (j + 1) ((replacementObj X).suspendLoop _ _ γ)
      fun y => height_step_le (y 0) (h _)
    exact ⟨z, hz.trans (SequentialSpectrum.homotopyGroupOf_suspension n j (Quotient.mk' γ))⟩

/-- The map to the replacement is surjective on homotopy groups. -/
theorem surjective_homotopyGroupMap_toReplacement (n : ℤ) :
    Function.Surjective ((toReplacement X).homotopyGroupMap n) := by
  intro w
  obtain ⟨j, x, rfl⟩ := SequentialSpectrum.exists_homotopyGroupOf n w
  induction x using Quotient.inductionOn with
  | _ γ =>
    obtain ⟨M, hM⟩ := exists_nat_height_le (X := X) (n := (-n).toNat + 2 + j)
      (g := fun y => γ y) γ.1.continuous
    exact exists_homotopyGroupMap_eq n M j γ hM

/-- A cube of the spectrum that becomes null by a deformation of height at most `M` has trivial
class. -/
theorem homotopyGroupOf_eq_one_of_deformation (n : ℤ) (M : ℕ) :
    ∀ (j : ℕ) (δ : GenLoop (Fin (n.toNat + 2 + j)) (X.space ((-n).toNat + 2 + j))
        (X.base ((-n).toNat + 2 + j)))
      (G : C(I × (Fin (n.toNat + 2 + j) → I), Telescope X ((-n).toNat + 2 + j))),
      (∀ y, G (0, y) = Telescope.unit X _ (δ y)) → (∀ y, G (1, y) = Telescope.base X _) →
      (∀ t, ∀ y ∈ Cube.boundary _, G (t, y) = Telescope.base X _) →
      (∀ q, (G q).height ≤ M) → X.homotopyGroupOf n j (Quotient.mk' δ) = 1 := by
  induction M with
  | zero =>
    intro j δ G h0 h1 hb hM
    refine (congrArg (X.homotopyGroupOf n j) ?_).trans (map_one _)
    have hz : ∀ q, (G q).height < ((0 : ℕ) : ℝ) + 1 := fun q => by
      have := hM q
      push_cast at this ⊢
      linarith
    refine Eq.trans ?_ HomotopyGroup.one_def.symm
    exact Quotient.sound ⟨{
      toFun := fun q => (G q).pt 0 (hz q)
      continuous_toFun := Telescope.continuous_pt_comp G.continuous 0 hz
      map_zero_left := fun y => Telescope.pt_congr (h0 y) 0 _
      map_one_left := fun y => Telescope.pt_congr (h1 y) 0 _
      prop' := fun t y hy => (Telescope.pt_congr (hb t y hy) 0 _).trans (δ.2 y hy).symm }⟩
  | succ M ih =>
    intro j δ G h0 h1 hb hM
    have hc : Continuous fun q : I × (Fin (n.toNat + 2 + j + 1) → I) =>
        (q.2 0, G (q.1, fun i => q.2 i.succ)) :=
      ((continuous_apply 0).comp continuous_snd).prodMk (G.continuous.comp
        (continuous_fst.prodMk (continuous_pi fun i =>
          (continuous_apply i.succ).comp continuous_snd)))
    refine (SequentialSpectrum.homotopyGroupOf_suspension n j (Quotient.mk' δ)).symm.trans
      (ih (j + 1) (X.suspendLoop _ _ δ)
        ⟨_, continuous_step.comp hc⟩ ?_ ?_ ?_ ?_)
    · exact fun y => (congrArg (step (y 0)) (h0 _)).trans (unit_structMap _ _).symm
    · exact fun y => (congrArg (step (y 0)) (h1 _)).trans (step_base _)
    · rintro t y ⟨i, hi⟩
      change step (y 0) (G (t, fun i => y i.succ)) = _
      induction i using Fin.cases with
      | zero =>
        rcases hi with h | h <;> rw [h]
        exacts [step_zero _, step_one _]
      | succ i => rw [hb t _ ⟨i, hi⟩]; exact step_base _
    · exact fun q => height_step_le _ (hM _)

/-- The map to the replacement is injective on homotopy groups. -/
theorem injective_homotopyGroupMap_toReplacement (n : ℤ) :
    Function.Injective ((toReplacement X).homotopyGroupMap n) := by
  refine (injective_iff_map_eq_one _).2 fun z hz => ?_
  obtain ⟨j, x, rfl⟩ := SequentialSpectrum.exists_homotopyGroupOf n z
  rw [SequentialSpectrum.Hom.homotopyGroupMap_of,
    SequentialSpectrum.homotopyGroupOf_eq_one_iff] at hz
  obtain ⟨l, hl, hz⟩ := hz
  rw [← SequentialSpectrum.Hom.mapHomotopyGroup_bonding] at hz
  rw [← X.homotopyGroupOf_bonding n hl x]
  generalize X.bonding n.toNat ((-n).toNat + 2) j l hl x = x' at hz ⊢
  induction x' using Quotient.inductionOn with
  | _ δ =>
    obtain ⟨H⟩ := Quotient.exact (hz.trans HomotopyGroup.one_def)
    obtain ⟨M, hM⟩ := exists_nat_height_le (X := X) (n := (-n).toNat + 2 + l)
      (g := fun q => H q) H.continuous
    exact homotopyGroupOf_eq_one_of_deformation n M l δ H.toContinuousMap
      (fun y => H.apply_zero y) (fun y => H.apply_one y)
      (fun t y hy => (H.eq_fst t hy).trans (((toReplacement X).mapLoop _ δ).2 y hy)) hM

variable (X) in
/-- The map `X → LX` is a weak equivalence. -/
theorem weakEquivalences_toReplacement :
    SequentialSpectrum.weakEquivalences (toReplacement X) := fun n =>
  ⟨injective_homotopyGroupMap_toReplacement n, surjective_homotopyGroupMap_toReplacement n⟩

/-- The replacement preserves weak equivalences. -/
theorem weakEquivalences_replacementMap {Y : SequentialSpectrum.{u}} {f : X ⟶ Y}
    (hf : SequentialSpectrum.weakEquivalences f) :
    SequentialSpectrum.weakEquivalences (replacementMap f) := by
  refine SequentialSpectrum.weakEquivalences.of_precomp (toReplacement X) _
    (weakEquivalences_toReplacement X) ?_
  have h : f ≫ toReplacement Y = toReplacement X ≫ replacementMap f :=
    replacementUnit.naturality f
  rw [← h]
  exact MorphismProperty.comp_mem _ _ _ hf (weakEquivalences_toReplacement Y)

/-- In the homotopy category a spectrum is naturally isomorphic to its replacement. -/
def toHomotopyReplacementIso :
    SequentialSpectrum.toHomotopyCategory.{u} ≅
      replacement ⋙ SequentialSpectrum.toHomotopyCategory :=
  have : ∀ Y, IsIso (SequentialSpectrum.toHomotopyCategory.map (replacementUnit.app Y)) :=
    fun Y => MorphismProperty.Q_inverts _ _ (weakEquivalences_toReplacement Y)
  NatIso.ofComponents
    (fun Y => asIso (SequentialSpectrum.toHomotopyCategory.map (replacementUnit.app Y)))
    fun {Y Z} f => by
      dsimp
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg _ (replacementUnit.naturality f)

end FoundationalLemmas.OmegaReplacement

end
