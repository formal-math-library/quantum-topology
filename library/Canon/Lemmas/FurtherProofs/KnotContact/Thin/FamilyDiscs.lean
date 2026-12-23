/-
The discs of a family of thin knots, in the names of the chords.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.WordCount
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.ThinRotation
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CutPaths
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.KnotFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Official

/-!
# The discs of a family of thin knots

The words in the parts of the differentials of a family of thin knots are those of discs.  The turn
of a disc round the axis is a difference of numbers of its chords, up to whole turns along the knot.

## Main definition

* `KnotContact.Thin.KnotFamily.IsListed T β D x y`: the disc `D` from the chord `x` to the chords
  `y` is flat or makes half a turn, and has one of the words of such discs.

## Main results

* `KnotContact.Thin.KnotFamily.IsPart.exists_disc`: the words of a part are words of discs.
* `KnotContact.Thin.KnotFamily.IsThin.exists_turns`: the turns of discs from their chords.
-/

open ComplementaryLemmas (lineWord)

noncomputable section

namespace KnotContact.Thin.KnotFamily

variable {n M q : ℕ} {T : KnotFamily n M q} {β : Blocks n} {J : Phase → Phase →L[ℝ] Phase}

variable (T β) in
/-- The disc `D` from the chord `x` to the chords `y` is flat, or it makes half a turn round the
axis in the direction `σ`, and its covectors turn by about half a turn in the direction `δ`.  Over
the resting half it has at most one negative chord. -/
def IsListed (D : ConeDisc (T.knot β) J) (x : SlicedChord n (M * q))
    (y : Fin D.arity → SlicedChord n (M * q)) : Prop :=
  (D.RotatesBy 0 ∧ β.FlatWord q (fun x => (T.name β x).length) x (List.ofFn y) ∧
    D.HasFramedWeight (T.coordinates β).isSeifertNormal (T.path β) (β.flatClass x (List.ofFn y))) ∨
  ∃ (σ δ : ℤˣ) (τ : ℝ), D.RotatesBy ((σ : ℤ) * Real.pi) ∧ D.TiltsBy τ ∧
    |τ - (δ : ℤ) * Real.pi| < 1 ∧ x.IsLong ∧ (∀ i, y i ∈ x.halfChords σ) ∧
    ∀ i j, x = .c (restSlice (M * q) σ) i j →
      D.HasFramedWeight (T.coordinates β).isSeifertNormal (T.path β) (turnClass σ δ) ∧
      D.arity ≤ 1 ∧ (D.arity = 0 → i = j) ∧ ∀ l, ∃ s o, (y l = .a s o ∨ y l = .b s o) ∧
        o.1 = (i, j) ∧ if δ = 1 then i < j else j < i

/-- A word in a part of the differential is the word of a disc. -/
theorem IsPart.exists_disc {cap : ∀ β, ReebChord (T.knot β) → EndOperator}
    {P : ConeDisc (T.knot β) J → Prop} {x : SlicedChord n (M * q)}
    {p : FreeAlgebra Coefficient (SlicedChord n (M * q))} (h : T.IsPart cap J β P x p)
    (hN : Function.Bijective (T.name β)) {w : List (SlicedChord n (M * q))} {a : Fin 3 → ℤ}
    (hw : wordCount w a p ≠ 0) :
    ∃ (D : ConeDisc (T.knot β) J) (y : Fin D.arity → SlicedChord n (M * q)),
      w = List.ofFn y ∧ D.positive = T.name β x ∧ (∀ i, D.negative i = T.name β (y i)) ∧
        D.IsRigid ∧ P D ∧ D.HasFramedWeight (T.coordinates β).isSeifertNormal (T.path β) a := by
  classical
  obtain ⟨C, -, k, D, σ, m, hD, -, -, hp⟩ := h
  let e := Equiv.ofBijective _ hN
  have hp' : p = ∑ i, (AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm (m i)) (σ i : ℤ) :
      Coefficient) • ((List.ofFn fun j => e.symm ((D i).negative j)).map
        (FreeAlgebra.ι Coefficient)).prod := by
    let ψ := FreeAlgebra.lift Coefficient fun c => FreeAlgebra.ι Coefficient (e.symm c)
    have hψ : ψ.comp (FreeAlgebra.lift Coefficient fun y =>
        FreeAlgebra.ι Coefficient (T.name β y)) = AlgHom.id _ _ :=
      FreeAlgebra.hom_ext (funext fun y => by simp [ψ, e])
    refine (AlgHom.congr_fun hψ p).symm.trans ((congrArg ψ hp).trans ?_)
    simp [ψ, lineWord, map_list_prod, List.map_ofFn, Function.comp_def]
  rw [hp', map_sum] at hw
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  rw [wordCount_single_smul, ite_ne_right_iff] at hi
  obtain ⟨⟨rfl, rfl⟩, -⟩ := hi
  exact ⟨D i, _, rfl, (hD i).1.1.1, fun j => (e.apply_symm_apply _).symm, (hD i).1.1.2,
    (hD i).1.2, (hD i).2.2⟩

/-- **The turns of discs round the axis** are differences of numbers of their chords, up to whole
turns along the knot. -/
theorem IsThin.exists_turns {δ b ε : ℝ} (hT : T.IsThin δ b ε) (hm : 0 < M * q) (hε : 0 < ε)
    (hβ : β.IsClosed M) : ∃ g : SlicedChord n (M * q) → ZMod (2 * n),
      ∀ {J : Phase → Phase →L[ℝ] Phase} (D : ConeDisc (T.knot β) J) (x : SlicedChord n (M * q))
        (y : Fin D.arity → SlicedChord n (M * q)), D.positive = T.name β x →
        (∀ i, D.negative i = T.name β (y i)) → ∀ k : ℤ, D.RotatesBy (k * Real.pi) →
          ∑ i, g (y i) = g x + k := by
  have hK := hT.knot_eq β hβ
  have hconf := (hT.isSliced β hβ).toIsConfLoop
  have hN := hT.isNaming β hβ
  let F (c : ReebChord (T.knot β)) : (T.coordinates β).FramedChord :=
    (T.path β c).framedChord (T.coordinates β)
  have key (x) : ∃ k : ℤ,
      n * (F (T.name β x)).left 0 - n * (F (T.name β x)).right 0 = k * Real.pi := by
    have h1 : T.knot β 0 ((F (T.name β x)).left 0) = (T.name β x).finish.1 :=
      congrArg Prod.fst (T.path β (T.name β x)).torusPoint_finish
    have h2 : T.knot β 0 ((F (T.name β x)).right 0) = (T.name β x).start.1 :=
      congrArg Prod.fst (T.path β (T.name β x)).torusPoint_start
    obtain ⟨-, k₁, hk₁⟩ := eq_of_point_eq hconf hε ((hK _).symm.trans (h1.trans (hN.finish x)))
    obtain ⟨-, k₂, hk₂⟩ := eq_of_point_eq hconf hε ((hK _).symm.trans (h2.trans (hN.start x)))
    obtain ⟨h3, h4⟩ := x.finishAt_angle hm (β.strandAt q)
    by_cases hx : x.IsLong
    · obtain ⟨k₃, hk₃⟩ := h4 hx
      exact ⟨2 * (k₁ - k₂ + k₃) + 1, by push_cast; linarith⟩
    · exact ⟨2 * (k₁ - k₂), by push_cast; linarith [h3 hx]⟩
  choose g hg using key
  refine ⟨fun x => g x, fun D x y hx hy k hk => ?_⟩
  obtain ⟨A, hA⟩ := (D.isFramedDisc _ (T.path β)).exists_hasClasses D.puncture_strictMono
  change (T.coordinates β).HasClasses D.toFun D.puncture (fun i => F (D.negative i))
    (F D.positive) A at hA
  simp only [hx, hy] at hA
  let φ : ℤ × ℤ →+ ℝ := AddMonoidHom.mk' (fun a => 2 * Real.pi * n * a.1) fun a b => by
    push_cast [Prod.fst_add]
    ring
  have h1 := (hA.rotatesBy (F := fun x => F (T.name β x)) hconf hε.le hK).eq hk
  rw [sum_arcChange (φ := φ) fun v m => by simp [φ, turns]; ring] at h1
  have h2 : φ (A 0 0, A 0 1) + ∑ j : Fin D.arity, φ (A j.succ 0, A j.succ 1) =
      2 * n * (∑ j, A j 0 : ℤ) * Real.pi := by
    rw [Fin.sum_univ_succ]
    push_cast
    rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    exact congrArg₂ _ (by simp [φ]; ring) (Finset.sum_congr rfl fun j _ => by simp [φ]; ring)
  simp only [hg, Finset.sum_add_distrib, ← Finset.sum_mul] at h1
  have h3 : 2 * n * (∑ j, A j 0) + ∑ i, g (y i) - g x = k := by
    refine Int.cast_injective (α := ℝ) (mul_right_cancel₀ Real.pi_ne_zero ?_)
    push_cast at h2 ⊢
    linarith
  have h4 := congrArg (Int.cast : ℤ → ZMod (2 * n)) h3
  have h5 : ((2 * n : ℕ) : ZMod (2 * n)) = 0 := ZMod.natCast_self _
  push_cast at h4 h5
  rwa [h5, zero_mul, zero_add, sub_eq_iff_eq_add'] at h4

end KnotContact.Thin.KnotFamily

end
