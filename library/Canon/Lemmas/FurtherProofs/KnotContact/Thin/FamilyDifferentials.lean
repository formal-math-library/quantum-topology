/-
The differential of a thin knot of a family as the sum of its parts.
-/
import Canon.Lemmas.NgDGA.StableTame
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LinkRelations
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.TorusDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FamilyDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Windows.Invariance

/-!
# The differentials of a family of thin knots

If all rigid discs of a thin knot are flat or make half a turn round the axis, then the parts of its
differential add up to it.

## Main results

* `KnotContact.IsSumOverClasses.add`: sums over disjoint classes of discs.
* `KnotContact.IsFramedDifferential.isSemifree`: differentials square to zero.
* `KnotContact.Thin.KnotFamily.IsDifferential.exists_isFramedDifferential`: the differential.
* `KnotContact.Thin.KnotFamily.IsDifferential.isSemifree`: its square is zero.
-/

noncomputable section

namespace KnotContact

/-- Sums over disjoint classes of discs add up. -/
theorem IsSumOverClasses.add {Disc A : Type*} [Semiring A] [Algebra Coefficient A]
    {P Q : Disc → Prop} {same : Disc → Disc → Prop} {value : Disc → ℤˣ → (Fin 3 → ℤ) → Prop}
    {word : Disc → A} {x y : A} (hx : IsSumOverClasses P same value word x)
    (hy : IsSumOverClasses Q same value word y)
    (h : ∀ D E, P D → Q E → ¬ same D E ∧ ¬ same E D) :
    IsSumOverClasses (fun D => P D ∨ Q D) same value word (x + y) := by
  obtain ⟨n, D, σ, m, hD, hinj, hall, rfl⟩ := hx
  obtain ⟨n', D', σ', m', hD', hinj', hall', rfl⟩ := hy
  refine ⟨n + n', Fin.append D D', Fin.append σ σ', Fin.append m m', fun i => ?_, fun i j => ?_,
    fun E hE => ?_, ?_⟩
  · refine i.addCases (fun i => ?_) fun i => ?_
    · simpa using ⟨.inl (hD i).1, (hD i).2⟩
    · simpa using ⟨.inr (hD' i).1, (hD' i).2⟩
  · refine i.addCases (fun i => j.addCases (fun j hij => ?_) fun j hij => ?_)
      fun i => j.addCases (fun j hij => ?_) fun j hij => ?_
    · rw [hinj i j (by simpa using hij)]
    · exact absurd (by simpa using hij) (h _ _ (hD i).1 (hD' j).1).1
    · exact absurd (by simpa using hij) (h _ _ (hD j).1 (hD' i).1).2
    · rw [hinj' i j (by simpa using hij)]
  · obtain hE | hE := hE
    · obtain ⟨i, hi⟩ := hall E hE
      exact ⟨i.castAdd n', by simpa using hi⟩
    · obtain ⟨i, hi⟩ := hall' E hE
      exact ⟨i.natAdd n, by simpa using hi⟩
  · simp [Fin.sum_univ_add]

/-- A capping operator is determined by its data. -/
theorem FramedCapping.toEndOperator_injective {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}
    {c : ReebChord K} :
    Function.Injective (FramedCapping.toEndOperator : FramedCapping J c → EndOperator) := by
  rintro ⟨F, B, f, _⟩ ⟨F', B', f', _⟩ h
  obtain rfl : F = F' := congrArg EndOperator.frame h
  obtain rfl : B = B' := congrArg EndOperator.potential h
  obtain rfl : f = f' := by
    have h1 := congrArg (fun C : EndOperator => C.2.2) h
    exact eq_of_heq (Sigma.mk.inj h1).2
  rfl

/-- **The differential of a conormal torus squares to zero.** -/
theorem IsFramedDifferential.isSemifree
    {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}
    {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)} (hd : IsFramedDifferential K J d) :
    Windows.IsSemifree ReebChord.degree d := by
  obtain ⟨p, hp⟩ := hd.1.transverse.1.hasMorseChords.exists_hasMorseLinkChords
  obtain ⟨N, hN, cap, path, C, rfl⟩ := hd.exists_count
  obtain ⟨⟨S, f, κ, chord, cap'⟩, C', hM, rfl, -, -, hv⟩ := exists_isGeneric_count hd.1 hp C
  refine isSemifree_conormalValue C fun c => ?_
  rw [← hv, ← show (fun c : ReebChord K => (c.toLinkChord p).degree) = ReebChord.degree from
    funext fun c => c.degree_toLinkChord]
  exact hM.wordDer_value_eq_zero (C := C') c

namespace Thin.KnotFamily

open NgDGA

variable {n M q : ℕ} {T : KnotFamily n M q} {δ b ε : ℝ} {β : Blocks n}
  {cap : ∀ β, ReebChord (T.knot β) → EndOperator} {J : Phase → Phase →L[ℝ] Phase}
  {flat : Blocks n → SlicedChord n (M * q) → FreeAlgebra Coefficient (SlicedChord n (M * q))}
  {half : Blocks n → ℤˣ → SlicedChord n (M * q) →
    FreeAlgebra Coefficient (SlicedChord n (M * q))}

/-- Parts over disjoint classes of discs add up. -/
private theorem IsPart.add {P Q : ConeDisc (T.knot β) J → Prop} {x : SlicedChord n (M * q)}
    {a a' : FreeAlgebra Coefficient (SlicedChord n (M * q))} (h : T.IsPart cap J β P x a)
    (h' : T.IsPart cap J β Q x a') (hPQ : ∀ D E, P D → Q E → ¬ D.IsSame E ∧ ¬ E.IsSame D) :
    T.IsPart cap J β (fun D => P D ∨ Q D) x (a + a') := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨C', hC', h'⟩ := h'
  obtain rfl : C = C' := funext fun c =>
    FramedCapping.toEndOperator_injective ((hC c).trans (hC' c).symm)
  refine ⟨C, hC, ?_⟩
  have h1 := h.add h' fun D E hD hE => hPQ D E hD.2 hE.2
  simpa only [← and_or_left, map_add] using h1

section

variable (h : T.IsDifferential cap J flat half) (hT : T.IsThin δ b ε) (hβ : β.IsClosed M)
  (hlist : ∀ (D : ConeDisc (T.knot β) J) (x : SlicedChord n (M * q))
    (y : Fin D.arity → SlicedChord n (M * q)), D.positive = T.name β x →
    (∀ i, D.negative i = T.name β (y i)) → D.IsRigid → T.IsListed β D x y)
include h hT hβ hlist

/-- The parts of the differential add up. -/
theorem IsDifferential.exists_eq_rename : ∃ d, IsFramedDifferential (T.knot β) J d ∧
    ∀ x, d (T.name β x) =
      rename Coefficient (T.name β) (flat β x + half β 1 x + half β (-1) x) := by
  have hN := (hT.isNaming β hβ).bijective
  let e := Equiv.ofBijective _ hN
  have hne {α α' : ℝ} (hα : α ≠ α') (D E : ConeDisc (T.knot β) J) (hD : D.RotatesBy α)
      (hE : E.RotatesBy α') : ¬ D.IsSame E ∧ ¬ E.IsSame D :=
    ⟨fun h => hα ((hD.of_isSame h).eq hE), fun h => hα (hD.eq (hE.of_isSame h))⟩
  have hpi := Real.pi_pos
  have key (x) := ((h.flat β hβ x).add (h.half β hβ 1 x) (hne (by simp [hpi.ne]))).add
    (h.half β hβ (-1) x) fun D E hD hE => hD.elim (fun hD => hne (by simp [hpi.ne']) D E hD hE)
      fun hD => hne (by push_cast; linarith) D E hD hE
  choose C hC hsum using key
  have hC' (x : SlicedChord n (M * q)) : C x = fun c => C (e.symm c) c := funext fun c =>
    FramedCapping.toEndOperator_injective ((hC x c).trans (hC _ c).symm)
  refine ⟨fun c => rename Coefficient (T.name β) (flat β (e.symm c) + half β 1 (e.symm c) +
    half β (-1) (e.symm c)), ⟨h.isRegular β hβ, _, (T.coordinates β).isSeifertNormal,
      fun c => C (e.symm c) c, T.path β, fun c => ?_⟩, fun x => ?_⟩
  · have h1 := hsum (e.symm c)
    rw [hC', show T.name β (e.symm c) = c from e.apply_symm_apply c] at h1
    convert h1 using 2 with D
    refine (and_iff_left_of_imp fun hD => ?_).symm
    choose y hy using fun i => hN.2 (D.negative i)
    obtain ⟨h2, -⟩ | ⟨σ, -, -, h2, -⟩ := hlist D (e.symm c) y
      (hD.1.trans (e.apply_symm_apply c).symm) (fun i => (hy i).symm) hD.2
    · exact .inl (.inl h2)
    · obtain rfl | rfl := Int.units_eq_one_or σ
      exacts [.inl (.inr h2), .inr h2]
  · dsimp only
    rw [show e.symm (T.name β x) = x from e.symm_apply_apply x]

/-- **The differential of a thin knot** is the sum of its parts, if all rigid discs are listed. -/
theorem IsDifferential.exists_isFramedDifferential :
    ∃ d, IsFramedDifferential (T.knot β) J d ∧ IsStableTameIsomorphic ReebChord.degree d
      SlicedChord.degree fun x => flat β x + half β 1 x + half β (-1) x := by
  obtain ⟨d, hd, h1⟩ := h.exists_eq_rename hT hβ hlist
  have hN := hT.isNaming β hβ
  exact ⟨d, hd, (ChainEquiv.of_equiv (.ofBijective _ hN.bijective) hN.degree
    h1).symm.stableEquiv.isStableTameIsomorphic⟩

/-- **The sum of the parts squares to zero.** -/
theorem IsDifferential.isSemifree :
    Windows.IsSemifree SlicedChord.degree fun x => flat β x + half β 1 x + half β (-1) x := by
  obtain ⟨d, hd, h1⟩ := h.exists_eq_rename hT hβ hlist
  let e := Equiv.ofBijective _ (hT.isNaming β hβ).bijective
  have h2 := (hd.isSemifree.rename e.symm (deg' := SlicedChord.degree) fun c => by
    rw [← (hT.isNaming β hβ).degree]
    exact congrArg _ (e.apply_symm_apply c)).1
  convert h2 with x
  exact (rename_symm_rename e _).symm.trans (congrArg _ (h1 x).symm)

end

end Thin.KnotFamily

end KnotContact

end
