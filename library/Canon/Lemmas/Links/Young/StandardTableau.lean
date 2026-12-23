import Canon.Lemmas.Hecke.Seminormal.Module
import Canon.Published.Young.StandardTableau

/-!
# Standard tableaux: two sets of definitions

In `Published.Young` a filling of a finite set `D` of cells is a bijection `D ≃ Fin m`, which
numbers the cells. In `HeckeAlgebraB.Seminormal` it is a map `Fin m → ℕ × ℕ`, which lists the cells
of `D`. The two notions are inverse to each other, and column-standard fillings agree. A standard
filling `HeckeAlgebraB.Seminormal.IsStd` increases for the componentwise order of the cells, and a
standard filling `Published.Young.IsStandard` increases along the rows and down the columns. The two
agree if `D` is convex, as Young diagrams and skew diagrams are. They differ for the two cells
`(0, 0)` and `(1, 1)`, which are comparable but share no row and no column.

## Main results

* `Published.Links.StandardTableau.content_eq`: contents of cells.
* `Published.Links.StandardTableau.fillingEquiv`: fillings.
* `Published.Links.StandardTableau.isColStd_iff`: column-standard fillings.
* `Published.Links.StandardTableau.isStd_iff`: standard fillings of a convex set of cells.
* `Published.Links.StandardTableau.stdEquiv`: the types of standard fillings of a convex set.
* `Published.Links.StandardTableau.exists_isStandard_not_isStd`: a set of cells that is not convex,
  where the two notions differ.
-/

namespace Published.Links.StandardTableau

open HeckeAlgebraB.Seminormal Young

variable {D : Finset (ℕ × ℕ)} {m : ℕ}

/-- The contents `HeckeAlgebraB.Seminormal.content` and `Published.Young.content` are equal. -/
theorem content_eq : HeckeAlgebraB.Seminormal.content = Young.content :=
  rfl

variable (D m) in
/-- Bijections `D ≃ Fin m`, which number the cells of `D`, are the same as the fillings
`HeckeAlgebraB.Seminormal.IsFilling`, which list the cells of `D` by their numbers. -/
@[simps! apply_coe]
noncomputable def fillingEquiv : (D ≃ Fin m) ≃ {t : Fin m → ℕ × ℕ // IsFilling D t} where
  toFun t := ⟨fun i => t.symm i, Subtype.val_injective.comp t.symm.injective, fun c =>
    ⟨fun hc => ⟨t ⟨c, hc⟩, by simp⟩, by rintro ⟨i, rfl⟩; exact (t.symm i).2⟩⟩
  invFun t := (Equiv.ofBijective (fun i => (⟨t.1 i, t.2.mem i⟩ : D))
    ⟨fun i j h => t.2.injective (congrArg Subtype.val h), fun c =>
      let ⟨i, hi⟩ := (t.2.mem_iff c).1 c.2
      ⟨i, Subtype.ext hi⟩⟩).symm
  left_inv t := Equiv.symm_bijective.1 (Equiv.ext fun _ => rfl)
  right_inv t := rfl

/-- A filling is column-standard in the sense of `Published.Young.IsColumnStandard` exactly when it
is in the sense of `HeckeAlgebraB.Seminormal.IsColStd`. -/
theorem isColStd_iff (t : D ≃ Fin m) :
    IsColStd D (fillingEquiv D m t : Fin m → ℕ × ℕ) ↔ IsColumnStandard t := by
  refine ⟨fun h c d h1 h2 => ?_, fun h => ⟨(fillingEquiv D m t).2, fun i j h1 h2 => ?_⟩⟩
  · have h3 := h.mono (t c) (t d)
    simp only [fillingEquiv_apply_coe, Equiv.symm_apply_apply] at h3
    exact (h3 ⟨h2.le, h1.le⟩ h1).lt_of_ne fun h4 => h2.ne (by rw [t.injective h4])
  · rcases h1.1.eq_or_lt with h3 | h3
    · exact (t.symm.injective (Subtype.ext (Prod.ext h3 h2))).le
    · simpa using (h _ _ h2 h3).le

/-- A filling is standard in the sense of `HeckeAlgebraB.Seminormal.IsStd` exactly when it is
monotone for the componentwise order of the cells. -/
theorem isStd_iff_monotone (t : D ≃ Fin m) :
    IsStd D (fillingEquiv D m t : Fin m → ℕ × ℕ) ↔ Monotone t where
  mp h c d hcd := h.mono (t c) (t d) (by simpa using hcd)
  mpr h := ⟨(fillingEquiv D m t).2, fun i j hij => by simpa using h hij⟩

/-- A filling that is standard in the sense of `HeckeAlgebraB.Seminormal.IsStd` is standard in the
sense of `Published.Young.IsStandard`. -/
theorem isStandard_of_isStd {t : D ≃ Fin m}
    (h : IsStd D (fillingEquiv D m t : Fin m → ℕ × ℕ)) : IsStandard t := by
  have h := ((isStd_iff_monotone t).1 h).strictMono_of_injective t.injective
  exact ⟨fun c d h1 h2 => h (Prod.lt_iff.2 (.inr ⟨h1.le, h2⟩)),
    fun c d h1 h2 => h (Prod.lt_iff.2 (.inl ⟨h2, h1.le⟩))⟩

/-- **Standard fillings.** A filling of a convex set of cells, such as a Young diagram or a skew
diagram, is standard in the sense of `HeckeAlgebraB.Seminormal.IsStd` exactly when it is standard in
the sense of `Published.Young.IsStandard`. -/
theorem isStd_iff (hD : (D : Set (ℕ × ℕ)).OrdConnected) (t : D ≃ Fin m) :
    IsStd D (fillingEquiv D m t : Fin m → ℕ × ℕ) ↔ IsStandard t := by
  refine ⟨isStandard_of_isStd, fun h => (isStd_iff_monotone t).2 fun c d hcd => ?_⟩
  obtain ⟨h1, h2⟩ := Prod.le_def.1 hcd
  let e : D := ⟨(c.1.1, d.1.2), hD.out c.2 d.2 ⟨⟨le_rfl, h2⟩, h1, le_rfl⟩⟩
  have hce : t c ≤ t e := by
    rcases h2.eq_or_lt with h2 | h2
    · exact (congrArg t (Subtype.ext (Prod.ext rfl h2) : c = e)).le
    · exact (h.1 c e rfl h2).le
  refine hce.trans ?_
  rcases h1.eq_or_lt with h1 | h1
  · exact (congrArg t (Subtype.ext (Prod.ext h1 rfl) : e = d)).le
  · exact (h.2 e d rfl h1).le

/-- The standard tableaux `Published.Young.StandardTableau` of a convex set of cells are its
standard fillings `HeckeAlgebraB.Seminormal.Std`. -/
@[simps! apply_coe]
noncomputable def stdEquiv (hD : (D : Set (ℕ × ℕ)).OrdConnected) : StandardTableau D m ≃ Std D m :=
  ((fillingEquiv D m).subtypeEquiv fun t => (isStd_iff hD t).symm).trans
    (Equiv.subtypeSubtypeEquivSubtype IsStd.toIsFilling)

/-- The cells `(0, 0)` and `(1, 1)` can be numbered in a way that is standard in the sense of
`Published.Young.IsStandard` and not in the sense of `HeckeAlgebraB.Seminormal.IsStd`. -/
theorem exists_isStandard_not_isStd :
    ∃ t : ({(0, 0), (1, 1)} : Finset (ℕ × ℕ)) ≃ Fin 2,
      IsStandard t ∧ ¬ IsStd {(0, 0), (1, 1)} (fillingEquiv _ _ t : Fin 2 → ℕ × ℕ) := by
  simp_rw [isStd_iff_monotone, Monotone]
  decide

end Published.Links.StandardTableau
