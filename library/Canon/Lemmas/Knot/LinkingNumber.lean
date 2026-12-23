/-
Basic properties of the linking numbers of links in Euclidean 3-space and in the 3-sphere.
-/
import Canon.Knot.LinkingNumber
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.LinkingIntegral

/-!
# Properties of linking numbers

* In `ℝ³`: the linking number `Knot.Link.linkingNumber` is symmetric, vanishes on the diagonal, is
  compatible with sublinks and relabellings, and is an isotopy invariant
  (`Knot.Link.IsotopicB.linkingNumber_eq`); it does not change when all components are reversed
  (`Knot.Link.linkingNumber_reverse`), it changes sign when one of the two components is reversed
  or when the link is replaced by its mirror image (`Knot.Link.linkingNumber_reorient`,
  `Knot.Link.linkingNumber_mirror`), it is the Gauss linking integral divided by `4π`
  (`Knot.Link.linkingNumber_cast`), it vanishes on the trivial links
  (`Knot.Link.linkingNumber_unlink`) and is `-1` on the Hopf link
  (`Knot.Link.linkingNumber_hopfLink`).
* In `S³`: the linking number `Knot.Link.sphereLinkingNumber` does not depend on the link of `ℝ³`
  chosen in its definition (`Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere`), it gives
  back the linking number of `ℝ³` on the image of a link of `ℝ³`
  (`Knot.Link.sphereLinkingNumber_toSphere`), is an isotopy invariant, symmetric, and compatible
  with sublinks and relabellings; the linking matrix is symmetric.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace Link

variable {n : ℕ}

/-! ### Links in `ℝ³` -/

/-- Two different components of a link do not meet. -/
theorem apply_ne_of_ne (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {i j : Fin n} (hij : i ≠ j)
    (s t : ℝ) : L i s ≠ L j t := fun h => hij (L.injective h).1

/-- Along a smooth family of links in `ℝ³` the Gauss linking integral of two different components
is constant. -/
theorem IsSmoothFamily.linkingIntegral_eq {F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hF : IsSmoothFamily F) {i j : Fin n} (hij : i ≠ j) (u u' : ℝ) :
    linkingIntegral (F u i) (F u j) = linkingIntegral (F u' i) (F u' j) :=
  linkingIntegral_eq_of_contMDiff_family (F := fun u i => F u i) hF (fun u i => (F u).periodic i)
    (fun u _ _ _ _ h => ((F u).injective h).1) hij u u'

/-- The linking number of two different components of a link in `ℝ³` is the integer nearest to
their Gauss linking integral divided by `4π`. -/
theorem linkingNumber_of_ne (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {i j : Fin n}
    (hij : i ≠ j) :
    L.linkingNumber i j = round (linkingIntegral (L i) (L j) / (4 * Real.pi)) := by
  simp [linkingNumber, hij, curveLinkingNumber]

/-- A component of a link in `ℝ³` has linking number `0` with itself. -/
@[simp] theorem linkingNumber_self (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) :
    L.linkingNumber i i = 0 := by
  simp [linkingNumber]

/-- The linking number of two components of a link in `ℝ³` is an isotopy invariant. -/
theorem IsotopicB.linkingNumber_eq {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') (i j : Fin n) : L.linkingNumber i j = L'.linkingNumber i j := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  by_cases hij : i = j
  · simp [hij]
  · rw [linkingNumber_of_ne _ hij, linkingNumber_of_ne _ hij,
      IsSmoothFamily.linkingIntegral_eq hF hij 0 1]

/-- The linking number of two components of a link in `ℝ³` is symmetric. -/
theorem linkingNumber_symm (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i j : Fin n) :
    L.linkingNumber i j = L.linkingNumber j i := by
  by_cases hij : i = j
  · rw [hij]
  · rw [L.linkingNumber_of_ne hij, L.linkingNumber_of_ne (Ne.symm hij),
      L.linkingIntegral_symm hij]

/-- Linking numbers of a sublink are linking numbers of the link. -/
theorem linkingNumber_sublink {m : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (f : Fin m ↪ Fin n) (a b : Fin m) :
    (L.sublink f).linkingNumber a b = L.linkingNumber (f a) (f b) := by
  by_cases hab : a = b
  · simp [hab]
  · have hf : f a ≠ f b := fun h => hab (f.injective h)
    rw [linkingNumber_of_ne _ hab, linkingNumber_of_ne _ hf]
    rfl

/-- Linking numbers of a relabelled link are linking numbers of the link. -/
theorem linkingNumber_reindex (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
    (L.reindex σ).linkingNumber a b = L.linkingNumber (σ a) (σ b) :=
  L.linkingNumber_sublink σ.toEmbedding a b

/-- The total linking number of a link in `ℝ³` is an isotopy invariant. -/
theorem IsotopicB.totalLinkingNumber_eq {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') : L.totalLinkingNumber = L'.totalLinkingNumber := by
  simp only [totalLinkingNumber, h.linkingNumber_eq]

/-- A link in `ℝ³` with a single component has no linking number but `0`. -/
theorem linkingNumber_eq_zero_of_fin_one (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (a b : Fin 1) : L.linkingNumber a b = 0 := by
  rw [Subsingleton.elim a b, linkingNumber_self]

/-- The linking numbers of a single component of a link in `ℝ³`, taken as a knot, vanish. -/
theorem linkingNumber_component (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (a b : Fin 1) : (L.component i).linkingNumber a b = 0 :=
  linkingNumber_eq_zero_of_fin_one _ a b

/-- Links of `ℝ³` that are equivalent as oriented links have the same linking numbers, up to the
relabelling of the components. -/
theorem Equivalent.exists_perm_linkingNumber_eq
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.Equivalent L') :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j, L.linkingNumber (σ i) (σ j) = L'.linkingNumber i j := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ, fun i j => by rw [← hσ.linkingNumber_eq i j, linkingNumber_reindex]⟩

/-! ### Reversal of components and mirror image in `ℝ³` -/

/-- Reversing the orientation of all components of a link in `ℝ³` does not change its linking
numbers. -/
theorem linkingNumber_reverse (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i j : Fin n) :
    L.reverse.linkingNumber i j = L.linkingNumber i j := by
  by_cases hij : i = j
  · simp [hij]
  · rw [linkingNumber_of_ne _ hij, linkingNumber_of_ne _ hij, linkingIntegral_reverse]

/-- Reversing the orientation of some components of a link in `ℝ³` does not change the linking
number of two components that are both reversed or both kept. -/
theorem linkingNumber_reorient_of_eq (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {ε : Fin n → Bool} {i j : Fin n} (h : ε i = ε j) :
    (L.reorient ε).linkingNumber i j = L.linkingNumber i j := by
  by_cases hij : i = j
  · simp [hij]
  · rw [linkingNumber_of_ne _ hij, linkingNumber_of_ne _ hij, linkingIntegral_reorient, h]
    cases ε j <;> simp

/-- If the Gauss linking integral of two curves is an integer multiple of `4π`, then the linking
number of the two curves is that integer. -/
theorem curveLinkingNumber_eq_of_linkingIntegral_eq {α β : ℝ → EuclideanSpace ℝ (Fin 3)} {m : ℤ}
    (h : linkingIntegral α β = 4 * Real.pi * m) : curveLinkingNumber α β = m := by
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  rw [curveLinkingNumber, h, mul_div_cancel_left₀ _ hpi, round_intCast]

/-- If the Gauss linking integral of two different components of a link in `ℝ³` is an integer
multiple of `4π`, then the linking number of the two components is that integer. -/
theorem linkingNumber_eq_of_linkingIntegral_eq (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {i j : Fin n} (hij : i ≠ j) {m : ℤ} (h : linkingIntegral (L i) (L j) = 4 * Real.pi * m) :
    L.linkingNumber i j = m := by
  rw [linkingNumber, if_neg hij, curveLinkingNumber_eq_of_linkingIntegral_eq h]

/-- The linking number of two different components of a link in `ℝ³`, as a real number, is their
Gauss linking integral divided by `4π`: the integral is an integer multiple of `4π`, so that
nothing is lost in taking the nearest integer. -/
theorem linkingNumber_cast (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {i j : Fin n}
    (hij : i ≠ j) : (L.linkingNumber i j : ℝ) = linkingIntegral (L i) (L j) / (4 * Real.pi) := by
  obtain ⟨m, hm⟩ := L.exists_int_linkingIntegral hij
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  rw [L.linkingNumber_eq_of_linkingIntegral_eq hij hm, hm, mul_div_cancel_left₀ _ hpi]

/-- Reversing the orientation of some components of a link in `ℝ³` multiplies the linking number
of two components by `-1` for each of the two that is reversed. -/
theorem linkingNumber_reorient (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (ε : Fin n → Bool)
    (i j : Fin n) :
    (L.reorient ε).linkingNumber i j =
      (bif ε i then -1 else 1) * (bif ε j then -1 else 1) * L.linkingNumber i j := by
  by_cases hij : i = j
  · simp [hij]
  · have h := (L.reorient ε).linkingNumber_cast hij
    rw [linkingIntegral_reorient, mul_div_assoc, ← L.linkingNumber_cast hij] at h
    have h' : ((L.reorient ε).linkingNumber i j : ℝ) =
        (((bif ε i then -1 else 1) * (bif ε j then -1 else 1) * L.linkingNumber i j : ℤ) : ℝ) := by
      rw [h]
      cases ε i <;> cases ε j <;> simp
    exact_mod_cast h'

/-- Reversing the orientation of exactly one of two components of a link in `ℝ³` changes the
sign of their linking number. -/
theorem linkingNumber_reorient_of_ne (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {ε : Fin n → Bool} {i j : Fin n} (h : ε i ≠ ε j) :
    (L.reorient ε).linkingNumber i j = -L.linkingNumber i j := by
  rw [linkingNumber_reorient]
  cases hi : ε i <;> cases hj : ε j <;> simp_all

/-- The linking numbers of the mirror image of a link in `ℝ³` are the opposites of the linking
numbers of the link. -/
theorem linkingNumber_mirror (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i j : Fin n) :
    L.mirror.linkingNumber i j = -L.linkingNumber i j := by
  by_cases hij : i = j
  · simp [hij]
  · have h := L.mirror.linkingNumber_cast hij
    rw [linkingIntegral_mirror, neg_div, ← L.linkingNumber_cast hij] at h
    exact_mod_cast h

/-! ### Values in `ℝ³` -/

/-- Two components of a link in `ℝ³` whose Gauss linking integral vanishes have linking number
`0`. -/
theorem linkingNumber_eq_zero_of_linkingIntegral_eq_zero
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {i j : Fin n}
    (h : linkingIntegral (L i) (L j) = 0) : L.linkingNumber i j = 0 := by
  by_cases hij : i = j
  · simp [hij]
  · rw [linkingNumber_of_ne _ hij, h, zero_div, round_zero]

/-- All linking numbers of a trivial link vanish. -/
theorem linkingNumber_unlink (n : ℕ) (i j : Fin n) : (unlink n).linkingNumber i j = 0 :=
  (unlink n).linkingNumber_eq_zero_of_linkingIntegral_eq_zero (Knot.linkingIntegral_unlink n i j)

/-- The two components of the Hopf link have linking number `-1`. -/
theorem linkingNumber_hopfLink {i j : Fin 2} (hij : i ≠ j) : hopfLink.linkingNumber i j = -1 := by
  refine hopfLink.linkingNumber_eq_of_linkingIntegral_eq hij ?_
  rw [Knot.linkingIntegral_hopfLink hij]
  push_cast
  ring

/-- The two components of the mirror image of the Hopf link have linking number `1`. -/
theorem linkingNumber_mirror_hopfLink {i j : Fin 2} (hij : i ≠ j) :
    hopfLink.mirror.linkingNumber i j = 1 := by
  rw [linkingNumber_mirror, linkingNumber_hopfLink hij, neg_neg]

/-- Reversing one component of the Hopf link gives a link whose two components have linking
number `1`. -/
theorem linkingNumber_reorient_hopfLink :
    (hopfLink.reorient ![true, false]).linkingNumber 0 1 = 1 := by
  rw [linkingNumber_reorient_of_ne _ (by decide), linkingNumber_hopfLink (by decide), neg_neg]

/-! ### Links in `S³` -/

/-- The linking number of two components of a link `L` in the 3-sphere is the linking number of
the corresponding components of every link `k` of `ℝ³` whose image in the sphere is isotopic to
`L`: the choice of `k` does not matter. -/
theorem sphereLinkingNumber_eq_of_isotopic_toSphere
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.IsotopicB k.toSphere) (i j : Fin n) :
    L.sphereLinkingNumber i j = k.linkingNumber i j :=
  (isotopic_of_isotopic_toSphere_both (Classical.choose_spec L.exists_isotopic_toSphere)
    h).linkingNumber_eq i j

/-- On the image in the 3-sphere of a link of `ℝ³`, the linking number of the sphere is the
linking number of `ℝ³`. -/
@[simp] theorem sphereLinkingNumber_toSphere (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (i j : Fin n) : k.toSphere.sphereLinkingNumber i j = k.linkingNumber i j :=
  sphereLinkingNumber_eq_of_isotopic_toSphere (IsotopicB.refl _) i j

/-- The linking number of two components of a link in the 3-sphere is an isotopy invariant. -/
theorem IsotopicB.sphereLinkingNumber_eq
    {L L' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L')
    (i j : Fin n) : L.sphereLinkingNumber i j = L'.sphereLinkingNumber i j := by
  obtain ⟨k, hk⟩ := L'.exists_isotopic_toSphere
  rw [sphereLinkingNumber_eq_of_isotopic_toSphere (h.trans hk),
    sphereLinkingNumber_eq_of_isotopic_toSphere hk]

/-- A component of a link in the 3-sphere has linking number `0` with itself. -/
@[simp] theorem sphereLinkingNumber_self
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i : Fin n) :
    L.sphereLinkingNumber i i = 0 :=
  linkingNumber_self _ i

/-- The linking number of two components of a link in the 3-sphere is symmetric. -/
theorem sphereLinkingNumber_symm
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i j : Fin n) :
    L.sphereLinkingNumber i j = L.sphereLinkingNumber j i :=
  linkingNumber_symm _ i j

/-- Linking numbers of a sublink of a link in the 3-sphere are linking numbers of the link. -/
theorem sphereLinkingNumber_sublink {m : ℕ}
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (f : Fin m ↪ Fin n)
    (a b : Fin m) : (L.sublink f).sphereLinkingNumber a b = L.sphereLinkingNumber (f a) (f b) := by
  obtain ⟨k, hk⟩ := L.exists_isotopic_toSphere
  have h : (L.sublink f).IsotopicB (k.sublink f).toSphere := hk.sublink f
  rw [sphereLinkingNumber_eq_of_isotopic_toSphere h,
    sphereLinkingNumber_eq_of_isotopic_toSphere hk, linkingNumber_sublink]

/-- Linking numbers of a relabelled link in the 3-sphere are linking numbers of the link. -/
theorem sphereLinkingNumber_reindex
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (σ : Equiv.Perm (Fin n))
    (a b : Fin n) : (L.reindex σ).sphereLinkingNumber a b = L.sphereLinkingNumber (σ a) (σ b) :=
  L.sphereLinkingNumber_sublink σ.toEmbedding a b

/-- Reversing the orientation of some components of a link in the 3-sphere multiplies the linking
number of two components by `-1` for each of the two that is reversed. -/
theorem sphereLinkingNumber_reorient
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (ε : Fin n → Bool)
    (i j : Fin n) :
    (L.reorient ε).sphereLinkingNumber i j =
      (bif ε i then -1 else 1) * (bif ε j then -1 else 1) * L.sphereLinkingNumber i j := by
  obtain ⟨k, hk⟩ := L.exists_isotopic_toSphere
  have h : (L.reorient ε).IsotopicB (k.reorient ε).toSphere := hk.reorient ε
  rw [sphereLinkingNumber_eq_of_isotopic_toSphere h,
    sphereLinkingNumber_eq_of_isotopic_toSphere hk, linkingNumber_reorient]

/-- Reversing the orientation of exactly one of two components of a link in the 3-sphere changes
the sign of their linking number. -/
theorem sphereLinkingNumber_reorient_of_ne
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) {ε : Fin n → Bool}
    {i j : Fin n} (h : ε i ≠ ε j) :
    (L.reorient ε).sphereLinkingNumber i j = -L.sphereLinkingNumber i j := by
  rw [sphereLinkingNumber_reorient]
  cases hi : ε i <;> cases hj : ε j <;> simp_all

/-- Reversing the orientation of two components of a link in the 3-sphere together, or of none of
them, does not change their linking number. -/
theorem sphereLinkingNumber_reorient_of_eq
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) {ε : Fin n → Bool}
    {i j : Fin n} (h : ε i = ε j) :
    (L.reorient ε).sphereLinkingNumber i j = L.sphereLinkingNumber i j := by
  rw [sphereLinkingNumber_reorient, h]
  cases ε j <;> simp

/-- Reversing the orientation of all components of a link in the 3-sphere does not change its
linking numbers. -/
theorem sphereLinkingNumber_reverse
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i j : Fin n) :
    L.reverse.sphereLinkingNumber i j = L.sphereLinkingNumber i j :=
  L.sphereLinkingNumber_reorient_of_eq rfl

/-- The diagonal entries of the linking matrix are the framings. -/
@[simp] theorem linkingMatrix_apply_self
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (f : Fin n → ℤ)
    (i : Fin n) : L.linkingMatrix f i i = f i := by
  simp [linkingMatrix]

/-- The entries of the linking matrix off the diagonal are the linking numbers. -/
theorem linkingMatrix_apply_of_ne
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (f : Fin n → ℤ)
    {i j : Fin n} (hij : i ≠ j) : L.linkingMatrix f i j = L.sphereLinkingNumber i j := by
  simp [linkingMatrix, hij]

/-- The linking matrix is symmetric. -/
theorem linkingMatrix_isSymm (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (f : Fin n → ℤ) : (L.linkingMatrix f).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  by_cases hij : i = j
  · rw [hij]
  · rw [linkingMatrix_apply_of_ne _ _ hij, linkingMatrix_apply_of_ne _ _ (Ne.symm hij),
      sphereLinkingNumber_symm]

/-- The linking matrix of a link in the 3-sphere is an isotopy invariant. -/
theorem IsotopicB.linkingMatrix_eq
    {L L' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L')
    (f : Fin n → ℤ) : L.linkingMatrix f = L'.linkingMatrix f := by
  ext i j
  simp only [linkingMatrix, Matrix.of_apply, h.sphereLinkingNumber_eq]

/-- A link in the 3-sphere is algebraically split exactly when its linking matrix is diagonal. -/
theorem isAlgebraicallySplit_iff_linkingMatrix
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (f : Fin n → ℤ) :
    L.IsAlgebraicallySplit ↔ L.linkingMatrix f = Matrix.diagonal f := by
  constructor
  · intro h
    ext i j
    by_cases hij : i = j
    · simp [hij]
    · rw [linkingMatrix_apply_of_ne _ _ hij, h i j hij, Matrix.diagonal_apply_ne _ hij]
  · intro h i j hij
    rw [← linkingMatrix_apply_of_ne L f hij, h, Matrix.diagonal_apply_ne _ hij]

/-- Being algebraically split is an isotopy invariant of links in the 3-sphere. -/
theorem IsotopicB.isAlgebraicallySplit_iff
    {L L' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L') :
    L.IsAlgebraicallySplit ↔ L'.IsAlgebraicallySplit := by
  simp only [IsAlgebraicallySplit, h.sphereLinkingNumber_eq]

/-- The image in the 3-sphere of a link of `ℝ³` is algebraically split exactly when the linking
numbers of its pairs of different components in `ℝ³` vanish. -/
theorem isAlgebraicallySplit_toSphere (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    k.toSphere.IsAlgebraicallySplit ↔ ∀ i j, i ≠ j → k.linkingNumber i j = 0 := by
  simp only [IsAlgebraicallySplit, sphereLinkingNumber_toSphere]

/-- Reversing the orientation of some components of a link in the 3-sphere does not change
whether it is algebraically split. -/
theorem isAlgebraicallySplit_reorient
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (ε : Fin n → Bool) :
    (L.reorient ε).IsAlgebraicallySplit ↔ L.IsAlgebraicallySplit := by
  have key : ∀ i j, (L.reorient ε).sphereLinkingNumber i j = 0 ↔ L.sphereLinkingNumber i j = 0 := by
    intro i j
    rw [sphereLinkingNumber_reorient]
    cases ε i <;> cases ε j <;> simp
  simp only [IsAlgebraicallySplit, key]

end Link

end Knot
