/-
The coefficients of a triangle of `+`, read on renamed generators.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Algebra

/-!
# Renamed generators in a triangle of `+`

The generators of a quadruple of families are those of diagrams of the manifolds up to a renaming.
The identities and the triangularity of the coefficients of a triangle of `+` hold for the
renamed coefficients.

## Main results

* `FloerTheory.NegativeDefinite.convolve_comp_equiv`: convolutions of renamed coefficients.
* `FloerTheory.NegativeDefinite.orderedData_comp_equiv`,
  `FloerTheory.NegativeDefinite.orderedData_comp_equiv_third`: the data on renamed generators.
-/

open FloerAnalysis.FlavourLevels FloerAnalysis.Surgery.Plus

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {R : Type*} [CommRing R] {G G' G'' D D' D'' : Type*}

/-- A convolution of renamed coefficients is the renamed convolution. -/
theorem convolve_comp_equiv (a : G → G' → ℤ → R) (b : G' → G'' → ℤ → R) (p : D → G)
    (q : D' ≃ G') (s : D'' → G'') :
    convolve (fun x y => a (p x) (q y)) (fun y z => b (q y) (s z)) =
      fun x z => convolve a b (p x) (s z) := by
  funext x z n
  exact finsum_comp_equiv q (f := fun y => ∑ k ∈ Finset.Icc 0 n, a (p x) y k * b y (s z) (n - k))

variable {GA GB GC DA DB : Type*} {cA : GA → GA → ℤ → ZMod 2} {cB : GB → GB → ℤ → ZMod 2}
  {cC : GC → GC → ℤ → ZMod 2} {f : GA → GB → ℤ → ZMod 2} {g : GB → GC → ℤ → ZMod 2}
  {H : GA → GC → ℤ → ZMod 2} {e : GA ⊕ GC ≃ GB} {lt : GA ⊕ GC → GA ⊕ GC → Prop}

/-- **The data of a triangle of `+` on renamed generators.** -/
theorem orderedData_comp_equiv (T : OrderedData cA cB cC f g H e lt) (p : DA ≃ GA) (q : DB ≃ GB) :
    OrderedData (fun x y => cA (p x) (p y)) (fun x y => cB (q x) (q y)) cC
      (fun x y => f (p x) (q y)) (fun x z => g (q x) z) (fun x z => H (p x) z)
      (((Equiv.sumCongr p (Equiv.refl GC)).trans e).trans q.symm)
      (fun u v => lt (Sum.map p id u) (Sum.map p id v)) where
  cA_neg x y := T.cA_neg _ _
  cB_neg x y := T.cB_neg _ _
  cC_neg := T.cC_neg
  f_neg x y := T.f_neg _ _
  g_neg x y := T.g_neg _ _
  H_neg x y := T.H_neg _ _
  cA_sq := by rw [convolve_comp_equiv cA cA p p p, T.cA_sq]; rfl
  cB_sq := by rw [convolve_comp_equiv cB cB q q q, T.cB_sq]; rfl
  cC_sq := T.cC_sq
  f_comm := by
    rw [convolve_comp_equiv cA f p p q, T.f_comm, ← convolve_comp_equiv f cB p q q]
  g_comm := ((convolve_comp_equiv cB g q q id).trans (congrArg (fun k x z => k (q x) z)
    T.g_comm)).trans (convolve_comp_equiv g cC q (Equiv.refl GC) id).symm
  null := (congrArg₂ (· + ·) (convolve_comp_equiv cA H p p id)
      (convolve_comp_equiv H cC p (Equiv.refl GC) id)).trans
    ((congrArg (fun k x z => k (p x) z) T.null).trans (convolve_comp_equiv f g p q id).symm)
  f_diag x := by
    simpa using T.f_diag (p x)
  f_lower x x' hne hx := T.f_lower (p x) (p x') (p.injective.ne hne) (by simpa using hx)
  g_diag y := by
    simpa using T.g_diag y
  g_lower y y' hne hy := T.g_lower y y' hne (by simpa using hy)
  cB_lower y x hx := T.cB_lower y (p x) (by simpa using hx)
  H_lower x y := T.H_lower (p x) y

/-- **The data of a triangle of `+` on renamed generators of the third group.** -/
theorem orderedData_comp_equiv_third {DC : Type*} (T : OrderedData cA cB cC f g H e lt)
    (r : DC ≃ GC) :
    OrderedData cA cB (fun x y => cC (r x) (r y)) f (fun x z => g x (r z))
      (fun x z => H x (r z)) ((Equiv.sumCongr (Equiv.refl GA) r).trans e)
      (fun u v => lt (Sum.map id r u) (Sum.map id r v)) where
  cA_neg := T.cA_neg
  cB_neg := T.cB_neg
  cC_neg x y := T.cC_neg _ _
  f_neg := T.f_neg
  g_neg x y := T.g_neg _ _
  H_neg x y := T.H_neg _ _
  cA_sq := T.cA_sq
  cB_sq := T.cB_sq
  cC_sq := by rw [convolve_comp_equiv cC cC r r r, T.cC_sq]; rfl
  f_comm := T.f_comm
  g_comm := ((convolve_comp_equiv cB g id (Equiv.refl GB) r).trans (congrArg (fun k x z => k x (r z))
    T.g_comm)).trans (convolve_comp_equiv g cC id r r).symm
  null := (congrArg₂ (· + ·) (convolve_comp_equiv cA H id (Equiv.refl GA) r)
      (convolve_comp_equiv H cC id r r)).trans
    ((congrArg (fun k x z => k x (r z)) T.null).trans
      (convolve_comp_equiv f g id (Equiv.refl GB) r).symm)
  f_diag x := by
    simpa using T.f_diag x
  f_lower x x' hne hx := T.f_lower x x' hne (by simpa using hx)
  g_diag y := by
    simpa using T.g_diag (r y)
  g_lower y y' hne hy := T.g_lower (r y) (r y') (r.injective.ne hne) (by simpa using hy)
  cB_lower y x hx := T.cB_lower (r y) x (by simpa using hx)
  H_lower x y := T.H_lower x (r y)

end FloerTheory.NegativeDefinite

end
