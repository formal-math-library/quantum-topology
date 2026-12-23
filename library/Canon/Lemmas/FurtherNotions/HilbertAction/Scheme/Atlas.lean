import Canon.Lemmas.AlgebraicGeometry.GluedSpectraAction
import Canon.Lemmas.FurtherNotions.HilbertAction.ChartLocalisation

/-!
# The spaces of flags of ideals as schemes

The charts of the flags of ideals of the plane glue to a scheme: the Hilbert scheme of `n` points
for `s = {n}`, and the nested Hilbert scheme for `s = {n, n + 1}`.

## Main definitions

* `Supplements.HilbertKTheory.flagScheme s`: the scheme.
* `Supplements.HilbertKTheory.flagOver s`: the scheme over the complex numbers.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Supplements.HilbertKTheory

open Functions

/-! ### The functions that cut out smaller charts -/

section Overlap

variable {M N : Finset (Finset (ℕ × ℕ))}

open scoped Classical in
variable (M) in
/-- The function on a chart that is not zero where the monomials of `B` are a basis modulo the ideal
of their number. -/
def minor (B : Finset (ℕ × ℕ)) : Functions M :=
  if h : ∃ C : M, Nonempty (B ≃ C.1) then (transition h.choose h.choose_spec.some).det else 1

variable (M N) in
/-- The function that cuts the chart of `N` out of that of `M`. -/
def overlap : Functions M :=
  ∏ B ∈ N, minor M B

theorem exists_overlap_eq_minors (hs : N.image Finset.card = M.image Finset.card) :
    ∃ (C : N → M) (e : ∀ B : N, B.1 ≃ (C B).1), overlap M N = minors C e := by
  have hC (B : N) : ∃ C : M, Nonempty (B.1 ≃ C.1) := by
    obtain ⟨C, hC, hcard⟩ := Finset.mem_image.1 (hs ▸ Finset.mem_image_of_mem _ B.2)
    exact ⟨⟨C, hC⟩, ⟨Fintype.equivOfCardEq (by simpa using hcard.symm)⟩⟩
  refine ⟨fun B => (hC B).choose, fun B => (hC B).choose_spec.some, ?_⟩
  rw [overlap, ← Finset.prod_coe_sort]
  exact Finset.prod_congr rfl fun B _ => dif_pos (hC B)

/-- The functions on a smaller chart are a localisation. -/
theorem isLocalization_overlap (h : M ⊆ N) (hs : N.image Finset.card = M.image Finset.card) :
    let _ := (res h).toRingHom.toAlgebra
    IsLocalization.Away (overlap M N) (Functions N) := by
  let _ := (res h).toRingHom.toAlgebra
  obtain ⟨C, e, he⟩ := exists_overlap_eq_minors hs
  rw [he]
  refine (isLocalization_iff (M := Submonoid.powers (minors C e)) _).2 ⟨?_, fun a => ?_,
    fun {x y} hxy => ?_⟩
  · rintro ⟨_, k, rfl⟩
    exact (map_pow (res h) (minors C e) k) ▸ (isUnit_res_minors C e h).pow k
  · obtain ⟨k, x, hx⟩ := exists_res_eq_minors_pow_mul C e subset_rfl h Finset.subset_union_right a
    rw [mul_comm, ← map_pow] at hx
    exact ⟨(x, ⟨_, k, rfl⟩), hx.symm⟩
  · obtain ⟨k, hk⟩ := exists_minors_pow_mul_eq_zero C e subset_rfl h Finset.subset_union_right
      (x := x - y) ((map_sub (res h) x y).trans (sub_eq_zero.2 hxy))
    rw [res_self, mul_sub, sub_eq_zero] at hk
    exact ⟨⟨_, k, rfl⟩, hk⟩

end Overlap

/-! ### The scheme -/

variable {s : Finset ℕ}

/-- The charts of the flags with the colengths in `s`. -/
abbrev ChartSet (s : Finset ℕ) : Type :=
  {M : Finset (Finset (ℕ × ℕ)) // M.image Finset.card = s}

/-- Two charts meet in the chart of the union of their sets of monomials. -/
@[reducible]
def semilatticeSupChartSet : SemilatticeSup (ChartSet s) :=
  Subtype.semilatticeSup fun {_ _} hM hN => by
    rw [Finset.sup_eq_union, Finset.image_union, hM, hN, Finset.union_self]

attribute [local instance] semilatticeSupChartSet

variable (s) in
/-- The rings of functions on the charts. -/
def chartRings : ChartSet s ⥤ CommRingCat.{0} where
  obj M := .of (Functions M.1)
  map h := CommRingCat.ofHom (res (leOfHom h)).toRingHom
  map_id _ := CommRingCat.hom_ext (RingHom.ext (res_self subset_rfl))
  map_comp f g := CommRingCat.hom_ext <| RingHom.ext fun a =>
    (res_res (leOfHom f) (leOfHom g) a).symm

/-- The function that cuts the chart of `N` out of that of `M`. -/
def chartOverlap (M N : ChartSet s) : (chartRings s).obj M :=
  overlap M.1 N.1

instance : GluedSpectra.IsAtlas (chartRings s) chartOverlap where
  away {M N} h := isLocalization_overlap (leOfHom h) (N.2.trans M.2.symm)
  dvd {M N P} _ _ := ⟨overlap M.1 (N.1 ∩ P.1), Finset.prod_union_inter.symm⟩

variable (s) in
/-- The space of the flags of ideals with the colengths in `s`. -/
abbrev flagScheme : Scheme.{0} :=
  GluedSpectra.glued (chartRings s)

instance (M : ChartSet s) : Algebra ℂ ((chartRings s).obj M) :=
  inferInstanceAs (Algebra ℂ (Functions M.1))

instance : GluedSpectra.IsAlgebraDiagram (chartRings s) ℂ where
  map_algebraMap h := (res (leOfHom h)).commutes

variable (s) in
/-- The space of flags over the complex numbers. -/
def flagOver : Over (Spec (.of ℂ)) :=
  GluedSpectra.overGlued (chartRings s) ℂ

end Supplements.HilbertKTheory

end
