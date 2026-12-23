import Canon.LanglandsStatement.Satake.ConvolutionStructure
import Canon.Lemmas.LanglandsSatake.CentralCocharacter
import Canon.Lemmas.LanglandsSatake.FibreFunctorLines
import Canon.Lemmas.LanglandsStatement.Satake.CellOrder
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologyInclusion
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologySystemExistence
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologySystemSimple

/-!
# Lines of a fibre functor on the Satake category

Let `ω` be an additive monoidal functor on the Satake category, graded by cocharacters with the
weights of the intersection cohomology objects, every object being a sum of these.  An object
with one-dimensional image is some `IC_c` with `c` orthogonal to the roots, as otherwise it has
two weights, and it is then invertible with inverse `IC_{-c}`.

## Main results

* `LanglandsSatake.exists_centralCocharacter_of_finrank_eq_one`: lines are central `IC`.
* `LanglandsSatake.exists_tensor_inverse`: lines are invertible.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands DerivedGeometry

universe u

namespace LanglandsSatake

open LanglandsStatement

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)

include hG ρ in
/-- A cocharacter orthogonal to the roots is the only one whose translation lies in its orbit. -/
theorem eq_of_grassmannianPoint_mem_central {c l : X →+ ℤ}
    (hc : ∀ α ∈ P.positiveRoots, c α = 0)
    (hl : P.grassmannianPoint l ∈ closure (P.arcOrbit c)) : l = c := by
  obtain ⟨N, hb⟩ := ρ.exists_isBounded (P.loopPoint c)
  have hdom := (isDominant_neg_of_orthogonal P hc).1
  obtain ⟨y, hy⟩ := (P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hdom).1.2 hl
  obtain ⟨y', hy'⟩ := (P.semiInfiniteOrbit_inter_closure_arcOrbit hG c hdom).1.2
    (grassmannianPoint_mem_closure_arcOrbit P c)
  exact P.eq_of_mem_semiInfiniteOrbit hG hy.1
    (subsingleton_closure_arcOrbit hG P ρ hc hb hy.2 hy'.2 ▸ hy'.1)

variable (ω : ρ.SatakeCategory P ⥤ ModuleCat.{u} k) (wt : ω.Grading (X →+ ℤ))
  [∀ A, _root_.Module.Finite k (ω.obj A)] [ω.Additive]
  (hsum : ∀ A, ρ.IsSumOfIntersectionCohomology P A)
  (hpos : ∀ (m l : X →+ ℤ) (A : ρ.SatakeCategory P), P.IsDominant m →
    ρ.IsIntersectionCohomologySystem P m A → P.grassmannianPoint l ∈ closure (P.arcOrbit m) →
    wt.part A l ≠ ⊥)
  (hone : ∀ (c l : X →+ ℤ) (A : ρ.SatakeCategory P), (∀ α ∈ P.positiveRoots, c α = 0) →
    ρ.IsIntersectionCohomologySystem P c A → Module.finrank k (wt.part A l) ≤ 1 ∧
      (P.grassmannianPoint l ∉ closure (P.arcOrbit c) → wt.part A l = ⊥))

omit [ω.Additive] in
include hG hpos hone in
/-- For `c` orthogonal to the roots the image of `IC_c` is a line of weight `c`. -/
theorem finrank_obj_central {c : X →+ ℤ} {A : ρ.SatakeCategory P}
    (hc : ∀ α ∈ P.positiveRoots, c α = 0) (hA : ρ.IsIntersectionCohomologySystem P c A) :
    Module.finrank k (ω.obj A) = 1 ∧ wt.part A c ≠ ⊥ := by
  have hne := hpos c c A (isDominant_neg_of_orthogonal P hc).1 hA
    (grassmannianPoint_mem_closure_arcOrbit P c)
  refine ⟨?_, hne⟩
  have htop : wt.part A c = ⊤ := by
    refine eq_top_iff.2 ((wt.iSup_eq_top A).ge.trans (iSup_le fun l => ?_))
    by_cases hl : l = c
    · exact hl ▸ le_rfl
    · rw [(hone c l A hc hA).2 fun h => hl (eq_of_grassmannianPoint_mem_central hG P ρ hc h)]
      exact bot_le
  have hle := (hone c c A hc hA).1
  have hge := Submodule.one_le_finrank_iff.2 hne
  rw [htop, finrank_top] at hle hge
  exact le_antisymm hle hge

include hG hsum hpos in
/-- **An object with one-dimensional image is `IC_c` for `c` orthogonal to the roots.** -/
theorem exists_centralCocharacter_of_finrank_eq_one {L : ρ.SatakeCategory P}
    (hL : Module.finrank k (ω.obj L) = 1) :
    ∃ (c : X →+ ℤ) (B : ρ.SatakeCategory P), (∀ α ∈ P.positiveRoots, c α = 0) ∧
      ρ.IsIntersectionCohomologySystem P c B ∧ Nonempty (L ≅ B) := by
  obtain ⟨r, l, B, hB, b, rfl, ⟨hb⟩⟩ := hsum L
  have hge : ∀ i, 1 ≤ Module.finrank k (ω.obj (B i)) := fun i =>
    (Submodule.one_le_finrank_iff.2 (hpos _ _ _ (hB i).1 (hB i).2
      (grassmannianPoint_mem_closure_arcOrbit P (l i)))).trans (Submodule.finrank_le _)
  rw [finrank_obj_bicone hb] at hL
  obtain rfl : r = 1 := by
    have h1 : r ≤ 1 := by
      have := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin r))) => hge i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
        hL] at this
      exact this
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with rfl | h
    · simp at hL
    · exact h
  rw [Fin.sum_univ_one] at hL
  refine ⟨l 0, B 0, fun α hα => by_contra fun hne => ?_, (hB 0).2, ⟨?_⟩⟩
  · obtain ⟨m, hm, hmem⟩ := exists_ne_grassmannianPoint_mem hG P (hB 0).1 ⟨α, hα, hne⟩
    exact hm (degree_unique_of_finrank_eq_one wt hL (hpos _ _ _ (hB 0).1 (hB 0).2 hmem)
      (hpos _ _ _ (hB 0).1 (hB 0).2 (grassmannianPoint_mem_closure_arcOrbit P (l 0))))
  · refine { hom := b.π 0, inv := b.ι 0, hom_inv_id := ?_, inv_hom_id := bicone_ι_π_self b 0 }
    have h := IsBilimit.total hb
    rwa [Fin.sum_univ_one] at h

variable [MonoidalCategory (ρ.SatakeCategory P)] [ω.Monoidal]

include hG hsum hpos hone in
/-- **Objects with one-dimensional image are invertible**, the monoidal structure of `ω` adding
weights. -/
theorem exists_tensor_inverse (hwt : wt.IsMonoidal) (L : ρ.SatakeCategory P)
    (hL : Module.finrank k (ω.obj L) = 1) :
    ∃ L' : ρ.SatakeCategory P, Nonempty (L ⊗ L' ≅ 𝟙_ (ρ.SatakeCategory P)) := by
  have key : ∀ (L : ρ.SatakeCategory P) (a : X →+ ℤ), Module.finrank k (ω.obj L) = 1 →
      wt.part L a ≠ ⊥ → (∀ α ∈ P.positiveRoots, a α = 0) ∧
        ∃ B, ρ.IsIntersectionCohomologySystem P a B ∧ Nonempty (L ≅ B) := by
    intro L a hL ha
    obtain ⟨c, B, hc, hB, ⟨e⟩⟩ :=
      exists_centralCocharacter_of_finrank_eq_one hG P ρ ω wt hsum hpos hL
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha
    have ha' : wt.part B a ≠ ⊥ := fun h => hx0 <| by
      have h1 := wt.map_mem e.hom hx
      rw [h, Submodule.mem_bot] at h1
      exact (ω.mapIso e).toLinearEquiv.injective (h1.trans (map_zero _).symm)
    obtain ⟨h1, hne⟩ := finrank_obj_central hG P ρ ω wt hpos hone hc hB
    obtain rfl := degree_unique_of_finrank_eq_one wt h1 ha' hne
    exact ⟨hc, B, hB, ⟨e⟩⟩
  refine exists_tensor_inverse_of_degrees wt hwt (fun L L' a hL hL' ha ha' => ?_)
    (fun L a hL ha => ?_) L hL
  · obtain ⟨hd, B, hB, ⟨e⟩⟩ := key L a hL ha
    obtain ⟨-, B', hB', ⟨e'⟩⟩ := key L' a hL' ha'
    obtain ⟨i⟩ := (MatrixRealisation.nonempty_iso_intersectionCohomologySystem_iff hG P ρ
      (isDominant_neg_of_orthogonal P hd).1 (isDominant_neg_of_orthogonal P hd).1 hB hB').2 rfl
    exact ⟨e ≪≫ i ≪≫ e'.symm⟩
  · have hd := (key L a hL ha).1
    have hd' : ∀ α ∈ P.positiveRoots, (-a) α = 0 := fun α hα => by
      rw [AddMonoidHom.neg_apply, hd α hα, neg_zero]
    obtain ⟨B, hB⟩ := MatrixRealisation.exists_isIntersectionCohomologySystem hG P ρ
      (isDominant_neg_of_orthogonal P hd).2
    exact ⟨B, finrank_obj_central hG P ρ ω wt hpos hone hd' hB⟩

end LanglandsSatake

end
