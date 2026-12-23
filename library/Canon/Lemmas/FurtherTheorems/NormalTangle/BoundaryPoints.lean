/-
Framed tangles of dimension zero whose points may lie on the boundary of the cube.
-/
import Canon.FurtherTheorems.NormalTangle

/-!
# Framed `0`-tangles in the closed cube

Baez and Dolan's framed `0`-tangles are finite sets of points of the closed cube `[0, 1]^(k + 1)`
with a homotopy class of trivialisations of their normal bundle.  The points of
`FurtherTheorems.FramedPoints` lie off the boundary, and they have one trivialisation.  The isotopy
classes are the same.

## Main results

* `FurtherTheorems.FramedPoints.exists_path_of_Icc`: framed points of the closed cube move to those of
  a `FramedPoints`, with the same bases.
* `FurtherTheorems.FramedPoints.isIsotopic_iff_exists_Icc`: isotopies through the closed cube, which
  carry the homotopy classes of the bases along, give no further identifications.
-/

open Set

namespace FurtherTheorems.FramedPoints

variable {k : ℕ}

/-- The homothety of the cube that pushes the points towards the centre. -/
private noncomputable def shrink (s : ℝ) (x : EuclideanSpace ℝ (Fin (k + 1))) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  (1 - s) • x + s • WithLp.toLp 2 fun _ => 1 / 2

private theorem shrink_apply (s : ℝ) (x : EuclideanSpace ℝ (Fin (k + 1))) (i : Fin (k + 1)) :
    shrink s x i = (1 - s) * x i + s / 2 := by
  simp [shrink, div_eq_mul_inv]

private theorem shrink_injective {s : ℝ} (hs : s < 1) :
    Function.Injective (shrink (k := k) s) := fun _ _ h =>
  smul_right_injective _ (sub_ne_zero.2 hs.ne') (add_right_cancel h)

private theorem shrink_mem_Icc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin (k + 1))} {i : Fin (k + 1)} (hx : x i ∈ Icc (0 : ℝ) 1) :
    shrink s x i ∈ Icc (0 : ℝ) 1 := by
  rw [shrink_apply]
  constructor <;> nlinarith [hs.1, hs.2, hx.1, hx.2]

private theorem shrink_mem_Ioo {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin (k + 1))} {i : Fin (k + 1)} (hx : x i ∈ Icc (0 : ℝ) 1) :
    shrink s x i ∈ Ioo (0 : ℝ) 1 := by
  rw [shrink_apply]
  constructor <;> nlinarith [hs.1, hs.2, hx.1, hx.2]

/-- Every finite set of points of the closed cube with a trivialisation of its normal bundle moves
inside the closed cube, without collisions, to the points of a `FramedPoints` with the same
bases. -/
theorem exists_path_of_Icc {M : Set (EuclideanSpace ℝ (Fin (k + 1)))} (hM : M.Finite)
    (hI : ∀ x ∈ M, ∀ i, x i ∈ Icc (0 : ℝ) 1) (F : NormalFraming (k + 1) M) :
    ∃ (S : FramedPoints k) (e : M ≃ S.carrier)
      (γ : ∀ x : M, Path (x : EuclideanSpace ℝ (Fin (k + 1))) (e x)),
      (∀ t, Function.Injective fun x => γ x t) ∧ (∀ x t i, γ x t i ∈ Icc (0 : ℝ) 1) ∧
        ∀ x, S.framing.frame (e x) = F.frame x := by
  let e := Equiv.Set.image (shrink (1 / 2)) M (shrink_injective (by norm_num))
  refine ⟨{ carrier := shrink (1 / 2) '' M
            finite_carrier := hM.image _
            mem_Ioo := forall_mem_image.2 fun x hx i =>
              shrink_mem_Ioo ⟨by norm_num, by norm_num⟩ (hI x hx i)
            framing := .ofFinite (hM.image _) (fun y => F.frame (e.symm y))
              fun _ => F.linearIndependent_frame _ }, e,
    fun x => { toFun := fun t => shrink (t / 2) x
               continuous_toFun := by unfold shrink; fun_prop
               source' := by simp [shrink]
               target' := by simp [e] }, fun t => ?_, fun x t i => ?_, fun x => ?_⟩
  · exact (shrink_injective (by linarith [t.2.2])).comp Subtype.val_injective
  · exact shrink_mem_Icc ⟨by linarith [t.2.1], by linarith [t.2.2]⟩ (hI x x.2 i)
  · exact congrArg F.frame (e.symm_apply_apply x)

/-- Framed `0`-tangles are isotopic if and only if an isotopy through the closed cube carries the
points of the first to those of the second, and the homotopy classes of the bases at the first to
those at the second. -/
theorem isIsotopic_iff_exists_Icc {S T : FramedPoints k} :
    S.IsIsotopic T ↔ ∃ (e : S.carrier ≃ T.carrier)
      (γ : ∀ x : S.carrier, Path (x : EuclideanSpace ℝ (Fin (k + 1))) (e x)),
      (∀ t, Function.Injective fun x => γ x t) ∧ (∀ x t i, γ x t i ∈ Icc (0 : ℝ) 1) ∧
        ∀ x, ∃ δ : Path (S.framing.frame x) (T.framing.frame (e x)),
          ∀ t, LinearIndependent ℝ (δ t) := by
  refine ⟨fun ⟨H⟩ => ⟨H.equiv, H.path, H.injective_path,
    fun x t i => Ioo_subset_Icc_self (H.path_mem_Ioo x t i), fun x =>
      ⟨H.framePath x, H.linearIndependent_framePath x⟩⟩, fun ⟨e, γ, hγ, hI, h⟩ => ?_⟩
  choose δ hδ using h
  refine ⟨⟨e, fun x =>
    { toFun := fun t => shrink (t * (1 - t)) (γ x t)
      continuous_toFun := by unfold shrink; fun_prop
      source' := by simp [shrink]
      target' := by simp [shrink] }, δ, fun t => ?_, fun x t i => ?_, hδ⟩⟩
  · exact (shrink_injective (by nlinarith [t.2.1, t.2.2])).comp (hγ t)
  · rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · obtain rfl : t = 0 := Subtype.ext h0.symm
      simpa [shrink] using S.mem_Ioo x x.2 i
    rcases eq_or_lt_of_le t.2.2 with h1 | h1
    · obtain rfl : t = 1 := Subtype.ext h1
      simpa [shrink] using T.mem_Ioo (e x) (e x).2 i
    exact shrink_mem_Ioo ⟨by nlinarith, by nlinarith⟩ (hI x t i)

end FurtherTheorems.FramedPoints
