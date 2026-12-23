import Canon.DefectTQFT.Bord.Category
import Canon.Lemmas.DefectTQFT.Bord.Absorb

/-!
# A cylinder of one layer of prisms

## Main definitions

* `FurtherTheory.thinCylinder M`: the cylinder on `M` without vertices between its ends.

## Main results

* `FurtherTheory.toHom_thinCylinder`: it represents the identity.
-/

universe u

open Finset CategoryTheory DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Prebordism

noncomputable section

namespace FurtherTheory

variable {n : ℕ} {D : DefectData.{u} n}

/-- One layer of prisms is a product. -/
theorem isProduct_stage (M : StratifiedComplex D.Label 1) :
    IsProduct M (stage M 0 ∅) (3 * ·) (3 * · + 1) (prismPlace 0 2) 0 1 := by
  have hlev (q : ℕ) : (prismPlace (0 : ℝ) 2 q).2 = ((q % 3 : ℕ) : ℝ) := by simp [prismPlace]
  have happ (j : ℕ) (hj : j ≤ 1) (v) (hv : v ∈ M.vertices) : 3 * v + j ∈ (prism M).vertices ∧
      prismPlace (0 : ℝ) 2 (3 * v + j) = (Pi.single v 1, (j : ℝ)) := by
    have h : (3 * v + j) / 3 = v := by omega
    refine ⟨mem_vertices_prism.2 (h.symm ▸ hv), Prod.ext ?_ ?_⟩
    · simp [prismPlace, h]
    · rw [hlev, show (3 * v + j) % 3 = j by omega]
  have hex (j : ℕ) (q) (hq : q ∈ (prism M).vertices) (h : (prismPlace (0 : ℝ) 2 q).2 = (j : ℝ)) :
      ∃ v ∈ M.vertices, 3 * v + j = q := by
    rw [hlev, Nat.cast_inj] at h
    exact ⟨q / 3, mem_vertices_prism.1 hq, by omega⟩
  have hmem (q : ℕ) : (prismPlace (0 : ℝ) 2 q).2 ∈ Set.Icc (0 : ℝ) 1 ↔ q % 3 ≤ 1 := by
    rw [hlev, Set.mem_Icc, and_iff_right (Nat.cast_nonneg _), Nat.cast_le_one]
  refine (isProduct_prism zero_lt_two).restrict le_rfl one_le_two _ _
    (fun s _ => forall₂_congr fun q _ => ?_) (fun s hs => ?_)
    (fun v hv => by simpa using happ 0 zero_le_one v hv)
    (fun v hv => by simpa using happ 1 le_rfl v hv)
    (fun q hq h => hex 0 q hq (by simpa using h)) (fun q hq h => hex 1 q hq (by simpa using h))
    zero_le_one
  · rw [hmem, and_iff_left fun _ => notMem_empty _]
    omega
  · by_cases h : ∃ q ∈ s, q % 3 = 0
    · obtain ⟨r, hr, hr'⟩ := h
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
      exact .inl fun q hq => (hmem q).2 (by have := (label_prism hx).1.1 q hq r hr; omega)
    · refine .inr (.inr fun q hq => ?_)
      rw [hlev, Nat.one_le_cast]
      exact Nat.one_le_iff_ne_zero.2 fun h' => h ⟨q, hq, h'⟩

theorem label_stage_image {M : StratifiedComplex D.Label 1} {s : Finset ℕ} (hs : s ∈ M.faces)
    {j : ℕ} (hj : j ≤ 1) : (stage M 0 ∅).label (s.image (3 * · + j)) = M.label s := by
  have h : (s.image (3 * · + j)).image (· / 3) = s := by
    rw [image_image]
    exact (image_congr fun v _ => by simp only [Function.comp_apply, id]; omega).trans image_id
  refine (label_stage (mem_faces_stage.2 ⟨⟨h.symm ▸ hs, fun p hp q hq => ?_⟩,
    fun p hp => ?_⟩)).trans (congrArg _ h)
  · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
    obtain ⟨w, -, rfl⟩ := mem_image.1 hq
    omega
  · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
    exact ⟨by omega, fun _ => notMem_empty _⟩

/-- The cylinder on `M` without vertices between its ends. -/
def thinCylinder (M : DefectObj D) : DefectBordism M M where
  complex := stage M.complex 0 ∅
  inMap := (3 * ·)
  outMap := (3 * · + 1)
  injOn_in v _ w _ h := by simpa using h
  injOn_out v _ w _ h := by simpa using h
  label_in s hs := label_stage_image hs zero_le_one
  label_out s hs := label_stage_image hs le_rfl
  disjoint_ends := Set.disjoint_left.2 fun _ ⟨v, _, h⟩ ⟨w, _, h'⟩ => by
    have : 3 * v = 3 * w + 1 := h.trans h'.symm
    omega
  isModelled p hp hi ho := by
    obtain ⟨hv, h⟩ := mem_vertices_stage hp
    rcases (by omega : 3 * (p / 3) = p ∨ 3 * (p / 3) + 1 = p) with h | h
    exacts [absurd ⟨_, hv, h⟩ hi, absurd ⟨_, hv, h⟩ ho]
  cone_in _ := (isProduct_stage M.complex).link_left zero_lt_one
  cone_out _ := (isProduct_stage M.complex).link_right zero_lt_one

/-- It represents the identity. -/
theorem toHom_thinCylinder (M : DefectObj D) : (thinCylinder M).toHom = 𝟙 M := by
  refine (DefectBordism.toHom_eq_toHom_iff.2 (DefectBordism.equivalent_iff_isoRelEnds.2 ?_)).trans
    (DefectBordism.toHom_cylinder M)
  exact (isProduct_stage M.complex).exists_iso zero_le_one (isProduct_prism zero_lt_one)

end FurtherTheory
