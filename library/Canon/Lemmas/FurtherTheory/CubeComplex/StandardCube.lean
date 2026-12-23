/-
The standard cube as a cube complex whose cubes embed and meet in common faces.
-/
import Canon.Lemmas.Topology.CubeComplex.StandardCube
import Canon.Lemmas.FurtherTheory.CubeComplex.Link
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Powerset

/-!
# The faces of the standard cube

The cube `[0,1]ᴺ` has `C(N,n) 2ᴺ⁻ⁿ` faces of dimension `n`. They embed, and two of them meet in
a common face.
-/

noncomputable section

namespace FurtherTheory.CubeComplexes

open CubeComplex CubeComplex.StandardCube

open scoped Classical

variable {N : ℕ}

/-- A face is a set of free coordinates with values for the others. -/
def faceEquiv (n : ℕ) :
    Face N n ≃ Σ s : {s : Finset (Fin N) // s.card = n}, ({j // j ∉ s.1} → Bool) where
  toFun e := ⟨⟨Finset.univ.map e.free.toEmbedding, by simp⟩, fun j => e.value j.1⟩
  invFun p := ⟨p.1.1.orderEmbOfFin p.1.2, fun j => if h : j ∈ p.1.1 then false else p.2 ⟨j, h⟩,
    fun i => dif_pos (p.1.1.orderEmbOfFin_mem p.1.2 i)⟩
  left_inv e := by
    refine Face.ext (OrderEmbedding.range_inj.1 (by simp)) (funext fun j => ?_)
    by_cases hj : ∃ i, e.free i = j
    · obtain ⟨i, rfl⟩ := hj
      simp [e.value_free]
    · simp [hj]
  right_inv p := by
    obtain ⟨⟨s, hs⟩, d⟩ := p
    have h₁ : Finset.univ.map (s.orderEmbOfFin hs).toEmbedding = s :=
      Finset.coe_injective (by simp)
    refine Sigma.ext (Subtype.ext h₁) (Function.hfunext (by simp only [h₁]) ?_)
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    obtain rfl : a = b := by
      refine (Subtype.heq_iff_coe_eq (fun x => ?_)).1 hab
      simp only [h₁]
    simp [hb]

/-- **The cube `[0,1]ᴺ` has `C(N,n) 2ᴺ⁻ⁿ` faces of dimension `n`.** -/
theorem card_face (N n : ℕ) : Nat.card (Face N n) = N.choose n * 2 ^ (N - n) := by
  rw [Nat.card_congr (faceEquiv n), Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [Finset.sum_congr rfl fun s _ => show Fintype.card ({j // j ∉ s.1} → Bool) = 2 ^ (N - n) by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_coe, s.2,
      Fintype.card_fin]]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin]

/-- The faces of the standard cube embed. -/
theorem injective_map (N n : ℕ) (e : Face N n) :
    Function.Injective ((StandardCube.complex N).map e) := fun x y h => funext fun i => by
  rw [← e.point_free x i, ← e.point_free y i]
  exact congrFun (h : e.point x = e.point y) _

/-- A point of the cube lies in a face exactly when it has the values of the face outside the
free coordinates. -/
theorem mem_range_map_iff {n : ℕ} (e : Face N n) (z : Cube N) :
    z ∈ Set.range ((StandardCube.complex N).map e) ↔
      ∀ j, (∀ i, e.free i ≠ j) → z j = endPoint (e.value j) := by
  refine ⟨fun ⟨x, hx⟩ j hj => hx ▸ e.point_fixed x hj,
    fun h => ⟨fun i => z (e.free i), funext fun j => ?_⟩⟩
  by_cases hj : ∃ i, e.free i = j
  · obtain ⟨i, rfl⟩ := hj
    exact e.point_free (fun i => z (e.free i)) i
  · push Not at hj
    exact (e.point_fixed (fun i => z (e.free i)) hj).trans (h j hj).symm

/-- Two faces of the standard cube meet in a common face. -/
theorem meetInFaces (N : ℕ) : MeetInFaces (StandardCube.complex N) := by
  intro n k (e : Face N n) (f : Face N k) ⟨z, hze, hzf⟩
  refine ⟨{i | ∀ l, Face.free f l ≠ Face.free e i}, fun i => Face.value f (Face.free e i),
    Set.ext fun w => ⟨fun ⟨⟨x, hx⟩, hwf⟩ => ?_, ?_⟩⟩
  · refine ⟨x, fun i hi => ?_, hx⟩
    rw [← Face.point_free e x i]
    exact (congrFun hx _).trans ((mem_range_map_iff f w).1 hwf _ hi)
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, rfl⟩, (mem_range_map_iff f _).2 fun j hj => ?_⟩
    change Face.point e x j = _
    by_cases hje : ∃ i, Face.free e i = j
    · obtain ⟨i, rfl⟩ := hje
      rw [Face.point_free]
      exact hx i hj
    · push Not at hje
      rw [Face.point_fixed e x hje, ← (mem_range_map_iff e z).1 hze j hje]
      exact (mem_range_map_iff f z).1 hzf j hj

end FurtherTheory.CubeComplexes
