import Canon.Lemmas.JonesRep.Cable.SeparateNineTwo
import Canon.Lemmas.JonesRep.LinkedConj
import Canon.Lemmas.JonesRep.SpectralFilter

/-!
# A sector without a block of three walks

The step of the induction on the number of cables starts, in each sector, from a block with at
least three walks. For the cables of two strands at `r = 9` one sector has no such block: at four
steps the sector `7` has the three walks through `(3, 5)`, `(5, 5)` and `(5, 7)` after two and
three steps, a block of two walks and a block of one walk.

This file treats that sector. The two walks of the block `5` are linked by the claim of the
induction for three steps. The last generator multiplies the basis vector of the walk through
`(3, 5)` by a scalar and maps the basis vector of the walk through `(5, 5)` to a combination of
the basis vectors of the walks through `(5, 5)` and `(5, 7)`, in which the second coefficient is
not zero: otherwise the first basis vector would be an eigenvector of the generator, hence of
every polynomial in it, and the projector onto the top vector of two cables is such a polynomial
and has a nonzero entry between the two walks. `JonesRep.mem_of_linked_of_conj` concludes.

* `JonesRep.aeval_mulVec_of_mulVec_eq_smul`: a polynomial in a matrix acts on an eigenvector by
  its value at the eigenvalue.
* `JonesRep.Face.mem_sectorImage_seven_nine_two`: every traceless skew-Hermitian matrix on the
  sector `7` at four steps is the component of a family of `JonesRep.Face.su`.
-/

namespace JonesRep

open Matrix Polynomial

/-- A polynomial in a matrix acts on a vector `v` with `g v = c • v` by its value at `c`. -/
theorem aeval_mulVec_of_mulVec_eq_smul {N : Type*} [Fintype N] [DecidableEq N]
    {g : Matrix N N ℂ} {c : ℂ} {v : N → ℂ} (h : g *ᵥ v = c • v) (q : ℂ[X]) :
    aeval g q *ᵥ v = q.eval c • v := by
  have h1 : Matrix.toLin' g v = c • v := by rw [Matrix.toLin'_apply, h]
  have h2 := aeval_apply_of_apply_eq_smul h1 q
  have h3 : aeval (Matrix.toLin' g) q = Matrix.toLin' (aeval g q) :=
    (Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' : Matrix N N ℂ ≃ₐ[ℂ] _).toAlgHom g q)
  rw [h3, Matrix.toLin'_apply] at h2
  exact h2

namespace Face

open Cable

/-- **The sector `7` at four steps** of a face model on the graph of the cables of two strands
at `r = 9`: its three walks form a block of two walks and a block of one walk, so that no block
has three walks. -/
theorem mem_sectorImage_seven_nine_two {B : ℕ → ℕ → ℕ → ℕ → ℂ} (hd : Dense 9 (Adm 9 2) B 3)
    (hB : ∀ ℓ : Fin 9, gen 9 (Adm 9 2) B 4 ℓ 2 ∈ Matrix.unitaryGroup (Walk 9 (Adm 9 2) 4 ℓ) ℂ)
    {u : ℕ → ℕ → ℕ → ℝ}
    (hT : ∃ q : ℂ[X],
      gen 9 (Adm 9 2) (fun a d x y => ((u a d x * u a d y : ℝ) : ℂ)) 4 (7 : Fin 9) 2 =
        aeval (gen 9 (Adm 9 2) B 4 (7 : Fin 9) 2) q)
    (hu5 : u 5 7 5 ≠ 0) (hu7 : u 5 7 7 ≠ 0)
    {Z : Matrix (Walk 9 (Adm 9 2) 4 (7 : Fin 9)) (Walk 9 (Adm 9 2) 4 (7 : Fin 9)) ℂ}
    (hZ : Zᴴ = -Z) (hZt : Z.trace = 0) : Z ∈ sectorImage 9 (Adm 9 2) B 4 7 := by
  -- the three walks
  obtain ⟨a, ha⟩ : ∃ w : Walk 9 (Adm 9 2) 4 (7 : Fin 9),
      ∀ j, j ≤ 4 → w.vertex j = [1, 3, 3, 5, 7].getD j 0 :=
    exists_walk_nine_two _ rfl rfl (by decide) (by decide)
  obtain ⟨b, hb⟩ : ∃ w : Walk 9 (Adm 9 2) 4 (7 : Fin 9),
      ∀ j, j ≤ 4 → w.vertex j = [1, 3, 5, 5, 7].getD j 0 :=
    exists_walk_nine_two _ rfl rfl (by decide) (by decide)
  obtain ⟨c, hc⟩ : ∃ w : Walk 9 (Adm 9 2) 4 (7 : Fin 9),
      ∀ j, j ≤ 4 → w.vertex j = [1, 3, 5, 7, 7].getD j 0 :=
    exists_walk_nine_two _ rfl rfl (by decide) (by decide)
  have ha2 : a.vertex 2 = 3 := ha 2 (by norm_num)
  have ha3 : a.vertex 3 = 5 := ha 3 (by norm_num)
  have hb2 : b.vertex 2 = 5 := hb 2 (by norm_num)
  have hb3 : b.vertex 3 = 5 := hb 3 (by norm_num)
  have hc2 : c.vertex 2 = 5 := hc 2 (by norm_num)
  have hc3 : c.vertex 3 = 7 := hc 3 (by norm_num)
  -- a walk is determined by its vertices after two and three steps
  have hext : ∀ x y : Walk 9 (Adm 9 2) 4 (7 : Fin 9), x.vertex 2 = y.vertex 2 →
      x.vertex 3 = y.vertex 3 → x = y := by
    intro x y h2 h3
    refine Walk.ext_vertex fun j hj => ?_
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hj' with rfl | rfl | rfl | rfl | rfl
    · rw [x.vertex_zero, y.vertex_zero]
    · rw [vertex_one_nine_two, vertex_one_nine_two]
    · exact h2
    · exact h3
    · rw [x.vertex_last, y.vertex_last]
  have habc : ∀ x : Walk 9 (Adm 9 2) 4 (7 : Fin 9), x = a ∨ x = b ∨ x = c := by
    intro x
    have h1 := vertex_one_nine_two x
    have h2' : Adm 9 2 (x.vertex 1) (x.vertex 2) := x.adm_vertex (j := 1) (by omega)
    have h3' : Adm 9 2 (x.vertex 2) (x.vertex 3) := x.adm_vertex (j := 2) (by omega)
    have h4' : Adm 9 2 (x.vertex 3) (x.vertex 4) := x.adm_vertex (j := 3) (by omega)
    have h2 := adm_nine_two h2'
    have h3 := adm_nine_two h3'
    have h4 := adm_nine_two h4'
    have h5 : x.vertex 4 = 7 := x.vertex_last
    have hcases : (x.vertex 2 = 3 ∧ x.vertex 3 = 5) ∨ (x.vertex 2 = 5 ∧ x.vertex 3 = 5) ∨
        (x.vertex 2 = 5 ∧ x.vertex 3 = 7) := by omega
    rcases hcases with ⟨e2, e3⟩ | ⟨e2, e3⟩ | ⟨e2, e3⟩
    · exact Or.inl (hext x a (by rw [e2, ha2]) (by rw [e3, ha3]))
    · exact Or.inr (Or.inl (hext x b (by rw [e2, hb2]) (by rw [e3, hb3])))
    · exact Or.inr (Or.inr (hext x c (by rw [e2, hc2]) (by rw [e3, hc3])))
  have hab : a ≠ b := fun e => by rw [e, hb2] at ha2; exact absurd ha2 (by decide)
  have hac : a ≠ c := fun e => by rw [e, hc2] at ha2; exact absurd ha2 (by decide)
  have hbc : b ≠ c := fun e => by rw [e, hc3] at hb3; exact absurd hb3 (by decide)
  -- the last generator
  set g := gen 9 (Adm 9 2) B 4 (7 : Fin 9) 2 with hg
  have hlink : Linked (sectorImage 9 (Adm 9 2) B 4 7) a b :=
    hd.linked_of_vertex_eq 7 hab (by rw [ha3, hb3])
  have hconj : ∀ X ∈ sectorImage 9 (Adm 9 2) B 4 7, g * X * gᴴ ∈ sectorImage 9 (Adm 9 2) B 4 7 :=
    fun X hX => gen_conj_mem_sectorImage (k := 2) (by norm_num) hB 7 hX
  -- the agreement of walks away from the position three
  have hagree : ∀ x y : Walk 9 (Adm 9 2) 4 (7 : Fin 9),
      (∀ j : Fin (4 + 1), (j : ℕ) ≠ 2 + 1 → x.1 j = y.1 j) ↔ x.vertex 2 = y.vertex 2 := by
    intro x y
    rw [Walk.forall_ne_iff]
    constructor
    · intro h
      exact h 2 (by norm_num) (by norm_num)
    · intro h j hj hj3
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 4 := by omega
      rcases hj' with rfl | rfl | rfl | rfl
      · rw [x.vertex_zero, y.vertex_zero]
      · rw [vertex_one_nine_two, vertex_one_nine_two]
      · exact h
      · rw [x.vertex_last, y.vertex_last]
  have hentry : ∀ (C : ℕ → ℕ → ℕ → ℕ → ℂ) (x y : Walk 9 (Adm 9 2) 4 (7 : Fin 9)),
      gen 9 (Adm 9 2) C 4 (7 : Fin 9) 2 x y =
        if x.vertex 2 = y.vertex 2 then C (y.vertex 2) 7 (x.vertex 3) (y.vertex 3) else 0 := by
    intro C x y
    rw [gen_apply]
    simp only [hagree]
    rw [y.vertex_last]
    rfl
  -- the columns of the last generator at `a` and `b`
  have hga : g *ᵥ Pi.single a 1 = B 3 7 5 5 • Pi.single a 1 := by
    funext x
    rw [Matrix.mulVec_single_one, Pi.smul_apply, hg]
    show gen 9 (Adm 9 2) B 4 (7 : Fin 9) 2 x a = _
    rw [hentry]
    rcases habc x with rfl | rfl | rfl
    · simp [ha2, ha3]
    · simp [ha2, hb2, hab.symm]
    · simp [ha2, hc2, hac.symm]
  have hgb : g *ᵥ Pi.single b 1 = B 5 7 5 5 • Pi.single b 1 + B 5 7 7 5 • Pi.single c 1 := by
    funext x
    rw [Matrix.mulVec_single_one, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hg]
    show gen 9 (Adm 9 2) B 4 (7 : Fin 9) 2 x b = _
    rw [hentry]
    rcases habc x with rfl | rfl | rfl
    · simp [ha2, hb2, hab, hac]
    · simp [hb2, hb3, hbc]
    · simp [hb2, hb3, hc2, hc3, hbc.symm]
  -- the first is not zero, since the generator is invertible
  have hσ : B 3 7 5 5 ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hga
    have h1 := Matrix.mem_unitaryGroup_iff'.1 (hB 7)
    have h2 := congrArg (fun M => M *ᵥ (Pi.single a (1 : ℂ))) h1
    simp only [one_mulVec] at h2
    rw [← Matrix.mulVec_mulVec] at h2
    have h3 : gen 9 (Adm 9 2) B 4 (7 : Fin 9) 2 *ᵥ Pi.single a 1 = 0 := hga
    rw [h3, Matrix.mulVec_zero] at h2
    have h4 := congrFun h2 a
    simp at h4
  -- the second is not zero, since the top projector is a polynomial in the generator
  have hγ : B 5 7 7 5 ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at hgb
    obtain ⟨q, hq⟩ := hT
    have h1 := aeval_mulVec_of_mulVec_eq_smul hgb q
    rw [← hq] at h1
    have h2 := congrFun h1 c
    rw [Matrix.mulVec_single_one, Pi.smul_apply, Pi.single_apply, if_neg hbc.symm, smul_zero]
      at h2
    have h3 : gen 9 (Adm 9 2) (fun a d x y => ((u a d x * u a d y : ℝ) : ℂ)) 4 (7 : Fin 9) 2 c b
        = 0 := h2
    rw [hentry, if_pos (by rw [hc2, hb2]), hb2, hc3, hb3] at h3
    have h4 : u 5 7 7 * u 5 7 5 = 0 := by exact_mod_cast h3
    exact mul_ne_zero hu7 hu5 h4
  exact mem_of_linked_of_conj habc (lieClosed_sectorImage 7) hlink hconj hga hgb hσ hγ hZ hZt

end Face

end JonesRep
