import Canon.Lemmas.KLR.SerreClass
import Canon.Lemmas.KLR.NilHeckeClass

/-!
# The quantum Serre relation for the classes of `P_i`, `P_j` and `P_{i^(2)}`

For two vertices `i`, `j` with `Q_{ij} = Q_{ji} = u + v` and `i · i = -(i · j + j · i)`, the
decomposition of `P_{iji}` (`KLRAlgebra.K0.ofMatrix_idem_eq_add_of_braid`) is rewritten through
the induction products: `[P_i] [P_j] [P_i]` is the sum of the products of the class of
`R(2i) τ_1 x_1` with `[P_j]` in the two orders, with the gradings shifted by `i · j` and `j · i`
(`KLRAlgebra.K0.ofMatrix_idem_append_append_eq_add`).
-/

universe u v

open scoped TensorProduct

namespace KLRAlgebra

variable {I : Type u}

/-- A sequence whose entries are `i` except for one entry `j` is determined by the position of
`j`. -/
theorem Seq.eq_of_count_eq_one [DecidableEq I] {ν : Multiset I} {i j : I}
    (hν : ∀ y ∈ ν, y = i ∨ y = j) (hj : ν.count j = 1) {s s' : Seq ν}
    {x : Fin (Multiset.card ν)} (hx : s x = j) (hx' : s' x = j) : s = s' := by
  have key : ∀ t : Seq ν, t x = j → ∀ y, y ≠ x → t y = i := by
    intro t ht y hy
    rcases hν _ (t.mem y) with h | h
    · exact h
    · exfalso
      have h1 : ν.count j =
          ((Finset.univ : Finset (Fin (Multiset.card ν))).filter fun a => j = t a).card := by
        conv_lhs => rw [← t.2]
        rw [Multiset.count_map]
        rfl
      have h2 : ({x, y} : Finset (Fin (Multiset.card ν))) ⊆
          Finset.univ.filter fun a => j = t a := by
        intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Finset.mem_filter]
        rcases hz with rfl | rfl
        · exact ⟨Finset.mem_univ _, ht.symm⟩
        · exact ⟨Finset.mem_univ _, h.symm⟩
      have h3 := Finset.card_le_card h2
      rw [Finset.card_pair (Ne.symm hy), ← h1, hj] at h3
      omega
  refine Seq.ext fun y => ?_
  by_cases hy : y = x
  · rw [hy, hx, hx']
  · rw [key s hx y hy, key s' hx' y hy]

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

section Juxt

variable {ν ν' : Multiset I}

/-- A crossing and a dot of the left diagram. -/
theorem juxt_cross_mul_dot_tmul_idem (a : Fin (Multiset.card ν - 1))
    (b : Fin (Multiset.card ν)) (t : Seq ν) (s : Seq ν') :
    juxt Q ν ν' ((cross Q a t * dot Q b t) ⊗ₜ[k] idem Q s) =
      cross Q (crossLeft ν ν' a) (t.append s) * dot Q (posLeft ν ν' b) (t.append s) := by
  rw [← juxt_cross_tmul_idem, ← juxt_dot_tmul_idem, ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul, idem_mul_idem]

/-- A crossing and a dot of the right diagram. -/
theorem juxt_idem_tmul_cross_mul_dot (s : Seq ν) (a : Fin (Multiset.card ν' - 1))
    (b : Fin (Multiset.card ν')) (t : Seq ν') :
    juxt Q ν ν' (idem Q s ⊗ₜ[k] (cross Q a t * dot Q b t)) =
      cross Q (crossRight ν ν' a) (s.append t) * dot Q (posRight ν ν' b) (s.append t) := by
  rw [← juxt_idem_tmul_cross, ← juxt_idem_tmul_dot, ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul, idem_mul_idem]

/-- If all strands have the same colour, `τ_a x_b = τ_a x_b 1_t` for the only sequence `t`. -/
theorem crossSum_mul_dotSum_eq_of_forall_eq (h : ∀ x ∈ ν, ∀ y ∈ ν, x = y)
    (a : Fin (Multiset.card ν - 1)) (b : Fin (Multiset.card ν)) (t : Seq ν) :
    crossSum Q a * dotSum Q b = cross Q a t * dot Q b t := by
  have h1 := idem_eq_one_of_forall_eq Q h t
  calc crossSum Q a * dotSum Q b = crossSum Q a * (dotSum Q b * idem Q t) := by
        rw [h1, mul_one]
    _ = crossSum Q a * (idem Q t * dot Q b t) := by rw [dotSum_mul_idem, idem_mul_dot]
    _ = cross Q a t * dot Q b t := by rw [← mul_assoc, crossSum_mul_idem]

end Juxt

namespace K0

open KTheory.GradedK0 IdemModule

variable (c : I → I → ℤ) [Fact (IsHomogeneous c Q)]

/-- The product of the class of `R(ν) τ_a x_a {m}`, all strands of `ν` having the colour `i`,
and the class of `P_s` is the class of `R(ν + ν') τ_a x_a 1_{ts} {m}`, where `t` is the sequence
of `ν`. -/
theorem ind_ofMatrix_crossSum_mul_dotSum_left {ν ν' : Multiset I} {i : I} (h : ∀ x ∈ ν, x = i)
    (a : Fin (Multiset.card ν - 1)) (t : Seq ν) (s : Seq ν') (m : ℤ)
    (he : (t.append s) (lo (crossLeft ν ν' a)) = (t.append s) (hi (crossLeft ν ν' a))) :
    ind c Q ν ν'
        (ofMatrix (fun _ : Unit => m)
          (Matrix.of fun _ _ : Unit => crossSum Q a * dotSum Q (lo a))
          (single_mul_single (crossSum_mul_dotSum_lo_mul_self Q
            (fun x hx y hy => (h x hx).trans (h y hy).symm) a))
          (IsHomog.single (crossSum_mul_dotSum_lo_mem_grading Q c h a) m))
        (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q s)
          (single_mul_single (idem_mul_idem Q s)) (IsHomog.single (idem_mem_grading c Q ν' s) 0)) =
      ofMatrix (fun _ : Unit => m)
        (Matrix.of fun _ _ : Unit => cross Q (crossLeft ν ν' a) (t.append s) *
          dot Q (lo (crossLeft ν ν' a)) (t.append s))
        (single_mul_single (cross_mul_dot_lo_mul_self_of_eq Q he))
        (IsHomog.single (cross_mul_dot_lo_mem_grading Q c _ _ he) m) := by
  have e : juxt Q ν ν' ((crossSum Q a * dotSum Q (lo a)) ⊗ₜ[k] idem Q s) =
      cross Q (crossLeft ν ν' a) (t.append s) * dot Q (lo (crossLeft ν ν' a)) (t.append s) := by
    rw [crossSum_mul_dotSum_eq_of_forall_eq Q (fun x hx y hy => (h x hx).trans (h y hy).symm)
      a (lo a) t, juxt_cross_mul_dot_tmul_idem, lo_crossLeft]
  refine (ind_ofMatrix_unit c Q m 0 _ _ _ _ _ _
    (single_mul_single (by rw [e]; exact cross_mul_dot_lo_mul_self_of_eq Q he))
    (IsHomog.single (by rw [e]; exact cross_mul_dot_lo_mem_grading Q c _ _ he) (m + 0))).trans
    (ofMatrix_congr (funext fun _ => add_zero m) (by rw [e]) _ _ _ _)

/-- The product of the class of `P_s` and the class of `R(ν') τ_a x_a {m}`, all strands of `ν'`
having the colour `i`, is the class of `R(ν + ν') τ_a x_a 1_{st} {m}`, where `t` is the sequence
of `ν'`. -/
theorem ind_ofMatrix_crossSum_mul_dotSum_right {ν ν' : Multiset I} {i : I}
    (h : ∀ x ∈ ν', x = i) (a : Fin (Multiset.card ν' - 1)) (s : Seq ν) (t : Seq ν') (m : ℤ)
    (he : (s.append t) (lo (crossRight ν ν' a)) = (s.append t) (hi (crossRight ν ν' a))) :
    ind c Q ν ν'
        (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q s)
          (single_mul_single (idem_mul_idem Q s)) (IsHomog.single (idem_mem_grading c Q ν s) 0))
        (ofMatrix (fun _ : Unit => m)
          (Matrix.of fun _ _ : Unit => crossSum Q a * dotSum Q (lo a))
          (single_mul_single (crossSum_mul_dotSum_lo_mul_self Q
            (fun x hx y hy => (h x hx).trans (h y hy).symm) a))
          (IsHomog.single (crossSum_mul_dotSum_lo_mem_grading Q c h a) m)) =
      ofMatrix (fun _ : Unit => m)
        (Matrix.of fun _ _ : Unit => cross Q (crossRight ν ν' a) (s.append t) *
          dot Q (lo (crossRight ν ν' a)) (s.append t))
        (single_mul_single (cross_mul_dot_lo_mul_self_of_eq Q he))
        (IsHomog.single (cross_mul_dot_lo_mem_grading Q c _ _ he) m) := by
  have e : juxt Q ν ν' (idem Q s ⊗ₜ[k] (crossSum Q a * dotSum Q (lo a))) =
      cross Q (crossRight ν ν' a) (s.append t) * dot Q (lo (crossRight ν ν' a)) (s.append t) := by
    rw [crossSum_mul_dotSum_eq_of_forall_eq Q (fun x hx y hy => (h x hx).trans (h y hy).symm)
      a (lo a) t, juxt_idem_tmul_cross_mul_dot, lo_crossRight]
  refine (ind_ofMatrix_unit c Q 0 m _ _ _ _ _ _
    (single_mul_single (by rw [e]; exact cross_mul_dot_lo_mul_self_of_eq Q he))
    (IsHomog.single (by rw [e]; exact cross_mul_dot_lo_mem_grading Q c _ _ he) (0 + m))).trans
    (ofMatrix_congr (funext fun _ => zero_add m) (by rw [e]) _ _ _ _)

/-- The quantum Serre relation in `K₀(R(2i + j))`, for vertices `i ≠ j` with
`Q_{ij} = Q_{ji} = u + v` and `i · i = -(i · j + j · i)`: the class of `P_{iji}{m}` is the sum of
the product of the class of `R(2i) τ_1 x_1 {m + i · j}` with `[P_j]` and of the product of
`[P_j]` with the class of `R(2i) τ_1 x_1 {m + j · i}`, transported to `K₀(R(i + j + i))`. -/
theorem ofMatrix_idem_append_append_eq_add {i j : I} (hij : i ≠ j)
    (hQ : Q i j = MvPolynomial.X 0 + MvPolynomial.X 1)
    (hQ' : Q j i = MvPolynomial.X 0 + MvPolynomial.X 1) (hc : c i i = -(c i j + c j i))
    {ν₁ ν₂ ν₃ : Multiset I} (hν₁ : ν₁ = {i}) (hν₂ : ν₂ = {j}) (hν₃ : ν₃ = {i, i})
    (s₁ : Seq ν₁) (s₂ : Seq ν₂) (a₀ : Fin (Multiset.card ν₃ - 1)) (m : ℤ)
    (h₁ : ν₃ + ν₂ = ν₁ + ν₂ + ν₁) (h₂ : ν₂ + ν₃ = ν₁ + ν₂ + ν₁) (h₃ : ∀ x ∈ ν₃, x = i) :
    (ofMatrix (fun _ : Unit => m)
        (Matrix.of fun _ _ : Unit => idem Q ((s₁.append s₂).append s₁))
        (single_mul_single (idem_mul_idem Q ((s₁.append s₂).append s₁)))
        (IsHomog.single (idem_mem_grading c Q (ν₁ + ν₂ + ν₁) ((s₁.append s₂).append s₁)) m) :
        K₀ c Q (ν₁ + ν₂ + ν₁)) =
      castHom (fun ν : Multiset I => grading c Q ν) h₁
          (ind c Q ν₃ ν₂
            (ofMatrix (fun _ : Unit => m + c i j)
              (Matrix.of fun _ _ : Unit => crossSum Q a₀ * dotSum Q (lo a₀))
              (single_mul_single (crossSum_mul_dotSum_lo_mul_self Q
                (fun x hx y hy => (h₃ x hx).trans (h₃ y hy).symm) a₀))
              (IsHomog.single (crossSum_mul_dotSum_lo_mem_grading Q c h₃ a₀) (m + c i j)))
            (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q s₂)
              (single_mul_single (idem_mul_idem Q s₂))
              (IsHomog.single (idem_mem_grading c Q ν₂ s₂) 0))) +
        castHom (fun ν : Multiset I => grading c Q ν) h₂
          (ind c Q ν₂ ν₃
            (ofMatrix (fun _ : Unit => 0) (Matrix.of fun _ _ : Unit => idem Q s₂)
              (single_mul_single (idem_mul_idem Q s₂))
              (IsHomog.single (idem_mem_grading c Q ν₂ s₂) 0))
            (ofMatrix (fun _ : Unit => m + c j i)
              (Matrix.of fun _ _ : Unit => crossSum Q a₀ * dotSum Q (lo a₀))
              (single_mul_single (crossSum_mul_dotSum_lo_mul_self Q
                (fun x hx y hy => (h₃ x hx).trans (h₃ y hy).symm) a₀))
              (IsHomog.single (crossSum_mul_dotSum_lo_mem_grading Q c h₃ a₀) (m + c j i)))) := by
  classical
  subst hν₁ hν₂ hν₃
  obtain ⟨t⟩ := Seq.nonempty ({i, i} : Multiset I)
  have hs₁ : ∀ x, s₁ x = i := fun x => Multiset.mem_singleton.1 (s₁.mem x)
  have hs₂ : ∀ x, s₂ x = j := fun x => Multiset.mem_singleton.1 (s₂.mem x)
  have ht : ∀ x, t x = i := fun x => h₃ _ (t.mem x)
  have hcard : Multiset.card ({i} + {j} + {i} : Multiset I) = 3 := by simp
  have ha₀ : a₀.1 = 0 := by
    have h := a₀.2
    simp at h
    omega
  let a : Fin (Multiset.card ({i} + {j} + {i} : Multiset I) - 1) := ⟨0, by rw [hcard]; norm_num⟩
  let b : Fin (Multiset.card ({i} + {j} + {i} : Multiset I) - 1) := ⟨1, by rw [hcard]; norm_num⟩
  have hab : b.1 = a.1 + 1 := rfl
  have p0 : lo a = posLeft ({i} + {j}) {i} (posLeft {i} {j} ⟨0, by simp⟩) := Fin.ext rfl
  have p1 : hi a = posLeft ({i} + {j}) {i} (posRight {i} {j} ⟨0, by simp⟩) := Fin.ext rfl
  have p2 : hi b = posRight ({i} + {j}) {i} ⟨0, by simp⟩ := Fin.ext rfl
  have hs0 : ((s₁.append s₂).append s₁) (lo a) = i := by
    rw [p0, Seq.append_posLeft, Seq.append_posLeft, hs₁]
  have hs1 : ((s₁.append s₂).append s₁) (hi a) = j := by
    rw [p1, Seq.append_posLeft, Seq.append_posRight, hs₂]
  have hs2 : ((s₁.append s₂).append s₁) (hi b) = i := by
    rw [p2, Seq.append_posRight, hs₁]
  have key := ofMatrix_idem_eq_add_of_braid c Q hab ((s₁.append s₂).append s₁)
    (hs0.trans hs2.symm) (by rw [hs0, hs1]; exact hij) (by rw [hs0, hs1]; exact hQ)
    (by rw [hs0, hs1]; exact hQ') (by rw [hs0, hs1]; exact hc) m
  have hν : ∀ y ∈ ({i} + {j} + {i} : Multiset I), y = i ∨ y = j := by
    intro y hy
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hy
    tauto
  have hcount : ({i} + {j} + {i} : Multiset I).count j = 1 := by
    simp [Ne.symm hij]
  have he₁ : (t.append s₂) (lo (crossLeft {i, i} {j} a₀)) =
      (t.append s₂) (hi (crossLeft {i, i} {j} a₀)) := by
    rw [lo_crossLeft, hi_crossLeft, Seq.append_posLeft, Seq.append_posLeft, ht, ht]
  have he₂ : (s₂.append t) (lo (crossRight {j} {i, i} a₀)) =
      (s₂.append t) (hi (crossRight {j} {i, i} a₀)) := by
    rw [lo_crossRight, hi_crossRight, Seq.append_posRight, Seq.append_posRight, ht, ht]
  rw [ind_ofMatrix_crossSum_mul_dotSum_left Q c h₃ a₀ t s₂ (m + c i j) he₁,
    ind_ofMatrix_crossSum_mul_dotSum_right Q c h₃ a₀ s₂ t (m + c j i) he₂,
    castHom_ofMatrix_single c Q h₁ (cross_mul_dot_lo_mul_self_of_eq Q he₁)
      (cross_mul_dot_lo_mem_grading Q c _ _ he₁),
    castHom_ofMatrix_single c Q h₂ (cross_mul_dot_lo_mul_self_of_eq Q he₂)
      (cross_mul_dot_lo_mem_grading Q c _ _ he₂)]
  refine key.trans (congrArg₂ (· + ·)
    (ofMatrix_congr (funext fun _ => by rw [hs0, hs1]) ?_ _ _ _ _)
    (ofMatrix_congr (funext fun _ => by rw [hs0, hs1]) ?_ _ _ _ _))
  · have ea : Fin.cast (congrArg (fun ν => Multiset.card ν - 1) h₁) (crossLeft {i, i} {j} a₀) =
        a := Fin.ext ha₀
    have el : Fin.cast (congrArg Multiset.card h₁) (lo (crossLeft {i, i} {j} a₀)) = lo a :=
      Fin.ext ha₀
    have eu : (t.append s₂).cast h₁ = ((s₁.append s₂).append s₁).swap b := by
      refine Seq.eq_of_count_eq_one hν hcount (x := hi b) ?_ ?_
      · have e1 : Fin.cast (congrArg Multiset.card h₁.symm) (hi b) =
            posRight {i, i} {j} ⟨0, by simp⟩ := Fin.ext rfl
        rw [Seq.cast_apply, e1, Seq.append_posRight, hs₂]
      · rw [Seq.swap_apply_hi, lo_eq_hi_of_succ hab, hs1]
    rw [map_mul, congr_cross, congr_dot, ea, el, eu]
  · have hb : Multiset.card ({j} : Multiset I) + a₀.1 = 1 := by rw [ha₀]; rfl
    have ea : Fin.cast (congrArg (fun ν => Multiset.card ν - 1) h₂) (crossRight {j} {i, i} a₀) =
        b := Fin.ext hb
    have el : Fin.cast (congrArg Multiset.card h₂) (lo (crossRight {j} {i, i} a₀)) = lo b :=
      Fin.ext hb
    have eu : (s₂.append t).cast h₂ = ((s₁.append s₂).append s₁).swap a := by
      refine Seq.eq_of_count_eq_one hν hcount (x := lo a) ?_ ?_
      · have e1 : Fin.cast (congrArg Multiset.card h₂.symm) (lo a) =
            posLeft {j} {i, i} ⟨0, by simp⟩ := Fin.ext rfl
        rw [Seq.cast_apply, e1, Seq.append_posLeft, hs₂]
      · rw [Seq.swap_apply_lo, hs1]
    rw [map_mul, congr_cross, congr_dot, ea, el, eu]

end K0

end KLRAlgebra
