/-
The grading of Rouquier's 2-category is determined by the degrees of its generators.
-/
import Canon.Lemmas.Bicategory.GradingComponents
import Canon.Lemmas.Bicategory.PresentedCell
import Canon.Lemmas.KacMoody.GradingUnique

/-!
# The grading of Rouquier's 2-category is determined by the degrees of its generators

Rouquier gives the degrees of the dots, the crossings, the units and the counits of his 2-category.
The remaining generators are the entries of the inverses of the maps `ρ` and `σ`, and their degrees
follow.  So `KacMoody.A.grading` is the only grading with these degrees and with scalars in degree
zero.

## Main results

* `KacMoody.A.eq_grading_iff_generators`
-/

universe u₁ u₂ u₃ u₄ u v w

open CategoryTheory Bicategory PresentedBicategory

namespace PresentedBicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃}
variable {k : Type u₄} [CommRing k] {act : L → X → X} {reg : G → X} {dom cod : G → List L}
variable {R : X → List L → List L → Set (PreCell k L G)}

/-- The generating 2-morphism `γ` has degree `n` for the grading `Γ`. -/
def HasGenDegree (Γ : Bicategory.Grading (PresentedBicategory k act reg dom cod R)) (γ : G)
    (n : ℤ) : Prop :=
  ∃ (b : PresentedBicategory k act reg dom cod R) (f g : mk (reg γ) ⟶ b)
    (hm : FreeAlgebra.ι k ([], γ, []) ∈ cells k act reg dom cod (reg γ) f.1 g.1),
    f.1 = dom γ ∧ g.1 = cod γ ∧ cell f g _ hm ∈ Γ.deg f g n

/-- A diagram is homogeneous of the sum of the degrees of its generators. -/
theorem layers_mem_deg {Γ : Bicategory.Grading (PresentedBicategory k act reg dom cod R)}
    {gdeg : G → ℤ} {a b : PresentedBicategory k act reg dom cod R} {f g : a ⟶ b}
    {d : List (Layer L G)} (hΓ : ∀ l ∈ d, HasGenDegree Γ l.2.1 (gdeg l.2.1))
    (hd : IsDiag act reg dom cod a.as f.1 g.1 d) :
    cell f g _ (prod_mem_cells hd) ∈ Γ.deg f g (layersDeg gdeg d) := by
  induction d generalizing f with
  | nil =>
    obtain rfl : f = g := Subtype.ext hd
    exact Γ.id_mem f
  | cons l d ih =>
    obtain ⟨c, p, q, hm, hp, hq, hγ⟩ := hΓ l (List.mem_cons_self ..)
    obtain ⟨u, γ, v⟩ := l
    obtain ⟨h1, h2, h3, h4⟩ := isDiag_cons_iff.1 hd
    have hu : wordAct act u c.as = b.as := by
      have h5 := h4.wordAct_eq
      rwa [g.2, wordAct_append, wordAct_append, ← h1, ← hq, q.2] at h5
    let v' : a ⟶ mk (reg γ) := ⟨v, h1.symm⟩
    let u' : c ⟶ b := ⟨u, hu⟩
    obtain rfl : f = v' ≫ p ≫ u' := Subtype.ext (h3.trans (hp ▸ rfl))
    have h5 := ih (f := v' ≫ q ≫ u') (fun l hl => hΓ l (List.mem_cons_of_mem _ hl))
      (by simpa [u', v', hq] using h4)
    have h6 := Γ.comp_mem (Γ.whiskerLeft_mem v' (Γ.whiskerRight_mem u' hγ)) h5
    rw [layersDeg_cons]
    convert h6 using 1
    rw [cell_whiskerRight, whiskerLeft_cell, cell_comp_cell]
    exact cell_congr (by simp [whisk_ι, v', u'])

variable {Γ : Bicategory.Grading (PresentedBicategory k act reg dom cod R)}
  {a b : PresentedBicategory k act reg dom cod R}

/-- A diagram with one layer has the degree of its generator. -/
theorem HasGenDegree.layer_mem_deg {γ : G} {n : ℤ} (hγ : HasGenDegree Γ γ n) (f g : a ⟶ b)
    (u v : List L) (hd : IsDiag act reg dom cod a.as f.1 g.1 [(u, γ, v)]) :
    cell f g _ (ι_mem_cells hd) ∈ Γ.deg f g n := by
  have h1 := PresentedBicategory.layers_mem_deg (Γ := Γ) (gdeg := fun _ => n)
    (d := [(u, γ, v)]) (fun l hl => by
      obtain rfl := List.mem_singleton.1 hl
      exact hγ) hd
  simpa [layersDeg] using h1

/-- A power of a homogeneous 2-morphism is homogeneous. -/
theorem cell_pow_mem_deg {f : a ⟶ b} {m : PreCell k L G} {n : ℤ}
    {hm : m ∈ cells k act reg dom cod a.as f.1 f.1} (h : cell f f m hm ∈ Γ.deg f f n) (t : ℕ) :
    cell f f (m ^ t) (pow_mem_cells hm t) ∈ Γ.deg f f (t * n) := by
  induction t with
  | zero =>
    have h1 : cell f f (m ^ 0) (pow_mem_cells hm 0) = 𝟙 f := cell_congr (pow_zero m)
    rw [h1]
    simpa using Γ.id_mem f
  | succ t ih =>
    have h1 : cell f f (m ^ (t + 1)) (pow_mem_cells hm (t + 1)) =
      cell f f (m ^ t) (pow_mem_cells hm t) ≫ cell f f m hm := cell_congr (pow_succ m t)
    rw [h1]
    exact Grading.mem_of_eq (by push_cast; ring) (Γ.comp_mem ih h)

end PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {C : QuantumGroup.CartanDatum I}
  (hα : ∀ i j, h i (α j) = C.cartan i j)
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (InvGen h)))}
  {Γ : Bicategory.Grading (PresentedBicategory k (act α) (Gen.reg (invReg h))
    (Gen.dom (invDom h)) (Gen.cod (invCod h)) R)}
  (hd : ∀ i lam, HasGenDegree Γ (Gen.dot i lam) (2 * C.d i))
  (hc : ∀ i j lam, HasGenDegree Γ (Gen.cross i j lam) (-(C.d i * C.cartan i j)))
  (hu : ∀ i lam, HasGenDegree Γ (Gen.unit i lam) (C.d i * (1 + h i lam)))
  (he : ∀ i lam, HasGenDegree Γ (Gen.counit i lam) (C.d i * (1 - h i lam)))

include hα hc hu he in
/-- The sideways crossing has degree zero. -/
theorem cell_sigma_mem_deg {a b : PresentedBicategory k (act α) (Gen.reg (invReg h))
    (Gen.dom (invDom h)) (Gen.cod (invCod h)) R} {i j : I}
    (f g : a ⟶ b) (hf : f.1 = [(1, i), (-1, j)]) (hg : g.1 = [(-1, j), (1, i)])
    (hm : sigma k α a.as i j ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) a.as f.1 g.1) :
    cell f g (sigma k α a.as i j) hm ∈ Γ.deg f g 0 := by
  have h1 : IsDiag (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) a.as
      f.1 g.1 [([], Gen.unit j (wordAct (act α) [(1, i), (-1, j)] a.as), [(1, i), (-1, j)]),
        ([(-1, j)], Gen.cross j i (wordAct (act α) [(-1, j)] a.as), [(-1, j)]),
        ([(-1, j), (1, i)], Gen.counit j a.as, [])] := by
    rw [hf, hg]
    refine ⟨rfl, ?_, rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl⟩
    · simp [Gen.dom, Gen.cod, Gen.unit, wordAct]
    · simp [Gen.dom, Gen.cod, Gen.cross, wordAct, act, add_right_comm]
    · simp [Gen.dom, Gen.cod, Gen.counit, wordAct]
  have h2 := PresentedBicategory.layers_mem_deg (Γ := Γ) (gdeg := Gen.deg C h fun _ => 0) (by
    simp only [List.forall_mem_cons]
    exact ⟨hu j _, hc j i _, he j _, by simp⟩) h1
  refine (congrArg (· ∈ Γ.deg f g 0) (cell_congr (by simp [sigma, gen, mul_assoc]))).mpr
    (Grading.mem_of_eq ?_ h2)
  simp only [layersDeg_cons, layersDeg_nil, Gen.deg, Gen.unit, Gen.cross, Gen.counit, wordAct_cons,
    wordAct_nil, coroot_act hα, C.cartan_diag, Units.val_one, Units.val_neg]
  ring

include hα hd hc hu he in
/-- The entries of the inverses have the opposite degrees. -/
theorem hasGenDegree_extra_self (hR : ∀ lam x y, invRel k α h lam x y ⊆ R lam x y) (i : I)
    (lam : X) :
    HasGenDegree Γ (Gen.extra (Sum.inl (i, i, lam))) 0 ∧
      (∀ t : Fin (h i lam).toNat, HasGenDegree Γ (Gen.extra (Sum.inr (Sum.inl ⟨(i, lam), t⟩)))
        (C.d i * (h i lam - 1 - 2 * (t : ℕ)))) ∧
      ∀ t : Fin (-h i lam).toNat, HasGenDegree Γ (Gen.extra (Sum.inr (Sum.inr ⟨(i, lam), t⟩)))
        (-(C.d i * (1 + h i lam + 2 * (t : ℕ)))) := by
  let a : PresentedBicategory k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
    (Gen.cod (invCod h)) R := mk lam
  let f : a ⟶ a := homMk [(1, i), (-1, i)] (by simp [wordAct, a])
  let g : a ⟶ a := homMk [(-1, i), (1, i)] (by simp [wordAct, a])
  let σ : f ⟶ g := cell f g (sigma k α lam i i) (sigma_mem_cells lam i i)
  let ψ : g ⟶ f := cell g f (psi k h lam i i) (psi_mem_cells h lam i i)
  let p (t : Fin (h i lam).toNat) : f ⟶ 𝟙 a := cell f (𝟙 a)
    (gen k α lam [] (Gen.dot i) [(-1, i)] ^ (t : ℕ) * gen k α lam [] (Gen.counit i) [])
    (mul_mem_cells (pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)]) _)
      (gen_counit_mem_cells lam [] i []))
  let q (t : Fin (h i lam).toNat) : 𝟙 a ⟶ f := cell (𝟙 a) f (phi k h lam i t)
    (phi_mem_cells h lam i t)
  let p' (t : Fin (-h i lam).toNat) : 𝟙 a ⟶ g := cell (𝟙 a) g
    (gen k α lam [] (Gen.unit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [] ^ (t : ℕ))
    (mul_mem_cells (gen_unit_mem_cells lam [] i [])
      (pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i []) _))
  let q' (t : Fin (-h i lam).toNat) : g ⟶ 𝟙 a := cell g (𝟙 a) (chi k h lam i t)
    (chi_mem_cells h lam i t)
  have rel {x y : List (Letter I)} {ρ : PreCell k (Letter I) (Gen I X (InvGen h))}
      (hρ : ρ ∈ invRel k α h lam x y) :=
    mem_ideal_of_mem (hR lam x y hρ) (invRel_subset_cells h lam x y hρ)
  have r1 : σ ≫ ψ + ∑ t, p t ≫ q t = 𝟙 f := by
    have h1 := sum_smul_cell (R := R) Finset.univ (fun _ => (1 : k)) (f := f) (g := f)
      (fun t : Fin (h i lam).toNat => gen k α lam [] (Gen.dot i) [(-1, i)] ^ (t : ℕ) *
        gen k α lam [] (Gen.counit i) [] * phi k h lam i t) fun t => mul_mem_cells
        (mul_mem_cells (pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)]) _)
          (gen_counit_mem_cells lam [] i [])) (phi_mem_cells h lam i t)
    simp only [one_smul] at h1
    refine (congrArg (σ ≫ ψ + ·) h1).trans (cell_eq_cell_iff.2 ?_)
    exact rel (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
  have r2 : ψ ≫ σ + ∑ t, q' t ≫ p' t = 𝟙 g := by
    have h1 := sum_smul_cell (R := R) Finset.univ (fun _ => (1 : k)) (f := g) (g := g)
      (fun t : Fin (-h i lam).toNat => chi k h lam i t * (gen k α lam [] (Gen.unit i) [] *
        gen k α lam [(-1, i)] (Gen.dot i) [] ^ (t : ℕ))) fun t => mul_mem_cells
        (chi_mem_cells h lam i t) (mul_mem_cells (gen_unit_mem_cells lam [] i [])
          (pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i []) _))
    simp only [one_smul] at h1
    refine (congrArg (ψ ≫ σ + ·) h1).trans (cell_eq_cell_iff.2 ?_)
    simp only [← mul_assoc]
    exact rel (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))
  have r3 (t) : ψ ≫ p t = 0 := cell_eq_zero_iff.2 (by
    rw [← mul_assoc]
    exact rel (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, t, rfl, rfl, rfl⟩))))))
  have r4 (t) : q t ≫ σ = 0 := cell_eq_zero_iff.2
    (rel (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, t, rfl, rfl, rfl⟩)))))))
  have r5 (t s) : q t ≫ p s = if t = s then 𝟙 (𝟙 a) else 0 := by
    split_ifs with hts
    · subst hts
      refine cell_eq_cell_iff.2 ?_
      rw [← mul_assoc]
      exact rel (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, t, rfl, rfl, rfl⟩))))))))
    · refine cell_eq_zero_iff.2 ?_
      rw [← mul_assoc]
      exact rel (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, s, t, Ne.symm hts, rfl, rfl, rfl⟩)))))))
  have r6 (t) : σ ≫ q' t = 0 := cell_eq_zero_iff.2 (rel (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, t, rfl, rfl, rfl⟩))))))))))
  have r7 (t s) : p' s ≫ q' t = if t = s then 𝟙 (𝟙 a) else 0 := by
    split_ifs with hts
    · subst hts
      exact cell_eq_cell_iff.2 (rel (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr ⟨i, t, rfl, rfl, rfl⟩))))))))))))
    · exact cell_eq_zero_iff.2 (rel (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨i, s, t, Ne.symm hts, rfl, rfl, rfl⟩))))))))))))
  have d1 : σ ∈ Γ.deg f g 0 := cell_sigma_mem_deg hα hc hu he f g rfl rfl _
  have e1 : cell f f (gen k α lam [] (Gen.dot i) [(-1, i)])
      (gen_dot_mem_cells lam [] i [(-1, i)]) ∈ Γ.deg f f (2 * C.d i) :=
    (hd i _).layer_mem_deg f f [] [(-1, i)] ⟨rfl, rfl, rfl, rfl⟩
  have e2 : cell f (𝟙 a) (gen k α lam [] (Gen.counit i) []) (gen_counit_mem_cells lam [] i []) ∈
      Γ.deg f (𝟙 a) (C.d i * (1 - h i lam)) :=
    (he i lam).layer_mem_deg f (𝟙 a) [] []
      ⟨rfl, by simp [Gen.dom, Gen.cod, Gen.counit, wordAct], rfl, rfl⟩
  have e3 : cell g g (gen k α lam [(-1, i)] (Gen.dot i) [])
      (gen_dot_mem_cells lam [(-1, i)] i []) ∈ Γ.deg g g (2 * C.d i) :=
    (hd i _).layer_mem_deg g g [(-1, i)] [] ⟨rfl, rfl, rfl, rfl⟩
  have e4 : cell (𝟙 a) g (gen k α lam [] (Gen.unit i) []) (gen_unit_mem_cells lam [] i []) ∈
      Γ.deg (𝟙 a) g (C.d i * (1 + h i lam)) :=
    (hu i lam).layer_mem_deg (𝟙 a) g [] []
      ⟨rfl, by simp [Gen.dom, Gen.cod, Gen.unit, wordAct], rfl, rfl⟩
  have d2 (t : Fin (h i lam).toNat) : p t ∈ Γ.deg f (𝟙 a) _ :=
    Γ.comp_mem (cell_pow_mem_deg e1 t) e2
  have d3 (t : Fin (-h i lam).toNat) : p' t ∈ Γ.deg (𝟙 a) g _ :=
    Γ.comp_mem e4 (cell_pow_mem_deg e3 t)
  have d4 := Γ.mem_deg_of_column r1 r4 r5 d1 d2
  have d5 := Γ.mem_deg_of_row r2 r6 r7 d1 d3
  have d6 : ψ ≫ σ ∈ Γ.deg g g 0 := by
    rw [eq_sub_of_add_eq r2]
    exact sub_mem (Γ.id_mem g) (sum_mem fun t _ => Grading.mem_of_eq (neg_add_cancel _)
      (Γ.comp_mem (d5 t) (d3 t)))
  refine ⟨⟨a, g, f, psi_mem_cells h lam i i, rfl, rfl,
    Γ.mem_deg_zero_of_column r1 d6 r3 d1 d2⟩, fun t => ?_, fun t => ?_⟩
  · exact ⟨a, 𝟙 a, f, phi_mem_cells h lam i t, rfl, rfl, Grading.mem_of_eq (by ring) (d4 t)⟩
  · exact ⟨a, g, 𝟙 a, chi_mem_cells h lam i t, rfl, rfl, Grading.mem_of_eq (by ring) (d5 t)⟩

include hα hc hu he in
/-- The inverse of the sideways crossing of two colours has degree zero. -/
theorem hasGenDegree_extra_of_ne (hR : ∀ lam x y, invRel k α h lam x y ⊆ R lam x y) {i j : I}
    (hij : i ≠ j) (lam : X) : HasGenDegree Γ (Gen.extra (Sum.inl (i, j, lam))) 0 := by
  let a : PresentedBicategory k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
    (Gen.cod (invCod h)) R := mk lam
  let f : a ⟶ mk (lam - α j + α i) := homMk [(1, i), (-1, j)] (by simp [wordAct, act, a]; abel)
  let g : a ⟶ mk (lam - α j + α i) := homMk [(-1, j), (1, i)] (by simp [wordAct, act, a]; abel)
  have rel {x y : List (Letter I)} {ρ : PreCell k (Letter I) (Gen I X (InvGen h))}
      (hρ : ρ ∈ invRel k α h lam x y) :=
    mem_ideal_of_mem (hR lam x y hρ) (invRel_subset_cells h lam x y hρ)
  let e : f ≅ g := ⟨cell f g (sigma k α lam i j) (sigma_mem_cells lam i j),
    cell g f (psi k h lam i j) (psi_mem_cells h lam i j),
    cell_eq_cell_iff.2 (rel (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)),
    cell_eq_cell_iff.2 (rel (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)))⟩
  exact ⟨_, g, f, psi_mem_cells h lam i j, rfl, rfl,
    Grading.inv_mem e (cell_sigma_mem_deg hα hc hu he f g rfl rfl _)⟩

/-- **The grading of `KacMoody.A` is the one with the degrees that Rouquier gives.**  A grading of
his 2-category is `KacMoody.A.grading` exactly when scalars have degree zero, a dot on `i` has
degree `i · i`, a crossing of `i` and `j` has degree `-(i · j)`, and the units and counits have
degrees `d_i (1 ± ⟨h_i, λ⟩)`. -/
theorem A.eq_grading_iff_generators {Q : I → I → MvPolynomial (Fin 2) k}
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (Γ : Grading (A k α h Q)) :
    Γ = A.grading k α h Q C hα hQ0 hQ ↔
      (∀ (r : k) {a b : A k α h Q} (x : a ⟶ b), r • 𝟙 x ∈ Γ.deg x x 0) ∧
      (∀ i lam, A.dot k α h Q i lam ∈ Γ.deg _ _ (C.pairing i i)) ∧
      (∀ i j lam, A.cross k α h Q i j lam ∈ Γ.deg _ _ (-C.pairing i j)) ∧
      ∀ i lam, A.unit k α h Q i lam ∈ Γ.deg _ _ (C.d i * (1 + h i lam)) ∧
        A.counit k α h Q i lam ∈ Γ.deg _ _ (C.d i * (1 - h i lam)) := by
  have hC (i : I) : C.pairing i i = 2 * C.d i := by
    rw [QuantumGroup.CartanDatum.pairing, C.cartan_diag, mul_comm]
  constructor
  · rintro rfl
    refine ⟨fun r _ _ x => (mem_grading_deg_iff _ _).2 ⟨r • 1, _, Submodule.smul_mem _ r
      one_mem_homogeneousPart, cell_smul r (one_mem_cells _ _)⟩, fun i lam => ?_,
      fun i j lam => ?_, fun i lam => ⟨?_, ?_⟩⟩
    · rw [A.dot_eq_cell, hC]
      exact mk_mem_grading_deg _ _ _ (gen_dot_mem_homogeneousPart C h _ lam [] i [])
    · rw [A.cross_eq_cell]
      exact mk_mem_grading_deg _ _ _ (gen_cross_mem_homogeneousPart C h _ lam [] i j [])
    · rw [A.unit_eq_cell]
      exact mk_mem_grading_deg _ _ _ (gen_unit_mem_homogeneousPart C h _ lam [] i [])
    · rw [A.counit_eq_cell]
      exact mk_mem_grading_deg _ _ _ (gen_counit_mem_homogeneousPart C h _ lam [] i [])
  · rintro ⟨hk, h1, h2, h3⟩
    have hd (i : I) (lam : X) : HasGenDegree Γ (Gen.dot i lam) (2 * C.d i) :=
      ⟨_, _, _, _, rfl, rfl, A.dot_eq_cell k α h Q i lam ▸ hC i ▸ h1 i lam⟩
    have hc (i j : I) (lam : X) : HasGenDegree Γ (Gen.cross i j lam) (-(C.d i * C.cartan i j)) :=
      ⟨_, _, _, _, rfl, congrArg (· ++ _) (eqToHom_val _),
        A.cross_eq_cell k α h Q i j lam ▸ h2 i j lam⟩
    have hu (i : I) (lam : X) : HasGenDegree Γ (Gen.unit i lam) (C.d i * (1 + h i lam)) :=
      ⟨_, _, _, _, rfl, rfl, A.unit_eq_cell k α h Q i lam ▸ (h3 i lam).1⟩
    have he (i : I) (lam : X) : HasGenDegree Γ (Gen.counit i lam) (C.d i * (1 - h i lam)) :=
      ⟨_, _, _, _, rfl, rfl, A.counit_eq_cell k α h Q i lam ▸ (h3 i lam).2⟩
    have hx (i : I) (lam : X) := hasGenDegree_extra_self hα hd hc hu he
      (fun _ _ _ => Set.subset_union_right) i lam
    refine PresentedBicategory.eq_grading Γ hk fun γ _ => ?_
    rcases γ with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, t⟩ |
      ⟨⟨i, lam⟩, t⟩
    · exact hd i lam
    · exact hc i j lam
    · exact hu i lam
    · exact he i lam
    · by_cases hij : i = j
      · subst hij
        exact (hx i lam).1
      · exact hasGenDegree_extra_of_ne hα hc hu he (fun _ _ _ => Set.subset_union_right) hij lam
    · exact (hx i lam).2.1 t
    · exact (hx i lam).2.2 t

end KacMoody
