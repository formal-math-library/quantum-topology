/-
The grading of the 2-category of Khovanov and Lauda is determined by the degrees of its generators.
-/
import Canon.KacMoody.Grading

/-!
# The grading of a presented 2-category is determined by the degrees of its generators

Khovanov and Lauda print the degrees of the generating 2-morphisms of their 2-category `U`.  There
is exactly one grading with these degrees and with scalars in degree zero, the grading
`KacMoody.U.grading`.

## Main results

* `PresentedBicategory.eq_grading`: a grading of a presented 2-category in which the generators
  have the given degrees, and scalars degree zero, is the grading by generator degrees.
* `KacMoody.U.eq_grading_iff`
-/

universe u₁ u₂ u₃ u₄

open CategoryTheory Bicategory PresentedBicategory

namespace PresentedBicategory

/-- Two direct sum decompositions are equal if the summands of one lie in those of the other. -/
private theorem eq_of_isInternal_of_le {M : Type*} [AddCommGroup M] {A B : ℤ → AddSubgroup M}
    (hA : DirectSum.IsInternal A) (hB : DirectSum.IsInternal B) (h : ∀ n, A n ≤ B n) : A = B := by
  refine funext fun n => le_antisymm (h n) fun x hx => ?_
  obtain ⟨z, hz⟩ := hA.surjective x
  have h1 : (DirectSum.coeAddMonoidHom B).comp
      (DirectSum.map fun i => AddSubgroup.inclusion (h i)) = DirectSum.coeAddMonoidHom A := by
    ext
    simp
  have h2 : DirectSum.map (fun i => AddSubgroup.inclusion (h i)) z =
      DirectSum.of (fun i => B i) n ⟨x, hx⟩ :=
    hB.injective ((DFunLike.congr_fun h1 z).trans
      (hz.trans (DirectSum.coeAddMonoidHom_of B n ⟨x, hx⟩).symm))
  have h3 := congrArg Subtype.val (DFunLike.congr_fun h2 n)
  rw [DirectSum.of_eq_same, DirectSum.map_apply] at h3
  exact (congrArg (· ∈ A n) h3).mp (z n).2

/-- A grading is determined by its subgroups of homogeneous 2-morphisms. -/
private theorem grading_ext {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    {Γ Δ : Grading B} (h : ∀ (a b : B) (x y : a ⟶ b), Γ.deg x y = Δ.deg x y) : Γ = Δ := by
  have h : @Γ.deg = @Δ.deg := by
    funext a b x y
    exact h a b x y
  cases Γ
  cases Δ
  cases h
  rfl

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k] {act : L → X → X}
  {reg : G → X} {dom cod : G → List L} {R : X → List L → List L → Set (PreCell k L G)}

/-- A one-layer diagram is a whiskered generator. -/
private theorem layer_mem_deg {gdeg : G → ℤ}
    (Γ : Grading (PresentedBicategory k act reg dom cod R)) {g : G}
    (hgen : ∃ (b : PresentedBicategory k act reg dom cod R) (x y : mk (reg g) ⟶ b)
      (hm : FreeAlgebra.ι k ([], g, []) ∈ cells k act reg dom cod (reg g) x.1 y.1),
      x.1 = dom g ∧ y.1 = cod g ∧ cell x y _ hm ∈ Γ.deg x y (gdeg g))
    {a b : PresentedBicategory k act reg dom cod R} {x y : a ⟶ b} {u v : List L}
    (hv : reg g = wordAct act v a.as) (hx : x.1 = u ++ dom g ++ v) (hy : y.1 = u ++ cod g ++ v)
    (hm : FreeAlgebra.ι k (u, g, v) ∈ cells k act reg dom cod a.as x.1 y.1) :
    cell x y _ hm ∈ Γ.deg x y (gdeg g) := by
  obtain ⟨c, p, q, hpq, hp, hq, h⟩ := hgen
  have hu : wordAct act u c.as = b.as := by
    rw [← x.2, hx, List.append_assoc, wordAct_append, wordAct_append, ← hv, ← hp, p.2]
  let f : a ⟶ mk (reg g) := homMk v hv.symm
  let r : c ⟶ b := homMk u hu
  obtain rfl : x = f ≫ p ≫ r := Subtype.ext (hx.trans (by rw [← hp]; rfl))
  obtain rfl : y = f ≫ q ≫ r := Subtype.ext (hy.trans (by rw [← hq]; rfl))
  have h1 := Γ.whiskerLeft_mem f (Γ.whiskerRight_mem r h)
  rw [cell_whiskerRight, whiskerLeft_cell] at h1
  have h2 : whisk k [] f.1 (whisk k r.1 [] (FreeAlgebra.ι k ([], g, []))) =
      FreeAlgebra.ι k (u, g, v) := by
    simp [f, r]
  exact (congrArg (· ∈ Γ.deg (f ≫ p ≫ r) (f ≫ q ≫ r) (gdeg g)) (cell_congr h2)).mp h1

/-- **The grading of a presented 2-category is determined by the degrees of its generators.**  A
grading in which scalars have degree zero and every generator `g` has the degree `gdeg g` is the
grading by generator degrees. -/
theorem eq_grading {gdeg : G → ℤ}
    {hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n}
    (Γ : Grading (PresentedBicategory k act reg dom cod R))
    (hk : ∀ (r : k) {a b : PresentedBicategory k act reg dom cod R} (x : a ⟶ b),
      r • 𝟙 x ∈ Γ.deg x x 0)
    (hgen : ∀ g, wordAct act (dom g) (reg g) = wordAct act (cod g) (reg g) →
      ∃ (b : PresentedBicategory k act reg dom cod R) (x y : mk (reg g) ⟶ b)
        (hm : FreeAlgebra.ι k ([], g, []) ∈ cells k act reg dom cod (reg g) x.1 y.1),
        x.1 = dom g ∧ y.1 = cod g ∧ cell x y _ hm ∈ Γ.deg x y (gdeg g)) :
    Γ = grading gdeg hR := by
  have key (a b : PresentedBicategory k act reg dom cod R) (d : List (Layer L G)) (x y : a ⟶ b)
      (hd : IsDiag act reg dom cod a.as x.1 y.1 d) :
      cell x y _ (prod_mem_cells hd) ∈ Γ.deg x y (layersDeg gdeg d) := by
    induction d generalizing x with
    | nil =>
      obtain rfl : x = y := Subtype.ext hd
      exact Γ.id_mem x
    | cons l d ih =>
      obtain ⟨u, g, v⟩ := l
      obtain ⟨h1, h2, h3, h4⟩ := hd
      have h5 : wordAct act (u ++ cod g ++ v) a.as = b.as := h4.wordAct_eq.trans y.2
      have h6 : IsDiag act reg dom cod a.as x.1 (u ++ cod g ++ v) [(u, g, v)] :=
        ⟨h1, h2, h3, isDiag_nil _ _⟩
      have h7 := Γ.comp_mem (layer_mem_deg Γ (hgen g h2) h1 h3 (y := homMk _ h5) rfl
        (by simpa using prod_mem_cells h6)) (ih (homMk _ h5) h4)
      rw [cell_comp_cell] at h7
      simpa using h7
  have le (a b : PresentedBicategory k act reg dom cod R) (x y : a ⟶ b) (n : ℤ) :
      (grading gdeg hR).deg x y n ≤ Γ.deg x y n := by
    intro η hη
    obtain ⟨m, hm, hmn, rfl⟩ := (mem_grading_deg_iff gdeg hR).1 hη
    have h1 : cell x y _ (proj_mem_cells gdeg hm n) ∈ Γ.deg x y n := by
      clear hη hmn
      induction hm using Submodule.span_induction with
      | mem m hm =>
        obtain ⟨d, hd, rfl⟩ := hm
        have h2 := proj_of_mem (prod_mem_homogeneousPart (k := k) (gdeg := gdeg) d) n
        split_ifs at h2 with h3
        · exact (congrArg (· ∈ Γ.deg x y n) (cell_congr h2)).mpr (h3 ▸ key a b d x y hd)
        · exact (congrArg (· ∈ Γ.deg x y n) (cell_congr h2)).mpr (Γ.deg x y n).zero_mem
      | zero =>
        exact (congrArg (· ∈ Γ.deg x y n) (cell_congr (map_zero _))).mpr (Γ.deg x y n).zero_mem
      | add m m' hm hm' ih ih' =>
        exact (congrArg (· ∈ Γ.deg x y n) (cell_congr (map_add _ _ _))).mpr (add_mem ih ih')
      | smul c m hm ih =>
        have h2 := Γ.comp_mem (hk c x) ih
        rw [Linear.smul_comp, Category.id_comp, zero_add] at h2
        exact (congrArg (· ∈ Γ.deg x y n) (cell_congr (map_smul _ _ _))).mpr h2
    have h2 := proj_of_mem hmn n
    rw [if_pos rfl] at h2
    exact (congrArg (· ∈ Γ.deg x y n) (cell_congr h2)).mp h1
  have h (a b : PresentedBicategory k act reg dom cod R) (x y : a ⟶ b) :
      Γ.deg x y = (grading gdeg hR).deg x y :=
    (eq_of_isInternal_of_le ((grading gdeg hR).isInternal x y) (Γ.isInternal x y) (le a b x y)).symm
  exact grading_ext h

end PresentedBicategory

namespace KacMoody.U

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)] {C : QuantumGroup.CartanDatum I}

/-- **The grading of `U` is the one with the degrees that Khovanov and Lauda print.**  A grading of
their 2-category is `KacMoody.U.grading` exactly when scalars have degree zero, a dot on `i` has
degree `i · i`, a crossing of `i` and `j` has degree `-(i · j)`, and the cups and caps have degrees
`d_i (1 ± ⟨h_i, λ⟩)`. -/
theorem eq_grading_iff (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (Γ : Grading (U k α h Q c)) :
    Γ = grading k α h Q c C hα hQ0 hQ ↔
      (∀ (r : k) {a b : U k α h Q c} (x : a ⟶ b), r • 𝟙 x ∈ Γ.deg x x 0) ∧
      (∀ i lam, dot k α h Q c i lam ∈ Γ.deg _ _ (C.pairing i i)) ∧
      (∀ i j lam, cross k α h Q c i j lam ∈ Γ.deg _ _ (-C.pairing i j)) ∧
      ∀ i lam, unit k α h Q c i lam ∈ Γ.deg _ _ (C.d i * (1 + h i lam)) ∧
        counit k α h Q c i lam ∈ Γ.deg _ _ (C.d i * (1 - h i lam)) ∧
        lunit k α h Q c i lam ∈ Γ.deg _ _ (C.d i * (1 - h i lam)) ∧
        lcounit k α h Q c i lam ∈ Γ.deg _ _ (C.d i * (1 + h i lam)) := by
  have hd (i : I) : C.pairing i i = 2 * C.d i := by
    rw [QuantumGroup.CartanDatum.pairing, C.cartan_diag, mul_comm]
  constructor
  · rintro rfl
    refine ⟨fun r _ _ x => (mem_grading_deg_iff _ _).2 ⟨r • 1, _, Submodule.smul_mem _ r
      one_mem_homogeneousPart, cell_smul r (one_mem_cells _ _)⟩, fun i lam => ?_,
      fun i j lam => ?_, fun i lam => ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [dot_eq_cell, hd]
      exact mk_mem_grading_deg _ _ _ (gen_dot_mem_homogeneousPart C h (leftDeg C h) lam [] i [])
    · rw [cross_eq_cell]
      exact mk_mem_grading_deg _ _ _ (gen_cross_mem_homogeneousPart C h (leftDeg C h) lam [] i j [])
    · rw [unit_eq_cell]
      exact mk_mem_grading_deg _ _ _ (gen_unit_mem_homogeneousPart C h (leftDeg C h) lam [] i [])
    · rw [counit_eq_cell]
      exact mk_mem_grading_deg _ _ _ (gen_counit_mem_homogeneousPart C h (leftDeg C h) lam [] i [])
    · rw [lunit_eq_cell]
      exact mk_mem_grading_deg _ _ _ (gen_lunit_mem_homogeneousPart lam [] i [])
    · rw [lcounit_eq_cell]
      exact mk_mem_grading_deg _ _ _ (gen_lcounit_mem_homogeneousPart lam [] i [])
  · rintro ⟨h0, h1, h2, h3⟩
    refine eq_grading Γ h0 fun g _ => ?_
    obtain ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ := g
    · have h4 := h1 i lam
      rw [dot_eq_cell, hd] at h4
      exact ⟨_, _, _, _, rfl, rfl, h4⟩
    · have h4 := h2 i j lam
      rw [cross_eq_cell] at h4
      exact ⟨_, _, _, _, rfl, (comp_val _ _).trans (congrArg (· ++ _) (eqToHom_val _)), h4⟩
    · have h4 := (h3 i lam).1
      rw [unit_eq_cell] at h4
      exact ⟨_, _, _, _, rfl, rfl, h4⟩
    · have h4 := (h3 i lam).2.1
      rw [counit_eq_cell] at h4
      exact ⟨_, _, _, _, rfl, rfl, h4⟩
    · have h4 := (h3 i lam).2.2.1
      rw [lunit_eq_cell] at h4
      exact ⟨_, _, _, _, rfl, rfl, h4⟩
    · have h4 := (h3 i lam).2.2.2
      rw [lcounit_eq_cell] at h4
      exact ⟨_, _, _, _, rfl, rfl, h4⟩

end KacMoody.U
