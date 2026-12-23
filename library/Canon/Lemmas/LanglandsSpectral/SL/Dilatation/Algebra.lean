import Canon.Lemmas.LanglandsSpectral.SL.Dilatation.SplitQuotient

/-!
# Dilatation of a cell extension along a split quotient

Let `q : B ⟶ C` be the split quotient by a regular cycle `h`, `E` a cell extension of `R`,
`ι : R ⟶ B` and `β : E.total ⟶ C` over `ι ≫ q`.  The dilatation is the cell extension `B[c_i]`, one
cell for each cell `t_i` of `E`, with the map `t_i ↦ s (β t_i) + h * c_i`; the differential is
forced by `h`.  Maps out of it into an algebra `S` with a split quotient by the image of `h` are the
maps out of `E` into `S` which agree with `β` in the quotient.

## Main definitions and results

* `LanglandsSpectral.Dilatation.cells`: the extension, with `fromCells` the map out of `E`.
* `LanglandsSpectral.Dilatation.existsUnique_lift`: the universal property.
* `LanglandsSpectral.Dilatation.fromCells_comp_quotient`: the composite to the quotient.
-/

universe u

open CategoryTheory DerivedGeometry CommDGAlgCat

noncomputable section

namespace LanglandsSpectral.Dilatation

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R B C : CommDGAlgCat.{u} k} {q : B ⟶ C}
  {h : zeroCycles B} {s : C.obj.carrier →ₗ[k] B.obj.carrier}
  {D : B.obj.carrier →ₗ[k] B.obj.carrier} (H : IsSplitQuotient q h s D) (E : CellExtension R)
  {ι : R ⟶ B} {β : E.total ⟶ C} (hβ : E.incl ≫ β = ι ≫ q)

attribute [local instance] CellExtension.order

/-- The image of a cell in `B[c]`: the lift of its value and the multiple of the new cell. -/
def cellValue (B : CommDGAlgCat.{u} k) (h : zeroCycles B) (s : C.obj.carrier →ₗ[k] B.obj.carrier)
    (β : E.total ⟶ C) (i : E.Index) : FreeExtension B E.degree :=
  FreeExtension.monomial B E.degree 0 (s (β.hom.toAlgHom (E.gen i))) +
    FreeExtension.monomial B E.degree 0 h.1 * FreeExtension.gen B E.degree i

include H in
theorem cellValue_mem (i : E.Index) :
    cellValue E B h s β i ∈ FreeExtension.deg B E.degree (E.degree i : ℤ) := by
  refine add_mem (FreeExtension.monomial_mem_deg (H.section_mem (β.hom.map_mem (E.gen_mem i)))
    (by simp)) ?_
  have hm := SetLike.mul_mem_graded (A := FreeExtension.deg B E.degree)
    (FreeExtension.monomial_mem_deg (n := E.degree) (e := 0) h.2.1 (by simp : (0 : ℤ) + _ = 0))
    (FreeExtension.gen_mem (B := B) i)
  rwa [zero_add] at hm

variable (ι β) in
/-- The map of graded algebras `R[t] ⟶ B[c]`. -/
def cellsAlgHom : FreeExtension R E.degree →ₐ[k] FreeExtension B E.degree :=
  FreeExtension.extend (S := freeExtension B E.degree)
    (ι ≫ FreeExtension.incl B E.degree).hom.toAlgHom
    (ι ≫ FreeExtension.incl B E.degree).hom.map_mem (fun i => cellValue_mem (β := β) H E i)

theorem cellsAlgHom_coeff (a : R.obj.carrier) :
    cellsAlgHom H E ι β (FreeExtension.monomial R E.degree 0 a) =
      FreeExtension.monomial B E.degree 0 (ι.hom.toAlgHom a) :=
  FreeExtension.extend_coeff (S := freeExtension B E.degree) _
    (ι ≫ FreeExtension.incl B E.degree).hom.map_mem _ a

theorem cellsAlgHom_gen (i : E.Index) :
    cellsAlgHom H E ι β (FreeExtension.gen R E.degree i) = cellValue E B h s β i :=
  FreeExtension.extend_gen (S := freeExtension B E.degree) _
    (ι ≫ FreeExtension.incl B E.degree).hom.map_mem _ i

theorem cellsAlgHom_mem {N : ℤ} {p : FreeExtension R E.degree}
    (hp : p ∈ FreeExtension.deg R E.degree N) :
    cellsAlgHom H E ι β p ∈ FreeExtension.deg B E.degree N :=
  FreeExtension.extend_mem_deg (S := freeExtension B E.degree) _
    (ι ≫ FreeExtension.incl B E.degree).hom.map_mem _ hp

/-- `B[c]` with cycles for generators, for the action of `q` on coefficients. -/
@[reducible] def flatCells (B : CommDGAlgCat.{u} k) : CellExtension B where
  Index := E.Index
  order := E.order
  degree := E.degree
  val _ := 0
  val_mem _ := zero_mem _
  d_val _ := map_zero _

include hβ in
theorem pushCoeff_cellsAlgHom (p : FreeExtension R E.degree) :
    (flatCells E B).pushCoeff q (cellsAlgHom H E ι β p) =
      FreeExtension.monomial C E.degree 0 (β.hom.toAlgHom p) := by
  have hf := IsSplitQuotient.pushCoeff_identities (flatCells E B) H
  refine DFunLike.congr_fun (FreeExtension.algHom_ext
    (f := ((flatCells E B).pushCoeff q).comp (cellsAlgHom H E ι β))
    (g := ((FreeExtension.incl C E.degree).hom.toAlgHom.comp β.hom.toAlgHom :
      FreeExtension R E.degree →ₐ[k] FreeExtension C E.degree)) (fun a => ?_) fun i => ?_) p
  · refine ((congrArg _ (cellsAlgHom_coeff H E a)).trans
      ((flatCells E B).pushCoeff_coeff q _)).trans ?_
    exact congrArg (FreeExtension.monomial C E.degree 0)
      (congrArg (fun F : R ⟶ C => F.hom.toAlgHom a) hβ).symm
  · show (flatCells E B).pushCoeff q (cellsAlgHom H E ι β (FreeExtension.gen R E.degree i)) =
      FreeExtension.monomial C E.degree 0 (β.hom.toAlgHom (E.gen i))
    rw [cellsAlgHom_gen]
    show (flatCells E B).pushCoeff q (cellValue E B h s β i) =
      FreeExtension.monomial C E.degree 0 (β.hom.toAlgHom (E.gen i))
    rw [cellValue, map_add, map_mul, hf.1, zero_mul, add_zero]
    exact ((flatCells E B).pushCoeff_coeff q _).trans (congrArg _ (H.map_section _))

variable (ι β) in
/-- The element which the differential of a new cell divides. -/
def numerator (i : E.Index) : FreeExtension B E.degree :=
  cellsAlgHom H E ι β (E.val i) -
    FreeExtension.monomial B E.degree 0 (B.obj.d (s (β.hom.toAlgHom (E.gen i))))

variable (ι β) in
/-- The differential of a new cell. -/
def cellDifferential (i : E.Index) : FreeExtension B E.degree :=
  IsSplitQuotient.coeffMap E.degree D (numerator H E ι β i)

variable (ι β) in
theorem cellDifferential_mem (i : E.Index) :
    cellDifferential H E ι β i ∈ FreeExtension.deg B E.degree ((E.degree i : ℤ) - 1) :=
  IsSplitQuotient.coeffMap_mem H.divide_mem (sub_mem (cellsAlgHom_mem H E (E.val_mem i))
    (FreeExtension.monomial_mem_deg
      (B.obj.d_mem (H.section_mem (β.hom.map_mem (E.gen_mem i)))) (by simp)))

include hβ in
theorem mul_cellDifferential (i : E.Index) :
    FreeExtension.monomial B E.degree 0 h.1 * cellDifferential H E ι β i =
      numerator H E ι β i := by
  have hf := (IsSplitQuotient.pushCoeff_identities (flatCells E B) H).2.2.2 (numerator H E ι β i)
  have h0 : (flatCells E B).pushCoeff q (numerator H E ι β i) = 0 := by
    rw [numerator, map_sub, pushCoeff_cellsAlgHom H E hβ, (flatCells E B).pushCoeff_coeff,
      ← map_sub]
    refine (congrArg _ ?_).trans (map_zero _)
    rw [q.hom.map_d, H.map_section, ← β.hom.map_d]
    exact sub_eq_zero.2 (congrArg β.hom.toAlgHom (E.d_gen i)).symm
  rw [h0, map_zero, add_zero] at hf
  exact hf

include hβ in
theorem deriv_cellsAlgHom (p : FreeExtension R E.degree) :
    cellsAlgHom H E ι β (FreeExtension.deriv E.val_mem p) =
      FreeExtension.deriv (cellDifferential_mem H E ι β)
        (cellsAlgHom H E ι β p) := by
  refine FreeExtension.map_deriv (S := freeExtension B E.degree) E.val_mem (cellsAlgHom H E ι β)
    (fun hp => cellsAlgHom_mem H E hp) (FreeExtension.deriv (cellDifferential_mem H E ι β))
    (fun {N x} y hx => FreeExtension.deriv_mul _ y hx) (fun a => ?_) (fun i => ?_) p
  · show cellsAlgHom H E ι β (FreeExtension.monomial R E.degree 0 (R.obj.d a)) =
      FreeExtension.deriv (cellDifferential_mem H E ι β)
        (cellsAlgHom H E ι β (FreeExtension.monomial R E.degree 0 a) : FreeExtension B E.degree)
    rw [cellsAlgHom_coeff, cellsAlgHom_coeff, FreeExtension.deriv_coeff, ι.hom.map_d]
  · show cellsAlgHom H E ι β (E.val i) =
      FreeExtension.deriv (cellDifferential_mem H E ι β)
        (cellsAlgHom H E ι β (FreeExtension.gen R E.degree i) : FreeExtension B E.degree)
    rw [cellsAlgHom_gen, cellValue, map_add, FreeExtension.deriv_coeff,
      FreeExtension.deriv_mul _ _ (FreeExtension.monomial_mem_deg (n := E.degree) (e := 0) h.2.1
        (by simp : (0 : ℤ) + _ = 0)), FreeExtension.deriv_coeff, h.2.2, map_zero, zero_mul,
      zero_add, Int.negOnePow_zero, Units.val_one, one_smul, FreeExtension.deriv_gen,
      mul_cellDifferential H E hβ, numerator, add_sub_cancel]

/-- **The dilatation**: `B[c_i]`, one cell for each cell of `E`. -/
@[reducible] def cells : CellExtension B where
  Index := E.Index
  order := E.order
  degree := E.degree
  val := cellDifferential H E ι β
  val_mem := cellDifferential_mem H E ι β
  d_val i := by
    have hh := (FreeExtension.monomial_mem_deg (n := E.degree) (e := 0) h.2.1
      (by simp : (0 : ℤ) + _ = 0))
    have h0 : FreeExtension.monomial B E.degree 0 h.1 *
        FreeExtension.deriv (cellDifferential_mem H E ι β) (cellDifferential H E ι β i) = 0 := by
      have e := congrArg (FreeExtension.deriv (cellDifferential_mem H E ι β))
        (mul_cellDifferential H E hβ i)
      rw [FreeExtension.deriv_mul _ _ hh, FreeExtension.deriv_coeff, h.2.2, map_zero, zero_mul,
        zero_add, Int.negOnePow_zero, Units.val_one, one_smul] at e
      rw [e, numerator, map_sub, ← deriv_cellsAlgHom H E hβ, FreeExtension.deriv_coeff,
        B.obj.d_d, map_zero, sub_zero]
      exact (congrArg _ (E.d_val i)).trans (map_zero _)
    have hf := (IsSplitQuotient.pushCoeff_identities (flatCells E B) H).2.2.1
      (FreeExtension.deriv (cellDifferential_mem H E ι β) (cellDifferential H E ι β i))
    rw [h0, map_zero] at hf
    exact hf.symm

/-- The map `E.total ⟶ B[c]`. -/
def fromCells : E.total ⟶ (cells H E hβ).total :=
  CellExtension.lift (E := E) (ι ≫ (cells H E hβ).incl) (y := fun i => cellValue E B h s β i)
    (fun i => cellValue_mem H E i) fun i => by
      show FreeExtension.deriv (cellDifferential_mem H E ι β) (cellValue E B h s β i) = _
      rw [← cellsAlgHom_gen H E (ι := ι) i, ← deriv_cellsAlgHom H E hβ, FreeExtension.deriv_gen]
      rfl

theorem incl_fromCells : E.incl ≫ fromCells H E hβ = ι ≫ (cells H E hβ).incl :=
  CellExtension.incl_lift _ _ _

theorem fromCells_gen (i : E.Index) :
    (fromCells H E hβ).hom.toAlgHom (E.gen i) =
      (cells H E hβ).incl.hom.toAlgHom (s (β.hom.toAlgHom (E.gen i))) +
        (cells H E hβ).incl.hom.toAlgHom h.1 * (cells H E hβ).gen i :=
  CellExtension.lift_gen _ _ _ i

variable {S S' : CommDGAlgCat.{u} k} {qS : S ⟶ S'} {hS : zeroCycles S}
  {sS : S'.obj.carrier →ₗ[k] S.obj.carrier} {DS : S.obj.carrier →ₗ[k] S.obj.carrier}
  (HS : IsSplitQuotient qS hS sS DS) {v : B ⟶ S} (hv : v.hom.toAlgHom h.1 = hS.1) {w : C ⟶ S'}
  (hvw : v ≫ qS = q ≫ w)

include HS hv hvw in
/-- **The universal property of the dilatation.** -/
theorem existsUnique_lift (ψ : E.total ⟶ S) (h₀ : E.incl ≫ ψ = ι ≫ v)
    (h₁ : ψ ≫ qS = β ≫ w) :
    ∃! G : (cells H E hβ).total ⟶ S, (cells H E hβ).incl ≫ G = v ∧ fromCells H E hβ ≫ G = ψ := by
  let c : E.Index → S.obj.carrier := fun i =>
    DS (ψ.hom.toAlgHom (E.gen i) - v.hom.toAlgHom (s (β.hom.toAlgHom (E.gen i))))
  have hc : ∀ i, c i ∈ S.obj.deg (E.degree i : ℤ) := fun i =>
    HS.divide_mem (sub_mem (ψ.hom.map_mem (E.gen_mem i))
      (v.hom.map_mem (H.section_mem (β.hom.map_mem (E.gen_mem i)))))
  have hhc : ∀ i, v.hom.toAlgHom (s (β.hom.toAlgHom (E.gen i))) + hS.1 * c i =
      ψ.hom.toAlgHom (E.gen i) := fun i => by
    rw [HS.mul_divide, add_sub_cancel]
    rw [map_sub, sub_eq_zero]
    refine (congrArg (fun F : E.total ⟶ S' => F.hom.toAlgHom (E.gen i)) h₁).trans ?_
    refine Eq.trans (congrArg w.hom.toAlgHom (H.map_section _).symm) ?_
    exact (congrArg (fun F : B ⟶ S' => F.hom.toAlgHom _) hvw).symm
  let G₀ : FreeExtension B E.degree →ₐ[k] S.obj.carrier :=
    FreeExtension.extend v.hom.toAlgHom v.hom.map_mem hc
  have hG₀ : ∀ p, G₀ (cellsAlgHom H E ι β p) = ψ.hom.toAlgHom p := fun p => by
    refine DFunLike.congr_fun (FreeExtension.algHom_ext (f := G₀.comp (cellsAlgHom H E ι β))
      (g := (ψ.hom.toAlgHom : FreeExtension R E.degree →ₐ[k] _)) (fun a => ?_) fun i => ?_) p
    · show G₀ (cellsAlgHom H E ι β (FreeExtension.monomial R E.degree 0 a)) = _
      rw [cellsAlgHom_coeff, FreeExtension.extend_coeff]
      exact (congrArg (fun F : R ⟶ S => F.hom.toAlgHom a) h₀).symm
    · show G₀ (cellsAlgHom H E ι β (FreeExtension.gen R E.degree i)) = _
      rw [cellsAlgHom_gen, cellValue, map_add, map_mul, FreeExtension.extend_coeff,
        FreeExtension.extend_coeff, FreeExtension.extend_gen, hv]
      exact hhc i
  have hd : ∀ i, S.obj.d (c i) = G₀ (cellDifferential H E ι β i) := fun i => by
    refine HS.mul_left_cancel ?_
    have e₁ : hS.1 * G₀ (cellDifferential H E ι β i) = G₀ (numerator H E ι β i) := by
      rw [← mul_cellDifferential H E hβ i, map_mul, FreeExtension.extend_coeff, hv]
    rw [e₁, numerator, map_sub, hG₀, FreeExtension.extend_coeff, v.hom.map_d]
    have e₂ := congrArg S.obj.d (hhc i)
    rw [map_add, S.obj.d_mul _ hS.2.1, hS.2.2, zero_mul, zero_add, Int.negOnePow_zero,
      Units.val_one, one_smul, ← ψ.hom.map_d] at e₂
    exact eq_sub_of_add_eq' (e₂.trans (congrArg ψ.hom.toAlgHom (E.d_gen i)))
  let G : (cells H E hβ).total ⟶ S := CellExtension.lift (E := cells H E hβ) v hc fun i => hd i
  have hG₁ : (cells H E hβ).incl ≫ G = v := CellExtension.incl_lift _ _ _
  have hG₂ : ∀ i, G.hom.toAlgHom ((cells H E hβ).gen i) = c i :=
    fun i => CellExtension.lift_gen _ _ _ i
  refine ⟨G, ⟨hG₁, CellExtension.hom_ext ?_ fun i => ?_⟩, fun G' hG' => ?_⟩
  · rw [← Category.assoc, incl_fromCells, Category.assoc, hG₁, h₀]
  · show G.hom.toAlgHom ((fromCells H E hβ).hom.toAlgHom (E.gen i)) = _
    rw [fromCells_gen, map_add, map_mul, hG₂]
    refine Eq.trans ?_ (hhc i)
    rw [← hv]
    exact congrArg₂ (fun x y => x + y * c i)
      (congrArg (fun F : B ⟶ S => F.hom.toAlgHom _) hG₁)
      (congrArg (fun F : B ⟶ S => F.hom.toAlgHom _) hG₁)
  · refine CellExtension.hom_ext (hG'.1.trans hG₁.symm) fun i => HS.mul_left_cancel ?_
    have hB : ∀ b, G'.hom.toAlgHom ((cells H E hβ).incl.hom.toAlgHom b) = v.hom.toAlgHom b :=
      fun b => congrArg (fun F : B ⟶ S => F.hom.toAlgHom b) hG'.1
    have e := congrArg (fun F : E.total ⟶ S => F.hom.toAlgHom (E.gen i)) hG'.2
    change G'.hom.toAlgHom ((fromCells H E hβ).hom.toAlgHom (E.gen i)) = _ at e
    rw [fromCells_gen, map_add, map_mul, hB, hB, hv, ← hhc i] at e
    rw [hG₂]
    exact add_left_cancel e

include HS hv hvw in
/-- Maps out of the dilatation agree with `β` in the quotient. -/
theorem fromCells_comp_quotient (G : (cells H E hβ).total ⟶ S)
    (hG : (cells H E hβ).incl ≫ G = v) : fromCells H E hβ ≫ G ≫ qS = β ≫ w := by
  refine CellExtension.hom_ext ?_ fun i => ?_
  · rw [← Category.assoc, incl_fromCells, Category.assoc, ← Category.assoc (cells H E hβ).incl,
      hG, hvw, ← Category.assoc, ← hβ, Category.assoc]
  · have hB : ∀ b, G.hom.toAlgHom ((cells H E hβ).incl.hom.toAlgHom b) = v.hom.toAlgHom b :=
      fun b => congrArg (fun F : B ⟶ S => F.hom.toAlgHom b) hG
    show qS.hom.toAlgHom (G.hom.toAlgHom ((fromCells H E hβ).hom.toAlgHom (E.gen i))) = _
    rw [fromCells_gen, map_add, map_mul, hB, hB, hv, map_add, map_mul, HS.map_cycle, zero_mul,
      add_zero]
    exact (congrArg (fun F : B ⟶ S' => F.hom.toAlgHom _) hvw).trans
      (congrArg w.hom.toAlgHom (H.map_section _))

end LanglandsSpectral.Dilatation
