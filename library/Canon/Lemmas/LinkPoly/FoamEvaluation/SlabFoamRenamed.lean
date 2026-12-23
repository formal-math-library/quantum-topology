/-
The evaluation of stacks of renamed slab foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamRename
import Canon.LinkPoly.FoamEvaluation.PolynomialValue

/-!
# Stacks of renamed slab foams

A foam is renamed into another when some relabelling moves its vertices by a bijection of the
plane at every height and keeps the products of decorations.  This passes to stacks, so stacks of
renamed slab foams have the values of the stacks.

* `GlFoam.IsRenamed`: the relation, with `GlFoam.IsRenamed.stack` and
  `GlFoam.IsRenamed.integralValue_eq`.
* `GlFoam.SlabFoam.integralValue_stack_assoc`: the value of three slab foams in either order.
-/

namespace GlFoam

open Triangulation

/-- The vertices of `X'` are those of `X` moved by `π` at every height, and triangles, cyclic
orders, thicknesses and products of decorations correspond. -/
def IsRenamed (π : ℝ × ℝ ≃ ℝ × ℝ) (X X' : DecoratedFoam ((ℝ × ℝ) × ℝ)) : Prop :=
  ∃ e : X.toFoam.Relabelling X'.toFoam, e.point = planeMap π ∧
    ∀ (N : ℕ) (c : Colouring N X.toFoam), X'.numerator (e.colouringEquiv N c) = X.numerator c

/-- A relabelling that matches the decorations triangle by triangle matches the numerators. -/
theorem Foam.Relabelling.numerator_colouringEquiv {α β : Type} [DecidableEq α] [DecidableEq β]
    {F : DecoratedFoam α} {G : DecoratedFoam β} (e : F.toFoam.Relabelling G.toFoam)
    (hdec : ∀ f, (G.decoration (e.facetEquiv f)).1 =
      MvPolynomial.rename (Fin.cast (e.thickness_facetEquiv f).symm) (F.decoration f).1)
    {N : ℕ} (c : Colouring N F.toFoam) : G.numerator (e.colouringEquiv N c) = F.numerator c := by
  let _ : Fintype (Facet F.vertex) := Fintype.ofFinite _
  let _ : Fintype (Facet G.vertex) := Fintype.ofFinite _
  have key : ∀ (s s' : Finset (Fin N)) {l l' : ℕ} (hs : s.card = l) (hs' : s'.card = l')
      (hl : l = l') (_ : s = s') (p : MvPolynomial (Fin l) ℤ),
      MvPolynomial.rename (s'.orderEmbOfFin hs') (MvPolynomial.rename (Fin.cast hl) p) =
        MvPolynomial.rename (s.orderEmbOfFin hs) p := by
    intro s s' l l' hs hs' hl he p
    subst hl he
    simp
  show ∏ f, MvPolynomial.rename _ _ = ∏ f, MvPolynomial.rename _ _
  rw [← e.facetEquiv.prod_comp]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [hdec f]
  exact key _ _ _ _ _ (congrArg c.1 (e.facetEquiv.symm_apply_apply f)).symm _

variable {π : ℝ × ℝ ≃ ℝ × ℝ}

/-- A foam is renamed into the foam with moved vertices. -/
theorem isRenamed_mapVertices (X : DecoratedFoam ((ℝ × ℝ) × ℝ)) :
    IsRenamed π X (X.mapVertices (planeMap π).injective) := by
  let e : X.toFoam.Relabelling (X.mapVertices (planeMap π).injective).toFoam :=
    { tri := Equiv.refl _, point := planeMap π, shift := fun _ => 0
      injOn := (planeMap π).injective.injOn
      vertex_eq := fun t k => by rw [add_zero]; rfl
      next_eq := fun s => by simp only [add_zero]; rfl
      thickness_eq := fun _ => rfl }
  refine ⟨e, rfl, fun N c => e.numerator_colouringEquiv (fun f => ?_) c⟩
  induction f using Quot.inductionOn with
  | h t =>
    exact (MvPolynomial.rename_id_apply (X.decoration (X.toFoam.facet t)).1).symm

/-- A foam with vertices moved back is renamed into the foam. -/
theorem isRenamed_mapVertices_symm (X : DecoratedFoam ((ℝ × ℝ) × ℝ)) :
    IsRenamed π (X.mapVertices (planeMap π.symm).injective) X := by
  let e : (X.mapVertices (planeMap π.symm).injective).toFoam.Relabelling X.toFoam :=
    { tri := Equiv.refl _, point := planeMap π, shift := fun _ => 0
      injOn := (planeMap π).injective.injOn
      vertex_eq := fun t k => by
        rw [add_zero]
        exact ((planeMap π).apply_symm_apply _).symm
      next_eq := fun s => by simp only [add_zero]; rfl
      thickness_eq := fun _ => rfl }
  refine ⟨e, rfl, fun N c => e.numerator_colouringEquiv (fun f => ?_) c⟩
  induction f using Quot.inductionOn with
  | h t =>
    exact (MvPolynomial.rename_id_apply (X.decoration (X.toFoam.facet t)).1).symm

namespace IsRenamed

variable {X X' : DecoratedFoam ((ℝ × ℝ) × ℝ)} (h : IsRenamed π X X') (N : ℕ)

include h

/-- A renamed closed foam is closed and has the same evaluation. -/
theorem evaluation_eq : X'.evaluation N = X.evaluation N := by
  obtain ⟨e, -, hnum⟩ := h
  exact Foam.Relabelling.evaluation_eq_of_numerator e N fun c => hnum N c

/-- Renamed closed foams have the same value. -/
theorem integralValue_eq (hX : X.toFoam.IsClosed) : X'.integralValue N = X.integralValue N := by
  have hX' : X'.toFoam.IsClosed := by
    obtain ⟨e, -, -⟩ := h
    exact e.isClosed_iff.2 hX
  exact X'.integralValue_eq N hX' _
    ((X.algebraMap_integralValue N hX).trans (h.evaluation_eq N).symm)

end IsRenamed

/-- Two bijections of the numbers below `a` and below `b` side by side. -/
def appendEquiv {a b a' b' : ℕ} (e : Fin a ≃ Fin a') (f : Fin b ≃ Fin b') :
    Fin (a + b) ≃ Fin (a' + b') :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e f).trans finSumFinEquiv)

/-- The joined bijection on the first numbers. -/
@[simp]
theorem appendEquiv_castAdd {a b a' b' : ℕ} (e : Fin a ≃ Fin a') (f : Fin b ≃ Fin b') (t : Fin a) :
    appendEquiv e f (Fin.castAdd b t) = Fin.castAdd b' (e t) := by
  simp [appendEquiv]

/-- The joined bijection on the last numbers. -/
@[simp]
theorem appendEquiv_natAdd {a b a' b' : ℕ} (e : Fin a ≃ Fin a') (f : Fin b ≃ Fin b') (t : Fin b) :
    appendEquiv e f (Fin.natAdd a t) = Fin.natAdd a' (f t) := by
  simp [appendEquiv]

namespace SlabFoam

variable {Γ₀ Γ₁ Γ₂ Δ₀ Δ₁ Δ₂ : PlaneWeb} {F : SlabFoam Γ₀ Γ₁} {G : SlabFoam Γ₁ Γ₂}
  {F' : SlabFoam Δ₀ Δ₁} {G' : SlabFoam Δ₁ Δ₂}

/-- The relabelling of stacks from relabellings of the parts that move the vertices by a
bijection of the plane at every height. -/
noncomputable def stackRelabelling (e : F.toFoam.Relabelling F'.toFoam)
    (f : G.toFoam.Relabelling G'.toFoam) (he : e.point = planeMap π) (hf : f.point = planeMap π) :
    (F.stack G).toFoam.Relabelling (F'.stack G').toFoam where
  tri := appendEquiv e.tri f.tri
  point := planeMap π
  shift := Fin.append e.shift f.shift
  injOn := (planeMap π).injective.injOn
  vertex_eq t k := by
    show F'.stackVertex G' _ _ = planeMap π (F.stackVertex G t k)
    induction t using Fin.addCases with
    | left t =>
      erw [appendEquiv_castAdd]
      simp [stackVertex, e.vertex_eq, he, lowerHalf]
    | right t =>
      erw [appendEquiv_natAdd]
      simp [stackVertex, f.vertex_eq, hf, upperHalf]
  next_eq := by
    rintro ⟨t, k⟩
    show F'.stackNext G' _ = _
    rw [show (F.stack G).prev = F.stackNext G from rfl]
    induction t using Fin.addCases with
    | left t =>
      erw [appendEquiv_castAdd, F.stackNext_lowerSide G (t, k), appendEquiv_castAdd]
      simp [stackNext, e.next_eq (t, k)]
      rfl
    | right t =>
      erw [appendEquiv_natAdd, F.stackNext_upperSide G (t, k), appendEquiv_natAdd]
      simp [stackNext, f.next_eq (t, k)]
      rfl
  thickness_eq t := by
    show F'.stackLabel G' _ = F.stackLabel G t
    induction t using Fin.addCases with
    | left t =>
      erw [appendEquiv_castAdd]
      simpa [stackLabel] using e.thickness_eq t
    | right t =>
      erw [appendEquiv_natAdd]
      simpa [stackLabel] using f.thickness_eq t

/-- **Stacks of renamed slab foams are renamed.** -/
theorem isRenamed_stack (hF : IsRenamed π F.toDecoratedFoam F'.toDecoratedFoam)
    (hG : IsRenamed π G.toDecoratedFoam G'.toDecoratedFoam) :
    IsRenamed π (F.stack G).toDecoratedFoam (F'.stack G').toDecoratedFoam := by
  obtain ⟨e, he, hen⟩ := hF
  obtain ⟨f, hf, hfn⟩ := hG
  refine ⟨stackRelabelling e f he hf, rfl, fun N c => ?_⟩
  set d := (stackRelabelling e f he hf).colouringEquiv N c with hd
  have hl : F'.lowerColouring G' d = e.colouringEquiv N (F.lowerColouring G c) := by
    refine Colouring.ext_pigments fun t => ?_
    obtain ⟨t, rfl⟩ := e.tri.surjective t
    rw [Foam.Relabelling.pigments_colouringEquiv]
    have h := (stackRelabelling e f he hf).pigments_colouringEquiv c (Fin.castAdd _ t)
    erw [appendEquiv_castAdd] at h
    exact h
  have hu : F'.upperColouring G' d = f.colouringEquiv N (F.upperColouring G c) := by
    refine Colouring.ext_pigments fun t => ?_
    obtain ⟨t, rfl⟩ := f.tri.surjective t
    rw [Foam.Relabelling.pigments_colouringEquiv]
    have h := (stackRelabelling e f he hf).pigments_colouringEquiv c (Fin.natAdd _ t)
    erw [appendEquiv_natAdd] at h
    exact h
  rw [numerator_stack, numerator_stack, hl, hu, hen, hfn]

variable {Γ₃ : PlaneWeb} (W : SlabFoam Γ₁ Γ₂) (H : SlabFoam Γ₂ Γ₃)

/-- Three slab foams that stack to a closed foam have one value in either order. -/
theorem integralValue_stack_assoc (N : ℕ) (hc : ((F.stack W).stack H).toFoam.IsClosed) :
    (F.stack (W.stack H)).toDecoratedFoam.integralValue N =
      ((F.stack W).stack H).toDecoratedFoam.integralValue N := by
  refine DecoratedFoam.integralValue_eq _ N ((F.stackAssoc W H).isClosed_iff.2 hc) _ ?_
  rw [DecoratedFoam.algebraMap_integralValue _ N hc]
  refine ((F.stackAssoc W H).evaluation_eq_of_numerator N fun c => ?_).symm
  obtain ⟨h₁, h₂, h₃, -⟩ := F.restrict_stackAssoc W H c
  rw [numerator_stack, numerator_stack, numerator_stack, numerator_stack, h₁, h₂, h₃, mul_assoc]

end SlabFoam

end GlFoam
