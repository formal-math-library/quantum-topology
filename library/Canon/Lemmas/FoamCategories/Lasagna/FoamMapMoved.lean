/-
The map of a foam does not depend on where its inner vertices are.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexReduce
import Canon.Lemmas.LinkPoly.FoamEvaluation.RenameMap

/-!
# Foams with moved inner vertices

A foam between webs only remembers which vertices are equal.  So a bijection of space that fixes
the two planes and all beyond them takes a foam to one with the same map.  Renamed foams move by
a bijection of the plane at every height; here the vertices of one storey of a stack move alone.

* `FoamCat.stackRelabelling`: relabellings of two storeys give one of the stack.
* `FoamCat.foamMap_eq_of_relabelling`: the statement.
-/

namespace FoamCat

open GlFoam GlFoam.Triangulation GlFoam.SlabFoam

variable {N : ℕ}

section Stack

variable {Γ₀ Γ₁ Γ₂ Δ₀ Δ₁ Δ₂ : PlaneWeb} {F : SlabFoam Γ₀ Γ₁} {G : SlabFoam Γ₁ Γ₂}
  {F' : SlabFoam Δ₀ Δ₁} {G' : SlabFoam Δ₁ Δ₂}

/-- The relabelling of stacks from relabellings of the parts, the vertices moved by an injection
that does in each storey what the relabelling of that part does. -/
noncomputable def stackRelabelling (e : F.toFoam.Relabelling F'.toFoam)
    (f : G.toFoam.Relabelling G'.toFoam) {Φ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ}
    (hΦ : Function.Injective Φ)
    (hl : ∀ t k, Φ (lowerHalf (F.vertex t k)) = lowerHalf (e.point (F.vertex t k)))
    (hu : ∀ t k, Φ (upperHalf (G.vertex t k)) = upperHalf (f.point (G.vertex t k))) :
    (F.stack G).toFoam.Relabelling (F'.stack G').toFoam where
  tri := appendEquiv e.tri f.tri
  point := Φ
  shift := Fin.append e.shift f.shift
  injOn := hΦ.injOn
  vertex_eq t k := by
    show F'.stackVertex G' _ _ = Φ (F.stackVertex G t k)
    induction t using Fin.addCases with
    | left t =>
      erw [appendEquiv_castAdd]
      simp [stackVertex, e.vertex_eq, hl]
    | right t =>
      erw [appendEquiv_natAdd]
      simp [stackVertex, f.vertex_eq, hu]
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

/-- Relabellings of the parts that keep the numerators give one of the stacks that does. -/
theorem numerator_stackRelabelling (e : F.toFoam.Relabelling F'.toFoam)
    (f : G.toFoam.Relabelling G'.toFoam) {Φ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ}
    (hΦ : Function.Injective Φ)
    (hl : ∀ t k, Φ (lowerHalf (F.vertex t k)) = lowerHalf (e.point (F.vertex t k)))
    (hu : ∀ t k, Φ (upperHalf (G.vertex t k)) = upperHalf (f.point (G.vertex t k))) 
    (hen : ∀ c, F'.numerator (e.colouringEquiv N c) = F.numerator c)
    (hfn : ∀ c, G'.numerator (f.colouringEquiv N c) = G.numerator c)
    (c : Colouring N (F.stack G).toFoam) :
    (F'.stack G').numerator ((stackRelabelling e f hΦ hl hu).colouringEquiv N c) =
      (F.stack G).numerator c := by
  set d := (stackRelabelling e f hΦ hl hu).colouringEquiv N c with hd
  have hlo : F'.lowerColouring G' d = e.colouringEquiv N (F.lowerColouring G c) := by
    refine Colouring.ext_pigments fun t => ?_
    obtain ⟨t, rfl⟩ := e.tri.surjective t
    rw [Foam.Relabelling.pigments_colouringEquiv]
    have h := (stackRelabelling e f hΦ hl hu).pigments_colouringEquiv c (Fin.castAdd _ t)
    erw [appendEquiv_castAdd] at h
    exact h
  have hup : F'.upperColouring G' d = f.colouringEquiv N (F.upperColouring G c) := by
    refine Colouring.ext_pigments fun t => ?_
    obtain ⟨t, rfl⟩ := f.tri.surjective t
    rw [Foam.Relabelling.pigments_colouringEquiv]
    have h := (stackRelabelling e f hΦ hl hu).pigments_colouringEquiv c (Fin.natAdd _ t)
    erw [appendEquiv_natAdd] at h
    exact h
  rw [numerator_stack, numerator_stack, hlo, hup, hen, hfn]

end Stack

/-- A foam relabelled by the identity. -/
noncomputable def relabellingRefl {α : Type} [DecidableEq α] (F : Foam α) :
    F.Relabelling F where
  tri := Equiv.refl _
  point := id
  shift := fun _ => 0
  injOn := Function.injective_id.injOn
  vertex_eq := fun t k => by rw [add_zero]; rfl
  next_eq := fun s => by simp only [add_zero]; rfl
  thickness_eq := fun _ => rfl

/-- The relabelling by the identity keeps the numerators. -/
theorem numerator_relabellingRefl {α : Type} [DecidableEq α] {F : DecoratedFoam α}
    (c : Colouring N F.toFoam) :
    F.numerator ((relabellingRefl F.toFoam).colouringEquiv N c) = F.numerator c :=
  congrArg F.numerator (Colouring.ext_pigments fun t =>
    (relabellingRefl F.toFoam).pigments_colouringEquiv c t)

/-- The squeeze of the slab into its lower half, of all of space. -/
noncomputable def lowerHalfEquiv : (ℝ × ℝ) × ℝ ≃ (ℝ × ℝ) × ℝ where
  toFun := lowerHalf
  invFun v := (v.1, 2 * v.2)
  left_inv v := Prod.ext rfl (by simp [lowerHalf]; ring)
  right_inv v := Prod.ext rfl (by simp [lowerHalf])

/-- The squeeze of the slab into its upper half, of all of space. -/
noncomputable def upperHalfEquiv : (ℝ × ℝ) × ℝ ≃ (ℝ × ℝ) × ℝ where
  toFun := upperHalf
  invFun v := (v.1, 2 * v.2 - 1)
  left_inv v := Prod.ext rfl (by simp [upperHalf]; ring)
  right_inv v := Prod.ext rfl (by simp [upperHalf])

/-- A bijection of space that fixes all outside the open slab, carried into one storey, fixes the
other. -/
theorem conj_eq_self {φ h : (ℝ × ℝ) × ℝ ≃ (ℝ × ℝ) × ℝ}
    (hφ : ∀ v, v.2 ≤ 0 ∨ 1 ≤ v.2 → φ v = v) {v : (ℝ × ℝ) × ℝ}
    (hv : (h.symm v).2 ≤ 0 ∨ 1 ≤ (h.symm v).2) : (h.symm.trans (φ.trans h)) v = v := by
  simp [hφ _ hv]

/-- **Moved inner vertices.**  Foams between webs of which one is the other with the vertices
moved by a bijection of space that fixes the planes and all beyond, with the products of the
decorations kept, have the same map. -/
theorem foamMap_eq_of_relabelling {Γ Γ' : PlaneWeb} {W W' : FoamBetween Γ Γ'}
    (φ : (ℝ × ℝ) × ℝ ≃ (ℝ × ℝ) × ℝ) (hφ : ∀ v, v.2 ≤ 0 ∨ 1 ≤ v.2 → φ v = v)
    (e : W.toFoam.Relabelling W'.toFoam) (he : ∀ t k, e.point (W.vertex t k) = φ (W.vertex t k))
    (hnum : ∀ c, W'.numerator (e.colouringEquiv N c) = W.numerator c) :
    StateSpace.foamMap N ℤ W = StateSpace.foamMap N ℤ W' := by
  refine StateSpace.linearMap_ext fun F => ?_
  rw [StateSpace.foamMap_foamClass, StateSpace.foamMap_foamClass, ← sub_eq_zero]
  refine StateSpace.eq_zero_of_pairingWith N ℤ fun G => ?_
  rw [map_sub, sub_eq_zero, StateSpace.pairingWith_foamClass, StateSpace.pairingWith_foamClass]
  set Φ := upperHalfEquiv.symm.trans (φ.trans upperHalfEquiv)
  have hΦlo : ∀ v : (ℝ × ℝ) × ℝ, v.2 ≤ 1 → Φ (lowerHalf v) = lowerHalf v := fun v hv =>
    conj_eq_self hφ (Or.inl (show 2 * (v.2 / 2) - 1 ≤ 0 by linarith))
  have hmid : ∀ t k, Φ (upperHalf (W.toSlab.vertex t k)) = upperHalf (e.point (W.vertex t k)) :=
    fun t k => by
      rw [he]
      exact congrArg upperHalf (congrArg φ (upperHalfEquiv.symm_apply_apply _))
  have hlow : ∀ t k, Φ (lowerHalf (F.toSlab.vertex t k)) = lowerHalf (F.toSlab.vertex t k) :=
    fun t k => hΦlo _ (F.toSlab.height_mem t k).2
  let e₁ := stackRelabelling (F := F.toSlab) (G := W.toSlab) (F' := F.toSlab)
    (G' := W'.toSlab) (relabellingRefl _) e Φ.injective hlow hmid
  have hn₁ := numerator_stackRelabelling (F := F.toSlab) (G := W.toSlab)
    (F' := F.toSlab) (G' := W'.toSlab) (relabellingRefl _) e Φ.injective hlow hmid
    (N := N) numerator_relabellingRefl hnum
  have hfix : ∀ v : (ℝ × ℝ) × ℝ, v.2 ≤ 0 ∨ 1 ≤ v.2 → Φ v = v := fun v hv =>
    conj_eq_self hφ (hv.imp (fun h => show 2 * v.2 - 1 ≤ 0 by linarith)
      fun h => show 1 ≤ 2 * v.2 - 1 by linarith)
  set Ψ := lowerHalfEquiv.symm.trans (Φ.trans lowerHalfEquiv)
  have hl : ∀ t k, Ψ (lowerHalf ((F.toSlab.stack W.toSlab).vertex t k)) =
      lowerHalf (e₁.point ((F.toSlab.stack W.toSlab).vertex t k)) := fun t k =>
    congrArg lowerHalf (congrArg Φ (lowerHalfEquiv.symm_apply_apply _))
  have hu : ∀ t k, Ψ (upperHalf (G.toSlab.vertex t k)) = upperHalf (G.toSlab.vertex t k) :=
    fun t k => conj_eq_self hfix
      (Or.inr (show 1 ≤ 2 * (((G.vertex t k).2 + 1) / 2) by
        linarith [(G.toSlab.height_mem t k).1]))
  let e₂ := stackRelabelling e₁ (relabellingRefl _) Ψ.injective hl hu
  have hclosed := FoamBetween.isClosed_stack (F.stack W) G
  have hclosed' := FoamBetween.isClosed_stack (F.stack W') G
  have h : ((F.stack W').stack G).toDecoratedFoam.integralValue N =
      ((F.stack W).stack G).toDecoratedFoam.integralValue N := by
    refine DecoratedFoam.integralValue_eq _ N hclosed' _
      ((DecoratedFoam.algebraMap_integralValue _ N hclosed).trans ?_)
    exact (e₂.evaluation_eq_of_numerator N fun c => numerator_stackRelabelling e₁
      (relabellingRefl _) Ψ.injective hl hu hn₁ numerator_relabellingRefl c).symm
  exact Subtype.ext (congrArg (MvPolynomial.map (Int.castRingHom ℤ))
    (congrArg Subtype.val h.symm))

end FoamCat
