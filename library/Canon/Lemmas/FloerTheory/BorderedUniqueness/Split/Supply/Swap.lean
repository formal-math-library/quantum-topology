/-
Scaled products read with the tuple of the piece first.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.BlockPath
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.TriangleBlock

/-!
# Scaled products with the piece first

The blocks of triangles put the tuple of the piece first and the left tuple last, scaled products
the left tuple first.  Renumbering the tuples carries one to the other: the gluing along the
inclusion of the open set of the piece is the union with the places exchanged, and so a scaled
product, renumbered, is triangular on the block and a product where nothing is scaled.

## Main definitions

* `FloerTheory.BorderedUniqueness.castStructure`: renumbered endomorphisms.

## Main results

* `FloerTheory.BorderedUniqueness.mfderiv_gluePair_ofSet`: the derivative of gluing.
* `FloerTheory.BorderedUniqueness.castStructure_blockMap`: the renumbered scaled product on a block.
* `FloerTheory.BorderedUniqueness.exists_isProductOn_blockMap`: it is triangular.
* `FloerTheory.BorderedUniqueness.isProductOn_blockMap`: where it is a product.
-/

open scoped Manifold ContDiff Topology
open Set SymmetricProductSpace HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] {n n' : ℕ}

/-- A tuple with an equal number of places. -/
def castTuple (h : n = n') (x : SymmetricProductSpace S n) : SymmetricProductSpace S n' :=
  h ▸ x

/-- Its points are the same. -/
theorem points_castTuple (h : n = n') (x : SymmetricProductSpace S n) :
    points (castTuple h x) = points x := by
  subst h
  rfl

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- A tangent vector with an equal number of places. -/
def castVec (h : n = n') (v : Fin n → ℂ) : Fin n' → ℂ :=
  h ▸ v

/-- Endomorphisms of the tangent spaces, renumbered. -/
def castStructure (h : n = n') (J : ∀ x : SymmetricProductSpace S n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x) :
    ∀ x : SymmetricProductSpace S n',
      TangentSpace 𝓘(ℝ, Fin n' → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n' → ℂ) x := by
  subst h
  exact J

/-- Renumbered endomorphisms on renumbered vectors. -/
theorem castStructure_apply (h : n = n') (J : ∀ x : SymmetricProductSpace S n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x)
    (x : SymmetricProductSpace S n) (v : Fin n → ℂ) :
    castStructure h J (castTuple h x) (castVec h v) = castVec h (J x v) := by
  subst h
  rfl

/-- A family standard near a point stays so when it is renumbered. -/
theorem isFamilyStandardNear_castStructure (h : n = n') {J : ℂ → ∀ x : SymmetricProductSpace S n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x} {p : S}
    (hJ : Stab.IsFamilyStandardNear J p) :
    Stab.IsFamilyStandardNear (fun z => castStructure h (J z)) p := by
  subst h
  exact hJ

/-- Renumbering commutes with derivatives. -/
theorem mfderiv_castTuple_comp (h : n = n') {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (g : M → SymmetricProductSpace S n) (y : M) (v : E) :
    mfderiv I 𝓘(ℝ, Fin n' → ℂ) (castTuple h ∘ g) y v =
      castVec h (mfderiv I 𝓘(ℝ, Fin n → ℂ) g y v) := by
  subst h
  rfl

variable {d m : ℕ} {U W : Set S} (hU : IsOpen U) (hW : IsOpen W) (hd : Disjoint U W)

omit [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S] in
/-- Gluing along the inclusion is the union with the places exchanged. -/
theorem gluePair_ofSet :
    gluePair (d := d) (m := m) (OpenPartialHomeomorph.ofSet W hW) =
      castTuple (Nat.add_comm m d) ∘
        fun q : SymmetricProductSpace S d × SymmetricProductSpace S m =>
          Stab.appendTuple (q.2, q.1) := by
  funext q
  refine SymmetricProductSpace.ext ?_
  rw [Function.comp_apply, points_castTuple, points_gluePair, Stab.points_appendTuple, add_comm]
  simp

include hU hd in
/-- **The derivative of gluing** along the inclusion, on the block. -/
theorem mfderiv_gluePair_ofSet {q : SymmetricProductSpace S d × SymmetricProductSpace S m}
    (hq : (q.2, q.1) ∈ (Stab.blockChart (a := m) (b := d) hU hW hd).source) (v : Fin d → ℂ)
    (τ : Fin m → ℂ) :
    mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin m → ℂ)) 𝓘(ℝ, Fin (d + m) → ℂ)
        (gluePair (OpenPartialHomeomorph.ofSet W hW)) q ((v, τ) : (Fin d → ℂ) × (Fin m → ℂ)) =
      castVec (Nat.add_comm m d) (appendDeriv (q.2, q.1) (τ, v)) := by
  rw [gluePair_ofSet hW, mfderiv_castTuple_comp]
  have hs := (hasMFDerivAt_snd (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin m → ℂ)) q).prodMk
    (hasMFDerivAt_fst (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin m → ℂ)) q)
  have hA : HasMFDerivAt ((𝓘(ℝ, Fin m → ℂ)).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin (m + d) → ℂ)
      Stab.appendTuple (q.2, q.1) (appendDeriv (q.2, q.1)) :=
    (((Stab.contMDiffOn_blockChart_real hU hW hd).contMDiffAt
      ((Stab.blockChart hU hW hd).open_source.mem_nhds hq)).mdifferentiableAt
        (by simp)).hasMFDerivAt
  exact congrArg (castVec (Nat.add_comm m d))
    (DFunLike.congr_fun (HasMFDerivAt.comp q hA hs).mfderiv ((v, τ) : (Fin d → ℂ) × (Fin m → ℂ)))

variable {χ : SymmetricProductSpace S m → ℝ}
  {K : ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

include hU hd in
/-- **The renumbered scaled product on a block.** -/
theorem castStructure_blockMap {q : SymmetricProductSpace S d × SymmetricProductSpace S m}
    (h₁ : ∀ x ∈ points q.1, x ∈ W) (h₂ : ∀ x ∈ points q.2, x ∈ U) (v : Fin d → ℂ)
    (τ : Fin m → ℂ) :
    castStructure (Nat.add_comm m d) (blockMap hU hW hd χ K)
        (gluePair (OpenPartialHomeomorph.ofSet W hW) q)
        (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin m → ℂ)) 𝓘(ℝ, Fin (d + m) → ℂ)
          (gluePair (OpenPartialHomeomorph.ofSet W hW)) q
          ((v, τ) : (Fin d → ℂ) × (Fin m → ℂ))) =
      mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin m → ℂ)) 𝓘(ℝ, Fin (d + m) → ℂ)
        (gluePair (OpenPartialHomeomorph.ofSet W hW)) q
        ((Scaling.scaleToI (χ q.2) (Scaling.modelMap (K q.1)) v, Complex.I • τ) :
          (Fin d → ℂ) × (Fin m → ℂ)) := by
  have hq : (q.2, q.1) ∈ (Stab.blockChart (a := m) (b := d) hU hW hd).source :=
    (Stab.mem_blockChart_source hU hW hd).2 ⟨h₂, h₁⟩
  rw [mfderiv_gluePair_ofSet hU hW hd hq, mfderiv_gluePair_ofSet hU hW hd hq]
  rw [congrFun (gluePair_ofSet (d := d) (m := m) hW) q, Function.comp_apply]
  exact (castStructure_apply _ _ _ _).trans
    (congrArg _ (blockMap_apply hU hW hd hq τ v))

include hU hd in
/-- **The scaled product is triangular** on the block. -/
theorem exists_isProductOn_blockMap {q : SymmetricProductSpace S m} (hq : ∀ x ∈ points q, x ∈ U) :
    ∃ J₁, IsProductOn (OpenPartialHomeomorph.ofSet W hW) {q} J₁
      fun _ => castStructure (Nat.add_comm m d) (blockMap hU hW hd χ K) := by
  refine ⟨fun _ x => Scaling.scaleToI (E := Fin d → ℂ) (χ q) (Scaling.modelMap (K x)),
    fun s _ p hp₁ hp₂ v τ => ?_⟩
  obtain rfl : p.2 = q := hp₂
  exact castStructure_blockMap hU hW hd hp₁ hq v τ

include hU hd in
/-- **The scaled product is a product** where nothing is scaled. -/
theorem isProductOn_blockMap {Q : Set (SymmetricProductSpace S m)}
    (hQU : ∀ q ∈ Q, ∀ x ∈ points q, x ∈ U)
    (hQ : ∀ q ∈ Q, ∀ x, Scaling.scaleToI (χ q) (Scaling.modelMap (K x)) = Scaling.modelMap (K x)) :
    IsProductOn (OpenPartialHomeomorph.ofSet W hW) Q (fun _ => K)
      fun _ => castStructure (Nat.add_comm m d) (blockMap hU hW hd χ K) := by
  intro s _ p hp₁ hp₂ v τ
  refine (castStructure_blockMap hU hW hd hp₁ (hQU _ hp₂) v τ).trans ?_
  rw [hQ _ hp₂]
  rfl

end FloerTheory.BorderedUniqueness

end
