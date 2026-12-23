import Canon.Lemmas.StatementNotions.GromovWitten.EdgeWeights

/-!
# The product of the nonzero weights in exact sequences

The product of the nonzero weights of a torus on a representation is multiplicative in exact
sequences.  So an equivariant map of representations has the same quotient of products on its kernel
and its cokernel as on its source and its target.

## Main results

* `FurtherNotions.EdgeWeights.movingDet_eq_mul`: invariant subspaces and their quotients.
* `FurtherNotions.EdgeWeights.movingDet_mul_movingDet_coker`: kernel and cokernel.
-/

open LinearMap Submodule

namespace FurtherNotions.EdgeWeights

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Operators that correspond under an isomorphism have the same determinant. -/
theorem det_congr {f : Module.End K V} {g : Module.End K W} (e : V ≃ₗ[K] W)
    (h : ∀ x, e (f x) = g (e x)) : LinearMap.det f = LinearMap.det g := by
  rw [← LinearMap.det_conj f e]
  congr 1
  ext x
  simp [h]

/-- Operators that correspond under an isomorphism have the same determinant on their ranges. -/
theorem movingDet_congr {f : Module.End K V} {g : Module.End K W} (e : V ≃ₗ[K] W)
    (h : ∀ x, e (f x) = g (e x)) : movingDet f = movingDet g := by
  have hr : (range f).map (e : V →ₗ[K] W) = range g := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, (h x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨e.symm x, rfl⟩, by simp [h]⟩
  exact det_congr (e.submoduleMap (range f) ≪≫ₗ LinearEquiv.ofEq _ _ hr) fun x =>
    Subtype.ext (h x)

/-- An operator with a basis of eigenvectors has no vector but zero in its kernel and its range. -/
theorem disjoint_ker_range {ι : Type*} (b : Module.Basis ι K V) {f : Module.End K V} {w : ι → K}
    (h : ∀ i, f (b i) = w i • b i) : Disjoint (ker f) (range f) := by
  have hf (i : ι) : b.coord i ∘ₗ f = w i • b.coord i := b.ext fun j => by
    obtain rfl | hij := eq_or_ne j i <;> simp [*]
  have hf' (i : ι) (x : V) : b.coord i (f x) = w i * b.coord i x := congr($(hf i) x)
  rw [disjoint_def]
  rintro _ hx ⟨y, rfl⟩
  refine b.ext_elem fun i => ?_
  have h0 := hf' i (f y)
  rw [mem_ker.1 hx, map_zero, hf', zero_eq_mul, mul_eq_zero] at h0
  rw [map_zero, Finsupp.zero_apply]
  exact (hf' i y).trans (mul_eq_zero.2 (by tauto))

variable [FiniteDimensional K V]

/-- **Multiplicativity.** The product of the nonzero weights is that on an invariant subspace times
that on the quotient. -/
theorem movingDet_eq_mul {f : Module.End K V} (hf : Disjoint (ker f) (range f))
    {U : Submodule K V} (hU : U ≤ U.comap f) :
    movingDet f = movingDet (f.restrict hU) * movingDet (U.mapQ U f hU) := by
  let g : Module.End K (range f) := f.restrict fun x _ => ⟨x, rfl⟩
  let R : Submodule K (range f) := U.comap (range f).subtype
  have hR : R ≤ R.comap g := fun x hx => hU hx
  have hg : Function.Injective g := (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext
    (disjoint_def.1 hf _ (congrArg Subtype.val hx) x.2)
  refine (det_eq_det_mul_det R g hR).trans (congrArg₂ (· * ·) ?_ ?_)
  · have hs : Function.Surjective (g.restrict hR) := injective_iff_surjective.1 fun x y h =>
      Subtype.ext (hg (congrArg Subtype.val h))
    let i : R →ₗ[K] U := ((range f).subtype ∘ₗ R.subtype).codRestrict U fun x => x.2
    have hi (x : R) : i x ∈ range (f.restrict hU) := by
      obtain ⟨y, rfl⟩ := hs x
      exact ⟨i y, Subtype.ext rfl⟩
    refine det_congr (.ofBijective (i.codRestrict _ hi) ⟨fun x y h => ?_, ?_⟩) fun x => rfl
    · exact Subtype.ext (Subtype.ext congr(($h : U).1))
    · rintro ⟨_, ⟨x, rfl⟩⟩
      exact ⟨⟨⟨f x, ⟨x, rfl⟩⟩, hU x.2⟩, rfl⟩
  · let i : (range f ⧸ R) →ₗ[K] V ⧸ U := R.mapQ U (range f).subtype le_rfl
    have hi (x : range f ⧸ R) : i x ∈ range (U.mapQ U f hU) := by
      obtain ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩ := R.mkQ_surjective x
      exact ⟨U.mkQ x, rfl⟩
    refine det_congr (.ofBijective (i.codRestrict _ hi) ⟨?_, ?_⟩) fun x => ?_
    · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      obtain ⟨y, rfl⟩ := R.mkQ_surjective x
      exact (Quotient.mk_eq_zero R).2 ((Quotient.mk_eq_zero U).1 (congrArg Subtype.val hx))
    · rintro ⟨_, ⟨x, rfl⟩⟩
      obtain ⟨x, rfl⟩ := U.mkQ_surjective x
      exact ⟨R.mkQ ⟨f x, ⟨x, rfl⟩⟩, rfl⟩
    · obtain ⟨x, rfl⟩ := R.mkQ_surjective x
      rfl

/-- **Kernel and cokernel.** An equivariant map has the same quotient of the products of the nonzero
weights on its source and its target as on its kernel and its cokernel. -/
theorem movingDet_mul_movingDet_coker [FiniteDimensional K W] {f : Module.End K V}
    {g : Module.End K W} (hf : Disjoint (ker f) (range f)) (hg : Disjoint (ker g) (range g))
    {δ : V →ₗ[K] W} (h : ∀ x, δ (f x) = g (δ x)) (hk : ker δ ≤ (ker δ).comap f)
    (hr : range δ ≤ (range δ).comap g) :
    movingDet f * movingDet ((range δ).mapQ (range δ) g hr) =
      movingDet g * movingDet (f.restrict hk) := by
  have hδ : movingDet ((ker δ).mapQ (ker δ) f hk) = movingDet (g.restrict hr) :=
    movingDet_congr δ.quotKerEquivRange fun x => by
      obtain ⟨x, rfl⟩ := (ker δ).mkQ_surjective x
      exact Subtype.ext (h x)
  rw [movingDet_eq_mul hf hk, movingDet_eq_mul hg hr, hδ]
  ring

end FurtherNotions.EdgeWeights
