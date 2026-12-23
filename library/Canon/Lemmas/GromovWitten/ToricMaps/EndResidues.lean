/-
The nonzero weights of a torus on a cokernel that is given by residues.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.MovingDet

/-!
# The product of the nonzero weights and residues

The first cohomology of a vector bundle on a curve with nodes is dual to a space of differentials.
Their residues at the nodes are linear forms on the fibres there that vanish on the values of
sections.  So the product of the nonzero weights of a torus on these differentials is that on the
differentials without residues times that on a cokernel.

## Main results

* `FurtherNotions.EdgeWeights.movingDet_dualMap`: dual representations.
* `FurtherNotions.EdgeWeights.movingDet_eq_mul_of_surjective`: surjective equivariant maps.
* `FurtherNotions.EdgeWeights.movingDet_mul_of_residues`,
  `FurtherNotions.EdgeWeights.movingDet_neg_dualMap_mul_of_residues`: differentials and their residues.
-/

open LinearMap Submodule

namespace FurtherNotions.EdgeWeights

variable {K V W F : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup F] [Module K F] [FiniteDimensional K V]

/-- The transposed operator has the same product of nonzero weights. -/
theorem movingDet_dualMap (f : Module.End K V) : movingDet f.dualMap = movingDet f := by
  have hk : ker f ≤ (ker f).comap f := fun x hx => by
    rw [mem_comap, mem_ker.1 hx]
    exact zero_mem _
  have h1 : movingDet f = LinearMap.det ((ker f).mapQ (ker f) f hk) :=
    (det_congr f.quotKerEquivRange fun x => by
      obtain ⟨x, rfl⟩ := (ker f).mkQ_surjective x
      exact Subtype.ext rfl).symm
  rw [h1, ← LinearMap.det_dualMap]
  exact (det_congr ((ker f).dualQuotEquivDualAnnihilator.trans
    (LinearEquiv.ofEq _ _ (range_dualMap_eq_dualAnnihilator_ker f).symm))
      fun φ => Subtype.ext (LinearMap.ext fun x => rfl)).symm

/-- The product of the nonzero weights is that on the kernel of a surjective equivariant map times
that on its target. -/
theorem movingDet_eq_mul_of_surjective {f : Module.End K V} {g : Module.End K W}
    (hf : Disjoint (ker f) (range f)) {r : V →ₗ[K] W} (hr : Function.Surjective r)
    (h : ∀ x, r (f x) = g (r x)) (hk : ker r ≤ (ker r).comap f) :
    movingDet f = movingDet (f.restrict hk) * movingDet g := by
  rw [movingDet_eq_mul hf hk]
  refine congrArg _ (movingDet_congr (r.quotKerEquivOfSurjective hr) fun x => ?_)
  obtain ⟨x, rfl⟩ := (ker r).mkQ_surjective x
  exact h x

variable [FiniteDimensional K W] [FiniteDimensional K F]

/-- **Differentials and their residues.**  Let `δ` be an equivariant map from the sections `V` to
the values `W`, and let the residues `ρ` of the differentials `F` include all linear forms on `W`
that vanish on the range of `δ`.  If `U` consists of the differentials with such residues, then the
products of the nonzero weights on `U` and `V` together are those on the differentials without
residues, on `W` and on the kernel of `δ`. -/
theorem movingDet_mul_of_residues {f : Module.End K V} {g : Module.End K W} {φ : Module.End K F}
    (hf : Disjoint (ker f) (range f)) (hg : Disjoint (ker g) (range g))
    (hφ : Disjoint (ker φ) (range φ)) {δ : V →ₗ[K] W} (hδ : ∀ x, δ (f x) = g (δ x))
    {ρ : F →ₗ[K] Module.Dual K W} (hρ : ∀ x, ρ (φ x) = g.dualMap (ρ x))
    (hr : (range δ).dualAnnihilator ≤ range ρ) {U : Submodule K F}
    (hU : ∀ x, x ∈ U ↔ ∀ v, ρ x (δ v) = 0) (hk : ker δ ≤ (ker δ).comap f)
    (hk' : ker ρ ≤ (ker ρ).comap φ) (hU' : U ≤ U.comap φ) :
    movingDet (φ.restrict hU') * movingDet f =
      movingDet (φ.restrict hk') * (movingDet g * movingDet (f.restrict hk)) := by
  have hU (x) : x ∈ U ↔ ρ x ∈ (range δ).dualAnnihilator := by
    rw [hU, mem_dualAnnihilator]
    exact ⟨fun h => by rintro _ ⟨v, rfl⟩; exact h v, fun h v => h _ ⟨v, rfl⟩⟩
  have hψ : Disjoint (ker (φ.restrict hU')) (range (φ.restrict hU')) :=
    disjoint_def.2 fun x hx hx' => by
      obtain ⟨y, rfl⟩ := hx'
      exact Subtype.ext (disjoint_def.1 hφ _ (congrArg Subtype.val hx) ⟨y, rfl⟩)
  have hg' : range δ ≤ (range δ).comap g := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, hδ x⟩
  let ρ' : U →ₗ[K] (range δ).dualAnnihilator := ρ.restrict fun x => (hU x).1
  let r : U →ₗ[K] Module.Dual K (W ⧸ range δ) :=
    (range δ).dualQuotEquivDualAnnihilator.symm.toLinearMap ∘ₗ ρ'
  have hrρ (x : U) : r x = 0 ↔ ρ x = 0 :=
    ((range δ).dualQuotEquivDualAnnihilator.symm.map_eq_zero_iff (x := ρ' x)).trans Subtype.ext_iff
  have hrs : Function.Surjective r := (range δ).dualQuotEquivDualAnnihilator.symm.surjective.comp
    fun ⟨y, hy⟩ => by
      obtain ⟨x, rfl⟩ := hr hy
      exact ⟨⟨x, (hU x).2 hy⟩, rfl⟩
  have hrφ (x : U) : r (φ.restrict hU' x) = ((range δ).mapQ (range δ) g hg').dualMap (r x) := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨y, rfl⟩ := (range δ).mkQ_surjective y
    exact congr($(hρ x) y)
  have hrk : ker r ≤ (ker r).comap (φ.restrict hU') := fun x hx =>
    (hrφ x).trans (by rw [mem_ker.1 hx, map_zero])
  have h1 : movingDet ((φ.restrict hU').restrict hrk) = movingDet (φ.restrict hk') :=
    movingDet_congr (.ofBijective (((Submodule.subtype _ ∘ₗ (ker r).subtype).codRestrict
      (ker ρ) fun x => (hrρ x.1).1 x.2)) ⟨fun x y h => Subtype.ext (Subtype.ext congr(($h).1)),
        fun x => ⟨⟨⟨x.1, (hU _).2 (by rw [mem_ker.1 x.2]; exact zero_mem _)⟩,
          (hrρ _).2 x.2⟩, rfl⟩⟩) fun x => rfl
  rw [movingDet_eq_mul_of_surjective hψ hrs hrφ hrk, h1, movingDet_dualMap, mul_assoc,
    mul_comm (movingDet (mapQ ..)), movingDet_mul_movingDet_coker hf hg hδ hk hg']

/-- The same for the dual of the space of differentials, if `b` is a basis of eigenvectors for the
differentials without residues. -/
theorem movingDet_neg_dualMap_mul_of_residues [DecidableEq K] {f : Module.End K V}
    {g : Module.End K W} {φ : Module.End K F} (hf : Disjoint (ker f) (range f))
    (hg : Disjoint (ker g) (range g)) (hφ : Disjoint (ker φ) (range φ)) {δ : V →ₗ[K] W}
    (hδ : ∀ x, δ (f x) = g (δ x)) {ρ : F →ₗ[K] Module.Dual K W}
    (hρ : ∀ x, ρ (-φ x) = g.dualMap (ρ x)) (hr : (range δ).dualAnnihilator ≤ range ρ)
    {U : Submodule K F} (hU : ∀ x, x ∈ U ↔ ∀ v, ρ x (δ v) = 0) (hk : ker δ ≤ (ker δ).comap f)
    (hU' : U ≤ U.comap φ) {T ι : Type*} [AddCommGroup T] [Module K T] {j : T →ₗ[K] F}
    (hj : Function.Injective j) (hjρ : range j = ker ρ) [Fintype ι] (b : Module.Basis ι K T)
    {w : ι → K} (hb : ∀ i, φ (j (b i)) = -w i • j (b i)) :
    movingDet (-(φ.restrict hU').dualMap) * movingDet f =
      (∏ i with w i ≠ 0, w i) * (movingDet g * movingDet (f.restrict hk)) := by
  have hk' : ker ρ ≤ (ker ρ).comap (-φ) := fun x hx => by
    rw [mem_comap, mem_ker, LinearMap.neg_apply, hρ, mem_ker.1 hx, map_zero]
  have h1 := movingDet_eq_prod (b.map ((LinearEquiv.ofInjective j hj).trans (.ofEq _ _ hjρ)))
    ((-φ).restrict hk') w fun i => Subtype.ext <| (congrArg Neg.neg (hb i)).trans <| by
      rw [neg_smul, neg_neg]
      rfl
  rw [← h1, ← movingDet_mul_of_residues hf hg (by rwa [LinearMap.ker_neg, LinearMap.range_neg]) hδ
    hρ hr hU hk hk' (hU'.trans fun x hx => U.neg_mem hx), ← movingDet_dualMap (restrict (-φ) _)]
  exact congrArg (movingDet · * _)
    (LinearMap.ext fun ξ => LinearMap.ext fun x => (map_neg ξ _).symm)

end FurtherNotions.EdgeWeights
