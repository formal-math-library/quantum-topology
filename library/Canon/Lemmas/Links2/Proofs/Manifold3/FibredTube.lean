/-
Fibred solid tori in Seifert fibred spaces: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.TubeOfFibred
import Canon.Lemmas.NormalSurfaces.TorusFamily.FibreLoop
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.DomainImage

/-!
# Fibred solid tori in a Seifert fibred space

The proofs use the structure `NormalSurfaces.TorusFamily.FibreModel S`: a union of fibres of the
Seifert fibration `S` with coordinates in the solid torus `D² × S¹` in which the fibres are those
of type `(p, q)`, where `q ≠ 0` may be negative.  The official structure
`Manifold3.SeifertFibration.FibredTube S` has the inverse coordinates as its parametrisation, its
second invariant `α` is positive, and it asks for a neighbourhood of the core.  By invariance of
domain every `FibreModel` is a neighbourhood of its core.  So a `FibreModel` is the same as a
`FibredTube` together with a sign, by which both invariants are multiplied.

## Main results

* `Published2.Links.Manifold3.fibreModelEquiv`: the bijection.
* `Published2.Links.Manifold3.fibreModelEquiv_apply`: it keeps the coordinates, and the invariants
  up to the sign.
-/

open Set Topology NormalSurfaces.TorusFamily
open _root_.Manifold3 (SeifertFibration fibredSolidTorus solidTorusAct fibredSolidTorus_rel_iff)
open _root_.Manifold3.SeifertFibration (FibredTube)

noncomputable section

namespace Published2.Links.Manifold3

/-- A common sign of the two invariants does not change the fibred solid torus. -/
theorem fibredSolidTorus_units_mul (s : ℤˣ) (p q : ℤ) :
    fibredSolidTorus (s * p) (s * q) = fibredSolidTorus p q := by
  have key (p q : ℤ) : fibredSolidTorus p q ≤ fibredSolidTorus (-p) (-q) := by
    rintro x y ⟨θ, h₁, h₂⟩
    exact ⟨θ⁻¹, by simpa using h₁, by simpa using h₂⟩
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · simp only [Units.val_neg, Units.val_one, neg_mul, one_mul]
    exact le_antisymm (by simpa using key (-p) (-q)) (key p q)

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- A fibred solid torus of the proofs is determined by its invariants and the parametrisation
inverse to its coordinates. -/
theorem fibreModel_ext {K K' : FibreModel S} (hp : K.p = K'.p) (hq : K.q = K'.q)
    (h : ∀ x, (K.coord.symm x : M) = K'.coord.symm x) : K = K' := by
  obtain ⟨C, p, q, e, h₁, h₂, h₃, h₄⟩ := K
  obtain ⟨C', p', q', e', h₁', h₂', h₃', h₄'⟩ := K'
  obtain rfl : p = p' := hp
  obtain rfl : q = q' := hq
  obtain rfl : C = C' := by
    ext x
    constructor
    · intro hx
      have hx' := h (e ⟨x, hx⟩)
      simp only [e.symm_apply_apply] at hx'
      exact hx' ▸ (e'.symm _).2
    · intro hx
      have hx' := h (e' ⟨x, hx⟩)
      simp only [e'.symm_apply_apply] at hx'
      exact hx' ▸ (e.symm _).2
  obtain rfl : e = e' := by
    rw [← e.symm_symm, ← e'.symm_symm]
    exact congrArg Homeomorph.symm (Homeomorph.ext fun x => Subtype.ext (h x))
  rfl

/-- By invariance of domain a fibred solid torus of the proofs is a neighbourhood of its core. -/
theorem carrier_mem_nhdsSet_core (K : FibreModel S) :
    K.carrier ∈ 𝓝ˢ ((fun x => (K.coord.symm x : M)) '' {x | (x.1 : ℂ) = 0}) := by
  obtain ⟨_, _, _, _, -⟩ := S.isOrientableManifold
  have hM : TopManifold.IsTopologicalManifold 3 M := .of_chartedSpace
  have hd := _root_.Manifold3.isOpenEmbedding_discMap (0 : ℂ) one_pos
  let g : ℂ × Circle → M := fun a => K.coord.symm (FibredTube.discCoord a)
  have hg : Continuous g := continuous_subtype_val.comp (K.coord.symm.continuous.comp
    (((hd.continuous.comp continuous_fst).subtype_mk _).prodMk continuous_snd))
  have hgi : Function.Injective g := fun a b hab => by
    have h' := K.coord.symm.injective (Subtype.ext hab)
    exact Prod.ext
      (hd.injective (congrArg (fun b : Metric.closedBall (0 : ℂ) 1 × Circle => (b.1 : ℂ)) h'))
      (congrArg (fun b : Metric.closedBall (0 : ℂ) 1 × Circle => b.2) h')
  refine mem_nhdsSet_iff_forall.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨φ, hφ⟩ := TopManifold.exists_chart_prod (y := (0 : ℂ))
    ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, trivial⟩
    (TopManifold.exists_chart_circle x.2)
  obtain ⟨ho, -⟩ := TopManifold.isOpen_image_and_exists_chart_of_injOn hM φ.open_target
    (f := g ∘ φ.symm) (hg.comp_continuousOn φ.continuousOn_symm)
    fun u hu v hv huv => φ.symm.injOn hu hv (hgi huv)
  refine Filter.mem_of_superset (ho.mem_nhds ⟨φ (0, x.2), φ.map_source hφ, ?_⟩) ?_
  · show g (φ.symm (φ (0, x.2))) = K.coord.symm x
    rw [φ.left_inv hφ]
    exact congrArg (fun y => (K.coord.symm y : M)) (Prod.ext (Subtype.ext
      ((_root_.Manifold3.discMap_zero 0 1).trans hx.symm)) rfl)
  · rintro _ ⟨u, -, rfl⟩
    exact (K.coord.symm _).2

/-- The sign of the second invariant of a fibred solid torus of the proofs. -/
def fibreSign (K : FibreModel S) : ℤˣ := if 0 < K.q then 1 else -1

/-- The second invariant is its absolute value with the sign. -/
theorem fibreSign_mul_natAbs (K : FibreModel S) : (fibreSign K : ℤ) * K.q.natAbs = K.q := by
  have := K.q_ne_zero
  rw [fibreSign]
  split_ifs with h
  · simp only [Units.val_one]
    omega
  · simp only [Units.val_neg, Units.val_one]
    omega

/-- A fibred solid torus of the proofs as an official one: the parametrisation is inverse to the
coordinates, and the invariants are multiplied by the sign of the second. -/
def toFibredTube (K : FibreModel S) : S.FibredTube where
  toFun x := K.coord.symm x
  p := fibreSign K * K.p
  α := K.q.natAbs
  isClosedEmbedding := by
    have := S.isOrientableManifold.t2Space
    exact (continuous_subtype_val.comp K.coord.symm.continuous).isClosedEmbedding
      (Subtype.val_injective.comp K.coord.symm.injective)
  isCoprime := by
    have h := fibreSign_mul_natAbs K
    have hs : (fibreSign K : ℤ) * fibreSign K = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    have hq : (K.q.natAbs : ℤ) = fibreSign K * K.q := by
      rw [← one_mul (K.q.natAbs : ℤ), ← hs, mul_assoc, h]
    rw [hq]
    exact (isCoprime_mul_unit_left (fibreSign K).isUnit _ _).2 K.isCoprime
  α_pos := Int.natAbs_pos.2 K.q_ne_zero
  comap_fibres := by
    rw [← fibredSolidTorus_units_mul (fibreSign K), ← mul_assoc, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_mul, fibreSign_mul_natAbs]
    refine Setoid.ext fun x y => ?_
    rw [Setoid.comap_rel]
    refine (K.rel_iff _ _).trans ?_
    simp only [K.coord.apply_symm_apply]
    exact fibredSolidTorus_rel_iff.symm
  mem_range_of_rel := by
    rintro _ y h ⟨x, rfl⟩
    exact ⟨K.coord ⟨y, K.saturated _ (K.coord.symm x).2 y h⟩, by simp⟩
  range_mem_nhdsSet := by
    convert carrier_mem_nhdsSet_core K using 1
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ (K.coord.symm y).2, fun hx => ⟨K.coord ⟨x, hx⟩, by simp⟩⟩

/-- An official fibred solid torus with a sign as one of the proofs. -/
def ofFibredTube (V : S.FibredTube) (s : ℤˣ) : FibreModel S where
  carrier := range V.toFun
  p := s * V.p
  q := s * V.α
  coord := V.isClosedEmbedding.isEmbedding.toHomeomorph.symm
  isCoprime := (isCoprime_mul_unit_left s.isUnit _ _).2 V.isCoprime
  q_ne_zero := mul_ne_zero s.ne_zero (Int.natCast_ne_zero.2 V.α_pos.ne')
  saturated a ha b h := V.mem_range_of_rel a b h ha
  rel_iff a b := by
    obtain ⟨x, rfl⟩ := V.isClosedEmbedding.isEmbedding.toHomeomorph.surjective a
    obtain ⟨y, rfl⟩ := V.isClosedEmbedding.isEmbedding.toHomeomorph.surjective b
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, ← fibredSolidTorus_rel_iff,
      fibredSolidTorus_units_mul, ← V.comap_fibres]
    rfl

/-- **The two notions of a fibred solid torus agree up to a sign**: the fibred solid tori
`NormalSurfaces.TorusFamily.FibreModel S` of the proofs correspond to the official fibred solid tori
`Manifold3.SeifertFibration.FibredTube S` with a sign. -/
def fibreModelEquiv (S : SeifertFibration M) : FibreModel S ≃ S.FibredTube × ℤˣ where
  toFun K := (toFibredTube K, fibreSign K)
  invFun V := ofFibredTube V.1 V.2
  left_inv K := fibreModel_ext
    (by
      show (fibreSign K : ℤ) * (fibreSign K * K.p) = K.p
      rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul])
    (fibreSign_mul_natAbs K) fun x => rfl
  right_inv := by
    rintro ⟨V, s⟩
    have hs : fibreSign (ofFibredTube V s) = s := by
      have := V.α_pos
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp [fibreSign, ofFibredTube, this]
    refine Prod.ext ?_ hs
    obtain ⟨f, p, α, h₁, h₂, h₃, h₄, h₅, h₆⟩ := V
    simp only [toFibredTube, hs]
    congr 1
    · show (s : ℤ) * (s * p) = p
      rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
    · simp [ofFibredTube, Int.natAbs_mul]

/-- The bijection keeps the coordinates, and the invariants up to the sign. -/
theorem fibreModelEquiv_apply (K : FibreModel S) :
    (∀ x, (fibreModelEquiv S K).1.toFun x = K.coord.symm x) ∧
      K.p = (fibreModelEquiv S K).2 * (fibreModelEquiv S K).1.p ∧
      K.q = (fibreModelEquiv S K).2 * (fibreModelEquiv S K).1.α :=
  ⟨fun _ => rfl, congrArg FibreModel.p ((fibreModelEquiv S).symm_apply_apply K).symm,
    (fibreSign_mul_natAbs K).symm⟩

end Published2.Links.Manifold3
