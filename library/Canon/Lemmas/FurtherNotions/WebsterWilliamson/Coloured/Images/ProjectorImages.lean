import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.BlockProjectors
import Canon.Lemmas.StatementNotions.EtaleCohomology.AffineSpace

/-!
# Projectors with given images

A projector is determined by its image and its kernel. The projectors with a given image form an
affine space. So the functions on it have the same cohomology as the base.

## Main results

* `WebsterWilliamson.BlockProjector.mul_eq`: the images of projectors with the same ranks are equal,
  if one contains the other.
* `WebsterWilliamson.BlockProjector.isTorsionEquiv_of_existsUnique`: the cohomology of the variety
  of the projectors with given images.
-/

universe u v

open Matrix Polynomial StatementNotions.EtaleCohomology

noncomputable section

/-- If a homomorphism has a left inverse, and its composite with another one is an equivalence of
torsion cohomology, then so is the other one. -/
theorem StatementNotions.EtaleCohomology.FlasqueComplex.IsTorsionEquiv.of_comp_eq_id {k : Type u}
    [CommRing k] {J : FlasqueComplex.{u, v} k} {N : ℕ} {R S T : Type u} [CommRing R] [CommRing S]
    [CommRing T] [Algebra k R] [Algebra k S] [Algebra k T] {f : R →ₐ[k] S} {g : S →ₐ[k] T}
    {g' : T →ₐ[k] S} (h : g'.comp g = .id k S) (hf : J.IsTorsionEquiv N (g.comp f)) :
    J.IsTorsionEquiv N f where
  injective n x hNx hx h' := hf.injective n x hNx hx (by rw [J.map_comp]; exact h'.map g)
  surjective n y hNy hy := by
    obtain ⟨x, hNx, hx, hxy⟩ := hf.surjective n (J.map n g y) (by rw [← map_nsmul, hNy, map_zero])
      (by rw [J.d_map, hy, map_zero])
    refine ⟨x, hNx, hx, ?_⟩
    have h' := hxy.map g'
    rwa [map_sub, ← J.map_comp, ← J.map_comp, ← AlgHom.comp_assoc, h, AlgHom.id_comp,
      J.map_id] at h'

namespace WebsterWilliamson

variable {N : ℕ}

theorem coordinateProjector_empty (A : Type*) [CommRing A] :
    coordinateProjector (∅ : Set (Fin N)) A = 0 := by
  rw [coordinateProjector, Set.indicator_empty]
  exact diagonal_zero

/-- If the image of a projector contains that of another one with the same rank, then the images are
equal. -/
theorem mul_eq_of_charpoly_eq {n A : Type*} [Fintype n] [DecidableEq n] [CommRing A]
    {p e : Matrix n n A} (hp : p * p = p) (he : e * e = e) (h : p * e = e)
    (hc : p.charpoly = e.charpoly) : e * p = p := by
  have h₁ : e * p * (p - e * p) = 0 := by
    rw [mul_sub, mul_assoc, hp, mul_assoc, ← mul_assoc p, h, ← mul_assoc, he, sub_self]
  have h₂ : (e * p).charmatrix * (p - e * p).charmatrix =
      (0 : Matrix n n A).charmatrix * p.charmatrix := matPolyEquiv.injective <| by
    rw [map_mul, map_mul]
    simp only [matPolyEquiv_charmatrix]
    rw [sub_mul, mul_sub, mul_sub, ← C_mul, h₁, C_0, sub_zero, sub_zero, ← X_mul_C (e * p), sub_sub,
      ← mul_add, ← C_add, sub_add_cancel, mul_sub]
  have h₃ : (e * p).charpoly * (p - e * p).charpoly = (0 : Matrix n n A).charpoly * p.charpoly := by
    rw [charpoly, charpoly, ← det_mul, h₂, det_mul, charpoly, charpoly]
  rw [charpoly_mul_comm, h, ← hc, mul_comm] at h₃
  have h₄ := aeval_self_charpoly (p - e * p)
  rw [p.charpoly_monic.isRegular.right h₃, charpoly_zero, map_pow, aeval_X] at h₄
  have h₅ : IsIdempotentElem (p - e * p) := by
    rw [IsIdempotentElem, sub_mul, h₁, sub_zero, mul_sub, hp, ← mul_assoc, h]
  exact (sub_eq_zero.1 ((h₅.pow_succ_eq _).symm.trans (by rw [pow_succ, h₄, zero_mul]))).symm

namespace BlockProjector

section

variable {b : Fin N → Fin N} {D : Set (Fin N)} {A : Type*} [CommRing A]

theorem mul_mul_coordinateProjector (p : BlockProjector b D A) (M : Matrix (Fin N) (Fin N) A)
    (c : Fin N) : M * coordinateProjector (b ⁻¹' {c}) A *
      (p.matrix * coordinateProjector (b ⁻¹' {c}) A) =
        M * p.matrix * coordinateProjector (b ⁻¹' {c}) A := by
  rw [mul_assoc, ← mul_assoc (coordinateProjector _ _),
    ← commute_coordinateProjector p.apply_eq_zero, mul_assoc p.matrix, coordinateProjector_mul,
    Set.inter_self, mul_assoc]

/-- If the image of a projector contains that of another one with the same ranks, then the images
are equal. -/
theorem mul_eq {p e : BlockProjector b D A} (h : p.matrix * e.matrix = e.matrix) :
    e.matrix * p.matrix = p.matrix := by
  ext i j
  have key := mul_eq_of_charpoly_eq (p := p.matrix * coordinateProjector (b ⁻¹' {b j}) A)
    (e := e.matrix * coordinateProjector (b ⁻¹' {b j}) A)
      (by rw [mul_mul_coordinateProjector, p.mul_self])
        (by rw [mul_mul_coordinateProjector, e.mul_self]) (by rw [mul_mul_coordinateProjector, h])
          ((p.charpoly_eq _).trans (e.charpoly_eq _).symm)
  rw [mul_mul_coordinateProjector] at key
  simpa [coordinateProjector, mul_diagonal] using congr($key i j)

/-- The entries of a projector in a block where it has rank zero. -/
theorem matrix_apply_eq_zero (p : BlockProjector b D A) {i j : Fin N} (h : ∀ q ∈ D, b q ≠ b j) :
    p.matrix i j = 0 := by
  have h' : D ∩ b ⁻¹' {b j} = ∅ := Set.eq_empty_of_forall_notMem fun q hq ↦ h q hq.1 hq.2
  have key := mul_eq_of_charpoly_eq (p := p.matrix * coordinateProjector (b ⁻¹' {b j}) A) (e := 0)
    (by rw [mul_mul_coordinateProjector, p.mul_self]) (zero_mul _) (mul_zero _)
      (by rw [p.charpoly_eq, h', coordinateProjector_empty])
  rw [zero_mul] at key
  simpa [coordinateProjector, mul_diagonal] using congr($key.symm i j)

/-- A projector with the same image as another one. -/
@[simps]
def ofImage (e : BlockProjector b D A) (p : Matrix (Fin N) (Fin N) A)
    (hp : ∀ i j, b i ≠ b j → p i j = 0) (h : e.matrix * p = p) (h' : p * e.matrix = e.matrix) :
    BlockProjector b D A where
  matrix := p
  mul_self := by
    nth_rw 2 [← h]
    rw [← mul_assoc, h', h]
  apply_eq_zero := hp
  charpoly_eq c := by
    rw [← e.charpoly_eq, ← h, mul_assoc, charpoly_mul_comm, mul_assoc,
      ← commute_coordinateProjector e.apply_eq_zero, ← mul_assoc, h']

/-- The image of a block diagonal matrix that has a left inverse on the span of some vectors is the
image of a projector. -/
theorem exists_forall_mul_eq_iff {u r : Matrix (Fin N) (Fin N) A}
    (hu : ∀ i j, b i ≠ b j → u i j = 0) (h : r * u = coordinateProjector D A)
    (h' : u * coordinateProjector D A = u) : ∃ e : BlockProjector b D A,
      ∀ {B : Type*} [CommRing B] (f : A →+* B) (p : Matrix (Fin N) (Fin N) B),
        p * (e.map f).matrix = (e.map f).matrix ↔ p * u.map f = u.map f := by
  let s : Matrix (Fin N) (Fin N) A := .of fun i j ↦ if b i = b j then r i j else 0
  have hs (i j) (hij : b i ≠ b j) : s i j = 0 := if_neg hij
  have h₁ : s * u = coordinateProjector D A := by
    ext i j
    by_cases hij : b i = b j
    · rw [← h, mul_apply, mul_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hq : b i = b q
      · exact congrArg (· * _) (if_pos hq)
      · rw [hu q j fun h ↦ hq (hij.trans h.symm), mul_zero, mul_zero]
    · rw [mul_apply_eq_zero hs hu i j hij]
      exact (diagonal_apply_ne _ fun h ↦ hij (congrArg b h)).symm
  refine ⟨⟨u * s, ?_, mul_apply_eq_zero hu hs, fun c ↦ ?_⟩, fun f p ↦ ?_⟩
  · rw [mul_assoc, ← mul_assoc s, h₁, ← mul_assoc, h']
  · rw [mul_assoc, charpoly_mul_comm, mul_assoc, ← commute_coordinateProjector hu, ← mul_assoc, h₁,
      coordinateProjector_mul]
  · have h₂ : (u * s).map f = u.map f * s.map f := Matrix.map_mul
    have h₃ : (u * s).map f * u.map f = u.map f := by
      rw [← Matrix.map_mul, mul_assoc, h₁, h']
    change p * (u * s).map f = (u * s).map f ↔ _
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← h₃, ← mul_assoc, h]
    · rw [h₂, ← mul_assoc, h]

end

section Image

variable {E : Type} {b : E → Fin N → Fin N} {D : E → Set (Fin N)} {k : Type} [CommRing k]
  (J : UnitsResolution.{0, 0} k) {F : Type} [Field F] [IsAlgClosed F] [Algebra k F] {n : ℕ}
  {B R : Type} [CommRing B] [Algebra k B] [CommRing R] [Algebra k R] [Algebra B R]
  [IsScalarTower k B R] {e : ∀ x, BlockProjector (b x) (D x) B}
  {p : ∀ x, BlockProjector (b x) (D x) R}

/-- The variety of the projectors with given images has the same cohomology as the base. -/
theorem isTorsionEquiv_of_existsUnique [Finite E] [Algebra F B] [IsScalarTower k F B]
    (hn : (n : F) ≠ 0) (hp : ∀ x, (p x).matrix * ((e x).map (algebraMap B R)).matrix =
      ((e x).map (algebraMap B R)).matrix)
    (h : ∀ (C : Type) [CommRing C] [Algebra B C] (q : ∀ x, BlockProjector (b x) (D x) C),
      (∀ x, (q x).matrix * ((e x).map (algebraMap B C)).matrix =
        ((e x).map (algebraMap B C)).matrix) →
          ∃! f : R →ₐ[B] C, ∀ x, (p x).map f.toRingHom = q x) :
    J.IsTorsionEquiv n (IsScalarTower.toAlgHom k B R) := by
  let M := MvPolynomial (E × Fin N × Fin N) B
  let m (x : E) : Matrix (Fin N) (Fin N) M :=
    .of fun i j ↦ if b x i = b x j then MvPolynomial.X (x, i, j) else 0
  let e' (x : E) := (e x).map (algebraMap B M)
  have he (x) : (e' x).matrix * (e' x).matrix = (e' x).matrix := (e' x).mul_self
  have he' (x) : ((e' x).matrix + (e' x).matrix * m x * (1 - (e' x).matrix)) * (e' x).matrix =
      (e' x).matrix := by
    rw [add_mul, mul_assoc, sub_mul, one_mul, he, sub_self, mul_zero, add_zero]
  let q (x : E) : BlockProjector (b x) (D x) M := (e' x).ofImage
    ((e' x).matrix + (e' x).matrix * m x * (1 - (e' x).matrix)) (fun i j h ↦ by
      rw [Matrix.add_apply, (e' x).apply_eq_zero i j h, zero_add]
      refine mul_apply_eq_zero (mul_apply_eq_zero (e' x).apply_eq_zero fun i j h ↦ if_neg h)
        (fun i j h ↦ ?_) i j h
      rw [Matrix.sub_apply, (e' x).apply_eq_zero i j h, sub_zero, one_apply_ne]
      exact fun h' ↦ h (congrArg (b x) h')) (by rw [mul_add, ← mul_assoc, ← mul_assoc, he]) (he' x)
  obtain ⟨β, hβ, -⟩ := h M q he'
  let γ : M →ₐ[B] R := MvPolynomial.aeval fun i ↦ (p i.1).matrix i.2.1 i.2.2
  have hγ : γ.comp β = .id B R := (h R p hp).unique (fun x ↦ BlockProjector.ext ?_)
    fun x ↦ BlockProjector.ext (Matrix.map_id _)
  · refine .of_comp_eq_id (g := β.restrictScalars k) (g' := γ.restrictScalars k)
      (AlgHom.ext fun a ↦ congr($hγ a)) ?_
    convert J.isTorsionEquiv_mvPolynomial hn B (E × Fin N × Fin N)
    exact AlgHom.ext fun a ↦ β.commutes a
  · have h₁ : (e' x).matrix.map γ = ((e x).map (algebraMap B R)).matrix :=
      Matrix.ext fun i j ↦ γ.commutes _
    have h₂ : (m x).map γ = (p x).matrix := by
      ext i j
      by_cases h : b x i = b x j
      · exact (congrArg γ (if_pos h)).trans (MvPolynomial.aeval_X _ _)
      · exact (congrArg γ (if_neg h)).trans ((map_zero γ).trans ((p x).apply_eq_zero i j h).symm)
    calc
      _ = (q x).matrix.map γ := congr($(hβ x).matrix.map γ)
      _ = γ.toRingHom.mapMatrix (q x).matrix := rfl
      _ = _ := by
        change γ.toRingHom.mapMatrix ((e' x).matrix + (e' x).matrix * m x * (1 - (e' x).matrix)) = _
        rw [map_add, map_mul, map_mul, map_sub, map_one]
        change (e' x).matrix.map γ + (e' x).matrix.map γ * (m x).map γ *
          (1 - (e' x).matrix.map γ) = _
        rw [h₁, h₂, mul_eq (hp x), mul_sub, hp, mul_one, add_sub_cancel]

end Image

end BlockProjector

end WebsterWilliamson
