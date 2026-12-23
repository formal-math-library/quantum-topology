import Canon.Lemmas.GeometricCanonicalBasis.SequenceSmooth
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible

/-!
# Exact sequences of representations with given ends

Let `E'` be the scheme of the exact sequences `0 → W → V → T → 0` of representations of a quiver. It
is the image of an open part of an affine space over the pairs of a representation `T` and a
representation `W`: the coordinates are an invertible matrix, whose columns are bases of `W` and of
a complement, and the corner of the representation on `V` that the ends leave free. So the morphism
from `E'` to these pairs has irreducible fibres.

## Main results

* `geometricallyIrreducible_ends`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry Limits

/-- If `X` is geometrically irreducible over `S` and maps onto `Y`, then `Y` is geometrically
irreducible over `S`. -/
theorem AlgebraicGeometry.geometricallyIrreducible_of_surjective {X Y S : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ S) [Surjective f] [GeometricallyIrreducible (f ≫ g)] : GeometricallyIrreducible g := by
  refine ⟨fun K _ y Z fst snd h => ?_⟩
  have := GeometricallyIrreducible.geometrically_irreducibleSpace (f := f ≫ g) y _ _
    ((IsPullback.of_hasPullback f fst).paste_vert h)
  exact Function.Surjective.irreducibleSpace (pullback.snd f fst).continuous
    (pullback.snd f fst).surjective

namespace ComparisonTheorems.GeometricCanonicalBasis

section Matrices

variable {R t w n : Type*} [CommRing R] [Fintype t] [Fintype w] [Fintype n] [DecidableEq t]
  [DecidableEq w] [DecidableEq n]

/-- The columns of an invertible matrix, divided in two blocks, give a split exact sequence. -/
theorem isSplitting_of_mul_eq_one (σ : t ⊕ w ≃ n) {g g' : Matrix n n R} (h : g' * g = 1) :
    IsSplitting (g.submatrix id (σ ∘ .inr)) (g'.submatrix (σ ∘ .inl) id)
      (g'.submatrix (σ ∘ .inr) id) (g.submatrix id (σ ∘ .inl)) where
  retraction_mul := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, h]
    exact Matrix.submatrix_one _ (σ.injective.comp Sum.inr_injective)
  mul_section := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, h]
    exact Matrix.submatrix_one _ (σ.injective.comp Sum.inl_injective)
  add := by
    rw [add_comm]
    exact (mul_eq_add_of_equiv σ g g').symm.trans (mul_eq_one_comm.1 h)

/-- Every split exact sequence comes from an invertible matrix. -/
theorem IsSplitting.exists_mul_eq_one {A : Matrix n w R} {B : Matrix t n R} {L : Matrix w n R}
    {C : Matrix n t R} (h : IsSplitting A B L C) (σ : t ⊕ w ≃ n) : ∃ g g' : Matrix n n R,
      g' * g = 1 ∧ g.submatrix id (σ ∘ .inr) = A ∧ g'.submatrix (σ ∘ .inl) id = B ∧
        g'.submatrix (σ ∘ .inr) id = L ∧ g.submatrix id (σ ∘ .inl) = C := by
  refine ⟨(Matrix.fromCols C A).submatrix id σ.symm, (Matrix.fromRows B L).submatrix σ.symm id,
    mul_eq_one_comm.1 ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.submatrix_mul_equiv, Matrix.fromCols_mul_fromRows, add_comm, h.add,
      Matrix.submatrix_id_id]
  all_goals ext; simp

end Matrices

/-- An exact sequence of trivial bundles over a scheme with one point splits. -/
theorem IsExactPair.exists_isSplitting_of_subsingleton {S : Scheme.{u}} [Subsingleton S]
    [Nonempty S] {t w n : Type*} [Fintype t] [Fintype w] [Fintype n] [DecidableEq t] [DecidableEq w]
    [DecidableEq n] {A : Matrix n w Γ(S, ⊤)} {B : Matrix t n Γ(S, ⊤)} (h : IsExactPair A B)
    (hn : Fintype.card n = Fintype.card t + Fintype.card w) : ∃ L C, IsSplitting A B L C := by
  let s : S := Classical.arbitrary S
  obtain ⟨U, hU, h⟩ := h.exists_opens_isSplitting hn s
  have e := S.presheaf.map_id (op ⊤)
  have hA : restrictMatrix A ⊤ = A := Matrix.ext fun i j => congrArg (· (A i j)) e
  have hB : restrictMatrix B ⊤ = B := Matrix.ext fun i j => congrArg (· (B i j)) e
  have := h ⊤ fun x _ => Subsingleton.elim s x ▸ hU
  rwa [hA, hB] at this

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {t w : I → ℕ}
  {Y : Scheme.{u}} {a : Y ⟶ repSpace out inn k t} {b : Y ⟶ repSpace out inn k w}

/-- The morphism from the scheme of the exact sequences `0 → W → V → T → 0` to the pairs of a
representation `T` and a representation `W` has irreducible fibres. -/
theorem geometricallyIrreducible_ends
    (h : IsPullback a b (repSpace out inn k t ↘ Spec (.of k)) (repSpace out inn k w ↘ Spec (.of k)))
    {p : sequenceScheme out inn k t w ⟶ Y} (ha : p ≫ a = quotMap out inn k t w)
    (hb : p ≫ b = subMap out inn k t w) : GeometricallyIrreducible p := by
  have := Fintype.ofFinite I
  let u := universalSequence out inn k t w
  let J : Type u := (Σ i, Fin ((t + w) i) × Fin ((t + w) i)) ⊕
    (Σ h, Fin (w (inn h)) × Fin (t (out h)))
  let π : 𝔸(J; Y) ⟶ Y := 𝔸(J; Y) ↘ Y
  let G (i : I) : Matrix (Fin ((t + w) i)) (Fin ((t + w) i)) Γ(𝔸(J; Y), ⊤) :=
    .of fun a b => AffineSpace.coord Y (.inl ⟨i, a, b⟩)
  let c (h : Ω) : Matrix (Fin (w (inn h))) (Fin (t (out h))) Γ(𝔸(J; Y), ⊤) :=
    .of fun a b => AffineSpace.coord Y (.inr ⟨h, a, b⟩)
  let D : Γ(𝔸(J; Y), ⊤) := ∏ i, (G i).det
  let U : 𝔸(J; Y).Opens := 𝔸(J; Y).basicOpen D
  let σ (i : I) : Fin (t i) ⊕ Fin (w i) ≃ Fin ((t + w) i) := finSumFinEquiv
  have hD {R : Type u} [CommRing R] (φ : Γ(𝔸(J; Y), ⊤) →+* R) :
      IsUnit (φ D) ↔ ∀ i, IsUnit ((G i).map φ) := by
    simp only [D, map_prod, IsUnit.prod_iff, Finset.mem_univ, true_implies,
      Matrix.isUnit_iff_isUnit_det]
    exact forall_congr' fun i => by rw [RingHom.map_det]; rfl
  -- a morphism to `U` is given by invertible matrices and free corners
  have lift {T : Scheme.{u}} (y : T ⟶ Y)
      (g : ∀ i, Matrix (Fin ((t + w) i)) (Fin ((t + w) i)) Γ(T, ⊤)) (hg : ∀ i, IsUnit (g i))
      (d : ∀ h, Matrix (Fin (w (inn h))) (Fin (t (out h))) Γ(T, ⊤)) : ∃ l : T ⟶ U,
        l ≫ U.ι ≫ π = y ∧ (∀ i, ((G i).map U.ι.appTop).map l.appTop = g i) ∧
          ∀ h, ((c h).map U.ι.appTop).map l.appTop = d h := by
    let v : J → Γ(T, ⊤) := Sum.elim (fun r => g r.1 r.2.1 r.2.2) fun r => d r.1 r.2.1 r.2.2
    let x := AffineSpace.homOfVector y v
    have hG (i) : (G i).map x.appTop = g i :=
      Matrix.ext fun _ _ => AffineSpace.homOfVector_appTop_coord y v _
    have hc (h) : (c h).map x.appTop = d h :=
      Matrix.ext fun _ _ => AffineSpace.homOfVector_appTop_coord y v _
    have hx (s : T) : x s ∈ U := by
      rw [← Scheme.Hom.mem_preimage, Scheme.preimage_basicOpen_top, Scheme.mem_basicOpen_top]
      refine IsUnit.map (T.presheaf.germ ⊤ s trivial).hom ?_
      exact (hD x.appTop.hom).2 fun i => (hG i).symm ▸ hg i
    obtain ⟨l, hl⟩ : ∃ l : T ⟶ U, l ≫ U.ι = x := ⟨_, IsOpenImmersion.lift_fac U.ι x (by
      rintro _ ⟨s, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact hx s)⟩
    refine ⟨l, ?_, fun i => ?_, fun h => ?_⟩
    · rw [← Category.assoc, hl]
      exact AffineSpace.homOfVector_over y v
    · rw [← hG, ← hl]
      rfl
    · rw [← hc, ← hl]
      rfl
  -- the exact sequence over `U`
  have hU (i : I) : IsUnit ((G i).map U.ι.appTop) :=
    (hD U.ι.appTop.hom).1 (isUnit_appTop_of_forall_mem_basicOpen U.ι fun s => s.2) i
  choose G' hG' using fun i => (hU i).exists_left_inv
  obtain ⟨q, hquot, hsub, hinc, hproj, hq⟩ := exists_repSequence (y := (U.ι ≫ π) ≫ a)
    (z := (U.ι ≫ π) ≫ b) (by simp only [Category.assoc, h.w])
    (fun i => isSplitting_of_mul_eq_one (σ i) (hG' i)) fun h => (c h).map U.ι.appTop
  obtain ⟨f, rfl⟩ := (pullback_universalSequence_bijective _).2 q
  have hfp : f ≫ p = U.ι ≫ π := h.hom_ext
    ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) ha).trans hquot))
    ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) hb).trans hsub))
  have : Surjective f := by
    refine ⟨fun s => ?_⟩
    let x := (sequenceScheme out inn k t w).fromSpecResidueField s
    choose L C hs using fun i =>
      ((u.pullback x).isExactPair i).exists_isSplitting_of_subsingleton (by simp)
    choose g g' hg hA hB hL hC using fun i => (hs i).exists_mul_eq_one (σ i)
    obtain ⟨l, hl, hl₁, hl₂⟩ := lift (x ≫ p) g (fun i => .of_mul_eq_one_right _ (hg i))
      fun h => L (inn h) * pointMatrix (u.pullback x).mid h * C (out h)
    have hl₁' (i) : (G' i).map l.appTop = g' i := by
      have h₁ := congrArg (fun M : Matrix _ _ _ => M.map l.appTop) (hG' i)
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), hl₁] at h₁
      exact left_inv_eq_right_inv h₁ (mul_eq_one_comm.1 (hg i))
    have hx : l ≫ f = x := by
      refine (pullback_universalSequence_bijective _).1 (Eq.symm ?_)
      change u.pullback x = u.pullback (l ≫ f)
      rw [RepSequence.pullback_comp]
      refine RepSequence.ext_of_isSplitting hs ?_ ?_ ?_ ?_ fun h => ?_
      · rw [RepSequence.pullback_quot _ (u.pullback f), hquot, ← Category.assoc, hl,
          Category.assoc, ha]
        rfl
      · rw [RepSequence.pullback_sub _ (u.pullback f), hsub, ← Category.assoc, hl,
          Category.assoc, hb]
        rfl
      · refine funext fun i => (hA i).symm.trans ?_
        rw [← hl₁, RepSequence.pullback_inc _ (u.pullback f), hinc]
        rfl
      · refine funext fun i => (hB i).symm.trans ?_
        rw [← hl₁', RepSequence.pullback_proj _ (u.pullback f), hproj]
        rfl
      · rw [← hl₂, ← hL, ← hC, ← hl₁', ← hl₁, RepSequence.pullback_mid _ (u.pullback f),
          pointMatrix_comp]
        have := congrArg (fun M : Matrix _ _ _ => M.map l.appTop) (hq h)
        simp only [Matrix.map_mul] at this
        exact this.symm
    exact ⟨l default, by rw [← Scheme.Hom.comp_apply, hx, Scheme.fromSpecResidueField_apply]⟩
  have : Surjective (U.ι ≫ π) := by
    obtain ⟨l, hl, -⟩ := lift (𝟙 Y) (fun _ => 1) (fun _ => isUnit_one) fun _ => 0
    exact ⟨fun y => ⟨l y, by rw [← Scheme.Hom.comp_apply, hl]; rfl⟩⟩
  have : GeometricallyIrreducible (f ≫ p) := hfp ▸ inferInstance
  exact geometricallyIrreducible_of_surjective f p

end ComparisonTheorems.GeometricCanonicalBasis
