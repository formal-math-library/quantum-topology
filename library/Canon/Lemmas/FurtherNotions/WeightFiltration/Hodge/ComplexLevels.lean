/-
The cohomology of complexified cochains on the levels of a truncated semi-simplicial variety.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.Degeneration
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.Complexification
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.TypeOperator

/-!
# Complexified cochains on the levels

The cohomology of the double complex of complexified cochains on the levels of a truncated
semi-simplicial variety is the complexification of that of the real cochains.

## Main definitions

* `FurtherNotions.WeightFiltration.CochainFunctor.complexClass F X n`: the map from the
  complexification.

## Main results

* `FurtherNotions.WeightFiltration.CochainFunctor.complexClass_bijective`
* `FurtherNotions.WeightFiltration.CochainFunctor.complexClass_mem_vanishing_iff`
-/

open Module Module.Grassmannian

noncomputable section

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

universe u v w w'

/-- The inclusion of a real vector space in its complexification. -/
def Complexification.ofReal (M : Type u) [AddCommGroup M] [Module ℝ M] :
    M →ₛₗ[Complex.ofRealHom] Complexification M where
  toFun x := (x, 0)
  map_add' x y := Prod.ext rfl (add_zero 0).symm
  map_smul' r x := Prod.ext (by change r • x = r • x - (0 : ℝ) • (0 : M); simp)
    (by change (0 : M) = r • (0 : M) + (0 : ℝ) • x; simp)

/-- The parts of an element of the complexification. -/
theorem Complexification.ofReal_add {M : Type u} [AddCommGroup M] [Module ℝ M] (x y : M) :
    ofReal M x + Complex.I • ofReal M y = (x, y) :=
  Prod.ext (by change x + ((0 : ℝ) • y - (1 : ℝ) • (0 : M)) = x; simp)
    (by change (0 : M) + ((0 : ℝ) • (0 : M) + (1 : ℝ) • y) = y; simp)

/-- A real linear map to a complex vector space extends to the complexification. -/
def Complexification.lift {M : Type u} {E : Type v} [AddCommGroup M] [Module ℝ M] [AddCommGroup E]
    [Module ℂ E] (f : M →ₛₗ[Complex.ofRealHom] E) : Complexification M →ₗ[ℂ] E where
  toFun x := f x.1 + Complex.I • f x.2
  map_add' x y := by
    change f (x.1 + y.1) + Complex.I • f (x.2 + y.2) = _
    rw [map_add, map_add]
    module
  map_smul' z x := by
    change f (z.re • x.1 - z.im • x.2) + Complex.I • f (z.re • x.2 + z.im • x.1) =
      z • (f x.1 + Complex.I • f x.2)
    rw [map_sub, map_add]
    simp only [LinearMap.map_smulₛₗ, Complex.ofRealHom_eq_coe]
    conv_rhs => rw [← Complex.re_add_im z]
    match_scalars
    · ring
    · linear_combination (-(z.im : ℂ)) * Complex.I_mul_I

/-- An additive map that commutes with the face maps commutes with their alternating sum. -/
theorem CochainLevels.map_faceSum {k : Type u} {k' : Type v} [CommRing k] [CommRing k'] {m : ℕ}
    {K : CochainLevels.{u, w} k m} {L : CochainLevels.{v, w'} k' m} {p : ℕ} {hp : p + 1 < m} {q : ℕ}
    {f : K.X ⟨p, Nat.lt_of_succ_lt hp⟩ q →+ L.X ⟨p, Nat.lt_of_succ_lt hp⟩ q}
    {g : K.X ⟨p + 1, hp⟩ q →+ L.X ⟨p + 1, hp⟩ q}
    (h : ∀ i x, g (K.face p hp i q x) = L.face p hp i q (f x))
    (x : K.X ⟨p, Nat.lt_of_succ_lt hp⟩ q) : g (K.faceSum p hp q x) = L.faceSum p hp q (f x) := by
  rw [faceSum_apply, faceSum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [DoubleComplex.map_neg_one_pow_smul (k := k) (k' := k'), h]

namespace CochainFunctor

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} {m : ℕ} (F : CochainFunctor.{0, v} ℝ)
  (X : SmoothTruncation Z m)

/-- The real part of the complex cochains on the levels. -/
def reLevels (p q : ℕ) : (F.complexify.levels X).doubleComplex.X p q →+
    (F.levels X).doubleComplex.X p q where
  toFun x h := (x h).1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The imaginary part of the complex cochains on the levels. -/
def imLevels (p q : ℕ) : (F.complexify.levels X).doubleComplex.X p q →+
    (F.levels X).doubleComplex.X p q where
  toFun x h := (x h).2
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The real cochains on the levels as complex ones. -/
def ofRealLevels (p q : ℕ) : (F.levels X).doubleComplex.X p q →ₛₗ[Complex.ofRealHom]
    (F.complexify.levels X).doubleComplex.X p q where
  toFun x h := Complexification.ofReal _ (x h)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => LinearMap.map_smulₛₗ _ _ _

variable {F X}

/-- The real part commutes with the horizontal differential. -/
theorem reLevels_δ (p q : ℕ) (x : (F.complexify.levels X).doubleComplex.X p q) :
    reLevels F X (p + 1) q ((F.complexify.levels X).doubleComplex.δ p q x) =
      (F.levels X).doubleComplex.δ p q (reLevels F X p q x) :=
  funext fun h => CochainLevels.map_faceSum (K := F.complexify.levels X) (L := F.levels X)
    (hp := h.down) (f := AddMonoidHom.fst _ _) (g := AddMonoidHom.fst _ _) (fun _ _ => rfl) _

/-- The imaginary part commutes with the horizontal differential. -/
theorem imLevels_δ (p q : ℕ) (x : (F.complexify.levels X).doubleComplex.X p q) :
    imLevels F X (p + 1) q ((F.complexify.levels X).doubleComplex.δ p q x) =
      (F.levels X).doubleComplex.δ p q (imLevels F X p q x) :=
  funext fun h => CochainLevels.map_faceSum (K := F.complexify.levels X) (L := F.levels X)
    (hp := h.down) (f := AddMonoidHom.snd _ _) (g := AddMonoidHom.snd _ _) (fun _ _ => rfl) _

/-- The inclusion of the real cochains commutes with the horizontal differential. -/
theorem ofRealLevels_δ (p q : ℕ) (x : (F.levels X).doubleComplex.X p q) :
    ofRealLevels F X (p + 1) q ((F.levels X).doubleComplex.δ p q x) =
      (F.complexify.levels X).doubleComplex.δ p q (ofRealLevels F X p q x) :=
  funext fun h => CochainLevels.map_faceSum (K := F.levels X) (L := F.complexify.levels X)
    (hp := h.down) (f := (Complexification.ofReal _).toAddMonoidHom)
    (g := (Complexification.ofReal _).toAddMonoidHom)
    (fun _ _ => Prod.ext rfl (map_zero _).symm) _

/-- The real part of a complex family. -/
theorem totalD_re (z : (F.complexify.levels X).doubleComplex.Total) :
    (F.levels X).doubleComplex.totalD (fun p q => reLevels F X p q (z p q)) =
      fun p q => reLevels F X p q ((F.complexify.levels X).doubleComplex.totalD z p q) :=
  funext fun p => funext fun q =>
    DoubleComplex.totalD_map (f := reLevels F X) (fun _ _ _ => rfl) reLevels_δ z p q

/-- The imaginary part of a complex family. -/
theorem totalD_im (z : (F.complexify.levels X).doubleComplex.Total) :
    (F.levels X).doubleComplex.totalD (fun p q => imLevels F X p q (z p q)) =
      fun p q => imLevels F X p q ((F.complexify.levels X).doubleComplex.totalD z p q) :=
  funext fun p => funext fun q =>
    DoubleComplex.totalD_map (f := imLevels F X) (fun _ _ _ => rfl) imLevels_δ z p q

variable (F X) in
/-- The real families as complex ones. -/
def ofRealTotal : (F.levels X).doubleComplex.Total →ₛₗ[Complex.ofRealHom]
    (F.complexify.levels X).doubleComplex.Total where
  toFun x p q := ofRealLevels F X p q (x p q)
  map_add' _ _ := funext fun _ => funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => funext fun _ => LinearMap.map_smulₛₗ _ _ _

/-- The inclusion of the real families commutes with the total differential. -/
theorem totalD_ofRealTotal (x : (F.levels X).doubleComplex.Total) :
    (F.complexify.levels X).doubleComplex.totalD (ofRealTotal F X x) =
      ofRealTotal F X ((F.levels X).doubleComplex.totalD x) :=
  funext fun p => funext fun q =>
    DoubleComplex.totalD_map (f := fun p q => (ofRealLevels F X p q).toAddMonoidHom)
      (fun _ _ _ => funext fun _ => Prod.ext rfl (map_zero _).symm) ofRealLevels_δ x p q

/-- Real cocycles are complex cocycles. -/
theorem ofRealTotal_mem_cocycles {n : ℕ} {x : (F.levels X).doubleComplex.Total}
    (hx : x ∈ (F.levels X).doubleComplex.cocycles n) :
    ofRealTotal F X x ∈ (F.complexify.levels X).doubleComplex.cocycles n :=
  ⟨fun p q h => (congrArg (ofRealLevels F X p q) (hx.1 p q h)).trans (map_zero _),
    (totalD_ofRealTotal x).trans ((congrArg (ofRealTotal F X) hx.2).trans (map_zero _))⟩

variable (F X) in
/-- The real cohomology of the levels as complex cohomology. -/
def ofRealClass (n : ℕ) : (F.levels X).doubleComplex.Cohomology n →ₛₗ[Complex.ofRealHom]
    (F.complexify.levels X).doubleComplex.Cohomology n :=
  Submodule.mapQ _ _ ((ofRealTotal F X).restrict fun _ hx => ofRealTotal_mem_cocycles hx) <| by
    rintro x ⟨y, hy, hxy⟩
    exact ⟨ofRealTotal F X y, fun p q h =>
      (congrArg (ofRealLevels F X p q) (hy p q h)).trans (map_zero _),
      (totalD_ofRealTotal y).trans (congrArg (ofRealTotal F X) hxy)⟩

variable (F X) in
/-- The **complexification of the real cohomology** of the levels is the cohomology of the
complexified cochains. -/
def complexClass (n : ℕ) : Complexification ((F.levels X).doubleComplex.Cohomology n) →ₗ[ℂ]
    (F.complexify.levels X).doubleComplex.Cohomology n :=
  Complexification.lift (ofRealClass F X n)

/-- The class of a pair of real cocycles. -/
theorem complexClass_mk {n : ℕ} (x y : (F.levels X).doubleComplex.cocycles n) :
    complexClass F X n (Submodule.Quotient.mk x, Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ⟨ofRealTotal F X x + Complex.I • ofRealTotal F X y,
        add_mem (ofRealTotal_mem_cocycles x.2)
          (Submodule.smul_mem _ _ (ofRealTotal_mem_cocycles y.2))⟩ := rfl

/-- The real part of `x + i y` is `x`. -/
theorem re_add (x y : (F.levels X).doubleComplex.Total) (p q : ℕ) :
    reLevels F X p q ((ofRealTotal F X x + Complex.I • ofRealTotal F X y) p q) = x p q :=
  funext fun h => congrArg Prod.fst (Complexification.ofReal_add (x p q h) (y p q h))

/-- The imaginary part of `x + i y` is `y`. -/
theorem im_add (x y : (F.levels X).doubleComplex.Total) (p q : ℕ) :
    imLevels F X p q ((ofRealTotal F X x + Complex.I • ofRealTotal F X y) p q) = y p q :=
  funext fun h => congrArg Prod.snd (Complexification.ofReal_add (x p q h) (y p q h))

/-- The complexification of the real cohomology is the cohomology of the complexified cochains. -/
theorem complexClass_bijective (n : ℕ) : Function.Bijective (complexClass F X n) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    obtain ⟨u, v⟩ := c
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [complexClass_mk, DoubleComplex.mk_eq_zero] at hc
    obtain ⟨w, hw, hwx⟩ := hc
    refine Prod.ext ((DoubleComplex.mk_eq_zero _).2 ⟨_, fun p q h => ?_, (totalD_re w).trans ?_⟩)
      ((DoubleComplex.mk_eq_zero _).2 ⟨_, fun p q h => ?_, (totalD_im w).trans ?_⟩)
    · rw [hw p q h, map_zero]
    · rw [hwx]
      exact funext fun p => funext fun q => re_add x.1 y.1 p q
    · rw [hw p q h, map_zero]
    · rw [hwx]
      exact funext fun p => funext fun q => im_add x.1 y.1 p q
  · intro c
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hz := z.2
    refine ⟨(Submodule.Quotient.mk ⟨fun p q => reLevels F X p q (z.1 p q), fun p q h => ?_,
      (totalD_re z.1).trans ?_⟩, Submodule.Quotient.mk ⟨fun p q => imLevels F X p q (z.1 p q),
        fun p q h => ?_, (totalD_im z.1).trans ?_⟩), ?_⟩
    · exact (congrArg (reLevels F X p q) (hz.1 p q h)).trans (map_zero _)
    · rw [hz.2]
      exact funext fun p => funext fun q => map_zero (reLevels F X p q)
    · exact (congrArg (imLevels F X p q) (hz.1 p q h)).trans (map_zero _)
    · rw [hz.2]
      exact funext fun p => funext fun q => map_zero (imLevels F X p q)
    · rw [complexClass_mk]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun p => funext fun q =>
        funext fun h => Complexification.ofReal_add (z.1 p q h).1 (z.1 p q h).2))

/-- A class vanishes in the first columns if its real and imaginary parts do. -/
theorem complexClass_mem_vanishing_iff {n r : ℕ}
    {c : Complexification ((F.levels X).doubleComplex.Cohomology n)} :
    complexClass F X n c ∈ (F.complexify.levels X).doubleComplex.vanishing n r ↔
      c.1 ∈ (F.levels X).doubleComplex.vanishing n r ∧
        c.2 ∈ (F.levels X).doubleComplex.vanishing n r := by
  obtain ⟨u, v⟩ := c
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [complexClass_mk, DoubleComplex.mk_mem_vanishing, DoubleComplex.mk_mem_vanishing,
    DoubleComplex.mk_mem_vanishing]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨⟨fun p q => reLevels F X p q (w p q), fun p hp => ?_⟩,
      ⟨fun p q => imLevels F X p q (w p q), fun p hp => ?_⟩⟩
    · rw [totalD_re]
      exact funext fun q => (congrArg (reLevels F X p q) (congrFun (hw p hp) q)).trans
        (re_add x.1 y.1 p q)
    · rw [totalD_im]
      exact funext fun q => (congrArg (imLevels F X p q) (congrFun (hw p hp) q)).trans
        (im_add x.1 y.1 p q)
  · rintro ⟨⟨w, hw⟩, w', hw'⟩
    refine ⟨ofRealTotal F X w + Complex.I • ofRealTotal F X w', fun p hp => ?_⟩
    rw [map_add, map_smul, totalD_ofRealTotal, totalD_ofRealTotal]
    have h1 q : ofRealTotal F X ((F.levels X).doubleComplex.totalD w) p q =
      ofRealTotal F X x.1 p q := congrArg (ofRealLevels F X p q) (congrFun (hw p hp) q)
    have h2 q : ofRealTotal F X ((F.levels X).doubleComplex.totalD w') p q =
      ofRealTotal F X y.1 p q := congrArg (ofRealLevels F X p q) (congrFun (hw' p hp) q)
    exact funext fun q => congrArg₂ (fun a b => a + Complex.I • b) (h1 q) (h2 q)

/-- The conjugation of the cohomology. -/
theorem conjMap_complexClass {O : HodgeOperators (F.complexify.levels X).doubleComplex}
    (hO : ∀ p q x, O.conj p q x = fun h => Complexification.conj _ (x h)) {n : ℕ}
    (c : Complexification ((F.levels X).doubleComplex.Cohomology n)) :
    O.conjMap n (complexClass F X n c) = complexClass F X n (Complexification.conj _ c) := by
  obtain ⟨u, v⟩ := c
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  refine Eq.trans ?_ (complexClass_mk x (-y)).symm
  rw [complexClass_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun p => funext fun q => ?_))
  refine (hO p q _).trans (funext fun h => ?_)
  refine (congrArg (Complexification.conj (F.X (X.obj ⟨p, h.down⟩) q))
    (Complexification.ofReal_add (x.1 p q h) (y.1 p q h))).trans ?_
  exact (Complexification.ofReal_add (x.1 p q h) (-y.1 p q h)).symm

end CochainFunctor

end FurtherNotions.WeightFiltration
