/-
The restriction of a piece is the restriction of its graded module.
-/
import Canon.Lemmas.GradedModule.Abelian
import Canon.Lemmas.KTheory.GradedSum
import Canon.Lemmas.Links3.Proofs.KLR.WordModule

/-!
# The restriction of a piece is the restriction of its graded module

The proof that the structure constants of the canonical basis are positive restricts a piece of a
word to pairs of words of two weights: the operators from the concatenations of pairs of words to a
word are free over the operators between pairs of words, with the crossings of the shuffles as a
basis, and an operator between two words is restricted to its matrix in these bases.  For a quiver
whose arrows are counted by the Cartan datum, the pieces are graded projective modules over the
Khovanov–Lauda–Rouquier algebra `R(ν + ν')` of the quiver, and their restrictions are graded
projective modules over `R(ν) ⊗ R(ν')`.  Here the restrictions, also those of homomorphisms, are
shown to be the images under the restriction functor `KLRAlgebra.parabolicRes`.  Every pair of
weights is that of two multisets `ν` and `ν'`.

## Main results

* `Published3.Links.PieceRestriction.restrictIso`: the restriction of a piece is the restriction of
  its graded module.
* `Published3.Links.PieceRestriction.map_comp_restrictIso`: the isomorphism is natural.
* `Published3.Links.PieceRestriction.eq_restrictMatrix_iff`: the matrix of a restricted homomorphism
  is determined by the restriction functor.
-/

open CategoryTheory KLRAlgebra QuantumGroup QuantumGroup.PositivityRoute
open Published3.Links.OperatorJuxtaposition Published3.Links.SummandCategory
open Published3.Links.SummandModule Published3.Links.WordModule
open scoped TensorProduct

noncomputable section

universe w

namespace Published3.Links.PieceRestriction

section Parts

universe u v

variable {A : Type u} [Ring A] {σ : Type v} [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℤ → σ}
  [GradedRing 𝒜] {M N : GradedModuleCatB 𝒜} (f : M ⟶ N) {ι : Type*} [Fintype ι] {e : ι → A}

/-- A morphism of graded modules is bijective when it is so on the homogeneous elements that are
fixed by one of finitely many idempotents with sum one. -/
theorem bijective_of_parts (he : ∑ i, e i = 1) (he' : ∀ i, e i * e i = e i)
    (hdeg : ∀ i, e i ∈ 𝒜 0) (hinj : ∀ i n, ∀ x ∈ M.deg n, e i • x = x → f.1 x = 0 → x = 0)
    (hsurj : ∀ i n, ∀ y ∈ N.deg n, e i • y = y → ∃ x, f.1 x = y) : Function.Bijective f.1 := by
  have hM : ∀ i n, ∀ x ∈ M.deg n, e i • x ∈ M.deg n := fun i n x hx => by
    have h := M.smul_mem (hdeg i) hx
    rwa [zero_add] at h
  have hN : ∀ i n, ∀ x ∈ N.deg n, e i • x ∈ N.deg n := fun i n x hx => by
    have h := N.smul_mem (hdeg i) hx
    rwa [zero_add] at h
  constructor
  · refine (injective_iff_map_eq_zero f.1).2 fun x hx => ?_
    obtain ⟨s, hs⟩ := GradedModule.exists_sum_component M.isInternal x
    rw [← hs]
    refine Finset.sum_eq_zero fun n _ => ?_
    have h1 : f.1 (GradedModule.component M.isInternal n x) = 0 := by
      rw [GradedModuleCatB.map_component, hx, map_zero]
    rw [← one_smul A (GradedModule.component M.isInternal n x), ← he, Finset.sum_smul]
    refine Finset.sum_eq_zero fun i _ => hinj i n _
      (hM i n _ (GradedModule.component_mem M.isInternal n x)) (by rw [← mul_smul, he']) ?_
    rw [map_smul, h1, smul_zero]
  · intro y
    induction y using GradedModule.induction_of_isInternal N.isInternal with
    | zero => exact ⟨0, map_zero _⟩
    | homogeneous n y hy =>
      choose x hx using fun i => hsurj i n (e i • y) (hN i n y hy) (by rw [← mul_smul, he'])
      exact ⟨∑ i, x i, by rw [map_sum, Finset.sum_congr rfl fun i _ => hx i, ← Finset.sum_smul, he,
        one_smul]⟩
    | add y y' h h' =>
      obtain ⟨x, rfl⟩ := h
      obtain ⟨x', rfl⟩ := h'
      exact ⟨x + x', map_add _ _ _⟩

end Parts

variable {I : Type} [Fintype I] [LinearOrder I] (Γ : Quiver.{w} I) {C : CartanDatum I}
  (L : OperatorLaws C) (hΓ : ∀ x y, x ≠ y → Nat.card (Γ.Hom x y) = arrows C x y)
  [Fact (IsHomogeneous C.pairing (orientedDatum (k := ℝ) Γ))] {ν ν' : Multiset I}

variable (ν ν') in
/-- The operators between the words of the sum of two weights are the elements of `R(ν + ν')`. -/
abbrev sumWords : Realisation (L.wordHoms (seqWeight ν + seqWeight ν'))
    (grading C.pairing (orientedDatum (k := ℝ) Γ) (ν + ν')) :=
  words Γ L hΓ (seqWeight_add ν ν')

/-- The crossing of a shuffle of a word, as an element of `R(ν + ν')`. -/
def crossing (w : Word (seqWeight ν + seqWeight ν')) (s : (L.shuffles w).Index) :
    KLRAlgebra (orientedDatum (k := ℝ) Γ) (ν + ν') :=
  (sumWords Γ L hΓ ν ν').element ((L.shuffles w).crossing_mem s)

section Crossing

variable (w : Word (seqWeight ν + seqWeight ν')) (s : (L.shuffles w).Index)

theorem crossing_mem : crossing Γ L hΓ w s ∈
    grading C.pairing (orientedDatum (k := ℝ) Γ) (ν + ν') ((L.shuffles w).shift s) :=
  Realisation.element_mem _ _

theorem idem_mul_crossing : (sumWords Γ L hΓ ν ν').idem
    (appendWord _ _ ((L.shuffles w).left s) ((L.shuffles w).right s)) * crossing Γ L hΓ w s =
      crossing Γ L hΓ w s :=
  Realisation.idem_mul_element _ _

theorem crossing_mul_idem :
    crossing Γ L hΓ w s * (sumWords Γ L hΓ ν ν').idem w = crossing Γ L hΓ w s :=
  Realisation.element_mul_idem _ _

theorem operator_crossing : (sumWords Γ L hΓ ν ν').operator
    (appendWord _ _ ((L.shuffles w).left s) ((L.shuffles w).right s)) w (crossing Γ L hΓ w s) =
      (L.shuffles w).crossing s :=
  Realisation.operator_element _ _

end Crossing

/-- The combination of the crossings of a word with coefficients in `R(ν) ⊗ R(ν')`. -/
def combine (w : Word (seqWeight ν + seqWeight ν')) :
    ((L.shuffles w).Index → KLRAlgebra (orientedDatum (k := ℝ) Γ) ν ⊗[ℝ]
      KLRAlgebra (orientedDatum (k := ℝ) Γ) ν') →+ KLRAlgebra (orientedDatum (k := ℝ) Γ) (ν + ν')
    where
  toFun z := ∑ s, KLRAlgebra.juxt _ ν ν' (z s) * crossing Γ L hΓ w s
  map_zero' := by simp
  map_add' z z' := by simp [add_mul, Finset.sum_add_distrib]

theorem combine_apply (w : Word (seqWeight ν + seqWeight ν')) (z) :
    combine Γ L hΓ w z = ∑ s, KLRAlgebra.juxt _ ν ν' (z s) * crossing Γ L hΓ w s := rfl

theorem combine_smul (w : Word (seqWeight ν + seqWeight ν')) (a) (z) :
    combine Γ L hΓ w (a • z) = KLRAlgebra.juxt _ ν ν' a * combine Γ L hΓ w z := by
  rw [combine_apply, combine_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

/-- A combination of crossings ends at the word. -/
theorem combine_mul_idem (w : Word (seqWeight ν + seqWeight ν')) (z) :
    combine Γ L hΓ w z * (sumWords Γ L hΓ ν ν').idem w = combine Γ L hΓ w z := by
  rw [combine_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_assoc, crossing_mul_idem]

/-- Two diagrams side by side that end at a pair of words end at the concatenation. -/
theorem juxt_mul_idem {q : Word (seqWeight ν) × Word (seqWeight ν')} {a}
    (ha : a * (pairs Γ L hΓ).idem q = a) :
    KLRAlgebra.juxt _ ν ν' a * (sumWords Γ L hΓ ν ν').idem (appendWord _ _ q.1 q.2) =
      KLRAlgebra.juxt _ ν ν' a := by
  rw [← juxt_pairIdem, ← map_mul]
  exact congrArg _ ha

/-- Two diagrams side by side that begin at a pair of words begin at the concatenation. -/
theorem idem_mul_juxt {q : Word (seqWeight ν) × Word (seqWeight ν')} {a}
    (ha : (pairs Γ L hΓ).idem q * a = a) :
    (sumWords Γ L hΓ ν ν').idem (appendWord _ _ q.1 q.2) * KLRAlgebra.juxt _ ν ν' a =
      KLRAlgebra.juxt _ ν ν' a := by
  rw [← juxt_pairIdem, ← map_mul]
  exact congrArg _ ha

/-- A combination of crossings begins at a pair of words when its coefficients do. -/
theorem idem_mul_combine {w : Word (seqWeight ν + seqWeight ν')}
    {p : Word (seqWeight ν) × Word (seqWeight ν')} {z}
    (hz : ∀ s, (pairs Γ L hΓ).idem p * z s = z s) :
    (sumWords Γ L hΓ ν ν').idem (appendWord _ _ p.1 p.2) * combine Γ L hΓ w z =
      combine Γ L hΓ w z := by
  rw [combine_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_assoc, idem_mul_juxt Γ L hΓ (hz s)]

/-- The operator of a combination of crossings. -/
theorem operator_combine {w : Word (seqWeight ν + seqWeight ν')}
    (p : Word (seqWeight ν) × Word (seqWeight ν')) {z}
    (hz : ∀ s, z s * (pairs Γ L hΓ).idem ((L.shuffles w).left s, (L.shuffles w).right s) = z s) :
    (sumWords Γ L hΓ ν ν').operator (appendWord _ _ p.1 p.2) w (combine Γ L hΓ w z) =
      ∑ s, (L.shuffles w).crossing s *
        (pairs Γ L hΓ).operator p ((L.shuffles w).left s, (L.shuffles w).right s) (z s) := by
  rw [combine_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine ((sumWords Γ L hΓ ν ν').operator_mul _ (juxt_mul_idem Γ L hΓ (hz s))).trans ?_
  exact congrArg (· * _) (operator_crossing Γ L hΓ w s)

variable {P P' : Piece (L.wordHoms (seqWeight ν + seqWeight ν'))} {N : ℤ}

/-- A homomorphism of pieces acts on combinations of crossings by its matrix in the crossings. -/
theorem combine_vecMul {f : Matrix Unit Unit (Module.End ℝ (Pol (seqWeight ν + seqWeight ν')))}
    (hf : f ∈ P.toSummand.corner P'.toSummand N)
    {M : Matrix (L.shuffles P'.obj).Index (L.shuffles P.obj).Index
      (Module.End ℝ (Pol (seqWeight ν + seqWeight ν')))}
    (hM : M ∈ (L.restrictPiece P).corner (L.restrictPiece P') N)
    (h : ∀ s, f () () * (L.shuffles P.obj).crossing s =
      ∑ t, (L.shuffles P'.obj).crossing t * M t s) (z) :
    combine Γ L hΓ P'.obj (Matrix.vecMul z ((pairs Γ L hΓ).matrix hM)) =
      combine Γ L hΓ P.obj z * (sumWords Γ L hΓ ν ν').matrix hf () () := by
  have key : ∀ s, combine Γ L hΓ P'.obj (fun t => (pairs Γ L hΓ).matrix hM s t) =
      crossing Γ L hΓ P.obj s * (sumWords Γ L hΓ ν ν').matrix hf () () := fun s => by
    refine (sumWords Γ L hΓ ν ν').eq_of_operator_eq
      (u := appendWord _ _ ((L.shuffles P.obj).left s) ((L.shuffles P.obj).right s))
      (v := P'.obj)
      (idem_mul_combine Γ L hΓ (p := ((L.shuffles P.obj).left s, (L.shuffles P.obj).right s))
        fun t => (pairs Γ L hΓ).idem_mul_element (hM.1 t s))
      (combine_mul_idem Γ L hΓ _ _) ?_ ?_ ?_
    · rw [← mul_assoc, idem_mul_crossing]
    · rw [mul_assoc]
      exact congrArg (_ * ·) (Realisation.element_mul_idem _ (hf.1 () ()))
    · refine (operator_combine Γ L hΓ ((L.shuffles P.obj).left s, (L.shuffles P.obj).right s)
        fun t => (pairs Γ L hΓ).element_mul_idem (hM.1 t s)).trans ?_
      refine Eq.trans ?_ ((sumWords Γ L hΓ ν ν').operator_mul _
        (crossing_mul_idem Γ L hΓ P.obj s)).symm
      rw [operator_crossing]
      refine Eq.trans ?_ ((h s).symm.trans (congrArg (· * _)
        (Realisation.operator_element _ (hf.1 () ())).symm))
      exact Finset.sum_congr rfl fun t _ => congrArg (_ * ·)
        (Realisation.operator_element _ (hM.1 t s))
  rw [combine_apply, combine_apply, Finset.sum_mul]
  simp only [mul_assoc, ← key, combine_apply, Finset.mul_sum, Matrix.vecMul, dotProduct, map_sum,
    Finset.sum_mul, map_mul]
  exact Finset.sum_comm

/-- The idempotent of a piece acts on combinations of crossings by that of its restriction. -/
theorem combine_vecMul_idem (z) :
    combine Γ L hΓ P.obj (Matrix.vecMul z ((pairs Γ L hΓ).datum (L.restrictPiece P)).matrix) =
      combine Γ L hΓ P.obj z * ((sumWords Γ L hΓ ν ν').datum P.toSummand).matrix () () :=
  combine_vecMul Γ L hΓ P.toSummand.idem_mem_corner (L.restrictPiece P).idem_mem_corner
    (L.isRestriction_restrictMatrix P.idem_mem).2 z

/-- The product of a row vector with one entry and a matrix. -/
theorem vecMul_unit {A : Type*} [Ring A] (r : A) (p : Matrix Unit Unit A) :
    Matrix.vecMul (fun _ => r) p = fun _ => r * p () () :=
  funext fun j => Fintype.sum_unique fun i => r * p i j

variable (P)

/-- The combinations of crossings, as a map from the graded module of the restriction of a piece to
the restriction of its graded module. -/
def restrictHom : (pairs Γ L hΓ).functor.obj (L.restrictPiece P) ⟶
    (parabolicRes C.pairing (orientedDatum (k := ℝ) Γ) ν ν').obj
      ((sumWords Γ L hΓ ν ν').functor.obj P.toSummand) :=
  GradedModuleCatB.ofLinearMap (M := (pairs Γ L hΓ).functor.obj (L.restrictPiece P))
    (N := (parabolicRes C.pairing (orientedDatum (k := ℝ) Γ) ν ν').obj
      ((sumWords Γ L hΓ ν ν').functor.obj P.toSummand))
    { toFun := fun z => ⟨⟨fun _ => combine Γ L hΓ P.obj z.1, (vecMul_unit _ _).trans
          (funext fun _ => (combine_vecMul_idem Γ L hΓ z.1).symm.trans (congrArg _ z.2))⟩,
        Subtype.ext (funext fun _ =>
          (combine_smul Γ L hΓ P.obj 1 z.1).symm.trans (congrArg _ (one_smul _ z.1)))⟩
      map_add' := fun z z' => Subtype.ext (Subtype.ext (funext fun _ => map_add _ z.1 z'.1))
      map_smul' := fun a z => Subtype.ext (Subtype.ext (funext fun _ =>
        combine_smul Γ L hΓ P.obj a z.1)) }
    fun n z hz _ => by
      refine Submodule.sum_mem _ fun s _ => ?_
      have h := SetLike.mul_mem_graded (juxt_mem_tensorGrading C.pairing (orientedDatum (k := ℝ) Γ)
        ν ν' (hz s)) (crossing_mem Γ L hΓ P.obj s)
      have hn : n - ((L.shuffles P.obj).shift s + P.shift) + (L.shuffles P.obj).shift s =
        n - P.shift := by ring
      exact hn ▸ h

/-- The row vectors of the graded module of a restriction end at the pairs of words. -/
theorem mul_pairIdem (z : (pairs Γ L hΓ).functor.obj (L.restrictPiece P))
    (s : (L.shuffles P.obj).Index) :
    z.1 s * pairIdem Γ ((L.shuffles P.obj).left s, (L.shuffles P.obj).right s) = z.1 s := by
  have h : z.1 s = ∑ t, z.1 t * ((pairs Γ L hΓ).datum (L.restrictPiece P)).matrix t s :=
    (congrFun z.2 s).symm
  rw [h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_assoc]
  exact congrArg (_ * ·) (Realisation.element_mul_idem _
    ((L.restrictPiece P).idem_mem_corner.1 s t))

/-- The combinations of crossings form the restriction of the graded module of a piece. -/
theorem restrictHom_bijective : Function.Bijective (restrictHom Γ L hΓ P).1 := by
  refine bijective_of_parts _ (sum_pairIdem Γ) (fun q => pairIdem_mul_self Γ _)
    (fun q => pairIdem_mem Γ _) (fun q n z hz hqz h0 => ?_) fun q n y hy hqy => ?_
  · have h1 := ((L.shuffles P.obj).existsUnique (seqWord q.1) (seqWord q.2) (n - P.shift) 0
      (zero_mem _)).unique (y₁ := fun s => (pairs Γ L hΓ).operator (seqWord q.1, seqWord q.2)
        ((L.shuffles P.obj).left s, (L.shuffles P.obj).right s) (z.1 s)) (y₂ := 0)
      ⟨fun s => ?_, ?_⟩ ⟨fun s => zero_mem _, by simp⟩
    · exact Subtype.ext (funext fun s => (pairs Γ L hΓ).eq_zero
        (congrFun (congrArg Subtype.val hqz) s) (mul_pairIdem Γ L hΓ P z s) (congrFun h1 s))
    · have hn : n - ((L.shuffles P.obj).shift s + P.shift) =
        n - P.shift - (L.shuffles P.obj).shift s := by ring
      exact (L.pairHoms _ _).mem_of_eq ((pairs Γ L hΓ).operator_mem (hz s)) hn
    · refine Eq.trans ?_ (operator_combine Γ L hΓ (seqWord q.1, seqWord q.2)
        (mul_pairIdem Γ L hΓ P z))
      have h2 : combine Γ L hΓ P.obj z.1 = 0 :=
        congrFun (congrArg Subtype.val (congrArg Subtype.val h0)) ()
      rw [h2, map_zero]
  · obtain ⟨r, hr⟩ : ∃ r, r = (y.1.1 : Unit → KLRAlgebra (orientedDatum (k := ℝ) Γ) (ν + ν')) () :=
      ⟨_, rfl⟩
    have h1 : r * ((sumWords Γ L hΓ ν ν').datum P.toSummand).matrix () () = r := by
      rw [hr]
      exact (congrFun (vecMul_unit _ _) ()).symm.trans (congrFun y.1.2 ())
    have h2 : (sumWords Γ L hΓ ν ν').idem (appendWord _ _ (seqWord q.1) (seqWord q.2)) * r = r := by
      rw [← juxt_pairIdem Γ L hΓ (seqWord q.1, seqWord q.2), hr]
      exact congrFun (congrArg Subtype.val (congrArg Subtype.val hqy)) ()
    have h3 : r * (sumWords Γ L hΓ ν ν').idem P.obj = r := by
      rw [← h1, mul_assoc]
      exact congrArg (_ * ·) (Realisation.element_mul_idem _ (P.toSummand.idem_mem_corner.1 () ()))
    have h4 : r ∈ grading C.pairing (orientedDatum (k := ℝ) Γ) (ν + ν') (n - P.shift) := by
      rw [hr]
      exact hy ()
    obtain ⟨F, hF, hrF⟩ := ((L.shuffles P.obj).existsUnique (seqWord q.1) (seqWord q.2)
      (n - P.shift) _ ((sumWords Γ L hΓ ν ν').operator_mem h4)).exists
    have hF' : ∀ s, F s ∈ (L.pairHoms (seqWeight ν) (seqWeight ν')).hom
        (seqWord q.1, seqWord q.2) ((L.shuffles P.obj).left s, (L.shuffles P.obj).right s)
          (n - P.shift - (L.shuffles P.obj).shift s) := hF
    have h5 : combine Γ L hΓ P.obj (fun s => (pairs Γ L hΓ).element (hF' s)) = r := by
      refine (sumWords Γ L hΓ ν ν').eq_of_operator_eq
        (idem_mul_combine Γ L hΓ (p := (seqWord q.1, seqWord q.2))
          fun s => Realisation.idem_mul_element _ (hF' s))
        (combine_mul_idem Γ L hΓ _ _) h2 h3 ?_
      refine (operator_combine Γ L hΓ (seqWord q.1, seqWord q.2)
        fun s => Realisation.element_mul_idem _ (hF' s)).trans (Eq.trans ?_ hrF.symm)
      exact Finset.sum_congr rfl fun s _ => congrArg (_ * ·)
        (Realisation.operator_element _ (hF' s))
    refine ⟨⟨Matrix.vecMul (fun s => (pairs Γ L hΓ).element (hF' s))
      ((pairs Γ L hΓ).datum (L.restrictPiece P)).matrix, ?_⟩,
      Subtype.ext (Subtype.ext (funext fun _ => ?_))⟩
    · exact (Matrix.vecMul_vecMul _ _ _).trans (congrArg _ (IdemModule.Datum.idem _))
    · refine (combine_vecMul_idem Γ L hΓ _).trans ?_
      rw [h5, h1, hr]

/-- **The restriction of a piece is the restriction of its graded module**: the restriction of the
graded `R(ν + ν')`-module of the piece is the graded `R(ν) ⊗ R(ν')`-module of its restriction. -/
def restrictIso : (parabolicRes C.pairing (orientedDatum (k := ℝ) Γ) ν ν').obj
    ((sumWords Γ L hΓ ν ν').functor.obj P.toSummand) ≅
      (pairs Γ L hΓ).functor.obj (L.restrictPiece P) :=
  (GradedModuleCatB.isoOfBijective _ (restrictHom_bijective Γ L hΓ P)).symm

variable {P}

/-- **The restriction of a homomorphism** of pieces is the restriction of the homomorphism of their
graded modules. -/
theorem map_comp_restrictIso (f : P.toSummand ⟶ P'.toSummand) :
    (parabolicRes C.pairing (orientedDatum (k := ℝ) Γ) ν ν').map
        ((sumWords Γ L hΓ ν ν').functor.map f) ≫ (restrictIso Γ L hΓ P').hom =
      (restrictIso Γ L hΓ P).hom ≫ (pairs Γ L hΓ).functor.map
        (ofMat _ (L.restrictMatrix_mem_corner (mat_mem f))) := by
  refine (Iso.comp_inv_eq (GradedModuleCatB.isoOfBijective _
    (restrictHom_bijective Γ L hΓ P'))).2 ?_
  rw [Category.assoc]
  refine ((Iso.inv_comp_eq (GradedModuleCatB.isoOfBijective _
    (restrictHom_bijective Γ L hΓ P))).2 ?_).symm
  refine GradedModuleCatB.hom_ext_apply fun z => Subtype.ext (Subtype.ext (funext fun _ => ?_))
  refine (combine_vecMul Γ L hΓ (mat_mem f) (L.restrictMatrix_mem_corner (mat_mem f))
    (L.isRestriction_restrictMatrix _).2 z.1).trans ?_
  exact (congrFun (vecMul_unit _ _) ()).symm

/-- **The matrix of a restricted homomorphism** is the only one that gives the restriction of the
homomorphism of graded modules. Every operator of degree `N` between two words is a homomorphism
between the words, the first one shifted by `N`. -/
theorem eq_restrictMatrix_iff (f : P.toSummand ⟶ P'.toSummand)
    (M : L.restrictPiece P ⟶ L.restrictPiece P') :
    mat M = L.restrictMatrix (Piece.mem_corner_iff.1 (mat_mem f)).1 ↔
      (parabolicRes C.pairing (orientedDatum (k := ℝ) Γ) ν ν').map
          ((sumWords Γ L hΓ ν ν').functor.map f) ≫ (restrictIso Γ L hΓ P').hom =
        (restrictIso Γ L hΓ P).hom ≫ (pairs Γ L hΓ).functor.map M := by
  rw [map_comp_restrictIso, Iso.cancel_iso_hom_left, (pairs Γ L hΓ).functor.map_injective.eq_iff]
  exact ⟨fun h => hom_ext h.symm, fun h => congrArg mat h.symm⟩

end Published3.Links.PieceRestriction

end
