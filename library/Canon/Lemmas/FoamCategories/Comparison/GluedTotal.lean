/-
The homology of a glued web with its ends at zero.
-/
import Canon.Lemmas.FoamCategories.Comparison.GluedTensor
import Canon.Lemmas.FoamCategories.Comparison.GradedHomology
import Canon.Lemmas.FoamCategories.Comparison.StateComplex

/-!
# A glued web with its ends at zero

With the variables of the ends at zero the tensor product of the factors of the pieces is the
factorization of the glued web modulo the augmentation of the ring of its ends, so the homology of
the two agrees in each parity and degree.

## Main definitions

* `FoamCat.killEnds`: the variables of the ends at zero.
* `FoamCat.IsGluing.reduce`: the map to the tensor product of the factors with the ends at zero.
* `FoamCat.IsGluing.homologyEquiv`: the two homologies.

## Main results

* `FoamCat.IsGluing.reduce_eq_zero_iff`: its kernel is the multiples by the augmentation.
* `FoamCat.IsGluing.homologyEquiv_apply`: the equivalence on the class of a cycle.
-/

open MvPolynomial

noncomputable section

namespace FoamCat

variable {E I : Type} (k : Type) [CommRing k] (colE : E → ℕ) (colI : I → ℕ)

/-- The variables of the ends at zero. -/
def killEnds :
    MvPolynomial (Σ p, Fin (Sum.elim colE colI p)) k →ₐ[k] MvPolynomial (Σ s, Fin (colI s)) k :=
  aeval fun v => match v with
    | ⟨Sum.inl _, _⟩ => 0
    | ⟨Sum.inr s, i⟩ => X ⟨s, i⟩

/-- The variables of the marks that are no ends among those of all marks. -/
def keepInner :
    MvPolynomial (Σ s, Fin (colI s)) k →ₐ[k] MvPolynomial (Σ p, Fin (Sum.elim colE colI p)) k :=
  rename fun v => ⟨Sum.inr v.1, v.2⟩

variable {k colE colI}

/-- The ends at zero after forgetting them is the identity. -/
theorem killEnds_keepInner (p : MvPolynomial (Σ s, Fin (colI s)) k) :
    killEnds k colE colI (keepInner k colE colI p) = p := by
  rw [killEnds, keepInner, aeval_rename]
  exact AlgHom.congr_fun (aeval_X_left (σ := Σ s, Fin (colI s)) (R := k)) p

/-- A polynomial of the ends goes to its constant term. -/
theorem killEnds_rename_inl (r : MvPolynomial (Σ e, Fin (colE e)) k) :
    killEnds k colE colI (rename (fun v => ⟨Sum.inl v.1, v.2⟩) r) = C (constantCoeff r) := by
  induction r using MvPolynomial.induction_on with
  | C c => simp [killEnds]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp => simp [killEnds]

/-- Setting the ends to zero keeps homogeneous polynomials homogeneous. -/
theorem isWeightedHomogeneous_killEnds {p : MvPolynomial (Σ p, Fin (Sum.elim colE colI p)) k}
    {e : ℤ} (hp : IsWeightedHomogeneous MarkedWeb.varDegree p e) :
    IsWeightedHomogeneous MarkedWeb.varDegree (killEnds k colE colI p) e := by
  refine isWeightedHomogeneous_aeval (fun v => ?_) hp
  rcases v with ⟨e | s, i⟩
  · exact isWeightedHomogeneous_zero k _ _
  · exact isWeightedHomogeneous_X k MarkedWeb.varDegree (⟨s, i⟩ : Σ s, Fin (colI s))

/-- Forgetting the ends keeps homogeneous polynomials homogeneous. -/
theorem isWeightedHomogeneous_keepInner {p : MvPolynomial (Σ s, Fin (colI s)) k} {e : ℤ}
    (hp : IsWeightedHomogeneous MarkedWeb.varDegree p e) :
    IsWeightedHomogeneous MarkedWeb.varDegree (keepInner k colE colI p) e := by
  rw [show keepInner k colE colI = aeval (fun v : Σ s, Fin (colI s) =>
      (X ⟨Sum.inr v.1, v.2⟩ : MvPolynomial (Σ p, Fin (Sum.elim colE colI p)) k)) from
    algHom_ext fun v => by simp [keepInner]]
  exact isWeightedHomogeneous_aeval
    (g := fun v : Σ s, Fin (colI s) =>
      (X ⟨Sum.inr v.1, v.2⟩ : MvPolynomial (Σ p, Fin (Sum.elim colE colI p)) k))
    (fun v => isWeightedHomogeneous_X k MarkedWeb.varDegree
      (⟨Sum.inr v.1, v.2⟩ : Σ p, Fin (Sum.elim colE colI p))) hp

namespace IsGluing

variable {m : ℕ} {B : Fin m → Type} {col : ∀ i, B i → ℕ} {W : ∀ i, MarkedWeb (B i) (col i)}
  {φ : ∀ i, B i → E ⊕ I} (h : IsGluing colE colI W φ) [Fintype I]

/-- The factors of the pieces with the ends at zero. -/
abbrev reducedFactors (k : Type) [CommRing k] (N : ℕ) (i : Fin m) :
    ColouredKR.Factor k (Σ s, Fin (colI s)) :=
  (h.pieceFactors k N i).map (killEnds k colE colI).toRingHom

/-- The tensor product of the factors with the ends at zero. -/
abbrev ReducedTensors (k : Type) [CommRing k] (colI : I → ℕ)
    (W : ∀ i, MarkedWeb (B i) (col i)) : Type :=
  Gens W →₀ MvPolynomial (Σ s, Fin (colI s)) k

variable (k)

/-- The tensor product with the ends at zero. -/
def reduce : h.web.Space k →ₗ[k] ReducedTensors k colI W :=
  Finsupp.mapRange.linearMap (killEnds k colE colI).toLinearMap ∘ₗ (h.glue k).symm.toLinearMap

/-- An element with the ends forgotten. -/
def lift : ReducedTensors k colI W →ₗ[k] h.web.Space k :=
  (h.glue k).toLinearMap ∘ₗ Finsupp.mapRange.linearMap (keepInner k colE colI).toLinearMap

variable {k}

/-- Forgetting the ends is a section. -/
theorem reduce_lift (x : ReducedTensors k colI W) : h.reduce k (h.lift k x) = x := by
  refine Finsupp.ext fun g => ?_
  simp [reduce, lift, killEnds_keepInner]

/-- A multiple by a polynomial in the marks. -/
theorem reduce_smul (q : MvPolynomial (Σ p, Fin (Sum.elim colE colI p)) k) (y : h.web.Space k) :
    h.reduce k (h.markHom k q • y) = killEnds k colE colI q • h.reduce k y := by
  obtain ⟨z, rfl⟩ := (h.glue k).surjective y
  rw [← h.glue_smul]
  refine Finsupp.ext fun g => ?_
  simp [reduce]

/-- **The map commutes with the differentials.** -/
theorem reduce_differential (N : ℕ) (x : h.web.Space k) :
    h.reduce k (h.web.differential k N x) =
      ColouredKR.totalD (h.reducedFactors k N) (h.reduce k x) := by
  obtain ⟨z, rfl⟩ := (h.glue k).surjective x
  rw [← h.glue_totalD]
  exact (congrArg (Finsupp.mapRange.linearMap (killEnds k colE colI).toLinearMap)
    ((h.glue k).symm_apply_apply _)).trans
      ((ColouredKR.totalMap_totalD (h.pieceFactors k N) (killEnds k colE colI).toRingHom z).1.trans
        (congrArg (ColouredKR.totalD (h.reducedFactors k N))
          (congrArg (Finsupp.mapRange.linearMap (killEnds k colE colI).toLinearMap)
            ((h.glue k).symm_apply_apply z)).symm))

/-- The map keeps parities and degrees. -/
theorem reduce_mem_totalPiece {N : ℕ} {ε : ZMod 2} {j : ℤ} {x : h.web.Space k}
    (hx : x ∈ h.web.piece k N ε j) :
    h.reduce k x ∈ ColouredKR.totalPiece (h.reducedFactors k N) MarkedWeb.varDegree ε 0 j :=
  ColouredKR.totalMap_mem_totalPiece (h.pieceFactors k N) (killEnds k colE colI).toRingHom
    (fun _ _ => isWeightedHomogeneous_killEnds) (h.glue_symm_mem_totalPiece hx)

/-- Forgetting the ends keeps parities and degrees. -/
theorem lift_mem_piece {N : ℕ} {ε : ZMod 2} {i j : ℤ} {x : ReducedTensors k colI W}
    (hx : x ∈ ColouredKR.totalPiece (h.reducedFactors k N) MarkedWeb.varDegree ε i j) :
    h.lift k x ∈ h.web.piece k N ε j :=
  h.glue_mem_piece (i := i) fun g =>
    ⟨fun hne => (congrArg (keepInner k colE colI) ((hx g).1 hne)).trans (map_zero _),
      isWeightedHomogeneous_keepInner (hx g).2⟩

/-- The augmentation ideal of the ring of the ends. -/
abbrev augmentation (k : Type) [CommRing k] : Ideal (MvPolynomial h.web.BoundaryVar k) :=
  RingHom.ker constantCoeff

section

variable {K : Type} [Field K] {N : ℕ} {w : MvPolynomial h.web.BoundaryVar K}
  {hexact : Koszul.IsExact (h.web.rowRight K)}
  {hw : ∑ r, h.web.rowLeft K N r * h.web.rowRight K r = h.web.boundaryInclusion K w}

/-- Elements agree with their images up to the augmentation. -/
theorem sub_lift_reduce_mem (x : (h.web.stabilisation N w hexact hw).Space) :
    x - (show (h.web.stabilisation N w hexact hw).Space from h.lift K (h.reduce K x)) ∈
      h.augmentation K • (⊤ : Submodule (MvPolynomial h.web.BoundaryVar K)
        (h.web.stabilisation N w hexact hw).Space) := by
  set T := h.augmentation K • (⊤ : Submodule (MvPolynomial h.web.BoundaryVar K)
    (h.web.stabilisation N w hexact hw).Space)
  have hT : ∀ (q : MvPolynomial h.web.Var K) (z : h.web.Space K),
      (show (h.web.stabilisation N w hexact hw).Space from z) ∈ T →
        (show (h.web.stabilisation N w hexact hw).Space from q • z) ∈ T := by
    intro q z hz
    refine Submodule.smul_top_le_comap_smul_top _
      (show (h.web.stabilisation N w hexact hw).Space →ₗ[MvPolynomial h.web.BoundaryVar K]
          (h.web.stabilisation N w hexact hw).Space from
        (LinearMap.lsmul (h.web.stabilisation N w hexact hw).P
          (h.web.stabilisation N w hexact hw).Space q).restrictScalars _) hz
  have key : ∀ (p : MvPolynomial (Σ p, Fin (Sum.elim colE colI p)) K) (z : h.web.Space K),
      (show (h.web.stabilisation N w hexact hw).Space from
        h.markHom K (p - keepInner K colE colI (killEnds K colE colI p)) • z) ∈ T := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => intro z; simp [killEnds, keepInner]; exact Submodule.zero_mem T
    | add p q hp hq =>
      intro z
      rw [map_add, map_add, add_sub_add_comm, map_add, add_smul]
      exact Submodule.add_mem _ (hp z) (hq z)
    | mul_X p v hp =>
      intro z
      rw [map_mul, map_mul, show ∀ a b c d : MvPolynomial (Σ p, Fin (Sum.elim colE colI p)) K,
          a * b - c * d = (a - c) * b + c * (b - d) from fun a b c d => by ring, map_add, map_mul,
        map_mul, add_smul, mul_smul, mul_smul]
      refine Submodule.add_mem _ (hp _) (hT _ _ ?_)
      rcases v with ⟨e | s, i⟩
      · refine (?_ : (show (h.web.stabilisation N w hexact hw).Space from
          (h.web.boundaryInclusion K (X ⟨e, i⟩)) • z) ∈ T) |> fun hh => by
            simpa [killEnds, h.boundaryInclusion_web] using hh
        exact Submodule.smul_mem_smul (r := (X ⟨e, i⟩ : MvPolynomial h.web.BoundaryVar K))
          (by simp [RingHom.mem_ker]) Submodule.mem_top
      · simp [killEnds, keepInner]; exact Submodule.zero_mem T
  obtain ⟨z, rfl⟩ := (h.glue K).surjective x
  induction z using Finsupp.induction_linear with
  | zero => simp; exact (sub_zero (0 : (h.web.stabilisation N w hexact hw).Space)).symm ▸
      Submodule.zero_mem T
  | add z z' hz hz' =>
    have := Submodule.add_mem _ hz hz'
    convert this using 1
    simp only [map_add]
    abel
  | single g p =>
    have e : h.lift K (h.reduce K (h.glue K (Finsupp.single g p))) =
        h.glue K (Finsupp.single g (keepInner K colE colI (killEnds K colE colI p))) := by
      simp [reduce, lift]
    have := key p (h.tensor K fun i => ColouredKR.basisElement K (W i) (g i))
    rw [map_sub, sub_smul, ← h.glue_single, ← h.glue_single, ← e] at this
    exact this

/-- **The kernel is the multiples by the augmentation of the ring of the ends.** -/
theorem reduce_eq_zero_iff (x : (h.web.stabilisation N w hexact hw).Space) :
    h.reduce K x = 0 ↔ x ∈ h.augmentation K • (⊤ : Submodule
      (MvPolynomial h.web.BoundaryVar K) (h.web.stabilisation N w hexact hw).Space) := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have := h.sub_lift_reduce_mem x
    rw [hx] at this
    rwa [show (show (h.web.stabilisation N w hexact hw).Space from h.lift K 0) = 0 from
      map_zero (h.lift K), sub_zero] at this
  · induction hx using Submodule.smul_induction_on' with
    | smul r hr y _ =>
      refine (congrArg (h.reduce K) (show (show h.web.Space K from r • y) =
          h.web.boundaryInclusion K r • (show h.web.Space K from y) from
        Finsupp.ext fun _ => rfl)).trans ?_
      rw [h.boundaryInclusion_web, h.reduce_smul, killEnds_rename_inl, RingHom.mem_ker.1 hr,
        map_zero, zero_smul]
    | add y _ z _ hy hz =>
      exact (map_add (h.reduce K) (show h.web.Space K from y) z).trans (by rw [hy, hz, add_zero])

variable (ε : ZMod 2) (j : ℤ)

/-- The homogeneous cycles with the ends at zero. -/
abbrev cycleLifts (N : ℕ) : Submodule K (h.web.Space K) :=
  h.web.piece K N ε j ⊓
    LinearMap.ker (h.reduce K ∘ₗ (h.web.differential K N).restrictScalars K)

/-- A cycle with the ends at zero is a cycle modulo the augmentation. -/
theorem mk_mem_cycles (x : h.cycleLifts (K := K) ε j N) :
    Submodule.Quotient.mk (show (h.web.stabilisation N w hexact hw).Space from x.1) ∈
      (h.web.stabilisation N w hexact hw).cycles (h.augmentation K) :=
  (Submodule.Quotient.mk_eq_zero _).2 ((h.reduce_eq_zero_iff _).1 x.2.2)

variable (hexact hw)

/-- The class of a cycle in the homology of the glued web. -/
def classLift : h.cycleLifts (K := K) ε j N →ₗ[K]
    h.web.homologyPiece N w hexact hw (h.augmentation K) ε j where
  toFun x := ⟨Submodule.Quotient.mk ⟨_, h.mk_mem_cycles (hexact := hexact) (hw := hw) ε j x⟩,
    x.1, h.mk_mem_cycles ε j x, x.2.1, rfl⟩
  map_add' _ _ := rfl
  map_smul' c _ := Subtype.ext <| congrArg Submodule.Quotient.mk <| Subtype.ext <|
    congrArg Submodule.Quotient.mk <| Finsupp.ext fun _ => (smul_eq_C_mul _ _).trans
      (congrArg (· * _) (h.web.boundaryInclusion K |>.commutes c).symm)

/-- The class of a cycle in the homology of the tensor product. -/
def classReduce : h.cycleLifts (K := K) ε j N →ₗ[K]
    ColouredKR.homologyPart (h.reducedFactors K N) MarkedWeb.varDegree ε 0 j :=
  (((ColouredKR.boundaryPart (h.reducedFactors K N)).mkQ ∘ₗ h.reduce K) ∘ₗ
    Submodule.subtype _).codRestrict _ fun x =>
      ⟨h.reduce K x.1, ⟨h.reduce_mem_totalPiece x.2.1,
        (h.reduce_differential N x.1).symm.trans x.2.2⟩, rfl⟩

/-- Every class of the glued web has a cycle. -/
theorem classLift_surjective : Function.Surjective (h.classLift hexact hw ε j) := by
  rintro ⟨_, x, hx, hxp, rfl⟩
  exact ⟨⟨x, hxp, (h.reduce_eq_zero_iff _).2 ((Submodule.Quotient.mk_eq_zero _).1 hx)⟩, rfl⟩

/-- Every class of the tensor product has a cycle. -/
theorem classReduce_surjective :
    Function.Surjective (h.classReduce (K := K) (N := N) ε j) := by
  rintro ⟨_, y, ⟨hy, hy0⟩, rfl⟩
  refine ⟨⟨h.lift K y, h.lift_mem_piece hy, LinearMap.mem_ker.2 ?_⟩, Subtype.ext ?_⟩
  · exact (h.reduce_differential N _).trans
      ((congrArg (ColouredKR.totalD (h.reducedFactors K N)) (h.reduce_lift y)).trans hy0)
  · exact congrArg Submodule.Quotient.mk (h.reduce_lift y)

/-- A class is zero on one side exactly if it is on the other. -/
theorem ker_classLift :
    LinearMap.ker (h.classLift hexact hw ε j) = LinearMap.ker (h.classReduce ε j) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, Subtype.ext_iff, Subtype.ext_iff]
  refine (MarkedWeb.homologyClass_eq_zero_iff (h.mk_mem_cycles ε j x)).trans
    (Iff.trans ?_ (Submodule.Quotient.mk_eq_zero _).symm)
  constructor
  · intro hx
    obtain ⟨_, ⟨u, rfl⟩, v, hv, huv⟩ := Submodule.mem_sup.1 hx
    refine ⟨h.reduce K u, ((h.reduce_differential N u).symm.trans ?_)⟩
    have := (map_add (h.reduce K) (show h.web.Space K from
      (h.web.stabilisation N w hexact hw).d u) v).symm.trans (congrArg (h.reduce K) huv)
    rw [(h.reduce_eq_zero_iff v).2 hv, add_zero] at this
    exact this
  · rintro ⟨u, hu⟩
    refine Submodule.mem_sup.2 ⟨_, ⟨h.lift K u, rfl⟩, _, (h.reduce_eq_zero_iff
      (show (h.web.stabilisation N w hexact hw).Space from
        x.1 - h.web.differential K N (h.lift K u))).1 ?_, add_sub_cancel _ _⟩
    rw [map_sub, h.reduce_differential]
    exact sub_eq_zero.2 (hu.symm.trans
      (congrArg (ColouredKR.totalD (h.reducedFactors K N)) (h.reduce_lift u).symm))

/-- **The homology of the glued web modulo the augmentation is that of the factors with the ends
at zero.** -/
def homologyEquiv : h.web.homologyPiece N w hexact hw (h.augmentation K) ε j ≃ₗ[K]
    ColouredKR.homologyPart (h.reducedFactors K N) MarkedWeb.varDegree ε 0 j :=
  ((h.classLift hexact hw ε j).quotKerEquivOfSurjective
    (h.classLift_surjective hexact hw ε j)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (h.ker_classLift hexact hw ε j)).trans
      (LinearMap.quotKerEquivOfSurjective (R := K) (M := h.cycleLifts (K := K) ε j N)
        (M₂ := ColouredKR.homologyPart (h.reducedFactors K N) MarkedWeb.varDegree ε 0 j)
        (h.classReduce ε j) (h.classReduce_surjective ε j)))

/-- The equivalence takes the class of a cycle to that of its image. -/
theorem homologyEquiv_apply (x : h.cycleLifts (K := K) ε j N) :
    h.homologyEquiv hexact hw ε j (h.classLift hexact hw ε j x) = h.classReduce ε j x := by
  have e : ((h.classLift hexact hw ε j).quotKerEquivOfSurjective
      (h.classLift_surjective hexact hw ε j)).symm (h.classLift hexact hw ε j x) =
        Submodule.Quotient.mk x :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  rw [homologyEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply, e]
  rfl

end

end IsGluing

end FoamCat

end
