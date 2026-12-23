/-
The operator spaces of a closed surface for all the colours of its marked points.
-/
import Canon.Bridge.Proofs.Export.Invariant.ColourNullCurve
import Canon.Lemmas.FurtherNotions.MarkedPoints.ColourPolynomial
import Canon.Lemmas.FurtherNotions.MarkedPoints.JointEigenvalues
import Canon.Lemmas.FurtherNotions.MarkedPoints.OddLevel
import Canon.Lemmas.FurtherNotions.MarkedPoints.Relations

/-!
# All the colours of the marked points

Let `S` be a closed surface with a finite set `P` of marked points and let `A` have the order `2p`,
the parameter of the theory `V_p`.  Modulo the radical the class of a small loop around a marked
point is a root of the polynomial whose simple roots are the scalars of the colours of the theory.
So the skein algebra of the punctured surface, divided by the radical, is the product over all the
colourings of the marked points of the operator spaces.

## Main definitions and results

* `FurtherNotions.MarkedPoints.theoryColours p`: the colours of the theory `V_p`.
* `FurtherNotions.MarkedPoints.aeval_nodal_mem_radical`: the equation of a small loop.
* `FurtherNotions.MarkedPoints.exists_mem_relations_iff`: the relations of one colouring.
* `FurtherNotions.MarkedPoints.exists_operatorSpace_equiv_pi`: the product decomposition.
-/

open Set Function Polynomial
open scoped Manifold ContDiff
open QuantumRep

noncomputable section

namespace FurtherNotions.MarkedPoints

/-- The colours of the theory `V_p`: the numbers up to `p / 2 - 2` for even `p`, and the even
numbers up to `p - 3` for odd `p`. -/
def theoryColours (p : ℕ) : Finset ℕ :=
  if Even p then colours (p / 2) else evenColours p

/-- The scalars of the colours of the theory `V_p` are pairwise distinct. -/
theorem injOn_peripheralValue {A : ℂˣ} {p : ℕ} (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    InjOn (peripheralValue (A : ℂ)) (theoryColours p) := by
  rw [theoryColours]
  split_ifs with h
  · obtain ⟨r, rfl⟩ := h
    refine peripheralValue_injOn_colours ?_
    rw [show 4 * ((r + r) / 2) = 2 * (r + r) by omega]
    exact hA
  · exact peripheralValue_injOn_evenColours (Nat.not_even_iff_odd.1 h) hA

/-- The theory `V_p`, `p ≥ 3`, has the colour `0`. -/
theorem zero_mem_theoryColours {p : ℕ} (hp : 3 ≤ p) : 0 ∈ theoryColours p := by
  rw [theoryColours]
  split_ifs with h
  · obtain ⟨r, rfl⟩ := h
    exact mem_colours.2 (by omega)
  · exact mem_evenColours.2 ⟨Even.zero, by omega⟩

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  (o : Manifold.Orientation (𝓡 2) S) {P : Set S} {A : ℂˣ}

/-- The class of the small loops around a marked point is the class of a smooth simple closed curve
of the punctured surface. -/
theorem exists_isLoop_pointClass {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hP : P.Finite) {x : S}
    (hx : x ∈ P) : ∃ γ : ℝ → punctured P, Skein.KCF.IsLoop (𝓡 2) γ ∧
      pointClass o A P x = Skein.curveClass (o.restrictOpens (punctured P)) ℂ A (range γ) := by
  obtain ⟨e, he, -, K, hK⟩ := exists_isPointDisc_disjoint o hP hx ∅
  have hK' : shadow K = (e '' Metric.sphere 0 1) ×ˢ Icc (-1) 1 := by
    rw [hK, shadow]
    simp
  have hKC := he.coe_eq hK'
  obtain ⟨b, hb, hCb⟩ := exists_band_of_coe_eq K he.isConnected_preimage hKC
  obtain ⟨γ, hγ, -, hr⟩ := Skein.exists_isLoop_of_prod_Icc_eq_bandSet hb hCb
  refine ⟨γ 0, hγ 0, ?_⟩
  rw [← mk_eq_pointClass o A hS hP he hK', mk_eq_curveClass A _ hKC, hr]
  exact congrArg _ (iUnion_eq_const fun i => by rw [Subsingleton.elim i 0])

/-- **The equation of a small loop.**  Let `A` have the order `2p`.  Modulo the radical the class
of the small loops around a marked point is a root of the polynomial whose simple roots are the
scalars of the colours of the theory `V_p`. -/
theorem aeval_nodal_mem_radical {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hP : P.Finite) {p : ℕ}
    (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {x : S} (hx : x ∈ P) :
    aeval (pointClass o A P x) (Lagrange.nodal (theoryColours p) (peripheralValue (A : ℂ))) ∈
      radical (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A := by
  obtain ⟨γ, hγ, hc⟩ := exists_isLoop_pointClass o (A := A) hS hP hx
  let J : Ideal ℂ[X] :=
    { carrier := {f | aeval (pointClass o A P x) f ∈
        radical (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A}
      zero_mem' := by simp
      add_mem' := fun hf hg => by
        rw [mem_ofPred_eq, map_add]
        exact Submodule.add_mem _ hf hg
      smul_mem' := fun f g hg => by
        rw [mem_ofPred_eq, smul_eq_mul, map_mul]
        exact mul_mem_radical_left _ hg }
  have hreg : ((A ^ (2 : ℤ) : ℂˣ) : ℂ) - ((A ^ (-2 : ℤ) : ℂˣ) : ℂ) ≠ 0 := fun h => by
    have h1 : A ^ (4 : ℕ) = 1 := by
      rw [← zpow_natCast, show ((4 : ℕ) : ℤ) = 2 - -2 by norm_num, zpow_sub,
        Units.ext (sub_eq_zero.1 h), mul_inv_cancel]
    have h2 := (hA.pow_eq_one_iff_dvd 4).1 (by
      rw [← Units.val_pow_eq_pow_val, h1, Units.val_one])
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  have hA4 : ∀ r : ℕ, 1 ≤ r → (A ^ (4 * r) = 1) → Chebyshev.S ℂ ((r : ℤ) - 1) ∈ J := by
    intro r hr hAr
    change aeval (pointClass o A P x) (Chebyshev.S ℂ ((r : ℤ) - 1)) ∈ radical _ A
    rw [hc, mem_radical_iff]
    intro j L' hj hinj ho hdisj
    exact Export.unionRight_aeval_curveClass_range_eq_zero (o := o.restrictOpens (punctured P))
      (fun y hy => (mul_eq_zero.1 hy).resolve_left hreg) hr hAr
      (fun y hy => (mul_eq_zero.1 hy).resolve_left (Nat.cast_ne_zero.2 (by omega)))
      hγ.contMDiff hγ.periodic hγ.mfderiv_ne_zero hγ.eq_add_int hγ.isInteriorPoint hj hinj ho L'
      hdisj
  change _ ∈ J
  rw [theoryColours]
  split_ifs with h
  · obtain ⟨r, rfl⟩ := h
    have hr : (r + r) / 2 = r := by omega
    rw [hr, nodal_colours (by omega) (by rwa [show 4 * r = 2 * (r + r) by ring])]
    refine hA4 r (by omega) (Units.ext ?_)
    rw [Units.val_pow_eq_pow_val, show 4 * r = 2 * (r + r) by ring, hA.pow_eq_one, Units.val_one]
  · have hodd := Nat.not_even_iff_odd.1 h
    refine nodal_evenColours_mem hodd hA (hA4 p (by omega) (Units.ext ?_)) ?_
    · rw [Units.val_pow_eq_pow_val, show 4 * p = 2 * p * 2 by ring, pow_mul, hA.pow_eq_one, one_pow,
        Units.val_one]
    · change aeval (pointClass o A P x) (Chebyshev.C ℂ p + 2) ∈ radical _ A
      rw [hc]
      exact aeval_chebyshev_add_two_mem_radical _ hodd hA hγ

/-- The class of the small loops around a marked point, as a central element. -/
def centralPointClass {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hP : P.Finite) (A : ℂˣ) (x : P) :
    Subalgebra.center ℂ (Skein.SkeinAlgebra (o.restrictOpens (punctured P)) ℂ A) :=
  ⟨pointClass o A P x, pointClass_mem_center o A hS hP x⟩

/-- The relations of the operator space are the joint relations of the classes of small loops and
of the scalars of the colours. -/
theorem relations_eq_jointRelations {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hP : P.Finite)
    (c : ConnectedComponents ((𝓡 2).boundary S) → ℕ) (d : S → ℕ) :
    relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d =
      jointRelations (radical (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A)
        (centralPointClass o hS hP A) fun x => peripheralValue (A : ℂ) (d x) := by
  rw [relations_eq o A hS hP, jointRelations, iSup_subtype']
  rfl

/-- The equation of a small loop for the central elements. -/
theorem aeval_centralPointClass_mem_radical {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (hP : P.Finite) {p : ℕ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (x : P) :
    (aeval (centralPointClass o hS hP A x)
        (Lagrange.nodal (theoryColours p) (peripheralValue (A : ℂ))) :
          Skein.SkeinAlgebra (o.restrictOpens (punctured P)) ℂ A) ∈
      radical (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A := by
  rw [aeval_subalgebra_coe]
  exact aeval_nodal_mem_radical o hS hP hp hA x.2

/-- **The relations of one colouring.**  Let `A` have the order `2p`, `p ≥ 3`, and let the colours
of the marked points have the scalars of colours of the theory `V_p`.  There is a central element
`e` such that a skein is a relation of the operator space exactly when its product with `e` lies in
the radical. -/
theorem exists_mem_relations_iff {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hP : P.Finite) {p : ℕ}
    (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (c : ConnectedComponents ((𝓡 2).boundary S) → ℕ) {d : S → ℕ}
    (hd : ∀ x ∈ P, peripheralValue (A : ℂ) (d x) ∈ peripheralValue (A : ℂ) '' theoryColours p) :
    ∃ e ∈ Subalgebra.center ℂ (Skein.SkeinAlgebra (o.restrictOpens (punctured P)) ℂ A),
      ∀ x, x ∈ relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d ↔
        e * x ∈ radical (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A := by
  have := hP.fintype
  choose! δ hδ hδd using hd
  have h := fun x => mem_jointRelations_iff (x := x) (c := centralPointClass o hS hP A)
    (R := radical (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A)
    (d := fun x : P => δ x)
    (fun y x hx => mul_mem_radical_left y hx) (injOn_peripheralValue hA)
    (aeval_centralPointClass_mem_radical o hS hP hp hA) (fun x => hδ x x.2)
  rw [relations_eq_jointRelations o hS hP,
    funext fun x : P => (hδd x x.2).symm]
  exact ⟨_, Subtype.prop _, h⟩

/-- **All the colourings together.**  Let `A` have the order `2p`, `p ≥ 3`.  The skein algebra of
the punctured surface divided by the radical is the product of the operator spaces of all the
colourings of the marked points by colours of the theory `V_p`. -/
theorem exists_operatorSpace_equiv_pi {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hP : P.Finite)
    {p : ℕ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (c : ConnectedComponents ((𝓡 2).boundary S) → ℕ) :
    ∃ Φ : (Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A ⧸
        radical (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A) ≃ₗ[ℂ]
          (∀ δ : P → theoryColours p,
            OperatorSpace o P A c (extend Subtype.val (fun x => (δ x : ℕ)) 0)),
      ∀ L δ, Φ (Submodule.Quotient.mk (Skein.SkeinModule.mk _ ℂ A L)) δ =
        OperatorSpace.mk o P A c _ L := by
  have := hP.fintype
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_pi (ι := P) (c := centralPointClass o hS hP A)
    (R := radical (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A)
    (T := theoryColours p) (v := peripheralValue (A : ℂ)) (fun y x hx => mul_mem_radical_left y hx)
    (injOn_peripheralValue hA) ⟨0, zero_mem_theoryColours hp⟩
    (aeval_centralPointClass_mem_radical o hS hP hp hA)
  have hrel : ∀ δ : P → theoryColours p,
      jointRelations (radical (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A)
        (centralPointClass o hS hP A) (fun x => peripheralValue (A : ℂ) (δ x)) =
      relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c
        (extend Subtype.val (fun x => (δ x : ℕ)) 0) := fun δ => by
    rw [relations_eq_jointRelations o hS hP]
    exact congrArg _ (funext fun x => by rw [Subtype.val_injective.extend_apply])
  refine ⟨Φ.trans (LinearEquiv.piCongrRight fun δ =>
    (Submodule.quotEquivOfEq _ _ (hrel δ) : _ ≃ₗ[ℂ] OperatorSpace o P A c _)), fun L δ => ?_⟩
  exact congrArg (Submodule.quotEquivOfEq _ _ (hrel δ)) (hΦ _ δ)

end FurtherNotions.MarkedPoints
