/-
The cotangent bundle is a unit for joins.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.UnitRight
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Pairs
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Join

/-!
# The cotangent bundle as a unit for joins

Joining the left copy of `G` in `T*G` to a leg `a` of `X` gives `X` back, the right copy taking
the place of `a`.  At a point `((g, ν), x)` of the zero locus the moment of `x` fixes `ν`, so a
function fixed by the diagonal copy of `G` is determined by its restriction to `g = 1`, and every
function on `X` occurs.  As `X` is reduced this restriction also kills the radical.

## Main definitions

* `GarsideBaxter.MooreTachikawa.baseSection e`: pulling back along `((g, ν), x) ↦ (x, g)`.

## Main results

* `GarsideBaxter.MooreTachikawa.isContraction_cotangent`: the unit law for contraction.
* `GarsideBaxter.MooreTachikawa.isJoin_cotangent`: the unit law for twisted joins.
-/

noncomputable section

open TensorProduct HopfAlgebra RightComodule WithConv ComplexAlgebraicGroup
open HamiltonianAlgebra (isomorphic_iff)

namespace GarsideBaxter.MooreTachikawa

variable {G : ComplexAlgebraicGroup} {α : Type}

/-- An algebra isomorphic to a cotangent bundle is one. -/
theorem _root_.HamiltonianAlgebra.IsCotangent.of_isomorphic
    {X Y : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ G)} (hX : X.IsCotangent)
    (hXY : X.Isomorphic Y) : Y.IsCotangent := by
  obtain ⟨f, hf, hact, hmom⟩ := isomorphic_iff.1 hXY
  obtain ⟨e, h⟩ := isCotangent_iff.1 hX
  refine isCotangent_iff.2
      ⟨e.trans f, ⟨fun a b ↦ ?_, fun η b ↦ ?_, fun η η' ↦ ?_, fun g a ↦ ?_, fun g η ↦ ?_,
    fun g a ↦ ?_, fun g η ↦ ?_, fun g ξ ↦ ?_, fun η ↦ ?_⟩⟩
  · exact (hf _ _).symm.trans ((congrArg f (h.bracket_base a b)).trans (map_zero f))
  · exact (hf _ _).symm.trans ((congrArg f (h.bracket_fibre_base η b)).trans (map_neg f _))
  · exact (hf _ _).symm.trans ((congrArg f (h.bracket_fibre η η')).trans (map_neg f _))
  · exact (hact (.inl ()) g _).symm.trans (congrArg f (h.act_left_base g a))
  · exact (hact (.inl ()) g _).symm.trans (congrArg f (h.act_left_fibre g η))
  · exact (hact (.inr ()) g _).symm.trans (congrArg f (h.act_right_base g a))
  · exact (hact (.inr ()) g _).symm.trans (congrArg f (h.act_right_fibre g η))
  · refine Eq.trans ?_ (h.comoment_left g ξ)
    congr 1
    exact congrArg e.symm ((congrArg f.symm (hmom (.inl ()) ξ)).symm.trans (f.symm_apply_apply _))
  · exact (hmom (.inr ()) η).symm.trans ((congrArg f (h.comoment_right η)).trans (map_neg f _))

/-- An algebra isomorphic to a cotangent bundle is one. -/
theorem isCotangent_split_of_isomorphic {X Y : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ G}
    (hXY : X.Isomorphic Y) (hX : X.split.IsCotangent) : Y.split.IsCotangent := by
  obtain ⟨f, hf, hact, hmom⟩ := isomorphic_iff.1 hXY
  refine hX.of_isomorphic (isomorphic_iff.2 ⟨f, hf, ?_, ?_⟩)
  · rintro (i | i)
    exacts [hact (.inl i), hact (.inr i)]
  · rintro (i | i)
    exacts [hmom (.inl i), hmom (.inr i)]

/-- Pulling back along the projection `((g, ν), x) ↦ (x, g)` of `T*G × X` onto `X × G`. -/
def baseSection {A : Type} [CommRing A] [Algebra ℂ A] (B : Type) [CommRing B] [Algebra ℂ B]
    (e : G.CotangentFunctions ≃ₐ[ℂ] A) : B ⊗[ℂ] G.functions →ₐ[ℂ] A ⊗[ℂ] B :=
  (Algebra.TensorProduct.map (e.toAlgHom.comp Algebra.TensorProduct.includeLeft)
    (AlgHom.id ℂ B)).comp (Algebra.TensorProduct.comm ℂ _ _).toAlgHom

/-- The pullback of a product. -/
theorem baseSection_tmul {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (e : G.CotangentFunctions ≃ₐ[ℂ] A) (x : B) (f : G.functions) :
    baseSection B e (x ⊗ₜ f) = e (baseFunction f) ⊗ₜ x :=
  rfl

/-- A point composed with a left translation is the translated point. -/
theorem toConv_comp_leftShift (g h : G.Point) :
    toConv (h.comp (leftShift (pointInv g))) = (toConv g)⁻¹ * toConv h :=
  WithConv.ofConv_injective (AlgHom.ext fun f ↦ apply_leftShift_pointInv g h f)

open scoped Classical in
/-- Contracting the left copy of `G` in the cotangent bundle with the leg `a` of a reduced algebra
gives this algebra, the right copy taking the place of `a`. -/
theorem isContraction_cotangent [Algebra.Smooth ℂ G.functions]
    {T : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ G} (hT : T.split.IsCotangent)
    (X : HamiltonianAlgebra fun _ : α ↦ G) [IsReduced X.carrier] (a : α) :
    IsContraction (prod T X) (fun _ : Unit ↦ Sum.inl (Sum.inl ())) (fun _ ↦ Sum.inr a)
      (fun b ↦ if b = a then Sum.inl (Sum.inr ()) else Sum.inr b) X := by
  obtain ⟨e₀, he⟩ := isCotangent_iff.1 hT
  let e : G.CotangentFunctions ≃ₐ[ℂ] T.carrier := e₀
  let P := prod T X
  let i : Unit → (Unit ⊕ Unit) ⊕ α := fun _ ↦ Sum.inl (Sum.inl ())
  let j : Unit → (Unit ⊕ Unit) ⊕ α := fun _ ↦ Sum.inr a
  let leg : α → (Unit ⊕ Unit) ⊕ α := fun b ↦
    if b = a then Sum.inl (Sum.inr ()) else Sum.inr b
  have hij : Function.Injective (Sum.elim i j) := by
    rintro (_ | _) (_ | _) h <;> simp [i, j] at h ⊢
  let tL : HamiltonianAction T.poisson G := T.action (.inl ())
  let tR : HamiltonianAction T.poisson G := T.action (.inr ())
  let m : HamiltonianAction X.poisson G := X.action a
  have hLb : ∀ (g : G.Point) f, tL.act g (e (baseFunction f)) =
      e (baseFunction (leftShift (pointInv g) f)) := he.act_left_base
  have hLf : ∀ (g : G.Point) η, tL.act g (e (fibreFunction η)) = e (fibreFunction η) :=
    he.act_left_fibre
  have hRb : ∀ (g : G.Point) f, tR.act g (e (baseFunction f)) =
      e (baseFunction (rightShift g f)) := he.act_right_base
  have hbb : ∀ f f', T.poisson.bracket (e (baseFunction f)) (e (baseFunction f')) = 0 :=
    he.bracket_base
  have hRμ : ∀ η, tR.comoment η = -e (fibreFunction η) := he.comoment_right
  have hLμ : ∀ (g : G.Point) ξ, restrictFibre g (e.symm (tL.comoment ξ)) =
      SymmetricAlgebra.ι ℂ G.LieAlg (PointDerivation.adjoint (pointInv g) ξ) := he.comoment_left
  let ν : G.LieAlg →ₗ[ℂ] X.carrier ⊗[ℂ] G.functions := -(m.coaction.coact ∘ₗ m.comoment)
  have hν : ∀ h η, evalPoint _ h (ν η) = -m.act h (m.comoment η) := fun h η ↦ by
    simp [ν, m.evalPoint_coact]
  let Ψ : T.carrier ⊗[ℂ] X.carrier →ₐ[ℂ] X.carrier ⊗[ℂ] G.functions :=
    (toGraphRight e ν).comp (Algebra.TensorProduct.comm ℂ T.carrier X.carrier).toAlgHom
  let F : T.carrier ⊗[ℂ] X.carrier →ₐ[ℂ] X.carrier := (evalPoint X.carrier unitPoint).comp Ψ
  let s := baseSection X.carrier e
  have hΨb : ∀ f, Ψ (e (baseFunction f) ⊗ₜ 1) = 1 ⊗ₜ f := fun f ↦ toGraphRight_base e ν f
  have hΨf : ∀ η, Ψ (e (fibreFunction η) ⊗ₜ 1) = ν η := fun η ↦ toGraphRight_fibre e ν η
  have hΨx : ∀ x, Ψ (1 ⊗ₜ x) = x ⊗ₜ 1 := fun x ↦ toGraphRight_tmul_one e ν x
  have hFx : ∀ x, F (1 ⊗ₜ x) = x := fun x ↦ by simp [F, hΨx]
  have hΨs : ∀ u, Ψ (s u) = u := fun u ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x f =>
      have : s (x ⊗ₜ f) = (e (baseFunction f) ⊗ₜ 1) * (1 ⊗ₜ x) := by
        simp [s, baseSection_tmul]
      rw [this, map_mul, hΨb, hΨx]
      simp
  -- the moment ideal is the kernel of the restriction to the graph
  let I : Ideal (T.carrier ⊗[ℂ] X.carrier) := pairIdeal P i j
  let c : X.carrier ⊗[ℂ] T.carrier →ₐ[ℂ] T.carrier ⊗[ℂ] X.carrier :=
    (Algebra.TensorProduct.comm ℂ _ _).toAlgHom
  have hc : ∀ u, c (Algebra.TensorProduct.map (AlgHom.id ℂ _)
      (e.toAlgHom.comp Algebra.TensorProduct.includeLeft) u) = s u := fun u ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x f => rfl
  have hct : ∀ x t, c (x ⊗ₜ t) = t ⊗ₜ x := fun _ _ ↦ rfl
  have hμ : ∀ ξ, (P.action (i ())).comoment ξ + (P.action (j ())).comoment ξ =
      tL.comoment ξ ⊗ₜ[ℂ] (1 : X.carrier) + (1 : T.carrier) ⊗ₜ[ℂ] m.comoment ξ := fun ξ ↦
    congrArg₂ (· + ·) (prod_comoment_inl (X := T) (Y := X) (.inl ()) ξ)
      (prod_comoment_inr (X := T) (Y := X) a ξ)
  have hgen : ∀ η,
      s (m.coaction.coact (m.comoment η)) + e (fibreFunction η) ⊗ₜ 1 ∈ I := fun η ↦ by
    have hle : (m.tensor tL).zeroFibreIdeal ≤ I.comap c := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨ξ, rfl⟩
      refine Ideal.subset_span ⟨((), ξ), ?_⟩
      rw [HamiltonianAction.tensor_comoment, map_add, hct, hct]
      exact (hμ ξ).trans (add_comm _ _)
    have h : c _ ∈ I := hle (HamiltonianAlgebra.fibre_add_mem_zeroFibreIdeal m tL e hLμ η)
    rwa [map_add, hc] at h
  have hsec : ∀ z, z - s (Ψ z) ∈ I := fun z ↦ by
    rw [← Ideal.Quotient.eq]
    refine (DFunLike.congr_fun (cotangentProduct_algHom_ext e
      (F := ((Ideal.Quotient.mkₐ ℂ I).comp s).comp Ψ) (F' := Ideal.Quotient.mkₐ ℂ I)
      (fun f ↦ ?_) (fun η ↦ ?_) fun x ↦ ?_) z).symm
    · simp only [AlgHom.comp_apply, hΨb, s, baseSection_tmul, Ideal.Quotient.mkₐ_eq_mk]
    · simp only [AlgHom.comp_apply, hΨf, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq, show ν η = -m.coaction.coact (m.comoment η) from rfl, map_neg,
        ← neg_add', neg_mem_iff]
      exact hgen η
    · simp [hΨx, s, baseSection_tmul, baseFunction, ← Algebra.TensorProduct.one_def]
  have hFI : ∀ z ∈ I.radical, F z = 0 := fun z ⟨n, hn⟩ ↦ by
    have hle : I ≤ RingHom.ker F := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨⟨-, ξ⟩, rfl⟩
      refine (congrArg F (hμ ξ)).trans ?_
      show F (tL.comoment ξ ⊗ₜ 1 + 1 ⊗ₜ m.comoment ξ) = 0
      have key : F (e (e.symm (tL.comoment ξ)) ⊗ₜ 1) = SymmetricAlgebra.lift
          ((evalPoint X.carrier unitPoint).toLinearMap ∘ₗ ν)
          (restrictFibre unitPoint (e.symm (tL.comoment ξ))) :=
        evalPoint_toGraphRight e ν unitPoint _
      rw [e.apply_symm_apply, hLμ, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, hν, ← m.act_comoment_adjoint] at key
      rw [map_add, key, hFx, show pointInv (unitPoint (G := G)) = unitPoint from
        congrArg ofConv inv_one, m.act_unitPoint, m.act_unitPoint, neg_add_cancel]
    exact eq_zero_of_pow_eq_zero (show F z ^ n = 0 from (map_pow F z n).symm.trans (hle hn))
  -- the diagonal copy moves the graph along `G`
  let D : G.Point → (T.carrier ⊗[ℂ] X.carrier →ₐ[ℂ] T.carrier ⊗[ℂ] X.carrier) := fun g ↦
    Algebra.TensorProduct.map (tL.act g) (m.act g)
  have hD : ∀ g, pairAct P i j () g = D g := fun g ↦
    (congrArg₂ AlgHom.comp (prod_act_inl (X := T) (Y := X) (.inl ()) g)
      (prod_act_inr (X := T) (Y := X) a g)).trans
      (Algebra.TensorProduct.map_comp (tL.act g) (AlgHom.id ℂ _) (AlgHom.id ℂ _) (m.act g)).symm
  let S : Subalgebra ℂ (T.carrier ⊗[ℂ] X.carrier) := pairInvariants P i j
  have hS : ∀ z, z ∈ S ↔ ∀ g, D g z = z := fun z ↦ mem_pairInvariants.trans
    ⟨fun h g ↦ (DFunLike.congr_fun (hD g) z).symm.trans (h () g),
      fun h _ g ↦ (DFunLike.congr_fun (hD g) z).trans (h g)⟩
  have hact : ∀ g z, Ψ (D g z) =
      Algebra.TensorProduct.map (m.act g) (leftShift (pointInv g)) (Ψ z) := fun g z ↦ by
    refine DFunLike.congr_fun (cotangentProduct_algHom_ext e (F := Ψ.comp (D g))
      (F' := (Algebra.TensorProduct.map (m.act g) (leftShift (pointInv g))).comp Ψ)
      (fun f ↦ ?_) (fun η ↦ ?_) fun x ↦ ?_) z
    · simp [D, hLb, hΨb]
    · simp only [D, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, map_one, hLf, hΨf]
      refine evalPoint_ext fun h ↦ ?_
      rw [evalPoint_map, hν, hν, map_neg, m.act_act, neg_inj]
      refine congrArg (fun p ↦ m.act p (m.comoment η)) (congrArg ofConv ?_)
      show toConv h = toConv g * toConv (h.comp (leftShift (pointInv g)))
      rw [toConv_comp_leftShift, mul_inv_cancel_left]
    · simp [D, hΨx]
  have hker : ∀ z ∈ S, F z = 0 → z ∈ I.radical := fun z hz hz0 ↦ by
    refine Ideal.le_radical ?_
    have h : Ψ z = 0 := evalPoint_ext fun h ↦ by
      conv_lhs => rw [← (hS z).1 hz h, hact, evalPoint_map]
      rw [show h.comp (leftShift (pointInv h)) = unitPoint from AlgHom.ext fun f ↦ by
        rw [AlgHom.comp_apply, apply_leftShift_pointInv, inv_mul_cancel]; rfl]
      exact (congrArg (m.act h) hz0).trans ((map_zero _).trans (map_zero _).symm)
    simpa [h] using hsec z
  -- the extension of a function on `X`
  let L : X.carrier →ₐ[ℂ] T.carrier ⊗[ℂ] X.carrier := s.comp m.coactAlgHom
  have hev : ∀ h u, evalPoint _ h (m.coactAlgHom u) = m.act h u := fun h u ↦ m.evalPoint_coact h u
  have hFL : ∀ u, F (L u) = u := fun u ↦ by
    simp only [F, L, AlgHom.comp_apply, hΨs, hev, m.act_unitPoint]
  have hL : ∀ u, L u ∈ S := fun u ↦ (hS _).2 fun g ↦ by
    have h1 : ∀ w, D g (s w) =
        s (Algebra.TensorProduct.map (m.act g) (leftShift (pointInv g)) w) := fun w ↦ by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul x f => simp [D, s, baseSection_tmul, hLb]
    refine (h1 _).trans (congrArg s (evalPoint_ext fun h ↦ ?_))
    rw [evalPoint_map]
    refine (congrArg (m.act g) (hev _ u)).trans (Eq.trans ?_ (hev h u).symm)
    rw [m.act_act]
    refine congrArg (fun p ↦ m.act p u) (congrArg ofConv ?_)
    show toConv g * toConv (h.comp (leftShift (pointInv g))) = toConv h
    rw [toConv_comp_leftShift, mul_inv_cancel_left]
  have hsubL : ∀ z ∈ S, z - L (F z) ∈ I.radical := fun z hz ↦
    hker _ (sub_mem hz (hL _)) (by rw [map_sub, hFL, sub_self])
  let B := T.poisson.tensorProduct X.poisson
  have hbase : ∀ u v, F (B.bracket (s u) (s v)) =
      X.poisson.bracket (evalPoint _ unitPoint u) (evalPoint _ unitPoint v) := fun u v ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
    | tmul x f =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v v' hv hv' => simp only [map_add, hv, hv']
      | tmul x' f' =>
        simp only [B, s, baseSection_tmul, PoissonAlgebra.tensorProduct,
          PoissonAlgebra.tensorProductBracket_tmul, hbb, zero_tmul, zero_add]
        rw [show e (baseFunction f) * e (baseFunction f') = e (baseFunction (f * f')) by
          simp [← map_mul], ← baseSection_tmul]
        simp [F, s, hΨs, smul_smul, mul_comm]
  have hBrad : ∀ z ∈ S, ∀ w v, w - v ∈ I.radical → F (B.bracket z w) = F (B.bracket z v) :=
    fun z hz w v hw ↦ sub_eq_zero.mp (by
      rw [← map_sub, ← map_sub]
      exact hFI _ (bracket_mem_radical hij hz hw))
  have hleg : ∀ b k, leg b ≠ i k ∧ leg b ≠ j k := fun b k ↦ by
    by_cases h : b = a <;> simp [leg, i, j, h]
  have hbracket : ∀ z w, z ∈ S → w ∈ S → F (B.bracket z w) = X.poisson.bracket (F z) (F w) :=
    fun z w hz hw ↦ by
    rw [hBrad z hz w _ (hsubL w hw), B.bracket_swap, map_neg, hBrad _ (hL _) z _ (hsubL z hz),
      ← map_neg, ← B.bracket_swap]
    refine (hbase _ _).trans ?_
    exact congrArg₂ (fun p q ↦ X.poisson.bracket p q) ((hev _ _).trans (m.act_unitPoint _))
      ((hev _ _).trans (m.act_unitPoint _))
  refine ⟨F.comp (Subalgebra.val S), ⟨fun u ↦ ⟨⟨L u, hL u⟩, hFL u⟩, fun z ↦
    ⟨hker _ z.2, hFI z.1⟩⟩, fun z w ↦ ?_, fun b g z ↦ ?_, fun b ξ ↦ ?_⟩
  · refine ⟨⟨_, bracket_mem_pairInvariants z.2 w.2⟩, rfl, ?_⟩
    exact hbracket z.1 w.1 z.2 w.2
  · refine ⟨⟨_, act_mem_pairInvariants (fun k ↦ hleg b k) g z.2⟩, rfl, ?_⟩
    let Q : T.carrier ⊗[ℂ] X.carrier →ₐ[ℂ] T.carrier ⊗[ℂ] X.carrier := (P.action (leg b)).act g
    show F (Q z.1) = (X.action b).act g (F z.1)
    have h1 : ∀ w v, w - v ∈ I.radical → F (Q w) = F (Q v) := fun w v hw ↦ sub_eq_zero.mp (by
      rw [← map_sub, ← map_sub]
      exact hFI _ (act_mem_radical (fun k ↦ hleg b k) g hw))
    rw [h1 _ _ (hsubL _ z.2)]
    by_cases hb : b = a
    · have hQ : Q = Algebra.TensorProduct.map (tR.act g) (AlgHom.id ℂ _) :=
        (congrArg (fun l ↦ (P.action l).act g) (if_pos hb)).trans
          (prod_act_inl (X := T) (Y := X) (.inr ()) g)
      have h2 : ∀ w, F (Q (s w)) = evalPoint _ g w := fun w ↦ by
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul x f =>
          rw [hQ, baseSection_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hRb,
            ← baseSection_tmul]
          simp only [F, AlgHom.comp_apply, evalPoint_tmul]
          rw [hΨs, evalPoint_tmul, apply_rightShift, toConv_unitPoint, one_mul]
      rw [hb]
      exact (h2 _).trans (hev g _)
    · have hQ : Q = Algebra.TensorProduct.map (AlgHom.id ℂ _) ((X.action b).act g) :=
        (congrArg (fun l ↦ (P.action l).act g) (if_neg hb)).trans
          (prod_act_inr (X := T) (Y := X) b g)
      have h2 : F.comp Q = ((X.action b).act g).comp F := by
        refine cotangentProduct_algHom_ext e (fun f ↦ ?_) (fun η ↦ ?_) fun x ↦ ?_
        · simp [F, hQ, hΨb]
        · simp only [F, hQ, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, map_one,
            AlgHom.id_apply, hΨf, hν, map_neg, m.act_unitPoint]
          exact congrArg Neg.neg (X.act_comoment b a hb g η).symm
        · simp [F, hQ, hΨx]
      exact (DFunLike.congr_fun h2 _).trans (congrArg ((X.action b).act g) (hFL _))
  · refine ⟨⟨_, comoment_mem_pairInvariants (fun k ↦ hleg b k) ξ⟩, rfl, ?_⟩
    show F ((P.action (leg b)).comoment ξ) = (X.action b).comoment ξ
    by_cases hb : b = a
    · refine (congrArg F ((congrArg (fun l ↦ (P.action l).comoment ξ) (if_pos hb)).trans
        (prod_comoment_inl (X := T) (Y := X) (.inr ()) ξ))).trans ?_
      show F (tR.comoment ξ ⊗ₜ 1) = _
      rw [hRμ, neg_tmul, map_neg, hb]
      simp [F, hΨf, hν, m]
      exact m.act_unitPoint _
    · exact (congrArg F ((congrArg (fun l ↦ (P.action l).comoment ξ) (if_neg hb)).trans
        (prod_comoment_inr (X := T) (Y := X) b ξ))).trans (hFx _)

open scoped Classical in
/-- **The cotangent bundle is a unit for joins**: joining the left copy of `G` to the leg `a` of a
reduced algebra gives this algebra, the right copy, read through the involution, taking the place
of `a`. -/
theorem isJoin_cotangent [Algebra.Smooth ℂ G.functions] (θ : GroupInvolution G)
    {T : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ G}
    (hT : (twist θ T Sum.isRight).split.IsCotangent)
    (X : HamiltonianAlgebra fun _ : α ↦ G) [IsReduced X.carrier] (a : α) :
    IsJoin θ T X (Sum.inl ()) a (fun b ↦ if b = a then Sum.inl (Sum.inr ()) else Sum.inr b) X := by
  have h := IsContraction.of_isomorphic_source
    (isContraction_cotangent hT (twist θ X fun b ↦ decide (b = a)) a)
    (twist_prod θ T X (Sum.elim Sum.isRight fun b ↦ decide (b = a)))
  refine IsContraction.of_isomorphic (IsContraction.twist_congr θ h
    (t' := mark fun _ : Unit ↦ Sum.inr a) (s := fun b ↦ decide (b = a)) (fun _ ↦ ?_) fun b ↦ ?_)
    (twist_twist_self θ X _)
  · simp [mark]
  · by_cases hb : b = a <;> simp [mark, hb, Ne.symm]

end GarsideBaxter.MooreTachikawa
