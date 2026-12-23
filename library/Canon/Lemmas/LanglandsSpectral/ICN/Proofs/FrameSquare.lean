import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.HigherCat.HomotopyPullbackComparison
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.LanglandsSpectral.ICN.FrameDiagram
import Canon.Lemmas.LanglandsSpectral.ICN.ConnectedDeformations
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ChartSplit
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramAdjunction
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramDiscrete
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramLocality
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.PoleDeformations

/-!
# The dual numbers of a frame as a fibre product

For a function `h` that is no zero divisor the dual numbers of a chart are the fibre product of
the dual numbers scaled by `h` and the chart over the polar quotient.  So maps out of the diagram
of a frame and a field into a classifying stack are maps out of it without the frame.

## Main results

* `LanglandsSpectral.isWeakEquivalence_fibre_diagramRestrict_of_initial`
* `LanglandsSpectral.isWeakEquivalence_fibre_frameless`
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat
open LanglandsStatement TrivSqZeroExt
open scoped TensorProduct
open SSet (overFibreMap)
open HigherCat (IsWeakEquivalence IsHomotopyPullback)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

section

variable {J J' : Type (u + 1)} [Category.{u} J] [Category.{u} J'] [Quiver.IsThin J]
  [Quiver.IsThin J'] {F : J ⥤ ReductionPoint X} {F' : J' ⥤ ReductionPoint X}

omit [CharZero k] in
/-- Restriction to a part with the same least vertex is a weak equivalence. -/
theorem isWeakEquivalence_fibre_diagramRestrict_of_initial (Z : Prestack k) (Φ : J' ⥤ J)
    (h : Φ ⋙ F = F') {a : J'} (ha' : ∀ w, Nonempty (a ⟶ w))
    (ha : ∀ w, Nonempty (Φ.obj a ⟶ w)) (s : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    IsWeakEquivalence (overFibreMap (diagramRestrict Z Φ h) s) := by
  let P : ObjectProperty J' := fun w => w = a
  let R : J' ⥤ P.FullSubcategory := (Functor.const J').obj ⟨a, rfl⟩
  let R' : J ⥤ P.FullSubcategory := (Functor.const J).obj ⟨a, rfl⟩
  let adj : P.ι ⊣ R := Adjunction.mkOfUnitCounit
    { unit := { app := fun v => eqToHom (ObjectProperty.FullSubcategory.ext v.property)
                naturality := fun _ _ _ => Subsingleton.elim _ _ }
      counit := { app := fun w => (ha' w).some, naturality := fun _ _ _ => Subsingleton.elim _ _ }
      left_triangle := NatTrans.ext (funext fun _ => Subsingleton.elim _ _)
      right_triangle := NatTrans.ext (funext fun _ => Subsingleton.elim _ _) }
  let adj' : P.ι ⋙ Φ ⊣ R' := Adjunction.mkOfUnitCounit
    { unit := { app := fun v => eqToHom (ObjectProperty.FullSubcategory.ext v.property)
                naturality := fun _ _ _ => Subsingleton.elim _ _ }
      counit := { app := fun w => (ha w).some, naturality := fun _ _ _ => Subsingleton.elim _ _ }
      left_triangle := NatTrans.ext (funext fun _ => Subsingleton.elim _ _)
      right_triangle := NatTrans.ext (funext fun _ => Subsingleton.elim _ _) }
  have h₁ := isWeakEquivalence_fibre_diagramRestrict_of_adjunction Z adj (rfl : _ = P.ι ⋙ F') s
  have h₂ := isWeakEquivalence_fibre_diagramRestrict_of_adjunction (F := F) Z adj'
    (congrArg (P.ι ⋙ ·) h) s
  rw [← PoleChart.overFibreMap_diagramRestrict_comp Z s h (rfl : _ = P.ι ⋙ F')
    (congrArg (P.ι ⋙ ·) h) rfl] at h₂
  exact HigherCat.IsWeakEquivalence.of_comp_right h₁ h₂

end

/-- The vertices other than the second copy of the chart. -/
abbrev IsFirstCopyVertex : ObjectProperty FrameVertex.{u} := fun v => v ≠ .chart'

/-- The vertices other than the first copy of the chart. -/
abbrev IsSecondCopyVertex : ObjectProperty FrameVertex.{u} := fun v => v ≠ .chart

/-- The vertices other than the frame. -/
abbrev IsFramelessVertex : ObjectProperty FrameVertex.{u} := fun v => v ≠ .frame

instance : Quiver.IsThin FrameVertex.{u} := fun v w =>
  inferInstanceAs (Subsingleton (FrameArrow v w))

/-- The first copy of the chart is under all but the second. -/
theorem nonempty_chart_hom (w : FrameVertex.{u}) (hw : w ≠ .chart') :
    Nonempty (FrameVertex.chart ⟶ w) := by
  cases w <;>
    first
      | (exact absurd rfl hw)
      | (exact ⟨FrameArrow.id_chart⟩)
      | (exact ⟨FrameArrow.chart_frame⟩)
      | (exact ⟨FrameArrow.chart_dual⟩)
      | (exact ⟨FrameArrow.chart_base⟩)
      | (exact ⟨FrameArrow.chart_polar⟩)

/-- The second copy of the chart is under all but the first. -/
theorem nonempty_chart'_hom (w : FrameVertex.{u}) (hw : w ≠ .chart) :
    Nonempty (FrameVertex.chart' ⟶ w) := by
  cases w <;>
    first
      | (exact absurd rfl hw)
      | (exact ⟨FrameArrow.id_chart'⟩)
      | (exact ⟨FrameArrow.chart'_frame⟩)
      | (exact ⟨FrameArrow.chart'_dual⟩)
      | (exact ⟨FrameArrow.chart'_base⟩)
      | (exact ⟨FrameArrow.chart'_polar⟩)

variable {A : Type u} [CommRing A] [Algebra k A] (h : A)

omit [CharZero k] in
/-- **The dual numbers of a frame are a fibre product**, also after tensoring with an algebra. -/
theorem exists_of_framePolar (hh : IsSMulRegular A h) (R : Type u) [CommRing R] [Algebra k R] :
    let ν := Algebra.TensorProduct.map (AlgHom.id k R) (scaledHom (AlgHom.id k A) h)
    let f := Algebra.TensorProduct.map (AlgHom.id k R) (fstHom k A A)
    let μ := Algebra.TensorProduct.map (AlgHom.id k R)
      (Ideal.Quotient.mkₐ k (Ideal.span {(inr h : DualNumber A)}))
    let ι := Algebra.TensorProduct.map (AlgHom.id k R) (toFramePolar (k := k) h)
    (∀ z, f (Algebra.TensorProduct.map (AlgHom.id k R) (inlAlgHom k A A) z) = z) ∧
    (∀ x y, ν x = ν y → f x = f y → x = y) ∧
      (∀ x₁ x₂, μ x₁ = ι x₂ → ∃ x, ν x = x₁ ∧ f x = x₂) ∧
      Function.Surjective μ ∧ IsNilpotent (RingHom.ker μ.toRingHom) := by
  intro ν f μ ι
  let q := Ideal.Quotient.mkₐ k (Ideal.span {(inr h : DualNumber A)})
  let s := scaledHom (AlgHom.id k A) h
  let b := Algebra.TensorProduct.map (AlgHom.id k R) (inlAlgHom k A A)
  -- the two projections are jointly injective
  have hj : Function.Injective (s.toLinearMap.prod (fstHom k A A).toLinearMap) := fun x y e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    refine TrivSqZeroExt.ext e₂ (hh ?_)
    simpa [s, scaledHom] using congrArg TrivSqZeroExt.snd e₁
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 hj)
  have hsplit : ∀ z, z = (l ∘ₗ LinearMap.inl k _ _).lTensor R (ν z) +
      (l ∘ₗ LinearMap.inr k _ _).lTensor R (f z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, add_add_add_comm, ← hx, ← hy]
    | tmul r x =>
      simp only [ν, f, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, LinearMap.lTensor_tmul,
        LinearMap.comp_apply, ← TensorProduct.tmul_add, ← map_add]
      exact congrArg (r ⊗ₜ[k] ·) (by simpa [s] using (DFunLike.congr_fun hl x).symm)
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  -- the kernel of the polar quotient comes from the frame
  let c : A →ₗ[k] DualNumber A := (inrHom A A).restrictScalars k
  have hexact : Function.Exact (s.toLinearMap ∘ₗ c) q.toLinearMap := by
    intro x
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hx)
      exact ⟨y.fst, by ext <;> simp [s, c, scaledHom, mul_comm]⟩
    · rintro ⟨y, rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2
        ⟨inl y, by ext <;> simp [s, c, scaledHom, mul_comm]⟩)
  have hfb : ∀ z, f (b z) = z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul r a => simp [f, b]
  have hfc : ∀ z, f (c.lTensor R z) = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | tmul r a => simp [f, c]
  have hμ : ∀ z, μ z = q.toLinearMap.lTensor R z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul r a => simp [μ, q]
  have hμν : ∀ z, μ (ν z) = ι (f z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r a =>
      simp only [μ, ν, ι, f, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
      exact congrArg (r ⊗ₜ[k] ·) (DFunLike.congr_fun (mkₐ_comp_scaledHom (k := k) h) a)
  have hνc : ∀ z, ν (c.lTensor R z) = (s.toLinearMap ∘ₗ c).lTensor R z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r a => simp [ν, s]
  refine ⟨hfb, fun x y h₁ h₂ => by rw [hsplit x, hsplit y, h₁, h₂], fun x₁ x₂ e => ?_,
    Algebra.TensorProduct.map_surjective _ _ Function.surjective_id hq, ?_⟩
  · have h0 : q.toLinearMap.lTensor R (x₁ - ν (b x₂)) = 0 := by
      rw [← hμ, map_sub, hμν, hfb, e, sub_self]
    obtain ⟨y, hy⟩ := (lTensor_exact R hexact hq _).1 h0
    refine ⟨b x₂ + c.lTensor R y, ?_, ?_⟩
    · rw [map_add, hνc, hy, add_sub_cancel]
    · rw [map_add, hfb, hfc, add_zero]
  · refine ⟨2, le_bot_iff.1 ?_⟩
    rw [Submodule.pow_succ, Submodule.pow_one, Ideal.mul_le]
    intro z hz z' hz'
    obtain ⟨y, rfl⟩ := (lTensor_exact R hexact hq z).1 ((hμ z).symm.trans hz)
    obtain ⟨y', rfl⟩ := (lTensor_exact R hexact hq z').1 ((hμ z').symm.trans hz')
    rw [Ideal.mem_bot]
    clear hz hz'
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add a a' ha ha' => rw [map_add, add_mul, ha, ha', add_zero]
    | tmul r a =>
      induction y' using TensorProduct.induction_on with
      | zero => simp
      | add a₁ a₂ ha₁ ha₂ => rw [map_add, mul_add, ha₁, ha₂, add_zero]
      | tmul r' a' =>
        have e : (s.toLinearMap ∘ₗ c) a * (s.toLinearMap ∘ₗ c) a' = 0 := by
          ext <;> simp [s, c, scaledHom]
        rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, e,
          TensorProduct.tmul_zero]

variable [Algebra.FiniteType k A] (j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X)
  {D' D₀ : Derivation k A A} (hD : ∀ a, D₀ a = h * D' a)

/-- The diagram without the frame. -/
abbrev framelessDiagram : IsFramelessVertex.{u}.FullSubcategory ⥤ ReductionPoint X :=
  IsFramelessVertex.ι ⋙ frameDiagram j h hD

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {BG : DerivedGeometry.Prestack k}
  (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
  (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
    (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
      (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
      (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
      ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
      ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
  (hZ : IsPostnikovLocal BG.obj) (hi : ∀ n : ℕ, InjectiveOnShift BG.obj n)

include hψ hZ hi in
/-- **The frame can be left out.** -/
theorem isWeakEquivalence_fibre_frameless (hh : IsSMulRegular A h)
    (s : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    IsWeakEquivalence (overFibreMap (diagramRestrict BG IsFramelessVertex.{u}.ι
      (rfl : _ = framelessDiagram h j hD)) s) := by
  have := animatedAlgebras.quasicategory k
  let K := frameDiagram j h hD
  let O := IsFramelessVertex.{u}
  let P := IsFirstCopyVertex.{u}
  let Q := IsSecondCopyVertex.{u}
  let P' : ObjectProperty O.FullSubcategory := fun v => P v.obj
  let Q' : ObjectProperty O.FullSubcategory := fun v => Q v.obj
  have hne : (FrameVertex.chart' : FrameVertex.{u}) ≠ .chart := by simp
  have hK := isHomotopyPullback_fibre_diagramRestrict K P Q BG
    (fun x y f hx => by
      change FrameArrow x y at f
      cases f <;> simp [P, Q] at hx ⊢)
    (fun x y f hx => by
      change FrameArrow x y at f
      cases f <;> simp [P, Q] at hx ⊢) s
  have hO := isHomotopyPullback_fibre_diagramRestrict (O.ι ⋙ K) P' Q' BG
    (fun x y f hx => by
      obtain ⟨x, hx'⟩ := x
      obtain ⟨y, hy'⟩ := y
      obtain ⟨f⟩ := f
      change FrameArrow x y at f
      cases f <;> simp [P', Q', P, Q] at hx ⊢)
    (fun x y f hx => by
      obtain ⟨x, hx'⟩ := x
      obtain ⟨y, hy'⟩ := y
      obtain ⟨f⟩ := f
      change FrameArrow x y at f
      cases f <;> simp [P', Q', P, Q] at hx ⊢) s
  let ΦP : P'.FullSubcategory ⥤ P.FullSubcategory := P.lift (P'.ι ⋙ O.ι) fun v => v.property
  let ΦQ : Q'.FullSubcategory ⥤ Q.FullSubcategory := Q.lift (Q'.ι ⋙ O.ι) fun v => v.property
  let ΦR : (P' ⊓ Q').FullSubcategory ⥤ (P ⊓ Q).FullSubcategory :=
    (P ⊓ Q).lift ((P' ⊓ Q').ι ⋙ O.ι) fun v => v.property
  refine IsHomotopyPullback.isWeakEquivalence_of_map hK hO
    (α := overFibreMap (diagramRestrict (F := P.ι ⋙ K) BG ΦP (rfl : _ = P'.ι ⋙ O.ι ⋙ K)) s)
    (β := overFibreMap (diagramRestrict (F := Q.ι ⋙ K) BG ΦQ (rfl : _ = Q'.ι ⋙ O.ι ⋙ K)) s)
    (γ := overFibreMap (diagramRestrict (F := (P ⊓ Q).ι ⋙ K) BG ΦR
      (rfl : _ = (P' ⊓ Q').ι ⋙ O.ι ⋙ K)) s) ?_ ?_ ?_
    (PoleChart.overFibreMap_diagramRestrict_comm BG s _ _ _ _ rfl)
    (PoleChart.overFibreMap_diagramRestrict_comm BG s _ _ _ _ rfl)
    (PoleChart.overFibreMap_diagramRestrict_comm BG s _ _ _ _ rfl)
    (PoleChart.overFibreMap_diagramRestrict_comm BG s _ _ _ _ rfl)
  · exact isWeakEquivalence_fibre_diagramRestrict_of_initial BG ΦP _
      (a := ⟨⟨.chart, by simp [O]⟩, hne.symm⟩)
      (fun w => ((nonempty_chart_hom _ w.property).map (ObjectProperty.homMk ·)).map
        (ObjectProperty.homMk ·))
      (fun w => (nonempty_chart_hom _ w.property).map (ObjectProperty.homMk ·)) s
  · exact isWeakEquivalence_fibre_diagramRestrict_of_initial BG ΦQ _
      (a := ⟨⟨.chart', by simp [O]⟩, hne⟩)
      (fun w => ((nonempty_chart'_hom _ w.property).map (ObjectProperty.homMk ·)).map
        (ObjectProperty.homMk ·))
      (fun w => (nonempty_chart'_hom _ w.property).map (ObjectProperty.homMk ·)) s
  · let a : (P' ⊓ Q').FullSubcategory := ⟨⟨.dual, by simp [O]⟩, by simp [P', Q', P, Q]⟩
    let b : (P' ⊓ Q').FullSubcategory := ⟨⟨.base, by simp [O]⟩, by simp [P', Q', P, Q]⟩
    let m : (P' ⊓ Q').FullSubcategory := ⟨⟨.polar, by simp [O]⟩, by simp [P', Q', P, Q]⟩
    let j₀ : (P ⊓ Q).FullSubcategory := ⟨.frame, by simp [P, Q]⟩
    have hframe : ∀ v : (P ⊓ Q).FullSubcategory, Nonempty (j₀ ⟶ v) := fun v => by
      obtain ⟨v, hv, hv'⟩ := v
      cases v <;> first
        | (exact absurd rfl hv)
        | (exact absurd rfl hv')
        | (exact ⟨ObjectProperty.homMk FrameArrow.id_frame⟩)
        | (exact ⟨ObjectProperty.homMk FrameArrow.frame_dual⟩)
        | (exact ⟨ObjectProperty.homMk FrameArrow.frame_base⟩)
        | (exact ⟨ObjectProperty.homMk FrameArrow.frame_polar⟩)
    have hcov : ∀ w : (P' ⊓ Q').FullSubcategory, Nonempty (a ⟶ w) ∨ Nonempty (b ⟶ w) := fun w => by
      obtain ⟨⟨w, hw⟩, hw', hw''⟩ := w
      cases w <;> first
        | (exact absurd rfl hw)
        | (exact absurd rfl hw')
        | (exact absurd rfl hw'')
        | (exact Or.inl ⟨ObjectProperty.homMk (ObjectProperty.homMk FrameArrow.id_dual)⟩)
        | (exact Or.inr ⟨ObjectProperty.homMk (ObjectProperty.homMk FrameArrow.id_base)⟩)
        | (exact Or.inl ⟨ObjectProperty.homMk (ObjectProperty.homMk FrameArrow.dual_polar)⟩)
    have hm : ∀ w : (P' ⊓ Q').FullSubcategory, Nonempty (a ⟶ w) → Nonempty (b ⟶ w) →
        Nonempty (m ⟶ w) := fun w ⟨f⟩ ⟨g⟩ => by
      obtain ⟨⟨w, hw⟩, hw'⟩ := w
      obtain ⟨⟨f⟩⟩ := f
      obtain ⟨⟨g⟩⟩ := g
      change FrameArrow .dual w at f
      change FrameArrow .base w at g
      cases f <;> cases g
      exact ⟨ObjectProperty.homMk (ObjectProperty.homMk FrameArrow.id_polar)⟩
    let ha : a ⟶ m := ObjectProperty.homMk (ObjectProperty.homMk FrameArrow.dual_polar)
    let hb : b ⟶ m := ObjectProperty.homMk (ObjectProperty.homMk FrameArrow.base_polar)
    have hj : IsInitial j₀ := IsInitial.ofUniqueHom (fun v => (hframe v).some)
      fun _ _ => Subsingleton.elim _ _
    have hX := (diagramStack ((P ⊓ Q).ι ⋙ K) BG).property
    have hY := (diagramStack ((P' ⊓ Q').ι ⋙ O.ι ⋙ K) BG).property
    refine PoleChart.isWeakEquivalence_overFibreMap_of_isEquivalenceOver hX hY
      (isEquivalenceOver_of_connectedDeformations (isEquivalence_toAnimated k) hX hY _
        (isPostnikovLocal_diagramStack _ hZ) (isPostnikovLocal_diagramStack _ hZ) (fun B hB => ?_)
        (fun n => injectiveOnShift_diagramStack _ BG hj (hi (n + 1)))
        fun n => by
          rw [Nat.cast_succ]
          exact injectiveOnShift_diagramStack_of_two _ ⟨ha⟩ ⟨hb⟩ hcov hm hZ hi n) s
    refine isWeakEquivalence_fibre_diagramRestrict_of_square ψ hψ hj ΦR rfl ha hb hcov hm
      (fun R => ?_) hB
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := exists_of_framePolar (k := k) h hh R
    intro v
    have ea : v.map (hj.to (ΦR.obj a)) = v.map (X := j₀) (Y := ΦR.obj a)
        (ObjectProperty.homMk FrameArrow.frame_dual) := congrArg v.map (Subsingleton.elim _ _)
    have eb : v.map (hj.to (ΦR.obj b)) = v.map (X := j₀) (Y := ΦR.obj b)
        (ObjectProperty.homMk FrameArrow.frame_base) := congrArg v.map (Subsingleton.elim _ _)
    rw [ea, eb]
    refine ⟨h₁, h₂, ⟨CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k R)
      (inlAlgHom k A A)), CommAlgCat.hom_ext (AlgHom.ext fun z => ?_)⟩, h₃, h₄⟩
    exact h₀ z

end LanglandsSpectral

end
