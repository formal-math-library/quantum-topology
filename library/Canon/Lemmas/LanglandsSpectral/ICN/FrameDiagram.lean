import Canon.Lemmas.LanglandsSpectral.ICN.PoleDiagram

/-!
# The diagram of a frame and a field divisible by an equation

Let a field on an affine chart be a frame times a function `h`.  The dual numbers of the frame map
to those of the field by `a + b ε ↦ a + h b ε` and to the chart by `ε ↦ 0`, over their common
polar quotient by `h ε`; with the two copies of the chart this is the diagram of the frame and the
field.  It contains the diagram of the frame and the diagram of the field with its polar part.

## Main definitions

* `LanglandsSpectral.FrameVertex`, `LanglandsSpectral.FrameArrow`: the shape.
* `LanglandsSpectral.frameDiagram j h D' D₀ hD`: the diagram.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry TrivSqZeroExt

noncomputable section

namespace LanglandsSpectral

open PoleChart (chartPoint chartPointHom)

/-- The algebras of the diagram of a frame and a field. -/
inductive FrameVertex : Type (u + 1)
  | chart | chart' | frame | dual | base | polar

/-- Its arrows. -/
inductive FrameArrow : FrameVertex.{u} → FrameVertex.{u} → Type u
  | id_chart : FrameArrow .chart .chart
  | id_chart' : FrameArrow .chart' .chart'
  | id_frame : FrameArrow .frame .frame
  | id_dual : FrameArrow .dual .dual
  | id_base : FrameArrow .base .base
  | id_polar : FrameArrow .polar .polar
  | chart_frame : FrameArrow .chart .frame
  | chart_dual : FrameArrow .chart .dual
  | chart_base : FrameArrow .chart .base
  | chart_polar : FrameArrow .chart .polar
  | chart'_frame : FrameArrow .chart' .frame
  | chart'_dual : FrameArrow .chart' .dual
  | chart'_base : FrameArrow .chart' .base
  | chart'_polar : FrameArrow .chart' .polar
  | frame_dual : FrameArrow .frame .dual
  | frame_base : FrameArrow .frame .base
  | frame_polar : FrameArrow .frame .polar
  | dual_polar : FrameArrow .dual .polar
  | base_polar : FrameArrow .base .polar

namespace FrameArrow

instance {v w : FrameVertex.{u}} : Subsingleton (FrameArrow v w) :=
  ⟨fun f g => by cases f <;> cases g <;> rfl⟩

/-- The identities. -/
def id : ∀ v : FrameVertex.{u}, FrameArrow v v
  | .chart => .id_chart
  | .chart' => .id_chart'
  | .frame => .id_frame
  | .dual => .id_dual
  | .base => .id_base
  | .polar => .id_polar

/-- Composition. -/
def comp {u' v w : FrameVertex.{u}} (f : FrameArrow u' v) (g : FrameArrow v w) :
    FrameArrow u' w := by
  cases f <;> cases g <;> constructor

instance : Category.{u} FrameVertex.{u} where
  Hom := FrameArrow
  id := FrameArrow.id
  comp := FrameArrow.comp
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

end FrameArrow

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
  (j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X) (h : A)

/-- The polar quotient of the dual numbers. -/
abbrev FramePolar : Type u :=
  DualNumber A ⧸ Ideal.span {(TrivSqZeroExt.inr h : DualNumber A)}

/-- The map of the chart to the polar quotient. -/
abbrev toFramePolar : A →ₐ[k] FramePolar h :=
  (Ideal.Quotient.mkₐ k _).comp (inlAlgHom k A A)

omit [CharZero k] [Algebra.FiniteType k A] in
/-- Modulo `h ε` only the value at `ε = 0` of a scaled element is left. -/
theorem mkₐ_comp_scaledHom :
    (Ideal.Quotient.mkₐ k (Ideal.span {(inr h : DualNumber A)})).comp
        (scaledHom (AlgHom.id k A) h) =
      (toFramePolar (k := k) h).comp (fstHom k A A) := by
  refine AlgHom.ext fun x => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨inl x.snd, ?_⟩)
  ext <;> simp [scaledHom, mul_comm]

omit [CharZero k] [Algebra.FiniteType k A] in
/-- Modulo `h ε` a field divisible by `h` is the inclusion. -/
theorem toFramePolar_eq {D' D₀ : Derivation k A A} (hD : ∀ a, D₀ a = h * D' a) :
    (Ideal.Quotient.mkₐ k (Ideal.span {(inr h : DualNumber A)})).comp (derivationHom D₀) =
      toFramePolar (k := k) h := by
  refine AlgHom.ext fun a => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨inl (D' a), ?_⟩)
  ext <;> simp [derivationHom, hD, mul_comm]

omit [CharZero k] [Algebra.FiniteType k A] in
/-- The value at `ε = 0` of `a + D a ε` is `a`. -/
theorem fstHom_comp_derivationHom (D : Derivation k A A) :
    (fstHom k A A).comp (derivationHom D) = AlgHom.id k A := by
  ext a
  simp [derivationHom]

/-- The point at a vertex. -/
def framePoint : FrameVertex.{u} → ReductionPoint X
  | .chart => chartPoint j A (AlgHom.id k _)
  | .chart' => chartPoint j A (AlgHom.id k _)
  | .base => chartPoint j A (AlgHom.id k _)
  | .frame => chartPoint j (DualNumber A) (inlAlgHom k _ _)
  | .dual => chartPoint j (DualNumber A) (inlAlgHom k _ _)
  | .polar => chartPoint j (FramePolar h) (toFramePolar h)

variable (D' D₀ : Derivation k A A)

/-- The map of points at an arrow. -/
def framePointMap : ∀ {v w : FrameVertex.{u}}, (v ⟶ w) → (framePoint j h v ⟶ framePoint j h w)
  | _, _, .id_chart => 𝟙 _
  | _, _, .id_chart' => 𝟙 _
  | _, _, .id_frame => 𝟙 _
  | _, _, .id_dual => 𝟙 _
  | _, _, .id_base => 𝟙 _
  | _, _, .id_polar => 𝟙 _
  | _, _, .chart_frame => chartPointHom (inlAlgHom k _ _) (AlgHom.id k _) (fun _ => rfl)
      (by simp [algHomEquivSpec_id])
  | _, _, .chart_dual => chartPointHom (inlAlgHom k _ _) (AlgHom.id k _) (fun _ => rfl)
      (by simp [algHomEquivSpec_id])
  | _, _, .chart_base => chartPointHom (AlgHom.id k _) (AlgHom.id k _) (fun _ => rfl)
      (by simp [algHomEquivSpec_id])
  | _, _, .chart_polar => chartPointHom (toFramePolar h) (AlgHom.id k _) (fun _ => rfl)
      (by simp [algHomEquivSpec_id])
  | _, _, .chart'_frame => chartPointHom (derivationHom D') (AlgHom.id k _)
      (mk_nilradical_derivationHom _) (by simp [algHomEquivSpec_id])
  | _, _, .chart'_dual => chartPointHom (derivationHom D₀) (AlgHom.id k _)
      (mk_nilradical_derivationHom _) (by simp [algHomEquivSpec_id])
  | _, _, .chart'_base => chartPointHom (AlgHom.id k _) (AlgHom.id k _) (fun _ => rfl)
      (by simp [algHomEquivSpec_id])
  | _, _, .chart'_polar => chartPointHom (toFramePolar h) (AlgHom.id k _) (fun _ => rfl)
      (by simp [algHomEquivSpec_id])
  | _, _, .frame_dual => chartPointHom (scaledHom (AlgHom.id k A) h) (AlgHom.id k _)
      (fun a => congrArg _ (by ext <;> simp [scaledHom])) (by simp [algHomEquivSpec_id])
  | _, _, .frame_base => chartPointHom (fstHom k A A) (AlgHom.id k _)
      (fun a => congrArg _ (fst_inl A a)) (by simp [algHomEquivSpec_id])
  | _, _, .frame_polar => chartPointHom ((toFramePolar h).comp (fstHom k A A)) (AlgHom.id k _)
      (fun a => congrArg (fun b => Ideal.Quotient.mk (nilradical (FramePolar h))
        (toFramePolar (k := k) h b)) (fst_inl A a)) (by simp [algHomEquivSpec_id])
  | _, _, .dual_polar => chartPointHom (Ideal.Quotient.mkₐ k _) (AlgHom.id k _) (fun _ => rfl)
      (by simp [algHomEquivSpec_id])
  | _, _, .base_polar => chartPointHom (toFramePolar h) (AlgHom.id k _) (fun _ => rfl)
      (by simp [algHomEquivSpec_id])

variable {D' D₀} (hD : ∀ a, D₀ a = h * D' a)

/-- **The diagram of a frame and a field divisible by an equation.** -/
def frameDiagram : FrameVertex.{u} ⥤ ReductionPoint X where
  obj := framePoint j h
  map := framePointMap j h D' D₀
  map_id v := by cases v <;> rfl
  map_comp f g := by
    change FrameArrow _ _ at f g
    cases f <;> cases g <;>
      refine CategoryOfElements.ext _ _ _ (ObjectProperty.hom_ext _ (CommAlgCat.hom_ext ?_)) <;>
      first
        | rfl
        | exact (toFramePolar_eq h hD).symm
        | exact (mkₐ_comp_scaledHom h).symm
        | exact (scaledHom_comp_inlAlgHom (AlgHom.id k A) h).symm
        | exact ((scaledHom_comp_derivationHom (AlgHom.id k A) h D' D₀ hD).trans
            (AlgHom.comp_id _)).symm
        | exact (fstHom_comp_derivationHom D').symm
        | exact ((congrArg (toFramePolar (k := k) h).comp (fstHom_comp_derivationHom D')).trans
            (AlgHom.comp_id _)).symm

end LanglandsSpectral

end
