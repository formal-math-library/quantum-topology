/-
Lasagna algebras for links in all 3-spheres restrict to lasagna algebras for links in `S³`.
-/
import Canon.Lemmas.Lasagna.EverySphere.Proofs.UnitBall

/-!
# Restriction of lasagna algebras to the standard 3-sphere

A lasagna algebra for links in all oriented 3-spheres and diagrams in all 4-balls restricts to one
for links in `S³` and diagrams in the unit ball, and is its extension. With the extension of
lasagna algebras for links in `S³`, the two notions are the same.

## Main results

* `Lasagna.SphereAlgebra.restrictExtension`: an algebra is the extension of its restriction.
* `Lasagna.SphereAlgebra.Extension.existsUnique_linearEquiv`: uniqueness of the restriction.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function FurtherTheorems.LinksInSpheres

noncomputable section

namespace Lasagna

universe v v₁ v₂ w

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace SphereAlgebra

variable {R : Type w} [CommRing R] {N : ℕ} (𝓛 : SphereAlgebra.{v} R N)

/-- **The map of a diagram of the unit ball** in a lasagna algebra for links in all 3-spheres. -/
theorem exists_unitValue {ι : Type} [Fintype ι] [LinearOrder ι] {L : ι → SphereLink}
    {T : SphereLink} (D₀ : Diagram L T) (d : ι → ℤ × ℤ) :
    ∃ m : MultilinearMap R (fun i => 𝓛.space (ofSphereLink (L i)) (d i))
        (𝓛.space (ofSphereLink T) (D₀.surface.degree N d)),
      ∀ {B : FourBall} {X : ι → LinkInSphere} {Y : LinkInSphere} (D : BallDiagram B X Y)
        {j : B.carrier → E4} {g : ∀ i, (X i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
        {g₀ : Y.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (h : D.IsReading j g g₀ D₀)
        (v : ∀ i, 𝓛.space (X i) (d i)),
        DirectSum.of (fun p => 𝓛.space (ofSphereLink T) p) (D.surface.degree N d)
            (𝓛.transport (Y := ofSphereLink T) g₀ h.outer.1 h.outer.2.1 _ (𝓛.evaluate D d v)) =
          DirectSum.of (fun p => 𝓛.space (ofSphereLink T) p) (D₀.surface.degree N d)
            (m fun i => 𝓛.transport (Y := ofSphereLink (L i)) (g i) (h.inner i).1 (h.inner i).2.1
              (d i) (v i)) := by
  obtain ⟨E, hE⟩ := D₀.exists_isReading
  obtain ⟨m, hm⟩ : ∃ m : MultilinearMap R (fun i => 𝓛.space (ofSphereLink (L i)) (d i))
      (𝓛.space (ofSphereLink T) (D₀.surface.degree N d)), ∀ v,
      DirectSum.of (fun p => 𝓛.space (ofSphereLink T) p) _ (m v) =
        DirectSum.of (fun p => 𝓛.space (ofSphereLink T) p) _ (𝓛.evaluate E d v) := by
    rw [hE.degree_eq N d]
    exact ⟨𝓛.evaluate E d, fun _ => rfl⟩
  refine ⟨m, fun D j g g₀ h v => ?_⟩
  obtain ⟨f, hf, hc⟩ := h.exists_isCarriedTo hE D₀.isCarriedTo_refl
    (Manifold.Orientation.preserves_diffeomorph_refl _) (by simp [Diffeomorph.coe_refl])
    (g₀ := fun p => p) (fun _ => rfl) (l := fun i => g i) (fun _ _ => rfl) (l₀ := g₀) fun _ => rfl
  have key := 𝓛.evaluate_natural' D E f (Equiv.refl ι) g g₀ hc hf (fun i => (h.inner i).1)
    (fun i => (h.inner i).2.1) h.outer.1 h.outer.2.1 d d v (fun i => 𝓛.transport
      (Y := ofSphereLink (L i)) (g i) (h.inner i).1 (h.inner i).2.1 (d i) (v i)) fun i => rfl
  rw [koszulSign_refl, Units.val_one, one_smul] at key
  exact key.symm.trans (hm _).symm

section

variable {ι ι' : Type} [Fintype ι] [LinearOrder ι] [Fintype ι'] [LinearOrder ι']
  {L : ι → SphereLink} {L' : ι' → SphereLink} {T T' : SphereLink}

/-- The map of a diagram of the unit ball. -/
def unitValue (D₀ : Diagram L T) (d : ι → ℤ × ℤ) :
    MultilinearMap R (fun i => 𝓛.space (ofSphereLink (L i)) (d i))
      (𝓛.space (ofSphereLink T) (D₀.surface.degree N d)) :=
  (𝓛.exists_unitValue D₀ d).choose

/-- The map of a diagram of the unit ball is that of every diagram of which it is a reading. -/
theorem of_unitValue {B : FourBall} {X : ι → LinkInSphere} {Y : LinkInSphere}
    {D : BallDiagram B X Y} {j : B.carrier → E4}
    {g : ∀ i, (X i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {g₀ : Y.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    {D₀ : Diagram L T} (h : D.IsReading j g g₀ D₀) (d : ι → ℤ × ℤ) (v : ∀ i, 𝓛.space (X i) (d i)) :
    DirectSum.of (fun p => 𝓛.space (ofSphereLink T) p) (D.surface.degree N d)
        (𝓛.transport (Y := ofSphereLink T) g₀ h.outer.1 h.outer.2.1 _ (𝓛.evaluate D d v)) =
      DirectSum.of (fun p => 𝓛.space (ofSphereLink T) p) (D₀.surface.degree N d)
        (𝓛.unitValue D₀ d fun i => 𝓛.transport (Y := ofSphereLink (L i)) (g i) (h.inner i).1
          (h.inner i).2.1 (d i) (v i)) :=
  (𝓛.exists_unitValue D₀ d).choose_spec D h v

/-- A reading in the given spheres has the map of the diagram. -/
theorem of_evaluate_eq {D₀ : Diagram L T}
    {E : BallDiagram FourBall.unit (fun i => ofSphereLink (L i)) (ofSphereLink T)} {j : _ → E4}
    (h : E.IsReading j (fun _ => Diffeomorph.refl (𝓡 3) S3 ∞) (Diffeomorph.refl (𝓡 3) S3 ∞) D₀)
    (d : ι → ℤ × ℤ) (v : ∀ i, 𝓛.space (ofSphereLink (L i)) (d i)) :
    DirectSum.of (fun p => 𝓛.space (ofSphereLink T) p) (E.surface.degree N d) (𝓛.evaluate E d v) =
      DirectSum.of (fun p => 𝓛.space (ofSphereLink T) p) (D₀.surface.degree N d)
        (𝓛.unitValue D₀ d v) := by
  refine (congrArg _ (𝓛.transport_refl' _ _ _ _).symm).trans ((𝓛.of_unitValue h d v).trans
    (congrArg _ (congrArg _ (funext fun i => 𝓛.transport_refl' _ _ _ _))))

/-- **Isotopic diagrams of the unit ball.** -/
theorem unitValue_isotopic {D D' : Diagram L T} (h : D.IsIsotopicRel D') (d : ι → ℤ × ℤ)
    (v : ∀ i, 𝓛.space (ofSphereLink (L i)) (d i)) :
    DirectSum.of (fun p => 𝓛.space (ofSphereLink T) p) (D'.surface.degree N d)
        (𝓛.unitValue D' d v) =
      DirectSum.of (fun p => 𝓛.space (ofSphereLink T) p) (D.surface.degree N d)
        (𝓛.unitValue D d v) := by
  obtain ⟨E, hE⟩ := D.exists_isReading
  obtain ⟨E', hE'⟩ := D'.exists_isReading
  rw [← 𝓛.of_evaluate_eq hE, ← 𝓛.of_evaluate_eq hE']
  exact 𝓛.evaluate_isotopic' E E' (hE.isIsotopicRel_of_diagram hE' h) d v

/-- **Diffeomorphic diagrams of the unit ball.** -/
theorem unitValue_natural (D : Diagram L T) (D' : Diagram L' T') (f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4)
    (e : ι ≃ ι') (g : ι → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (g₀ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hG : IsCarriedTo f e g D.ball L D.surface D'.ball L' D'.surface)
    (hf : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f)
    (hB : f '' closedBall 0 1 = closedBall 0 1) (h₀ : ∀ p : S3, f p = g₀ p)
    (hg₀ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g₀)
    (hT : T.IsMappedTo g₀ T') (d : ι → ℤ × ℤ) (d' : ι' → ℤ × ℤ)
    (v : ∀ i, 𝓛.space (ofSphereLink (L i)) (d i)) (v' : ∀ i, 𝓛.space (ofSphereLink (L' i)) (d' i))
    (hv : ∀ i, DirectSum.of (fun p => 𝓛.space (ofSphereLink (L' (e i))) p) (d' (e i)) (v' (e i)) =
      DirectSum.of (fun p => 𝓛.space (ofSphereLink (L' (e i))) p) (d i)
        (𝓛.transport (X := ofSphereLink (L i)) (Y := ofSphereLink (L' (e i))) (g i)
          (hG.2.2.2.2.2.1 i) (hG.2.2.2.2.2.2 i) (d i) (v i))) :
    DirectSum.of (fun p => 𝓛.space (ofSphereLink T') p) (D'.surface.degree N d')
        (𝓛.unitValue D' d' v') =
      (koszulSign e d : ℤ) • DirectSum.of (fun p => 𝓛.space (ofSphereLink T') p)
        (D.surface.degree N d) (𝓛.transport (X := ofSphereLink T) (Y := ofSphereLink T') g₀ hg₀ hT _
          (𝓛.unitValue D d v)) := by
  obtain ⟨E, hE⟩ := D.exists_isReading
  obtain ⟨E', hE'⟩ := D'.exists_isReading
  obtain ⟨φ, hφ, hc⟩ := hE.exists_isCarriedTo hE' hG hf hB h₀ (l := fun i => g i) (fun _ _ => rfl)
    (l₀ := g₀) fun _ => rfl
  rw [← 𝓛.of_evaluate_eq hE', ← of_apply_eq_of_eq (fun p => 𝓛.transport (X := ofSphereLink T)
    (Y := ofSphereLink T') g₀ hg₀ hT p) (𝓛.of_evaluate_eq hE d v)]
  exact 𝓛.evaluate_natural' E E' φ e (fun i => g i) g₀ hc hφ hG.2.2.2.2.2.1 hG.2.2.2.2.2.2 hg₀ hT d
    d' v v' hv

/-- The map of a diagram depends only on the labels as elements of the direct sums. -/
theorem unitValue_of_labels (D : Diagram L T) {d d' : ι → ℤ × ℤ}
    {v : ∀ i, 𝓛.space (ofSphereLink (L i)) (d i)} {v' : ∀ i, 𝓛.space (ofSphereLink (L i)) (d' i)}
    (h : ∀ i, DirectSum.of (fun p => 𝓛.space (ofSphereLink (L i)) p) (d' i) (v' i) =
      DirectSum.of (fun p => 𝓛.space (ofSphereLink (L i)) p) (d i) (v i)) :
    DirectSum.of (fun p => 𝓛.space (ofSphereLink T) p) (D.surface.degree N d')
        (𝓛.unitValue D d' v') =
      DirectSum.of (fun p => 𝓛.space (ofSphereLink T) p) (D.surface.degree N d)
        (𝓛.unitValue D d v) := by
  refine (𝓛.unitValue_natural D D _ _ _ (Diffeomorph.refl (𝓡 3) S3 ∞) D.isCarriedTo_refl
    (Manifold.Orientation.preserves_diffeomorph_refl _) (by simp [Diffeomorph.coe_refl])
    (fun p => rfl) (Manifold.Orientation.preserves_diffeomorph_refl _) T.isMappedTo_refl d d' v v'
    fun i => (h i).trans (congrArg _ (𝓛.transport_refl' _ _ _ _).symm)).trans ?_
  rw [koszulSign_refl, Units.val_one, one_smul]
  exact congrArg _ (𝓛.transport_refl' _ _ _ _)

end

/-- **Radial diagrams of the unit ball.** -/
theorem unitValue_radial {K : SphereLink} (D : Diagram (fun _ : Unit => K) K) (h : D.IsRadial)
    (p : ℤ × ℤ) (x : 𝓛.space (ofSphereLink K) p) :
    DirectSum.of (fun q => 𝓛.space (ofSphereLink K) q) (D.surface.degree N fun _ => p)
        (𝓛.unitValue D (fun _ => p) fun _ => x) =
      DirectSum.of (fun q => 𝓛.space (ofSphereLink K) q) p x := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨E, hE⟩ := D.exists_isReading
  obtain ⟨r, hr0, hr1, hb, hc, hn⟩ := h
  have ho : ∀ x, Manifold.ClosedBall.val (E.outer x) = x.1 := hE.outer.2.2
  have hsB : (fun p : E4 => r • p) '' closedBall 0 1 = closedBall 0 r := by
    rw [image_smul, _root_.smul_closedBall _ _ zero_le_one, smul_zero, Real.norm_of_nonneg hr0.le,
      mul_one]
  rw [← 𝓛.of_evaluate_eq hE]
  refine 𝓛.evaluate_radial' E ⟨Manifold.ClosedBall.val, r, hE.isUnitBall, hr0, hr1, ?_,
    fun x => ?_, ?_, ?_⟩ p x
  · rw [hE.removed, ← hsB]
    exact image_congr hb
  · rw [ho]
    exact ((hE.inner ()).2.2 x).trans (hb _ (sphere_subset_closedBall x.2))
  · rw [hE.surface.1, hc]
    simp only [ho]
    rfl
  · rw [hE.surface.2.2, hn]
    have ht : ∀ (t : ℝ) (v : TangentBundle (𝓡 3) S3), tangentMap (𝓡 4) (𝓡 4) (fun q : E4 => t • q)
        (tangentMap (𝓡 3) (𝓡 4) (fun q : S3 => (q : E4)) v) =
          tangentMap (𝓡 3) (𝓡 4) (fun q : S3 => t • (q : E4)) v := fun t v =>
      (tangentMap_comp_at v ((contDiff_const_smul (n := ∞) t).contMDiff.mdifferentiable (by simp) _)
        ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) _)).symm
    simp only [ho, ht]
    rfl

/-- **Inserted diagrams of the unit ball.** -/
theorem unitValue_comp {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [LinearOrder ι₁] [LinearOrder ι₂]
    {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink} {K T : SphereLink} (D₁ : Diagram L₁ K)
    (D₂ : Diagram (fun i : Option ι₂ => i.elim K L₂) T) (D : Diagram (Sum.elim L₁ L₂) T)
    (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface)
    (d₁ : ι₁ → ℤ × ℤ) (d₂ : ι₂ → ℤ × ℤ) (v₁ : ∀ i, 𝓛.space (ofSphereLink (L₁ i)) (d₁ i))
    (v₂ : ∀ i, 𝓛.space (ofSphereLink (L₂ i)) (d₂ i)) :
    letI := sumOrder ι₁ ι₂
    letI := optionOrder ι₂
    DirectSum.of (fun q => 𝓛.space (ofSphereLink T) q) (D.surface.degree N (Sum.elim d₁ d₂))
        (𝓛.unitValue D (Sum.elim d₁ d₂) fun i => match i with
          | .inl j => v₁ j
          | .inr j => v₂ j) =
      DirectSum.of (fun q => 𝓛.space (ofSphereLink T) q)
        (D₂.surface.degree N fun i : Option ι₂ => i.elim (D₁.surface.degree N d₁) d₂)
        (𝓛.unitValue D₂ (fun i : Option ι₂ => i.elim (D₁.surface.degree N d₁) d₂) fun i =>
          match i with
          | none => 𝓛.unitValue D₁ d₁ v₁
          | some j => v₂ j) := by
  let := sumOrder ι₁ ι₂
  let := optionOrder ι₂
  let r := Diffeomorph.refl (𝓡 3) S3 ∞
  have hr : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) r :=
    Manifold.Orientation.preserves_diffeomorph_refl _
  obtain ⟨E₁, h₁⟩ := D₁.exists_isReading
  obtain ⟨E₂, h₂⟩ := BallDiagram.exists_of_diagram
    (X := fun i : Option ι₂ => i.elim (ofSphereLink K) fun i => ofSphereLink (L₂ i)) D₂
    (fun i => match i with | none => r | some _ => r)
    (fun i => match i with | none => hr | some _ => hr)
    fun i => match i with | none => K.isMappedTo_refl | some i => (L₂ i).isMappedTo_refl
  obtain ⟨E, h₀⟩ := BallDiagram.exists_of_diagram
    (X := Sum.elim (fun i => ofSphereLink (L₁ i)) fun i => ofSphereLink (L₂ i)) D
    (fun i => match i with | .inl _ => r | .inr _ => r)
    (fun i => match i with | .inl _ => hr | .inr _ => hr)
    fun i => match i with | .inl i => (L₁ i).isMappedTo_refl | .inr i => (L₂ i).isMappedTo_refl
  have key := 𝓛.evaluate_comp' E₁ E₂ E (BallDiagram.IsReading.isGluing h h₁ h₂ h₀) d₁ d₂ v₁ v₂
  refine Eq.trans ?_ (key.trans ?_)
  · refine Eq.symm ((congrArg _ (𝓛.transport_refl' _ _ _ _).symm).trans
      ((𝓛.of_unitValue h₀ _ _).trans (congrArg _ (congrArg _ (funext fun i => ?_)))))
    cases i
    · exact 𝓛.transport_refl' _ _ _ _
    · exact 𝓛.transport_refl' _ _ _ _
  · refine (congrArg _ (𝓛.transport_refl' _ _ _ _).symm).trans ((𝓛.of_unitValue h₂ _ _).trans
      (𝓛.unitValue_of_labels D₂ fun i => ?_))
    cases i with
    | none => exact (congrArg _ (𝓛.transport_refl' _ _ _ _)).trans (𝓛.of_evaluate_eq h₁ d₁ v₁)
    | some i => exact congrArg _ (𝓛.transport_refl' _ _ _ _)

/-- **Restriction** to links in `S³` and diagrams in the unit ball. -/
def restrict : Theory.{v} R N where
  space K p := 𝓛.space (ofSphereLink K) p
  transport g hg K K' hK p :=
    𝓛.transport (X := ofSphereLink K) (Y := ofSphereLink K') g hg hK p
  transport_refl' _ _ _ _ _ := 𝓛.transport_refl' _ _ _ _
  transport_trans' g g' hg hg' hgg' K K' K'' hK hK' hK'' p x :=
    𝓛.transport_trans' (X := ofSphereLink K) (Y := ofSphereLink K') (Z := ofSphereLink K'') g g' hg
      hg' hgg' hK hK' hK'' p x
  evaluate D d := 𝓛.unitValue D d
  evaluate_isotopic' _ _ h d v := 𝓛.unitValue_isotopic h d v
  evaluate_natural' := 𝓛.unitValue_natural
  evaluate_radial' := 𝓛.unitValue_radial
  evaluate_comp' := 𝓛.unitValue_comp

/-- The isomorphism of a diffeomorphism depends only on its values. -/
theorem transport_congr {X Y : LinkInSphere}
    {f f' : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.sphere.carrier} (h : ∀ x, f x = f' x) {hf hX hf' hX'}
    (p : ℤ × ℤ) (x : 𝓛.space X p) :
    𝓛.transport f hf hX p x = 𝓛.transport f' hf' hX' p x := by
  obtain rfl : f = f' := Diffeomorph.ext h
  rfl

/-- A lasagna algebra for links in all 3-spheres **extends its restriction**. -/
def restrictExtension : 𝓛.Extension 𝓛.restrict where
  equiv {_ K} g hg hK p := 𝓛.transport (Y := ofSphereLink K) g hg hK p
  equiv_transport' {_ _ K M f g g' h} e hf hX hg hK hg' hY hh hM p x :=
    (𝓛.transport_trans' (Z := ofSphereLink M) f g' hf hg' (hf.diffeomorph_trans hg') hX hY
      (hX.diffeomorph_trans hY) p x).symm.trans ((𝓛.transport_congr (fun x => (e x).symm) p x).trans
        (𝓛.transport_trans' (Y := ofSphereLink K) (Z := ofSphereLink M) g h hg hh
          (hg.diffeomorph_trans hh) hK hM (hK.diffeomorph_trans hM) p x))
  equiv_evaluate' _ _ _ _ _ _ _ h d v := 𝓛.of_unitValue h d v

namespace Extension

variable {𝓛} {A : Theory.{v₁} R N} {A' : Theory.{v₂} R N}

/-- The isomorphism of a diffeomorphism with `S³` is given by that of the identity. -/
theorem equiv_refl_transport (E : 𝓛.Extension A) {X : LinkInSphere} {K : SphereLink}
    (g : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (hg hK p) (x : 𝓛.space X p) :
    E.equiv (X := ofSphereLink K) (Diffeomorph.refl (𝓡 3) S3 ∞)
        (Manifold.Orientation.preserves_diffeomorph_refl _) K.isMappedTo_refl p
        (𝓛.transport (Y := ofSphereLink K) g hg hK p x) = E.equiv g hg hK p x :=
  (E.equiv_transport' (Y := ofSphereLink K) (f := g) (fun _ => rfl) hg hK hg hK
    (Manifold.Orientation.preserves_diffeomorph_refl _) K.isMappedTo_refl
    (Manifold.Orientation.preserves_diffeomorph_refl _) K.isMappedTo_refl p x).trans
      (A.transport_refl' _ _ _ _ _)

/-- **Uniqueness.**  Two lasagna algebras for links in `S³` that `𝓛` extends are isomorphic by
exactly one isomorphism under `𝓛`. -/
theorem existsUnique_linearEquiv (E : 𝓛.Extension A) (E' : 𝓛.Extension A') :
    ∃! φ : ∀ K p, A.space K p ≃ₗ[R] A'.space K p,
      (∀ {X : LinkInSphere} {K : SphereLink} (g : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) hg hK p
        (x : 𝓛.space X p), φ K p (E.equiv g hg hK p x) = E'.equiv g hg hK p x) ∧
      (∀ g hg K K' hK p (x : A.space K p),
        φ K' p (A.transport g hg K K' hK p x) = A'.transport g hg K K' hK p (φ K p x)) ∧
      ∀ {ι : Type} [Fintype ι] [LinearOrder ι] {L : ι → SphereLink} {T : SphereLink}
        (D : Diagram L T) (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)),
        φ T _ (A.evaluate D d v) = A'.evaluate D d fun i => φ (L i) (d i) (v i) := by
  have hr := Manifold.Orientation.preserves_diffeomorph_refl (Manifold.sphereOrientation 3)
  let r := Diffeomorph.refl (𝓡 3) S3 ∞
  let e := fun (K : SphereLink) p => E.equiv (X := ofSphereLink K) (K := K) r hr K.isMappedTo_refl p
  let e' := fun (K : SphereLink) p =>
    E'.equiv (X := ofSphereLink K) (K := K) r hr K.isMappedTo_refl p
  have he : ∀ K p x, ((e K p).symm.trans (e' K p)) (e K p x) = e' K p x := fun K p x =>
    congrArg (e' K p) ((e K p).symm_apply_apply x)
  have hφ : ∀ {X : LinkInSphere} {K : SphereLink} (g : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) hg hK p
      (x : 𝓛.space X p), ((e K p).symm.trans (e' K p)) (E.equiv g hg hK p x) =
        E'.equiv g hg hK p x := fun {X K} g hg hK p x =>
    (congrArg _ (E.equiv_refl_transport g hg hK p x).symm).trans
      ((he K p _).trans (E'.equiv_refl_transport g hg hK p x))
  refine ⟨fun K p => (e K p).symm.trans (e' K p), ⟨hφ, fun g hg K K' hK p x => ?_,
    fun {ι _ _ L T} D d v => ?_⟩, fun ψ hψ => ?_⟩
  · obtain ⟨y, rfl⟩ := (e K p).surjective x
    rw [he]
    refine (congrArg _ (E.equiv_transport' (X := ofSphereLink K) (Y := ofSphereLink K') (f := g)
      (g := r) (g' := r) (fun _ => rfl) hg hK hr K.isMappedTo_refl hr K'.isMappedTo_refl hg hK p
      y).symm).trans ((he K' p _).trans ?_)
    exact E'.equiv_transport' (X := ofSphereLink K) (Y := ofSphereLink K') (f := g)
      (g := r) (g' := r) (fun _ => rfl) hg hK hr K.isMappedTo_refl hr K'.isMappedTo_refl hg hK p y
  · obtain ⟨D', hD⟩ := D.exists_isReading
    obtain ⟨w, rfl⟩ : ∃ w : ∀ i, 𝓛.space (ofSphereLink (L i)) (d i),
        v = fun i => e (L i) (d i) (w i) := ⟨fun i => (e (L i) (d i)).symm (v i),
      funext fun i => ((e (L i) (d i)).apply_symm_apply _).symm⟩
    simp only [he]
    refine DirectSum.of_injective (β := fun p => A'.space T p) _ ?_
    refine Eq.trans ?_ (E'.equiv_evaluate' D' D hD d w)
    refine (of_apply_eq_of_eq (fun p => ((e T p).symm.trans (e' T p)).toLinearMap)
      (E.equiv_evaluate' D' D hD d w).symm).trans ?_
    exact congrArg _ (he T _ _)
  · funext K p
    refine LinearEquiv.ext fun x => ?_
    obtain ⟨y, rfl⟩ := (e K p).surjective x
    exact (hψ.1 (X := ofSphereLink K) r hr K.isMappedTo_refl p y).trans (he K p y).symm

end Extension

end SphereAlgebra

end Lasagna

end
