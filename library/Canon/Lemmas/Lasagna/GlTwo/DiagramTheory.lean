/-
Lasagna algebras from evaluations in the homology of the 3-sphere.
-/
import Canon.Lasagna.Theory
import Canon.Lemmas.Lasagna.ShiftedTheory
import Canon.Lemmas.Lasagna.GlTwo.SphereTheory

/-!
# Lasagna algebras from a link homology of the sphere

An evaluation of diagrams in a link homology of the 3-sphere, of homological degree zero and
quantum degree the Euler characteristic, with framing numbers that add over diagrams, gives a
lasagna algebra: the part of bidegree `(h, q)` of a link is the part of quantum degree `-q - w`
in degree `h` of the link that stands for it.

## Main definitions

* `Lasagna.GlTwo.DiagramTheory B`: the evaluations, with their laws.
* `DiagramTheory.toTheory`: the lasagna algebra.
-/

open scoped Manifold ContDiff DirectSum
open Metric

noncomputable section

namespace Lasagna.GlTwo

/-- Diffeomorphisms of the sphere that keep the orientation. -/
private abbrev Positive (g : S3 → S3) : Prop :=
  (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g

/-- An evaluation of lasagna diagrams in a link homology of the sphere. -/
structure DiagramTheory {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) where
  /-- The link that stands for a link. -/
  round : SphereLink → RoundLink
  /-- How a diffeomorphism acts on these links. -/
  seen : (S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3
  /-- This keeps orientations. -/
  seen_preserves' : ∀ g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, Positive g → Positive (seen g)
  /-- The identity gives the identity. -/
  seen_refl' : ∀ x, seen (Diffeomorph.refl (𝓡 3) S3 ∞) x = x
  /-- A composite gives the composite. -/
  seen_trans' : ∀ g g' x, seen (g.trans g') x = seen g' (seen g x)
  /-- Images go to images. -/
  seen_image' : ∀ (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (K K' : SphereLink), K.IsMappedTo g K' → RoundLink.IsImage (seen g) (round K) (round K')
  /-- The framing number of a link. -/
  framing : SphereLink → ℤ
  /-- It is kept by diffeomorphisms that keep the orientation. -/
  framing_mapped' : ∀ (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (K K' : SphereLink), Positive g →
    K.IsMappedTo g K' → framing K = framing K'
  /-- It adds over diagrams. -/
  framing_diagram' : ∀ {ι : Type} [Fintype ι] {L : ι → SphereLink} {T : SphereLink}
    (_ : Lasagna.Diagram L T), framing T = ∑ i, framing (L i)
  /-- The evaluation, in homological degrees that add. -/
  value : ∀ {ι : Type} [Fintype ι] [LinearOrder ι] {L : ι → SphereLink} {T : SphereLink}
    (_ : Lasagna.Diagram L T) (h : ι → ℤ) {m : ℤ}, ∑ i, h i = m →
    MultilinearMap k (fun i => B.space (round (L i)) (h i)) (B.space (round T) m)
  /-- Quantum degrees add, moved by the Euler characteristic of the surface. -/
  value_part' : ∀ {ι : Type} [Fintype ι] [LinearOrder ι] {L : ι → SphereLink} {T : SphereLink}
    (D : Lasagna.Diagram L T) (h : ι → ℤ) {m : ℤ} (e : ∑ i, h i = m) (j : ι → ℤ)
    (v : ∀ i, B.space (round (L i)) (h i)), (∀ i, v i ∈ B.part _ _ (j i)) →
    value D h e v ∈ B.part _ _
      ((∑ i, j i) + AlgebraicTopology.eulerCharacteristic D.surface.carrier)
  /-- Diagrams isotopic rel boundary have one evaluation. -/
  value_isotopic' : ∀ {ι : Type} [Fintype ι] [LinearOrder ι] {L : ι → SphereLink} {T : SphereLink}
    (D D' : Lasagna.Diagram L T), D.IsIsotopicRel D' → ∀ (h : ι → ℤ) {m : ℤ} (e : ∑ i, h i = m) v,
    value D' h e v = value D h e v
  /-- Isotopic diagrams have surfaces of one Euler characteristic, as carried ones do. -/
  value_natural' : ∀ {ι ι' : Type} [Fintype ι] [Fintype ι'] [LinearOrder ι] [LinearOrder ι']
    {L : ι → SphereLink} {L' : ι' → SphereLink} {T T' : SphereLink} (D : Lasagna.Diagram L T)
    (D' : Lasagna.Diagram L' T')
    (f : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4)) (e : ι ≃ ι')
    (g : ι → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (g₀ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hG : IsCarriedTo f e g D.ball L D.surface D'.ball L' D'.surface)
    (_ : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f)
    (_ : f '' closedBall 0 1 = closedBall 0 1) (_ : ∀ p : S3, f p = g₀ p) (hg₀ : Positive g₀)
    (hT : T.IsMappedTo g₀ T') (h' : ι' → ℤ) {m : ℤ} (hm : ∑ j, h' j = m)
    (hm' : ∑ i, h' (e i) = m) (v : ∀ i, B.space (round (L i)) (h' (e i)))
    (v' : ∀ j, B.space (round (L' j)) (h' j)),
    (∀ i, v' (e i) = B.transport (seen (g i)) (seen_preserves' _ (hG.2.2.2.2.2.1 i)) _ _
      (seen_image' _ _ _ (hG.2.2.2.2.2.2 i)) _ (v i)) →
    value D' h' hm v' = (koszulSign e (fun i => (h' (e i), 0)) : ℤ) •
      B.transport (seen g₀) (seen_preserves' _ hg₀) _ _ (seen_image' _ _ _ hT) _
        (value D (fun i => h' (e i)) hm' v)
  /-- A radial diagram gives the identity. -/
  value_radial' : ∀ {K : SphereLink} (D : Lasagna.Diagram (fun _ : Unit => K) K), D.IsRadial →
    ∀ (h : ℤ) (x : B.space (round K) h),
      value D (fun _ => h) (Fintype.sum_unique _) (fun _ => x) = x
  /-- Inserting a diagram gives the composite. -/
  value_comp' : ∀ {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [LinearOrder ι₁] [LinearOrder ι₂]
    {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink} {K T : SphereLink}
    (D₁ : Lasagna.Diagram L₁ K) (D₂ : Lasagna.Diagram (fun i : Option ι₂ => i.elim K L₂) T)
    (D : Lasagna.Diagram (Sum.elim L₁ L₂) T),
    IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface → ∀ (h₁ : ι₁ → ℤ) (h₂ : ι₂ → ℤ) {m₁ m : ℤ}
      (e₁ : ∑ i, h₁ i = m₁) (e₂ : ∑ i : Option ι₂, i.elim m₁ h₂ = m)
      (e : ∑ i, Sum.elim h₁ h₂ i = m) (v₁ : ∀ i, B.space (round (L₁ i)) (h₁ i))
      (v₂ : ∀ i, B.space (round (L₂ i)) (h₂ i)),
    letI := sumOrder ι₁ ι₂
    letI := optionOrder ι₂
    value D (Sum.elim h₁ h₂) e (fun i => match i with
        | .inl j => v₁ j
        | .inr j => v₂ j) =
      value D₂ (fun i : Option ι₂ => i.elim m₁ h₂) e₂ fun i => match i with
        | none => value D₁ h₁ e₁ v₁
        | some j => v₂ j

namespace DiagramTheory

variable {k : Type} [Field k] {A : SpaceTheory k} {B : SphereTheory A} (W : DiagramTheory B)

/-- The quantum degree of the sphere that gives the bidegree `p`. -/
def spherePart (K : SphereLink) (p : ℤ × ℤ) : Submodule k (B.space (W.round K) p.1) :=
  B.part (W.round K) p.1 (-p.2 - W.framing K)

/-- The transport of a bidegree. -/
def theoryTransport (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (hg : Positive g) (K K' : SphereLink)
    (hK : K.IsMappedTo g K') (p : ℤ × ℤ) : W.spherePart K p ≃ₗ[k] W.spherePart K' p :=
  (B.transport (W.seen g) (W.seen_preserves' g hg) _ _ (W.seen_image' g K K' hK) p.1).ofSubmodules
    _ _ (by rw [spherePart, spherePart, ← W.framing_mapped' g K K' hg hK]; exact B.transport_part' _ _ _ _ _ _ _)

theorem spherePart_degree {ι : Type} [Fintype ι] [LinearOrder ι] {L : ι → SphereLink}
    {T : SphereLink} (D : Lasagna.Diagram L T) (d : ι → ℤ × ℤ)
    (v : ∀ i, B.space (W.round (L i)) (d i).1) (hv : ∀ i, v i ∈ W.spherePart (L i) (d i))
    (e : ∑ i, (d i).1 = (D.surface.degree 2 d).1) :
    W.value D (fun i => (d i).1) e v ∈ W.spherePart T (D.surface.degree 2 d) := by
  have h := W.value_part' D (fun i => (d i).1) e (fun i => -(d i).2 - W.framing (L i)) v hv
  rw [spherePart, W.framing_diagram' D]
  convert h using 2
  simp [Surface.degree, Prod.snd_sum]
  ring

theorem sum_fst {ι : Type} [Fintype ι] {L : ι → SphereLink} {T : SphereLink}
    (D : Lasagna.Diagram L T) (d : ι → ℤ × ℤ) :
    ∑ i, (d i).1 = (D.surface.degree 2 d).1 := by
  simp [Surface.degree, Prod.fst_sum]

/-- The evaluation between bidegrees. -/
def theoryEvaluate {ι : Type} [Fintype ι] [LinearOrder ι] {L : ι → SphereLink} {T : SphereLink}
    (D : Lasagna.Diagram L T) (d : ι → ℤ × ℤ) :
    MultilinearMap k (fun i => W.spherePart (L i) (d i))
      (W.spherePart T (D.surface.degree 2 d)) :=
  ((W.value D (fun i => (d i).1) (sum_fst D d)).compLinearMap
    fun i => (W.spherePart (L i) (d i)).subtype).codRestrict _
      fun v => W.spherePart_degree D d _ (fun i => (v i).2) _

omit W in
/-- Equal elements of the sum in two bidegrees vanish. -/
theorem eq_zero_of_of_eq {M : ℤ × ℤ → Type} [∀ q, AddCommGroup (M q)] {a b : ℤ × ℤ} {x : M a}
    {y : M b} (h : DirectSum.of M a x = DirectSum.of M b y) (hab : a ≠ b) : y = 0 := by
  have h' := congrArg (fun z : ⨁ q, M q => z b) h
  simp only [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hab.symm] at h'
  exact h'.symm

/-- Labels are equal when their bidegrees are and their classes are. -/
theorem of_eq_of {K : SphereLink} {p p' : ℤ × ℤ} (x : W.spherePart K p) (x' : W.spherePart K p')
    (hp : p = p') (hx : HEq (x : B.space (W.round K) p.1) (x' : B.space (W.round K) p'.1)) :
    DirectSum.of (fun q => ModuleCat.of k (W.spherePart K q)) p x =
      DirectSum.of (fun q => ModuleCat.of k (W.spherePart K q)) p' x' := by
  subst hp
  exact congrArg _ (Subtype.ext (eq_of_heq hx))

/-- Evaluations at equal degrees of equal labels are equal. -/
theorem value_heq {ι : Type} [Fintype ι] [LinearOrder ι] {L : ι → SphereLink} {T : SphereLink}
    (D : Lasagna.Diagram L T) {h h' : ι → ℤ} {m m' : ℤ} (e : ∑ i, h i = m) (e' : ∑ i, h' i = m')
    {v : ∀ i, B.space (W.round (L i)) (h i)} {v' : ∀ i, B.space (W.round (L i)) (h' i)}
    (hh : h = h') (hv : ∀ i, HEq (v i) (v' i)) : HEq (W.value D h e v) (W.value D h' e' v') := by
  subst hh
  obtain rfl : m = m' := e.symm.trans e'
  rw [funext fun i => eq_of_heq (hv i)]

omit W in
/-- Carried surfaces have one Euler characteristic. -/
theorem eulerCharacteristic_image {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {S S' : Set X}
    (h : f '' S = S') :
    AlgebraicTopology.eulerCharacteristic S = AlgebraicTopology.eulerCharacteristic S' :=
  AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
    ((f.image S).trans (Homeomorph.setCongr h))

/-- **The lasagna algebra.** -/
def toTheory : Theory.{0} k 2 where
  space K p := ModuleCat.of k (W.spherePart K p)
  transport g hg K K' hK p := W.theoryTransport g hg K K' hK p
  transport_refl' h K hK p x := Subtype.ext <| by
    show B.transport _ _ _ _ _ _ (Subtype.val (x : W.spherePart K p)) = _
    have hr : W.seen (Diffeomorph.refl (𝓡 3) S3 ∞) = Diffeomorph.refl (𝓡 3) S3 ∞ :=
      Diffeomorph.ext fun z => W.seen_refl' z
    simp only [hr]
    exact B.transport_refl' _ _ _ _ _
  transport_trans' g g' hg hg' hgg' K K' K'' hK hK' hK'' p x := Subtype.ext <| by
    show B.transport _ _ _ _ _ _ (Subtype.val (x : W.spherePart K p)) = _
    have hr : W.seen (g.trans g') = (W.seen g).trans (W.seen g') :=
      Diffeomorph.ext fun z => W.seen_trans' g g' z
    simp only [hr]
    exact B.transport_trans' _ _ _ _ _ _ _ _ _ _ _ _ _
  evaluate := W.theoryEvaluate
  evaluate_isotopic' := fun D D' hD d v => by
    obtain ⟨-, F, H, -, -, -, hc, -⟩ := id hD
    refine W.of_eq_of _ _ ?_ ?_
    · simp only [Surface.degree, eulerCharacteristic_image (F 1).toHomeomorph hc]
    · exact (W.value_heq D' (h := fun i => (d i).1) (sum_fst D' d) (sum_fst D d) rfl
        fun _ => HEq.rfl).trans (heq_of_eq (W.value_isotopic' D D' hD _ _ _))
  evaluate_natural' := fun {ι ι'} _ _ _ _ {L L' T T'} D D' f e g g₀ hG hf hB h₀ hg₀ hT d d' v v'
      hv => by
    by_cases hd : ∀ i, d' (e i) = d i
    · obtain rfl : (fun i => d' (e i)) = d := funext hd
      have hw : ∀ i, v' (e i) =
          W.theoryTransport (g i) (hG.2.2.2.2.2.1 i) _ _ (hG.2.2.2.2.2.2 i) _ (v i) := fun i =>
        DirectSum.of_injective (d' (e i)) (hv i)
      rw [← map_zsmul]
      refine W.of_eq_of _ _ ?_ ?_
      · simp only [Surface.degree, eulerCharacteristic_image f.toHomeomorph hG.1, e.sum_comp d']
      have hm : ∑ j, (d' j).1 = (D.surface.degree 2 fun i => d' (e i)).1 :=
        (e.sum_comp fun j => (d' j).1).symm.trans (sum_fst D fun i => d' (e i))
      exact (W.value_heq D' (sum_fst D' d') hm rfl fun _ => HEq.rfl).trans (heq_of_eq
        (W.value_natural' D D' f e g g₀ hG hf hB h₀ hg₀ hT (fun j => (d' j).1) hm
          (sum_fst D fun i => d' (e i)) _ (fun j => (v' j).1) fun i => congrArg Subtype.val (hw i)))
    · obtain ⟨i, hi⟩ := not_forall.1 hd
      have h1 : v' (e i) = 0 := eq_zero_of_of_eq (hv i).symm (Ne.symm hi)
      have h2 := eq_zero_of_of_eq (hv i) hi
      rw [(W.theoryEvaluate D' d').map_coord_zero (e i) h1,
        (W.theoryEvaluate D d).map_coord_zero i ((LinearEquiv.map_eq_zero_iff _).1 h2)]
      simp
  evaluate_radial' := fun {K} D hD p x => by
    refine W.of_eq_of _ _ ?_ ?_
    · simp [Surface.degree, ShiftedTheory.eulerCharacteristic_of_isRadial hD]
    · exact (W.value_heq D (h := fun _ => p.1) (sum_fst D fun _ => p) (Fintype.sum_unique _) rfl
        fun _ => HEq.rfl).trans (heq_of_eq (W.value_radial' D hD p.1 (Subtype.val x)))
  evaluate_comp' := fun {ι₁ ι₂} _ _ _ _ {L₁ L₂ K T} D₁ D₂ D hI d₁ d₂ v₁ v₂ => by
    let := sumOrder ι₁ ι₂
    let := optionOrder ι₂
    have hdeg : D.surface.degree 2 (Sum.elim d₁ d₂) =
        D₂.surface.degree 2 fun i : Option ι₂ => i.elim (D₁.surface.degree 2 d₁) d₂ := by
      simp only [Surface.degree, ShiftedTheory.eulerCharacteristic_insertion D₁ D₂ D hI,
        Fintype.sum_sum_type, Fintype.sum_option, Sum.elim_inl, Sum.elim_inr, Option.elim_none,
        Option.elim_some, mul_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
      constructor <;> ring
    refine W.of_eq_of _ _ hdeg ?_
    have e₁ := sum_fst D₁ d₁
    have hm : ∑ i, Sum.elim (fun j => (d₁ j).1) (fun j => (d₂ j).1) i =
        (D.surface.degree 2 (Sum.elim d₁ d₂)).1 :=
      (Finset.sum_congr rfl fun i _ => by cases i <;> rfl).trans (sum_fst D (Sum.elim d₁ d₂))
    have e₂ : ∑ i : Option ι₂, i.elim (D₁.surface.degree 2 d₁).1 (fun j => (d₂ j).1) =
        (D.surface.degree 2 (Sum.elim d₁ d₂)).1 := by
      refine Eq.trans ?_ ((sum_fst D₂ _).trans (congrArg Prod.fst hdeg.symm))
      exact Finset.sum_congr rfl fun i _ => by cases i <;> rfl
    refine (W.value_heq D (h' := Sum.elim (fun j => (d₁ j).1) fun j => (d₂ j).1) _ hm
      (funext fun i => by cases i <;> rfl) (v' := fun i => match i with
        | .inl j => (v₁ j).1
        | .inr j => (v₂ j).1) fun i => by cases i <;> rfl).trans ?_
    refine (heq_of_eq (W.value_comp' D₁ D₂ D hI (fun j => (d₁ j).1) (fun j => (d₂ j).1) e₁ e₂ hm
      (fun j => (v₁ j).1) fun j => (v₂ j).1)).trans ?_
    exact W.value_heq D₂ e₂ (sum_fst D₂ _) (funext fun i => by cases i <;> rfl)
      fun i => by cases i <;> rfl

end DiagramTheory

end Lasagna.GlTwo

end
