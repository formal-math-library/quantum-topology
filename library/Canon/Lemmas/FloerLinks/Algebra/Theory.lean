/-
The lasagna algebra of a graded link homology of space with a product.
-/
import Canon.Lemmas.FloerLinks.Algebra.Degree
import Canon.Lemmas.FloerLinks.LasagnaMachine.Assembly
import Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.InsertValue
import Canon.Lemmas.Lasagna.GlTwo.DiagramTheory
import Canon.Lemmas.Lasagna.GlTwo.Framing.Additive
import Canon.Lemmas.Lasagna.GlTwo.Framing.Number

/-!
# The lasagna algebra

The standard values of diagrams in a link homology of space with a grading moved by
`(N - 1) χ` form a lasagna algebra with the gradings of `gl_N` homology: the part of bidegree
`(h, q)` of a framed link is the part of degree `-q - (N - 1) w` of the link that stands for it,
`w` being the framing number.

## Main definitions

* `FloerLinks.Grading.bidegreePart`: the part of a bidegree.
* `FloerLinks.Grading.toTheory`: the lasagna algebra.
-/

open scoped Manifold ContDiff DirectSum
open Metric Lasagna Lasagna.GlTwo

noncomputable section

namespace FloerLinks.Grading

variable {k : Type} [Field k] {A : SpaceTheory k} {N : ℕ} (G : Grading A ((N : ℤ) - 1))
  {Bp : LasagnaMachine.BallProduct A} (hBp : G.AddsDegrees Bp)

/-- The part of a bidegree of a framed link. -/
def bidegreePart (K : SphereLink) (p : ℤ × ℤ) :
    Submodule k ((sphereTheory A).space (mirrorRound K) p.1) :=
  G.spherePart (mirrorRound K) p.1 (-p.2 - ((N : ℤ) - 1) * framingNumber K)

/-- The transport of a bidegree. -/
def bidegreeTransport (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (K K' : SphereLink) (hK : K.IsMappedTo g K') (p : ℤ × ℤ) :
    G.bidegreePart K p ≃ₗ[k] G.bidegreePart K' p :=
  ((sphereTheory A).transport (mirrorConj g) (preserves_mirrorConj hg) _ _
    (isImage_mirrorRound hK) p.1).ofSubmodules _ _ (by
      rw [bidegreePart, bidegreePart, ← framingNumber_mapped hg hK]
      exact G.spherePart_transport _ _ _ _ _ _ _)

include hBp in
theorem value_mem_bidegreePart {ι : Type} [Fintype ι] [LinearOrder ι] {L : ι → SphereLink}
    {T : SphereLink} (D : Lasagna.Diagram L T) (d : ι → ℤ × ℤ)
    (v : ∀ i, (sphereTheory A).space (mirrorRound (L i)) (d i).1)
    (hv : ∀ i, v i ∈ G.bidegreePart (L i) (d i))
    (e : ∑ i, (d i).1 = (D.surface.degree N d).1) :
    LasagnaMachine.standardValue D (sphereTheory A) Bp e v ∈
      G.bidegreePart T (D.surface.degree N d) := by
  have h := G.standardValue_mem_part hBp D e (j := fun i =>
    -(d i).2 - ((N : ℤ) - 1) * framingNumber (L i)) v hv
  rw [bidegreePart, framingNumber_eq_sum D]
  convert h using 2
  simp [Surface.degree, Prod.snd_sum, Finset.mul_sum]
  ring

theorem sum_fst {ι : Type} [Fintype ι] {L : ι → SphereLink} {T : SphereLink}
    (D : Lasagna.Diagram L T) (d : ι → ℤ × ℤ) :
    ∑ i, (d i).1 = (D.surface.degree N d).1 := by
  simp [Surface.degree, Prod.fst_sum]

/-- The evaluation between bidegrees. -/
def bidegreeEvaluate {ι : Type} [Fintype ι] [LinearOrder ι] {L : ι → SphereLink} {T : SphereLink}
    (D : Lasagna.Diagram L T) (d : ι → ℤ × ℤ) :
    MultilinearMap k (fun i => G.bidegreePart (L i) (d i))
      (G.bidegreePart T (D.surface.degree N d)) :=
  ((LasagnaMachine.standardValue D (sphereTheory A) Bp (sum_fst D d)).compLinearMap
    fun i => (G.bidegreePart (L i) (d i)).subtype).codRestrict _
      fun v => G.value_mem_bidegreePart hBp D d _ (fun i => (v i).2) _

/-- Labels are equal when their bidegrees are and their classes are. -/
theorem of_eq_of {K : SphereLink} {p p' : ℤ × ℤ} (x : G.bidegreePart K p)
    (x' : G.bidegreePart K p') (hp : p = p')
    (hx : HEq (x : (sphereTheory A).space (mirrorRound K) p.1)
      (x' : (sphereTheory A).space (mirrorRound K) p'.1)) :
    DirectSum.of (fun q => ModuleCat.of k (G.bidegreePart K q)) p x =
      DirectSum.of (fun q => ModuleCat.of k (G.bidegreePart K q)) p' x' := by
  subst hp
  exact congrArg _ (Subtype.ext (eq_of_heq hx))

variable (Bp) in
/-- Evaluations at equal degrees of equal labels are equal. -/
theorem value_heq {ι : Type} [Fintype ι] [LinearOrder ι] {L : ι → SphereLink} {T : SphereLink}
    (D : Lasagna.Diagram L T) {h h' : ι → ℤ} {m m' : ℤ} (e : ∑ i, h i = m) (e' : ∑ i, h' i = m')
    {v : ∀ i, (sphereTheory A).space (mirrorRound (L i)) (h i)}
    {v' : ∀ i, (sphereTheory A).space (mirrorRound (L i)) (h' i)}
    (hh : h = h') (hv : ∀ i, HEq (v i) (v' i)) :
    HEq (LasagnaMachine.standardValue D (sphereTheory A) Bp e v)
      (LasagnaMachine.standardValue D (sphereTheory A) Bp e' v') := by
  subst hh
  obtain rfl : m = m' := e.symm.trans e'
  rw [funext fun i => eq_of_heq (hv i)]

/-- **The lasagna algebra.** -/
def toTheory
    (hrad : ∀ {K : SphereLink} (D : Lasagna.Diagram (fun _ : Unit => K) K), D.IsRadial →
      ∀ (h : ℤ) (x : (sphereTheory A).space (mirrorRound K) h),
        LasagnaMachine.standardValue D (sphereTheory A) Bp
          (Fintype.sum_unique fun _ : Unit => h) (fun _ => x) = x) :
    Theory.{0} k N where
  space K p := ModuleCat.of k (G.bidegreePart K p)
  transport g hg K K' hK p := G.bidegreeTransport g hg K K' hK p
  transport_refl' h K hK p x := Subtype.ext <| by
    change (sphereTheory A).transport (mirrorConj (Diffeomorph.refl (𝓡 3) S3 ∞))
      (preserves_mirrorConj h) (mirrorRound K) (mirrorRound K) (isImage_mirrorRound hK) p.1
        (Subtype.val (x : G.bidegreePart K p)) = _
    have hr : mirrorConj (Diffeomorph.refl (𝓡 3) S3 ∞) = Diffeomorph.refl (𝓡 3) S3 ∞ :=
      Diffeomorph.ext fun z => mirrorSphere_mirrorSphere z
    simp only [hr]
    exact (sphereTheory A).transport_refl' _ _ _ _ _
  transport_trans' g g' hg hg' hgg' K K' K'' hK hK' hK'' p x := Subtype.ext <| by
    change (sphereTheory A).transport (mirrorConj (g.trans g')) (preserves_mirrorConj hgg')
      (mirrorRound K) (mirrorRound K'') (isImage_mirrorRound hK'') p.1
        (Subtype.val (x : G.bidegreePart K p)) = _
    have hr : mirrorConj (g.trans g') = (mirrorConj g).trans (mirrorConj g') :=
      Diffeomorph.ext fun z => (by simp [mirrorSphere_mirrorSphere])
    simp only [hr]
    exact (sphereTheory A).transport_trans' _ _ _ _ _ _ _ _ _ _ _ _ _
  evaluate := G.bidegreeEvaluate hBp
  evaluate_isotopic' := fun D D' hD d v => by
    obtain ⟨-, F, H, -, -, -, hc, -⟩ := id hD
    refine G.of_eq_of _ _ ?_ ?_
    · simp only [Surface.degree, DiagramTheory.eulerCharacteristic_image (F 1).toHomeomorph hc]
    · exact (value_heq Bp D' (h := fun i => (d i).1) (sum_fst D' d) (sum_fst D d) rfl
        fun _ => HEq.rfl).trans (heq_of_eq (LasagnaMachine.standardValue_isotopic (sphereTheory A) Bp hD _ _))
  evaluate_natural' := fun {ι ι'} _ _ _ _ {L L' T T'} D D' f e g g₀ hG hf hB h₀ hg₀ hT d d' v v'
      hv => by
    by_cases hd : ∀ i, d' (e i) = d i
    · obtain rfl : (fun i => d' (e i)) = d := funext hd
      have hw : ∀ i, v' (e i) =
          G.bidegreeTransport (g i) (hG.2.2.2.2.2.1 i) _ _ (hG.2.2.2.2.2.2 i) _ (v i) := fun i =>
        DirectSum.of_injective (d' (e i)) (hv i)
      rw [← map_zsmul]
      refine G.of_eq_of _ _ ?_ ?_
      · simp only [Surface.degree, DiagramTheory.eulerCharacteristic_image f.toHomeomorph hG.1, e.sum_comp d']
      have hm : ∑ j, (d' j).1 = (D.surface.degree N fun i => d' (e i)).1 :=
        (e.sum_comp fun j => (d' j).1).symm.trans (sum_fst D fun i => d' (e i))
      exact (value_heq Bp D' (sum_fst D' d') hm rfl fun _ => HEq.rfl).trans (heq_of_eq
        (LasagnaMachine.standardValue_carries (sphereTheory A) Bp (Carries.of_isCarriedTo hG hf hB h₀ hg₀ hT)
          (fun i => isImage_mirrorRound (hG.2.2.2.2.2.2 i)) (isImage_mirrorRound hT) hm
          (sum_fst D fun i => d' (e i)) _ (fun j => (v' j).1) fun i => congrArg Subtype.val (hw i)))
    · obtain ⟨i, hi⟩ := not_forall.1 hd
      have h1 : v' (e i) = 0 := DiagramTheory.eq_zero_of_of_eq (hv i).symm (Ne.symm hi)
      have h2 := DiagramTheory.eq_zero_of_of_eq (hv i) hi
      rw [(G.bidegreeEvaluate hBp D' d').map_coord_zero (e i) h1,
        (G.bidegreeEvaluate hBp D d).map_coord_zero i ((LinearEquiv.map_eq_zero_iff _).1 h2)]
      simp
  evaluate_radial' := fun {K} D hD p x => by
    refine G.of_eq_of _ _ ?_ ?_
    · simp [Surface.degree, ShiftedTheory.eulerCharacteristic_of_isRadial hD]
    · exact (value_heq Bp D (h := fun _ => p.1) (sum_fst D fun _ => p) (Fintype.sum_unique _) rfl
        fun _ => HEq.rfl).trans (heq_of_eq (hrad D hD p.1 (Subtype.val x)))
  evaluate_comp' := fun {ι₁ ι₂} _ _ _ _ {L₁ L₂ K T} D₁ D₂ D hI d₁ d₂ v₁ v₂ => by
    let := sumOrder ι₁ ι₂
    let := optionOrder ι₂
    have hdeg : D.surface.degree N (Sum.elim d₁ d₂) =
        D₂.surface.degree N fun i : Option ι₂ => i.elim (D₁.surface.degree N d₁) d₂ := by
      simp only [Surface.degree, ShiftedTheory.eulerCharacteristic_insertion D₁ D₂ D hI,
        Fintype.sum_sum_type, Fintype.sum_option, Sum.elim_inl, Sum.elim_inr, Option.elim_none,
        Option.elim_some, mul_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
      constructor <;> ring
    refine G.of_eq_of _ _ hdeg ?_
    have e₁ := sum_fst (N := N) D₁ d₁
    have hm : ∑ i, Sum.elim (fun j => (d₁ j).1) (fun j => (d₂ j).1) i =
        (D.surface.degree N (Sum.elim d₁ d₂)).1 :=
      (Finset.sum_congr rfl fun i _ => by cases i <;> rfl).trans (sum_fst D (Sum.elim d₁ d₂))
    have e₂ : ∑ i : Option ι₂, i.elim (D₁.surface.degree N d₁).1 (fun j => (d₂ j).1) =
        (D.surface.degree N (Sum.elim d₁ d₂)).1 := by
      refine Eq.trans ?_ ((sum_fst D₂ _).trans (congrArg Prod.fst hdeg.symm))
      exact Finset.sum_congr rfl fun i _ => by cases i <;> rfl
    refine (value_heq Bp D (h' := Sum.elim (fun j => (d₁ j).1) fun j => (d₂ j).1) _ hm
      (funext fun i => by cases i <;> rfl) (v' := fun i => match i with
        | .inl j => (v₁ j).1
        | .inr j => (v₂ j).1) fun i => by cases i <;> rfl).trans ?_
    refine (heq_of_eq (LasagnaMachine.standardValue_insertion (sphereTheory A) Bp hI
      (fun j => (d₁ j).1) (fun j => (d₂ j).1) e₁ e₂ hm
      (fun j => (v₁ j).1) fun j => (v₂ j).1)).trans ?_
    exact value_heq Bp D₂ e₂ (sum_fst D₂ _) (funext fun i => by cases i <;> rfl)
      fun i => by cases i <;> rfl

end FloerLinks.Grading

end
