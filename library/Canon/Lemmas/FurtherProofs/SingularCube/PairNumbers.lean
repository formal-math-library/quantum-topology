/-
The numbers of isolated solutions over the families of cobordisms between two vertices of a cube.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.UnitSigns
import Canon.Lemmas.FurtherProofs.SingularCube.PairSolutions
import Canon.Lemmas.FurtherProofs.SingularSigns.FamilyOrbits

/-!
# Numbers of isolated solutions between two vertices

The maps of a cube of resolutions count isolated solutions over families of cobordisms between two
vertices.  Their signs are those of the regular solutions of a family of equations over a part of
the orbifold of all changes, up to a common sign.

## Main result

* `FurtherProofs.SingularCube.exists_hasFamilySigns_pair`: **the signs.**
-/

open Set SingularInstanton TranslationFamily Manifold MeasureTheory Filter
open scoped Quaternion Manifold
open Metric (sphere)
open FurtherProofs.InstantonKnot (readPath lineSign frameSign)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace Bordism

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o}
  {v u : P.Crossing → Fin 2} {K₁ K₀ : FloerSlice} {S₁ : VertexSlice X K₁ v}
  {S₀ : VertexSlice X K₀ u} {h : u < v} {f : (P.Crossing → ℝ) → ℝ → Form → ℝ}
  {χ ψ : P.Crossing → ℍ[ℝ] → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {W : F.Ends (slice (fun _ : Unit => K₁) fun _ : Unit => K₀) (endSign Unit Unit)}
  {Q : Family F (Times (changes (embed (raise _ v)) (embed (raise _ u))))}
  {D₁ : S₁.datum.NormalSigns} {D₀ : S₀.datum.NormalSigns}
  {σ : ∀ x, Q.Signs (W.withLimits x)} {cls₁ : Form → K₁.Generator} {cls₀ : Form → K₀.Generator}
  {σ₁ σ₀ : Form → Border PairPath PairPath → ℤ}

attribute [local instance] PairMember.measurableSpace PairMember.borelSpace

/-- The sign of a family does not vanish. -/
private theorem isUnit_sign {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {k : ℕ} (b : Module.Basis (Fin k) ℝ V) (d : ℕ) :
    IsUnit ((-lineSign) ^ d * (quotientSign d * (-1) ^ (d * (d - 1) / 2)) * frameSign b) :=
  (((Int.isUnit_iff.2 InstantonKnot.lineSign_eq_one_or).neg.pow d).mul
    ((isUnit_one.neg.pow d).mul (isUnit_one.neg.pow _))).mul
      (.of_mul_eq_one _ (InstantonKnot.frameSign_mul_self b))

/-- Signs of the line for degrees which add up to `d`. -/
private theorem mul_sign_eq {x y : ZMod 2} {d : ℕ} (h : x + y = d) (a b c s : ℤ) :
    a * b * (c * s) = pointWeight d * ((-lineSign) ^ x.val * a * ((-lineSign) ^ y.val * b) *
      ((-lineSign) ^ d * pointWeight d * c * s)) := by
  have h1 : (-lineSign) ^ x.val * (-lineSign) ^ y.val * (-lineSign) ^ d = 1 := by
    rw [← pow_add, ← pow_add]
    rcases InstantonKnot.lineSign_eq_one_or with h1 | h1
    · rw [h1, ← InstantonKnot.neg_one_pow_val, Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, h, CharTwo.add_self_eq_zero]
      rfl
    · rw [h1, neg_neg, one_pow]
  have h2 : pointWeight d * pointWeight d = 1 :=
    Int.isUnit_mul_self ((isUnit_one.neg.pow d).mul (isUnit_one.neg.pow _))
  linear_combination -(a * b * c * s * pointWeight d * pointWeight d) * h1 - a * b * c * s * h2

/-- **The signs of the isolated solutions** over the family of cobordisms between two vertices. -/
theorem exists_hasFamilySigns_pair (hψ : IsPartition (pieceBall X) (differing v u) ψ)
    (hf : IsFamilyBetween (differing v u) (differing_nonempty h) (pairSlices X h)
      (pairMetrics X h) (pairTerms X v u f) (movedModel X h ψ) (X.aux v) (X.aux u))
    (hm : ∀ τ : parameterSpace (differing v u),
      ∃ m : PairMember S₁ S₀ h f χ ψ W Q τ, m.IsOrientedBy D₁ D₀ σ)
    (hQ : ∀ x, (Q.problem fun _ _ => ()).IsCounted {z | z.2 ∈ W.withLimits x}
      fun z => (σ x).sgn z ((Q.problem fun _ _ => ()).linearization z))
    (hD₁ : D₁.Gives (fun s => K₁.degree (S₁.classes s)) S₁.signs)
    (hD₀ : D₀.Gives (fun s => K₀.degree (S₀.classes s)) S₀.signs)
    (hcls₁ : ∀ β ∈ criticalSet (X.ball v).arcLink.complement (X.aux v).metric (X.model v)
      (X.aux v).perturbation, ∀ Y : {B // S₁.term.IsCritical B},
        Y.1 = toForm (X.ball v).arcLink.complement S₁.matrix S₁.point S₁.bundle (β - X.model v) →
          cls₁ β = S₁.classes ⟦Y⟧)
    (hcls₀ : ∀ β ∈ criticalSet (X.ball u).arcLink.complement (X.aux u).metric (X.model u)
      (X.aux u).perturbation, ∀ Y : {B // S₀.term.IsCritical B},
        Y.1 = toForm (X.ball u).arcLink.complement S₀.matrix S₀.point S₀.bundle (β - X.model u) →
          cls₀ β = S₀.classes ⟦Y⟧)
    (hσ₁ : IsFramedBy S₁.datum (X.ball v).arcLink.complement (X.aux v).metric S₁.matrix (X.model v)
      S₁.point (X.aux v).perturbation (unitField (X.aux v).metric (X.field v).toFun) D₁ σ₁)
    (hσ₀ : IsFramedBy S₀.datum (X.ball u).arcLink.complement (X.aux u).metric S₀.matrix (X.model u)
      S₀.point (X.aux u).perturbation (unitField (X.aux u).metric (X.field u).toFun) D₀ σ₀)
    {d : ℕ} (hd : d + 1 = (differing v u).card) :
    ∃ ε, HasFamilySigns (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
      (pairTerms X v u f) (movedModel X h ψ) (movedComplex X h) χ (X.aux v) (X.field v) (X.aux u)
      (X.field u) cls₁ cls₀
      (fun β b => (-lineSign) ^ (K₁.degree (cls₁ β)).val * σ₁ β b)
      (fun β b => (-lineSign) ^ (K₀.degree (cls₀ β)).val * σ₀ β b) ε fun s t =>
        (-lineSign) ^ d * (quotientSign d * (-1) ^ (d * (d - 1) / 2)) * frameSign (timesBasis h) *
          (Q.problem fun _ _ => ()).number {z | z.2 ∈ W.withLimits (limits (fun _ => s) fun _ => t)}
            (σ (limits (fun _ => s) fun _ => t)).sgn := by
  choose m hm using hm
  obtain rfl : ((differing v u).erase ((differing v u).min' (differing_nonempty h))).card = d := by
    rw [Finset.card_erase_of_mem (Finset.min'_mem _ _)]
    omega
  obtain ⟨e, he⟩ := isUnit_sign (timesBasis h)
    ((differing v u).erase ((differing v u).min' (differing_nonempty h))).card
  let ρ (τ : parameterSpace (differing v u)) (a : M → FormSpace) (A : PairPath) : Prop :=
    ∃ b, (m τ).iso.field b = a ∧
      ∀ x : ConeManifold (m τ).cone, toQuaternion x.2 ∈ pairSlices X h τ x.1 →
        b x = readPath (m τ).matrix (fun q : ConeManifold (m τ).cone => (q.1, toQuaternion q.2))
          (A - movedModel X h ψ τ) x
  simp only [← he, ← Problem.number_smul]
  exact exists_hasFamilySigns (e := (pieceTimes h.le).toEquiv) (ρ := ρ)
    (𝒦 := fun s t => W.withLimits (limits (fun _ => s) fun _ => t))
    (σ := fun s t z => (e • σ (limits (fun _ => s) fun _ => t)).sgn z
      ((Q.problem fun _ _ => ()).linearization z))
    (fun {_ _ τ _ _ _ _ _ _} hA ho₁ ho₀ hτ₁ hτ₀ =>
      (hm τ).hasSign_iff hψ hf hσ₁ hσ₀ hA ho₁ ho₀ hτ₁ hτ₀)
    (fun s t => ⟨fun z hz z' hz' h1 h2 h3 => ((hQ _).1 z hz z' hz' h1 h2 h3).imp_right fun h4 => by
      rw [Problem.Signs.smul_sgn, Problem.Signs.smul_sgn, h4], (hQ _).2⟩)
    (fun s t z hz hr => Int.isUnit_iff_abs_eq.2
      (Family.Signs.abs_sgn_eq_one _ hz.2 hz.1.isField hr))
    (fun {a b s t s' t'} hab ha hb => by
      obtain ⟨A₀, r, hA₀, h4, hr⟩ := ha
      have h5 := QuaternionBundle.Ends.eq_of_mem_withLimits (W := W)
        ⟨A₀, r, hA₀, h4.of_isGaugeEquivalent hab, hr⟩ hb
      exact ⟨congrFun h5 (.inl ()), congrFun h5 (.inr ())⟩)
    (fun τ a ha => ⟨movedModel X h ψ τ + ofPath (pairSlices X h τ) (m τ).matrix
      (fun q : ConeManifold (m τ).cone => (q.1, toQuaternion q.2)) ((m τ).iso.field.symm a), _,
      (m τ).iso.field.apply_symm_apply a, fun x hx => (m τ).isCobordism.eq_readPath_ofPath _ x hx⟩)
    (fun {τ a b A B} ha hb ⟨a', ea, haA⟩ ⟨b', eb, hbB⟩ => by
      subst ea eb
      have ha' := ((m τ).iso.isField_iff a').1 ha
      have hb' := ((m τ).iso.isField_iff b').1 hb
      exact ((m τ).isCobordism.cobordismGaugeOrbit_eq_iff ha'.1 hb'.1 haA hbB).trans
        ((m τ).iso.isGaugeEquivalent_iff ha' hb').symm)
    (fun {τ β₁ β₀ A} hA => by
      obtain ⟨-, -, ⟨hβ₁, -⟩, -, ⟨hβ₀, -⟩, -⟩ := hA.1.1
      obtain ⟨a, ha, har, X₁, X₀, hX₁, hX₀, hx⟩ := (m τ).exists_isSolution hf hβ₁ hβ₀ hA.1.2.1
      have hx' := (m τ).mem_between hx
      refine ⟨(m τ).iso.field a, ⟨a, rfl, har⟩, ⟨((m τ).iso.isSolution_iff _ _).2 ha, ?_⟩,
        ((m τ).iso.isRegular_iff ha).2 (((m τ).isIsolated_iff hf hβ₁ hβ₀ hA.1.2.1 ha hx' har).1 hA)⟩
      rw [hcls₁ β₁ hβ₁ X₁ hX₁, hcls₀ β₀ hβ₀ X₀ hX₀]
      exact ((m τ).field_mem_iff a _ _).2 hx')
    (fun {s t τ a} ⟨ha, hx⟩ hr => by
      obtain ⟨a, rfl⟩ := (m τ).iso.field.surjective a
      obtain ⟨x₁, rfl⟩ := S₁.classes.surjective s
      obtain ⟨x₀, rfl⟩ := S₀.classes.surjective t
      have ha' := ((m τ).iso.isSolution_iff _ _).1 ha
      obtain ⟨β₁, hβ₁, β₀, hβ₀, A, b, hab, hA, hb, hbr, X₁, X₀, hX₁, hX₀, rfl, rfl, hbX⟩ :=
        (m τ).exists_isGaugeEquivalent hψ hf ha' (((m τ).field_mem_iff a x₁ x₀).1 hx)
      refine ⟨(m τ).iso.field b, A, ((m τ).iso.isGaugeEquivalent_iff ha'.isField hb.isField).2 hab,
        ((m τ).iso.isField_iff b).2 hb.isField, ⟨b, rfl, hbr⟩, β₁, β₀, hcls₁ β₁ hβ₁ X₁ hX₁,
        hcls₀ β₀ hβ₀ X₀ hX₀,
        ((m τ).isIsolated_iff hf hβ₁ hβ₀ hA hb ((m τ).mem_between hbX) hbr).2 ?_⟩
      exact (((m τ).iso.isRegular_iff ha').1 hr).of_isGaugeEquivalent
        ((m τ).family.isGaugeInvariant_problem
          ((m τ).bundle.theory.isCondition_of_subsingleton _)) ha'.isField hb.isField hab)
    fun {τ β₁ β₀ A a b₁ b₀ δ} hA ⟨b, hb, har⟩ hz hr hb₁ hb₀ => by
      subst hb
      obtain ⟨-, -, ⟨hβ₁, -⟩, -, ⟨hβ₀, -⟩, -⟩ := hA.1.1
      have hz' := ((m τ).iso.isSolution_iff _ _).1 hz.1
      obtain ⟨a, ha, har', X₁, X₀, hX₁, hX₀, hx⟩ := (m τ).exists_isSolution hf hβ₁ hβ₀ hA.1.2.1
      obtain rfl : b = a := (m τ).isCobordism.form_eq_of_eqOn hz'.isField.1.1 ha.isField.1.1
        fun x hx => (har x hx).trans (har' x hx).symm
      have hr' := ((m τ).iso.isRegular_iff hz').1 hr
      refine ((isSingularCobordism_pair X h hψ τ).hasTransportSign_iff (isOrientation_pair X h τ)
        fun t x hx hS => X.complex_isOrthogonal v u h.le _ x hx hS).trans
          (((hm τ).hasTransportSign_iff hσ₁ hσ₀ hβ₁ hβ₀ hX₁ hX₀ ha hx har hr' hb₁ hb₀).trans
            (Eq.congr_right (congrArg (_ * ·) ?_)))
      have h1 := (hm τ).degree_add_degree hD₁ hD₀ ha hx hr' hd
      rw [← hcls₁ β₁ hβ₁ X₁ hX₁, ← hcls₀ β₀ hβ₀ X₀ hX₀] at h1 ⊢
      exact (mul_sign_eq h1 _ _ _ _).trans (congrArg (_ * ·) (congrArg (_ * ·)
        ((Problem.Signs.smul_sgn _ e _ _).trans (congrArg (· * _) he)).symm))

end FurtherProofs.SingularCube
