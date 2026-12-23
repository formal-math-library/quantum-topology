/-
A flat connection over the product cobordism of a link with an arc carries its orientations to
themselves.
-/
import Canon.Lemmas.InstantonFloer.StructureSigns
import Canon.Lemmas.FurtherProofs.SingularSigns.Slices
import Canon.Lemmas.FurtherProofs.SingularSigns.StaticSign

/-!
# Static solutions carry orientations to themselves

A flat connection of a link with an arc is a solution over the product cobordism that does not
depend on the time.  If the almost complex structure of the cobordism does not depend on the time
either, then transport carries each orientation of the flat connection to itself.

## Main results

* `SingularInstanton.AuxData.eq_one_of_isTransportSign`: transport along a critical connection of a
  link with an arc has the sign one.
* `SingularInstanton.CobordismData.IsProduct.hasProductSign_one`: **a static solution over the
  product cobordism carries each orientation to itself**.
-/

open scoped Manifold Quaternion Topology
open Metric (sphere)
open Set Filter SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace (Cover)

set_option maxSynthPendingDepth 3

/-- **Transport along a critical connection** carries each framing of its early end, up to a complex
framing, to the same framing of its late end. -/
private theorem IsFramedBy.eq_one {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ β : Form}
    {r : N.Slice → ℍ[ℝ]} {f : Form → ℝ} {w : Fin 3 → ℍ[ℝ] → ℝ} [CompactSpace (Cover (𝓡 3) N.Slice)]
    (hr : IsSphere V G A₀ R N.bundle r) (hf : IsTermOf V R r G A₀ f N.term) {K : FloerSlice}
    {s : K.datum.Slice → ℍ[ℝ]}
    (e : (⟨K.datum, s⟩ : Σ N : SliceDatum (𝓡 3), N.Slice → ℍ[ℝ]) = ⟨N, r⟩)
    {D : K.datum.NormalSigns} {σ : Form → Border PairPath PairPath → ℤ}
    (h : IsFramedBy K.datum V G R A₀ s f w D σ)
    (hw : ∀ a, SmoothOn (w a) V) (hβ : β ∈ criticalSet V G A₀ f) {b c : Border PairPath PairPath}
    {τ : ℤ} (hb : (cylinderData V G).IsFraming (endOperator V G f w β) b)
    (hc : (cylinderData V G).IsComplexFraming (transitionOperator V G f w (fun _ => β) fun _ => 1)
      (fun u t => complexStructure G w (u t)) (fun u t => complexStructure G w (u t)) c)
    (hτ : (cylinderData V G).IsTransportSign (fun T r => transitionOperator V G f w (fun _ => β)
        (gluingCutoff T r)) (fun T => b.transport (shift (-T)) (shift T))
      (fun T => c.append (b.transport (shift T) (shift (-T)))) τ) : τ = 1 := by
  cases e
  obtain ⟨hv, ε₀, ς, 𝒮, hς, h𝒮, hσ⟩ := h
  let X : {B // K.datum.term.IsCritical B} := ⟨_, (hr.isCritical_toForm_iff hf hβ.1).2 hβ.2⟩
  obtain ⟨h1, h2⟩ := hσ hβ (X := X) rfl hb
  rw [(h𝒮.isTransportSign_const_iff hr hf hw hv hβ.1 (X := X) rfl hς.pos hς.areEndSigns hb.1 hb.1 h2
    h2 hc).1 hτ, Int.isUnit_mul_self h1]

private local instance (ζ : SimpleFunction) : MeasurableSpace (ConeSphere ζ) := borel _

private local instance (ζ : SimpleFunction) : BorelSpace (ConeSphere ζ) := ⟨rfl⟩

/-- **Transport along a critical connection** of a link with an arc carries each framing of its
early end, up to a complex framing, to the same framing of its late end. -/
theorem _root_.SingularInstanton.AuxData.eq_one_of_isTransportSign {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M β : Form} (a : AuxData Γ M)
    (ha : IsTame Γ.complement a.metric M a.perturbation) {w : Fin 3 → ℍ[ℝ] → ℝ}
    {J : TangentField Γ.link} (hJ : unitField a.metric J.toFun = w)
    (hβ : β ∈ criticalSet Γ.complement a.metric M a.perturbation)
    {b c : Border PairPath PairPath} {τ : ℤ}
    (hb : (cylinderData Γ.complement a.metric).IsFraming
      (endOperator Γ.complement a.metric a.perturbation w β) b)
    (hc : (cylinderData Γ.complement a.metric).IsComplexFraming
      (transitionOperator Γ.complement a.metric a.perturbation w (fun _ => β) fun _ => 1)
      (fun u t => complexStructure a.metric w (u t))
      (fun u t => complexStructure a.metric w (u t)) c)
    (hτ : (cylinderData Γ.complement a.metric).IsTransportSign
      (fun T r => transitionOperator Γ.complement a.metric a.perturbation w (fun _ => β)
        (gluingCutoff T r)) (fun T => b.transport (shift (-T)) (shift T))
      (fun T => c.append (b.transport (shift T) (shift (-T)))) τ) : τ = 1 := by
  subst hJ
  obtain ⟨-, -, hG, -, -, hM, -⟩ := a.isAdmissible
  obtain ⟨ζ, T, F, R, hζ, h⟩ := hG.exists_isSphere hM
  obtain ⟨P, hP, hP'⟩ := h.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ) ha
  obtain ⟨K, s, e, hK⟩ := h.exists_isComplexOf a hζ hP (h.isTermOf hP') J
  obtain ⟨cls, σ₀, σ, hK⟩ := hK ⟨β, hβ⟩
  have h' : IsSphere Γ.complement a.metric M R (sliceDatum P).bundle fun x : ConeSphere ζ => x.1 :=
    h
  obtain ⟨D, -, hD⟩ := hK.exists_isFramedBy
  exact IsFramedBy.eq_one h' (h.isTermOf hP') e hD
    (h'.isReading.smoothOn_unitField (fun q hq => (h'.eq_inter_sphere.le hq).2) J) hβ hb hc hτ

end FurtherProofs.Orbifold

namespace SingularInstanton.CobordismData.IsProduct

open FurtherProofs.Orbifold GaugeAnalysis.InstantonChain

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}
  {a : AuxData Γ M} {c : CobordismData Γ.linkCylinder a a} {J : TangentField Γ.link}
  {j : AlmostComplexStructure Γ.linkCylinder J J} (hc : c.IsProduct)
  {J' : Gram4} (hj : ∀ t, J' t = J' 0) (hJ : j.IsOrthogonalPart c J')

include hc

/-- The spaces over the product cobordism are those over the cylinder. -/
private theorem isEquivalent :
    (cobordismSpaces c.complement c.metric).IsEquivalent (cylinderData Γ.complement a.metric) := by
  rw [hc.complement_eq, hc.metric]
  exact EndFraming.isEquivalent_cobordismSpaces
    (fun x => posDef_of_isOrbifoldMetric a.isAdmissible.2.2.1) fun _ _ => rfl

include hj hJ

omit hc in
/-- The structure of the cobordism acts on the sections over the complement as that of the vector
field. -/
private theorem restrict_applyMatrix (t : ℝ) (w : Pair) :
    restrict Γ.complement (applyMatrix (fun x => -(J' t x).transpose) w) =
      restrict Γ.complement (complexStructure a.metric (unitField a.metric J.toFun) w) := by
  have h1 {x : ℍ[ℝ]} (hx : x ∈ Γ.complement) :=
    hJ.ends₁ (-1) le_rfl x hx.1 (fun i θ e => hx.2 (.inl ⟨i, θ, e⟩)) w
  rw [hj t, ← hj (-1)]
  exact Prod.ext (indicator_congr fun x hx => (h1 hx).1)
    (funext fun k => indicator_congr fun x hx => (h1 hx).2 k)

omit hc hj hJ in
/-- A section with compact support in the complement vanishes off it. -/
private theorem restrict_of_mem_testSections {u : PairPath}
    (hu : u ∈ (cylinderData Γ.complement a.metric).testSections) (t : ℝ) :
    restrict Γ.complement (u t) = u t := by
  obtain ⟨-, -, -, K, -, hK, h0⟩ := hu
  have h1 {x : ℍ[ℝ]} (hx : x ∉ Γ.complement) := h0 t x fun h => hx (hK _ h)
  refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
    by_cases hx : x ∈ Γ.complement <;> simp [restrict, hx, h1]

/-- **The deformed operators** of the model are those of the Floer complex, if the perturbation has
no Hessian there. -/
private theorem deformedOperator_eq (h0 : ∀ u, IsOrbifoldSmooth Γ.complement a.metric M u → ∀ i,
      ∀ x ∈ Γ.complement,
        HasDerivAt (fun s : ℝ => variation Γ.complement a.perturbation (M + s • u.2) i x) 0 0)
    (s : ℝ → ℝ) {u : PairPath} (hu : u ∈ (cobordismSpaces c.complement c.metric).testSections) :
    deformedOperator c.complement c.metric c.perturbation J' (fun _ => (0, M)) s u =
      transitionOperator Γ.complement a.metric a.perturbation (unitField a.metric J.toFun)
        (fun _ => M) s u := by
  obtain ⟨-, -, hG, -, -, hM, -⟩ := a.isAdmissible
  obtain ⟨ζ, T, F, R, hζ, h⟩ := hG.exists_isSphere hM
  have hu' := hc.isEquivalent.testSections_eq ▸ hu
  have hI {u : PairPath} (hu : u ∈ (cylinderData Γ.complement a.metric).testSections) :=
    h.complexStructure_mem_testSections
      (h.isReading.smoothOn_unitField (fun q hq => (h.eq_inter_sphere.le hq).2) J) hu
  have hI' : oneFormStructure J' u =
      fun t => complexStructure a.metric (unitField a.metric J.toFun) (u t) := funext fun t => by
    have h1 := restrict_applyMatrix hj hJ t (u t)
    rwa [← EndFraming.applyMatrix_restrict, restrict_of_mem_testSections hu',
      restrict_of_mem_testSections (hI hu')] at h1
  have h1 {u : PairPath} (hu : u ∈ (cylinderData Γ.complement a.metric).testSections) :=
    hc.cobordismOperator_eq h0 (hc.isEquivalent.testSections_eq.symm ▸ hu)
      (P := fun _ C => starTwo a.metric (variation Γ.complement a.perturbation C))
      fun t k x hx => by
        simpa only [one_smul] using hasDerivAt_starTwo_smul (G := a.metric) (k := k)
          (fun d => h0 _ (a.isOrbifoldSmooth_of_mem hu t) d x hx) 1
  have e : deformedOperator c.complement c.metric c.perturbation J' (fun _ => (0, M)) s u =
      deformedOperator c.complement c.metric
        (fun _ C => starTwo a.metric (variation Γ.complement a.perturbation C)) J'
          (fun _ => (0, M)) s u := by
    unfold deformedOperator
    rw [hI', h1 hu', h1 (hI hu')]
  rw [e, hc.complement_eq, hc.metric, (funext hj : J' = fun _ => J' 0)]
  exact EndFraming.deformedOperator_eq (h.isReading.isOpen.preimage continuous_snd)
    (fun x hx => hx.1) (fun x hx => (posDef_of_isOrbifoldMetric hG hx).1) (fun _ _ => rfl)
    (fun x => posDef_of_isOrbifoldMetric hG) (restrict_applyMatrix hj hJ 0)
    (fun x hx => hJ.mul_self 0 x hx.1) (fun u hu r x hx k =>
      ⟨(h0 _ (a.isOrbifoldSmooth_of_mem hu r) k x hx).differentiableAt,
        (h0 _ (a.isOrbifoldSmooth_of_mem (hI hu) r) k x hx).differentiableAt⟩) s hu'

omit hc in
/-- The structure of the cobordism acts on classes of one-forms as that of the vector field. -/
private theorem valueAt_oneFormStructure {u : PairPath} {p : ℝ × EuclideanSpace ℝ (Fin 4)}
    (hp : toQuaternion p.2 ∉ Γ.complement → valueAt u p = 0) :
    valueAt (oneFormStructure J' u) p =
      valueAt (fun t => complexStructure a.metric (unitField a.metric J.toFun) (u t)) p := by
  by_cases hx : toQuaternion p.2 ∈ Γ.complement
  · have h1 := hJ.ends₁ (-1) le_rfl _ hx.1 (fun i θ e => hx.2 (.inl ⟨i, θ, e⟩)) (u p.1)
    rw [hj (-1), ← hj p.1] at h1
    exact Prod.ext h1.1 (funext h1.2)
  · have h1 : (u p.1).1 (toQuaternion p.2) = 0 := congrArg Prod.fst (hp hx)
    have h2 (k : Fin 3) : (u p.1).2 k (toQuaternion p.2) = 0 :=
      congrFun (congrArg Prod.snd (hp hx)) k
    refine Prod.ext ?_ (funext fun k => ?_) <;>
      simp [valueAt, oneFormStructure, applyMatrix, complexStructure, starTwo, h1, h2]

/-- It acts in the same way on the values. -/
private theorem valueAt_valueStructure {u : PairPath} {p : ℝ × EuclideanSpace ℝ (Fin 4)}
    (hp : toQuaternion p.2 ∉ Γ.complement → valueAt u p = 0) :
    valueAt (valueStructure c.metric J' u) p =
      valueAt (fun t => complexStructure a.metric (unitField a.metric J.toFun) (u t)) p := by
  refine Eq.trans ?_ (valueAt_oneFormStructure hj hJ hp)
  by_cases hx : toQuaternion p.2 ∈ Γ.complement
  · have h1 : symbolMatrix (c.metric p.1 (toQuaternion p.2)) = 1 := by
      rw [hc.metric]
      exact (EndFraming.inv_det_symbol_productGram (isUnit_iff_ne_zero.2
        (posDef_of_isOrbifoldMetric a.isAdmissible.2.2.1 hx).det_pos.ne')).2.2
    simp [valueAt, oneFormStructure, valueStructure, applyMatrix, h1]
  · have h1 : (u p.1).1 (toQuaternion p.2) = 0 := congrArg Prod.fst (hp hx)
    have h2 (k : Fin 3) : (u p.1).2 k (toQuaternion p.2) = 0 :=
      congrFun (congrArg Prod.snd (hp hx)) k
    refine Prod.ext ?_ (funext fun k => ?_) <;>
      simp [valueAt, oneFormStructure, valueStructure, applyMatrix, h1, h2]

/-- **A static solution carries each orientation to itself**, for an almost complex structure that
does not depend on the time. -/
theorem hasProductSign_one (ha : IsTame Γ.complement a.metric M a.perturbation)
    (hM : M ∈ criticalSet Γ.complement a.metric M a.perturbation) (hθ : a.basepoint = M)
    (h0 : ∀ u, IsOrbifoldSmooth Γ.complement a.metric M u → ∀ i, ∀ x ∈ Γ.complement,
      HasDerivAt (fun s : ℝ => variation Γ.complement a.perturbation (M + s • u.2) i x) 0 0)
    (hi : HasInjectiveHessian Γ.complement a.metric M (fun _ => 0) M)
    {o : Set (Border PairPath PairPath)} (ho : o ∈ endOrientations a J M) :
    c.HasProductSign j (fun _ => (0, M)) {b | b.m = 0 ∧ b.n = 0} o o 1 := by
  obtain ⟨μ, -, -, h1⟩ := hc.exists_hasProductSign ha hθ h0 hi j hJ
  obtain ⟨s, h2, -⟩ := h1 o (hθ.symm ▸ ho) o (hθ.symm ▸ ho)
  suffices hs : s = 1 from hs ▸ h2
  obtain ⟨b, hb, hb'⟩ : ∃ b, (cylinderData Γ.complement a.metric).IsFraming
      (endOperator Γ.complement a.metric a.perturbation (unitField a.metric J.toFun) M) b ∧
        b ∈ o := by
    obtain ⟨σ, h, -⟩ := a.exists_hasFramingSigns ha J
    rw [hθ] at h
    obtain ⟨⟨b, hb, rfl⟩, -⟩ := ho
    exact ⟨b, hb, hb, Int.isUnit_mul_self (h.isUnit hb) ▸ h.hasRelSign hb hb⟩
  let e : Border PairPath PairPath := ⟨0, 0, 0, 0, 0⟩
  have he : e.m = 0 ∧ e.n = 0 := ⟨rfl, rfl⟩
  obtain ⟨-, ⟨f, hf⟩, h3⟩ := hJ.hasTransportSign_iff.1 (h2 e he b hb' b hb')
  have h4 := h3 f hf
  simp only [Border.append_of_level_zero_left he, Border.productSign_of_level_zero he,
    one_mul] at h4
  have hE := hc.isEquivalent
  let S := cobordismSpaces c.complement c.metric
  have hD (s : ℝ → ℝ) (u : PairPath) (hu : u ∈ S.testSections) :=
    hc.deformedOperator_eq hj hJ h0 s hu
  have hz (s : ℝ → ℝ) (u : PairPath) (_ : u ∈ S.testSections) (p : ℝ × EuclideanSpace ℝ (Fin 4))
      (hp : toQuaternion p.2 ∉ S.slice p.1) : valueAt (deformedOperator c.complement c.metric
        c.perturbation J' (fun _ => (0, M)) s u) p = 0 :=
    EndFraming.valueAt_deformedOperator hp
  have hS {F F' : PairPath → PairPath} (hF : ∀ u (p : ℝ × EuclideanSpace ℝ (Fin 4)),
      (toQuaternion p.2 ∉ Γ.complement → valueAt u p = 0) → valueAt (F u) p = valueAt (F' u) p)
      (u : SectionClass) (hu : S.IsSupported u) : mapClass F u = mapClass F' u :=
    toClass_congr (hu.mono fun p hp => hF _ p fun hx => (valueAt_ofClass u p).trans
      (hp (by simpa only [S, cobordismSpaces, hc.complement_eq] using hx)))
  exact a.eq_one_of_isTransportSign ha rfl hM hb (hE.isComplexFraming (hD _) (hz _)
    (hS fun _ _ => valueAt_oneFormStructure hj hJ)
      (hS fun _ _ => hc.valueAt_valueStructure hj hJ) hf)
      ((hE.isTransportSign_iff (fun _ _ => hD _) fun _ _ => hz _).1 h4)

end SingularInstanton.CobordismData.IsProduct
