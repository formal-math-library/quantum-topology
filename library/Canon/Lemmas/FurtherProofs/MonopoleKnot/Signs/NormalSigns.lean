/-
Signs of the linearised monopole equations in normal form.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CoherentClasses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.GaugeParts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PartTerms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SplitSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TransportSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TurnedDegrees
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TurnedLimits

/-!
# Signs in normal form

Over a four-manifold with ends the linearised monopole equations with given limits have coherent
signs.  If the limits act on forms and on spinors, these are the signs of the operators on forms.
So an orientation of the operators on forms fixes the signs for all limits, and with them the
orientations of the linearised equations at all monopoles.  Isomorphisms of spin-c structures change
them as their diffeomorphisms do for forms.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.NormalSigns`: signs over the cylinder over a slice.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.NormalSigns`: signs over a manifold with ends.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.nonempty_normalSigns`: **they exist**.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.NormalSigns.areClassSigns`: **orientations at all
  monopoles**.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.NormalSigns.isMultiple`: isomorphisms.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Function Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot MetricBundle

namespace SliceDatum

/-- **Signs over the cylinder** over a slice: those of the operators for all limits, in normal form,
and the orientations of the trajectories which they give. -/
structure NormalSigns (D : SliceDatum) where
  /-- The signs of the operators.  The later half of a cylinder stands first. -/
  line : D.LineSigns
  isNormalLine (h : (-1 : ℝ) * -1 = 1) : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) h a)
    (fun s t : D.Label => D.lines (-1) h s.term t.term) D.jetTurns D.lpTurns (range .inr)
    (fun _ _ => complexSigns D.jetsI D.lpI) line
  /-- The orientations of the trajectories. -/
  signs : D.Signs
  areGivenBy : signs.AreGivenBy line

namespace NormalSigns

variable {D : SliceDatum} (σ : D.NormalSigns) {ε : ℝ} (hε : ε * ε = 1)
include hε

private theorem orients_endSigns (s t : D.Label) :
    Orients (D.lines ε hε s.term t.term) (endSigns ε σ.line s t) :=
  SliceDatum.orients_endSigns (σ.isNormalLine (by norm_num)) hε s t

private theorem isMultiple_endSigns (g : D.turns) (s t : D.Label) :
    IsMultiple 1 (D.lines ε hε s.term t.term) (endSigns ε σ.line s t)
      ((endSigns ε σ.line (g • s) (g • t)).carried (D.jetTurns g).symm (D.lpTurns g).symm) :=
  SliceDatum.isMultiple_endSigns (σ.isNormalLine (by norm_num)) hε g s t

/-- At complex linear limits the signs are the complex ones. -/
private theorem isMultiple_complexSigns (s t : D.ComplexTerm) :
    IsMultiple 1 (D.lines ε hε s.1 t.1) (endSigns ε σ.line (.inr s) (.inr t))
      (complexSigns D.jetsI D.lpI) :=
  isMultiple_endSigns_of_neg (𝒟 := fun ε hε (s t : D.Label) => D.lines ε hε s.term t.term) hε
    (fun h h' _ _ => lines_of_neg h' h rfl _ _)
    (fun h => (σ.isNormalLine h).eq_given (mem_range_self s) (mem_range_self t))
    fun h => (σ.isNormalLine h).eq_given (mem_range_self t) (mem_range_self s)

end NormalSigns

end SliceDatum

namespace SpincBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {N : κ → SliceDatum} {ε : κ → ℝ}

/-- **Signs in normal form** over a manifold with ends.  They are coherent for the order `r` of the
ends on each side and for the signs `s` over the cylinders.  If the limits act on forms, as `ρ`, and
on spinors, they are the signs `o` of the operators on forms. -/
structure NormalSigns (W : S.Ends N ε) (r : κ → ℕ) (p : ∀ k, (N k).CriticalClass → ZMod 2)
    (s : ∀ k, (N k).NormalSigns) (ρ : ∀ k, (N k).metric.FormTerm) (o : FormSigns T) where
  /-- The signs for all limits and metrics. -/
  sign : (∀ k, (N k).Label) → T.Metric → BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)
  /-- The parities of the operators. -/
  parity : (∀ k, (N k).Label) → ZMod 2
  hasParity (x : ∀ k, (N k).Label) (G : T.Metric) : HasParity (W.operators x G) (parity x)
  areCoherent : W.AreCoherent (endSign ε r (fun k s => s.degree (p k)) parity)
    (fun k => endSigns (ε k) (s k).line) sign
  isSum (c : ∀ k, (N k).SpinorTerm) (G : T.Metric) :
    IsSum (o.operators G) (o.sign G) (W.spinorClass c G) (complexSigns S.jetsI (spinorI T.volume))
      (carriedClass (prodJets (trivial T ℝ).forms S.plus)
        (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] T.volume)
        (W.operators (fun k => .inr (SliceDatum.splitLimit (ρ k) (c k))) G))
      ((sign (fun k => .inr (SliceDatum.splitLimit (ρ k) (c k))) G).carried
        (prodJets (trivial T ℝ).forms S.plus) (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] T.volume))

variable {W : S.Ends N ε} {r : κ → ℕ} {p : ∀ k, (N k).CriticalClass → ZMod 2}
  {s : ∀ k, (N k).NormalSigns} {ρ : ∀ k, (N k).metric.FormTerm} {o : FormSigns T}
  (hN : ∀ k, (N k).IsRegular) (d : ∀ k, (N k).OrientationData)
  (hp : ∀ k a, p k a = (((d k).framing a).n + ((d k).framing a).m : ℕ))

include hN hp in
/-- **Signs in normal form exist**, if the ends on each side have different places. -/
theorem nonempty_normalSigns (hr : ∀ j k, ε j = ε k → r j = r k → j = k)
    (ho : o.operators = W.isEndSystem.formClass ρ) : Nonempty (W.NormalSigns r p s ρ o) := by
  obtain ⟨c, hc⟩ := W.exists_hasParity hN d hp
  have h1 := W.exists_areCoherent hN d hp (fun k => (s k).orients_endSigns (W.sign_mul_self k))
    (r := r) (fun k t t' t'' => .of_forall fun b => SliceDatum.multiplies_endSigns
      ((s k).isNormalLine (by norm_num)) _ (hN k)
      ((N k).hasParity_lines (hN k).hasRegularLines (d k) (hp k) _ _) b t t' t'') hr hc
  obtain ⟨σ, hσ⟩ := h1
  have h2 : OrientsMoving formOperator (W.isEndSystem.formClass ρ) o.sign := ho ▸ o.orientsMoving
  have h3 := hσ.exists_areCoherent_isSum hN (fun k => (s k).orients_endSigns (W.sign_mul_self k))
    (fun k => (s k).isMultiple_complexSigns (W.sign_mul_self k))
    (fun x k t => by simp [endSign, SliceDatum.Label.degree]) h2
  obtain ⟨σ', h4, h5⟩ := h3
  exact ⟨⟨σ', _, hc, h4, fun c G => ho ▸ h5 c G⟩⟩

namespace NormalSigns

variable (σ : W.NormalSigns r p s ρ o)

omit [DecidableEq κ] in
/-- Operators on spinors with complex linear limits. -/
private theorem isAlmostComplex {c : ∀ k, (N k).SpinorTerm} {G : T.Metric}
    {K : S.plus.jets →L[ℝ] Lp ℍ[ℝ] 2 T.volume} (hK : K ∈ W.spinorClass c G) :
    PropertyP.IsAlmostComplex S.jetsI (spinorI T.volume) K := by
  have h1 (k : κ) : (c k).operator ∘L (N k).spinc.jetsI =
    spinorI (N k).metric.cylinder.volume ∘L (c k).operator :=
      SliceDatum.spinorLine_comp_jetsI (c k).2.1
  have h2 := SpincBundle.isAlmostComplex_of_mem_endClass (S := S) W.isEndSystem
    (S₀ := fun k => (N k).spinc) fun k => (N k).spinors.isIdentification_translate
  have h3 := h2 W.isIdentification_plus (G := G) (L := fun k => (c k).operator) (D := K) h1
  exact h3 hK

/-- The signs are those of the operators on forms. -/
private theorem isPart (c : ∀ k, (N k).SpinorTerm) (G : T.Metric) :
    o.IsPart S G (W.operators (fun k => .inr (SliceDatum.splitLimit (ρ k) (c k))) G)
      (σ.sign (fun k => .inr (SliceDatum.splitLimit (ρ k) (c k))) G) :=
  ⟨_, ((W.hasEnds_isMoving_spinors.2 c).isOperatorClass G), fun _ => isAlmostComplex, σ.isSum c G⟩

omit [Fintype κ] [DecidableEq κ] in
/-- Gauge transformations keep the given limits on forms. -/
private theorem exists_smul_eq (ρ : ∀ k, (N k).metric.FormTerm) (g : ∀ k, (N k).turns)
    (c : ∀ k, (N k).SpinorTerm) : ∃ c' : ∀ k, (N k).SpinorTerm,
      (fun k => g k • (.inr (SliceDatum.splitLimit (ρ k) (c k)) : (N k).Label)) =
        fun k => .inr (SliceDatum.splitLimit (ρ k) (c' k)) := by
  choose c' hc using fun k => SliceDatum.exists_smul_eq_prodTerm
    (β := SliceDatum.splitLimit (ρ k) (c k)) rfl (g k)
  exact ⟨c', funext fun k => congrArg Sum.inr (Subtype.ext (hc k))⟩

include hN hp in
/-- **Signs in normal form orient the linearised equations** at all monopoles. -/
theorem areClassSigns : W.AreClassSigns r p (fun k => (s k).signs)
    (fun B => W.operators fun k => .inl (B k)) fun B => σ.sign fun k => .inl (B k) := by
  refine σ.areCoherent.areClassSigns hN d hp σ.hasParity (fun k => (s k).areGivenBy) ?_
  refine SpincBundle.Ends.areGaugeSigns_of_isPart (G := 1) (o := o) hN
    (fun k => (s k).orients_endSigns (W.sign_mul_self k))
    (fun k => (s k).isMultiple_endSigns (W.sign_mul_self k)) (fun x k t => endSign_mul_self _ _ _)
    (fun g x k t => W.endSign_smul hN d hp σ.hasParity g x k t)
    σ.areCoherent (x := fun k => .inr (SliceDatum.splitLimit (ρ k) (Classical.arbitrary _)))
    fun g => ?_
  obtain ⟨c, hc⟩ := exists_smul_eq ρ g fun k => Classical.arbitrary _
  rw [hc]
  exact σ.isPart c 1

section Transport

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [MeasurableSpace M'] [BorelSpace M'] [BoundarylessManifold I' M']
  [SigmaCompactSpace M'] [T2Space M'] {T' : MetricFrame I' M' 4} {S' : SpincBundle T'}
  {W' : S'.Ends N ε} {o' : FormSigns T'} (σ' : W'.NormalSigns r p s ρ o') {F : S'.Transport S}
  {η : ∀ k, (N k).Slice → Circle} (h : F.IsFlat W' W η) {a : S.pairs.jets ≃L[ℝ] S'.pairs.jets}
  {b : Lp PairSpace 2 T.volume ≃L[ℝ] Lp PairSpace 2 T'.volume}
  (ha : ∀ J w, S'.pairs.IsJet (a J).1 (fun x => F.linear x (w (F.map x))) ↔ S.pairs.IsJet J.1 w)
  (hb : ∀ f, ∀ᵐ x ∂T'.volume, b f x = F.value x (f (F.map x))) {G : T.Metric}
  (hG : G.toStretch = F.metric)
include ha hb hG

private theorem parity_turn (x : ∀ k, (N k).Label) :
    σ'.parity (fun k => h.turn k • x k) = σ.parity x := by
  obtain ⟨q, q', K, hK, i⟩ :=
    ((σ.areCoherent.orientsMoving x).isOperatorClass G).exists_isInvertible
  have h1 : corner (carried a b K) ∈ W'.operators (fun k => h.turn k • x k) 1 := by
    rw [corner_carried]
    exact h.comp_comp_mem_operators ha hb hG hK
  exact (σ'.hasParity _ 1 h1 (isInvertible_carried i)).symm.trans (σ.hasParity x G hK i)

include hN in
/-- **Isomorphisms of spin-c structures** change signs in normal form as their diffeomorphisms do
for one-forms. -/
theorem isMultiple {e : ℤˣ} (he : o.AgreesAlong o' F.map e) (x : ∀ k, (N k).Label) :
    IsMultiple e (W.operators x G) (σ.sign x G)
      ((σ'.sign (fun k => h.turn k • x k) 1).carried a.symm b.symm) := by
  obtain ⟨c, hc⟩ := exists_smul_eq ρ h.turn fun k => Classical.arbitrary _
  refine h.isMultiple hN ha hb σ.areCoherent σ'.areCoherent
    (fun k => (s k).orients_endSigns (W.sign_mul_self k))
    (fun k => (s k).isMultiple_endSigns (W.sign_mul_self k)) (fun x k t => endSign_mul_self _ _ _)
    (fun x k t => ?_) hG (σ.isPart _ G) (hc ▸ σ'.isPart c 1) he x
  simp only [endSign, SliceDatum.Label.degree_smul, parity_turn σ σ' h ha hb hG]

end Transport

end NormalSigns

end SpincBundle.Ends

end FurtherProofs.MonopoleKnot
