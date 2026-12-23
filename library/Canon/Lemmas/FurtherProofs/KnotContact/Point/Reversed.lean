/-
The chords and discs of a knot and a point, read backwards.
-/
import Canon.KnotContact.LinkWord
import Canon.Lemmas.KnotContact.HalfPlane.TwoEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Convergence
import Canon.Lemmas.FurtherProofs.KnotContact.Quadric.Basic
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.Conjugate
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.FrameAngles

/-!
# Discs backwards

The change of sign of covectors reverses the Reeb flow.  It carries chords that go to the knot from
the point to chords that go to the point from the knot.  With a reflection of the half plane it
carries discs to discs, the punctures and the boundary arcs of which have the opposite order.

## Main definitions

* `KnotContact.reverseCovector`: the change of sign of covectors.
* `KnotContact.reverseStructure`, `KnotContact.LinkChord.reverse`, `KnotContact.LinkDisc.reverse`:
  its action on almost complex structures, chords and discs.
* `KnotContact.reverseCoordinates`: its action on coordinates of the ends of chords.

## Main results

* `KnotContact.reverseStructure_quadricStructure`: the structure of the quadric is kept.
* `KnotContact.IsDisc.reverse`: discs are carried to discs.
* `KnotContact.LinkDisc.HasArcClass.reverse`: the classes of the boundary arcs are inverted.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff ComplexConjugate

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-- The change of sign of covectors. -/
def reverseCovector : Phase →L[ℝ] Phase :=
  (ContinuousLinearMap.fst ℝ Space Space).prod (-ContinuousLinearMap.snd ℝ Space Space)

theorem reverseCovector_apply (x : Phase) : reverseCovector x = (x.1, -x.2) :=
  rfl

theorem reverseCovector_reverseCovector (x : Phase) : reverseCovector (reverseCovector x) = x := by
  simp [reverseCovector_apply]

/-- The change of sign as an equivalence. -/
private def reverseEquiv : Phase ≃L[ℝ] Phase :=
  .equivOfInverse reverseCovector reverseCovector reverseCovector_reverseCovector
    reverseCovector_reverseCovector

theorem reverseCovector_mem_unitConormal {x : Phase} (hx : x ∈ unitConormal K) :
    reverseCovector x ∈ unitConormal K := by
  simpa [unitConormal, reverseCovector_apply] using hx

/-- The link is kept. -/
private theorem reverseCovector_mem_link {x : Phase} (hx : x ∈ unitConormal K ∪ unitFibre p) :
    reverseCovector x ∈ unitConormal K ∪ unitFibre p :=
  hx.imp reverseCovector_mem_unitConormal fun h => ⟨h.1, (norm_neg _).trans h.2⟩

/-- The cone over the link is kept. -/
private theorem reverseCovector_mem_cone {x : Phase} (hx : x ∈ conormalCone K ∪ fibreCone p) :
    reverseCovector x ∈ conormalCone K ∪ fibreCone p := by
  simpa [conormalCone, fibreCone, reverseCovector_apply] using hx

namespace LinkChord

/-- A chord backwards. -/
def reverse (c : LinkChord K p) : LinkChord K p where
  start := reverseCovector c.finish
  length := c.length
  length_pos := c.length_pos
  start_mem := reverseCovector_mem_link c.finish_mem
  finish_mem := by
    have h : reebFlow c.length (reverseCovector c.finish) = reverseCovector c.start := by
      simp [reebFlow, reverseCovector_apply, finish]
    exact h ▸ reverseCovector_mem_link c.start_mem

theorem finish_reverse (c : LinkChord K p) : c.reverse.finish = reverseCovector c.start := by
  simp [finish, reverse, reebFlow, reverseCovector_apply]

theorem reverse_reverse (c : LinkChord K p) : c.reverse.reverse = c := by
  refine LinkChord.ext ?_ rfl
  change reverseCovector c.reverse.finish = c.start
  rw [finish_reverse, reverseCovector_reverseCovector]

/-- A chord that goes to the knot from the point goes to the point from the knot backwards. -/
theorem IsToKnot.reverse {c : LinkChord K p} (h : c.IsToKnot) : c.reverse.IsFromKnot :=
  ⟨reverseCovector_mem_unitConormal h.2,
    c.finish_reverse ▸ ⟨h.1.1, (norm_neg _).trans h.1.2⟩⟩

/-- A chord that goes to the point from the knot goes to the knot from the point backwards. -/
theorem IsFromKnot.reverse {c : LinkChord K p} (h : c.IsFromKnot) : c.reverse.IsToKnot :=
  ⟨⟨h.2.1, (norm_neg _).trans h.2.2⟩, c.finish_reverse ▸ reverseCovector_mem_unitConormal h.1⟩

/-- A pure chord is pure backwards. -/
theorem IsPure.reverse {c : LinkChord K p} (h : c.IsPure) : c.reverse.IsPure :=
  ⟨reverseCovector_mem_unitConormal h.2, c.finish_reverse ▸ reverseCovector_mem_unitConormal h.1⟩

end LinkChord

/-- An almost complex structure after the change of sign, which is antiholomorphic. -/
def reverseStructure (J : Phase → Phase →L[ℝ] Phase) (x : Phase) : Phase →L[ℝ] Phase :=
  -(reverseCovector ∘L J (reverseCovector x) ∘L reverseCovector)

theorem reverseStructure_apply (x v : Phase) :
    reverseStructure J x v = -reverseCovector (J (reverseCovector x) (reverseCovector v)) :=
  rfl

/-- **Cylindrical structures** are carried to cylindrical structures. -/
theorem IsCylindrical.reverse (hJ : IsCylindrical J) : IsCylindrical (reverseStructure J) := by
  have h0 {x : Phase} (hx : x.2 ≠ 0) : (reverseCovector x).2 ≠ 0 := neg_ne_zero.2 hx
  have hc {x v : Phase} (hv : v ∈ contactSpace x) :
      reverseCovector v ∈ contactSpace (reverseCovector x) := by
    simpa [contactSpace, reverseCovector_apply] using hv
  have hn {x v : Phase} (hv : v ∈ contactSpace x) : -v ∈ contactSpace x := by
    simpa [contactSpace] using hv
  have hp (v w : Phase) : liouvillePairing (reverseCovector v) (reverseCovector w) =
      -liouvillePairing v w := by
    simp [liouvillePairing, reverseCovector_apply]
    ring
  have hp' (v w : Phase) : liouvillePairing v (-reverseCovector w) =
      liouvillePairing (reverseCovector v) w := by
    simp [liouvillePairing, reverseCovector_apply]
  refine ⟨?_, fun x hx v => ?_, fun x hx => ?_, fun x hx v hv => ?_, fun x hx v hv hv0 => ?_,
    fun x hx v hv w hw => ?_, fun x c hx hc v => ?_⟩
  · exact (contDiffOn_const.clm_comp ((hJ.contDiffOn.comp reverseCovector.contDiff.contDiffOn
      fun x hx => h0 hx).clm_comp contDiffOn_const)).neg
  · simp only [reverseStructure_apply, map_neg, reverseCovector_reverseCovector,
      hJ.apply_apply _ (h0 hx), neg_neg]
  · have h := hJ.apply_radial _ (h0 hx)
    have e : reverseCovector (0, x.2) = (0, (reverseCovector x).2) := rfl
    rw [reverseStructure_apply, e, h]
    simp [reverseCovector_apply]
  · have h := hc (hJ.mapsTo_contact _ (h0 hx) _ (hc hv))
    rw [reverseCovector_reverseCovector] at h
    exact hn h
  · rw [reverseStructure_apply, hp']
    refine hJ.pairing_pos _ (h0 hx) _ (hc hv) fun h => hv0 ?_
    rw [← reverseCovector_reverseCovector v, h, map_zero]
  · simp only [reverseStructure_apply]
    rw [hp', map_neg, reverseCovector_reverseCovector, ← neg_neg (liouvillePairing v w), ← hp,
      ← hJ.pairing_map _ (h0 hx) _ (hc hv) _ (hc hw)]
    simp [liouvillePairing, reverseCovector_apply]
    ring
  · have h := hJ.apply_scale (reverseCovector x) c (h0 hx) hc (reverseCovector v)
    simp only [reverseCovector_apply, smul_neg] at h
    simp [reverseStructure_apply, reverseCovector_apply, h]

/-- Convergence of structures is kept. -/
theorem StructureTendsto.reverse {R : ℝ} {J : ℕ → Phase → Phase →L[ℝ] Phase}
    {J₀ : Phase → Phase →L[ℝ] Phase} (h : StructureTendsto R J J₀) :
    StructureTendsto R (fun n => reverseStructure (J n)) (reverseStructure J₀) := by
  refine ⟨fun m C hC hC0 => ?_, fun n x hx hR => ?_⟩
  · let s : Set Phase := {x | x.2 ≠ 0}
    have hs : reverseEquiv ⁻¹' s = s := by
      ext x
      exact neg_ne_zero
    have hU : UniqueDiffOn ℝ s := (isOpen_ne_fun continuous_snd continuous_const).uniqueDiffOn
    let L : (Phase →L[ℝ] Phase) ≃L[ℝ] (Phase →L[ℝ] Phase) :=
      (reverseEquiv.arrowCongr reverseEquiv).trans (.neg ℝ)
    let Φ : (Phase [×m]→L[ℝ] (Phase →L[ℝ] Phase)) →L[ℝ] (Phase [×m]→L[ℝ] (Phase →L[ℝ] Phase)) :=
      (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin m => Phase) _ _
        (L : (Phase →L[ℝ] Phase) →L[ℝ] (Phase →L[ℝ] Phase))).comp
      (ContinuousMultilinearMap.compContinuousLinearMapL fun _ => reverseCovector)
    have e (J : Phase → Phase →L[ℝ] Phase) {x : Phase} (hx : x ∈ s) :
        iteratedFDerivWithin ℝ m (reverseStructure J) s x =
          Φ (iteratedFDerivWithin ℝ m J s (reverseCovector x)) := by
      have h1 := L.iteratedFDerivWithin_comp_left (J ∘ reverseEquiv) hU hx m
      have h2 := reverseEquiv.iteratedFDerivWithin_comp_right J hU
        (x := x) (show reverseEquiv x ∈ s from neg_ne_zero.2 hx) m
      rw [hs] at h2
      rw [h2] at h1
      exact h1
    have hΦ : UniformContinuous Φ := uniformContinuous_addMonoidHom_of_continuous Φ.continuous
    refine (((hΦ.comp_tendstoUniformlyOn ((h.tendsto m (reverseCovector '' C)
      (hC.image reverseCovector.continuous) ?_).comp reverseCovector)).mono
        (subset_preimage_image _ _)).congr (.of_forall fun n x hx => ?_)).congr_right fun x hx => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact neg_ne_zero.2 (hC0 hx)
    · exact (e (J n) (hC0 hx)).symm
    · exact (e J₀ (hC0 hx)).symm
  · rw [reverseStructure, reverseStructure, h.far n (reverseCovector x) (neg_ne_zero.2 hx) hR]

/-- A structure that is given on the contact planes by one matrix becomes such a structure. -/
private theorem reverseStructure_planarStructure (a b : Phase → ℝ) :
    reverseStructure (planarStructure a b) =
      planarStructure (fun x => -a (reverseCovector x)) fun x => b (reverseCovector x) := by
  have hd (x : Phase) : direction (reverseCovector x) = -direction x := by
    simp [direction, reverseCovector_apply]
  funext x
  refine ContinuousLinearMap.ext fun v => ?_
  rw [reverseStructure_apply]
  simp only [planarStructure, hd]
  generalize a (reverseCovector x) = a
  generalize b (reverseCovector x) = b
  simp [reverseCovector_apply]
  constructor <;> module

/-- The structure of the quadric is kept. -/
theorem reverseStructure_quadricStructure (κ : Space → ℝ) :
    reverseStructure (quadricStructure κ) = quadricStructure κ := by
  have hd (x : Phase) : direction (reverseCovector x) = -direction x := by
    simp [direction, reverseCovector_apply]
  have hl (x : Phase) : level (reverseCovector x) = -level x := by
    rw [level, hd, inner_neg_right]
    rfl
  have hf (x : Phase) : foot (reverseCovector x) = foot x := by
    rw [foot, hd, hl, neg_smul_neg]
    rfl
  have h1 (x : Phase) : (reverseCovector x).1 = x.1 := rfl
  rw [quadricStructure, reverseStructure_planarStructure]
  simp only [hl, hf, h1, mul_neg, neg_div, neg_neg, neg_sq]

/-- The reflection of the half plane. -/
private def mirror : ℂ ≃ₗᵢ[ℝ] ℂ :=
  Complex.conjLIE.trans (.neg ℝ)

private theorem mirror_apply (z : ℂ) : mirror z = -conj z :=
  rfl

/-- Decay at an end of the strip is kept by the reflection of the strip. -/
private theorem isExpDecaying_mirror {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {σ : ℝ}
    {g : ℂ → F} (h : IsExpDecaying σ g) : IsExpDecaying σ fun w => g (endFlip (mirror w)) := by
  have hs : mirror ⁻¹' endStrip = endStrip := by
    ext w
    simp [endStrip, mirror_apply]
  intro n
  obtain ⟨δ, hδ, C, R, hC⟩ := h n
  refine ⟨δ, hδ, C, R, fun w hw hr => ?_⟩
  have hw' : mirror w ∈ endStrip := by rwa [← hs] at hw
  have h1 := mirror.norm_iteratedFDerivWithin_comp_right (fun w => g (endFlip w))
    uniqueDiffOn_endStrip hw' n
  have hre : (endFlip (mirror w)).re = w.re := by simp [endFlip, mirror_apply]
  have h2 := hC _ (endFlip_mem hw') (by rwa [hre])
  rw [hs, norm_iteratedFDerivWithin_endFlip g n hw'] at h1
  rw [hre] at h2
  exact h1.trans_le h2

/-- The cylinder over a chord backwards. -/
private theorem LinkChord.cylinder_reverse (c : LinkChord K p) (b : Bool) (w : ℂ) :
    c.reverse.cylinder b w = reverseCovector (c.cylinder b (endFlip (mirror w))) := by
  have h (w : ℂ) : flowCylinder c.reverse.start c.length w =
      reverseCovector (flowCylinder c.start c.length (endFlip (mirror w))) := by
    refine Prod.ext ?_ ?_
    · simp [flowCylinder, reverse, finish, reebFlow, reverseCovector_apply, endFlip, mirror_apply]
      rw [add_div, div_self Real.pi_ne_zero]
      module
    · simp [flowCylinder, reverse, finish, reebFlow, reverseCovector_apply, endFlip, mirror_apply]
  cases b
  · exact h w
  · refine (h _).trans ?_
    simp [cylinder, endFlip, mirror_apply]

/-- **The ends of a map backwards.** -/
private theorem isAsymptoticToCylinder_reverse {u : ℂ → Phase} {x σ : ℝ} {c : LinkChord K p}
    {b : Bool} (h : IsAsymptoticToCylinder u x σ (c.cylinder b)) :
    IsAsymptoticToCylinder (fun z => reverseCovector (u (-conj z))) (-x) σ
      (c.reverse.cylinder b) := by
  obtain ⟨a, ha, h⟩ := h
  refine ⟨a, ha, ?_⟩
  convert (isExpDecaying_mirror h).equiv_comp reverseEquiv using 2 with w
  have hz : -conj (((-x : ℝ) : ℂ) + Complex.exp w) = x + Complex.exp (endFlip (mirror w)) := by
    simp [exp_endFlip, mirror_apply, Complex.exp_neg, ← Complex.exp_conj, add_comm]
  have e (X Y : Phase) : ((reverseCovector X).1 - (reverseCovector Y).1,
      ‖(reverseCovector Y).2‖⁻¹ • ((reverseCovector X).2 - a • (reverseCovector Y).2)) =
        reverseEquiv (X.1 - Y.1, ‖Y.2‖⁻¹ • (X.2 - a • Y.2)) := by
    refine Prod.ext rfl ?_
    change ‖-Y.2‖⁻¹ • (-X.2 - a • -Y.2) = -(‖Y.2‖⁻¹ • (X.2 - a • Y.2))
    rw [norm_neg]
    module
  dsimp only
  rw [c.cylinder_reverse, hz, e]

/-- The reflection keeps the half plane without some points. -/
private theorem mirror_mem_puncturedHalf {k : ℕ} {x : Fin k → ℝ} {z : ℂ}
    (hz : z ∈ puncturedHalf fun i => -x i.rev) : -conj z ∈ puncturedHalf x := by
  refine ⟨by simpa using hz.1, fun i h => hz.2 i.rev ?_⟩
  simpa using congrArg (fun z => -conj z) h

/-- The derivative of a map backwards. -/
private theorem fderivWithin_reverse (u : ℂ → Phase) {z : ℂ} (hz : z ∈ upperHalf) (v : ℂ) :
    fderivWithin ℝ (fun z => reverseCovector (u (-conj z))) upperHalf z v =
      reverseCovector (fderivWithin ℝ u upperHalf (-conj z) (-conj v)) := by
  have hm : mirror.toContinuousLinearEquiv ⁻¹' upperHalf = upperHalf := by
    ext w
    simp [upperHalf, mirror_apply]
  have hU := uniqueDiffOn_upperHalf z hz
  have h1 := mirror.toContinuousLinearEquiv.comp_right_fderivWithin (f := u) (s := upperHalf)
    (x := z) (by rwa [hm])
  have h2 := reverseEquiv.comp_fderivWithin (f := u ∘ mirror) hU
  rw [hm] at h1
  refine (congrArg (fun L : ℂ →L[ℝ] Phase => L v) h2).trans ?_
  exact congrArg (fun L : ℂ →L[ℝ] Phase => reverseCovector (L v)) h1

/-- **A disc backwards**: the punctures have the opposite order, and the chords are reversed. -/
theorem IsDisc.reverse {k : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase} {c : LinkChord K p} {b₀ : Bool}
    {e : Fin k → LinkChord K p} {b : Fin k → Bool}
    (hu : IsDisc (conormalCone K ∪ fibreCone p) J x u (c.cylinder b₀)
      fun i => (e i).cylinder (b i)) :
    IsDisc (conormalCone K ∪ fibreCone p) (reverseStructure J) (fun i => -x i.rev)
      (fun z => reverseCovector (u (-conj z))) (c.reverse.cylinder b₀)
      fun i => (e i.rev).reverse.cylinder (b i.rev) where
  strictMono i j h := neg_lt_neg (hu.strictMono (Fin.rev_lt_rev.2 h))
  contDiffOn := reverseCovector.contDiff.comp_contDiffOn (hu.contDiffOn.comp
    mirror.toContinuousLinearEquiv.contDiff.contDiffOn fun _ => mirror_mem_puncturedHalf)
  fibre_ne_zero z hz := neg_ne_zero.2 (hu.fibre_ne_zero _ (mirror_mem_puncturedHalf hz))
  holomorphic z hz := by
    have h := congrArg (-reverseCovector ·) (hu.holomorphic _ (mirror_mem_puncturedHalf hz))
    rw [fderivWithin_reverse _ hz.1, fderivWithin_reverse _ hz.1, reverseStructure_apply,
      reverseCovector_reverseCovector, reverseCovector_reverseCovector]
    simpa [add_comm] using h
  boundary s hs := by
    have h := reverseCovector_mem_cone (hu.boundary (-s) fun i h => hs i.rev ?_)
    · simpa using h
    · rw [Fin.rev_rev, ← h, neg_neg]
  asymptotic_top := by simpa using isAsymptoticToCylinder_reverse hu.asymptotic_top
  asymptotic i := isAsymptoticToCylinder_reverse (hu.asymptotic i.rev)

/-- A disc on a link backwards. -/
def LinkDisc.reverse (D : LinkDisc K p J) (hD : D.IsDifferentialShape) :
    LinkDisc K p (reverseStructure J) where
  arity := D.arity
  puncture i := -D.puncture i.rev
  puncture_strictMono := D.isDisc.reverse.strictMono
  isPositive i := D.isPositive i.rev
  toFun z := reverseCovector (D.toFun (-conj z))
  top := D.top.reverse
  chord i := (D.chord i.rev).reverse
  shape := .inl fun i => hD i.rev
  contDiffOn := D.isDisc.reverse.contDiffOn
  fibre_ne_zero := D.isDisc.reverse.fibre_ne_zero
  holomorphic := D.isDisc.reverse.holomorphic
  boundary := D.isDisc.reverse.boundary
  asymptotic_top := D.isDisc.reverse.asymptotic_top
  asymptotic := D.isDisc.reverse.asymptotic
  cylindrical := D.cylindrical.reverse

/-- Coordinates of the ends of the chords backwards: the covectors make half a turn. -/
def reverseCoordinates (coord : LinkChord K p → Bool → ℝ × ℝ) (c : LinkChord K p) (b : Bool) :
    ℝ × ℝ :=
  coord c.reverse (!b) + (0, Real.pi)

/-- Half a turn about the knot changes the sign of the covector. -/
private theorem torusPoint_add_pi (N : ℝ → Space) (a b : ℝ) :
    torusPoint K N a (b + Real.pi) = reverseCovector (torusPoint K N a b) := by
  simp [torusPoint, reverseCovector_apply, add_comm]

theorem IsEndCoordinates.reverse {N : ℝ → Space} {coord : LinkChord K p → Bool → ℝ × ℝ}
    (h : IsEndCoordinates K N p coord) : IsEndCoordinates K N p (reverseCoordinates coord) := by
  refine ⟨h.isSeifertNormal, fun c b hc => ?_⟩
  have e : c.reverse.endAt (!b) = reverseCovector (c.endAt b) := by
    cases b
    · exact c.finish_reverse
    · rfl
  have h1 := h.torusPoint_eq c.reverse (!b) (e ▸ reverseCovector_mem_unitConormal hc)
  rw [reverseCoordinates, Prod.fst_add, Prod.snd_add, add_zero, torusPoint_add_pi, h1, e,
    reverseCovector_reverseCovector]

/-- The coordinates of the ends of a chord backwards. -/
private theorem reverseCoordinates_reverse (coord : LinkChord K p → Bool → ℝ × ℝ)
    (x : LinkChord K p × Bool) :
    reverseCoordinates coord x.1.reverse (!x.2) = coord x.1 x.2 + (0, Real.pi) := by
  rw [reverseCoordinates, LinkChord.reverse_reverse, Bool.not_not]

namespace LinkDisc

variable (D : LinkDisc K p J) (hD : D.IsDifferentialShape) (j : Fin (D.arity + 1))

private theorem neg_mem_arc {s : ℝ} (hs : s ∈ (D.reverse hD).arc j.rev) : -s ∈ D.arc j := by
  intro i
  have h := hs i.rev
  have e : (D.reverse hD).puncture i.rev = -D.puncture i :=
    congrArg (fun i => -D.puncture i) i.rev_rev
  have hi : ((i.rev : Fin D.arity) : ℕ) = D.arity - (i + 1) := Fin.val_rev i
  have hj : ((j.rev : Fin (D.arity + 1)) : ℕ) = D.arity + 1 - (j + 1) := Fin.val_rev j
  rw [e] at h
  exact ⟨fun h' => lt_neg.1 (h.2 (by omega)), fun h' => neg_lt.1 (h.1 (by omega))⟩

/-- An arc backwards begins where the arc ends. -/
private theorem arcBegin_reverse :
    Tendsto (fun s => -s) ((D.reverse hD).arcBegin j.rev) (D.arcEnd j) ∧
      (D.reverse hD).arcSource j.rev = ((D.arcTarget j).1.reverse, !(D.arcTarget j).2) := by
  have hj : ((j.rev : Fin (D.arity + 1)) : ℕ) = D.arity + 1 - (j + 1) := Fin.val_rev j
  by_cases h : (j : ℕ) < D.arity
  · have h' : 0 < ((j.rev : Fin (D.arity + 1)) : ℕ) := by omega
    have e : (⟨((j.rev : Fin (D.arity + 1)) : ℕ) - 1, by omega⟩ : Fin D.arity).rev = ⟨j, h⟩ :=
      Fin.ext (by rw [Fin.val_rev]; dsimp only; omega)
    have e1 : (D.reverse hD).arcBegin j.rev = 𝓝[>] (-D.puncture ⟨j, h⟩) :=
      (dif_pos h').trans (congrArg (fun i => 𝓝[>] (-D.puncture i)) e)
    have e2 : (D.reverse hD).arcSource j.rev = ((D.chord ⟨j, h⟩).reverse, D.isPositive ⟨j, h⟩) :=
      (dif_pos h').trans (congrArg (fun i => ((D.chord i).reverse, D.isPositive i)) e)
    rw [e1, e2, arcEnd, arcTarget, dif_pos h, dif_pos h, Bool.not_not]
    exact ⟨tendsto_neg_nhdsGT_neg, rfl⟩
  · have h' : ¬0 < ((j.rev : Fin (D.arity + 1)) : ℕ) := by omega
    have e1 : (D.reverse hD).arcBegin j.rev = atBot := dif_neg h'
    have e2 : (D.reverse hD).arcSource j.rev = (D.top.reverse, true) := dif_neg h'
    rw [e1, e2, arcEnd, arcTarget, dif_neg h, dif_neg h]
    exact ⟨tendsto_neg_atBot_atTop, rfl⟩

/-- An arc backwards ends where the arc begins. -/
private theorem arcEnd_reverse :
    Tendsto (fun s => -s) ((D.reverse hD).arcEnd j.rev) (D.arcBegin j) ∧
      (D.reverse hD).arcTarget j.rev = ((D.arcSource j).1.reverse, !(D.arcSource j).2) := by
  have hj : ((j.rev : Fin (D.arity + 1)) : ℕ) = D.arity + 1 - (j + 1) := Fin.val_rev j
  by_cases h : 0 < (j : ℕ)
  · have h' : ((j.rev : Fin (D.arity + 1)) : ℕ) < D.arity := by omega
    have e : (⟨((j.rev : Fin (D.arity + 1)) : ℕ), h'⟩ : Fin D.arity).rev =
        ⟨(j : ℕ) - 1, by omega⟩ :=
      Fin.ext (by rw [Fin.val_rev]; dsimp only; omega)
    have e1 : (D.reverse hD).arcEnd j.rev = 𝓝[<] (-D.puncture ⟨j - 1, by omega⟩) :=
      (dif_pos h').trans (congrArg (fun i => 𝓝[<] (-D.puncture i)) e)
    have e2 : (D.reverse hD).arcTarget j.rev =
        ((D.chord ⟨j - 1, by omega⟩).reverse, !D.isPositive ⟨j - 1, by omega⟩) :=
      (dif_pos h').trans (congrArg (fun i => ((D.chord i).reverse, !D.isPositive i)) e)
    rw [e1, e2, arcBegin, arcSource, dif_pos h, dif_pos h]
    exact ⟨tendsto_neg_nhdsLT_neg, rfl⟩
  · have h' : ¬((j.rev : Fin (D.arity + 1)) : ℕ) < D.arity := by omega
    have e1 : (D.reverse hD).arcEnd j.rev = atTop := dif_neg h'
    have e2 : (D.reverse hD).arcTarget j.rev = (D.top.reverse, false) := dif_neg h'
    rw [e1, e2, arcBegin, arcSource, dif_neg h, dif_neg h]
    exact ⟨tendsto_neg_atTop_atBot, rfl⟩

variable {D j}

/-- **The classes of the arcs of a disc backwards** are the inverse ones. -/
theorem HasArcClass.reverse {N : ℝ → Space} {coord : LinkChord K p → Bool → ℝ × ℝ}
    {γ : Multiplicative (ℤ × ℤ)} (h : D.HasArcClass N coord j γ) :
    (D.reverse hD).HasArcClass N (reverseCoordinates coord) j.rev γ⁻¹ := by
  obtain ⟨hN, hc, l, h1, h2, h3, h4⟩ := h
  let v : ℝ × ℝ := (2 * Real.pi) • ((γ.toAdd.1 : ℝ), (γ.toAdd.2 : ℝ))
  obtain ⟨h5, h6⟩ := D.arcBegin_reverse hD j
  obtain ⟨h7, h8⟩ := D.arcEnd_reverse hD j
  refine ⟨hN, hc.reverse, fun s => l (-s) + (0, Real.pi) - v, ?_, fun s hs => ?_, ?_, ?_⟩
  · exact ((h1.comp continuous_neg.continuousOn fun s => D.neg_mem_arc hD j).add
      continuousOn_const).sub continuousOn_const
  · have h9 := h2 _ (D.neg_mem_arc hD j hs)
    have e : torusPoint K N (l (-s) + (0, Real.pi) - v).1 (l (-s) + (0, Real.pi) - v).2 =
        torusPoint K N (l (-s)).1 ((l (-s)).2 + Real.pi) :=
      hN.torusPoint_eq_iff.2 ⟨γ.toAdd.1, γ.toAdd.2, by simp [v]; ring, by simp [v]; ring⟩
    rw [e, torusPoint_add_pi, h9]
    simp [LinkDisc.reverse, reverseCovector_apply, direction]
  · have h9 := ((h4.comp h5).add_const (0, Real.pi)).sub_const v
    rw [add_right_comm, add_sub_cancel_right] at h9
    rwa [h6, reverseCoordinates_reverse]
  · have h9 := ((h3.comp h7).add_const (0, Real.pi)).sub_const v
    have e : (2 * Real.pi) • (((γ⁻¹).toAdd.1 : ℝ), ((γ⁻¹).toAdd.2 : ℝ)) = -v := by
      simp [v]
    rwa [h8, reverseCoordinates_reverse, e, ← sub_eq_add_neg]

end LinkDisc

end KnotContact

end
