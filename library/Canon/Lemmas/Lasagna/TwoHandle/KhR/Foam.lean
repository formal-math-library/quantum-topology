/-
Neck cutting for `gl_N` foam homology.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Lemmas.FoamCategories.Lasagna.CircleHomology
import Canon.Lemmas.FoamCategories.Lasagna.EmptyMovie
import Canon.Lemmas.FoamCategories.Lasagna.RoundDisc
import Canon.Lemmas.Lasagna.CapDiagram
import Canon.Lemmas.Lasagna.TwoHandle.KhR.DeathFoam
import Canon.Lemmas.Lasagna.TwoHandle.KhR.DeathFrames
import Canon.Lemmas.Lasagna.TwoHandle.KhR.LineUnit
import Canon.Lemmas.Lasagna.TwoHandle.KhR.ShellFrames
import Canon.Lemmas.Lasagna.TwoHandle.Value
import Canon.Lemmas.FurtherNotions.RoundPieces

/-!
# Neck cutting for `gl_N` foam homology

Over a field the empty diagram has one line of homology, in the bidegree `(0, 0)`, and the circle
one in each bidegree `(0, 2 i + 1 - N)` with `i < N`.  The death of the round circle is a flat event
whose map, of degree `1 - N`, is onto, so it kills all lines of the circle but the top one and is
not zero on that.  Its shell has the values of every cap, so a multiple of
a class of the top line is a dot.

## Main results

* `FoamCat.RoundCircle.isFlatEvent_death`: the death of the round circle.
* `Lasagna.Theory.exists_isDot_of_isFoamKhRAlgebra`.
-/

open GlFoam Knot
open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

namespace RoundCircle

/-- The cap backwards is a flat event, with the sign of a death: the circle dies at one height, and
its levels are those of the death foam moved by homeomorphisms of the plane. -/
theorem isFlatEvent_death {k : Type} [CommRing k] (T : LocalTerm N)
    (F : GradedChainMap N target.diagram source.diagram (1 - (N : ℤ)))
    (hF : IsFlatMap (roundDisc 0 7) T F)
    (hT : T.support = {p | 0 ≤ p.2 ∧ p.2 ≤ 1 / 2 ∧ taxi p.1 = coneLevel (1 - p.2)}) :
    IsFlatEvent N k target source cap.reverse (-F.homologyMap k) := by
  refine ⟨roundDisc 0 7, T, _, F, 0, fun t => level (1 - t), hF, ?_,
    FurtherNotions.RoundPieces.death hT⟩
  rw [FurtherNotions.RoundPieces.eulerCharacteristic_reverse_cap,
    show (1 + (target.numComponents : ℤ) - source.numComponents) / 2 = 1 from rfl,
    Int.negOnePow_one, Units.neg_smul, one_smul]

/-- The round circle dies by a movie map that is onto. -/
theorem exists_death_map (hN : 0 < N) (k : Type) [CommRing k] :
    ∃ F : GradedChainMap N target.diagram source.diagram (1 - (N : ℤ)),
      IsMovieMap N k target source cap.reverse (-F.homologyMap k) ∧
        Function.Surjective (F.homologyMap k) := by
  obtain ⟨T, F, hF, hT, hsurj⟩ := exists_flatMap_death hN (show (2 : ℝ) ≤ 7 by norm_num)
  exact ⟨F, .event (.inr (.inr (isFlatEvent_death T F hF hT))) (EmptyMovie.isotopicB_refl _),
    hsurj k⟩

end RoundCircle

/-- Without crossings the framed bidegree is the bidegree. -/
theorem framedDegree_of_crossingless (X : DrawnLink) (h : X.diagram.numCrossings = 0)
    (p : ℤ × ℤ) : framedDegree N X p = p := by
  have : IsEmpty (Fin X.diagram.numCrossings) := by rw [h]; infer_instance
  simp [framedDegree, Finset.univ_eq_empty]

end FoamCat

namespace Lasagna

open FoamCat

/-- A link without components has the empty link of the sphere over it. -/
theorem isVerticalLink_empty {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hn : n = 0) : IsVerticalLink emptySphereLink L := by
  subst hn
  exact ⟨Set.ext fun v => ⟨fun h => h.elim, fun ⟨i, _⟩ => i.elim0⟩,
    Set.ext fun v => ⟨fun h => h.elim, fun ⟨i, _⟩ => i.elim0⟩⟩

/-- The round unknot of the sphere is the vertical link of the plane circle. -/
theorem isVerticalLink_roundUnknot : IsVerticalLink roundUnknot RoundCircle.target.link := by
  have hm : Knot.unknot.mirror = Knot.unknot := Link.ext fun i t => by
    show mirrorMap (unknotCurve t) = unknotCurve t
    rw [mirrorMap_apply]
    ext j
    fin_cases j <;> simp [unknotCurve]
  have h : IsVerticalLink roundUnknot Knot.unknot.mirror := DeathMovie.isVerticalMirror_roundUnknot
  rw [hm] at h
  exact h

namespace Theory

variable {k : Type} [Field k] {N : ℕ} {A : Theory.{0} k N}

/-- The identifications of foam homology for two diagrams without crossings keep the bidegrees. -/
theorem exists_equivs_of_isFoamKhRAlgebra (hA : IsFoamKhRAlgebra A) {X Y : DrawnLink}
    (hX : X.diagram.numCrossings = 0) (hY : Y.diagram.numCrossings = 0) {K K' : SphereLink}
    (hK : IsVerticalLink K X.link) (hK' : IsVerticalLink K' Y.link) :
    ∃ (eX : ∀ p, A.space K p ≃ₗ[k] KhR.part N k X.diagram p)
      (eY : ∀ p, A.space K' p ≃ₗ[k] KhR.part N k Y.diagram p),
      ∀ (S : LinkCobordism X.link Y.link) (f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram)
        (D : Diagram (fun _ : Unit => K) K'), IsOrientedShellOver D S → IsMovieMap N k X Y S f →
        ∀ (p : ℤ × ℤ) (x : A.space K p),
          (eY _ (A.evaluate D (fun _ => p) fun _ => x) : KhR N k Y.diagram) = f (eX p x) := by
  obtain ⟨e, -, -, he⟩ := hA
  have key : ∀ φ ψ : ℤ × ℤ → ℤ × ℤ, φ = id → ψ = id →
      ∀ (eX : ∀ p, A.space K p ≃ₗ[k] KhR.part N k X.diagram (φ p))
        (eY : ∀ p, A.space K' p ≃ₗ[k] KhR.part N k Y.diagram (ψ p)),
      (∀ (S : LinkCobordism X.link Y.link) (f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram)
        (D : Diagram (fun _ : Unit => K) K'), IsOrientedShellOver D S → IsMovieMap N k X Y S f →
        ∀ (p : ℤ × ℤ) (x : A.space K p),
          (eY _ (A.evaluate D (fun _ => p) fun _ => x)).1 = f (eX p x).1) →
      ∃ (eX : ∀ p, A.space K p ≃ₗ[k] KhR.part N k X.diagram p)
        (eY : ∀ p, A.space K' p ≃ₗ[k] KhR.part N k Y.diagram p),
        ∀ (S : LinkCobordism X.link Y.link) (f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram)
          (D : Diagram (fun _ : Unit => K) K'), IsOrientedShellOver D S → IsMovieMap N k X Y S f →
          ∀ (p : ℤ × ℤ) (x : A.space K p),
            (eY _ (A.evaluate D (fun _ => p) fun _ => x)).1 = f (eX p x).1 := by
    rintro φ ψ rfl rfl eX eY h
    exact ⟨eX, eY, h⟩
  exact key (framedDegree N X) (framedDegree N Y)
    (funext fun p => framedDegree_of_crossingless X hX p)
    (funext fun p => framedDegree_of_crossingless Y hY p) (e X K hK) (e Y K' hK')
    fun S f D hD hf p x => he X Y K K' hK hK' S f D hD hf p x

/-- A death with a map that is not zero on the top line of the circle gives a dot. -/
theorem exists_isDot_and_spans_of_death (hA : IsFoamKhRAlgebra A) {X Y : DrawnLink}
    (hX : X.diagram.numCrossings = 0) (hY : Y.diagram.numCrossings = 0)
    (hK : IsVerticalLink roundUnknot X.link) (hK' : IsVerticalLink emptySphereLink Y.link)
    {S : LinkCobordism X.link Y.link} {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram}
    (hmov : IsMovieMap N k X Y S f)
    (hshell : ∀ D : Diagram (fun _ : Unit => roundUnknot) emptySphereLink,
      D.IsShellOf capCobordism.reverse → IsOrientedShellOver D S)
    {w : KhR N k Y.diagram} (hw : w ∈ KhR.part N k Y.diagram (0, 0)) (hw0 : w ≠ 0)
    (hwle : KhR.part N k Y.diagram (0, 0) ≤ k ∙ w)
    (hwz : ∀ p, p ≠ (0, 0) → ∀ y ∈ KhR.part N k Y.diagram p, y = 0)
    {g : KhR N k X.diagram} (hg : g ∈ KhR.part N k X.diagram (0, (N : ℤ) - 1)) (hfg : f g ≠ 0)
    (hgle : KhR.part N k X.diagram (0, (N : ℤ) - 1) ≤ k ∙ g)
    (hgz : ∀ p : ℤ × ℤ, (p.1 ≠ 0 ∨ (N : ℤ) - 1 < p.2) →
      ∀ y ∈ KhR.part N k X.diagram p, y = 0) :
    (∃ x : A.space roundUnknot (0, (N : ℤ) - 1), A.IsDot x ∧
      ∀ (p : ℤ × ℤ) (y : A.space roundUnknot p), (p.1 = 0 ∧ p.2 < (N : ℤ) - 1) ∨
        ∃ c : k, DirectSum.of (fun q => A.space roundUnknot q) p y =
          c • DirectSum.of (fun q => A.space roundUnknot q) (0, (N : ℤ) - 1) x) ∧
    ∀ (p : ℤ × ℤ) (y : A.space emptySphereLink p), p ≠ (0, 0) → y = 0 := by
  classical
  obtain ⟨eX, eY, he⟩ := exists_equivs_of_isFoamKhRAlgebra hA hX hY hK hK'
  have hspans : A.UnitSpans := unitSpans_of_line
    (M := fun p => KhR.part N k Y.diagram p) eY
    (w := ⟨w, hw⟩) (fun h => hw0 (congrArg Subtype.val h))
    (fun y => (Submodule.mem_span_singleton.1 (hwle y.2)).imp fun c hc => Subtype.ext hc)
    fun p hp y => Subtype.ext (hwz p hp _ y.2)
  have hzero : ∀ (p : ℤ × ℤ) (y : A.space emptySphereLink p), p ≠ (0, 0) → y = 0 := fun p y hp =>
    (eY p).map_eq_zero_iff.1 (Subtype.ext (hwz p hp _ (eY p y).2))
  obtain ⟨D, hD, hDcap⟩ := exists_deathShell hspans
  let x₁ : A.space roundUnknot (0, (N : ℤ) - 1) := (eX _).symm ⟨g, hg⟩
  let u := A.evaluate D (fun _ => (0, (N : ℤ) - 1)) fun _ => x₁
  have hval : (eY _ u : KhR N k Y.diagram) = f g := by
    rw [he S f D (hshell D hD) hmov (0, (N : ℤ) - 1) x₁, LinearEquiv.apply_symm_apply]
  have hu : u ≠ 0 := fun h => hfg (by rw [← hval, h, map_zero, ZeroMemClass.coe_zero])
  obtain ⟨c, hc⟩ := hspans (D.surface.degree N fun _ : Unit => (0, (N : ℤ) - 1)) u
  have hc0 : c ≠ 0 := fun h => hu ((map_eq_zero_iff _
    (DirectSum.of_injective (β := fun q => A.space emptySphereLink q) _)).1
      (by rw [hc, h, zero_smul]))
  obtain ⟨E, hE, -⟩ := CapDiagram.exists_cap
  refine ⟨⟨c⁻¹ • x₁, isDot_of_evaluate hspans (E := E) hE ?_, fun p y => ?_⟩, hzero⟩
  · rw [← hDcap E hE]
    have hlin := (A.evaluate D fun _ => (0, (N : ℤ) - 1)).map_smul_univ
      (fun _ => c⁻¹) fun _ => x₁
    rw [Fintype.prod_unique] at hlin
    rw [hlin, ← DirectSum.lof_eq_of k, map_smul, DirectSum.lof_eq_of]
    rw [show DirectSum.of (fun q => A.space emptySphereLink q) _ u = c • A.unitClass from hc,
      smul_smul, inv_mul_cancel₀ hc0, one_smul]
  · by_cases hp : p = (0, (N : ℤ) - 1)
    · subst hp
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hgle (eX _ y).2)
      have hy : y = r • x₁ := (eX _).injective (by
        rw [map_smul, LinearEquiv.apply_symm_apply]
        exact Subtype.ext hr.symm)
      refine Or.inr ⟨r * c, ?_⟩
      simp only [hy, ← DirectSum.lof_eq_of k, map_smul]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hc0, mul_one]
    · by_cases hp' : p.1 = 0 ∧ p.2 < (N : ℤ) - 1
      · exact Or.inl hp'
      · refine Or.inr ⟨0, ?_⟩
        have hpz : p.1 ≠ 0 ∨ (N : ℤ) - 1 < p.2 := by
          by_contra hcon
          simp only [not_or, not_not, not_lt] at hcon
          exact hp' ⟨hcon.1, lt_of_le_of_ne hcon.2 fun h2 => hp (Prod.ext hcon.1 h2)⟩
        rw [zero_smul, show y = 0 from
          (eX p).map_eq_zero_iff.1 (Subtype.ext (hgz p hpz _ (eX p y).2)), map_zero]

/-- The shell over the mirrored reversed cap is the one over the reversed cap, which it orients. -/
theorem isOrientedShellOver_death (D : Diagram (fun _ : Unit => roundUnknot) emptySphereLink)
    (hD : D.IsShellOf capCobordism.reverse) :
    IsOrientedShellOver D RoundCircle.cap.reverse := by
  refine DeathShell.isOrientedShellOver isVerticalLink_roundUnknot
    ⟨hD.1, hD.2.trans (Set.image_congr fun q hq => ?_)⟩
  have h2 : q.1 2 = 0 := hq.1.1
  have hm : mirrorMap q.1 = q.1 := by
    rw [mirrorMap_apply]
    ext j
    fin_cases j <;> simp [h2]
  show _ • _ = _ • _
  rw [hm]

/-- The unit, the dot and the vanishing in the negative degrees of foam homology. -/
theorem exists_isDot_and_spans_of_isFoamKhRAlgebra (hN : 0 < N) (hA : IsFoamKhRAlgebra A) :
    (∃ x : A.space roundUnknot (0, (N : ℤ) - 1), A.IsDot x ∧
      ∀ (p : ℤ × ℤ) (y : A.space roundUnknot p), (p.1 = 0 ∧ p.2 < (N : ℤ) - 1) ∨
        ∃ c : k, DirectSum.of (fun q => A.space roundUnknot q) p y =
          c • DirectSum.of (fun q => A.space roundUnknot q) (0, (N : ℤ) - 1) x) ∧
    ∀ (p : ℤ × ℤ) (y : A.space emptySphereLink p), p ≠ (0, 0) → y = 0 := by
  obtain ⟨F, hmov, hsurj⟩ := RoundCircle.exists_death_map hN k
  obtain ⟨w, hw, hw0, hwle, hwz⟩ := RoundCircle.exists_source_generator N k
  obtain ⟨g, hg, hfg, hgle, hgz⟩ := RoundCircle.exists_target_generator F hsurj
  exact exists_isDot_and_spans_of_death hA (X := RoundCircle.target) (Y := RoundCircle.source)
    rfl rfl isVerticalLink_roundUnknot (isVerticalLink_empty RoundCircle.source.link rfl) hmov
    isOrientedShellOver_death hw hw0 hwle hwz hg (neg_ne_zero.2 hfg) hgle hgz

/-- Foam homology over a field has a dot. -/
theorem exists_isDot_of_isFoamKhRAlgebra (hN : 0 < N) (hA : IsFoamKhRAlgebra A) :
    ∃ x : A.space roundUnknot (0, (N : ℤ) - 1), A.IsDot x := by
  obtain ⟨⟨x, hx, -⟩, -⟩ := exists_isDot_and_spans_of_isFoamKhRAlgebra hN hA
  exact ⟨x, hx⟩

end Theory

end Lasagna

end
