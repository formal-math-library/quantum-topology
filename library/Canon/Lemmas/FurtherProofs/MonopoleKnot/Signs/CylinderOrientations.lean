/-
Coherent orientations of the monopole equations over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.CylinderEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CylinderSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.LimitHulls
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TurnedDegrees

/-!
# Coherent orientations over a cylinder

Signs in normal form of the operators over a cylinder orient the linearised monopole equations at
all trajectories.  If a limit changes, these orientations are multiplied by themselves.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.hull_between`: the operators which are comparable with
  those over the cylinder.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_signSystem`,
  `FurtherProofs.MonopoleKnot.SliceDatum.exists_isCoherent`: **coherent orientations** over the
  cylinder, for all families and for the constant one.
-/

open Set Filter MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {N : SliceDatum}

/-- The operators with given limits are those which are comparable with the operators over the
cylinder. -/
theorem hull_between (hN : N.IsRegular) (x : N.EndLabels) :
    hull (N.between x) = N.cylinder.operators x 1 := by
  have h1 := (isGlueing_lines hN.hasRegularLines 1 (one_mul 1) 0 (N.early x) (N.early x)
    (N.late x)).whole
  have h2 := ((N.cylinder.hasEnds_isMoving (isRegular_elim hN)).2 x).isOperatorClass 1
  exact (hull_eq_hull h1 h2 (lines_subset_operators x)).trans (N.cylinder.hull_operators x 1)

variable (hN : N.IsRegular)
  {σ : N.EndLabels → N.metric.cylinder.Metric →
    BorderFunction N.spinc.pairs.jets (Lp PairSpace 2 N.metric.cylinder.volume)}
  (hσ : AreGaugeSigns (gaugeJets N.spinc) gaugeLp N.cylinder.fieldsNear N.spinc.metricOperator
    (fun B => N.cylinder.operators fun k => .inl (B k)) fun B => σ fun k => .inl (B k))

include hN in
private theorem belongsTo (x : ∀ k : Unit ⊕ Unit,
      (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum).CriticalClass) :
    BelongsTo (gaugeJets N.spinc) gaugeLp N.cylinder.fieldsNear
      (fun B => N.cylinder.operators fun k => .inl (B k))
      (fun y : N.metric.cylinder.FieldSpace
        ((N.family Unit).solutions (withLimits N.cylinder.toEnd x)) =>
        ((N.family Unit).problem fun _ _ => ()).fieldOperator y.1) (fun y => ⟨y.1.2, y.2.1.isField⟩)
      fun _ => 1 :=
  SpincBundle.Ends.belongsTo (isRegular_elim hN) isCylindrical_family.hasEnds
    (isCylindrical_family (Λ := Unit)).continuous_metricAt
    (N.cylinder.fieldOperator_mem_operators (isRegular_elim hN) isCylindrical_family) x

/-- The orientations on the cylinder which are given by signs of operators. -/
private def orientations : N.Signs := fun x => hσ.orientation (belongsTo hN x)

private theorem isGivenBy_orientations (B : ∀ k : Unit ⊕ Unit,
      (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum).Monopole) :
    (N.cylinder.nearSigns (orientations hN hσ) univ B).IsGivenBy
      (fun _ => hull (N.between fun k => .inl (B k))) fun _ => σ (fun k => .inl (B k)) 1 := by
  have h1 : (N.cylinder.nearSigns (orientations hN hσ) univ B).IsGivenBy
      (fun _ => N.cylinder.operators (fun k => .inl (B k)) 1) fun _ => σ (fun k => .inl (B k)) 1 :=
    hσ.isGivenBy (belongsTo hN fun k => (B k).toClass)
      (e := fun z : N.metric.cylinder.FieldSpace (((N.family Unit).problem fun _ _ => ()).solutions
        {z | z.1 ∈ univ ∧ z.2 ∈ N.cylinder.near B}) =>
          ⟨z.1, z.2.1, N.cylinder.near_subset B z.2.2.2⟩)
      (Isometry.continuous fun _ _ => rfl) fun z => z.2.2.2
  exact (congrArg (fun 𝒟 => Orientation.IsGivenBy _ (fun _ => 𝒟) _) (hull_between hN _)).mpr h1

/-- The orientation data at the two ends. -/
private def endOrientation (o : N.OrientationData) :
    ∀ k : Unit ⊕ Unit, (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum).OrientationData
  | .inl _ => o
  | .inr _ => o

variable (o : N.OrientationData) {p : N.CriticalClass → ZMod 2}
  (hp : ∀ a, p a = ((o.framing a).n + (o.framing a).m : ℕ))
include hN o hp

private theorem hasParity_operators (x : N.EndLabels) (G : N.metric.cylinder.Metric) :
    HasParity (N.cylinder.operators x G) ((N.early x).degree p + (N.late x).degree p) := by
  obtain ⟨c, hc⟩ := N.cylinder.exists_hasParity (isRegular_elim hN) (endOrientation o)
    (p := endDegree p) fun | .inl _ => hp | .inr _ => hp
  have h1 := HasParity.unique (fun _ _ _ hS => hc x 1 (lines_subset_operators x hS))
    (hasParity_lines hN.hasRegularLines o hp 1 (one_mul 1) (N.early x) (N.late x))
    (isGlueing_lines hN.hasRegularLines 1 (one_mul 1) 0 (N.early x) (N.early x) (N.late x)).whole
  exact h1 ▸ hc x G

/-- **Coherent orientations for all families over the cylinder** which belong to given signs in
normal form. -/
theorem exists_signSystem {h : (-1 : ℝ) * -1 = 1} {ρ : N.LineSigns}
    (hρ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts (-1) h a)
      (fun s t : N.Label => N.lines (-1) h s.term t.term) N.jetTurns N.lpTurns (range .inr)
      (fun _ _ => complexSigns N.jetsI N.lpI) ρ) :
    ∃ (o' : N.Signs) (σ : N.cylinder.SignSystem (fun _ => 0) (endDegree p)
      fun | .inl _ => o' | .inr _ => o'), σ.signs isCylindrical_family = o' ∧ o'.AreGivenBy ρ := by
  have h0 (k : Unit ⊕ Unit) (a) : endDegree p k a =
      (((endOrientation o k).framing a).n + ((endOrientation o k).framing a).m : ℕ) := by
    rcases k with k | k <;> exact hp a
  have h1 := hasParity_operators hN o hp
  obtain ⟨σ, hσ, h2⟩ := exists_areCoherent_cylinder hρ hN
    (hasParity_lines hN.hasRegularLines o hp (-1) h)
  have h3 := areGaugeSigns_cylinder hρ hN hσ h2 endSign_mul_self
    (N.cylinder.endSign_smul (isRegular_elim hN) (endOrientation o) h0 h1)
  let o' := orientations hN h3
  have h4 : Signs.AreGivenBy o' ρ := fun B C => by
    let y : ∀ k : Unit ⊕ Unit, (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum).Monopole
      | .inl _ => B
      | .inr _ => C
    exact ⟨σ (fun k => .inl (y k)) 1,
      (congrArg (Orients · _) (hull_between hN fun k => .inl (y k))).mpr
        ((hσ.orientsMoving _).orients 1), h2 fun k => .inl (y k), isGivenBy_orientations hN h3 y⟩
  exact ⟨o', (hσ.areClassSigns (isRegular_elim hN) (endOrientation o) h0 h1
    (o₀ := fun | .inl _ => o' | .inr _ => o') (fun | .inl _ => h4 | .inr _ => h4) h3).signSystem
      (isRegular_elim hN), rfl, h4⟩

/-- **Coherent orientations over the cylinder** which belong to given signs in normal form. -/
theorem exists_isCoherent {h : (-1 : ℝ) * -1 = 1} {ρ : N.LineSigns}
    (hρ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts (-1) h a)
      (fun s t : N.Label => N.lines (-1) h s.term t.term) N.jetTurns N.lpTurns (range .inr)
      (fun _ _ => complexSigns N.jetsI N.lpI) ρ) :
    ∃ o' : N.Signs, SliceDatum.IsCoherent p o' ∧ o'.AreGivenBy ρ := by
  obtain ⟨o', σ, hσ, h1⟩ := exists_signSystem hN o hp hρ
  have h2 := σ.isCoherent (isCylindrical_family (Λ := Unit))
  rw [hσ] at h2
  exact ⟨o', h2, h1⟩

end FurtherProofs.MonopoleKnot.SliceDatum
