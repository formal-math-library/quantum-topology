/-
Framed tori for four crossing families of circles with common frames.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateFrames
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.FramedTriple
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.FrameHomotopy

/-!
# Framed quadruples

Along the four tori of a rectangle there is one frame each, standard at the common points of any
two of them, so the four triples left by omitting one torus and the six pairs share their frames.

## Main definitions

* `FloerTheory.RectangleSigns.FramedQuadruple`: framed tori for four subsets, with common frames.
* `FloerTheory.RectangleSigns.FramedQuadruple.angles`: the angles at the four ends of a rectangle.
* `FloerTheory.RectangleSigns.FramedQuadruple.ofCommon`: four of finitely many common frames.

## Main results

* `FloerTheory.RectangleSigns.exists_coordinateFrames`: one coordinate frame along each of finitely
  many tori.
* `FloerTheory.RectangleSigns.exists_commonFrames`: one frame along each of them.
-/

open Set Function FloerAnalysis HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily
open FloerAnalysis.Orientation FloerAnalysis.IndexBridge FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

section Quadruple

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X}

/-- Framed tori for the six pairs of four subsets, with one frame along each subset. -/
structure FramedQuadruple (Ta Tb Tc Td : Set X) where
  /-- The frames of the first three subsets. -/
  abc : FramedTriple (d := d) Ta Tb Tc
  /-- The frames of the subsets without the second. -/
  acd : FramedTriple (d := d) Ta Tc Td
  /-- The frames of the second pair of opposite subsets. -/
  bd : FramedTori (d := d) Tb Td
  ac_eq : acd.ab = abc.ac
  frame_b : ∀ q ∈ Tb, bd.frameα q = abc.ab.frameβ q
  frame_d : ∀ q ∈ Td, bd.frameβ q = acd.ac.frameβ q

namespace FramedQuadruple

variable (F : FramedQuadruple (d := d) Ta Tb Tc Td)

/-- The triple without the first subset. -/
def bcd : FramedTriple (d := d) Tb Tc Td where
  ab := F.abc.bc
  bc := F.acd.bc
  ac := F.bd
  frame_α q hq := (F.frame_b q hq).trans (F.abc.frame_β q hq).symm
  frame_β q hq := by rw [F.acd.frame_β q hq, F.ac_eq, F.abc.frame_γ q hq]
  frame_γ q hq := (F.acd.frame_γ q hq).trans (F.frame_d q hq).symm

/-- The triple without the third subset. -/
def abd : FramedTriple (d := d) Ta Tb Td where
  ab := F.abc.ab
  bc := F.bd
  ac := F.acd.ac
  frame_α q hq := by rw [F.acd.frame_α q hq, F.ac_eq, F.abc.frame_α q hq]
  frame_β := F.frame_b
  frame_γ := F.frame_d

/-- The frames along the four subsets extend smoothly near each point. -/
def ExtendsLocally : Prop :=
  F.abc.ExtendsLocally ∧ F.acd.ExtendsLocally ∧ F.bd.ExtendsLocally

theorem ExtendsLocally.bcd {F : FramedQuadruple (d := d) Ta Tb Tc Td} (hF : F.ExtendsLocally) :
    F.bcd.ExtendsLocally :=
  ⟨hF.1.2.1, hF.2.1.2.1, hF.2.2⟩

theorem ExtendsLocally.abd {F : FramedQuadruple (d := d) Ta Tb Tc Td} (hF : F.ExtendsLocally) :
    F.abd.ExtendsLocally :=
  ⟨hF.1.1, hF.2.2, hF.2.1.2.2⟩

/-- The frames of the four edges of a rectangle: the right edge, then the three parts of the left
edge from below. -/
def edgeFrame : Fin 4 → X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  ![F.abc.ab.frameα, F.abc.ab.frameβ, F.abc.ac.frameβ, F.acd.ac.frameβ]

/-- The frames at the four ends of a rectangle, as real maps. -/
def endFrames (x y z v : X) : Fin 4 → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ![(F.abc.ab.frameβ x).restrictScalars ℝ, (F.abc.bc.frameβ y).restrictScalars ℝ,
    (F.acd.bc.frameβ z).restrictScalars ℝ, (F.acd.ac.frameβ v).restrictScalars ℝ]

/-- The angles at the four ends of a rectangle, the first angle at the last end shifted by `k` whole
turns. -/
def angles (x y z v : X) (k : ℤ) : Fin 4 → Fin d → ℝ :=
  ![F.abc.ab.angle x, F.abc.bc.angle y, F.acd.bc.angle z, shiftEnd k (F.acd.ac.angle v)]

end FramedQuadruple

end Quadruple

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- A homotopy from the identity to a field of matrices along one torus with prescribed values at
disjoint finite sets. -/
theorem exists_matrixHomotopy_family {ι : Type*} [Finite ι] {c : Fin d → Circle → S}
    (hc : IsCurveFamily c) {I : ι → Set (SymmetricProductSpace S d)} (hI : ∀ i, (I i).Finite)
    (hIc : ∀ i, I i ⊆ torus (range ∘ c)) (hdisj : Pairwise (Disjoint on I))
    (A : ∀ i, ∀ x ∈ I i, Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i x hx, 0 < (A i x hx).det) :
    ∃ M : ℝ → (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ,
      (∀ i j, ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) => M p.1 (fun k => Circle.exp (p.2 k)) i j) ∧
      (∀ t σ, (M t σ).det ≠ 0) ∧ (∀ σ, M 0 σ = 1) ∧ ∀ i x hx, M 1 (torusParam c x) = A i x hx := by
  classical
  obtain ⟨M, hMs, hMd, hM0, hM⟩ := exists_matrixHomotopy ((finite_iUnion hI).image (torusParam c))
    (fun σ => if h : ∃ i, SymmetricProductSpace.mk (fun k => c k (σ k)) ∈ I i then
      A h.choose _ h.choose_spec else 1)
    (fun σ _ => by
      split_ifs with h
      · exact hA _ _ _
      · simp)
  refine ⟨M, hMs, hMd, hM0, fun i x hx => ?_⟩
  obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus (hIc i hx)
  rw [torusParam_apply hc]
  refine (hM σ ⟨_, mem_iUnion.2 ⟨i, hx⟩, torusParam_apply hc σ⟩).trans ?_
  have h : ∃ i, SymmetricProductSpace.mk (fun k => c k (σ k)) ∈ I i := ⟨i, hx⟩
  rw [dif_pos h]
  obtain rfl : h.choose = i := hdisj.eq fun hd => hd.le_bot ⟨h.choose_spec, hx⟩
  rfl

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]

/-- **Common coordinate frames exist**: the tori of finitely many crossing families of smooth
circles, no three of them with a common point, have one coordinate frame each, standard at the
common points of any two. -/
theorem exists_coordinateFrames {n : ℕ} {C : Fin n → Fin d → Circle → S}
    (hC : ∀ i, IsCurveFamily (C i)) (hX : ∀ i j, i < j → Crosses (C i) (C j))
    (hs : ∀ i k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => C i k (Circle.exp θ))
    (hno : ∀ i j l, i < j → j < l →
      torus (range ∘ C i) ∩ torus (range ∘ C j) ∩ torus (range ∘ C l) = ∅) :
    ∃ f : Fin n → SymmetricProductSpace S d → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ),
      (∀ i, IsCoordinateFrame (torus (range ∘ C i)) (f i)) ∧
      ∃ P : ∀ i j, i < j → FramedTori (d := d) (torus (range ∘ C i)) (torus (range ∘ C j)),
        ∀ i j h, (P i j h).ExtendsLocally ∧ (P i j h).frameα = f i ∧ (P i j h).frameβ = f j := by
  classical
  set T := fun i => torus (range ∘ C i) with hT
  have hno' : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ∀ x, x ∈ T i → x ∈ T j → x ∈ T l → False := by
    intro i j l hij hil hjl x hi hj hl
    rcases lt_or_gt_of_ne hij with h₁ | h₁ <;> rcases lt_or_gt_of_ne hil with h₂ | h₂ <;>
      rcases lt_or_gt_of_ne hjl with h₃ | h₃
    all_goals first
      | exact (hno i j l ‹_› ‹_›).le ⟨⟨hi, hj⟩, hl⟩
      | exact (hno i l j ‹_› ‹_›).le ⟨⟨hi, hl⟩, hj⟩
      | exact (hno j i l ‹_› ‹_›).le ⟨⟨hj, hi⟩, hl⟩
      | exact (hno j l i ‹_› ‹_›).le ⟨⟨hj, hl⟩, hi⟩
      | exact (hno l i j ‹_› ‹_›).le ⟨⟨hl, hi⟩, hj⟩
      | exact (hno l j i ‹_› ‹_›).le ⟨⟨hl, hj⟩, hi⟩
  choose φ A B hφ hA hB hrot using fun i j (h : i < j) x (hx : x ∈ T i ∩ T j) =>
    exists_crossing_frame (hC i) (hC j) (hX i j h) hx
  have hfield : ∀ i, ∃ M : ℝ → (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ,
      (∀ a b, ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) => M p.1 (fun k => Circle.exp (p.2 k)) a b) ∧
      (∀ t σ, (M t σ).det ≠ 0) ∧ (∀ σ, M 0 σ = 1) ∧
      ∀ j : {j // j ≠ i}, ∀ x (hx : x ∈ T i ∩ T j),
        M 1 (torusParam (C i) x) = if h : i < j.1 then A i j h x hx
          else B j i ((lt_or_gt_of_ne j.2).resolve_right h) x ⟨hx.2, hx.1⟩ := fun i => by
    refine exists_matrixHomotopy_family (ι := {j // j ≠ i}) (hC i) (fun j => ?_)
      (fun j => inter_subset_left)
      (fun j l hjl => disjoint_left.2 fun x h h' => hno' i j l j.2.symm l.2.symm
        (fun e => hjl (Subtype.ext e)) x h.1 h.2 h'.2) _ fun j x hx => ?_
    · rcases lt_or_gt_of_ne j.2 with h | h
      · rw [hT, inter_comm]
        exact finite_generators (hC j) (hC i) (hX j i h)
      · exact finite_generators (hC i) (hC j) (hX i j h)
    · split_ifs with h
      · exact hA i j h x hx
      · exact hB _ _ _ _ _
  choose M hM hMd hM0 hMx using hfield
  have hMs : ∀ i a b, ContDiff ℝ ∞ fun φ : Fin d → ℝ =>
      M i 1 (fun k => Circle.exp (φ k)) a b := fun i a b =>
    (hM i a b).comp (contDiff_const.prodMk contDiff_id)
  let f := fun i x => torusFrame (C i) (torusParam (C i) x) (M i 1 (torusParam (C i) x))
  let tori : ∀ i j, i < j → FramedTori (d := d) (T i) (T j) := fun i j h =>
    { frameα := f i, frameβ := f j
      angle := fun x => if hx : x ∈ T i ∩ T j then φ i j h x hx else 0
      bijective_α := fun _ _ => bijective_torusFrame (hC i) _ (hMd i 1 _)
      bijective_β := fun _ _ => bijective_torusFrame (hC j) _ (hMd j 1 _)
      image_α := fun _ hx => image_torusFrame (hC i) (hs i) (hMd i 1) hx
      image_β := fun _ hx => image_torusFrame (hC j) (hs j) (hMd j 1) hx
      smooth_α := fun γ s hγ hm v => contMDiffOn_torusFrame (hC i) (hs i) (hMs i) hγ hm v
      smooth_β := fun γ s hγ hm v => contMDiffOn_torusFrame (hC j) (hs j) (hMs j) hγ hm v
      isGeneric := fun x hx => by
        rw [dif_pos hx]
        exact hφ i j h x hx
      rotation := fun x hx v => by
        simp only [f]
        rw [dif_pos hx, hMx i ⟨j, h.ne'⟩ x hx, hMx j ⟨i, h.ne⟩ x ⟨hx.2, hx.1⟩, dif_pos h,
          dif_neg h.not_gt]
        exact hrot i j h x hx v }
  exact ⟨f, fun i => isCoordinateFrame_torusFrame (hC i) (hs i) (hM i) (hMd i) fun σ σ' => by
    rw [hM0, hM0], tori, fun i j h => ⟨⟨extendsLocallyAlong_torusFrame (hC i) (hs i) (hMs i),
    extendsLocallyAlong_torusFrame (hC j) (hs j) (hMs j)⟩, rfl, rfl⟩⟩

/-- **Common frames exist**: the tori of finitely many crossing families of smooth circles, no three
of them with a common point, have one frame each, standard at the common points of any two. -/
theorem exists_commonFrames {n : ℕ} {C : Fin n → Fin d → Circle → S}
    (hC : ∀ i, IsCurveFamily (C i)) (hX : ∀ i j, i < j → Crosses (C i) (C j))
    (hs : ∀ i k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => C i k (Circle.exp θ))
    (hno : ∀ i j l, i < j → j < l →
      torus (range ∘ C i) ∩ torus (range ∘ C j) ∩ torus (range ∘ C l) = ∅) :
    ∃ (f : Fin n → SymmetricProductSpace S d → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
      (P : ∀ i j, i < j → FramedTori (d := d) (torus (range ∘ C i)) (torus (range ∘ C j))),
      ∀ i j h, (P i j h).ExtendsLocally ∧ (P i j h).frameα = f i ∧ (P i j h).frameβ = f j :=
  let ⟨f, _, P, hP⟩ := exists_coordinateFrames hC hX hs hno
  ⟨f, P, hP⟩

section Common

variable {n : ℕ} {C : Fin n → Fin d → Circle → S}
  {f : Fin n → SymmetricProductSpace S d → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
  (P : ∀ i j, i < j → FramedTori (d := d) (torus (range ∘ C i)) (torus (range ∘ C j)))
  (hP : ∀ i j h, (P i j h).ExtendsLocally ∧ (P i j h).frameα = f i ∧ (P i j h).frameβ = f j)
  {i j l o : Fin n} (hij : i < j) (hjl : j < l) (hlo : l < o)

/-- The triple of common frames of three of the families. -/
def FramedQuadruple.commonTriple :
    FramedTriple (d := d) (torus (range ∘ C i)) (torus (range ∘ C j)) (torus (range ∘ C l)) where
  ab := P i j hij
  bc := P j l hjl
  ac := P i l (hij.trans hjl)
  frame_α q _ := by rw [(hP _ _ _).2.1, (hP _ _ _).2.1]
  frame_β q _ := by rw [(hP _ _ _).2.1, (hP _ _ _).2.2]
  frame_γ q _ := by rw [(hP _ _ _).2.2, (hP _ _ _).2.2]

/-- The quadruple of common frames of four of the families. -/
def FramedQuadruple.ofCommon : FramedQuadruple (d := d) (torus (range ∘ C i)) (torus (range ∘ C j))
    (torus (range ∘ C l)) (torus (range ∘ C o)) where
  abc := commonTriple P hP hij hjl
  acd := commonTriple P hP (hij.trans hjl) hlo
  bd := P j o (hjl.trans hlo)
  ac_eq := rfl
  frame_b q _ := by rw [(hP _ _ _).2.1, commonTriple, (hP _ _ _).2.2]
  frame_d q _ := by rw [(hP _ _ _).2.2, commonTriple, (hP _ _ _).2.2]

theorem FramedQuadruple.extendsLocally_ofCommon :
    (ofCommon P hP hij hjl hlo).ExtendsLocally :=
  ⟨⟨(hP _ _ _).1, (hP _ _ _).1, (hP _ _ _).1⟩, ⟨(hP _ _ _).1, (hP _ _ _).1, (hP _ _ _).1⟩,
    (hP _ _ _).1⟩

end Common

end FloerTheory.RectangleSigns

end
