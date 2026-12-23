/-
One step of a resolution: a small arc or a crossing over a finite family of resolutions.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Made
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Relations
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.HandleFunctions
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.HandleGradings
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.SmallHandles
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Start
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Steps
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Transport
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.TurnLinks
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.EvenResolutions

/-!
# One step of a resolution

Graded submanifolds of the fibre over the symmetric points get a small arc beside one of the points,
on either side of it, or a small arc and a half twist with this point.  Resolutions of them follow:
the first by bundles of spheres, the last by handles, which have one plane more.  One diffeomorphism
leads back to the fibre over the symmetric points for a whole finite family.

## Main definitions

* `SymplecticKhovanov.HasResolution K L V`: the set `V` is a resolution of `K` with the ends `L S`.
* `SymplecticKhovanov.FamilyResolution A`: resolutions within a family.

## Main results

* `SymplecticKhovanov.exists_step`
-/

open Braid EmbeddedKahler Filter FurtherTheory.SymplecticKhovanov Function SeidelSmith Set Topology
open FurtherProofs.SeidelSmith
open scoped ContDiff

noncomputable section

namespace SymplecticKhovanov

variable {n N : ℕ}

/-- The set `V` is a resolution of `K` with the ends `L S`, for some grading, and has an even
function. -/
def HasResolution (K : GradedSubmanifold n) (L : (Fin N → Bool) → GradedSubmanifold n)
    (V : Set (PlaneSpace (Slice n) N)) : Prop :=
  HasEvenFunction V ∧ ∃ θ r, IsResolution (fibre n fun l => (symmetricPoints n l : ℂ))
    (fibreVolume n) K.carrier K.grading (fun S => (L S).carrier) (fun S => (L S).grading) V θ r

/-- A resolution of one member of a family of graded submanifolds, with ends in the family. -/
structure FamilyResolution {κ : Type} (A : κ → GradedSubmanifold n) where
  /-- The number of the planes. -/
  planes : ℕ
  /-- The member over the origins of the planes. -/
  middle : κ
  /-- The members over the corners. -/
  ends : (Fin planes → Bool) → κ
  /-- The submanifold that resolves the member in the middle. -/
  carrier : Set (PlaneSpace (Slice n) planes)
  hasResolution : HasResolution (A middle) (fun S => A (ends S)) carrier

/-- A link along a loop of a braid carries one graded submanifold to the other. -/
theorem _root_.SeidelSmith.HasBraid.carries_of_linkedAlong (hn : 1 ≤ n) {A B : GradedSubmanifold n}
    {β : BraidGroup (2 * n)} {x : UnorderedConfigurationSpace (Fin (2 * n)) ℂ} {p : Path x x}
    (hp : HasBraid (symmetricPoints n) β p)
    (h : LinkedAlong p A.carrier A.grading B.carrier B.grading) : Carries β A B :=
  hp.carries (h.joinedAlong hn A.exists_primitive B.exists_primitive)

/-- Other gradings with the same values. -/
theorem IsTraceGrading.congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Set E}
    {a a' : E → ℝ} {L : (Fin N → Bool) → Set E} {b b' : (Fin N → Bool) → E → ℝ}
    {θ : PlaneSpace E N → ℝ} {r : ℝ} (h : IsTraceGrading K a L b θ r) (ha : EqOn a' a K)
    (hb : ∀ S, EqOn (b' S) (b S) (L S)) : IsTraceGrading K a' L b' θ r :=
  ⟨fun y hy => (ha hy).trans (h.grading_zero y hy),
    fun S y hy => (hb S hy).trans (h.grading_corner S y hy)⟩

/-- **One step** for a finite family.  The submanifolds `f false j` and `f true j` have a small arc
on the left and on the right of the point `k`, and `g j` is `f false j` with a half twist of the arc
and the point. -/
theorem exists_step (hn : 1 ≤ n) (k : Fin (2 * n)) (ε : Bool) {κ ι : Type} [Finite κ] [Finite ι]
    {A : κ → GradedSubmanifold n} (R : ι → FamilyResolution A) (hR : ∀ j, ∃ i, (R i).middle = j) :
    ∃ (η : ℝ) (H : Handle) (φ : Slice (n + 1) → Slice (n + 1)) (s : ℝ)
      (f : Bool → κ → GradedSubmanifold (n + 1)) (g : κ → GradedSubmanifold (n + 1)),
      (0 < η ∧ IsHandle η H ∧ 0 < s) ∧
      (∀ b j, IsArc (if b then k + 1 else k) (A j) (f b j)) ∧
      (∀ j, Carries (halfTwist (n + 1) (k + 1) ε) (f false j) (g j)) ∧ ∀ i,
        (∀ b, HasResolution (f b (R i).middle) (fun S => f b ((R i).ends S))
          (planesImage φ s (arcPlanes (seenFrom k) k (-η ^ 2) 0 (sideArc b η) (R i).carrier))) ∧
        HasResolution (g (R i).middle)
          (fun S => f (S (Fin.last _) == ε) ((R i).ends fun l => S l.castSucc))
          (planesImage φ s (crossingSet k ε η H (R i).carrier)) := by
  obtain ⟨α, hα, hα'⟩ := exists_exp_eq_productPhase n
  choose M hM using fun (b : Bool) j =>
    exists_isArc hn (i := if b then k.val + 1 else k.val) (by split_ifs <;> omega) (A j)
  choose θ r hres using fun i => (R i).hasResolution.2
  simp only [← fibre_seenFrom (k := k) hn] at hres
  -- the size of the resolutions
  obtain ⟨ρ, hρ⟩ := (Bornology.isBounded_iUnion.2 fun i => (hres i).isBounded).exists_norm_le
  replace hρ : ∀ i, ∀ p ∈ (R i).carrier, ‖p.fst‖ ≤ ρ := fun i p hp =>
    hρ _ (mem_iUnion.2 ⟨i, p, hp, rfl⟩)
  have E1 := eventually_exists_isTrace_handleSet hn (injective_seenFrom (k := k)) seenFrom_self ρ
    (c' := fun η l => (triplePoints k η l : ℂ)) (continuous_pi fun l =>
      Complex.continuous_ofReal.comp (by unfold triplePoints; split_ifs <;> fun_prop))
    (prod_X_sub_C_triplePoints k)
  have E2 := eventually_all.2 fun i => eventually_exists_isTraceGrading_arcPlanes hn
    (injective_seenFrom (k := k)) seenFrom_self (hres i) hα' (δ := 1 / 50) (by norm_num)
    (by norm_num)
  have E3 := eventually_all.2 fun b => eventually_all.2 fun j =>
    (hM b j).eventually_linkedAlong_sideArc hn hα hα' (δ := 1 / 50) (by norm_num)
  have E4 := eventually_all.2 fun j => eventually_linkedAlong_turn (k := k) hn (A j) ε hα'
    (δ := 1 / 50) (by norm_num) (by norm_num)
  have E5 := eventually_all.2 fun i => eventually_exists_isTraceGrading_handleSet hn
    (injective_seenFrom (k := k)) seenFrom_self (hres i) (A (R i).middle).nonempty hα' (δ := 3 / 50)
    (by norm_num) (by norm_num)
  have E6 := eventually_hasEvenFunction hn (injective_seenFrom (k := k)) seenFrom_self ρ
  obtain ⟨η, ⟨Φ, N₁, hN₁, hΦ, h1⟩, h2, h3, h4, h5, heven, hη⟩ := (E1.and (E2.and (E3.and (E4.and
    (E5.and (E6.and (Ioo_mem_nhdsGT one_pos))))))).exists
  clear E1 E2 E3 E4 E5 E6
  obtain ⟨H, hH⟩ := exists_isHandle hη.1 hη.2.le
  obtain ⟨F, hF, hF0, hF1, hF2, hFH⟩ := hH.exists_graph
  -- the paths
  have hT := strictMono_triplePoints k hη
  have hs := strictMono_symmetricPoints (n + 1)
  have hx := isConfigurationOf_real hT
  obtain ⟨p, hp⟩ := exists_hasTrace_slide hT hs hx (isConfigurationOf_real hs)
  obtain ⟨w, hw⟩ := exists_hasTrace_turn hT (i := ⟨k + 1, by omega⟩) (j := ⟨k + 2, by omega⟩) rfl ε
    hx
  obtain ⟨φ, φ', T, ⟨hφc, hφc', hφφ⟩, hTc, hTL, hφ⟩ :=
    exists_isResolution_planesImage (by omega) (contDiff_slide _ _) hp (Φ := Φ)
      (by rwa [slide_zero]) hN₁
  rw [slide_zero, slide_one] at hφ
  rw [slide_one] at hTL
  -- the bundles of spheres
  choose B hB hBα using fun b j => h3 b j hp
  obtain ⟨D, hD⟩ : ∃ D : Bool → κ → Set (Slice (n + 1)), ∀ b j, arcBundle (seenFrom k) k (-η ^ 2) 0
    (sideArc b η) (A j).carrier = D b j := ⟨_, fun _ _ => rfl⟩
  have hDM b j : LinkedAlong p (D b j) (B b j) (M b j).carrier (M b j).grading := hD b j ▸ hB b j
  have hDp b j : IsSpherePower (n + 1) (D b j) := (hDM b j).symm.isSpherePower (M b j).isSpherePower
  have hDs b j := (hDM b j).symm.isSubmanifold_right
  have conn {K : Set (Slice (n + 1))} (h : IsSpherePower (n + 1) K) : IsPreconnected K := by
    have := (simplyConnected_of_isSpherePower h).1
    exact isPreconnected_iff_preconnectedSpace.2 inferInstance
  have key : ∀ b j {a' : Slice (n + 1) → ℝ}, IsGrading (fibreVolume (n + 1)) (D b j) a' →
      (∀ Q ∈ (A j).carrier, |a' (arcPole (seenFrom k) k (-η ^ 2) (if b then η else -η) Q) -
        ((A j).grading Q + α)| ≤ 3 / 50) → EqOn (B b j) a' (D b j) := fun b j a' ha' H => by
    obtain ⟨Q, hQ⟩ := (A j).nonempty
    have e1 := hBα b j Q hQ (if b then η else -η) (.inr rfl)
    have e2 := H Q hQ
    rw [apply_ite Complex.ofReal, Complex.ofReal_neg] at e1
    refine eqOn_of_isGrading (hDM b j).symm.isGrading ha' (conn (hDp b j))
      (hD b j ▸ arcPole_mem hQ (mem_sideArc_iff.2 ?_) (by split_ifs <;> ring))
      (abs_lt.2 ⟨by linarith [abs_le.1 e1, abs_le.1 e2], by linarith [abs_le.1 e1, abs_le.1 e2]⟩)
    refine ⟨if b then -η else η, by cases b <;> simp, ?_⟩
    have := hη.1
    cases b <;> simp [sideSign, this.le]
  have h6 i := h1 (hres i).toIsTrace (hres i).isGradedLagrangian.1
    (isExactFor_of_isGradedLagrangian (hres i).isGradedLagrangian (hres i).isClosed) (hρ i)
  clear h1
  simp only [hD] at h6 h2
  have arcs : ∀ i b, ∃ a' b' θ' r', IsResolution
      (fibre (n + 1) fun l => (symmetricPoints (n + 1) l : ℂ)) (fibreVolume (n + 1))
      (φ '' D b (R i).middle) a' (fun S => φ '' D b ((R i).ends S)) b'
      (planesImage φ (√N₁) (arcPlanes (seenFrom k) k (-η ^ 2) 0 (sideArc b η) (R i).carrier))
      θ' r' ∧ T (D b (R i).middle) (B b (R i).middle) a' ∧
      ∀ S, T (D b ((R i).ends S)) (B b ((R i).ends S)) (b' S) := by
    intro i b
    obtain ⟨h7, h8, h9⟩ := (h6 i).2 b
    obtain ⟨θ', a', b', h10, h11, ⟨h12, h13⟩, h14⟩ := h2 i (Complex.ofReal_injective.comp
      hT.injective) rfl h7 hΦ hN₁ h8 h9 (hDs b _).2 fun S => (hDs b _).2
    exact hφ h9 h7 h8 h10 (h11.congr (key b _ h12 fun Q hQ => (h13 Q hQ).trans (by norm_num))
      fun S => key b _ (h14 S).1 fun Q hQ => ((h14 S).2 Q hQ).trans (by norm_num)) (hDs b _)
      fun S => hDs b _
  choose F₁ hF₁ using fun b j => show ∃ a', T (D b j) (B b j) a' by
    obtain ⟨i, rfl⟩ := hR j
    obtain ⟨a', -, -, -, -, h, -⟩ := arcs i b
    exact ⟨a', h⟩
  let f (b : Bool) (j : κ) : GradedSubmanifold (n + 1) :=
    { carrier := φ '' D b j
      grading := F₁ b j
      isExactPath := (hTL (hF₁ b j)).2
      isGrading := (hTL (hF₁ b j)).1.isGrading
      isSpherePower := (hTL (hF₁ b j)).1.isSpherePower (hDp b j) }
  -- the turned bundles
  have h7 : ∀ x ∈ graphArc F (-η) η, ‖x‖ ≤ η := by
    rw [← hFH]
    rintro _ ⟨u, hu, t, ht, rfl⟩
    rw [norm_neg]
    exact (hH.norm_le u hu t ht.ge).1
  choose B' hB' hBα' using fun j => h4 j hw hF hF0 hF1 hF2 h7 (hB false j).symm.isGrading
    fun Q hQ x hx => hBα false j Q hQ x (by simpa using hx)
  rw [← hFH] at hB'
  obtain ⟨D', hD'⟩ : ∃ D' : κ → Set (Slice (n + 1)), ∀ j, arcBundle (seenFrom k) k (-η ^ 2) 0
    (turnedArc ε H.arc) (A j).carrier = D' j := ⟨_, fun _ => rfl⟩
  simp only [hD, hD'] at hB'
  have hDp' j : IsSpherePower (n + 1) (D' j) := (hB' j).isSpherePower (hDp false j)
  have handles : ∀ i, ∃ a' b' θ' r', IsResolution
      (fibre (n + 1) fun l => (symmetricPoints (n + 1) l : ℂ)) (fibreVolume (n + 1))
      (φ '' D' (R i).middle) a'
      (fun S => φ '' D (S (Fin.last _) == ε) ((R i).ends fun l => S l.castSucc)) b'
      (planesImage φ (√N₁) (crossingSet k ε η H (R i).carrier)) θ' r' ∧
      T (D' (R i).middle) (B' (R i).middle) a' ∧
      ∀ S, T (D (S (Fin.last _) == ε) ((R i).ends fun l => S l.castSucc))
        (B (S (Fin.last _) == ε) ((R i).ends fun l => S l.castSucc)) (b' S) := by
    intro i
    obtain ⟨h8, h9, r', h10⟩ := (h6 i).1 H hH ε
    rw [hD'] at h10
    have h11 := (hB' (R i).middle).isSubmanifold_right
    obtain ⟨r₁, θ₁, b₁, h12, h13, h14, h15⟩ := h5 i hH (Complex.ofReal_injective.comp hT.injective)
      rfl h8 hΦ hN₁ h9 h10 h11.2 (conn (hDp' _)) (fun S => (hDs _ _).2) (hB' _).isGrading
      fun Q hQ x hx => (hBα' _ Q hQ x hx).trans (by norm_num)
    exact hφ h12 h8 h9 h13 (h14.congr (eqOn_refl _ _)
      fun S => key _ _ (h15 S).1 (h15 S).2) h11 fun S => hDs _ _
  choose F₂ hF₂ using fun j => show ∃ a', T (D' j) (B' j) a' by
    obtain ⟨i, rfl⟩ := hR j
    obtain ⟨a', -, -, -, -, h, -⟩ := handles i
    exact ⟨a', h⟩
  let g (j : κ) : GradedSubmanifold (n + 1) :=
    { carrier := φ '' D' j
      grading := F₂ j
      isExactPath := (hTL (hF₂ j)).2
      isGrading := (hTL (hF₂ j)).1.isGrading
      isSpherePower := (hTL (hF₂ j)).1.isSpherePower (hDp' j) }
  have hs' := Real.sqrt_pos.2 hN₁
  have hE {N : ℕ} {W : Set (PlaneSpace (Slice (n + 1)) N)} (h : HasEvenFunction W) :
      HasEvenFunction (planesImage φ (√N₁) W) := h.image hφc hφc' (fun q _ => hφφ q.fst) hs'
  have he i := heven (hres i).toIsTrace (hres i).isGradedLagrangian.1 (hρ i) (R i).hasResolution.1
  refine ⟨η, H, φ, √N₁, f, g, ⟨hη.1, hH, hs'⟩, fun b j => ?_, fun j => ?_,
    fun i => ⟨fun b => ?_, ?_⟩⟩
  · have h8 := (hDM b j).symm.trans (hTL (hF₁ b j)).1
    exact (hM b j).congr (HasBraid.carries_of_linkedAlong (B := f b j) (by omega)
      ⟨_, .refl _, isBraidLoop_one hs (sum_symmetricPoints (n + 1)),
        fun _ => isConfigurationOf_real hs, Path.Homotopic.symm_trans p⟩ h8)
  · have h8 := ((hTL (hF₁ false j)).1.symm.trans (hB' j)).trans (hTL (hF₂ j)).1
    rw [halfTwist_of_lt (by omega)]
    exact HasBraid.carries_of_linkedAlong (A := f false j) (B := g j) (by omega)
      (hasBraid_conj_turn hT hs (sum_symmetricPoints (n + 1)) rfl hp hw) h8
  · obtain ⟨a', b', θ', r', h8, h9, h10⟩ := arcs i b
    exact ⟨hE ((he i).2 b), θ', r', { h8 with
      toIsTraceGrading := h8.toIsTraceGrading.congr (hTc (hF₁ b _) h9 (eqOn_refl _ _))
        fun S => hTc (hF₁ b _) (h10 S) (eqOn_refl _ _) }⟩
  · obtain ⟨a', b', θ', r', h8, h9, h10⟩ := handles i
    exact ⟨hE ((he i).1 H hH ε), θ', r', { h8 with
      toIsTraceGrading := h8.toIsTraceGrading.congr (hTc (hF₂ _) h9 (eqOn_refl _ _))
        fun S => hTc (hF₁ _ _) (h10 S) (eqOn_refl _ _) }⟩

end SymplecticKhovanov
