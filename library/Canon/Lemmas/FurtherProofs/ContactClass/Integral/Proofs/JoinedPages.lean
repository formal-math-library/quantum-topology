/-
Lemmas only: vertices with one free page are joined over the integers.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.FrameTuples
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.JoinedFinger
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.JoinedSlide
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.JoinedStabilisation
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.LowerFinger
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.LowerSlide
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SamePair
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.AdmissiblePage
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.PageFrame
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.PageRelation
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Proofs.OneFrame
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Proofs.StageVertex

/-!
# Joined windows of free pages

Moves over the integers join the squares of a frame at two vertices on one surface whose circles
follow the frame.  The frame of a free page has its squares about the middles of the strips, and
images and stabilisations off the page join the middles as well.  So joining them follows the page.

## Main results

* `FurtherProofs.ContactClass.followsMoves_upper`: small moves of the upper circles.
* `FurtherProofs.ContactClass.joinsWindows_of_followsFreely`: vertices that follow one frame.
* `FurtherProofs.ContactClass.followsPage_joinsWindows`: joined windows follow the page.
-/

open Set Function FloerAnalysis FloerAnalysis.MOV HeegaardFloer Manifold3 Metric
open FurtherProofs.FloerNaturality FloerTheory
open RefinedNotions (KeepsWindows keepsWindows_of_follows)
open Complex (I)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

open FloerAnalysis.Isotopy HeegaardFloer.CurveFamily
open FarFloer.Signs (IsTangencyAt SlideFrame IsThinParam thinFamily thinCorners)

variable {X : BasedThreeManifold} {s : X.SpinClass} {κ : Type*}

/-- Relations over a middle pair that is admitted. -/
theorem LeadsTo.trans {f : Flavour} {A : Stage X.toClosed}
    {R : FloerVertex X f s → FloerVertex X f s → Prop}
    {a b a' b' a'' b'' : Fin A.diagram.d → Circle → A.diagram.Surface}
    (htrans : ∀ {n₁ n₂ n₃}, R n₁ n₂ → R n₂ n₃ → R n₁ n₃)
    (hw : A.map '' range A.diagram.w = {X.basepoint}) (g : A.IsSystemPair a' b')
    (hg : g.stage.IsAdmissibleFor X.orientation f s) (h : LeadsTo A R a b a' b')
    (h' : LeadsTo A R a' b' a'' b'') : LeadsTo A R a b a'' b'' := fun g₁ g₂ n₁ n₂ h₁ h₂ => by
  obtain ⟨n, hn⟩ := exists_vertex_over (A := g.stage) hg hw
  exact htrans (h g₁ g n₁ n h₁ hn) (h' g g₂ n n₂ hn h₂)

/-- Joined windows lead both ways. -/
theorem LeadsTo.symm {A : Stage X.toClosed} {ι : Type*} [Preorder ι]
    {W : κ → Set A.diagram.Surface} {r : ι →o (Set κ)ᵒᵈ}
    {a b a' b' : Fin A.diagram.d → Circle → A.diagram.Surface}
    (h : LeadsTo A (JoinsSets (s := s) W r) a b a' b') :
    LeadsTo A (JoinsSets (s := s) W r) a' b' a b := fun g g' _ _ hn hn' =>
  (h g' g _ _ hn' hn).symm

variable {n : FloerVertex X Flavour.hat s} {hg : 0 < n.diagram.genus}

/-- **The joined windows of vertices** beside lower circles that keep them follow small moves. -/
theorem followsMoves_upper {ι : Type*} [Preorder ι] {K C : Set n.diagram.Surface}
    {W : κ → Set n.diagram.Surface} {r : ι →o (Set κ)ᵒᵈ}
    {a : Fin (n.diagram.genus + 1 - 1) → Circle → n.diagram.Surface}
    (ha : IsSystem (range (n.stage hg).diagram.w) a)
    (haB : (n.stage hg).BoundsIn (closure (n.stage hg).side) a)
    (hW : KeepsWindows a n.diagram.basepoint K C W r) :
    FollowsMoves K a
      (fun c => IsSystem (range (n.stage hg).diagram.w) c ∧
        (n.stage hg).BoundsIn (n.stage hg).sideᶜ c)
      (IsGuard X.orientation Flavour.hat s (n.stage hg) a)
      fun b c => LeadsTo (n.stage hg) (JoinsSets (A := n.stage hg) (s := s) W r) a b a c := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hover := n.isOver_stage hg
  have hwX : (n.stage hg).map '' range (n.stage hg).diagram.w = {X.basepoint} := by
    rw [hover.basepoint_eq, n.inclusion_basepoint]
  refine ⟨fun {c₁ c₂ c₃} h₁ h₂ h₃ h₁₂ h₂₃ => ?_, fun Φ _ h' hk hc =>
    leadsTo_of_ambientIsotopy hover.isSide hwX (fun _ => rfl) hW h'.disjoint Φ hk hc,
    fun hQ hguard hF ht => ?_, fun B Q _ hKL hQ hQL hP hx hG harc hcor hthin =>
    exists_leadsTo_thinFamily hW B ⟨rfl, ha, hP.1, hx, haB, hP.2⟩ hKL hQ hQL hG harc hcor hthin⟩
  · obtain ⟨Q, -, hQ⟩ := h₂.exists_guard
    have g : (n.stage hg).IsSystemPair a c₂ := ⟨rfl, ha, h₂.prop.1, h₂.crosses, haB, h₂.prop.2⟩
    exact LeadsTo.trans JoinsWindows.trans hwX g (hQ.isAdmissibleFor g hover.isSide) h₁₂ h₂₃
  · exact (eventually_leadsTo_finger hW ha hQ hguard hF ht).mono fun c hc _ _ => ⟨hc, hc.symm⟩

/-- The joined squares of vertices beside given upper circles follow small moves. -/
theorem followsMoves_lower [Finite κ] {Z : Set n.diagram.Surface}
    {Ψ : κ → OpenPartialHomeomorph n.diagram.Surface ℂ} (hΨ : IsFrame Z Ψ)
    (hw : n.diagram.basepoint ∈ Z)
    {b : Fin (n.diagram.genus + 1 - 1) → Circle → n.diagram.Surface}
    (hb : IsSystem (range (n.stage hg).diagram.w) b)
    (hbB : (n.stage hg).BoundsIn (n.stage hg).sideᶜ b)
    (h : FollowsFreely Z Ψ I (range fun i => range (b i))) :
    FollowsMoves (tether Z Ψ I) b
      (fun c => IsSystem (range (n.stage hg).diagram.w) c ∧
        (n.stage hg).BoundsIn (closure (n.stage hg).side) c)
      (fun c => IsGuard X.orientation Flavour.hat s (n.stage hg) c b)
      fun a c => LeadsTo (n.stage hg) (JoinsSquares (A := n.stage hg) (s := s) Ψ) a b c b := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hover := n.isOver_stage hg
  have hwX : (n.stage hg).map '' range (n.stage hg).diagram.w = {X.basepoint} := by
    rw [hover.basepoint_eq, n.inclusion_basepoint]
  have hwZ : range (n.stage hg).diagram.w ⊆ Z := by
    rintro _ ⟨_, rfl⟩
    exact hw
  have hbF : Follows Z Ψ I (circleSet b) := by
    have := h.toFollows
    rwa [sUnion_range] at this
  refine ⟨fun {c₁ c₂ c₃} h₁ h₂ h₃ h₁₂ h₂₃ => ?_, fun Φ _ h' hk hc =>
    leadsTo_lower_of_ambientIsotopy hover.isSide hwX hΨ hwZ hbF h'.disjoint Φ hk hc,
    fun hQ hguard hF ht => ?_, fun B Q _ hKL hQ hQL hP hx hG harc hcor hthin =>
    exists_leadsTo_thinFamily_lower hΨ hw hbF B
      ⟨rfl, hP.1, hb, crosses_symm hx, hP.2, hbB⟩ hKL hQ hQL hG harc hcor hthin⟩
  · obtain ⟨Q, -, hQ⟩ := h₂.exists_guard
    have g : (n.stage hg).IsSystemPair c₂ b :=
      ⟨rfl, h₂.prop.1, hb, crosses_symm h₂.crosses, h₂.prop.2, hbB⟩
    exact LeadsTo.trans JoinsWindows.trans hwX g (hQ.isAdmissibleFor g hover.isSide) h₁₂ h₂₃
  · exact (eventually_leadsTo_finger_lower hΨ hw hb hbF hQ hguard hF ht).mono
      fun c hc _ _ => ⟨hc, hc.symm⟩

/-- **Vertices that follow one frame** have joined windows. -/
theorem joinsWindows_of_followsFreely [Finite κ] {n n' : FloerVertex X Flavour.hat s}
    (hg : 0 < n.diagram.genus) (hb : n'.diagram.lowerBody = n.diagram.lowerBody)
    {Z : Set n.diagram.Surface} {Ψ : κ → OpenPartialHomeomorph n.diagram.Surface ℂ}
    (hΨ : IsFrame Z Ψ) (hd : ∀ j, BP.IsDisc (Ψ j).symm (ball 0 1)) (hZ : n.diagram.basepoint ∈ Z)
    (hs : ShrinksTo Z {n.diagram.basepoint})
    (hc : ∀ j, Z ∩ square (Ψ j) ⊆ {corner (Ψ j) 1, corner (Ψ j) (-1)})
    (hp : Pairwise fun j k => Disjoint (square (Ψ j)) (square (Ψ k)))
    (h₁ : FollowsFreely Z Ψ 1 (range fun i => range (n.diagram.lower i)))
    (h₂ : FollowsFreely Z Ψ I (range fun i => range (n.diagram.upper i)))
    (h₁' : FollowsFreely Z Ψ 1 (range fun i =>
      n.diagram.inclusion ⁻¹' range (n'.diagram.inclusion ∘ n'.diagram.lower i)))
    (h₂' : FollowsFreely Z Ψ I (range fun i =>
      n.diagram.inclusion ⁻¹' range (n'.diagram.inclusion ∘ n'.diagram.upper i))) :
    JoinsWindows (windows (fun j => n.diagram.inclusion '' square (Ψ j)) n)
      (windows (fun j => n.diagram.inclusion '' square (Ψ j)) n') := by
  exact rel_of_followsFreely (R := JoinsSquares (A := n.stage hg) Ψ) JoinsWindows.trans hg hb hΨ hd
    hZ hs hc hp h₁ h₂ h₁' h₂' (fun a ha haB h => followsMoves_upper ha haB
      (keepsWindows_of_follows hΨ (isCurveFamily_of_isSystem ha) (by
        have := h.toFollows
        rwa [sUnion_range] at this) hZ))
    fun b hb hbB h => followsMoves_lower hΨ hZ hb hbB h

variable {Q : Set X.carrier} {G : κ → ℂ → X.carrier}

/-- Sets that contain points of the same generators are the same windows. -/
theorem windows_congr {n : FloerVertex X Flavour.hat s} {W W' : κ → Set X.carrier}
    (h : ∀ (x : n.diagram.Generator) k,
      (∃ p ∈ SymmetricProductSpace.points x.1, n.diagram.inclusion p ∈ W k) ↔
        ∃ p ∈ SymmetricProductSpace.points x.1, n.diagram.inclusion p ∈ W' k) :
    windows W n = windows W' n :=
  funext fun _ => Set.ext fun x => forall_congr' fun k => h x.1 k

/-- **Free pages on one surface.** -/
theorem HasFreePage.joinsWindows [Nonempty κ] {n n' : FloerVertex X Flavour.hat s}
    (h : HasFreePage n.diagram Q G) (h' : HasFreePage n'.diagram Q G)
    (hb : n'.diagram.lowerBody = n.diagram.lowerBody) :
    JoinsWindows (windows (fun k => {G k (1 / 2)}) n) (windows (fun k => {G k (1 / 2)}) n') := by
  obtain ⟨-, -, j, -, -, -, hj, -⟩ := h.exists_isPage
  have : Finite κ := Finite.of_injective j hj
  obtain ⟨Z, Ψ, hΨ, hZ, h₁, h₂, h₁', h₂', hm, hm', hs, hd, hc, hp⟩ := h.exists_isFrame h' hb
  have key := joinsWindows_of_followsFreely h.genus_pos hb hΨ hd hZ hs hc hp h₁ h₂ h₁' h₂'
  rwa [windows_congr (W' := fun k => {G k (1 / 2)}) hm,
    windows_congr (W' := fun k => {G k (1 / 2)}) hm'] at key

/-- **Joined windows follow the page.** -/
theorem followsPage_joinsWindows [Nonempty κ] :
    FollowsPage Q G fun n n' : FloerVertex X Flavour.hat s =>
      JoinsWindows (windows (fun k => {G k (1 / 2)}) n)
        (windows (fun k => {G k (1 / 2)}) n') where
  symm := JoinsWindows.symm
  trans := JoinsWindows.trans
  surface h h' := h.joinsWindows h'
  diffeomorphism {n d} hs hd hG := joinsWindows_of_isImage hd (n.isImage_push hs) fun _ _ p _ k =>
    (congrArg (d (n.diagram.inclusion p) = ·) (hG k)).symm.to_iff.trans
      d.toDiffeomorph.injective.eq_iff
  stabilisation hn hP h := hn.exists_joinsWindows hn.genus_pos h fun n' hn' => (hP n' hn').toHasPage

end FurtherProofs.ContactClass

end
