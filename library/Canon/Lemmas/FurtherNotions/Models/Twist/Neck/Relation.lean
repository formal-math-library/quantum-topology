/-
The neck relation in `gl₂` homology.
-/
import Canon.Lemmas.Lasagna.Twist.Neck.Sides
import Canon.Lemmas.FurtherNotions.Models.Twist.Neck.Spheres

/-!
# The neck relation

The tube of a neck is the sum of the two pairs of discs with a dot on one of them.  All three lie
in one module spanned by two classes, which the two closures with a dot outside on one side tell
apart: a tube closes to a sphere with one dot and the discs to two spheres, with the dots on one
or on both.

## Main definitions and results

* `Lasagna.TubeNeck.tipPoint`: the middle of each disc.
* `Lasagna.TubeNeck.of_evaluate_tubeModel`: the relation.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Metric Function Module

noncomputable section

namespace Lasagna.TubeNeck

open FoldModel (neckLink)

/-- Dots are numbered as the only ball. -/
local instance : LinearOrder (Option Empty) := optionOrder Empty

/-- The tip of the disc on the side `b`. -/
def tipPoint (b : Bool) : Space := (sideSign b * (3 / 10)) • axis

/-- The far tip of the closed model on the side `b`. -/
def outerTip (b : Bool) : Space := (sideSign b * (13 / 20)) • axis

theorem axis_mem_barrel {l : ℝ} (hl : 0 ≤ l) {t : ℝ} (h : |t| = l + 1 / 2) :
    t • axis ∈ barrel l := by
  refine ⟨by simp [axis_apply.2.2.2], ?_⟩
  rw [show (t • axis) 0 = t by simp [axis_apply.1], profile_end hl h]
  simp [axis_apply.2.1, axis_apply.2.2.1]

theorem norm_axis_smul (t : ℝ) : ‖t • axis‖ = |t| := by
  simp [axis, norm_smul]

theorem tipPoint_mem_sideBarrel (b : Bool) : tipPoint b ∈ sideBarrel b := by
  rw [mem_sideBarrel_iff, tipPoint, ← sub_smul]
  refine axis_mem_barrel le_rfl ?_
  rcases sideSign_cases b with h | h <;> rw [h] <;> norm_num

theorem tipPoint_mem (b : Bool) : tipPoint b ∈ discsSet := by
  refine ⟨⟨b, tipPoint_mem_sideBarrel b⟩, ?_⟩
  rcases sideSign_cases b with h | h <;> norm_num [tipPoint, axis_apply.1, h]

theorem tipPoint_notMem_boundary (b : Bool)
    (S : Diagram (fun e : Empty => (e.elim : SphereLink)) neckLink) :
    tipPoint b ∉ S.surface.boundary := by
  rw [S.boundary_eq']
  rintro (⟨p, -, e⟩ | h)
  · have h1 : ‖Ball.standard.sphereMap p‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
    rw [e, tipPoint, norm_axis_smul] at h1
    rcases sideSign_cases b with h | h <;> norm_num [h] at h1
  · simp at h

theorem outerTip_mem_capsuleSet (b : Bool) : outerTip b ∈ capsuleSet := by
  refine ⟨(sideSign b * (13 / 10)) • axis, axis_mem_barrel (by norm_num) ?_, ?_⟩
  · rcases sideSign_cases b with h | h <;> rw [h] <;> norm_num
  · show (1 / 2 : ℝ) • (sideSign b * (13 / 10)) • axis = _
    rw [outerTip, smul_smul]; ring_nf

theorem neckBall_tipPoint (b : Bool) :
    neckBall.toFun (tipPoint b) = (sideSign b * (3 / 20)) • axis := by
  rw [neckBall_apply, tipPoint, smul_smul]; ring_nf

/-- A small ball about either tip of a side lies in the ball of that side. -/
theorem ball_tip_subset (b : Bool) :
    ball ((sideSign b * (3 / 20)) • axis) (1 / 20) ⊆ ball (sideCentre b) (79 / 200) ∧
      ball (outerTip b) (1 / 20) ⊆ ball (sideCentre b) (79 / 200) := by
  constructor <;> refine ball_subset_ball' ?_ <;>
    simp only [outerTip, sideCentre] <;> rw [dist_eq_norm, ← sub_smul, norm_axis_smul] <;>
    rcases sideSign_cases b with h | h <;> rw [h] <;> norm_num

theorem inter_eq_of_disjoint {α : Type*} {X P Q F : Set α} (h : X ∩ (P ∪ Q) = F)
    (hQ : Disjoint X Q) : X ∩ P = F := by
  rw [← h, inter_union_distrib_left, hQ.inter_eq, union_empty]

variable {k : Type} [Field k] {A : Theory.{0} k 2}
  {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}

/-- A long barrel with one dot has the value of the empty diagram. -/
theorem evaluate_capsule (hA : A.HasUnlinkValues) (hx : A.IsDot x)
    (D : Diagram dotLinks emptySphereLink)
    (hinter : (D.ball none).toFun '' closedBall 0 1 ∩ capsuleSet =
      (D.ball none).toFun '' flatDisc)
    (hc : D.surface.carrier = capsuleSet \ (D.ball none).toFun '' ball 0 1) :
    DirectSum.of (fun q => A.space emptySphereLink q) (D.surface.degree 2 dotDegree)
      (A.evaluate D dotDegree (dotLabel x)) = A.unitClass := by
  obtain ⟨E, hEb, hES⟩ := D.exists_rename (L' := fun _ : Unit => roundUnknot)
    (Equiv.ofUnique Unit (Option Empty)) (fun _ => rfl)
  refine Eq.trans (Eq.symm ?_) (Theory.evaluate_dotted_barrel hA (by norm_num : (0 : ℝ) ≤ 4 / 5)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (E := E) (by rw [hEb]; exact hinter)
    (by rw [hES, hEb]; exact hc) hx)
  refine A.of_evaluate_eq_of_subsingleton (Equiv.ofUnique (Option Empty) Unit)
    (fun i => by rw [hEb]; exact congrArg D.ball (Subsingleton.elim _ i)) hES
    (fun i => by rcases i with _ | e; exacts [rfl, e.elim])
    (fun i => by rcases i with _ | e; exacts [rfl, e.elim])
    fun i => by rcases i with _ | e; exacts [HEq.rfl, e.elim]

/-- The two spheres with both dots on one of them. -/
theorem evaluate_pair_same (hA : A.HasUnlinkValues) (b : Bool)
    (D : Diagram (Sum.elim dotLinks dotLinks) emptySphereLink)
    (hI : (D.ball (.inl none)).image ⊆ ball (sideCentre b) (79 / 200))
    (hO : (D.ball (.inr none)).image ⊆ ball (sideCentre b) (79 / 200))
    (hc : D.surface.carrier = ((pairSphereSet true ∪ pairSphereSet false) \
      (D.ball (.inl none)).toFun '' ball 0 1) \ (D.ball (.inr none)).toFun '' ball 0 1)
    (d : Option Empty ⊕ Option Empty → ℤ × ℤ)
    (w : ∀ i, A.space (Sum.elim dotLinks dotLinks i) (d i)) :
    letI := sumOrder (Option Empty) (Option Empty)
    DirectSum.of (fun q => A.space emptySphereLink q) (D.surface.degree 2 d) (A.evaluate D d w) =
      0 := by
  let _ := sumOrder (Option Empty) (Option Empty)
  have hd := (disjoint_sideBalls b).mono_left (ball_subset_closedBall (x := sideCentre b))
  refine of_evaluate_eq_zero_of_sphere hA (!b) D ?_ ?_ d w
  · rintro ((_ | e) | (_ | e))
    exacts [hd.mono_left hI, e.elim, hd.mono_left hO, e.elim]
  · have hb := hd.mono_left (pairSphereSet_subset b)
    have h1 := hd.mono_left ((image_mono ball_subset_closedBall).trans hI)
    have h2 := hd.mono_left ((image_mono ball_subset_closedBall).trans hO)
    have hsub := (pairSphereSet_subset (!b)).trans ball_subset_closedBall
    rw [show pairSphereSet true ∪ pairSphereSet false = pairSphereSet b ∪ pairSphereSet (!b) by
      cases b; exacts [union_comm _ _, rfl]] at hc
    rw [hc]
    ext y
    constructor
    · rintro ⟨⟨⟨hy | hy, -⟩, -⟩, hy'⟩
      exacts [absurd hy' (disjoint_left.1 hb hy), hy]
    · exact fun hy => ⟨⟨⟨Or.inr hy, fun h => disjoint_left.1 h1 h (hsub hy)⟩,
        fun h => disjoint_left.1 h2 h (hsub hy)⟩, hsub hy⟩

/-- The two spheres with one dot on each. -/
theorem evaluate_pair_opposite (hA : A.HasUnlinkValues) (hx : A.IsDot x) (b : Bool)
    (D : Diagram (Sum.elim dotLinks dotLinks) emptySphereLink)
    (hI : (D.ball (.inl none)).image ⊆ ball (sideCentre (!b)) (79 / 200))
    (hO : (D.ball (.inr none)).image ⊆ ball (sideCentre b) (79 / 200))
    (hiI : (D.ball (.inl none)).toFun '' closedBall 0 1 ∩
      (pairSphereSet true ∪ pairSphereSet false) = (D.ball (.inl none)).toFun '' flatDisc)
    (hiO : (D.ball (.inr none)).toFun '' closedBall 0 1 ∩
      ((pairSphereSet true ∪ pairSphereSet false) \ (D.ball (.inl none)).toFun '' ball 0 1) =
        (D.ball (.inr none)).toFun '' flatDisc)
    (hc : D.surface.carrier = ((pairSphereSet true ∪ pairSphereSet false) \
      (D.ball (.inl none)).toFun '' ball 0 1) \ (D.ball (.inr none)).toFun '' ball 0 1)
    (w : ∀ i, A.space (Sum.elim dotLinks dotLinks i) (Sum.elim dotDegree dotDegree i))
    (hwI : w (.inl none) = x) (hwO : w (.inr none) = x) :
    letI := sumOrder (Option Empty) (Option Empty)
    DirectSum.of (fun q => A.space emptySphereLink q)
        (D.surface.degree 2 (Sum.elim dotDegree dotDegree))
        (A.evaluate D (Sum.elim dotDegree dotDegree) w) = A.unitClass := by
  rw [show pairSphereSet true ∪ pairSphereSet false = pairSphereSet (!b) ∪ pairSphereSet b by
    cases b; exacts [rfl, union_comm _ _]] at hiI hiO hc
  have hd := disjoint_sideBalls b
  have hsI := pairSphereSet_subset (!b)
  have hsO := pairSphereSet_subset b
  have hI' := (image_mono ball_subset_closedBall).trans hI
  have hO' := (image_mono ball_subset_closedBall).trans hO
  have hO'' := hd.symm.mono ball_subset_closedBall ball_subset_closedBall
  obtain ⟨D₃, hb₃, hc₃, hval⟩ := exists_remove_dotted_sphere hA hx (!b) D hI
    (by rintro (_ | e); exacts [hd.mono_left (hO.trans ball_subset_closedBall), e.elim])
    (inter_eq_of_disjoint hiI (hO''.mono hI hsO))
    (by
      rw [hc]
      ext y
      constructor
      · rintro ⟨⟨⟨hy | hy, hyI⟩, -⟩, hy'⟩
        exacts [⟨hy, hyI⟩, absurd hy' (disjoint_left.1 hd (ball_subset_closedBall (hsO hy)))]
      · exact fun hy => ⟨⟨⟨Or.inl hy.1, hy.2⟩,
          fun h => disjoint_left.1 hO'' (hsI hy.1) (hO' h)⟩, ball_subset_closedBall (hsI hy.1)⟩)
  have hc₃' : D₃.surface.carrier = pairSphereSet b \ (D₃.ball none).toFun '' ball 0 1 := by
    rw [hc₃, hb₃, hc]
    ext y
    constructor
    · rintro ⟨⟨⟨hy | hy, -⟩, hyO⟩, hy'⟩
      exacts [absurd (hsI hy) hy', ⟨hy, hyO⟩]
    · exact fun hy => ⟨⟨⟨Or.inr hy.1, fun h => disjoint_left.1 hO'' (hI' h) (hsO hy.1)⟩, hy.2⟩,
        fun h => disjoint_left.1 hO'' h (hsO hy.1)⟩
  have hiO' : (D₃.ball none).toFun '' closedBall 0 1 ∩ pairSphereSet b =
      (D₃.ball none).toFun '' flatDisc := by
    rw [hb₃, ← hiO]
    ext y
    constructor
    · exact fun hy => ⟨hy.1, Or.inr hy.2, fun h => disjoint_left.1 hO'' (hI' h) (hsO hy.2)⟩
    · rintro ⟨hy, hy' | hy', -⟩
      exacts [absurd (hO hy) (disjoint_left.1 hO'' (hsI hy')), ⟨hy, hy'⟩]
  obtain ⟨E, hEb, hES⟩ := D₃.exists_rename
    (L' := Sum.elim dotLinks fun e : Empty => e.elim) (Equiv.sumEmpty (Option Empty) Empty)
    (by rintro (_ | e); exacts [rfl, e.elim])
  have hEb' : E.ball (.inl none) = D₃.ball none := hEb _
  obtain ⟨D₄, -, hc₄, hval'⟩ := exists_remove_dotted_sphere hA hx b E
    (by rw [hEb', hb₃]; exact hO) (fun e => e.elim) (by rw [hEb']; exact hiO') (by
      rw [hEb', hES, hc₃']
      exact inter_eq_left.2 fun y hy => ball_subset_closedBall (hsO hy.1))
  refine (hval dotDegree w hwI).trans ?_
  let w' : ∀ i, A.space (Sum.elim dotLinks (fun e : Empty => e.elim) i)
      (Sum.elim dotDegree (fun e : Empty => e.elim) i) := fun i => match i with
    | .inl o => dotLabel x o
    | .inr e => e.elim
  refine Eq.trans (Eq.symm ?_) ((hval' (fun e : Empty => e.elim) w' rfl).trans
    ((congrArg _ (congrArg _ (funext fun e : Empty => e.elim))).trans
      (A.of_evaluate_noBalls D₄ ?_)))
  · let _ := sumOrder (Option Empty) Empty
    refine A.of_evaluate_eq_of_subsingleton (Equiv.sumEmpty (Option Empty) Empty).symm
      (fun i => by rw [hEb, Equiv.apply_symm_apply]) hES ?_ ?_ ?_
    all_goals rintro (_ | e)
    exacts [rfl, e.elim, rfl, e.elim, heq_of_eq hwO.symm, e.elim]
  · rw [hc₄, hES, hc₃', sdiff_eq_empty]
    exact fun y hy => hsO hy.1

/-- Values with one nonzero image under a linear function of the label have one bidegree. -/
theorem eq_of_feed_eq {L : Option Empty → SphereLink} {K T : SphereLink}
    (D₂ : Diagram (fun i : Option (Option Empty) => i.elim K L) T) {d : Option Empty → ℤ × ℤ}
    {v : ∀ i, A.space (L i) (d i)} {p q : ℤ × ℤ} {z : A.space K p} {y : A.space K q}
    {u : ⨁ r, A.space T r} (hu : u ≠ 0)
    (hz : A.feed D₂ d v (DirectSum.of (fun r => A.space K r) p z) = u)
    (hy : A.feed D₂ d v (DirectSum.of (fun r => A.space K r) q y) = u) : p = q := by
  let _ := optionOrder (Option Empty)
  rw [A.feed_of] at hz hy
  by_contra hpq
  refine hu (hy.symm.trans ?_)
  rw [← hz] at hy
  have h := congrArg
    (fun r => r (D₂.surface.degree 2 fun i : Option (Option Empty) => i.elim q d)) hy
  simp only [DirectSum.of_eq_same] at h
  rw [DirectSum.of_eq_of_ne] at h
  · rw [h, map_zero]
  · simpa [Surface.degree, Fintype.sum_option] using Ne.symm hpq

/-- The model tube is the sum of the model discs dotted at either tip. -/
theorem of_evaluate_tubeModel (hA : A.HasUnlinkValues) (hx : A.IsDot x)
    {W S : Diagram (fun e : Empty => (e.elim : SphereLink)) neckLink} (hW : IsTubeModel W)
    (hS : IsDiscsModel S) {G : Bool → Diagram dotLinks neckLink} (hG : ∀ b, S.IsDottedOn (G b))
    (htip : ∀ b, ((G b).ball none).toFun 0 = tipPoint b) :
    DirectSum.of (fun q => A.space neckLink q) (W.surface.degree 2 fun e : Empty => e.elim)
        (A.evaluate W (fun e : Empty => e.elim) fun e => e.elim) =
      DirectSum.of (fun q => A.space neckLink q) ((G true).surface.degree 2 dotDegree)
          (A.evaluate (G true) dotDegree (dotLabel x)) +
        DirectSum.of (fun q => A.space neckLink q) ((G false).surface.degree 2 dotDegree)
          (A.evaluate (G false) dotDegree (dotLabel x)) := by
  obtain ⟨W₀, S₀, C, C', O, hW₀, hS₀, hCc, -, -, hC'c, -, -, hO, hinsW, hinsS⟩ := exists_models
  have hinsW' : IsInsertion W O.ball O.surface (Sum.elim (fun e : Empty => e.elim) C.ball)
      C.surface := by
    refine ⟨fun e => e.elim, hinsW.2.1, ?_⟩
    have h := hinsW.2.2
    simp only [Surface.IsUnionAlong] at h ⊢
    rwa [hW.2.2, ← hW₀.2.2, hW.1, ← hW₀.1, hW.2.1, ← hW₀.2.1]
  have hinsS' : IsInsertion S O.ball O.surface (Sum.elim (fun e : Empty => e.elim) C'.ball)
      C'.surface := by
    refine ⟨fun e => e.elim, hinsS.2.1, ?_⟩
    have h := hinsS.2.2
    simp only [Surface.IsUnionAlong] at h ⊢
    rwa [hS.2.2, ← hS₀.2.2, hS.1, ← hS₀.1, hS.2.1, ← hS₀.2.1]
  obtain ⟨C₁, hC₁b, hC₁S⟩ : ∃ C₁, Diagram.ball C₁ =
      Sum.elim (fun e : Empty => e.elim) C.ball ∧ C₁.surface = C.surface :=
    ⟨DotSlide.withEmpty C, rfl, rfl⟩
  obtain ⟨C'₁, hC'₁b, hC'₁S⟩ : ∃ C'₁, Diagram.ball C'₁ =
      Sum.elim (fun e : Empty => e.elim) C'.ball ∧ C'₁.surface = C'.surface :=
    ⟨DotSlide.withEmpty C', rfl, rfl⟩
  rw [← hC₁b, ← hC₁S] at hinsW'
  rw [← hC'₁b, ← hC'₁S] at hinsS'
  -- small dots at the four tips
  have houter : ∀ b, outerTip b ∈ O.surface.carrier ∧ outerTip b ∉ O.surface.boundary := by
    intro b
    have hn : 1 / 2 < ‖outerTip b‖ := by
      rw [outerTip, norm_axis_smul]
      rcases sideSign_cases b with h | h <;> rw [h] <;> norm_num
    have hfar : ∀ p ∈ closedBall (0 : Space) 1, neckBall.toFun p ≠ outerTip b := fun p hp e => by
      rw [← e, neckBall_apply, norm_smul, Real.norm_of_nonneg (by norm_num)] at hn
      linarith [mem_closedBall_zero_iff.1 hp]
    constructor
    · rcases hinsW'.2.2.1.subset
        (show outerTip b ∈ C₁.surface.carrier from hC₁S ▸ hCc ▸ outerTip_mem_capsuleSet b) with
        h | ⟨p, hp, e⟩
      exacts [h, absurd (hO ▸ e) (hfar p (W.carrier_subset' hp))]
    · rw [O.boundary_eq']
      rintro (⟨p, hp, -⟩ | h)
      · simp [OrientedFramedLink.empty, OrientedFramedLink.carrier] at hp
      · obtain ⟨_ | e, p, -, e'⟩ := mem_iUnion.1 h
        exacts [hfar p (sphere_subset_closedBall p.2) (by rw [← e', hO]; rfl), e.elim]
  choose F₂ hF₂ hF₂O hF₂0 hF₂n using fun b => O.exists_isDottedOn (houter b).1 (houter b).2
    isOpen_ball (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 20))
  choose G₂ hG₂b hG₂S using fun b => (F₂ b).exists_rename
    (L' := fun i : Option (Option Empty) => i.elim neckLink dotLinks) (DotSlide.swapDots Empty)
    (by rintro (_ | _ | e) <;> rfl)
  choose G' hG' hG'O hG'0 hG'n using fun b => S.exists_isDottedOn
    (hS.1.superset (tipPoint_mem b)) (tipPoint_notMem_boundary b S)
    isOpen_ball (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 20))
  -- the values of the closures
  let φ := fun b => A.feed (G₂ b) dotDegree (dotLabel x)
  let wW := DirectSum.of (fun q => A.space neckLink q) (W.surface.degree 2 fun e : Empty => e.elim)
    (A.evaluate W (fun e : Empty => e.elim) fun e => e.elim)
  let wP := fun c => DirectSum.of (fun q => A.space neckLink q)
    ((G' c).surface.degree 2 dotDegree) (A.evaluate (G' c) dotDegree (dotLabel x))
  have hφW : ∀ b, φ b wW = A.unitClass := by
    intro b
    obtain ⟨F, H, hF, hFb, hHb, hHS, hins⟩ :=
      Diagram.exists_insertion_dotted_outer hinsW' (hF₂ b) (hG₂b b) (hG₂S b)
    obtain ⟨D, hDb, hDS⟩ := H.exists_rename (L' := dotLinks)
      (Equiv.emptySum Empty (Option Empty)).symm (fun _ => rfl)
    have hball : Sum.elim (fun e : Empty => e.elim) D.ball = H.ball := funext fun i => by
      rcases i with e | o
      exacts [e.elim, hDb o]
    refine (A.feed_value_outer W (G₂ b) D (hball ▸ hDS ▸ hins) dotDegree (dotLabel x)).symm.trans
      (evaluate_capsule hA hx D ?_ ?_)
    · rw [show D.ball none = F.ball none from (hDb none).trans (hHb _), ← hCc, ← hC₁S]
      exact hF.inter
    · rw [show D.ball none = F.ball none from (hDb none).trans (hHb _), hDS, hHS, ← hCc, ← hC₁S]
      exact hF.carrier
  have hφP : ∀ b c, φ b (wP c) = if b = c then 0 else A.unitClass := by
    intro b c
    obtain ⟨F, Gi, hF, hFb, hGib, hGiS, hinsi⟩ :=
      Diagram.exists_insertion_dotted_inner hinsS' (hG' c)
    obtain ⟨F', H, hF', hF'b, hHb, hHS, hins⟩ :=
      Diagram.exists_insertion_dotted_outer hinsi (hF₂ b) (hG₂b b) (hG₂S b)
    have hin : EqOn (H.ball (.inl none)).toFun (F.ball none).toFun (closedBall 0 1) := by
      intro y hy
      rw [hHb]
      exact (hF'.ball_eq (.inl none) hy).trans (by rw [hGib]; rfl)
    have hout : H.ball (.inr none) = (F₂ b).ball none := (hHb (.inr none)).trans hF'b
    have hI : (H.ball (.inl none)).image ⊆ ball (sideCentre c) (79 / 200) := by
      rintro _ ⟨y, hy, rfl⟩
      refine (ball_tip_subset c).1 ?_
      rw [hin hy, hFb hy, comp_apply, hO, ← neckBall_tipPoint, neckBall_apply, neckBall_apply,
        mem_ball, dist_smul₀, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_ball.1 (hG'O c (mem_image_of_mem _ hy))]
    have hO' : (H.ball (.inr none)).image ⊆ ball (sideCentre b) (79 / 200) :=
      (congrArg Ball.image hout).subset.trans ((hF₂O b).trans (ball_tip_subset b).2)
    have hpair : C'₁.surface.carrier = pairSphereSet true ∪ pairSphereSet false :=
      (congrArg Surface.carrier hC'₁S).trans hC'c
    have hcGi : Gi.surface.carrier = (pairSphereSet true ∪ pairSphereSet false) \
        (H.ball (.inl none)).toFun '' ball 0 1 := by
      rw [hGiS, hF.carrier, hpair, (hin.mono ball_subset_closedBall).image_eq]
    have hc : H.surface.carrier = ((pairSphereSet true ∪ pairSphereSet false) \
        (H.ball (.inl none)).toFun '' ball 0 1) \ (H.ball (.inr none)).toFun '' ball 0 1 := by
      rw [hHS, hF'.carrier, hcGi, hout, hF'b]
    let w : ∀ i, A.space (Sum.elim dotLinks dotLinks i) (Sum.elim dotDegree dotDegree i) :=
      fun i => match i with
        | .inl o => dotLabel x o
        | .inr o => dotLabel x o
    refine (A.feed_value (G' c) (G₂ b) H hins dotDegree dotDegree w).symm.trans ?_
    rcases eq_or_ne b c with rfl | hbc
    · rw [if_pos rfl]
      exact evaluate_pair_same hA b H hI hO' hc _ w
    · rw [if_neg hbc]
      obtain rfl : c = !b := Bool.eq_not_of_ne hbc.symm
      refine evaluate_pair_opposite hA hx b H hI hO' ?_ ?_ hc w rfl rfl
      · rw [hin.image_eq, (hin.mono fun y hy => mem_closedBall_zero_iff.2 hy.1).image_eq, ← hpair]
        exact hF.inter
      · rw [← hcGi, hout, ← hF'b]
        exact hF'.inter
  -- one module
  have hne := hA.unitClass_ne_zero
  have hval : ∀ c, ∃ y : A.space neckLink (W.surface.degree 2 fun e : Empty => e.elim),
      DirectSum.of (fun q => A.space neckLink q) _ y = wP c := fun c => by
    have e := eq_of_feed_eq (G₂ (!c)) hne ((hφP (!c) c).trans (if_neg (by cases c <;> decide)))
      (hφW (!c))
    rw [← e]
    exact ⟨_, rfl⟩
  choose y hy using hval
  set z := A.evaluate W (fun e : Empty => e.elim) fun e => e.elim
  obtain ⟨u, u', hu⟩ := exists_span_pair_neckLink hA (W.surface.degree 2 fun e : Empty => e.elim)
  have hdep : ¬ LinearIndependent k ![z, y true, y false] := fun h => by
    classical
    have h2 := linearIndependent_le_span' _ h ({u, u'} : Set _) fun v _ => by
      obtain ⟨a, b, e⟩ := hu v
      exact Submodule.mem_span_pair.2 ⟨a, b, e⟩
    have h3 : Fintype.card ({u, u'} : Set _) ≤ 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact (ncard_insert_le _ _).trans (by simp)
    rw [Cardinal.mk_fin, Nat.cast_le] at h2
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hdep
  have hrel : g 0 • wW + g 1 • wP true + g 2 • wP false = 0 := by
    have h := congrArg (DirectSum.lof k (ℤ × ℤ) (fun q => A.space neckLink q)
      (W.surface.degree 2 fun e : Empty => e.elim)) hg
    simp only [Fin.sum_univ_three, map_add, map_smul, map_zero] at h
    simpa [DirectSum.lof_eq_of, ← hy, wW] using h
  have happ : ∀ b, g 0 + (if b = true then 0 else g 1) + (if b = false then 0 else g 2) = 0 := by
    intro b
    have h := congrArg (φ b) hrel
    simp only [map_add, map_smul, map_zero, hφW, hφP] at h
    refine smul_left_injective k hne ?_
    simp only [zero_smul]
    rw [← h]
    cases b <;> simp [add_smul]
  have ht := happ true
  have hf := happ false
  simp at ht hf
  have h0 : g 0 ≠ 0 := fun h => by
    rw [h, zero_add] at ht hf
    exact hi (by fin_cases i <;> assumption)
  have hfin : wW = wP true + wP false := by
    rw [← sub_eq_zero, ← smul_eq_zero_iff_right h0, smul_sub, smul_add]
    rw [eq_neg_of_add_eq_zero_right ht, eq_neg_of_add_eq_zero_right hf, neg_smul, neg_smul] at hrel
    rw [← hrel]
    abel
  -- any dots at the tips
  have hslide : ∀ b, wP b = DirectSum.of (fun q => A.space neckLink q)
      ((G b).surface.degree 2 dotDegree) (A.evaluate (G b) dotDegree (dotLabel x)) := fun b =>
    A.of_evaluate_eq_of_slide (hG b) (hG' b) (isPreconnected_singleton (x := tipPoint b))
      (singleton_subset_iff.2 ⟨hS.1.superset (tipPoint_mem b), tipPoint_notMem_boundary b S⟩)
      (htip b) (hG'0 b) dotDegree (dotLabel x)
  exact hfin.trans (congrArg₂ (· + ·) (hslide true) (hslide false))

end Lasagna.TubeNeck

end
