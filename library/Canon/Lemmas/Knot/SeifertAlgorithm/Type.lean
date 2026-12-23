/-
The type of the surface of a Seifert picture.
-/
import Canon.Lemmas.Knot.SeifertAlgorithm.Surface
import Canon.Lemmas.Knot.SeifertAlgorithm.RectangleDisc
import Canon.Lemmas.Surface.DiscSystemCount
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Knot.SeifertDiscParam

/-!
# The type of the surface of a Seifert picture

The surface of a Seifert picture with connected knot is an orientable surface with one boundary
circle; its genus `g` satisfies `2 g + O = n + 1`, where `O` is the number of Seifert circles and
`n` the number of crossings.

The cups are marked discs whose chains are the Seifert circles, the bands are marked discs with
four sides: the two arcs of the smoothing, reversed, and the two strands.  A cup and a band meet
exactly in the arcs of the smoothing which lie on the circle of the cup, so the count of discs
glued along sides applies (`Surface.exists_isOfType_iUnion_discs`).  The points at which the
surface is not planar are the points of the knot, a connected set, so there is one boundary
circle.

## Main statements

* `Knot.SeifertAlgorithm.SeifertPicture.IsValid.exists_isOfType_surface`: the type and the count.
-/

open Set
open scoped ContDiff Manifold

namespace Surface

/-- If the points at which a subspace `F` is not planar are the points of a connected subset `C`
of `F`, they form a subspace with exactly one connected component. -/
theorem card_connectedComponents_not_isPlanarAt_eq_one {X : Type*} [TopologicalSpace X]
    {F C : Set X} (hC : IsConnected C) (hCF : C ⊆ F)
    (h : ∀ s : ↥F, ¬ IsPlanarAt s ↔ (s : X) ∈ C) :
    Nat.card (ConnectedComponents {s : ↥F // ¬ IsPlanarAt s}) = 1 := by
  have hind : Topology.IsInducing (fun s : {s : ↥F // ¬ IsPlanarAt s} => ((s : ↥F) : X)) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  have himage : (fun s : {s : ↥F // ¬ IsPlanarAt s} => ((s : ↥F) : X)) '' Set.univ = C := by
    ext x
    constructor
    · rintro ⟨s, -, rfl⟩
      exact (h s.1).1 s.2
    · intro hx
      exact ⟨⟨⟨x, hCF hx⟩, (h _).2 hx⟩, Set.mem_univ _, rfl⟩
  have hpre : PreconnectedSpace {s : ↥F // ¬ IsPlanarAt s} :=
    ⟨hind.isPreconnected_image.1 (himage ▸ hC.isPreconnected)⟩
  have hne : Nonempty {s : ↥F // ¬ IsPlanarAt s} := by
    obtain ⟨x, hx⟩ := hC.nonempty
    exact ⟨⟨⟨x, hCF hx⟩, (h _).2 hx⟩⟩
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩

end Surface

namespace Knot.SeifertAlgorithm

/-- An arc of the plane is determined by its copy at height `0`. -/
theorem liftArc_injective : Function.Injective liftArc := by
  intro a b h
  ext s : 1
  have h1 : lift (a s) 0 = lift (b s) 0 := congrArg (fun f : C(unitInterval, E3) => f s) h
  rw [← vertProj_lift (a s) 0, h1, vertProj_lift]

namespace BandModel

variable (M : BandModel)

/-- At height `0` a band model consists of the two arcs of the smoothing. -/
theorem mem_X_iff_of_apply_two_eq_zero {q : E3} (hq : q 2 = 0) :
    q ∈ M.X ↔ |q 1| ≤ 3 / 4 ∧ |q 0| = M.ρ (q 1) := by
  rw [M.low q (hq.le.trans M.ε₀_pos.le)]
  constructor
  · rintro ⟨h1, h2, -, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, hq.ge, hq.le.trans (M.ζo_nonneg _)⟩

/-- A band model lies over the window square. -/
theorem vertProj_mem_square {q : E3} (hq : q ∈ M.X) : Diagram.vertProj q ∈ square := by
  obtain ⟨h1, h2, -, -⟩ := M.subset q hq
  have h3 := M.ρ_le _ h1
  constructor
  · show |q 0| ≤ 1
    linarith
  · show |q 1| ≤ 1
    linarith

/-- The left arc of the smoothing, at height `0`, lies in the band. -/
theorem lift_leftArc_mem (s : unitInterval) :
    lift (leftArc M.ρ M.contDiff_ρ.continuous s) 0 ∈ M.X := by
  refine (M.mem_X_iff_of_apply_two_eq_zero rfl).2 ⟨abs_yParam_le s, ?_⟩
  show |-(M.ρ (yParam s))| = M.ρ (yParam s)
  rw [abs_neg, abs_of_pos (M.ρ_pos _)]

/-- The right arc of the smoothing, at height `0`, lies in the band. -/
theorem lift_rightArc_mem (s : unitInterval) :
    lift (rightArc M.ρ M.contDiff_ρ.continuous s) 0 ∈ M.X := by
  refine (M.mem_X_iff_of_apply_two_eq_zero rfl).2 ⟨abs_yParam_le s, ?_⟩
  show |M.ρ (yParam s)| = M.ρ (yParam s)
  rw [abs_of_pos (M.ρ_pos _)]

/-- A point of a band model at height `0` lies on the left or on the right arc of the
smoothing. -/
theorem exists_eq_lift_of_apply_two_eq_zero {q : E3} (hq : q ∈ M.X) (h0 : q 2 = 0) :
    (∃ s, q = lift (leftArc M.ρ M.contDiff_ρ.continuous s) 0) ∨
      ∃ s, q = lift (rightArc M.ρ M.contDiff_ρ.continuous s) 0 := by
  obtain ⟨h1, h2⟩ := (M.mem_X_iff_of_apply_two_eq_zero h0).1 hq
  obtain ⟨s, hs⟩ := exists_yParam_eq h1
  rcases (abs_eq (M.ρ_pos _).le).1 h2 with h | h
  · refine Or.inr ⟨s, ?_⟩
    ext i
    fin_cases i
    · show q 0 = M.ρ (yParam s)
      rw [hs, h]
    · show q 1 = yParam s
      rw [hs]
    · exact h0
  · refine Or.inl ⟨s, ?_⟩
    ext i
    fin_cases i
    · show q 0 = -M.ρ (yParam s)
      rw [hs, h]
    · show q 1 = yParam s
      rw [hs]
    · exact h0

end BandModel

namespace SeifertPicture

variable {ι κ : Type*} (S : SeifertPicture ι κ)

/-- The window of a crossing, extended to `ℝ³`, is continuous. -/
theorem continuous_win3 (c : κ) : Continuous (S.win3 c) := by
  obtain ⟨ψ, hψ⟩ := S.exists_diffeomorph_win3 c
  have h : S.win3 c = ψ := funext fun q => (hψ q).symm
  rw [h]
  exact ψ.continuous

/-- An arc of the model in space, carried to the space of the picture by the window of `c`. -/
def win3Arc (c : κ) (a : C(unitInterval, E3)) : C(unitInterval, E3) where
  toFun s := S.win3 c (a s)
  continuous_toFun := (S.continuous_win3 c).comp a.continuous

/-- The image of a marked piece under the window of a crossing is a marked piece, with the image
chain. -/
theorem isMarked_image_win3 (c : κ) {A : Set E3} {l : List C(unitInterval, E3)} {g n : ℕ}
    (h : Surface.IsMarked A l g n) :
    Surface.IsMarked (S.win3 c '' A) (l.map (S.win3Arc c)) g n := by
  obtain ⟨ψ, hψ⟩ := S.exists_diffeomorph_win3 c
  have h1 := h.image ψ.toHomeomorph
  have h2 : (ψ.toHomeomorph : E3 → E3) '' A = S.win3 c '' A := image_congr fun q _ => hψ q
  have h3 : (fun a : C(unitInterval, E3) =>
      (⟨ψ.toHomeomorph, ψ.toHomeomorph.continuous⟩ : C(E3, E3)).comp a) = S.win3Arc c := by
    funext a
    ext s : 1
    exact hψ (a s)
  rw [h2, h3] at h1
  exact h1

/-- The reverse of the side of a band along an arc of the smoothing is that arc, in the window of
the crossing, at height `0`. -/
theorem reverseArc_win3Arc_reverseArc_liftArc (c : κ) (a : C(unitInterval, E2)) :
    Surface.reverseArc (S.win3Arc c (Surface.reverseArc (liftArc a))) =
      liftArc (S.winArc c a) := by
  ext s : 1
  show S.win3 c (lift (a (unitInterval.symm (unitInterval.symm s))) 0) = lift (S.win c (a s)) 0
  rw [unitInterval.symm_symm]
  exact S.win3_lift c (a s) 0

/-- The reverse of a side of a band which rises above the plane is not an arc at height `0`. -/
theorem reverseArc_win3Arc_ne_liftArc (c : κ) {a : C(unitInterval, E3)} {s : unitInterval}
    (hs : 0 < a s 2) (b : C(unitInterval, E2)) :
    Surface.reverseArc (S.win3Arc c a) ≠ liftArc b := by
  intro h
  have h1 : S.win3 c (a (unitInterval.symm (unitInterval.symm s))) 2 =
      lift (b (unitInterval.symm s)) 0 2 :=
    congrArg (fun f : C(unitInterval, E3) => f (unitInterval.symm s) 2) h
  rw [unitInterval.symm_symm, S.win3_apply_two] at h1
  have h2 : lift (b (unitInterval.symm s)) 0 2 = 0 := rfl
  rw [h2] at h1
  exact hs.ne' h1

variable {S} {M : BandModel} {cup : ι → Set E3}

/-- An arc of a chain of a picture lies on its Seifert circle. -/
theorem range_subset_circle {j : ι} {a : C(unitInterval, E2)} (ha : a ∈ S.chain j) :
    range a ⊆ S.circle j :=
  subset_biUnion_of_mem (u := fun a : C(unitInterval, E2) => range a) ha

/-- A point of a Seifert circle of a valid picture which lies on an arc of a chain lies on the
circle of that chain. -/
theorem IsValid.eq_of_mem_circle (hS : S.IsValid M) {j j' : ι} {a : C(unitInterval, E2)}
    (ha : a ∈ S.chain j') {p : E2} (hp : p ∈ range a) (hpj : p ∈ S.circle j) : j = j' := by
  by_contra hne
  exact Set.disjoint_left.1 (hS.disjoint hne) hpj (range_subset_circle ha hp)

/-- **The type of the surface of a picture.**  If the knot of the picture is connected, the
surface is orientable of some genus `g` with one boundary circle, and `2 g` plus the number of
Seifert circles is the number of crossings plus one. -/
theorem IsValid.exists_isOfType_surface [Fintype ι] [Fintype κ] (hS : S.IsValid M)
    (hcup : IsCupSystem S.circle cup) (hconn : IsConnected (S.edge M)) :
    ∃ g : ℕ, Surface.IsOfType ↥(S.surface M cup) g 1 0 ∧
      2 * g + Fintype.card ι = Fintype.card κ + 1 := by
  classical
  -- the arcs of the model and the sides of the bands
  obtain ⟨aL, haL⟩ : ∃ a : C(unitInterval, E2), a = leftArc M.ρ M.contDiff_ρ.continuous := ⟨_, rfl⟩
  obtain ⟨aR, haR⟩ : ∃ a : C(unitInterval, E2), a = rightArc M.ρ M.contDiff_ρ.continuous :=
    ⟨_, rfl⟩
  obtain ⟨aO, haO⟩ : ∃ a : C(unitInterval, E3), a = overArc M.ζo M.contDiff_ζo.continuous :=
    ⟨_, rfl⟩
  obtain ⟨aU, haU⟩ : ∃ a : C(unitInterval, E3), a = underArc M.ζu M.contDiff_ζu.continuous :=
    ⟨_, rfl⟩
  obtain ⟨b0, hb0⟩ : ∃ b : κ → C(unitInterval, E3),
      b = fun c => S.win3Arc c (Surface.reverseArc (liftArc aL)) := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ b : κ → C(unitInterval, E3), b = fun c => S.win3Arc c aO := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ b : κ → C(unitInterval, E3),
      b = fun c => S.win3Arc c (Surface.reverseArc (liftArc aR)) := ⟨_, rfl⟩
  obtain ⟨b3, hb3⟩ : ∃ b : κ → C(unitInterval, E3), b = fun c => S.win3Arc c aU := ⟨_, rfl⟩
  obtain ⟨lP, hlP⟩ : ∃ l : ι → List C(unitInterval, E3),
      l = fun j => (S.chain j).map liftArc := ⟨_, rfl⟩
  obtain ⟨lQ, hlQ⟩ : ∃ l : κ → List C(unitInterval, E3),
      l = fun c => [b0 c, b1 c, b2 c, b3 c] := ⟨_, rfl⟩
  have hP : ∀ j, Surface.IsMarked (cup j) (lP j) 0 0 := fun j => by
    rw [hlP]
    exact hcup.isMarked j (S.chain j) (hS.isClosedChain j) rfl
  have hQ : ∀ c, Surface.IsMarked (S.win3 c '' M.X) (lQ c) 0 0 := fun c => by
    have h := S.isMarked_image_win3 c M.isMarked
    rw [hlQ, hb0, hb1, hb2, hb3, haL, haR, haO, haU]
    exact h
  have hmemQ : ∀ c a, a ∈ lQ c ↔ a = b0 c ∨ a = b1 c ∨ a = b2 c ∨ a = b3 c := fun c a => by
    rw [hlQ]
    simp
  -- the reverses of the sides
  have hrev0 : ∀ c, Surface.reverseArc (b0 c) = liftArc (S.winArc c aL) := fun c => by
    rw [hb0]
    exact S.reverseArc_win3Arc_reverseArc_liftArc c aL
  have hrev2 : ∀ c, Surface.reverseArc (b2 c) = liftArc (S.winArc c aR) := fun c => by
    rw [hb2]
    exact S.reverseArc_win3Arc_reverseArc_liftArc c aR
  have hmem0 : ∀ c j, Surface.reverseArc (b0 c) ∈ lP j ↔ S.winArc c aL ∈ S.chain j :=
    fun c j => by
      rw [hrev0, hlP]
      exact List.mem_map_of_injective liftArc_injective
  have hmem2 : ∀ c j, Surface.reverseArc (b2 c) ∈ lP j ↔ S.winArc c aR ∈ S.chain j :=
    fun c j => by
      rw [hrev2, hlP]
      exact List.mem_map_of_injective liftArc_injective
  obtain ⟨s₀, hs₀⟩ := exists_yParam_eq (y := 0) (by norm_num)
  have hnot1 : ∀ c j, Surface.reverseArc (b1 c) ∉ lP j := fun c j h => by
    rw [hlP] at h
    obtain ⟨b, -, hb⟩ := List.mem_map.1 h
    have hpos : 0 < aO s₀ 2 := by
      rw [haO]
      show 0 < M.ζo (yParam s₀)
      rw [hs₀]
      exact M.ζo_pos 0 (by norm_num)
    rw [hb1] at hb
    exact S.reverseArc_win3Arc_ne_liftArc c hpos b hb.symm
  have hnot3 : ∀ c j, Surface.reverseArc (b3 c) ∉ lP j := fun c j h => by
    rw [hlP] at h
    obtain ⟨b, -, hb⟩ := List.mem_map.1 h
    have hpos : 0 < aU s₀ 2 := by
      rw [haU]
      show 0 < M.ζu (yParam s₀)
      rw [hs₀]
      exact M.ζu_pos 0 (by norm_num)
    rw [hb3] at hb
    exact S.reverseArc_win3Arc_ne_liftArc c hpos b hb.symm
  -- the values of the sides along the arcs
  have hb0s : ∀ c s, b0 c s = lift (S.win c (aL (unitInterval.symm s))) 0 := fun c s => by
    rw [hb0]
    exact S.win3_lift c _ 0
  have hb2s : ∀ c s, b2 c s = lift (S.win c (aR (unitInterval.symm s))) 0 := fun c s => by
    rw [hb2]
    exact S.win3_lift c _ 0
  -- the bands are pairwise disjoint
  have hQQ : Pairwise fun c c' => Disjoint (S.win3 c '' M.X) (S.win3 c' '' M.X) := by
    intro c c' hcc
    rw [Set.disjoint_left]
    rintro q ⟨x, hx, rfl⟩ ⟨x', hx', hxx⟩
    have h1 : S.win c (Diagram.vertProj x) ∈ S.win c '' square :=
      mem_image_of_mem _ (M.vertProj_mem_square hx)
    have h2 : S.win c (Diagram.vertProj x) ∈ S.win c' '' square := by
      rw [← S.vertProj_win3, ← hxx, S.vertProj_win3]
      exact mem_image_of_mem _ (M.vertProj_mem_square hx')
    exact Set.disjoint_left.1 (hS.win_disjoint hcc) h1 h2
  -- a cup and a band meet in the arcs of the smoothing on the circle of the cup
  have hPQ : ∀ j c, cup j ∩ S.win3 c '' M.X =
      ⋃ a ∈ {a | a ∈ lQ c ∧ Surface.reverseArc a ∈ lP j}, range a := by
    intro j c
    ext q
    simp only [mem_inter_iff, mem_iUnion, exists_prop, mem_ofPred_eq]
    constructor
    · rintro ⟨hqc, x, hx, rfl⟩
      have hz : S.win3 c x 2 = x 2 := S.win3_apply_two c x
      have hx0 : x 2 = 0 := le_antisymm (hz ▸ hcup.le j _ hqc) (M.subset x hx).2.2.1
      have hcirc : Diagram.vertProj (S.win3 c x) ∈ S.circle j :=
        (hcup.rim j _ (hz.trans hx0)).1 hqc
      rw [S.vertProj_win3] at hcirc
      rcases M.exists_eq_lift_of_apply_two_eq_zero hx hx0 with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · obtain ⟨jL, hjL⟩ := hS.left_mem c
        rw [vertProj_lift, ← haL] at hcirc
        rw [← haL] at hjL
        have hj : j = jL := hS.eq_of_mem_circle hjL ⟨s, rfl⟩ hcirc
        refine ⟨b0 c, ⟨(hmemQ c _).2 (Or.inl rfl), (hmem0 c j).2 (hj ▸ hjL)⟩,
          unitInterval.symm s, ?_⟩
        rw [hb0s, unitInterval.symm_symm, ← haL, S.win3_lift]
      · obtain ⟨jR, hjR⟩ := hS.right_mem c
        rw [vertProj_lift, ← haR] at hcirc
        rw [← haR] at hjR
        have hj : j = jR := hS.eq_of_mem_circle hjR ⟨s, rfl⟩ hcirc
        refine ⟨b2 c, ⟨(hmemQ c _).2 (Or.inr (Or.inr (Or.inl rfl))), (hmem2 c j).2 (hj ▸ hjR)⟩,
          unitInterval.symm s, ?_⟩
        rw [hb2s, unitInterval.symm_symm, ← haR, S.win3_lift]
    · rintro ⟨a, ⟨ha, harev⟩, s, rfl⟩
      rcases (hmemQ c a).1 ha with rfl | rfl | rfl | rfl
      · have hmem := (hmem0 c j).1 harev
        rw [hb0s]
        refine ⟨(hcup.rim j _ rfl).2 ?_, ?_⟩
        · rw [vertProj_lift]
          exact range_subset_circle hmem ⟨unitInterval.symm s, rfl⟩
        · rw [← S.win3_lift, haL]
          exact mem_image_of_mem _ (M.lift_leftArc_mem _)
      · exact absurd harev (hnot1 c j)
      · have hmem := (hmem2 c j).1 harev
        rw [hb2s]
        refine ⟨(hcup.rim j _ rfl).2 ?_, ?_⟩
        · rw [vertProj_lift]
          exact range_subset_circle hmem ⟨unitInterval.symm s, rfl⟩
        · rw [← S.win3_lift, haR]
          exact mem_image_of_mem _ (M.lift_rightArc_mem _)
      · exact absurd harev (hnot3 c j)
  -- the glued sides of a band are not consecutive
  have hadj : ∀ (c : κ) (a : ℕ) (ha : a < (lQ c).length),
      ¬ ((∃ j, Surface.reverseArc ((lQ c)[a]) ∈ lP j) ∧
        ∃ j, Surface.reverseArc ((lQ c)[(a + 1) % (lQ c).length]'(Nat.mod_lt _ (by omega))) ∈
          lP j) := by
    subst hlQ
    rintro c a ha ⟨⟨j, hj⟩, ⟨j', hj'⟩⟩
    have ha4 : a < 4 := ha
    interval_cases a
    · exact hnot1 c j' hj'
    · exact hnot1 c j hj
    · exact hnot3 c j' hj'
    · exact hnot3 c j hj
  -- the surface is connected
  have hsub : S.edge M ⊆ (⋃ j, cup j) ∪ ⋃ c, S.win3 c '' M.X := edge_subset_surface hcup
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have hconn' : IsConnected ((⋃ j, cup j) ∪ ⋃ c, S.win3 c '' M.X) := by
    refine ⟨⟨x₀, hsub hx₀⟩, isPreconnected_of_forall x₀ ?_⟩
    rintro y (hy | hy)
    · obtain ⟨j, hyj⟩ := mem_iUnion.1 hy
      obtain ⟨p, hp, hpz⟩ := hS.exists_free j
      have hpe : lift p 0 ∈ S.edge M :=
        Or.inl ⟨rfl, by rw [vertProj_lift]; exact ⟨mem_iUnion.2 ⟨j, hp⟩, hpz⟩⟩
      have hpc : lift p 0 ∈ cup j := (hcup.rim j _ rfl).2 (by rw [vertProj_lift]; exact hp)
      refine ⟨cup j ∪ S.edge M, union_subset ?_ hsub, Or.inr hx₀, Or.inl hyj, ?_⟩
      · exact (subset_iUnion cup j).trans subset_union_left
      · exact (IsConnected.union ⟨lift p 0, hpc, hpe⟩
          (isConnected_iff_connectedSpace.2 (hP j).isOfType.connectedSpace) hconn).isPreconnected
    · obtain ⟨c, hyc⟩ := mem_iUnion.1 hy
      have hq : (!₂[0, 0, M.ζo 0] : E3) ∈ strands M.ζo M.ζu :=
        ⟨0, by norm_num, Or.inl rfl⟩
      have h1 : S.win3 c !₂[0, 0, M.ζo 0] ∈ S.win3 c '' M.X :=
        mem_image_of_mem _ (M.strands_subset hq)
      have h2 : S.win3 c !₂[0, 0, M.ζo 0] ∈ S.edge M :=
        Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩)
      refine ⟨S.win3 c '' M.X ∪ S.edge M, union_subset ?_ hsub, Or.inr hx₀, Or.inl hyc, ?_⟩
      · exact (subset_iUnion (fun c => S.win3 c '' M.X) c).trans subset_union_right
      · exact (IsConnected.union ⟨_, h1, h2⟩
          (isConnected_iff_connectedSpace.2 (hQ c).isOfType.connectedSpace) hconn).isPreconnected
  -- the count
  obtain ⟨g, n, htype, hcount⟩ := Surface.exists_isOfType_iUnion_discs cup lP
    (fun c => S.win3 c '' M.X) lQ hP hQ hcup.disjoint hQQ hPQ hadj hconn'
  have hcard : ∀ c, {a | a ∈ lQ c ∧ ∃ j, Surface.reverseArc a ∈ lP j}.ncard = 2 := by
    intro c
    have hset : {a | a ∈ lQ c ∧ ∃ j, Surface.reverseArc a ∈ lP j} = {b0 c, b2 c} := by
      ext a
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨ha, j, hj⟩
        rcases (hmemQ c a).1 ha with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hj (hnot1 c j)
        · exact Or.inr rfl
        · exact absurd hj (hnot3 c j)
      · rintro (rfl | rfl)
        · obtain ⟨jL, hjL⟩ := hS.left_mem c
          rw [← haL] at hjL
          exact ⟨(hmemQ c _).2 (Or.inl rfl), jL, (hmem0 c jL).2 hjL⟩
        · obtain ⟨jR, hjR⟩ := hS.right_mem c
          rw [← haR] at hjR
          exact ⟨(hmemQ c _).2 (Or.inr (Or.inr (Or.inl rfl))), jR, (hmem2 c jR).2 hjR⟩
    have hne : b0 c ≠ b2 c := by
      have hnd := (hQ c).isClosedChain.nodup
      rw [hlQ] at hnd
      intro h
      simp [h] at hnd
    rw [hset]
    exact Set.ncard_pair hne
  have hsum : (∑ c, {a | a ∈ lQ c ∧ ∃ j, Surface.reverseArc a ∈ lP j}.ncard) =
      2 * Fintype.card κ := by
    simp only [hcard, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  rw [hsum] at hcount
  -- there is one boundary circle: the points which are not planar are the points of the knot
  have hn : n = 1 := by
    obtain ⟨D, Pt, hD, hdisj, hDP, -, ⟨e⟩⟩ := htype
    have hM : ∀ x : Surface.standard g, Surface.IsPlanarAt x := fun x =>
      Surface.StandardModel.exists_chart g x
    rw [← Surface.card_connectedComponents_not_isPlanarAt_of_homeomorph
      (M := Surface.standard g) D (Pt : Set (Surface.standard g)) hM
      (fun j => (hD j).continuous) (fun j => (hD j).injective) hdisj Pt.finite_toSet hDP e]
    refine Surface.card_connectedComponents_not_isPlanarAt_eq_one hconn hsub fun s => ⟨?_, ?_⟩
    · intro hs
      by_contra hz
      exact hs (hS.isSurfaceAt_surface hcup s.2 hz).isPlanarAt
    · intro hz
      exact (hS.isSurfaceWithEdgeAt_surface hcup hz).not_isPlanarAt hz
  subst hn
  exact ⟨g, htype, by omega⟩

end SeifertPicture

end Knot.SeifertAlgorithm
