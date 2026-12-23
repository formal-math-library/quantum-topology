/-
Loops of a space covered by simply connected sets with frames.
-/
import Canon.Lemmas.FundamentalGroup.OpenCover
import Canon.Lemmas.FundamentalGroup.PathClassCancel
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Subpath
import Mathlib.Topology.UnitInterval

/-!
# Covers by simply connected sets with frames

A frame of a family of subsets gives a class of paths from the base point to each point of each
subset, carried to one another by the paths within the subset.  Where two subsets overlap their
frames differ by a loop, and a path in the union of open members has, between frames at its ends,
a class in any subgroup containing these loops.

* `FramedCover.between`: the loop out along one class of paths and back along another.
* `FramedCover.IsFrame`, `FramedCover.exists_isFrame`: frames, and their existence for simply
  connected sets.
* `FramedCover.IsFrame.between_mem`: paths in the union; `FramedCover.eq_top_of_pieces` needs no
  frames, only that the loops within each set are known.
* `FramedCover.between_subpath_eq_prod`: the class of a path cut at given times.
* `StarConvex.isSimplyConnected_preimage`: star-convex sets are simply connected.
-/

open Set unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace FramedCover

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ a b c : X}

/-- The loop out along the first class and back along the second. -/
noncomputable def between (A B : Quotient x₀ a) : FundamentalGroup X x₀ :=
  FundamentalGroup.fromPath (A.trans B.symm)

/-- The loop between a frame and itself is trivial. -/
@[simp]
theorem between_self (A : Quotient x₀ a) : between A A = 1 :=
  Path.Homotopic.Quotient.trans_symm A

/-- The reverse of a composite of classes. -/
theorem symm_trans_eq (p : Quotient a b) (q : Quotient b c) :
    (p.trans q).symm = q.symm.trans p.symm := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    Path.trans_symm]

/-- The reverse of a reverse. -/
theorem symm_symm_eq (p : Quotient a b) : p.symm.symm = p := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  simp only [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]

/-- The loops between three frames multiply. -/
theorem between_mul (A B C : Quotient x₀ a) : between B C * between A B = between A C := by
  simp only [between, FundamentalGroup.fromPath, FundamentalGroup.fromArrow,
    FundamentalGroup.mul_def]
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans_trans]

/-- The loop between two frames is inverse to the one in the other order. -/
theorem inv_between (A B : Quotient x₀ a) : (between A B)⁻¹ = between B A :=
  inv_eq_of_mul_eq_one_right (by rw [between_mul, between_self])

/-- A common continuation does not change the loop. -/
@[simp]
theorem between_trans (A B : Quotient x₀ a) (p : Quotient a b) :
    between (A.trans p) (B.trans p) = between A B := by
  simp only [between]
  rw [symm_trans_eq, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm_trans]

/-- A class moved to the other side. -/
theorem between_trans_left (A : Quotient x₀ a) (p : Quotient a b) (B : Quotient x₀ b) :
    between (A.trans p) B = between A (B.trans p.symm) := by
  rw [← between_trans A (B.trans p.symm) p, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

/-- The loop tells the first class from the second. -/
theorem toPath_between_trans (A B : Quotient x₀ a) :
    (FundamentalGroup.toPath (between A B)).trans B = A := by
  show (A.trans B.symm).trans B = A
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

/-- A loop put before the first class. -/
theorem between_toPath_trans (g : FundamentalGroup X x₀) (A B : Quotient x₀ a) :
    between ((FundamentalGroup.toPath g).trans A) B = between A B * g := by
  simp only [between, FundamentalGroup.fromPath, FundamentalGroup.fromArrow,
    FundamentalGroup.toPath, FundamentalGroup.toArrow, FundamentalGroup.mul_def,
    Path.Homotopic.Quotient.trans_assoc]

/-- A loop put before the second class. -/
theorem between_toPath_trans_right (g : FundamentalGroup X x₀) (A B : Quotient x₀ a) :
    between A ((FundamentalGroup.toPath g).trans B) = g⁻¹ * between A B := by
  rw [← inv_between, between_toPath_trans, mul_inv_rev, inv_between]

/-- A continuous map carries the loop to the loop of the images. -/
theorem map_between (f : C(X, Y)) (A B : Quotient x₀ a) :
    FundamentalGroup.map f x₀ (between A B) = between (A.map f) (B.map f) := by
  induction A using Path.Homotopic.Quotient.ind with | mk A => ?_
  induction B using Path.Homotopic.Quotient.ind with | mk B => ?_
  simp only [between, FundamentalGroup.fromPath, FundamentalGroup.fromArrow,
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
  exact congrArg mk ((Path.map_trans A B.symm f.continuous).trans rfl)

/-- The class of a path cut at given times, between classes at the cuts. -/
theorem between_subpath_eq_prod (γ : Path a b) (t : ℕ → I) (C : ∀ k, Quotient x₀ (γ (t k)))
    (m : ℕ) :
    between ((C 0).trans (mk (γ.subpath (t 0) (t m)))) (C m) =
      ((List.range m).map fun k =>
        between ((C k).trans (mk (γ.subpath (t k) (t (k + 1))))) (C (k + 1))).reverse.prod := by
  induction m with
  | zero =>
    rw [Path.subpath_self, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
      between_self]
    rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.reverse_append, List.map_singleton,
      List.reverse_singleton, List.singleton_append, List.prod_cons, ← ih,
      ← between_trans ((C 0).trans (mk (γ.subpath (t 0) (t m)))) (C m)
        (mk (γ.subpath (t m) (t (m + 1)))),
      between_mul, Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.subpathTransSubpath γ _ _ _⟩]

variable {ι : Type*} {W : ι → Set X}

/-- The classes are carried to one another by the paths within each set. -/
def IsFrame (W : ι → Set X) (L : ∀ i x, x ∈ W i → Quotient x₀ x) : Prop :=
  ∀ i a b (ha : a ∈ W i) (hb : b ∈ W i) (p : Path a b), range p ⊆ W i →
    (L i a ha).trans (mk p) = L i b hb

/-- Paths in a simply connected set with the same ends have one class. -/
theorem mk_eq_of_range_subset {s : Set X} (hs : IsSimplyConnected s) {p q : Path a b}
    (hp : range p ⊆ s) (hq : range q ⊆ s) : mk p = mk q :=
  Path.Homotopic.Quotient.eq.2 (Path.Homotopic.of_forall_mem_of_isSimplyConnected hs p q
    (fun t => hp ⟨t, rfl⟩) fun t => hq ⟨t, rfl⟩)

/-- Simply connected sets have frames with given values at given points. -/
theorem exists_isFrame (hW : ∀ i, IsSimplyConnected (W i)) (c : ι → X) (hc : ∀ i, c i ∈ W i)
    (P : ∀ i, Quotient x₀ (c i)) :
    ∃ L : ∀ i x, x ∈ W i → Quotient x₀ x, IsFrame W L ∧ ∀ i, L i (c i) (hc i) = P i := by
  have hj : ∀ i x, x ∈ W i → JoinedIn (W i) (c i) x := fun i x hx =>
    (hW i).isPathConnected.joinedIn _ (hc i) _ hx
  refine ⟨fun i x hx => (P i).trans (mk (hj i x hx).somePath), fun i a b ha hb p hp => ?_,
    fun i => ?_⟩
  · rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans,
      mk_eq_of_range_subset (hW i) (p := (hj i a ha).somePath.trans p)
        (by rw [Path.trans_range]
            exact union_subset (range_subset_iff.2 (hj i a ha).somePath_mem) hp)
        (range_subset_iff.2 (hj i b hb).somePath_mem)]
  · show (P i).trans (mk _) = P i
    rw [mk_eq_of_range_subset (hW i) (q := Path.refl (c i))
        (range_subset_iff.2 (hj i _ (hc i)).somePath_mem) (by simpa using hc i),
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]

variable {L : ∀ i x, x ∈ W i → Quotient x₀ x}

/-- Classes of paths to the points of open sets, and a subgroup which contains the loops at the
overlaps and the loops closed up from paths within one set: it contains the loop closed up from
every path in the union. -/
theorem between_mem_of_pieces (hWo : ∀ i, IsOpen (W i))
    (H : Subgroup (FundamentalGroup X x₀))
    (hP : ∀ i a b (ha : a ∈ W i) (hb : b ∈ W i) (p : Path a b), range p ⊆ W i →
      between ((L i a ha).trans (mk p)) (L i b hb) ∈ H)
    (hH : ∀ i j x (hi : x ∈ W i) (hj : x ∈ W j), between (L i x hi) (L j x hj) ∈ H)
    (γ : Path a b) (hγ : ∀ t, ∃ i, γ t ∈ W i) {i j : ι} (ha : a ∈ W i) (hb : b ∈ W j) :
    between ((L i a ha).trans (mk γ)) (L j b hb) ∈ H := by
  -- the statement for an arbitrary path
  let good : ∀ {a b : X}, Path a b → Prop := fun {a b} γ =>
    ∀ i j (ha : a ∈ W i) (hb : b ∈ W j), between ((L i a ha).trans (mk γ)) (L j b hb) ∈ H
  have piece : ∀ {a b : X} (γ : Path a b) k, range γ ⊆ W k → good γ :=
      fun {a b} γ k hk i j ha hb => by
    have hak : a ∈ W k := hk ⟨0, γ.source⟩
    have hbk : b ∈ W k := hk ⟨1, γ.target⟩
    have := H.mul_mem (H.mul_mem (hH k j b hbk hb) (hP k a b hak hbk γ hk)) (hH i k a ha hak)
    rwa [← between_trans (L i a ha) (L k a hak) (mk γ), mul_assoc, between_mul, between_mul]
      at this
  have comp : ∀ {a b c : X} (γ : Path a b) (δ : Path b c) k, b ∈ W k → good γ → good δ →
      good (γ.trans δ) := fun {a b c} γ δ k hbk hγ hδ i j ha hc => by
    have := H.mul_mem (hδ k j hbk hc) (hγ i k ha hbk)
    rwa [← between_trans ((L i a ha).trans (mk γ)) (L k b hbk) (mk δ), between_mul,
      Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans] at this
  obtain ⟨τ, hτ0, hmono, ⟨n, hn⟩, hτ⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun k => γ ⁻¹' W k)
      (fun k => (hWo k).preimage γ.continuous) (fun s _ => mem_iUnion.2 (hγ s))
  have hsub : ∀ m, ∃ k, range (γ.subpath (τ m) (τ (m + 1))) ⊆ W k := fun m => by
    obtain ⟨k, hk⟩ := hτ m
    exact ⟨k, by rw [Path.range_subpath_of_le _ _ _ (hmono m.le_succ)]; exact image_subset_iff.2 hk⟩
  have key : ∀ m, good (γ.subpath (τ 0) (τ m)) := by
    intro m
    induction m with
    | zero =>
      obtain ⟨k, hk⟩ := hτ 0
      rw [Path.subpath_self]
      exact piece _ k (by simpa using hk ⟨le_rfl, hmono (Nat.zero_le 1)⟩)
    | succ m ih =>
      obtain ⟨k, hk⟩ := hsub m
      intro i j hi hj
      have := comp _ _ k (hk ⟨0, (γ.subpath (τ m) (τ (m + 1))).source⟩) ih (piece _ k hk) i j hi hj
      rwa [Path.Homotopic.Quotient.eq.2
        ⟨Path.Homotopy.subpathTransSubpath γ (τ 0) (τ m) (τ (m + 1))⟩] at this
  have hfin := key n
  rw [hτ0, hn n le_rfl, Path.subpath_zero_one] at hfin
  have hcast : ∀ {a' b' : X} (ha' : a' = a) (hb' : b' = b), good (γ.cast ha' hb') → good γ := by
    rintro _ _ rfl rfl h
    exact h
  exact hcast _ _ hfin i j ha hb

/-- A path in the union of open sets has, between frames at its ends, a class in any subgroup
which contains the loops at the overlaps. -/
theorem IsFrame.between_mem (hL : IsFrame W L) (hWo : ∀ i, IsOpen (W i))
    (H : Subgroup (FundamentalGroup X x₀))
    (hH : ∀ i j x (hi : x ∈ W i) (hj : x ∈ W j), between (L i x hi) (L j x hj) ∈ H)
    (γ : Path a b) (hγ : ∀ t, ∃ i, γ t ∈ W i) {i j : ι} (ha : a ∈ W i) (hb : b ∈ W j) :
    between ((L i a ha).trans (mk γ)) (L j b hb) ∈ H :=
  between_mem_of_pieces hWo H (fun i a b ha hb p hp => by
    rw [hL i a b ha hb p hp, between_self]
    exact H.one_mem) hH γ hγ ha hb

/-- Open sets covering the space with classes of paths to their points: a subgroup containing the
loops at the overlaps and those closed up from paths within one set is the whole fundamental
group. -/
theorem eq_top_of_pieces (hWo : ∀ i, IsOpen (W i)) (hcov : ∀ x, ∃ i, x ∈ W i)
    (H : Subgroup (FundamentalGroup X x₀))
    (hP : ∀ i a b (ha : a ∈ W i) (hb : b ∈ W i) (p : Path a b), range p ⊆ W i →
      between ((L i a ha).trans (mk p)) (L i b hb) ∈ H)
    (hH : ∀ i j x (hi : x ∈ W i) (hj : x ∈ W j), between (L i x hi) (L j x hj) ∈ H) : H = ⊤ := by
  obtain ⟨i, hi⟩ := hcov x₀
  set l : FundamentalGroup X x₀ := FundamentalGroup.fromPath (L i x₀ hi) with hl
  have h : ∀ g : FundamentalGroup X x₀, l⁻¹ * g * l ∈ H := fun g => by
    induction g using Path.Homotopic.Quotient.ind with | mk γ => ?_
    have := between_mem_of_pieces hWo H hP hH γ (fun t => hcov _) hi hi
    rw [show between ((L i x₀ hi).trans (mk γ)) (L i x₀ hi) =
      l⁻¹ * FundamentalGroup.fromPath (mk γ) * l from ?_] at this
    · exact this
    · simp only [between, hl, FundamentalGroup.fromPath, FundamentalGroup.fromArrow,
        FundamentalGroup.mul_def, FundamentalGroup.inv_def, Path.Homotopic.Quotient.trans_assoc]
  refine eq_top_iff.2 fun g _ => ?_
  have := h (l * g * l⁻¹)
  rwa [show l⁻¹ * (l * g * l⁻¹) * l = g by
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right]] at this

/-- Open sets covering the space with frames: a subgroup containing the loops at the overlaps is
the whole fundamental group. -/
theorem IsFrame.eq_top (hL : IsFrame W L) (hWo : ∀ i, IsOpen (W i)) (hcov : ∀ x, ∃ i, x ∈ W i)
    (H : Subgroup (FundamentalGroup X x₀))
    (hH : ∀ i j x (hi : x ∈ W i) (hj : x ∈ W j), between (L i x hi) (L j x hj) ∈ H) : H = ⊤ :=
  eq_top_of_pieces hWo hcov H (fun i a b ha hb p hp => by
    rw [hL i a b ha hb p hp, between_self]
    exact H.one_mem) hH

end FramedCover

/-- A star-convex set in the range of an embedding has a simply connected preimage. -/
theorem StarConvex.isSimplyConnected_preimage {X E : Type*} [TopologicalSpace X] [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {e : X → E}
    (he : Topology.IsEmbedding e) {S : Set E} {c : E} (hS : StarConvex ℝ c S) (hc : c ∈ S)
    (hsub : S ⊆ range e) : IsSimplyConnected (e ⁻¹' S) := by
  rw [← he.isSimplyConnected_image, image_preimage_eq_of_subset hsub]
  have := hS.contractibleSpace ⟨c, hc⟩
  exact inferInstanceAs (SimplyConnectedSpace S)
