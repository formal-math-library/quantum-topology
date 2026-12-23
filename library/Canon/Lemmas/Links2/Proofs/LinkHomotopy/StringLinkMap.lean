/-
Configurations of strands in the cylinder and the official string link maps.
-/
import Canon.Lemmas.LinkHomotopy.Extension
import Canon.Lemmas.LinkHomotopy.Inverse
import Canon.Lemmas.LinkHomotopy.Markov.Squeeze
import Canon.Lemmas.LinkHomotopy.Parallel.StrandChart
import Canon.Published2.StringLinkMap.Insertion

/-!
# Configurations of strands are string link maps

The proofs on link homotopy work with configurations of strands in the cylinder, over any points of
the plane.  They are the official string link maps, with the same strands.  Link homotopy, the
mirror image, the choice of some of the strands, the complement, the configuration of moving points
and the class that arises when a strand is put in agree.

## Main results

* `equiv`: the bijection; `homotopic_iff`, `configSetoid_eq_comap`: link homotopy.
* `equiv_reflect`, `equiv_restrict`, `free_eq_complement`: the operations.
* `existsUnique_ofLoop`: a configuration given by moving points is that of exactly one loop.
* `equiv_loopConfig`, `classEquiv_loopConfigClass`: one moving strand.
* `classEquiv_insertClass`: one more strand.
* `linkHomotopy_restrict_iff`: link homotopy of all strands but one.
-/

open Set Function
open LinkHomotopy
open scoped unitInterval
open DiscStringLink (openDisc centres)

noncomputable section

namespace Published2.Links.StringLinkMap

variable {n m : ℕ}

/-- The configurations of strands of the proofs are the official string link maps over the same
points: the strands are the same. -/
def equiv (p : Fin n → ℂ) : Config p ≃ Published2.StringLinkMap p where
  toFun c :=
    { strand := c.path
      norm_le := fun i t => mem_closedBall_zero_iff.1 (c.mem i t).1
      height_mem := c.height_mem
      disjoint := fun i j hij => disjoint_left.2 <| by
        rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
        exact c.path_ne i j hij s t ht.symm }
  invFun γ := ⟨γ.strand, γ.strand_mem_cylinder, γ.height_mem, fun _ _ hij => γ.strand_ne hij⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {p : Fin n → ℂ}

/-- The bijection keeps the strands, and it is the only one that does. -/
theorem existsUnique_equiv (p : Fin n → ℂ) :
    ∃! e : Config p ≃ Published2.StringLinkMap p, ∀ c i t, (e c).strand i t = c.path i t := by
  refine ⟨equiv p, fun _ _ _ => rfl, fun e he => Equiv.ext fun c => (equiv p).symm.injective ?_⟩
  exact Config.ext fun i t => he c i t

/-- Link homotopy means the same for configurations of strands and for string link maps. -/
theorem homotopic_iff (c d : Config p) :
    c.Homotopic d ↔ Published2.StringLinkMap.linkHomotopy p (equiv p c) (equiv p d) :=
  Iff.rfl

/-- The equivalence relation of link homotopy on the configurations over points of the open disc is
the official one, read for their strands. -/
theorem configSetoid_eq_comap (p : Fin n ↪ openDisc) : configSetoid p =
    (Published2.StringLinkMap.linkHomotopy (centres p)).comap (equiv (centres p)) :=
  rfl

/-- The reflection of a configuration is the official mirror image. -/
theorem equiv_reflect (c : Config p) : equiv p c.reflect = (equiv p c).reflect :=
  (equiv p).symm.injective (Config.ext fun _ _ => rfl)

/-- The string link that arises when a smooth string link is turned upside down has the strands of
the official mirror image. -/
theorem equiv_ofDisc_reverse {p : Fin n ↪ openDisc} (γ : DiscStringLink p) :
    equiv (centres p) (Config.ofDisc (reverse γ)) =
      (equiv (centres p) (Config.ofDisc γ)).reflect := by
  rw [Config.ofDisc_reverse, equiv_reflect]

/-- If a string link map runs along given curves, then its official mirror image runs along the
reflected curves. -/
theorem reflect_strand_eq_reflectLink (γ : Published2.StringLinkMap p) {L : Fin n → ℝ → ℂ × ℝ}
    (h : ∀ i (t : I), γ.strand i t = L i t) (i : Fin n) (t : I) :
    γ.reflect.strand i t = reflectLink L i t := by
  have e := h i (unitInterval.symm t)
  rw [unitInterval.coe_symm_eq] at e
  show ((γ.strand i (unitInterval.symm t)).1, 1 - (γ.strand i (unitInterval.symm t)).2) = _
  rw [e]
  rfl

/-- The configuration of some of the strands is the official choice of these strands. -/
theorem equiv_restrict (c : Config p) (f : Fin m ↪ Fin n) :
    equiv (fun i => p (f i)) (c.restrict f f.injective) = (equiv p c).restrict f :=
  rfl

/-- The points of the cylinder off the strands are the official complement. -/
theorem free_eq_complement (c : Config p) : c.free = (equiv p c).complement := by
  ext x
  refine and_congr_right fun _ => ?_
  rw [mem_iUnion, not_exists]
  exact forall_congr' fun j => not_exists.symm

/-! ### Moving points -/

/-- The place of the `i`-th point of a loop of configurations of points of the disc. -/
def place {q : TopCat.configurationSpace (Fin n) (Metric.closedBall (0 : ℂ) 1)} (l : Path q q)
    (i : Fin n) : C(I, ℂ) :=
  ⟨fun t => (l t).1 i, continuous_subtype_val.comp ((continuous_apply i).comp
    (continuous_induced_dom.comp l.continuous))⟩

/-- The official braid of a loop of configurations of points is the configuration whose strands are
given by the moving points. -/
theorem equiv_ofPlanar_place {q : TopCat.configurationSpace (Fin n) (Metric.closedBall (0 : ℂ) 1)}
    (l : Path q q) :
    equiv _ (Config.ofPlanar (p := fun i => (q.1 i : ℂ)) (place l) (fun i => by simp [place])
      (fun i => by simp [place]) (fun i t => ((l t).1 i).2)
      fun i j hij t h => hij ((l t).2 (Subtype.ext h))) = Published2.StringLinkMap.ofLoop l :=
  rfl

/-- Every configuration given by moving points of the disc is the official braid of a loop of
configurations of points, and of only one. -/
theorem existsUnique_ofLoop (x : Fin n → C(I, ℂ)) (h0 : ∀ i, x i 0 = p i) (h1 : ∀ i, x i 1 = p i)
    (hm : ∀ i t, x i t ∈ Metric.closedBall (0 : ℂ) 1) (hne : ∀ i j, i ≠ j → ∀ t, x i t ≠ x j t) :
    ∃ q : TopCat.configurationSpace (Fin n) (Metric.closedBall (0 : ℂ) 1),
      (∀ i, (q.1 i : ℂ) = p i) ∧ ∃! l : Path q q, ∀ i t,
        (Published2.StringLinkMap.ofLoop l).strand i t =
          (Config.ofPlanar x h0 h1 hm hne).path i t := by
  let c (t : I) : TopCat.configurationSpace (Fin n) (Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun i => ⟨x i t, hm i t⟩, fun i j h => by
      by_contra hij
      exact hne i j hij t (congrArg Subtype.val h)⟩
  have hc : Continuous c := continuous_induced_rng.2 <| continuous_pi fun i =>
    (x i).continuous.subtype_mk _
  refine ⟨c 0, h0, ⟨⟨c, hc⟩, rfl, Subtype.ext (funext fun i => Subtype.ext ?_)⟩, fun _ _ => rfl,
    fun l hl => Path.ext (funext fun t => Subtype.ext (funext fun i => Subtype.ext ?_))⟩
  · exact (h1 i).trans (h0 i).symm
  · exact congrArg Prod.fst (hl i t)

/-- Points of the open disc as a configuration of points of the closed disc. -/
def points (p : Fin n ↪ openDisc) :
    TopCat.configurationSpace (Fin n) (Metric.closedBall (0 : ℂ) 1) :=
  ⟨fun i => ⟨centres p i, Metric.ball_subset_closedBall (p i).2⟩, fun _ _ h =>
    centres_injective p (congrArg Subtype.val h :)⟩

/-- The loop of configurations in which only the `k`-th point moves. -/
def moveOne {p : Fin n ↪ openDisc} (k : Fin n) (l : Path (centres p k) (centres p k))
    (hl : ∀ t, l t ∈ otherFree p k) : Path (points p) (points p) where
  toFun t := ⟨fun i => ⟨((loopConfig k l hl).path i t).1, ((loopConfig k l hl).mem i t).1⟩,
    fun i j h => by
      by_contra hij
      refine (loopConfig k l hl).path_ne i j hij t t (Prod.ext (congrArg Subtype.val h) rfl)⟩
  continuous_toFun := continuous_induced_rng.2 <| continuous_pi fun i =>
    (continuous_fst.comp ((loopConfig k l hl).path i).continuous).subtype_mk _
  source' := Subtype.ext (funext fun i => Subtype.ext (by simp [points]))
  target' := Subtype.ext (funext fun i => Subtype.ext (by simp [points]))

/-- There is exactly one loop of configurations in which the `k`-th point runs along a given loop
off the other points, which rest.  Its official braid is the configuration in which the `k`-th
strand follows the loop and the others are vertical. -/
theorem equiv_loopConfig {p : Fin n ↪ openDisc} (k : Fin n) (l : Path (centres p k) (centres p k))
    (hl : ∀ t, l t ∈ otherFree p k) :
    equiv (centres p) (loopConfig k l hl) = Published2.StringLinkMap.ofLoop (moveOne k l hl) ∧
      ∀ L : Path (points p) (points p), L = moveOne k l hl ↔
        ∀ i t, ((L t).1 i : ℂ) = if i = k then l t else centres p i := by
  refine ⟨rfl, fun L => ?_⟩
  have h : ∀ i t, ((moveOne k l hl t).1 i : ℂ) = if i = k then l t else centres p i := fun i t => by
    show ((loopConfig k l hl).path i t).1 = _
    split_ifs with hi
    · subst hi
      rw [loopConfig_path_self]
    · rw [loopConfig_path_of_ne l hl hi]
  refine ⟨fun e => e ▸ h, fun e => Path.ext (funext fun t => Subtype.ext (funext fun i =>
    Subtype.ext ((e i t).trans (h i t).symm)))⟩

/-! ### One more strand -/

/-- A path in the cylinder off the strands can be pushed off the two ends of the cylinder. -/
theorem exists_homotopicIn_height {D : Config p} {z : ℂ} {R : Path ((z, 0) : ℂ × ℝ) (z, 1)}
    (hR : ∀ t, R t ∈ D.free) :
    ∃ R' : Path ((z, 0) : ℂ × ℝ) (z, 1), R.HomotopicIn D.free R' ∧
      ∀ t, t ≠ 0 → t ≠ 1 → (R' t).2 ∈ Ioo (0 : ℝ) 1 := by
  have hd : Disjoint (range R) (⋃ i, range (D.path i)) := disjoint_left.2 <| by
    rintro _ ⟨t, rfl⟩ ht
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 ht
    exact (hR t).2 j s hs
  obtain ⟨δ, hδ, hd⟩ := hd.exists_thickenings (isCompact_range R.continuous)
    (isCompact_iUnion fun i => isCompact_range (D.path i).continuous).isClosed
  obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min hδ one_pos)
  obtain ⟨hεδ, hε1⟩ := lt_min_iff.1 hε'
  -- the height of a point moves towards the parameter by at most `ε`
  let S (w : I × I) : ℂ × ℝ := ((R w.2).1, (R w.2).2 + w.1 * ε * (w.2 - (R w.2).2))
  have hS (w : I × I) : S w ∈ D.free := by
    obtain ⟨⟨hm, hh⟩, -⟩ := hR w.2
    have h0 : 0 ≤ w.1 * ε := mul_nonneg w.1.2.1 hε.le
    have h1 : w.1 * ε ≤ ε := mul_le_of_le_one_left hε.le w.1.2.2
    refine ⟨⟨hm, ?_, ?_⟩, fun j t h => disjoint_left.1 hd (Metric.mem_thickening_iff.2
      ⟨R w.2, ⟨w.2, rfl⟩, ?_⟩) (Metric.self_subset_thickening hδ _
        (mem_iUnion.2 ⟨j, t, h⟩))⟩
    · show 0 ≤ (R w.2).2 + w.1 * ε * (w.2 - (R w.2).2)
      nlinarith [hh.1, w.2.2.1]
    · show (R w.2).2 + w.1 * ε * (w.2 - (R w.2).2) ≤ 1
      nlinarith [hh.2, w.2.2.2]
    · have h2 : |(w.2 : ℝ) - (R w.2).2| ≤ 1 :=
        abs_le.2 ⟨by linarith [hh.2, w.2.2.1], by linarith [hh.1, w.2.2.2]⟩
      rw [Prod.dist_eq, max_lt_iff, dist_self, Real.dist_eq, add_sub_cancel_left, abs_mul,
        abs_of_nonneg h0]
      exact ⟨hδ, by nlinarith [abs_nonneg ((w.2 : ℝ) - (R w.2).2)]⟩
  have hc : Continuous S := by fun_prop
  refine ⟨⟨⟨fun t => S (1, t), by fun_prop⟩, by simp [S], by simp [S]⟩, .of_homotopy
    { toFun := S
      map_zero_left := fun t => by simp [S]
      map_one_left := fun t => rfl
      prop' := by
        rintro t _ (rfl | rfl)
        · simp [S]
        · simp [S] } hS, fun t h0 h1 => ?_⟩
  obtain ⟨-, hh⟩ := (hR t).1
  have h0' : 0 < (t : ℝ) := unitInterval.pos_iff_ne_zero.2 h0
  have h1' : (t : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 h1
  show (R t).2 + 1 * ε * (t - (R t).2) ∈ Ioo (0 : ℝ) 1
  constructor <;> nlinarith [hh.1, hh.2]

/-- The classes of configurations are the official classes of string link maps up to link
homotopy. -/
def classEquiv (p : Fin n ↪ openDisc) :
    ConfigClass p ≃ Quotient (Published2.StringLinkMap.linkHomotopy (centres p)) :=
  Quotient.congr (equiv (centres p)) fun _ _ => Iff.rfl

/-- The class of a configuration goes to the class of the same strands. -/
theorem classEquiv_mk {p : Fin n ↪ openDisc} (c : Config (centres p)) :
    classEquiv p (ConfigClass.mk c) = Quotient.mk _ (equiv (centres p) c) :=
  rfl

/-- The class of the configuration in which one strand follows a loop is the class of the official
braid of the loop of configurations in which one point moves. -/
theorem classEquiv_loopConfigClass {p : Fin n ↪ openDisc} (k : Fin n)
    (l : Path (centres p k) (centres p k)) (hl : ∀ t, l t ∈ otherFree p k) :
    classEquiv p (loopConfigClass k l hl) =
      Quotient.mk _ (Published2.StringLinkMap.ofLoop (moveOne k l hl)) :=
  rfl

/-- The class of a configuration with one more strand, which runs anywhere off the others, is the
official one. -/
theorem classEquiv_insertClass {p : Fin (n + 1) ↪ openDisc} {i : Fin (n + 1)}
    (R : Path ((centres p i, 0) : ℂ × ℝ) (centres p i, 1))
    (D : Config (centres (i.succAboveEmb.trans p))) (hR : ∀ t, R t ∈ D.free) :
    classEquiv p (Config.insertClass R D hR) =
      Published2.StringLinkMap.insertClass i (equiv _ D) R (free_eq_complement D ▸ hR) := by
  obtain ⟨R', h, hh⟩ := exists_homotopicIn_height hR
  obtain ⟨F, hF⟩ := h.exists_homotopy
  rw [Config.insertClass_congr h, ← Config.mk_eq_insertClass (Config.insertFree R' D h.mem_right hh)
    (fun t => by rw [Config.insertFree_path_self]) (fun j t => by rw [Config.insertFree_path]; rfl)]
  have key := Published2.StringLinkMap.linkHomotopic_insertNth i
    (equiv (fun j => centres p (i.succAbove j)) D) F fun w => free_eq_complement D ▸ hF w
  exact (Published2.StringLinkMap.mk_eq_insertClass_iff i _ R _).2 key.symm

/-! ### Link homotopies of the other strands -/

/-- The strands of a configuration other than the `k`-th are officially link-homotopic to given
strands exactly when a link homotopy of the other strands leads to them. -/
theorem linkHomotopy_restrict_iff {p : Fin (n + 1) → ℂ} (c : Config p) (k : Fin (n + 1))
    (δ : Published2.StringLinkMap fun j => p (k.succAbove j)) :
    Published2.StringLinkMap.linkHomotopy _ ((equiv p c).restrict k.succAboveEmb) δ ↔
      ∃ H, OtherHomotopy c k H ∧ ∀ j s, H (k.succAbove j) (1, s) = δ.strand j s := by
  obtain ⟨d, rfl⟩ := (equiv fun j => p (k.succAbove j)).surjective δ
  have hne := Fin.succAbove_ne k
  constructor
  · intro h
    obtain ⟨C, hC, h0, h1⟩ := Config.Homotopic.exists_family
      (c := c.restrict k.succAbove Fin.succAbove_right_injective) (c' := d) h
    let H : Fin (n + 1) → C(I × I, ℂ × ℝ) := k.insertNth (α := fun _ => C(I × I, ℂ × ℝ))
      (ContinuousMap.const _ 0) fun j => ⟨fun z => (C z.1).path j z.2, hC j⟩
    have hH : ∀ j z, H (k.succAbove j) z = (C z.1).path j z.2 := fun j z => by
      rw [show H (k.succAbove j) = _ from Fin.insertNth_apply_succAbove ..]
      rfl
    refine ⟨H, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun j s => by rw [hH, h1]; rfl⟩
    · intro i hi s
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      rw [hH, h0]
      rfl
    · intro i hi t
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      rw [hH, Path.source]
    · intro i hi t
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      rw [hH, Path.target]
    · intro i hi z
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      rw [hH]
      exact (C z.1).mem j z.2
    · intro i hi t s h0 h1
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      rw [hH]
      exact (C t).height_mem j s h0 h1
    · intro i i' hi hi' hii t s s'
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hi'
      rw [hH, hH]
      exact (C t).path_ne j j' (fun e => hii (congrArg _ e)) s s'
  · rintro ⟨H, hH, h1⟩
    let C (t : I) : Config fun j => p (k.succAbove j) :=
      { path := fun j => ⟨⟨fun s => H (k.succAbove j) (t, s), by fun_prop⟩,
          hH.source _ (hne j) t, hH.target _ (hne j) t⟩
        mem := fun j s => hH.mem _ (hne j) (t, s)
        height_mem := fun j s => hH.height_mem _ (hne j) t s
        path_ne := fun i j hij => hH.ne _ _ (hne i) (hne j)
          (Fin.succAbove_right_injective.ne hij) t }
    have e0 : C 0 = c.restrict k.succAbove Fin.succAbove_right_injective :=
      Config.ext fun j s => hH.start _ (hne j) s
    have e1 : C 1 = d := Config.ext fun j s => h1 j s
    have := Config.homotopic_of_family C fun j => (H (k.succAbove j)).continuous
    rw [e0, e1] at this
    exact this

end Published2.Links.StringLinkMap
