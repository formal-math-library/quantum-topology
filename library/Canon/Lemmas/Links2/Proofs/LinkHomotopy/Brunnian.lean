/-
Brunnian classes of configurations of strands and the official Brunnian braids.
-/
import Canon.Lemmas.LinkHomotopy.Decide.Generation
import Canon.Lemmas.LinkHomotopy.Decide.Standard
import Canon.Lemmas.Links2.Proofs.LinkHomotopy.BraidClass
import Canon.Published2.PureBraid.Brunnian

/-!
# Brunnian classes and Brunnian braids

A class of configurations of strands up to link homotopy is Brunnian in the sense of the proofs when
it dies under the deletion of every strand.  These are exactly the classes of the official Brunnian
braids.
-/

open Set Function MulOpposite
open scoped unitInterval
open DiscStringLink (openDisc centres)
open LinkHomotopy

noncomputable section

namespace Published2.Links.BraidClass

open EraseStrand
open _root_.Published2.Links.StringLinkMap
open Published2.PureBraid (brunnian pullOut)

variable {n m : ℕ}

/-! ### Pulling out a strand -/

/-- A loop that is null-homotopic after a map is so after a further map. -/
theorem map_comp_eq_one {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : C(X, Y)} (g : C(Y, Z)) {x : X} {β : FundamentalGroup X x}
    (h : FundamentalGroup.map f x β = 1) : FundamentalGroup.map (g.comp f) x β = 1 := by
  have h1 := congrArg (FundamentalGroup.map g (f x)) h
  rw [map_one] at h1
  refine Eq.trans ?_ h1
  induction β using Path.Homotopic.Quotient.ind with
  | mk γ => rfl

/-- A braid is killed by pulling out the strand `i` exactly when it is killed by forgetting the
point `i` and numbering the others in order. -/
theorem map_pullOut_eq_one_iff {X : Type*} [TopologicalSpace X] (i : Fin (n + 1))
    {x : TopCat.configurationSpace (Fin (n + 1)) X}
    {β : FundamentalGroup (TopCat.configurationSpace (Fin (n + 1)) X) x} :
    FundamentalGroup.map (pullOut i) x β = 1 ↔
      FundamentalGroup.map (forget i.succAboveEmb) x β = 1 := by
  let e := finSuccAboveEquiv i
  constructor
  · exact map_comp_eq_one (f := pullOut i) (forget e.toEmbedding)
  · intro h
    have h1 := map_comp_eq_one (forget (X := X) e.symm.toEmbedding) h
    have h2 : (forget (X := X) e.symm.toEmbedding).comp (forget i.succAboveEmb) = pullOut i :=
      ContinuousMap.ext fun w => Subtype.ext (funext fun j =>
        congrArg w.1 (congrArg Subtype.val (e.apply_symm_apply j)))
    rwa [h2] at h1

/-- The Brunnian braids are those that are killed by forgetting any one point. -/
theorem mem_brunnian_iff {p : Fin (n + 1) ↪ openDisc}
    {β : FundamentalGroup (DiscConf (n + 1)) (points p)} :
    β ∈ brunnian (points p) ↔ ∀ i : Fin (n + 1), forgetHom i.succAboveEmb (op β) = 1 := by
  rw [brunnian, Subgroup.mem_iInf]
  refine forall_congr' fun i => (map_pullOut_eq_one_iff i).trans ?_
  rw [← op_eq_one_iff]
  induction β using Path.Homotopic.Quotient.ind with
  | mk γ =>
    rw [show forgetHom i.succAboveEmb (op _) = _ from forgetHom_loopClass i.succAboveEmb
      (l := γ) (l' := γ.map (forget i.succAboveEmb).continuous) fun _ => rfl]
    rfl

/-- The class of a Brunnian braid dies under the deletion of every strand. -/
theorem isBrunnian_braidClass {p : Fin (n + 1) ↪ openDisc}
    {β : FundamentalGroup (DiscConf (n + 1)) (points p)} (hβ : β ∈ brunnian (points p)) :
    IsBrunnian (braidClass p (op β)) := fun i => by
  rw [restrictHom_braidClass, mem_brunnian_iff.1 hβ i, map_one]

/-! ### One moving point -/

section MoveOne

variable {p : Fin n ↪ openDisc}

/-- The place of a point in a loop in which one point moves. -/
theorem moveOne_apply {k : Fin n} {l : Path (centres p k) (centres p k)}
    (hl : ∀ t, l t ∈ otherFree p k) (t : I) (i : Fin n) :
    ((moveOne k l hl t).1 i : ℂ) = if i = k then l t else centres p i :=
  ((equiv_loopConfig k l hl).2 _).1 rfl i t

/-- Homotopic motions of one point off the others are homotopic loops of configurations. -/
theorem moveOne_homotopic {k : Fin n} {l l' : Path (centres p k) (centres p k)}
    (h : l.HomotopicIn (otherFree p k) l') :
    (moveOne k l h.mem_left).Homotopic (moveOne k l' h.mem_right) := by
  obtain ⟨F, hF⟩ := h.exists_homotopy
  have hmem : ∀ u t, F.eval u t ∈ otherFree p k := fun u t => hF (u, t)
  have hc : Continuous fun w : I × I => moveOne k (F.eval w.1) (hmem w.1) w.2 := by
    refine continuous_induced_rng.2 (continuous_pi fun i => continuous_induced_rng.2 ?_)
    show Continuous fun w : I × I => ((moveOne k (F.eval w.1) (hmem w.1) w.2).1 i : ℂ)
    simp only [moveOne_apply]
    split_ifs
    · exact F.continuous
    · exact continuous_const
  refine ⟨⟨⟨⟨fun w => moveOne k (F.eval w.1) (hmem w.1) w.2, hc⟩, fun t => ?_, fun t => ?_⟩, ?_⟩⟩
  · exact Subtype.ext (funext fun i => Subtype.ext (by simp [moveOne_apply]))
  · exact Subtype.ext (funext fun i => Subtype.ext (by simp [moveOne_apply]))
  · rintro u t (rfl | rfl)
    · exact ((moveOne k (F.eval u) (hmem u)).source).trans (moveOne k l h.mem_left).source.symm
    · exact ((moveOne k (F.eval u) (hmem u)).target).trans (moveOne k l h.mem_left).target.symm

/-- Forgetting points that rest. -/
theorem forgetHom_moveOne (f : Fin m ↪ Fin n) {j : Fin m}
    {l : Path (centres p (f j)) (centres p (f j))} (hl : ∀ t, l t ∈ otherFree p (f j))
    {l' : Path (centres (f.trans p) j) (centres (f.trans p) j)}
    (hl' : ∀ t, l' t ∈ otherFree (f.trans p) j) (h : ∀ t, l' t = l t) :
    forgetHom f (loopClass (moveOne (f j) l hl)) = loopClass (moveOne j l' hl') := by
  refine forgetHom_loopClass f fun t => Subtype.ext (funext fun i => Subtype.ext ?_)
  refine (moveOne_apply hl t (f i)).trans (Eq.trans ?_ (moveOne_apply hl' t i).symm)
  rw [h]
  exact if_congr f.injective.eq_iff rfl rfl

/-- A point that rests gives the constant loop. -/
theorem moveOne_refl (k : Fin n) (h : ∀ t, Path.refl (centres p k) t ∈ otherFree p k) :
    moveOne k (Path.refl (centres p k)) h = Path.refl (points p) :=
  Path.ext (funext fun t => Subtype.ext (funext fun i => Subtype.ext (by
    rw [moveOne_apply]
    split_ifs with hi
    · rw [hi]; rfl
    · rfl)))

end MoveOne

/-! ### Points of a circle -/

/-- The loop along a chord around a point can be contracted off the other points. -/
theorem lassoPath_homotopicIn_refl {p : Fin n ↪ openDisc} (hp : OnCircle p) (f : Fin m ↪ Fin n)
    {j : Fin m} {k : Fin n} (hk : k ∉ range f) {τ : I} (hτ : IsLassoAt p (f j) k τ) :
    ∃ l : Path (centres (f.trans p) j) (centres (f.trans p) j),
      (∀ t, l t = lassoPath p (f j) k τ t) ∧
        l.HomotopicIn (otherFree (f.trans p) j) (Path.refl _) := by
  have hfl : ∀ l, f l ≠ k := fun l e => hk ⟨l, e⟩
  set a := Plane.straightArc (centres p (f j)) (centres p k) with ha
  have ha1 : a 1 = centres p k := by simp [ha, Plane.straightArc_apply]
  have harc : ∀ s, a s ∈ otherFree (f.trans p) j := fun s => by
    refine ⟨mem_closedBall_zero_iff.2 ((hp.norm_chord_le _ _ s).trans (by norm_num)), ?_⟩
    rintro ⟨l, hl, e⟩
    replace e : centres p (f l) = a s := e
    rcases eq_or_ne s 1 with rfl | hs
    · exact centres_ne p (hfl l) (e.trans ha1)
    · exact hp.chord_ne_of_ne_one hτ.1 hs (f.injective.ne hl) e.symm
  have hball : Metric.closedBall (a 1) ‖a τ - a 1‖ ⊆ otherFree (f.trans p) j := fun z hz => by
    rw [mem_closedBall_iff_norm, ha1] at hz
    refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
    · linarith [norm_le_norm_add_norm_sub' z (centres p k), hp k, hτ.2.2.1]
    · rintro ⟨l, -, rfl⟩
      exact (hτ.2.2.2 _ (hfl l)).not_ge hz
  have hrest : ∀ s, τ ≤ s → ‖a s - a 1‖ ≤ ‖a τ - a 1‖ := fun s hs => by
    rw [ha1, norm_straightArc_sub, norm_straightArc_sub]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (Subtype.coe_le_coe.2 hs) 1) (norm_nonneg _)
  refine ⟨lassoPath p (f j) k τ, fun _ => rfl, ?_⟩
  have h : (lassoPath p (f j) k τ).HomotopicIn (otherFree (f.trans p) j)
      (Path.refl (centres p (f j))) := by
    simpa [lassoPath, ha, Plane.straightArc_apply] using
      meridianPath_homotopicIn_refl (by simp [ha, Plane.straightArc_apply]) harc hball hrest
  exact h

/-- The loops in which the last point runs around another one: their classes are the generators of
the proofs, and they die when either of the two points is forgotten. -/
theorem exists_loopHom {p : Fin (n + 1) ↪ openDisc} (hp : OnCircle p) :
    ∃ E : FreeGroup (Fin n) →* (FundamentalGroup (DiscConf (n + 1)) (points p))ᵐᵒᵖ,
      (∀ l, braidClass p (E (.of l)) = gen p (Fin.last n) l.castSucc) ∧
      (∀ l, forgetHom (Fin.last n).succAboveEmb (E (.of l)) = 1) ∧
      ∀ l : Fin n, forgetHom l.castSucc.succAboveEmb (E (.of l)) = 1 := by
  choose τ hτ using fun l : Fin n => exists_isLassoAt p (Fin.castSucc_lt_last l).ne'
  have hmem := fun l t => ((hτ l).lassoPath_mem hp t).2
  refine ⟨FreeGroup.lift fun l => loopClass (moveOne _ (lassoPath p _ _ (τ l)) (hmem l)),
    fun l => ?_, fun l => ?_, fun l => ?_⟩
  · rw [FreeGroup.lift_apply_of, gen_eq hp (hτ l)]
    rfl
  · rw [FreeGroup.lift_apply_of, forgetHom_loopClass _ (l' := Path.refl _), loopClass_eq_one_iff]
    refine fun t => Subtype.ext (funext fun i => Subtype.ext ((moveOne_apply _ t _).trans ?_))
    exact if_neg (Fin.succAbove_ne _ _)
  · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Fin.castSucc_lt_last l).ne'
    have key : ∀ (k : Fin (n + 1)) (_ : l.castSucc.succAboveEmb j = k) (τ : I)
        (hτ : IsLassoAt p k l.castSucc τ), forgetHom l.castSucc.succAboveEmb
          (loopClass (moveOne k (lassoPath p k l.castSucc τ)
            fun t => (hτ.lassoPath_mem hp t).2)) = 1 := by
      rintro _ rfl τ hτ
      obtain ⟨l', hl', h⟩ := lassoPath_homotopicIn_refl hp l.castSucc.succAboveEmb
        (notMem_range_succAboveEmb l.castSucc) hτ
      rw [forgetHom_moveOne _ _ h.mem_left hl', loopClass_eq_one_iff, ← moveOne_refl j h.mem_right]
      exact moveOne_homotopic h
    rw [FreeGroup.lift_apply_of]
    exact key _ hj _ (hτ l)

/-- The endomorphism of a free group that kills one letter. -/
def kill (c : Fin n) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift fun l => if l = c then 1 else .of l

/-- Letters can be killed in any order. -/
theorem kill_comm (c d : Fin n) (g : FreeGroup (Fin n)) :
    kill c (kill d g) = kill d (kill c g) := by
  refine DFunLike.congr_fun (f := (kill c).comp (kill d)) (g := (kill d).comp (kill c))
    (FreeGroup.ext_hom _ _ fun l => ?_) g
  simp only [MonoidHom.comp_apply, kill, FreeGroup.lift_apply_of]
  split_ifs <;> simp [*]

/-- Killing a letter twice is killing it once. -/
theorem kill_kill (c : Fin n) (g : FreeGroup (Fin n)) : kill c (kill c g) = kill c g := by
  refine DFunLike.congr_fun (f := (kill c).comp (kill c)) (g := kill c)
    (FreeGroup.ext_hom _ _ fun l => ?_) g
  simp only [MonoidHom.comp_apply, kill, FreeGroup.lift_apply_of]
  split_ifs <;> simp [*]

/-- A homomorphism that is trivial on one letter does not see whether this letter is killed. -/
theorem apply_kill {G : Type*} [Group G] {f : FreeGroup (Fin n) →* G} {c : Fin n}
    (hc : f (.of c) = 1) (g : FreeGroup (Fin n)) : f (kill c g) = f g := by
  refine DFunLike.congr_fun (f := f.comp (kill c)) (g := f) (FreeGroup.ext_hom _ _ fun l => ?_) g
  simp only [MonoidHom.comp_apply, kill, FreeGroup.lift_apply_of]
  split_ifs with h
  · rw [h, hc, map_one]
  · rfl

/-- Over points of a circle every Brunnian class is the class of a Brunnian braid. -/
theorem exists_brunnian_of_onCircle {p : Fin (n + 1) ↪ openDisc} (hp : OnCircle p)
    {x : ConfigClass p} (hx : IsBrunnian x) :
    ∃ β ∈ brunnian (points p), braidClass p (op β) = x := by
  obtain ⟨E, hE, hlast, hcast⟩ := exists_loopHom hp
  obtain ⟨Φ, -, hker, hgen⟩ := exists_genHom hp
  have hΦ : ∀ g, braidClass p (E g) = Φ (ReducedFreeGroup.mk _ g) := fun g =>
    DFunLike.congr_fun (f := (braidClass p).comp E) (g := Φ.comp (ReducedFreeGroup.mk _))
      (FreeGroup.ext_hom _ _ fun l => (hE l).trans (hgen l).symm) g
  -- the radial retraction at a strand kills its letter
  have hret : ∀ (c : Fin n) g, braidClass p (E (kill c g)) =
      retract (hp.isEscapeArc_radialArc c.castSucc) (braidClass p (E g)) := fun c g => by
    refine DFunLike.congr_fun (f := ((braidClass p).comp E).comp (kill c))
      (g := (retract (hp.isEscapeArc_radialArc c.castSucc)).comp ((braidClass p).comp E))
      (FreeGroup.ext_hom _ _ fun l => ?_) g
    have hl := (Fin.castSucc_lt_last l).ne'
    simp only [MonoidHom.comp_apply, kill, FreeGroup.lift_apply_of]
    split_ifs with h
    · rw [map_one, map_one, hE, retract_gen_eq_one hp hl (Or.inr (by rw [h]))]
    · rw [hE, retract_gen hp hl (Fin.castSucc_lt_last c).ne
        fun e => h (Fin.castSucc_injective n e.symm)]
  have hx' : ∀ c : Fin n, retract (hp.isEscapeArc_radialArc c.castSucc) x = 1 := fun c => by
    rw [retract, MonoidHom.comp_apply, hx, map_one]
  -- remove the letters one after the other
  have key : ∀ s : Finset (Fin n), ∃ g, braidClass p (E g) = x ∧ ∀ c ∈ s, kill c g = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨w, hw⟩ := (hker x).1 (hx _)
      obtain ⟨g, rfl⟩ := ReducedFreeGroup.exists_mk_eq w
      exact ⟨g, (hΦ g).trans hw, by simp⟩
    | insert c s _ ih =>
      obtain ⟨g, hg, hs⟩ := ih
      refine ⟨g * (kill c g)⁻¹, ?_, fun d hd => ?_⟩
      · rw [map_mul, map_mul, map_inv, map_inv, hret, hg, hx', inv_one, mul_one]
      · rw [map_mul, map_inv]
        rcases Finset.mem_insert.1 hd with rfl | hd
        · rw [kill_kill, mul_inv_cancel]
        · rw [kill_comm, hs d hd, map_one, inv_one, mul_one]
  obtain ⟨g, hg, hs⟩ := key Finset.univ
  refine ⟨unop (E g), mem_brunnian_iff.2 fun i => ?_, hg⟩
  rw [MulOpposite.op_unop]
  induction i using Fin.lastCases with
  | last =>
    exact DFunLike.congr_fun (f := (forgetHom (Fin.last n).succAboveEmb).comp E) (g := 1)
      (FreeGroup.ext_hom _ _ hlast) g
  | cast c =>
    have := apply_kill (f := (forgetHom c.castSucc.succAboveEmb).comp E) (hcast c) g
    rw [hs c (Finset.mem_univ c), map_one] at this
    exact this.symm

/-! ### Arbitrary points -/

/-- Some homeomorphism of the disc carries given points of the open disc to given points. -/
theorem exists_homeomorph_disc (p q : Fin n ↪ openDisc) :
    ∃ φ : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1,
      ∀ i, φ ((points p).1 i) = (points q).1 i := by
  let e : ℂ ≃ₜ Metric.ball (0 : ℂ) 1 := Homeomorph.unitBall
  have : PathConnectedSpace (TopCat.configurationSpace (Fin n) ℂ) :=
    ConfigurationSpace.pathConnectedSpace n
  let w (p : Fin n ↪ openDisc) : TopCat.configurationSpace (Fin n) ℂ :=
    ⟨fun i => e.symm (p i), fun i j h => p.injective (e.symm.injective h)⟩
  let γ := PathConnectedSpace.somePath (w p) (w q)
  obtain ⟨φ, -, hφ⟩ := Braid.exists_followsTo_one (c := fun t i => (e ((γ t).1 i) : ℂ))
    (continuous_pi fun i => continuous_subtype_val.comp (e.continuous.comp
      ((continuous_apply i).comp (continuous_induced_dom.comp γ.continuous))))
    (fun t => Subtype.val_injective.comp (e.injective.comp (γ t).2))
    fun t i => mem_ball_zero_iff.1 (e ((γ t).1 i)).2
  refine ⟨φ 1, fun i => Subtype.ext ((hφ 1 i _ ?_).trans ?_)⟩
  · simp [w, points, centres]
  · simp [w, points, centres]

section Move

variable {p q : Fin n ↪ openDisc} {φ : C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1)}

/-- The configurations of points carried along by an injective map of the disc. -/
def moveConf (φ : C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1)) (hφ : Injective φ)
    (n : ℕ) : C(DiscConf n, DiscConf n) where
  toFun w := ⟨φ ∘ w.1, hφ.comp w.2⟩
  continuous_toFun := continuous_induced_rng.2 (continuous_pi fun k =>
    φ.continuous.comp ((continuous_apply k).comp continuous_induced_dom))

/-- The loops of configurations carried along by an injective map of the disc. -/
def moveHom (hφ : Injective φ) (h : ∀ i, φ ((points p).1 i) = (points q).1 i) :
    (FundamentalGroup (DiscConf n) (points p))ᵐᵒᵖ →*
      (FundamentalGroup (DiscConf n) (points q))ᵐᵒᵖ :=
  MonoidHom.op (FundamentalGroup.mapOfEq (moveConf φ hφ n) (Subtype.ext (funext h)))

/-- The loop of the points that are carried along. -/
theorem moveHom_loopClass (hφ : Injective φ) (h : ∀ i, φ ((points p).1 i) = (points q).1 i)
    {l : Path (points p) (points p)} {l' : Path (points q) (points q)}
    (hl : ∀ t i, φ ((l t).1 i) = (l' t).1 i) : moveHom hφ h (loopClass l) = loopClass l' :=
  op_mapOfEq_loopClass_eq fun t => Subtype.ext (funext (hl t))

theorem map_centres (h : ∀ i, φ ((points p).1 i) = (points q).1 i) (i : Fin n)
    (z : Metric.closedBall (0 : ℂ) 1) (hz : (z : ℂ) = centres p i) : (φ z : ℂ) = centres q i := by
  rw [show z = (points p).1 i from Subtype.ext hz, h]
  rfl

/-- Braids and configurations of strands are carried along together. -/
theorem mapHom_braidClass (hφ : Injective φ) (h : ∀ i, φ ((points p).1 i) = (points q).1 i)
    (g : (FundamentalGroup (DiscConf n) (points p))ᵐᵒᵖ) :
    ConfigClass.mapHom φ hφ (map_centres h) (braidClass p g) = braidClass q (moveHom hφ h g) := by
  obtain ⟨l, rfl⟩ := exists_loopClass_eq g
  let l' : Path (points q) (points q) := (l.map (moveConf φ hφ n).continuous).cast
    (Subtype.ext (funext h)).symm (Subtype.ext (funext h)).symm
  rw [moveHom_loopClass hφ h (l' := l') fun _ _ => rfl]
  rfl

/-- Deleting strands commutes with carrying configurations of strands along. -/
theorem restrictHom_mapHom (hφ : Injective φ) (h : ∀ i, φ ((points p).1 i) = (points q).1 i)
    (f : Fin m ↪ Fin n) (x : ConfigClass p) :
    restrictHom f (ConfigClass.mapHom φ hφ (map_centres h) x) =
      ConfigClass.mapHom (p := f.trans p) (q := f.trans q) φ hφ
        (map_centres (p := f.trans p) (q := f.trans q) fun i => h (f i)) (restrictHom f x) := by
  obtain ⟨c, rfl⟩ := x.exists_mk_eq
  rfl

/-- Forgetting points commutes with carrying configurations of points along. -/
theorem forgetHom_moveHom (hφ : Injective φ) (h : ∀ i, φ ((points p).1 i) = (points q).1 i)
    (f : Fin m ↪ Fin n) (g : (FundamentalGroup (DiscConf n) (points p))ᵐᵒᵖ) :
    forgetHom f (moveHom hφ h g) =
      moveHom (p := f.trans p) (q := f.trans q) hφ (fun i => h (f i)) (forgetHom f g) := by
  obtain ⟨l, rfl⟩ := exists_loopClass_eq g
  let l' : Path (points q) (points q) := (l.map (moveConf φ hφ n).continuous).cast
    (Subtype.ext (funext h)).symm (Subtype.ext (funext h)).symm
  let k : Path (points (f.trans p)) (points (f.trans p)) := l.map (forget f).continuous
  let k' : Path (points (f.trans q)) (points (f.trans q)) := l'.map (forget f).continuous
  rw [moveHom_loopClass hφ h (l' := l') fun _ _ => rfl,
    forgetHom_loopClass f (l' := k) fun _ => rfl, forgetHom_loopClass f (l' := k') fun _ => rfl]
  exact (moveHom_loopClass (p := f.trans p) (q := f.trans q) hφ (fun i => h (f i))
    fun _ _ => rfl).symm

end Move

/-- **The Brunnian classes of the proofs are the classes of the official Brunnian braids**, for any
points of the open disc: a class of configurations of strands up to link homotopy dies under the
deletion of every strand exactly when it is the class of a Brunnian braid. -/
theorem isBrunnian_iff {p : Fin (n + 1) ↪ openDisc} (x : ConfigClass p) :
    IsBrunnian x ↔ ∃ β ∈ brunnian (points p), braidClass p (op β) = x := by
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨φ, h⟩ := exists_homeomorph_disc p (stdPoints (n + 1))
    have h' : ∀ i, φ.symm ((points (stdPoints (n + 1))).1 i) = (points p).1 i := fun i => by
      rw [← h, φ.symm_apply_apply]
    let ψ : C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1) := φ
    let ψ' : C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1) := φ.symm
    have hψ : Injective ψ := φ.injective
    have hψ' : Injective ψ' := φ.symm.injective
    obtain ⟨β, hβ, e⟩ := exists_brunnian_of_onCircle (onCircle_stdPoints (n + 1))
      (x := ConfigClass.mapHom ψ hψ (map_centres h) x) fun i => by
        rw [restrictHom_mapHom hψ h, hx i, map_one]
    refine ⟨unop (moveHom (φ := ψ') hψ' h' (op β)), mem_brunnian_iff.2 fun i => ?_, ?_⟩
    · rw [MulOpposite.op_unop, forgetHom_moveHom, mem_brunnian_iff.1 hβ i, map_one]
    · rw [MulOpposite.op_unop, ← mapHom_braidClass hψ' h', e]
      obtain ⟨c, rfl⟩ := x.exists_mk_eq
      refine congrArg ConfigClass.mk (Config.ext fun i t => Prod.ext ?_ rfl)
      exact congrArg Subtype.val (φ.symm_apply_apply _)
  · rintro ⟨β, hβ, rfl⟩
    exact isBrunnian_braidClass hβ

end Published2.Links.BraidClass
